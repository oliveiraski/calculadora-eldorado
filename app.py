"""Controle de vendas de boost - roda no PC, sem internet.

Como usar:
    python app.py
O navegador abre em http://127.0.0.1:8765
Os dados ficam no arquivo boosts.db, na mesma pasta deste app.
"""
import csv
import io
import json
import math
import os
import hashlib
import re
import secrets
import socket
import sqlite3
import sys
import threading
import time
import webbrowser
from datetime import date, datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

ThreadingHTTPServer.request_queue_size = 64  # padrão é 5: rajadas de requisições davam "connection reset"

if getattr(sys, "frozen", False):  # rodando como .exe: dados ficam ao lado do executável
    BASE = os.path.dirname(sys.executable)
else:
    BASE = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(BASE, "boosts.db")
PORT = 8765
PORTS = list(range(8765, 8775))  # o leitor do chrome tenta essas mesmas
DEFAULT_FEE = 10.0  # taxa do site em %
GAME_FIX = {"fortnit": "fortnite"}
# id do jogo na api do eldorado -> nome. pra incluir outro, poe em config.json "game_ids": {"id": "nome"}
GAME_IDS = {"16": "fortnite", "224": "fortnite", "1": "rocket league"}
STATUSES = ["pendente", "feito", "sumiu", "reembolsado", "cancelado"]
PASSERS = ["Matboy", "Lucas"]  # quem repassou o boost; para incluir alguém, é só acrescentar o nome aqui

# "CLIENTE - > vendeu por $ 31.50 BOOSTER pagamos $ 5 - fortnite - feito = limpo $ 26.50"
LINE_RE = re.compile(
    r"^\s*(?P<client>\S+?)\s*-\s*>?\s*vendeu por\s*\$?\s*(?P<sold>[\d.,]+)\s*"
    r"(?P<booster>.*?)\s*pagamos\s*\$?\s*(?P<paid>[\d.,]+)\s*-\s*(?P<game>\w+)\s*-\s*(?P<rest>.*)$",
    re.IGNORECASE,
)
# Linhas sem "pagamos" (sem booster registrado): vendeu por X ... - jogo - observacao
FALLBACK_RE = re.compile(
    r"^\s*(?P<client>\S+?)\s*-\s*>?\s*vendeu por\s*\$?\s*(?P<sold>[\d.,]+)\s*"
    r"(?P<mid>.*?)\s*-\s*(?P<game>\w+)\s*-\s*(?P<rest>.*)$",
    re.IGNORECASE,
)


# ---------------------------------------------------------------- banco de dados
_local = threading.local()


def conn():
    c = sqlite3.connect(DB_PATH, timeout=15)
    c.row_factory = sqlite3.Row
    opened = _local.__dict__.setdefault("opened", [])
    if len(opened) > 20:  # poda as já fechadas
        live = []
        for x in opened:
            try:
                x.in_transaction
                live.append(x)
            except sqlite3.ProgrammingError:
                pass
        opened[:] = live
    opened.append(c)
    return c


def close_leaked():
    """Fecha (e descarta o que não foi gravado) toda conexão que ficou aberta por causa de um erro.
    Sem isso, uma gravação que falhava no meio deixava o banco 'locked' para as próximas ações."""
    for x in _local.__dict__.pop("opened", []):
        try:
            x.close()
        except Exception:
            pass


def init_db():
    c = conn()
    c.execute("""
        CREATE TABLE IF NOT EXISTS sales (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            date TEXT NOT NULL,
            client TEXT NOT NULL,
            game TEXT,
            buyer TEXT,
            booster TEXT,
            sold REAL NOT NULL,
            fee_pct REAL NOT NULL DEFAULT 10,
            paid REAL NOT NULL DEFAULT 0,
            refund REAL NOT NULL DEFAULT 0,
            status TEXT NOT NULL DEFAULT 'pendente',
            notes TEXT
        )""")
    cols = [r[1] for r in c.execute("PRAGMA table_info(sales)").fetchall()]
    if "buyer" not in cols:
        c.execute("ALTER TABLE sales ADD COLUMN buyer TEXT")
    for col in ("order_id", "paid_on"):
        if col not in cols:
            c.execute(f"ALTER TABLE sales ADD COLUMN {col} TEXT")
    if "payable_hidden" not in cols:
        c.execute("ALTER TABLE sales ADD COLUMN payable_hidden INTEGER NOT NULL DEFAULT 0")
    if "passer" not in cols:
        c.execute("ALTER TABLE sales ADD COLUMN passer TEXT NOT NULL DEFAULT ''")
    if "tracker" not in cols:
        c.execute("ALTER TABLE sales ADD COLUMN tracker TEXT NOT NULL DEFAULT ''")
    c.execute("""
        CREATE TABLE IF NOT EXISTS purchases (
            order_id TEXT PRIMARY KEY,
            seller TEXT,
            game TEXT,
            price REAL,
            status TEXT,
            date TEXT,
            sale_id INTEGER
        )""")
    pcols = [r[1] for r in c.execute("PRAGMA table_info(purchases)").fetchall()]
    if "ts" not in pcols:
        c.execute("ALTER TABLE purchases ADD COLUMN ts TEXT")
    c.execute("""
        CREATE TABLE IF NOT EXISTS orders_seen (
            order_id TEXT PRIMARY KEY,
            sale_id INTEGER
        )""")
    c.execute("""
        CREATE TABLE IF NOT EXISTS passer_log (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            sale_id INTEGER NOT NULL,
            old TEXT NOT NULL DEFAULT '',
            new TEXT NOT NULL DEFAULT '',
            ts TEXT NOT NULL
        )""")
    c.execute("CREATE INDEX IF NOT EXISTS passer_log_sale ON passer_log(sale_id)")
    c.execute("CREATE TABLE IF NOT EXISTS passer_photo (name TEXT PRIMARY KEY, data TEXT NOT NULL)")
    ocols = [r[1] for r in c.execute("PRAGMA table_info(orders_seen)").fetchall()]
    if "eldo_status" not in ocols:
        c.execute("ALTER TABLE orders_seen ADD COLUMN eldo_status TEXT")
    # vendas antigas guardavam o nº do pedido só nas observações: recupera para a coluna certa
    for r in c.execute("SELECT id, notes FROM sales WHERE COALESCE(order_id,'')='' "
                       "AND notes LIKE 'Eldorado #%'").fetchall():
        m = re.match(r"^Eldorado #([0-9A-Za-z-]{6,})\s*$", r["notes"] or "")
        if m:
            c.execute("UPDATE sales SET order_id=? WHERE id=?", (m.group(1), r["id"]))
    c.commit()
    c.close()


def norm_game(g):
    g = (g or "").strip().lower()
    return GAME_FIX.get(g, g)


def num(v, default=0.0):
    """Converte número vindo do formulário (aceita 5,5 e 5.5). Vazio -> default; 0 continua 0."""
    if v is None or (isinstance(v, str) and not v.strip()):
        return default
    try:
        if isinstance(v, (int, float)):
            out = float(v)
        else:
            out = parse_num(str(v).strip().replace("US$", "").replace("$", "").replace(" ", ""))
    except ValueError:
        raise ValueError(f"Valor numérico inválido: {v}")
    if not math.isfinite(out):
        raise ValueError(f"Valor numérico inválido: {v}")
    return out


def norm_passer(v):
    """Nome de quem repassou o boost; vazio é permitido. Aceita maiúscula/minúscula diferente."""
    v = (v or "").strip()
    if not v:
        return ""
    for n in PASSERS:
        if n.lower() == v.lower():
            return n
    raise ValueError("Repassador inválido: " + v + ". Use: " + ", ".join(PASSERS) + ".")


def passer_filter(value, where, args):
    """'__none__' = vendas sem repassador."""
    if value == "__none__":
        where.append("COALESCE(passer,'')=''")
    elif value:
        where.append("passer=?")
        args.append(norm_passer(value))


def norm_payload(d):
    p = {
        "date": d.get("date") or date.today().isoformat(),
        "client": (d.get("client") or "").strip(),
        "game": norm_game(d.get("game")),
        "order_id": (d.get("order_id") or "").strip(),
        "booster": (d.get("booster") or "").strip(),
        "sold": num(d.get("sold")),
        "fee_pct": num(d.get("fee_pct"), DEFAULT_FEE),
        "paid": num(d.get("paid")),
        "refund": num(d.get("refund")),
        "status": d.get("status") or "pendente",
        "notes": (d.get("notes") or "").strip(),
    }
    if "passer" in d:  # sem a chave, editar por outro caminho não apaga o repassador
        p["passer"] = norm_passer(d.get("passer"))
    return p


def validate(p):
    if not p["client"]:
        raise ValueError("Informe o cliente/conta.")
    if p["sold"] <= 0:
        raise ValueError("Informe o valor vendido (US$).")
    if not 0 <= p["fee_pct"] <= 100:
        raise ValueError("A taxa do site deve estar entre 0 e 100%.")
    if p["paid"] < 0 or p["refund"] < 0:
        raise ValueError("Pago ao booster e reembolso não podem ser negativos.")
    if p["status"] not in STATUSES:
        raise ValueError("Status inválido.")
    try:
        p["date"] = date.fromisoformat(p["date"]).isoformat()
    except ValueError:
        raise ValueError("Data inválida.")


def insert_sale(d):
    p = norm_payload(d)
    validate(p)
    c = conn()
    cur = c.execute(
        f"INSERT INTO sales ({','.join(p)}) VALUES ({','.join('?' for _ in p)})",
        list(p.values()),
    )
    new_id = cur.lastrowid
    log_passer(c, new_id, "", p.get("passer"))
    c.commit()
    c.close()
    return new_id


def log_passer(c, sale_id, old, new):
    """guarda cada troca de repassador com data e hora"""
    old, new = old or "", new or ""
    if old != new:
        c.execute("INSERT INTO passer_log (sale_id, old, new, ts) VALUES (?,?,?,?)",
                  (sale_id, old, new, datetime.now().isoformat(timespec="seconds")))


def passer_photos():
    c = conn()
    rows = c.execute("SELECT name, data FROM passer_photo").fetchall()
    c.close()
    return {r["name"]: r["data"] for r in rows}


def set_passer_photo(name, data):
    # foto do card do repassador; a tela ja manda reduzida (96px)
    name = str(name or "").strip()
    if not name:
        raise ValueError("Repassador inválido.")
    data = str(data or "")
    c = conn()
    if not data:
        c.execute("DELETE FROM passer_photo WHERE name=?", (name,))
    else:
        if not re.match(r"^data:image/(png|jpeg|webp);base64,[A-Za-z0-9+/=]+$", data) or len(data) > 400_000:
            c.close()
            raise ValueError("Imagem inválida ou grande demais.")
        c.execute("INSERT INTO passer_photo (name, data) VALUES (?,?) ON CONFLICT(name) DO UPDATE SET data=excluded.data",
                  (name, data))
    c.commit()
    c.close()


def set_passer(sale_id, passer):
    passer = norm_passer(passer)
    c = conn()
    row = c.execute("SELECT passer FROM sales WHERE id=?", (sale_id,)).fetchone()
    if row:
        log_passer(c, sale_id, row["passer"], passer)
    cur = c.execute("UPDATE sales SET passer=? WHERE id=?", (passer, sale_id))
    found = cur.rowcount
    c.commit()
    c.close()
    if not found:
        raise ValueError("Venda não encontrada.")


def clean_url(u):
    u = str(u or "").strip()
    if not u:
        return ""
    if not u.lower().startswith(("http://", "https://")):
        u = "https://" + u
    if len(u) > 500 or any(ch in u for ch in " \n\r\t\"<>"):
        raise ValueError("Link inválido.")
    return u


def set_tracker(sale_id, url):
    url = clean_url(url)
    c = conn()
    cur = c.execute("UPDATE sales SET tracker=? WHERE id=?", (url, sale_id))
    found = cur.rowcount
    c.commit()
    c.close()
    if not found:
        raise ValueError("Venda não encontrada.")


def update_sale(sale_id, d):
    p = norm_payload(d)
    validate(p)
    c = conn()
    if "passer" in p:
        row = c.execute("SELECT passer FROM sales WHERE id=?", (sale_id,)).fetchone()
        if row:
            log_passer(c, sale_id, row["passer"], p["passer"])
    cur = c.execute(
        f"UPDATE sales SET {','.join(k + '=?' for k in p)} WHERE id=?",
        list(p.values()) + [sale_id],
    )
    found = cur.rowcount
    c.commit()
    c.close()
    if not found:
        raise ValueError("Venda não encontrada (talvez já tenha sido excluída).")


def delete_sale(sale_id):
    c = conn()
    c.execute("UPDATE purchases SET sale_id=NULL WHERE sale_id=?", (sale_id,))
    c.execute("DELETE FROM sales WHERE id=?", (sale_id,))
    c.execute("DELETE FROM passer_log WHERE sale_id=?", (sale_id,))
    c.commit()
    c.close()


def set_status(sale_id, status):
    if status not in STATUSES:
        raise ValueError("Status inválido.")
    c = conn()
    c.execute("UPDATE sales SET status=? WHERE id=?", (status, sale_id))
    c.commit()
    c.close()
    mark_done_paid()


# ---------------------------------------------------------------- cálculos
def calc(row, rate):
    """Recebido = vendido - taxa do site - reembolso.
    Lucro = recebido - pago ao booster."""
    r = dict(row)
    fee = round(r["sold"] * r["fee_pct"] / 100, 2)
    if r["status"] == "reembolsado" and not r["refund"]:
        r["refund"] = round(r["sold"] - fee, 2)  # sem valor informado = reembolso total, nao sobra nada
    received = round(r["sold"] - fee - r["refund"], 2)
    if r["status"] == "cancelado":
        received = 0.0
        fee = 0.0
    profit = round(received - r["paid"], 2)
    r.update(
        fee=fee,
        received=received,
        profit_usd=profit,
        profit_brl=round(profit * rate, 2),
    )
    return r


def fee_for(game):
    """Taxa do site para o jogo. Configure em config.json, chave "fees"."""
    fees = load_config().get("fees", {})
    return float(fees.get(norm_game(game), DEFAULT_FEE))


def last_paid(booster, game):
    c = conn()
    r = c.execute(
        "SELECT paid FROM sales WHERE booster=? AND game=? AND paid>0 ORDER BY id DESC LIMIT 1",
        (booster, norm_game(game)),
    ).fetchone()
    c.close()
    return r[0] if r else 0.0


NO_BOOSTER = "(sem booster)"


def assign_booster(sale_id, booster, clear=False):
    booster = (booster or "").strip()
    if not booster and not clear:
        raise ValueError("Escolha um booster.")
    c = conn()
    row = c.execute("SELECT game FROM sales WHERE id=?", (sale_id,)).fetchone()
    c.close()
    if not row:
        raise ValueError("Venda não encontrada.")
    # sem booster = ninguem foi pago; limpar = volta a pedir o booster
    price = 0 if (clear or booster == NO_BOOSTER) else last_paid(booster, row["game"] or "")
    c = conn()
    c.execute("DELETE FROM purchases WHERE sale_id=? AND order_id LIKE 'manual-dup-%'", (sale_id,))
    c.execute("UPDATE purchases SET sale_id=NULL WHERE sale_id=?", (sale_id,))
    c.execute("UPDATE sales SET booster=?, paid=?, paid_on=NULL, payable_hidden=0 WHERE id=?", (booster, price, sale_id))
    c.commit()
    c.close()


def pay_booster(booster):
    c = conn()
    c.execute(
        "UPDATE sales SET paid_on=? WHERE booster=? AND paid_on IS NULL AND status<>'cancelado' "
        "AND paid>0 AND COALESCE(payable_hidden,0)=0",
        (date.today().isoformat(), booster),
    )
    c.commit()
    c.close()


def remove_payable(booster=None):
    """Tira da lista 'A pagar' sem apagar vendas e sem marcar como pago.
    booster=None remove todos."""
    sql = ("UPDATE sales SET payable_hidden=1 WHERE booster<>'' AND paid_on IS NULL "
           "AND status<>'cancelado' AND paid>0")
    args = []
    if booster:
        sql += " AND booster=?"
        args.append(booster)
    c = conn()
    c.execute(sql, args)
    c.commit()
    c.close()


HIDDEN_WHERE = ("payable_hidden=1 AND booster<>'' AND paid_on IS NULL "
                "AND status<>'cancelado' AND paid>0")


def restore_payables():
    """Devolve à lista 'A pagar' o que foi removido."""
    c = conn()
    c.execute(f"UPDATE sales SET payable_hidden=0 WHERE {HIDDEN_WHERE}")
    c.commit()
    c.close()


def hidden_payables_count():
    c = conn()
    n = c.execute(f"SELECT COUNT(*) FROM sales WHERE {HIDDEN_WHERE}").fetchone()[0]
    c.close()
    return n


def backup_db():
    """Copia o banco para um arquivo datado ao lado do app e devolve o caminho."""
    from datetime import datetime
    dest = os.path.join(BASE, f"boosts-backup-{datetime.now():%Y%m%d-%H%M%S}.db")
    src = conn()
    dst = sqlite3.connect(dest)
    src.backup(dst)
    dst.close()
    src.close()
    return dest


def boosters_info():
    c = conn()
    names = {r[0] for r in c.execute("SELECT DISTINCT booster FROM sales WHERE booster<>''").fetchall()}
    names |= {r[0] for r in c.execute("SELECT DISTINCT seller FROM purchases WHERE COALESCE(seller,'')<>''").fetchall()}
    prices = {}
    for r in c.execute("SELECT booster, game, paid FROM sales "
                       "WHERE booster<>'' AND game<>'' AND paid>0 ORDER BY id").fetchall():
        prices.setdefault(r["booster"], {})[r["game"]] = r["paid"]  # o último pago vence
    c.close()
    return [{"name": n, "prices": prices.get(n, {})} for n in sorted(names, key=str.lower)]


def add_purchase(d):
    """Registra um boost que você comprou de um booster (fica pendente até virar venda)."""
    import uuid
    seller = (d.get("seller") or "").strip()
    game = norm_game(d.get("game"))
    price = num(d.get("price"))
    if not seller:
        raise ValueError("Informe o nome do booster.")
    if price <= 0:
        raise ValueError("Informe quanto você pagou.")
    order_id = (d.get("order_id") or "").strip() or f"manual-{uuid.uuid4().hex[:10]}"
    c = conn()
    if c.execute("SELECT 1 FROM purchases WHERE order_id=?", (order_id,)).fetchone():
        c.close()
        raise ValueError("Já existe uma compra com esse número de pedido.")
    c.execute(
        "INSERT INTO purchases (order_id, seller, game, price, status, date, sale_id) VALUES (?,?,?,?,?,?,NULL)",
        (order_id, seller, game, price, "pendente", d.get("date") or date.today().isoformat()),
    )
    c.commit()
    c.close()


def delete_purchase(order_id):
    c = conn()
    c.execute("DELETE FROM purchases WHERE order_id=? AND sale_id IS NULL", (order_id,))
    c.commit()
    c.close()


def pending_purchases():
    """Todos os pedidos de compra em Pending delivery no Eldorado (ligados a venda ou não),
    do mais recente para o mais antigo pela data/hora da compra."""
    c = conn()
    rows = c.execute(
        "SELECT p.order_id, p.seller, p.game, p.price, p.date, p.sale_id, s.client AS client "
        "FROM purchases p LEFT JOIN sales s ON s.id = p.sale_id "
        "WHERE (lower(COALESCE(p.status,'')) LIKE '%pending%' OR lower(COALESCE(p.status,''))='pendente') "
        "ORDER BY COALESCE(p.ts, p.date) DESC, p.order_id DESC LIMIT 300").fetchall()
    c.close()
    return [dict(r) for r in rows]


def available_purchases():
    c = conn()
    rows = c.execute(
        "SELECT order_id, seller, game, price, date FROM purchases "
        "WHERE sale_id IS NULL "
        "AND (lower(COALESCE(status,'')) LIKE '%pending%' OR lower(COALESCE(status,''))='pendente') "
        "ORDER BY COALESCE(ts, date) DESC, order_id DESC LIMIT 300").fetchall()
    c.close()
    return [dict(r) for r in rows]


def assign_purchase(sale_id, order_id):
    """Liga um pedido de compra a uma venda: booster, valor pago e marca o pedido como usado.
    Se o pedido ja estava em outra venda, NAO tira de la: e outro pagamento pro mesmo booster.
    Usa uma compra livre igual (mesmo booster e jogo) se tiver, senao cria um pagamento novo."""
    import uuid
    c = conn()
    p = c.execute("SELECT seller, price, game, sale_id FROM purchases WHERE order_id=?",
                  (order_id,)).fetchone()
    if not p:
        c.close()
        raise ValueError("Esse pedido de compra não existe.")
    if not c.execute("SELECT 1 FROM sales WHERE id=?", (sale_id,)).fetchone():
        c.close()
        raise ValueError("Venda não encontrada.")
    if p["sale_id"] and int(p["sale_id"]) != int(sale_id):
        twin = c.execute(
            "SELECT order_id FROM purchases WHERE sale_id IS NULL AND lower(seller)=lower(?) "
            "AND COALESCE(game,'')=COALESCE(?,'') AND abs(price-?)<0.01 AND (lower(COALESCE(status,'')) LIKE '%pending%' "
            "OR lower(COALESCE(status,''))='pendente') ORDER BY COALESCE(ts, date) DESC LIMIT 1",
            (p["seller"], p["game"], p["price"])).fetchone()
        if twin:
            order_id = twin["order_id"]
        else:
            order_id = f"manual-dup-{uuid.uuid4().hex[:10]}"
            c.execute("INSERT INTO purchases (order_id, seller, game, price, status, date, sale_id) "
                      "VALUES (?,?,?,?,?,?,NULL)",
                      (order_id, p["seller"], p["game"], p["price"], "pendente", date.today().isoformat()))
        p = c.execute("SELECT seller, price, game, sale_id FROM purchases WHERE order_id=?",
                      (order_id,)).fetchone()
    # se a venda ja tinha outra compra ligada, essa outra volta a ficar livre (copia de pagamento solta e apagada)
    c.execute("DELETE FROM purchases WHERE sale_id=? AND order_id<>? AND order_id LIKE 'manual-dup-%'",
              (sale_id, order_id))
    c.execute("UPDATE purchases SET sale_id=NULL WHERE sale_id=? AND order_id<>?", (sale_id, order_id))
    c.execute("UPDATE sales SET booster=?, paid=?, paid_on=NULL, payable_hidden=0 WHERE id=?",
              (p["seller"], p["price"], sale_id))
    c.execute("UPDATE purchases SET sale_id=? WHERE order_id=?", (sale_id, order_id))
    c.commit()
    c.close()


def quick_buy(sale_id, d):
    """Cadastra a compra do booster e já liga à venda, em um passo só."""
    import uuid
    seller = (d.get("seller") or "").strip()
    if not seller:
        raise ValueError("Informe o nome do booster.")
    c = conn()
    sale = c.execute("SELECT game FROM sales WHERE id=?", (sale_id,)).fetchone()
    c.close()
    if not sale:
        raise ValueError("Venda não encontrada.")
    game = norm_game(d.get("game")) or sale["game"] or ""
    price = num(d.get("price")) or last_paid(seller, game)
    if price <= 0:
        raise ValueError("Informe quanto você pagou ao booster.")
    order_id = (d.get("order_id") or "").strip() or f"manual-{uuid.uuid4().hex[:10]}"
    c = conn()
    if c.execute("SELECT 1 FROM purchases WHERE order_id=?", (order_id,)).fetchone():
        c.close()
        raise ValueError("Já existe uma compra com esse número de pedido.")
    c.execute(
        "INSERT INTO purchases (order_id, seller, game, price, status, date, sale_id) VALUES (?,?,?,?,?,?,NULL)",
        (order_id, seller, game, price, "pendente", date.today().isoformat()),
    )
    if game and not sale["game"]:
        c.execute("UPDATE sales SET game=?, fee_pct=? WHERE id=?", (game, fee_for(game), sale_id))
    c.commit()
    c.close()
    assign_purchase(sale_id, order_id)


def payables():
    c = conn()
    rows = c.execute("""
        SELECT booster, ROUND(SUM(paid), 2) AS total, COUNT(*) AS n FROM sales
        WHERE booster<>'' AND paid_on IS NULL AND status<>'cancelado' AND paid>0
          AND COALESCE(payable_hidden,0)=0
        GROUP BY booster ORDER BY total DESC""").fetchall()
    c.close()
    return [dict(r) for r in rows]


NO_PASSER = "(sem repassador)"


def passer_stats(rows, rate):
    """Conta de cada repassador: quantos boosts passou e quanto lucro eles deram.
    Mesma regra dos cards: cancelado não conta como venda, mas o que foi pago ao booster entra como prejuízo."""
    g = {n: None for n in PASSERS}  # repassadores fixos aparecem mesmo zerados
    for r in rows:
        k = r["passer"] or NO_PASSER
        d = g.get(k)
        if d is None:
            d = g[k] = {"name": k, "count": 0, "done": 0, "pending": 0, "canceled": 0, "sold": 0.0,
                        "fee": 0.0, "refund": 0.0, "paid": 0.0, "profit_usd": 0.0}
        if r["status"] == "cancelado":
            d["canceled"] += 1
        else:
            d["count"] += 1
            d["sold"] += r["sold"]
            d["fee"] += r["fee"]
            d["refund"] += r["refund"]
            if r["status"] == "feito":
                d["done"] += 1
            elif r["status"] == "pendente":
                d["pending"] += 1
        d["paid"] += r["paid"]
        d["profit_usd"] += r["profit_usd"]
    out = []
    for k, d in g.items():
        if d is None:
            d = {"name": k, "count": 0, "done": 0, "pending": 0, "canceled": 0, "sold": 0.0,
                 "fee": 0.0, "refund": 0.0, "paid": 0.0, "profit_usd": 0.0}
        for f in ("sold", "fee", "refund", "paid", "profit_usd"):
            d[f] = round(d[f], 2)
        d["profit_brl"] = round(d["profit_usd"] * rate, 2)
        d["avg_profit"] = round(d["profit_usd"] / d["count"], 2) if d["count"] else 0
        d["margin"] = round(d["profit_usd"] / d["sold"] * 100, 1) if d["sold"] else 0
        out.append(d)
    out.sort(key=lambda x: (x["name"] == NO_PASSER, -x["profit_usd"]))
    return out


def mark_done_paid():
    """venda marcada como feita ja conta o booster como pago (nao tem mais lista 'a pagar').
    se nao precisou pagar, edita a venda e poe 0 no pago ao booster"""
    c = conn()
    today = date.today().isoformat()
    c.execute("UPDATE sales SET paid_on=CASE WHEN date<? THEN date ELSE ? END "
              "WHERE status='feito' AND paid>0 AND paid_on IS NULL", (today, today))
    c.commit()
    c.close()


def period_profit(rate):
    """lucro de hoje, da semana (desde segunda) e do mes, sem olhar os filtros da tabela.
    mesma regra dos cards: cancelado nao conta venda mas o pago ao booster entra como prejuizo"""
    today = date.today()
    starts = {"today": today, "week": today - timedelta(days=today.weekday()), "month": today.replace(day=1)}
    c = conn()
    rows = [calc(r, rate) for r in c.execute("SELECT * FROM sales WHERE date>=? AND date<=?",
                                            (min(starts.values()).isoformat(), today.isoformat())).fetchall()]
    c.close()
    out = {}
    for k, st in starts.items():
        sel = [r for r in rows if r["date"] >= st.isoformat()]
        usd = round(sum(r["profit_usd"] for r in sel), 2)
        out[k] = {"count": sum(1 for r in sel if r["status"] != "cancelado"),
                  "pending": sum(1 for r in sel if r["status"] == "pendente"),
                  "profit_usd": usd, "profit_brl": round(usd * rate, 2), "from": st.isoformat()}
    return out


def list_sales(q):
    mark_done_paid()
    try:
        rate = float((q.get("rate") or "5.5").replace(",", "."))
        if rate <= 0:
            rate = 5.5
    except ValueError:
        rate = 5.5
    where, args = [], []

    if q.get("q"):
        where.append("(client LIKE ? OR booster LIKE ? OR notes LIKE ? OR order_id LIKE ? OR game LIKE ?)")
        args += [f"%{q['q']}%"] * 5
    if q.get("game"):
        where.append("game=?")
        args.append(q["game"])
    if q.get("status"):
        where.append("status=?")
        args.append(q["status"])
    passer_filter(q.get("passer"), where, args)

    today = date.today()
    period = q.get("period")
    if period == "today":
        where.append("date=?")
        args.append(today.isoformat())
    elif period == "week":  # semana corrente, de segunda ate hoje
        where.append("date>=?")
        args.append((today - timedelta(days=today.weekday())).isoformat())
    elif period == "month":
        where.append("substr(date,1,7)=?")
        args.append(today.isoformat()[:7])

    sql = "SELECT * FROM sales"
    if where:
        sql += " WHERE " + " AND ".join(where)
    sql += " ORDER BY date DESC, id DESC"

    c = conn()
    sales = [calc(r, rate) for r in c.execute(sql, args).fetchall()]
    logs = {}
    for r in c.execute("SELECT sale_id, old, new, ts FROM passer_log ORDER BY id DESC"):
        logs.setdefault(r["sale_id"], []).append({"old": r["old"], "new": r["new"], "ts": r["ts"]})
    for x in sales:
        x["plog"] = logs.get(x["id"], [])
    games = [r[0] for r in c.execute(
        "SELECT DISTINCT game FROM sales WHERE game<>'' ORDER BY game").fetchall()]
    c.close()

    summary = {"count": 0, "sold": 0, "fee": 0, "refund": 0,
               "paid": 0, "profit_usd": 0, "profit_brl": 0}
    by_game, by_booster, by_passer = {}, {}, {}
    for s in sales:
        if s["status"] == "cancelado":
            # venda cancelada não entra em "Vendas"/"Vendido" (já não entra no recebido);
            # o que foi pago ao booster continua contando como prejuízo
            summary["paid"] += s["paid"]
            summary["profit_usd"] += s["profit_usd"]
            summary["profit_brl"] += s["profit_brl"]
            g = s["game"] or "(sem jogo)"
            by_game[g] = by_game.get(g, 0) + s["profit_usd"]
            b = s["booster"] or "(sem booster)"
            by_booster[b] = by_booster.get(b, 0) + s["profit_usd"]
            pp = s["passer"] or "(sem repassador)"
            by_passer[pp] = by_passer.get(pp, 0) + s["profit_usd"]
            continue
        summary["count"] += 1
        summary["sold"] += s["sold"]
        summary["fee"] += s["fee"]
        summary["refund"] += s["refund"]
        summary["paid"] += s["paid"]
        summary["profit_usd"] += s["profit_usd"]
        summary["profit_brl"] += s["profit_brl"]
        g = s["game"] or "(sem jogo)"
        by_game[g] = by_game.get(g, 0) + s["profit_usd"]
        b = s["booster"] or "(sem booster)"
        by_booster[b] = by_booster.get(b, 0) + s["profit_usd"]
        pp = s["passer"] or "(sem repassador)"
        by_passer[pp] = by_passer.get(pp, 0) + s["profit_usd"]
    for k in summary:
        summary[k] = round(summary[k], 2)

    return {
        "sales": sales,
        "summary": summary,
        "boosters": boosters_info(),
        "purchases": available_purchases(),
        "pending_purchases": pending_purchases(),
        "fees": load_config().get("fees", {}),
        "by_game": sorted([[k, round(v, 2)] for k, v in by_game.items()], key=lambda x: -x[1]),
        "by_booster": sorted([[k, round(v, 2)] for k, v in by_booster.items()], key=lambda x: -x[1]),
        "by_passer": sorted([[k, round(v, 2)] for k, v in by_passer.items()], key=lambda x: -x[1]),
        "passers": passer_stats(sales, rate),
        "periods": period_profit(rate),
        "photos": passer_photos(),
        "games": games,
    }


# ---------------------------------------------------------------- histórico
WEEKDAYS = ["Seg", "Ter", "Qua", "Qui", "Sex", "Sáb", "Dom"]


def parse_rate(v):
    try:
        r = float(str(v or "5.5").replace(",", "."))
        return r if r > 0 and math.isfinite(r) else 5.5
    except ValueError:
        return 5.5


def _d(x):
    try:
        return date.fromisoformat(str(x)[:10])
    except ValueError:
        return None


def _hist_range(q):
    """Período do histórico. '30d' = hoje e os 29 dias anteriores (30 dias corridos)."""
    today = date.today()
    r = q.get("range") or "30d"
    if r in ("7d", "30d", "90d"):
        n = int(r[:-1])
        return r, today - timedelta(days=n - 1), today
    if r == "month":
        return r, today.replace(day=1), today
    if r == "lastmonth":
        end = today.replace(day=1) - timedelta(days=1)
        return r, end.replace(day=1), end
    if r == "year":
        return r, date(today.year, 1, 1), today
    if r == "custom":
        try:
            s = date.fromisoformat(q["from"]) if q.get("from") else None
            e = date.fromisoformat(q["to"]) if q.get("to") else today
        except ValueError:
            raise ValueError("Data inválida no período personalizado.")
        if s and s > e:
            s, e = e, s
        return r, s, e
    return "all", None, None


def _hist_fetch(c, s, e, mode, game, booster, only_status=None, passer=""):
    where, args = [], []
    if s:
        where.append("date>=?")
        args.append(s.isoformat())
    if e:
        where.append("date<=?")
        args.append(e.isoformat())
    if only_status:
        where.append("status=?")
        args.append(only_status)
    elif mode == "feito":
        where.append("status='feito'")
    elif mode == "ativos":
        where.append("status IN ('feito','pendente')")
    if game:
        where.append("game=?")
        args.append(game)
    if booster:
        where.append("booster=?")
        args.append(booster)
    passer_filter(passer, where, args)
    sql = "SELECT * FROM sales" + (" WHERE " + " AND ".join(where) if where else "") + " ORDER BY date DESC, id DESC"
    return c.execute(sql, args).fetchall()


def _hist_params(q):
    preset, s, e = _hist_range(q)
    mode = q.get("mode") if q.get("mode") in ("feito", "ativos", "todos") else "feito"
    return {"preset": preset, "s": s, "e": e, "mode": mode, "rate": parse_rate(q.get("rate")),
            "game": norm_game(q.get("game") or ""), "booster": (q.get("booster") or "").strip(),
            "passer": (q.get("passer") or "").strip()}


def _hist_rows(q):
    p = _hist_params(q)
    c = conn()
    p["rows"] = [calc(r, p["rate"]) for r in _hist_fetch(c, p["s"], p["e"], p["mode"], p["game"], p["booster"], passer=p["passer"])]
    c.close()
    return p


def _sum(rows):
    t = {"count": 0, "sold": 0.0, "fee": 0.0, "refund": 0.0, "paid": 0.0, "profit_usd": 0.0, "profit_brl": 0.0}
    for r in rows:
        if r["status"] != "cancelado":  # mesma regra dos cards da tela de vendas
            t["count"] += 1
            t["sold"] += r["sold"]
            t["fee"] += r["fee"]
            t["refund"] += r["refund"]
        t["paid"] += r["paid"]
        t["profit_usd"] += r["profit_usd"]
        t["profit_brl"] += r["profit_brl"]
    return {k: (v if k == "count" else round(v, 2)) for k, v in t.items()}


def _group(rows, keyfn):
    g = {}
    for r in rows:
        k = keyfn(r)
        if k is None:
            continue
        d = g.setdefault(k, {"count": 0, "sold": 0.0, "profit": 0.0})
        if r["status"] != "cancelado":
            d["count"] += 1
            d["sold"] += r["sold"]
        d["profit"] += r["profit_usd"]
    return g


def _items(g, rate, key="name", order="profit"):
    out = [{key: k, "count": v["count"], "sold": round(v["sold"], 2), "profit": round(v["profit"], 2),
            "profit_brl": round(v["profit"] * rate, 2)} for k, v in g.items()]
    out.sort(key=lambda x: (-x["profit"], -x["count"]) if order == "profit" else x[key], reverse=False)
    return out


def history(q):
    p = _hist_rows(q)
    rows, s, e, mode, rate = p["rows"], p["s"], p["e"], p["mode"], p["rate"]
    c = conn()
    pending = []
    if mode == "feito":
        pending = [calc(r, rate) for r in _hist_fetch(c, s, e, mode, p["game"], p["booster"], "pendente", p["passer"])]
    prev = None
    if s and e:
        n = (e - s).days + 1
        prev = _sum([calc(r, rate) for r in _hist_fetch(c, s - timedelta(days=n), s - timedelta(days=1),
                                                          mode, p["game"], p["booster"], passer=p["passer"])])
    games = [r[0] for r in c.execute("SELECT DISTINCT game FROM sales WHERE COALESCE(game,'')<>'' ORDER BY game")]
    boosters = [r[0] for r in c.execute("SELECT DISTINCT booster FROM sales WHERE COALESCE(booster,'')<>'' "
                                        "ORDER BY booster COLLATE NOCASE")]
    c.close()

    summ = _sum(rows)
    dates = [d for d in (_d(r["date"]) for r in rows) if d]
    start = s or (min(dates) if dates else None)
    end = e or (max(dates) if dates else None)
    span = (end - start).days + 1 if start and end else 0
    group = "month" if span > 92 else "day"
    g = _group(rows, lambda r: (r["date"][:10] if group == "day" else r["date"][:7]) if _d(r["date"]) else None)
    zero = {"count": 0, "sold": 0.0, "profit": 0.0}
    series, cum = [], 0.0
    if start and end:
        if group == "day":
            keys, d = [], start
            while d <= end:
                keys.append(d.isoformat())
                d += timedelta(days=1)
        else:
            keys, (y, m) = [], (start.year, start.month)
            while (y, m) <= (end.year, end.month):
                keys.append(f"{y:04d}-{m:02d}")
                y, m = (y + 1, 1) if m == 12 else (y, m + 1)
        for k in keys:
            it = g.get(k, zero)
            cum += it["profit"]
            series.append({"k": k, "count": it["count"], "sold": round(it["sold"], 2),
                           "profit": round(it["profit"], 2), "cum": round(cum, 2)})

    wd = [{"name": n, "count": 0, "sold": 0.0, "profit": 0.0} for n in WEEKDAYS]
    for r in rows:
        dd = _d(r["date"])
        if dd:
            w = wd[dd.weekday()]
            if r["status"] != "cancelado":
                w["count"] += 1
                w["sold"] += r["sold"]
            w["profit"] += r["profit_usd"]
    for w in wd:
        w["sold"], w["profit"] = round(w["sold"], 2), round(w["profit"], 2)
        w["profit_brl"] = round(w["profit"] * rate, 2)

    by_game = _items(_group(rows, lambda r: r["game"] or "(sem jogo)"), rate)
    by_booster = _items(_group(rows, lambda r: r["booster"] or "(sem booster)"), rate)
    by_passer = _items(_group(rows, lambda r: r["passer"] or "(sem repassador)"), rate)
    by_month = _items(_group(rows, lambda r: r["date"][:7] if _d(r["date"]) else None), rate, key="k", order="key")
    by_month.sort(key=lambda x: x["k"], reverse=True)
    clients = _items(_group(rows, lambda r: r["client"] or "(sem nome)"), rate)[:8]
    active = [x for x in series if x["count"]]
    best_period = max(active, key=lambda x: x["profit"]) if active else None
    named = [b for b in by_booster if b["name"] != "(sem booster)"]

    cnt = summ["count"]
    delta = None
    if prev is not None and prev["profit_usd"]:
        delta = round((summ["profit_usd"] - prev["profit_usd"]) / abs(prev["profit_usd"]) * 100, 1)
    keep = ("id", "date", "client", "game", "booster", "passer", "sold", "fee_pct", "fee", "received", "refund", "paid",
            "profit_usd", "profit_brl", "status", "order_id", "notes")
    return {
        "range": {"preset": p["preset"], "from": start.isoformat() if start else "", "to": end.isoformat() if end else ""},
        "mode": mode, "rate": rate, "summary": summ, "prev": prev, "delta_pct": delta,
        "avg_ticket": round(summ["sold"] / cnt, 2) if cnt else 0,
        "avg_profit": round(summ["profit_usd"] / cnt, 2) if cnt else 0,
        "margin": round(summ["profit_usd"] / summ["sold"] * 100, 1) if summ["sold"] else 0,
        "group": group, "series": series, "by_game": by_game, "by_booster": by_booster, "by_passer": by_passer,
        "passers": passer_stats(rows, rate),
        "by_weekday": wd, "by_month": by_month, "top_clients": clients,
        "best_period": best_period, "best_game": by_game[0] if by_game else None,
        "best_booster": named[0] if named else None,
        "pending": {"count": len(pending), "profit_usd": round(sum(r["profit_usd"] for r in pending), 2),
                    "profit_brl": round(sum(r["profit_brl"] for r in pending), 2)},
        "games": games, "boosters": boosters,
        "rows_total": len(rows), "rows": [{k: r[k] for k in keep} for r in rows[:2000]],
    }


# ---------------------------------------------------------------- importação do .txt
def parse_num(s):
    s = s.strip(".,")
    if re.search(r",\d{1,2}$", s):  # 14,60 -> 14.60
        s = s.replace(".", "").replace(",", ".")
    else:
        s = s.replace(",", "")
    return float(s)


def guess_status(text):
    t = text.lower()
    if "sumiu" in t:
        return "sumiu"
    if "pendente" in t:
        return "pendente"
    if "reembolso" in t:
        return "reembolsado"
    return "feito"


def parse_import(text, day):
    items, unparsed = [], []
    for line in text.splitlines():
        if not line.strip():
            continue
        m = LINE_RE.match(line)
        if m:
            d = m.groupdict()
            booster = d["booster"].strip()
            try:
                paid = parse_num(d["paid"])
                sold = parse_num(d["sold"])
            except ValueError:
                unparsed.append(line.strip())
                continue
            rest = re.sub(r"=\s*limpo.*$", "", d["rest"], flags=re.IGNORECASE).strip()
        else:
            m = FALLBACK_RE.match(line)
            if not m:
                unparsed.append(line.strip())
                continue
            d = m.groupdict()
            booster, paid = "", 0.0
            try:
                sold = parse_num(d["sold"])
            except ValueError:
                unparsed.append(line.strip())
                continue
            rest = (d["mid"] + " " + re.sub(r"=\s*limpo.*$", "", d["rest"],
                                            flags=re.IGNORECASE)).strip()
        items.append({
            "date": day,
            "client": d["client"],
            "game": norm_game(d["game"]),
            "booster": booster,
            "sold": sold,
            "fee_pct": fee_for(d["game"]),
            "paid": paid,
            "refund": 0,
            "status": guess_status(rest),
            "notes": rest,
        })
    return items, unparsed


def import_text(text, day, passer=""):
    day = day or date.today().isoformat()
    passer = norm_passer(passer)
    items, unparsed = parse_import(text, day)
    inserted = duplicates = 0
    c = conn()
    for it in items:
        exists = c.execute(
            "SELECT 1 FROM sales WHERE date=? AND client=? AND sold=? AND booster=?",
            (it["date"], it["client"], it["sold"], it["booster"]),
        ).fetchone()
        if exists:
            duplicates += 1
            continue
        if passer:
            it["passer"] = passer
        cur = c.execute(
            f"INSERT INTO sales ({','.join(it)}) VALUES ({','.join('?' for _ in it)})",
            list(it.values()),
        )
        log_passer(c, cur.lastrowid, "", passer)
        inserted += 1
    c.commit()
    c.close()
    return {"inserted": inserted, "duplicates": duplicates, "unparsed": unparsed}


def export_csv(q):
    return sales_csv(list_sales(q)["sales"])


def sales_csv(data):
    buf = io.StringIO()
    cols = ["date", "client", "game", "booster", "passer", "sold", "fee_pct", "fee", "received",
            "refund", "paid", "profit_usd", "profit_brl", "status", "notes"]
    w = csv.writer(buf, delimiter=";")
    w.writerow(cols)
    def cell(v):
        if isinstance(v, float):
            return f"{v:.2f}".replace(".", ",")  # Excel pt-BR com ";" espera vírgula decimal
        if isinstance(v, str) and v and v[0] in "=+-@":
            return "'" + v  # evita fórmula injetada por nome de cliente
        return v
    for r in data:
        w.writerow([cell(r[c]) for c in cols])
    return buf.getvalue().encode("utf-8-sig")


def sales_txt(data):
    # mesmo jeito do bloco de notas: cliente - > vendeu por $ x booster pagamos $ y - jogo - status = limpo $ z
    def m(v):
        return f"{v:.2f}"
    st = {"feito": "feito", "pendente": "pendente", "sumiu": "cliente sumiu",
          "reembolsado": "reembolsado", "cancelado": "cancelado"}
    out, day = [], None
    tot_v = tot_p = tot_l = 0.0
    for r in sorted(data, key=lambda r: (r.get("date") or "", r.get("id") or 0)):
        d = r.get("date") or ""
        if d != day:
            if out:
                out.append("")
            day = d
            try:
                out.append(f"--- {d[8:10]}/{d[5:7]}/{d[:4]} ---")
            except Exception:
                out.append(f"--- {d} ---")
        b = (r.get("booster") or "").strip()
        if not b or b == "(sem booster)":
            bt = "sem booster"
        else:
            bt = f"{b} pagamos $ {m(r['paid'])}"
        line = f"{r['client']} - > vendeu por $ {m(r['sold'])} {bt} - {(r.get('game') or 'sem jogo').lower()} - {st.get(r['status'], r['status'])}"
        if r.get("refund"):
            line += f" (reembolso $ {m(r['refund'])})"
        line += f" = limpo $ {m(r['profit_usd'])}"
        nota = " ".join(re.sub(r"Eldorado\s*#[\w-]+", "", r.get("notes") or "").split()).strip(" -")
        if nota:
            line += " - " + nota
        out.append(line)
        if r["status"] != "cancelado":
            tot_v += r["sold"]
        tot_p += r["paid"]
        tot_l += r["profit_usd"]
    out += ["", f"total: {len(data)} pedidos - vendido $ {m(tot_v)} - pago booster $ {m(tot_p)} - limpo $ {m(tot_l)}", ""]
    return "\r\n".join(out).encode("utf-8-sig")


def save_txt(kind, qs):
    # a janela do app (pywebview) nao baixa arquivo, entao salva direto em Downloads e abre
    q = {k: v[0] for k, v in parse_qs(qs or "").items()}
    rows = _hist_rows(q)["rows"] if kind == "hist" else list_sales(q)["sales"]
    pasta = os.path.join(os.path.expanduser("~"), "Downloads")
    if not os.path.isdir(pasta):
        pasta = os.path.expanduser("~")
    nome = ("historico" if kind == "hist" else "clientes_boost") + datetime.now().strftime("_%Y-%m-%d_%H%M") + ".txt"
    alvo = os.path.join(pasta, nome)
    with open(alvo, "wb") as f:
        f.write(sales_txt(rows))
    try:
        os.startfile(str(alvo))
    except Exception:
        pass
    return str(alvo)


# ---------------------------------------------------------------- interface
HTML = r"""<!doctype html>
<html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Controle de Boosts</title><link rel="icon" type="image/png" href="data:image/png;base64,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">
<style>
@font-face{font-family:'Space Grotesk';font-style:normal;font-weight:400 700;font-display:swap;src:url(data:font/woff2;base64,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) format('woff2')}
@font-face{font-family:'JetBrains Mono';font-style:normal;font-weight:400 700;font-display:swap;src:url(data:font/woff2;base64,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) format('woff2')}
:root{--bg:#0a0d10;--surface:#0f1317;--surface2:#151b21;--line:#1f2830;--text:#dfe7ee;--muted:#7b8994;--gold:#3ec5ff;--pos:#2fd49a;--neg:#ff5c5c;--warn:#f5c542;--yel:#facc15;--mono:"JetBrains Mono",Consolas,monospace}
*{box-sizing:border-box}
html{color-scheme:dark}
body{font-family:'Space Grotesk','Segoe UI',Arial,sans-serif;margin:0;background:var(--bg);color:var(--text);font-size:13px;-webkit-font-smoothing:antialiased}
header{position:sticky;top:0;z-index:5;background:rgba(10,13,16,.96);backdrop-filter:blur(6px);border-bottom:1px solid var(--line);padding:6px 20px;display:flex;align-items:center;gap:16px}
header h2{margin:0;font-size:14px;font-weight:600;letter-spacing:.01em;white-space:nowrap}
.conn{font-size:11px;color:var(--neg)}
.views{display:flex;gap:2px;margin-left:auto}
label.rate{flex-direction:row;align-items:center;gap:8px;white-space:nowrap}
label.rate input{width:76px}
main{padding:10px 20px 24px;max-width:1700px;margin:0 auto}
.panel{background:var(--surface);border:1px solid var(--line);border-radius:10px}
.pos{color:var(--pos)!important}.neg{color:var(--neg)!important}
.small{font-size:12px;color:var(--muted);margin:6px 0}
.sub{color:var(--muted);font-size:11.5px}
label{font-size:10.5px;color:var(--muted);display:flex;flex-direction:column;gap:3px;text-transform:uppercase;letter-spacing:.04em;min-width:0}
label input,label select{width:100%}
input,select,button,textarea{font:inherit;font-size:12.5px;text-transform:none;letter-spacing:0;background:var(--surface2);color:var(--text);border:1px solid var(--line);border-radius:6px;padding:5px 8px;height:30px;min-width:0}
textarea{height:auto}
option{background:#151b21;color:var(--text)}
input::placeholder{color:#56636e}
input:focus,select:focus,textarea:focus{outline:none;border-color:var(--gold);box-shadow:0 0 0 3px rgba(62,197,255,.15)}
input[type=number]{appearance:textfield;-moz-appearance:textfield}
input[type=number]::-webkit-inner-spin-button,input[type=number]::-webkit-outer-spin-button{-webkit-appearance:none;margin:0}
input[type=date]::-webkit-calendar-picker-indicator{filter:invert(.65);cursor:pointer}
button{cursor:pointer;transition:background .15s;white-space:nowrap}
button:hover{background:#1a222a}
button.primary{background:var(--gold);border-color:var(--gold);color:#15181c;font-weight:600}
button.primary:hover{background:#6fd4ff}
button.sm{height:24px;padding:2px 9px;font-size:11.5px}

/* cards */
.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(130px,1fr));gap:8px;margin-bottom:6px}
.card{padding:7px 12px 7px 15px;position:relative;overflow:hidden;color:var(--muted);font-size:11px}
.card::before{content:"";position:absolute;left:0;top:0;bottom:0;width:3px;background:var(--line)}
.card:nth-child(6)::before,.card:nth-child(7)::before{background:var(--gold)}
.card b{display:block;font-size:17px;font-weight:600;margin-top:1px;color:var(--text);font-variant-numeric:tabular-nums;letter-spacing:-.01em;white-space:nowrap}
.stats{display:flex;flex-wrap:wrap;gap:0 24px;font-size:11.5px;color:var(--muted);margin:0 2px 8px}
.stats>div{display:flex;flex-wrap:wrap;align-items:baseline}
.stats>div>.sub{margin-right:6px;white-space:nowrap}
.stats b{color:var(--text);font-weight:500;font-variant-numeric:tabular-nums}
.stats span.i{margin-right:12px;white-space:nowrap}

/* formulário de venda */
form.f{display:grid;grid-template-columns:repeat(12,minmax(0,1fr));gap:7px 10px;padding:9px 12px;margin-bottom:8px;align-items:end}
form.f.editing{border-color:var(--gold);box-shadow:0 0 0 1px rgba(62,197,255,.35)}
.c1{grid-column:span 1}.c2{grid-column:span 2}.c3{grid-column:span 3}.c4{grid-column:span 4}
.frow3{grid-column:1/-1;display:flex;align-items:center;justify-content:space-between;gap:8px 16px;flex-wrap:wrap;border-top:1px solid var(--line);padding-top:7px}
.fbtn{display:flex;gap:6px}
.fbtn .primary{min-width:130px}
.preview{display:flex;gap:4px 20px;flex-wrap:wrap;align-items:baseline;font-size:12px;color:var(--muted)}
.preview b{color:var(--text);font-variant-numeric:tabular-nums}
.preview .ed{color:var(--gold);font-weight:600}
/* edicao em janela: so aparece ao clicar no lapis */
.modal{position:fixed;inset:0;z-index:50;background:rgba(0,0,0,.6);display:flex;align-items:flex-start;justify-content:center;padding:70px 16px 16px;overflow:auto}
.modal[hidden]{display:none}
.modal form.f{grid-template-columns:repeat(4,minmax(0,1fr));width:min(720px,100%);margin:0;box-shadow:0 12px 40px rgba(0,0,0,.5)}
.modal form.f .c1,.modal form.f .c2{grid-column:span 1}.modal form.f .c3{grid-column:span 2}.modal form.f .c4{grid-column:span 3}
.mhead{grid-column:1/-1;display:flex;align-items:center;justify-content:space-between;font-size:13px;color:var(--muted);border-bottom:1px solid var(--line);padding-bottom:6px}
.mhead b{color:var(--text)}
@media (max-width:620px){.modal form.f{grid-template-columns:repeat(2,minmax(0,1fr))}.modal form.f .c3,.modal form.f .c4{grid-column:1/-1}}

/* compras pendentes + a pagar lado a lado */
.duo{display:grid;grid-template-columns:1fr;gap:8px;margin-bottom:8px;align-items:start}
.pbox{padding:7px 12px 8px}
.ptitle{display:flex;justify-content:space-between;align-items:center;gap:8px;font-size:10.5px;text-transform:uppercase;letter-spacing:.06em;color:var(--muted);min-height:24px;margin-bottom:3px}
.ptitle b{color:var(--text);letter-spacing:0;text-transform:none;font-size:12px;font-variant-numeric:tabular-nums}
.pform{display:flex;gap:6px;align-items:flex-end;margin-bottom:4px}
.pform label{flex:1 1 80px}
.pform label.grow{flex:2 1 120px}
.plist{max-height:174px;overflow-y:auto;margin:0 -6px;padding:0 6px}
.prow{display:flex;justify-content:space-between;align-items:center;gap:8px;padding:2px 0;border-top:1px solid var(--line);min-height:29px}
.prow .nm{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.prow .rt{display:flex;align-items:center;gap:5px;flex:none}
.tag{font-size:10px;padding:0 6px;border-radius:9px;border:1px solid var(--line);color:var(--muted);margin-left:4px}
.tag.ok{color:var(--pos);border-color:rgba(63,182,139,.4)}
.tag.warn{color:var(--warn);border-color:rgba(224,169,59,.4)}
.empty{color:var(--muted);font-size:12px;padding:8px 0 4px;border-top:1px solid var(--line)}

/* abas + filtros numa barra só */
.toolbar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;background:var(--surface);border:1px solid var(--line);border-bottom:none;border-radius:10px 10px 0 0;padding:0 10px 0 4px}
.tabs{display:flex;overflow-x:auto}
.ptabs{border-left:1px solid var(--line);padding-left:6px;margin-left:4px}
button.tab{background:none;border:none;border-bottom:2px solid transparent;border-radius:0;color:var(--muted);padding:8px 12px;height:auto;font-weight:600}
button.tab:hover{background:none;color:var(--text)}
button.tab.on{color:var(--gold);border-bottom-color:var(--gold)}
.views button.tab{padding:6px 12px}
.filters{display:flex;gap:6px;align-items:center;margin-left:auto;padding:5px 0;flex-wrap:wrap}
.filters input{width:200px}
.filters select{width:auto}
.wrap{overflow-x:auto;background:var(--surface);border:1px solid var(--line);border-radius:0 0 10px 10px}

/* tabela */
table{width:100%;border-collapse:collapse;font-size:12px}
th,td{padding:4px 8px;border-bottom:1px solid var(--line);text-align:left;vertical-align:middle;line-height:1.25}
th{background:var(--surface2);color:var(--muted);font-weight:600;font-size:10.5px;text-transform:uppercase;letter-spacing:.04em;white-space:nowrap}
tr:last-child td{border-bottom:none}
tbody tr:hover td{background:#121820}
td.n,th.n{text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}
td.w{white-space:nowrap}
td.clip{max-width:160px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
td.obs{max-width:240px}
.s2{display:block;font-size:10px;line-height:1.15;color:var(--muted);font-variant-numeric:tabular-nums}
.s2.cp{cursor:copy}
.st{display:inline-block;padding:0 8px;border-radius:10px;font-size:11px;border:1px solid currentColor}
.st-feito{color:var(--pos)}.st-pendente{color:var(--warn)}.st-sumiu,.st-reembolsado,.st-cancelado{color:var(--neg)}
td.act{white-space:nowrap;text-align:right;width:1%}
td.act button{width:26px;height:24px;padding:0;line-height:1;margin-left:3px}
button.done{color:var(--pos);border-color:rgba(63,182,139,.35)}
td select.bsel{width:100%;min-width:130px;max-width:190px;height:24px;padding:1px 6px;font-size:12px}
.bwrap{display:flex;gap:4px;align-items:center}
.bwrap input{height:24px;padding:1px 6px;font-size:12px}
.bwrap button{height:24px;padding:0 8px}

details{padding:8px 12px;margin-top:8px}
summary{cursor:pointer;color:var(--muted);text-transform:uppercase;font-size:11px;letter-spacing:.06em}

select.psel{width:96px;height:22px;padding:0 4px;font-size:12px}
select.psel.empty{color:var(--muted);border-style:dashed}
.pcell{display:flex;align-items:center;gap:3px}
.tcell{display:flex;align-items:center;gap:2px;max-width:150px}
a.trk{display:inline-flex;align-items:center;gap:5px;height:22px;padding:0 7px;border:1px solid rgba(88,166,255,.35);border-radius:6px;color:#58a6ff;text-decoration:none;font-size:12px;min-width:0;overflow:hidden}
a.trk span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
a.trk svg{flex:none}
a.trk:hover{background:rgba(88,166,255,.12);border-color:#58a6ff}
button.tadd{height:22px;padding:0 7px;font-size:11px;color:var(--muted);background:none;border:1px dashed var(--line);border-radius:6px}
button.tadd:hover{color:var(--text);border-color:var(--muted)}
button.tedit{height:22px;width:20px;padding:0;background:none;border:1px solid transparent;color:var(--muted);font-size:12px;line-height:1}
button.tedit:hover{color:var(--text);border-color:var(--line)}
#tbox{position:absolute;z-index:40;background:var(--surface2);border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-size:12px;width:340px;box-shadow:0 8px 24px rgba(0,0,0,.45)}
#tbox .ph{color:var(--muted);font-size:11px;margin-bottom:6px}
#tbox input{width:100%;height:26px;font-size:12px;box-sizing:border-box}
#tbox .tb{display:flex;gap:6px;justify-content:flex-end;margin-top:7px}
#tbox .tb button{height:24px;padding:0 10px;font-size:12px}
button.hist{height:22px;padding:0 4px;display:inline-flex;align-items:center;gap:2px;background:none;border:1px solid transparent;color:var(--muted);font-size:10px;line-height:1}
button.hist:hover{color:var(--text);border-color:var(--line)}
button.hist.first{color:var(--pos)}
button.hist.changed{color:#f0883e}
button.hist svg{width:13px;height:13px}
#plog{position:absolute;z-index:40;background:var(--surface2);border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-size:12px;min-width:250px;box-shadow:0 8px 24px rgba(0,0,0,.45)}
#plog[hidden]{display:none}
#plog .ph{color:var(--muted);font-size:11px;margin-bottom:4px;display:flex;justify-content:space-between;gap:12px}
#plog .pr{display:flex;justify-content:space-between;gap:14px;padding:3px 0;border-top:1px solid var(--line)}
#plog .pr span:last-child{color:var(--muted);font-variant-numeric:tabular-nums;white-space:nowrap}
/* histórico */
.hbar{display:flex;flex-wrap:wrap;align-items:center;gap:6px 14px;padding:6px 10px;margin-bottom:8px}
.hseg{display:flex;gap:4px;flex-wrap:wrap}
button.seg{height:26px;padding:0 10px;background:none;border:1px solid transparent;color:var(--muted);font-weight:600}
button.seg:hover{background:var(--surface2);color:var(--text)}
button.seg.on{color:var(--gold);border-color:rgba(62,197,255,.6);background:rgba(62,197,255,.08)}
.hcustom{font-size:12px;color:var(--muted);display:flex;align-items:center;gap:6px}
.hcustom input{width:134px}
.hc .card::before{background:var(--line)}
.hc .card:nth-child(-n+2)::before{background:var(--gold)}
.card small{display:block;font-size:10.5px;margin-top:1px;white-space:nowrap}
.pcards .card{cursor:pointer}
.pcards .card:hover{border-color:var(--muted)}
.pcards .card.on{border-color:var(--gold)}
.pcards .card small{white-space:normal}
.hp{padding:7px 12px 9px}
.hgrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(270px,1fr));gap:8px;margin:8px 0}
.bl{padding:3px 0}
.blt{display:flex;justify-content:space-between;gap:8px;font-size:12px}
.blt .nm{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.blt b{font-variant-numeric:tabular-nums;white-space:nowrap}
.blb{height:4px;background:var(--surface2);border-radius:2px;margin-top:3px;overflow:hidden}
.blb i{display:block;height:100%;background:var(--pos);border-radius:2px}
.blb i.n{background:var(--neg)}
#h_chart svg{display:block;width:100%}
#h_chart text{fill:var(--muted);font-size:10px;font-family:inherit}
#h_chart text.tg{fill:var(--gold)}
.bp{fill:var(--pos)}.bn{fill:var(--neg)}
.gl{stroke:var(--line);stroke-width:1}.gl.z{stroke:#2b3640}
.cl{fill:none;stroke:var(--gold);stroke-width:1.5;stroke-linejoin:round}
.hv{fill:transparent}.hv:hover{fill:rgba(255,255,255,.07)}
.lg{display:inline-block;width:9px;height:9px;border-radius:2px;margin:0 4px 0 12px;vertical-align:-1px}
.lg.b{background:var(--pos)}.lg.l{background:var(--gold)}
#h_months{overflow-x:auto}
.mt{width:100%;font-size:12px;border-collapse:collapse}
.mt th{font-size:10px;color:var(--muted);text-align:right;font-weight:600;text-transform:uppercase}
.mt th:first-child,.mt td:first-child{text-align:left}
.mt th,.mt td{white-space:nowrap}
.mt td{padding:3px 0;border-top:1px solid var(--line);text-align:right;font-variant-numeric:tabular-nums}
.pwrap{overflow-x:auto}
.gico{width:20px;height:20px;border-radius:4px;vertical-align:middle;display:block}
td.gc{width:28px}
.pt th,.pt td{padding-left:14px}
.pt th:first-child,.pt td:first-child{padding-left:0}
.pt tr.tot td{font-weight:600;border-top:2px solid var(--line)}
.hfull{grid-column:1/-1}

/* integração */
.integ h3{margin:0 0 6px;font-size:14px}
.grid2{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px;margin:10px 0}
.row{display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.integ .box{padding:16px}

/* estilo novo: painel tecnico, cantos retos, numeros em mono */
body{font-size:13px;background:var(--bg)}
header{padding:0 20px;height:48px;border-bottom:1px solid var(--line);box-shadow:0 1px 0 rgba(62,197,255,.25)}
header h2{font-size:15px;font-weight:700;letter-spacing:-.01em;display:flex;align-items:center;gap:10px}
header h2 .logo{width:24px;height:24px;display:block}
.panel,.toolbar,.wrap{border-radius:4px}
.toolbar{border-radius:4px 4px 0 0}.wrap{border-radius:0 0 4px 4px}
input,select,button,textarea{border-radius:3px}
button{font-weight:600;letter-spacing:.01em}
button.primary{background:var(--gold);border-color:var(--gold);color:#04141c;font-weight:700}
button.primary:hover{background:#6fd4ff}
label,th,.ptitle,summary,.card{font-family:var(--mono);font-size:10px;letter-spacing:.06em}
.card{text-transform:uppercase;padding:9px 12px 9px 12px;border-radius:4px}
.card::before{left:0;right:0;top:0;bottom:auto;width:auto;height:2px}
.card b,.card small{text-transform:none}
.card b{font-family:var(--mono);font-size:18px;font-weight:700;letter-spacing:-.02em;margin-top:3px}
.card small{font-family:'Space Grotesk',sans-serif;letter-spacing:0;font-size:10.5px}
td.n,th.n,.s2,.mt td,.stats b,.preview b,.blt b,.ptitle b,#plog .pr span:last-child,.card b span{font-family:var(--mono);font-size:11.5px;letter-spacing:-.02em}
.s2{font-size:9.5px}
th{background:transparent;color:var(--muted);font-weight:600;border-bottom:1px solid #2a3540;padding-top:8px;padding-bottom:8px}
tbody tr:nth-child(even) td{background:rgba(255,255,255,.012)}
tbody tr:hover td{background:#121820}
button.tab{font-weight:600;letter-spacing:.01em}
.views{gap:0;align-self:stretch}
.views button.tab{padding:0 14px;height:100%;border-radius:0;border-bottom:2px solid transparent}
.views button.tab.on{border-bottom-color:var(--gold)}
.st{border-radius:3px;font-family:var(--mono);font-size:10px;text-transform:uppercase;letter-spacing:.05em;padding:1px 7px}
.recv{color:var(--yel);font-weight:600}
.paidv{color:var(--neg);font-weight:600}
td.obs{max-width:150px}
td select.bsel{min-width:120px;max-width:160px}
select.psel{width:88px}
td.act button{margin-left:2px}
a.trk{border-radius:3px;font-family:var(--mono);font-size:11px}
button.tadd{border-radius:3px}
.modal{background:rgba(3,6,9,.75)}
.modal form.f{border-radius:4px;border-color:var(--gold)}
#plog,#tbox{border-radius:4px;border-color:#2a3540}
.blb,.blb i{border-radius:0}
label input,label select,label textarea{font-family:'Space Grotesk','Segoe UI',sans-serif;font-size:12.5px;letter-spacing:0}
.mt td:first-child{font-family:'Space Grotesk','Segoe UI',sans-serif;font-size:12px;letter-spacing:0}
#h_months .mt td,#h_months .mt th{font-size:10.5px;padding-left:6px}

/* cards coloridos do topo */
.cards{gap:12px;margin-bottom:12px}
#pcards{grid-template-columns:repeat(5,minmax(0,1fr))}
#cards{grid-template-columns:repeat(7,minmax(0,1fr))}
.hc{grid-template-columns:repeat(4,minmax(0,1fr))}
.kc{background:var(--kc);border-radius:20px;padding:12px 14px;display:flex;align-items:center;gap:11px;min-width:0;color:#fff;position:relative;box-shadow:0 6px 18px color-mix(in srgb,var(--kc) 28%,transparent);font-family:'Space Grotesk','Segoe UI',sans-serif;transition:transform .12s,box-shadow .12s}
.kc.click{cursor:pointer}
.kc.click:hover{transform:translateY(-2px)}
.kc.on{box-shadow:0 0 0 3px #fff,0 6px 18px color-mix(in srgb,var(--kc) 40%,transparent)}
.kc .ki{flex:none;width:42px;height:42px;border-radius:50%;background:#fff;color:var(--kc);display:grid;place-items:center}
.kc .ki svg{width:20px;height:20px}
.kc .kt{min-width:0;display:flex;flex-direction:column}
.kc .kh{font-size:12px;font-weight:700;letter-spacing:0;text-transform:none;opacity:.95;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.kc b{font-family:'Space Grotesk','Segoe UI',sans-serif;font-size:20px;font-weight:700;letter-spacing:-.02em;line-height:1.15;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:#fff}
.kc b span{font-size:11.5px;font-weight:600;opacity:.85;font-family:inherit;letter-spacing:0}
.kc small{font-size:10.5px;opacity:.85;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-weight:500}
#cards .kc{padding:10px 12px;gap:9px}#cards .kc .ki{width:36px;height:36px}#cards .kc .ki svg{width:18px;height:18px}#cards .kc b{font-size:17px}
@media (max-width:1300px){#cards{grid-template-columns:repeat(4,minmax(0,1fr))}#pcards .kc b{font-size:17px}#pcards .kc .ki{width:36px;height:36px}#pcards .kc{gap:9px;padding:11px 12px}}
@media (max-width:1200px){#pcards{grid-template-columns:repeat(3,minmax(0,1fr))}}

/* layout estilo painel admin */
header{flex-wrap:wrap;height:auto;padding:0;gap:0;box-shadow:0 2px 12px rgba(0,0,0,.35);border-bottom:none}
header h2{padding:12px 28px;font-size:17px}
header h2 .logo{width:28px;height:28px}
header .conn{align-self:center}
header label.rate{margin-left:auto;padding:0 28px;align-self:center}
header .views{order:3;flex-basis:100%;margin:0;padding:0 20px;height:46px;background:var(--surface);border-top:1px solid var(--line);border-bottom:1px solid var(--line);gap:4px;display:flex;align-items:center;box-shadow:inset 0 -1px 0 var(--line)}
header .views button.tab{height:34px;padding:0 14px;border-radius:8px;border:none;display:inline-flex;align-items:center;gap:8px;font-size:13px;color:var(--muted)}
header .views button.tab svg{width:16px;height:16px}
header .views button.tab:hover{background:var(--surface2);color:var(--text)}
header .views button.tab.on{background:rgba(62,197,255,.14);color:var(--gold);border:none}
main{padding:18px 22px 32px}
.pagehead{display:flex;align-items:flex-end;justify-content:space-between;gap:12px;margin:2px 0 16px}
.pagehead h1{margin:0;font-size:22px;font-weight:700;letter-spacing:-.02em}
.crumb{font-size:12px;color:var(--muted)}
.crumb i{font-style:normal;margin:0 4px;opacity:.6}
.phsub{font-size:12px;color:var(--muted);background:var(--surface);border:1px solid var(--line);padding:5px 12px;border-radius:20px}
.panel,.toolbar,.wrap{border-radius:10px;background:var(--surface);box-shadow:0 2px 14px rgba(0,0,0,.28)}
.panel{margin-bottom:16px}
.cards{margin-bottom:16px}
.toolbar{border-radius:10px 10px 0 0;box-shadow:none;padding:4px 14px 4px 6px;border-bottom:1px solid var(--line)}
.wrap{border-radius:0 0 10px 10px;border-top:none;margin-bottom:16px}
.hp{padding:0 16px 14px}
.hp>.ptitle,.panel>.ptitle{margin:0 -16px 12px;padding:13px 16px;border-bottom:1px solid var(--line);font-family:'Space Grotesk','Segoe UI',sans-serif;font-size:14px;font-weight:700;letter-spacing:-.01em;text-transform:none;color:var(--text);min-height:0}
.panel:not(.hp)>.ptitle{margin:0;padding:13px 16px}
.ptitle .sub,.ptitle span span{font-size:11.5px;font-weight:500;color:var(--muted)}
.hgrid{gap:16px;margin:0 0 16px}
.hgrid .panel{margin:0}
.hbar{padding:10px 14px}
th{font-family:'Space Grotesk','Segoe UI',sans-serif;font-size:11px;letter-spacing:.04em;background:var(--surface2);color:var(--muted);border-bottom:1px solid var(--line);padding-top:10px;padding-bottom:10px}
td{padding-top:7px;padding-bottom:7px}
tbody tr:nth-child(even) td{background:transparent}
.cl{display:inline-flex;align-items:center;gap:8px;max-width:100%}
.cl>span:last-child{overflow:hidden;text-overflow:ellipsis}
.av{flex:none;width:26px;height:26px;border-radius:50%;display:grid;place-items:center;color:#fff;font-size:11.5px;font-weight:700;font-family:'Space Grotesk',sans-serif}
td.clip{max-width:150px}
td select.bsel{max-width:140px;min-width:110px}
.tcell{max-width:130px}
th,td{padding-left:8px;padding-right:8px}
.st{border-radius:20px;border:none;padding:3px 10px;font-family:'Space Grotesk',sans-serif;font-weight:700;font-size:10.5px;letter-spacing:.03em;background:color-mix(in srgb,currentColor 16%,transparent)}
td.act button{border-radius:7px;width:26px;height:26px;border:none;background:var(--surface2)}
td.act button:hover{background:#223040}
td.act button.done{background:rgba(47,212,154,.15)}
td.act button[title=Excluir]{color:var(--neg);background:rgba(255,92,92,.1)}
td.act button[title=Editar]{color:var(--gold);background:rgba(62,197,255,.1)}
input,select,button,textarea{border-radius:7px}
button.primary{border-radius:7px}
.views{background:none;border:none}
details.panel{padding:12px 16px}
.integ .box{padding:18px 20px}
.integ h3{font-size:15px}
.modal form.f{border-radius:12px}
#plog,#tbox{border-radius:10px}
.kc{border-radius:12px}

/* cor do fundo escolhivel */
header{background:color-mix(in srgb,var(--bg) 96%,transparent)}
tbody tr:hover td{background:color-mix(in srgb,var(--surface) 94%,var(--hov))}
button:hover{background:color-mix(in srgb,var(--surface2) 90%,var(--hov))}
option{background:var(--surface2)}
td.act button:hover{background:color-mix(in srgb,var(--surface2) 85%,var(--hov))}
.thwrap{position:relative;margin-left:auto;align-self:center}
header label.rate{margin-left:0}
.thbtn{width:34px;height:34px;padding:0;display:grid;place-items:center;border-radius:50%;background:var(--surface2);color:var(--muted)}
.thbtn:hover{color:var(--gold)}
.thbtn svg{width:18px;height:18px}
#thbox{position:absolute;right:0;top:42px;z-index:60;width:230px;background:var(--surface2);border:1px solid var(--line);border-radius:12px;padding:8px;box-shadow:0 14px 40px rgba(0,0,0,.55);display:grid;grid-template-columns:1fr 1fr;gap:4px}
#thbox[hidden]{display:none}
#thbox .thh{grid-column:1/-1;font-size:11px;color:var(--muted);padding:2px 4px 6px}
#thbox .sw{display:flex;align-items:center;gap:7px;height:32px;padding:0 6px;background:none;border:1px solid transparent;border-radius:8px;font-size:12px;font-weight:600;color:var(--text);text-align:left}
#thbox .sw:hover{background:var(--surface)}
#thbox .sw.on{border-color:var(--gold)}
#thbox .sw i{flex:none;width:20px;height:20px;border-radius:50%}
#thbox label.solid{grid-column:1/-1;flex-direction:row;align-items:center;gap:8px;text-transform:none;letter-spacing:0;font-family:'Space Grotesk',sans-serif;font-size:12px;font-weight:600;color:var(--text);border-top:1px solid var(--line);margin-top:4px;padding:9px 4px 3px;cursor:pointer;flex-wrap:wrap}
#thbox label.solid input{width:16px;height:16px;accent-color:var(--gold)}
#thbox label.solid span{font-weight:500;color:var(--muted);font-size:11px}
/* modo cores solidas: sem sombra, sem brilho, sem transparencia */
html.solid *,html.solid *::before{box-shadow:none!important;backdrop-filter:none!important}
html.solid header{background:var(--bg)}
html.solid .modal{background:rgba(8,11,16,.72)}
html.solid .kc.on{outline:3px solid #fff;outline-offset:-3px}
html.solid .st{color:#08110d!important}
html.solid .st-feito{background:var(--pos)}html.solid .st-pendente{background:var(--warn)}
html.solid .st-sumiu,html.solid .st-reembolsado,html.solid .st-cancelado{background:var(--neg)}
html.solid header .views button.tab.on{background:var(--gold);color:#04141c}
html.solid td.act button.done{background:var(--pos);color:#04140d}
html.solid td.act button[title=Editar]{background:var(--gold);color:#04141c}
html.solid td.act button[title=Excluir]{background:var(--neg);color:#fff}
html.solid a.trk{background:#1d6fa5;border-color:#1d6fa5;color:#fff}
html.solid button.tadd{border-style:solid}
html.solid .views button.tab.on,html.solid button.seg.on{background:var(--gold);color:#04141c;border-color:var(--gold)}
html.solid .phsub{background:var(--surface2)}
/* solido: barra do topo cheia, cantos pequenos, sem efeito nenhum */
html.solid header{background:#1b2333;border:none}
html.solid header h2,html.solid header label.rate{color:#e8eef6}
html.solid header label.rate input{background:#243049;border-color:#33415e;color:#fff}
html.solid header .thbtn{background:#243049;color:#c9d3e3}
html.solid header .views{background:#243049;border:none}
html.solid header .views button.tab{color:#c9d3e3}
html.solid header .views button.tab:hover{background:#2d3a57;color:#fff}
html.solid .panel,html.solid .toolbar,html.solid .wrap,html.solid .kc,html.solid .modal form.f{border-radius:6px}
html.solid .toolbar{border-radius:6px 6px 0 0}html.solid .wrap{border-radius:0 0 6px 6px}
html.solid .kc{transition:none}html.solid .kc.click:hover{transform:none;filter:brightness(1.06)}
html.solid button.primary{background:var(--gold)}
html.light.solid .kc.on{outline-color:#1e2633}
html.light.solid .st{color:#fff!important}
html.light button.primary{color:#fff}
html.light:not(.solid) .kc.on{box-shadow:0 0 0 3px #1e2633}
html.light th{background:var(--surface2)}
html.light .gico{background:#1e2633;border-radius:5px;padding:2px;box-sizing:content-box}
html.light ::-webkit-scrollbar-thumb{background:#c3cad6}
html.light ::-webkit-scrollbar-track{background:var(--bg)}

/* foto do repassador no card */
.kc .ki.pic{position:relative;cursor:pointer;overflow:hidden;box-shadow:0 0 0 2px #fff}
.kc .ki.pic img{width:100%;height:100%;object-fit:cover;display:block}
.kc .ki.pic em{position:absolute;inset:0;display:grid;place-items:center;background:rgba(0,0,0,.5);color:#fff;opacity:0;transition:opacity .12s}
.kc .ki.pic em svg{width:18px;height:18px}
.kc .ki.pic:hover em{opacity:1}
#phbox{position:absolute;z-index:60;background:var(--surface2);border:1px solid var(--line);border-radius:10px;padding:8px;width:200px;box-shadow:0 14px 40px rgba(0,0,0,.45);display:flex;flex-direction:column;gap:5px}
#phbox[hidden]{display:none}
#phbox .ph{font-size:11px;color:var(--muted);padding:0 2px 3px}
#phbox button{justify-content:flex-start;text-align:left}
#phbox button.rm{color:var(--neg)}

.nob{display:inline-flex;align-items:center;gap:4px;color:var(--muted);font-style:italic;font-size:12px}
.nob button{width:18px;height:18px;padding:0;font-size:12px;line-height:1;background:none;border:1px solid transparent;color:var(--muted);font-style:normal}
.nob button:hover{color:var(--neg);border-color:var(--line)}

::-webkit-scrollbar{height:10px;width:10px}
::-webkit-scrollbar-track{background:var(--bg)}
::-webkit-scrollbar-thumb{background:#25303a;border-radius:5px}
::-webkit-scrollbar-thumb:hover{background:#334250}

@media (max-width:1180px){
  .c1{grid-column:span 3}.c2{grid-column:span 4}.c3{grid-column:span 5}.c4{grid-column:span 4}
  .duo{grid-template-columns:1fr}
  .grid2{grid-template-columns:1fr 1fr}
}
</style></head><body>
<header>
  <h2><img class="logo" alt="" src="data:image/png;base64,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">Controle de Boosts</h2>
  <span class="conn" id="conn"></span>
  <nav class="views">
    <button class="tab on" id="nav-vendas" onclick="showView('vendas')"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M6 7h12l-1 14H7L6 7z"/><path d="M9 7a3 3 0 0 1 6 0"/></svg>Vendas</button>
    <button class="tab" id="nav-hist" onclick="showView('hist')"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 3v18h18"/><path d="M7 15l4-4 3 3 5-6"/></svg>Histórico</button>
    <button class="tab" id="nav-integ" onclick="showView('integ')"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M9 7H7a5 5 0 0 0 0 10h2"/><path d="M15 7h2a5 5 0 0 1 0 10h-2"/><path d="M8 12h8"/></svg>Integração Eldorado</button>
  </nav>
  <div class="thwrap"><button type="button" class="thbtn" title="Cor do fundo" onclick="toggleThemes(event)"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 3a9 9 0 1 0 0 18c1.1 0 1.7-.8 1.7-1.7 0-.5-.2-.9-.5-1.2-.3-.3-.5-.7-.5-1.2 0-.9.8-1.7 1.7-1.7H16a5 5 0 0 0 5-5c0-4-4-7.2-9-7.2z"/><circle cx="7.5" cy="11" r="1.2"/><circle cx="10.5" cy="7" r="1.2"/><circle cx="15.5" cy="7.5" r="1.2"/></svg></button><div id="thbox" hidden></div></div>
  <label class="rate">Cotação (R$ por US$)
    <input id="rate" type="number" step="0.0001" min="0" value="5.50" onchange="saveRate(); load(); if (VIEW === 'hist') loadHist()">
    <span class="sub" id="rate_src" style="cursor:pointer;white-space:nowrap" onclick="useGoogleRate()"></span>
  </label>
</header>
<main>
<section id="vendas">
<div class="pagehead"><div><h1>Vendas</h1><span class="crumb">Controle de Boosts <i>›</i> Vendas</span></div><span class="phsub">pedidos, boosters e lucro</span></div>
  <div class="cards pcards" id="pcards" title="Clique para filtrar a tabela por esse período"></div>
  <div class="panel hp" id="passers_box"><div class="ptitle">Lucro por repassador <span class="sub">(segue os filtros da tabela)</span></div><div class="pwrap" id="passers_tbl"></div></div>

  <div class="modal" id="editbox" hidden onmousedown="if(event.target===this)closeEdit()">
  <form id="f" class="f panel editing" autocomplete="off">
    <input type="hidden" id="id">
    <div class="mhead"><span><span id="edit_head">Editar venda</span> <b id="edit_title"></b></span><button type="button" class="sm" onclick="closeEdit()" title="Fechar (Esc)">×</button></div>
    <label class="c2">Data<input type="date" id="date" required></label>
    <label class="c2">Cliente/conta<input id="client" required></label>
    <label class="c2">Nº pedido Eldorado<input id="order_id"></label>
    <label class="c1">Jogo<input id="game" list="games" onchange="applyFee(); fillPurchaseOptions(); preview()"></label>
    <label class="c3">Boost comprado de<select id="purchase" onchange="pickFormPurchase()"><option value="">escolher...</option></select></label>
    <label class="c2">Booster<input id="booster" placeholder="preenchido automaticamente" list="allboosters"></label>
    <label class="c1">Vendido US$<input id="sold" type="number" step="0.01" min="0" required oninput="preview()"></label>
    <label class="c1">Taxa do site %<input id="fee_pct" type="number" step="0.01" min="0" max="100" value="10" oninput="preview()"></label>
    <label class="c1">Pago booster US$<input id="paid" type="number" step="0.01" min="0" value="0" oninput="preview()"></label>
    <label class="c1">Reembolso US$<input id="refund" type="number" step="0.01" min="0" value="0" oninput="preview()"></label>
    <label class="c2">Status<select id="status">
      <option>pendente</option><option>feito</option><option>sumiu</option><option>reembolsado</option><option>cancelado</option>
    </select></label>
    <label class="c2">Repassado por<select id="passer"><option value="">—</option></select></label>
    <label class="c4">Obs<input id="notes"></label>
    <div class="frow3">
      <div class="preview" id="preview"></div>
      <div class="fbtn"><button class="primary" id="save">Salvar</button><button type="button" id="clear" onclick="closeEdit()">Cancelar</button></div>
    </div>
  </form>
  </div>
  <datalist id="games"><option>fortnite</option><option>valorant</option></datalist>
  <datalist id="allboosters"></datalist>

  <div class="toolbar">
    <div class="tabs" id="tabs"></div>
    <div class="tabs ptabs" id="ptabs" title="Pedidos de quem repassou"></div>
    <div class="filters">
      <input id="q" placeholder="Buscar cliente, booster, obs, pedido..." oninput="loadSoon()">
      <select id="fstatus" onchange="load()">
        <option value="">Todos os status</option><option>pendente</option><option>feito</option>
        <option>sumiu</option><option>reembolsado</option><option>cancelado</option>
      </select>
      <select id="fpasser" onchange="load()"><option value="">Todos repassadores</option></select>
      <select id="fperiod" onchange="load()">
        <option value="">Todo período</option><option value="today">Hoje</option>
        <option value="week">Esta semana</option><option value="month">Este mês</option>
      </select>
      <button class="primary" onclick="newSale()" title="Cadastrar uma venda feita fora do Eldorado">+ venda manual</button>
      <button onclick="exportCsv(event)">Exportar bloco de notas</button>
      <button onclick="backupNow()">Backup do banco</button>
    </div>
    <input type="hidden" id="fgame" value="">
  </div>
  <div class="wrap"><table>
    <thead><tr><th>Data</th><th>Cliente</th><th>Jogo</th><th>Tracker</th><th>Booster</th><th>Repassou</th><th class="n">Vendido</th>
      <th class="n">Recebido</th><th class="n">Pago</th><th class="n">Lucro</th>
      <th>Status</th><th>Obs</th><th></th></tr></thead>
    <tbody id="rows"></tbody>
  </table></div>

  <details class="panel">
    <summary>Importar arquivo .txt</summary>
    <p class="small">Escolha o arquivo ou cole o conteúdo. Como o arquivo não tem data, todas as linhas recebem a data escolhida abaixo.</p>
    <div class="row">
      <input type="date" id="impdate">
      <select id="imppasser" title="Aplicado a todas as linhas importadas"></select>
      <input type="file" id="impfile" accept=".txt" style="height:auto">
    </div>
    <textarea id="imptext" rows="4" style="width:100%;margin-top:8px"></textarea>
    <div class="row" style="margin-top:6px"><button class="primary" onclick="importText()">Importar</button><span id="impmsg" class="small" style="margin:0"></span></div>
  </details>
</section>

<section id="hist" style="display:none">
<div class="pagehead"><div><h1>Histórico</h1><span class="crumb">Controle de Boosts <i>›</i> Histórico</span></div><span class="phsub">resultado por período</span></div>
  <div class="hbar panel">
    <div class="hseg" id="h_seg"></div>
    <span class="hcustom" id="h_custom" style="display:none">De <input type="date" id="h_from" onchange="loadHist()"> até <input type="date" id="h_to" onchange="loadHist()"></span>
    <div class="filters" style="padding:0">
      <select id="h_game" onchange="loadHist()"><option value="">Todos os jogos</option></select>
      <select id="h_booster" onchange="loadHist()"><option value="">Todos os boosters</option></select>
      <select id="h_passer" onchange="loadHist()"></select>
      <select id="h_mode" onchange="loadHist()">
        <option value="feito">Só pedidos feitos</option><option value="ativos">Feitos + pendentes</option><option value="todos">Todos os status</option>
      </select>
      <button onclick="exportHist(event)">Exportar bloco de notas</button>
    </div>
  </div>
  <div class="small" id="h_err" style="color:var(--neg);margin:0 0 6px"></div>
  <div class="cards hc" id="h_cards"></div>
  <div class="stats" id="h_stats"></div>
  <div class="panel hp">
    <div class="ptitle"><span id="h_ctitle">Lucro por dia</span><span><i class="lg b"></i>lucro (US$)<i class="lg l"></i>acumulado</span></div>
    <div id="h_chart"></div>
  </div>
  <div class="hgrid">
    <div class="panel hp hfull"><div class="ptitle">Por repassador</div><div class="pwrap" id="h_passers"></div></div>
    <div class="panel hp"><div class="ptitle">Por jogo</div><div id="h_games"></div></div>
    <div class="panel hp"><div class="ptitle">Por booster</div><div id="h_boosters"></div></div>
    <div class="panel hp"><div class="ptitle">Por dia da semana</div><div id="h_wd"></div></div>
    <div class="panel hp"><div class="ptitle">Melhores clientes</div><div id="h_clients"></div></div>
    <div class="panel hp"><div class="ptitle">Resumo por mês</div><div id="h_months"></div></div>
  </div>
  <div class="panel">
    <div class="ptitle"><span>Histórico de vendas <span class="sub" id="h_count"></span></span></div>
    <div class="wrap" style="border:none;border-radius:0 0 10px 10px"><table>
      <thead><tr><th>Data</th><th>Cliente</th><th>Jogo</th><th>Booster</th><th>Repassou</th><th class="n">Vendido</th><th class="n">Taxa</th>
        <th class="n">Reemb.</th><th class="n">Pago</th><th class="n">Lucro US$</th><th class="n">Lucro R$</th><th>Status</th><th>Pedido</th></tr></thead>
      <tbody id="h_rows"></tbody>
    </table></div>
    <div id="h_more" style="padding:6px 12px"></div>
  </div>
  <p class="small">O histórico usa a data da venda. O lucro em R$ usa a cotação do topo da página (a atual, não a do dia da venda). Tudo fica salvo no boosts.db: excluir uma venda também a remove daqui, então use "Backup do banco" na tela Vendas de vez em quando.</p>
</section>

<section id="integ" class="integ" style="display:none">
<div class="pagehead"><div><h1>Integração Eldorado</h1><span class="crumb">Controle de Boosts <i>›</i> Integração Eldorado</span></div><span class="phsub">conexão e leitor de compras</span></div>
  <div class="panel box">
    <h3>Conexão com a API do Eldorado</h3>
    <p class="small">Gere as credenciais em Dashboard &gt; Seller API. A URL do token e a URL base você encontra na documentação da API (link "How to use seller API?"). O Client Secret é salvo só neste PC, no arquivo config.json.</p>
    <div class="grid2">
      <label>Client ID<input id="c_id" autocomplete="off"></label>
      <label>Client Secret<input id="c_secret" type="password" autocomplete="new-password" placeholder="deixe vazio para manter o salvo"></label>
      <label>URL do token<input id="c_token" placeholder="https://..."></label>
      <label>URL base da API<input id="c_base" placeholder="https://..."></label>
      <label>URL dos pedidos vendidos<input id="c_orders" placeholder="https://.../pedidos-vendidos"></label>
      <label>URL dos pedidos comprados<input id="c_purchases" placeholder="https://.../buyer/orders?..."></label>
    </div>
    <div class="row">
      <button class="primary" onclick="saveConfig()">Salvar</button>
      <button onclick="testConfig()">Testar conexão</button>
      <button onclick="probeConfig()">Procurar endereço dos pedidos</button>
      <button onclick="syncNow()">Sincronizar pedidos agora</button>
      <button onclick="syncPurchasesNow()">Sincronizar compras agora</button>
    </div>
    <p class="small" id="sync_status"></p>
    <h3 style="margin-top:16px">Leitor automático de compras (recomendado)</h3>
    <p class="small">O Eldorado não deixa a API de vendedor ver suas compras. Este leitor roda no seu Chrome (onde você já está logado), lê a tabela "Compras" e manda para este app, que já liga cada compra à venda correspondente.<br>
    1) Instale a extensão Tampermonkey no Chrome. 2) Cole o endereço abaixo no Chrome e confirme "Instalar". 3) Deixe qualquer aba do Eldorado aberta, logado. O leitor pede a lista de compras direto ao Eldorado a cada minuto, sem precisar ficar na página Compras. Se isso falhar, ele volta a ler a tabela da página Compras (Orders). Se você já tinha o leitor instalado, instale de novo pelo endereço abaixo para pegar a versão nova.</p>
    <div class="row"><input id="ud_url" readonly style="flex:1;min-width:320px"><button type="button" onclick="copyText($('ud_url').value)">Copiar endereço</button></div>
    <p class="small" id="ing_status"></p>
    <pre id="c_msg" class="small" style="white-space:pre-wrap;margin-top:8px"></pre>
    <pre id="c_probe" class="small" style="white-space:pre-wrap;margin-top:8px"></pre>
  </div>
</section>
</main>
<div id="plog" hidden></div>
<div id="tbox" hidden></div>
<div id="phbox" hidden></div>

<script>
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const enc = s => encodeURIComponent(s).replace(/'/g, '%27');
const NF = new Intl.NumberFormat('pt-BR', {minimumFractionDigits: 2, maximumFractionDigits: 2});
const fmt = (v, pre = 'US$') => {
  const r = Math.round((Number(v) || 0) * 100) / 100;
  return (r < 0 ? '-' : '') + pre + ' ' + NF.format(Math.abs(r));
};
const cls = v => (Math.round(v * 100) < 0) ? 'neg' : 'pos';
const todayStr = () => {  // data LOCAL (toISOString usa UTC e vira o dia depois das 21h no Brasil)
  const d = new Date();
  return d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0');
};
const FIELDS = ['date','client','order_id','game','booster','passer','sold','fee_pct','paid','refund','status','notes'];
const PASSERS = JSON.parse('__PASSERS__');
const GAME_TABS = ['fortnite', 'valorant', 'rocket league'];
const GAME_ICONS = {'fortnite': 'data:image/png;base64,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', 'valorant': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACgAAAAoCAYAAACM/rhtAAAFE0lEQVR42u2YS4hbZRTHf+d7JCOWoi5GUVR8gFDdaFGLCrfamelDrM6kQbGIqFQUV+IDxEXIxicIilpBENFSq7edQtuVMy3NprgRRWVAUHduCvVV1Cb3+77jYpJhppNkpjbWLnrgrnKT75dzzv9/zr1wLs7FWRRKzZz1DAry/8EtcbZuuP+a/yuTnTN1rHrt4g9r7Q9Ht+zXkcoTAJpl7ozBtc/S0cpTOlo5MJ9pNlMzM53UBkrlt/Wu8Zuk0Qhardr/HK5atdJoBF1XuRHv3wIp5jOdVEptYo3Fu92aVS+RPI+66J6B9pyRPI+6qXoJzuzGOgPanH/PwjIKlhAUY6+iHHdptToGRM1zEdCBC6JaFf3pQk/4dRfWXk0IipgFVVucHREhFE28z/gtvi15HsmywZc6y6zkeeSiX97B+4xQNBFZpOLu5ROxFK1AaWibjlaelkYjDFI0mmVOGo2gIxPPUCpto2gFRLomoTugqgCWoog494aOTGwaFOQc3GhlI869TigCYNtnLhOw05GahJQU63bo+up1p6vsOcXeWb0OY3eiCikZ+hh0f4WKGFJKGHMhyqRu2LqSPE8djzplI87zpBu2rsTrHoy5gJQSIn1/a+mDRCyxCHi3itT6WECZmZFTGYmzim17bTqxE+evJxY9+64PoPSwEnEURcD7zTq65fVTVvbq1U7yPDK65TV8+e7ZvpNl9bM5SRyG3n7nKFoB75/VkfFHlisazTInX35Z6LrKo3j/LEUrLPLfBcnuBnj0qLRlUSAiSC9ItcQY8aXtOnLfHUuJZk4UY5XbcO5dYoygtpckZ30whflMs4Br16b2JH6ZEH5HjEU1dWtIUhSUMtZ/qmP3Xy55HruJRmu12TE2Ur0CsZ8hlElRYLEZo5oQYwnFH6h5dT6TAZB6PWmtZuTQnm9I4SGMEcRo13KLGGKIWHspxFyzh4dO3uUUhHodzbIhhBxrLiOG2EOxihhFjBDSVpnKv9ZazUi9nhb0oNTrSbPMydTkfkLxPN5ZIPZUdigCvnQr5T/fl3o9LRBNDRFIlIe3490tFEWznam44IIABLy3hPCcHNxzQLPMdeDoZpBzTj828SF+6GGKZj/FBXzJ0fz7RZne+5JmmWPt2iT1etKxykuct+IFWs2uVW0Dg3XQPPGBTO1+rHP2wtbsvmUYjh93pBUHcf52ilbs4VkKkrDGEloTMrV3r1arVvI86vrKvagbIgXFmMWEkpQkBiN/sWbVAep1bQNpX8C5PQ2Sjmy+FFf+AszlxNDd9VUVYxTkT6LeLtP5tx3IQSwW0tci8jzqyPgaXOkQqiW0x9xUjThnifFHmn4NjU+Osfpxx4rvl94hh4eVPE+99k1Z5lr0EKXyR4QQQHv0owZcyVG0prjthg3MzEi/g5cbfWdxZ1rI9OTHtFqv4L1rK6/7OAytQKk8ypHv3hzUoivLGvRZ1pkIk/jS+Oy46qNs5x2t1pMyvee9bsocKGBHNNRq8NVX53OidATrbiAUPZStCiZhjFIUG+Xg5PTpiMYs818kZmZE9u07DjJOisew1oIWqKaFBoxCUlQFZ3fonRNX9hqHAwMEkDyPmmVOPs9/IKUHQQLOe5w3OG/nXQbrHSKWUvlinEzrPQ9c/G9fq5zyFzpzUteN34x1VxNjwHR7nnCgRcL68yk4JIfyn3V2pgz08bUn5Jl6LSKnBXn4sGF4uH9Gjh4VGo14RjJ3Ls7FfxD/AKcsk3CDl4PhAAAAAElFTkSuQmCC', 'rocket league': 'data:image/png;base64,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'};
// jogo conhecido vira so o icone (nome fica no title); outro jogo continua escrito
const gameCell = g => GAME_ICONS[g] ? `<img class="gico" src="${GAME_ICONS[g]}" alt="${esc(g)}" title="${esc(g)}">` : esc(g);
let current = [], BOOSTERS = [], FEES = {}, PURCHASES = [], PENDING = [];
let QB_ID = null, loadSeq = 0, loadTimer = null;

async function api(url, method = 'GET', body) {
  const o = {method};
  if (body !== undefined) { o.headers = {'Content-Type': 'application/json'}; o.body = JSON.stringify(body); }
  const res = await fetch(url, o);
  let j = {};
  try { j = await res.json(); } catch (e) {}
  if (!res.ok) throw new Error(j.error || ('Erro ' + res.status));
  return j;
}
async function tryDo(fn) { try { return await fn(); } catch (e) { alert(e.message); } }
function copyText(t) { try { navigator.clipboard.writeText(t); } catch (e) {} }
function loadSoon() { clearTimeout(loadTimer); loadTimer = setTimeout(load, 250); }

// cotacao: por padrao vem do google finance; digitou na mao, fica a sua ate clicar em "usar Google"
let RATE_MANUAL = false, RATE_INFO = '';
try { RATE_MANUAL = localStorage.getItem('rate_manual') === '1'; const r = localStorage.getItem('rate'); if (r) $('rate').value = r; } catch (e) {}
function showRateSrc() {
  $('rate_src').textContent = RATE_MANUAL ? 'manual · usar Google' : (RATE_INFO || 'Google…');
  $('rate_src').title = RATE_MANUAL ? 'Clique para voltar a usar a cotação do Google Finance' : 'Cotação USD/BRL do Google Finance (atualiza a cada 10 min). Digite outro valor para fixar o seu.';
}
function saveRate() {
  RATE_MANUAL = true;
  try { localStorage.setItem('rate', $('rate').value); localStorage.setItem('rate_manual', '1'); } catch (e) {}
  showRateSrc();
}
async function autoRate() {
  if (RATE_MANUAL) return showRateSrc();
  try {
    const j = await api('/api/rate');
    if (RATE_MANUAL) return showRateSrc();
    const t = j.quote_ts ? j.quote_ts.slice(11, 16) : '';
    RATE_INFO = 'Google' + (t ? ' ' + t : '');
    if (Number($('rate').value) !== j.rate) {
      $('rate').value = j.rate;
      try { localStorage.setItem('rate', j.rate); } catch (e) {}
      load(); if (VIEW === 'hist') loadHist();
    }
  } catch (e) { RATE_INFO = 'Google fora do ar'; }
  showRateSrc();
}
function useGoogleRate() {
  if (!RATE_MANUAL) return;
  RATE_MANUAL = false;
  try { localStorage.removeItem('rate_manual'); } catch (e) {}
  autoRate();
}

/* ---- compra rápida na linha da venda ---- */
function openQuickBuy(id) { QB_ID = id; render(); setTimeout(() => { const e = $('qb_s_' + id); if (e) e.focus(); }, 30); }
function closeQuickBuy() { QB_ID = null; render(); }
function qbFill(id) {
  const name = $('qb_s_' + id).value.trim().toLowerCase();
  const game = $('qb_g_' + id).value.trim().toLowerCase();
  const b = BOOSTERS.find(x => x.name.toLowerCase() === name);
  if (b && b.prices[game] && !$('qb_p_' + id).value) $('qb_p_' + id).value = b.prices[game];
}
function saveQuickBuy(id) {
  return tryDo(async () => {
    await api('/api/sales/' + id + '/quick-buy', 'POST', {seller: $('qb_s_' + id).value, game: $('qb_g_' + id).value,
      price: $('qb_p_' + id).value, order_id: $('qb_o_' + id).value});
    QB_ID = null; await load();
  });
}
function quickBuyForm(x) {
  return `<div class="bwrap" onkeydown="if(event.key==='Enter')saveQuickBuy(${x.id});if(event.key==='Escape')closeQuickBuy()">
    <input id="qb_s_${x.id}" list="allboosters" placeholder="booster" style="width:100px" oninput="qbFill(${x.id})">
    <input id="qb_g_${x.id}" list="games" placeholder="jogo" value="${esc(x.game)}" style="width:72px" oninput="qbFill(${x.id})">
    <input id="qb_p_${x.id}" type="number" step="0.01" min="0" placeholder="US$" style="width:62px">
    <input id="qb_o_${x.id}" placeholder="nº pedido" style="width:84px">
    <button class="primary" onclick="saveQuickBuy(${x.id})">OK</button>
    <button onclick="closeQuickBuy()">×</button></div>`;
}
const NO_BOOSTER = '(sem booster)';
function boosterCell(x) {
  if (x.booster === NO_BOOSTER) return `<span class="nob">sem booster<button title="Desfazer: escolher um booster" onclick="clearBooster(${x.id})">×</button></span>`;
  if (x.booster) return esc(x.booster);
  if (x.status === 'cancelado') return '—';
  if (QB_ID === x.id) return quickBuyForm(x);
  const free = PENDING.filter(p => !p.sale_id), used = PENDING.filter(p => p.sale_id);
  const same = free.filter(p => !x.game || !p.game || p.game === x.game);
  const other = free.filter(p => !same.includes(p));
  const opt = (p, withGame) => `<option value="${esc(p.order_id)}">${esc(p.seller)} · ` + (withGame ? esc(p.game) + ' · ' : '') +
    `${fmt(p.price)} · ${shortDate(p.date)}` + (p.sale_id ? ` (já está em: ${esc(p.client || 'outra venda')})` : '') + `</option>`;
  const opts = same.map(p => opt(p, false)).join('') +
    (other.length ? `<optgroup label="Outros jogos">${other.map(p => opt(p, true)).join('')}</optgroup>` : '') +
    (used.length ? `<optgroup label="Pagar de novo um booster já usado (não tira do outro pedido)">${used.map(p => opt(p, true)).join('')}</optgroup>` : '');
  return `<div class="bwrap"><select class="bsel" onchange="pickPurchase(${x.id}, this.value)"><option value="">escolher pedido...</option><option value="__none__">— sem booster (ninguém foi pago)</option>${opts}</select>` +
    `<button title="Registrar compra de um booster para esta venda" onclick="openQuickBuy(${x.id})">+</button></div>`;
}
const HIST_ICON = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 12a9 9 0 1 0 3-6.7"/><path d="M3 4v5h5"/><path d="M12 7v5l3 2"/></svg>';
// historico de trocas do repassador, abre ao clicar no reloginho
function showPlog(ev, id) {
  ev.stopPropagation();
  const x = current.find(v => v.id === id), box = $('plog');
  if (!x) return;
  if (!box.hidden && box.dataset.id === String(id)) { box.hidden = true; return; }
  const when = t => t.slice(8, 10) + '/' + t.slice(5, 7) + '/' + t.slice(2, 4) + ' ' + t.slice(11, 16);
  const nm = v => v ? esc(v) : '<span class="sub">ninguém</span>';
  const n = x.plog.length;
  box.innerHTML = `<div class="ph"><span>Repassador · ${esc(x.client)}</span><span>${n} alteraç${n === 1 ? 'ão' : 'ões'}</span></div>` +
    (n ? x.plog.map(l => `<div class="pr"><span>${nm(l.old)} → <b>${nm(l.new)}</b></span><span>${when(l.ts)}</span></div>`).join('')
       : '<div class="sub">Nenhuma alteração registrada ainda.</div>');
  const r = ev.currentTarget.getBoundingClientRect();
  box.dataset.id = id; box.hidden = false;
  box.style.top = (window.scrollY + r.bottom + 4) + 'px';
  box.style.left = Math.max(8, Math.min(window.scrollX + r.left - 120, document.documentElement.clientWidth - box.offsetWidth - 8)) + 'px';
}
document.addEventListener('click', e => { const b = $('plog'); if (b && !b.hidden && !b.contains(e.target)) b.hidden = true; });
document.addEventListener('keydown', e => { if (e.key === 'Escape' && $('plog')) $('plog').hidden = true; });
const LINK_ICON = '<svg viewBox="0 0 24 24" width="12" height="12" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M14 4h6v6"/><path d="M20 4l-9 9"/><path d="M18 14v5a1 1 0 0 1-1 1H5a1 1 0 0 1-1-1V7a1 1 0 0 1 1-1h5"/></svg>';
// tenta tirar o nick do link (tracker.gg / tracker.network: .../profile/<plataforma>/<nick>/...), senao mostra o site
function trackerLabel(u) {
  try {
    const url = new URL(u), parts = url.pathname.split('/').filter(Boolean);
    const i = parts.indexOf('profile');
    if (i >= 0 && parts[i + 2]) return decodeURIComponent(parts[i + 2]);
    return url.hostname.replace(/^www\./, '');
  } catch (e) { return u; }
}
function trackerCell(x) {
  if (!x.tracker) return `<button class="tadd" title="Colocar o link do tracker do cliente" onclick="editTracker(event, ${x.id})">+ link</button>`;
  return `<div class="tcell"><a class="trk" href="${esc(x.tracker)}" target="_blank" rel="noopener" title="Abrir tracker: ${esc(x.tracker)}" onclick="return openTracker(event, this.href)">${LINK_ICON}<span>${esc(trackerLabel(x.tracker))}</span></a>` +
    `<button class="tedit" title="Trocar o link" onclick="editTracker(event, ${x.id})">✎</button></div>`;
}
function openTracker(ev, url) {
  // dentro da janela do app o link abre no navegador normal
  ev.preventDefault();
  api('/api/open', 'POST', {url}).catch(() => window.open(url, '_blank'));
  return false;
}
function editTracker(ev, id) {
  ev.stopPropagation();
  const x = current.find(v => v.id === id), box = $('tbox');
  if (!x) return;
  box.innerHTML = `<div class="ph">Tracker · ${esc(x.client)}</div>` +
    `<input id="tbox_in" placeholder="cole o link do tracker (ex: tracker.gg/...)" value="${esc(x.tracker || '')}">` +
    `<div class="tb">${x.tracker ? '<button onclick="saveTracker(' + id + ', \'\')">Remover</button>' : ''}<button onclick="$('tbox').hidden=true">Cancelar</button><button class="primary" onclick="saveTracker(${id}, $('tbox_in').value)">Salvar</button></div>`;
  const r = ev.currentTarget.getBoundingClientRect();
  box.hidden = false;
  box.style.top = (window.scrollY + r.bottom + 4) + 'px';
  box.style.left = Math.max(8, Math.min(window.scrollX + r.left - 20, document.documentElement.clientWidth - box.offsetWidth - 8)) + 'px';
  const inp = $('tbox_in'); inp.focus(); inp.select();
  inp.onkeydown = e => { if (e.key === 'Enter') saveTracker(id, inp.value); };
}
async function saveTracker(id, v) {
  try { await api('/api/sales/' + id + '/tracker', 'POST', {tracker: v}); $('tbox').hidden = true; } catch (e) { alert(e.message); return; }
  load();
}
document.addEventListener('click', e => { const b = $('tbox'); if (b && !b.hidden && !b.contains(e.target)) b.hidden = true; });
document.addEventListener('keydown', e => { if (e.key === 'Escape' && $('tbox')) $('tbox').hidden = true; });
function passerCell(x) {
  const names = PASSERS.includes(x.passer) || !x.passer ? PASSERS : [...PASSERS, x.passer];
  const n = (x.plog || []).length;
  const last = n ? ' · última: ' + x.plog[0].ts.replace('T', ' ').slice(0, 16) : '';
  // verde = repassador so foi escolhido; laranja = trocou de alguem pra outro (ou tirou)
  const trocas = (x.plog || []).filter(l => l.old).length;
  const tip = n === 0 ? 'nenhuma alteração' : trocas ? `trocado ${trocas} vez${trocas === 1 ? '' : 'es'}` : 'escolhido, sem troca';
  const btn = `<button class="hist ${trocas ? 'changed' : n ? 'first' : ''}" title="Histórico do repassador: ${tip}${last}" onclick="showPlog(event, ${x.id})">${HIST_ICON}${n ? n : ''}</button>`;
  return `<div class="pcell"><select class="psel ${x.passer ? '' : 'empty'}" title="Quem repassou o boost" onchange="setPasser(${x.id}, this.value)">` +
    `<option value="">—</option>` + names.map(n => `<option ${n === x.passer ? 'selected' : ''}>${esc(n)}</option>`).join('') + '</select>' + btn + '</div>';
}
async function setPasser(id, v) {
  try { await api('/api/sales/' + id + '/passer', 'POST', {passer: v}); } catch (e) { alert(e.message); }
  load();
}
function initPassers() {
  const opts = PASSERS.map(n => `<option>${esc(n)}</option>`).join('');
  $('passer').innerHTML = '<option value="">—</option>' + opts;
  $('fpasser').innerHTML = '<option value="">Todos repassadores</option>' + opts + '<option value="__none__">Sem repassador</option>';
  $('h_passer').innerHTML = '<option value="">Todos repassadores</option>' + opts + '<option value="__none__">Sem repassador</option>';
  $('imppasser').innerHTML = '<option value="">Repassado por: —</option>' + opts;
}
function clearBooster(id) {
  return tryDo(async () => { await api('/api/sales/' + id + '/assign', 'POST', {booster: '', clear: true}); await load(); });
}
function pickPurchase(id, orderId) {
  if (!orderId) return;
  if (orderId === '__none__')
    return tryDo(async () => { await api('/api/sales/' + id + '/assign', 'POST', {booster: NO_BOOSTER}); await load(); });
  return tryDo(async () => { await api('/api/sales/' + id + '/assign', 'POST', {purchase_id: orderId}); await load(); });
}

function backupNow() { return tryDo(async () => { const j = await api('/api/backup', 'POST', {}); alert('Backup salvo em:\n' + j.path); }); }

/* ---- listas de boosters pros campos ---- */
function renderPendentes() {
  $('allboosters').innerHTML = BOOSTERS.map(b => `<option value="${esc(b.name)}">`).join('');
}

/* ---- formulário ---- */
function fillPurchaseOptions() {
  const g = $('game').value.trim().toLowerCase();
  const cur = $('purchase').value;
  const list = PENDING.filter(p => !g || !p.game || p.game === g);
  $('purchase').innerHTML = '<option value="">escolher...</option>' + list.map(p =>
    `<option value="${esc(p.order_id)}" ${p.order_id === cur ? 'selected' : ''}>${esc(p.seller)} · ${esc(p.game)} · ${fmt(p.price)}` +
    (p.sale_id ? ` (já está em: ${esc(p.client || 'outra venda')} · vira outro pagamento)` : '') + `</option>`).join('');
}
function pickFormPurchase() {
  const p = PENDING.find(x => x.order_id === $('purchase').value);
  if (p) {
    $('booster').value = p.seller;
    $('paid').value = p.price;
    if (!$('game').value && p.game) { $('game').value = p.game; applyFee(); }
  }
  preview();
}
function preview() {
  const sold = parseFloat($('sold').value) || 0;
  const fee = parseFloat($('fee_pct').value) || 0;
  const refund = parseFloat($('refund').value) || 0;
  const paid = parseFloat($('paid').value) || 0;
  const rate = Number(String($('rate').value).replace(',', '.')) || 5.5;
  const cancel = $('status').value === 'cancelado';
  const recebido = cancel ? 0 : sold * (1 - fee / 100) - refund;
  const lucro = recebido - paid;
  $('preview').innerHTML =
    ($('id').value ? '<span class="ed">✎ Editando venda</span>' : '') +
    `<span>Taxa do site: <b>${fmt(cancel ? 0 : sold * fee / 100)}</b></span>` +
    `<span>Recebido: <b>${fmt(recebido)}</b></span>` +
    `<span>Pago ao booster: <b>${fmt(paid)}</b></span>` +
    `<span>Sobra de lucro: <b class="${cls(lucro)}">${fmt(lucro)}</b> <span>(${fmt(lucro * rate, 'R$')})</span></span>`;
}
function applyFee() {
  const g = $('game').value.trim().toLowerCase();
  if (FEES[g] !== undefined) $('fee_pct').value = FEES[g];
}
function setEditing(on) {
  $('f').classList.toggle('editing', on);
  $('save').textContent = on ? 'Salvar alterações' : 'Salvar';
  $('clear').textContent = 'Cancelar';
}
function resetForm() {
  $('f').reset();
  $('id').value = '';
  $('date').value = todayStr();
  $('fee_pct').value = 10;
  setEditing(false);
  fillPurchaseOptions();
  preview();
}
function edit(id) {
  const x = current.find(v => v.id === id);
  if (!x) return;
  $('id').value = id;
  // repassador que saiu da lista: poe a opcao no select senao salvar apagava ele
  if (x.passer && !PASSERS.includes(x.passer) && ![...$('passer').options].some(o => o.value === x.passer))
    $('passer').insertAdjacentHTML('beforeend', `<option>${esc(x.passer)}</option>`);
  FIELDS.forEach(f => $(f).value = x[f] ?? '');
  $('order_id').value = oidOf(x);
  $('purchase').value = '';
  setEditing(true);
  fillPurchaseOptions();
  preview();
  $('edit_head').textContent = 'Editar venda ·';
  $('edit_title').textContent = x.client + (x.game ? ' · ' + x.game : '');
  $('editbox').hidden = false;
  $('client').focus();
}
// venda feita fora do eldorado: abre a mesma janela vazia
function newSale() {
  resetForm();
  $('edit_head').textContent = 'Nova venda';
  $('edit_title').textContent = '';
  $('editbox').hidden = false;
  $('client').focus();
}
function closeEdit() { $('editbox').hidden = true; resetForm(); }
document.addEventListener('keydown', e => { if (e.key === 'Escape' && !$('editbox').hidden) closeEdit(); });
$('f').onsubmit = async e => {
  e.preventDefault();
  const body = {};
  FIELDS.forEach(f => body[f] = $(f).value);
  if ($('purchase').value) body.purchase_id = $('purchase').value;
  const id = $('id').value;
  try {
    await api(id ? '/api/sales/' + id : '/api/sales', id ? 'PUT' : 'POST', body);
  } catch (err) { alert(err.message); return; }
  closeEdit();
  load();
};
$('status').addEventListener('change', preview);

/* ---- tabela ---- */
function shortDate(d) {
  const m = /^(\d{4})-(\d{2})-(\d{2})/.exec(d || '');
  return m ? `${m[3]}/${m[2]}/${m[1].slice(2)}` : esc(d);
}
const gameLabel = x => x.split(' ').map(w => w ? w[0].toUpperCase() + w.slice(1) : w).join(' ');
function renderTabs(games) {
  const active = $('fgame').value;
  const all = [...new Set([...GAME_TABS, ...games, ...(active ? [active] : [])])];
  $('tabs').innerHTML = [['', 'Todos'], ...all.map(x => [x, gameLabel(x)])].map(([v, label]) =>
    `<button class="tab ${v === active ? 'on' : ''}" data-g="${esc(v)}" onclick="selectGame(this.dataset.g)">${esc(label)}</button>`).join('');
}
function selectGame(v) { $('fgame').value = v; load(); }
// abas de quem repassou: clica pra ver so os pedidos dele, clica de novo pra voltar a todos
function renderPasserTabs() {
  const active = $('fpasser').value;
  $('ptabs').innerHTML = PASSERS.map(n =>
    `<button class="tab ${n === active ? 'on' : ''}" data-p="${esc(n)}" onclick="selectPasser(this.dataset.p)">Pedidos do ${esc(n)}</button>`).join('');
}
// lucro do dia / semana / mes; clicar filtra a tabela, clicar de novo tira o filtro
const KI = {
  sun: '<circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.9 4.9l1.4 1.4M17.7 17.7l1.4 1.4M2 12h2M20 12h2M4.9 19.1l1.4-1.4M17.7 6.3l1.4-1.4"/>',
  week: '<rect x="3" y="5" width="18" height="16" rx="2"/><path d="M16 3v4M8 3v4M3 10h18M8 14h3M8 17h6"/>',
  month: '<path d="M3 17l6-6 4 4 8-8"/><path d="M15 7h6v6"/>',
  user: '<circle cx="12" cy="8" r="4"/><path d="M4 21a8 8 0 0 1 16 0"/>',
  bag: '<path d="M6 7h12l-1 14H7L6 7z"/><path d="M9 7a3 3 0 0 1 6 0"/>',
  up: '<path d="M7 17L17 7"/><path d="M8 7h9v9"/>',
  pct: '<path d="M19 5L5 19"/><circle cx="7" cy="7" r="2.5"/><circle cx="17" cy="17" r="2.5"/>',
  back: '<path d="M3 12a9 9 0 1 0 3-6.7"/><path d="M3 4v5h5"/>',
  wallet: '<rect x="3" y="6" width="18" height="14" rx="2"/><path d="M3 10h18"/><circle cx="16.5" cy="15" r="1.3"/>',
  usd: '<path d="M12 2v20"/><path d="M17 6H9.5a3.5 3.5 0 0 0 0 7h5a3.5 3.5 0 0 1 0 7H6"/>',
  brl: '<rect x="2" y="6" width="20" height="12" rx="2"/><circle cx="12" cy="12" r="2.5"/><path d="M6 12h.01M18 12h.01"/>',
  ticket: '<path d="M3 8a2 2 0 0 0 0 4v4h18v-4a2 2 0 0 1 0-4V4H3z" transform="translate(0 2)"/>',
  gauge: '<path d="M12 14l4-4"/><path d="M3.5 18a10 10 0 1 1 17 0"/>',
};
// card colorido: bolinha branca com icone, titulo, valor grande e uma linha pequena
function kcard(color, icon, title, value, sub, extra, kcls, photoOf) {
  const svg = `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round">${KI[icon]}</svg>`;
  const ph = photoOf ? (PHOTOS[photoOf] || '') : '';
  const ki = photoOf
    ? `<span class="ki pic" title="Trocar a imagem" onclick="photoMenu(event, '${esc(photoOf)}')">${ph ? `<img src="${ph}" alt="">` : svg}<em>${CAM}</em></span>`
    : `<span class="ki">${svg}</span>`;
  return `<div class="kc ${kcls || ''}" style="--kc:${color}" ${extra || ''}>${ki}` +
    `<div class="kt"><span class="kh">${title}</span><b>${value}</b>${sub ? `<small>${sub}</small>` : ''}</div></div>`;
}
const PASSER_COLORS = {Matboy: '#3d8bf2', Lucas: '#ec4899'};
let PHOTOS = {};
const CAM = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M4 8h3l2-3h6l2 3h3v11H4z"/><circle cx="12" cy="13" r="3.5"/></svg>';
function photoMenu(ev, name) {
  ev.stopPropagation();
  const box = $('phbox');
  box.innerHTML = `<div class="ph">Imagem · ${esc(name)}</div><button type="button" onclick="pickPhoto('${esc(name)}')">Escolher imagem...</button>` +
    (PHOTOS[name] ? `<button type="button" class="rm" onclick="savePhoto('${esc(name)}', '')">Remover imagem</button>` : '');
  const r = ev.currentTarget.getBoundingClientRect();
  box.hidden = false;
  box.style.top = (window.scrollY + r.bottom + 6) + 'px';
  box.style.left = Math.max(8, Math.min(window.scrollX + r.left, document.documentElement.clientWidth - box.offsetWidth - 8)) + 'px';
}
function pickPhoto(name) {
  const inp = document.createElement('input');
  inp.type = 'file'; inp.accept = 'image/png,image/jpeg,image/webp,image/gif';
  inp.onchange = () => {
    const f = inp.files[0]; if (!f) return;
    const img = new Image(), url = URL.createObjectURL(f);
    img.onload = () => {
      // corta no meio em quadrado e reduz pra 96px, assim o banco fica leve
      const S = 96, c = document.createElement('canvas'); c.width = c.height = S;
      const m = Math.min(img.width, img.height);
      c.getContext('2d').drawImage(img, (img.width - m) / 2, (img.height - m) / 2, m, m, 0, 0, S, S);
      URL.revokeObjectURL(url);
      savePhoto(name, c.toDataURL('image/jpeg', 0.88));
    };
    img.onerror = () => alert('Não consegui abrir essa imagem.');
    img.src = url;
  };
  inp.click();
}
async function savePhoto(name, data) {
  $('phbox').hidden = true;
  try { await api('/api/passer-photo', 'POST', {name, data}); } catch (e) { alert(e.message); return; }
  load();
}
document.addEventListener('click', e => { const b = $('phbox'); if (b && !b.hidden && !b.contains(e.target)) b.hidden = true; });
let PCACHE = null;
function renderPeriods(p, passers) {
  if (!p) return;
  const on = $('fperiod').value;
  const t = d => d.slice(8, 10) + '/' + d.slice(5, 7);
  const per = [['today', 'Lucro de hoje', '', '#14b8a6', 'sun'], ['week', 'Lucro da semana', 'desde ' + t(p.week.from), '#f7931e', 'week'],
    ['month', 'Lucro do mês', 'desde ' + t(p.month.from), '#8b5cf6', 'month']].map(([k, label, since, color, icon]) => {
    const x = p[k];
    return kcard(color, icon, label, `${fmt(x.profit_usd)} <span>${fmt(x.profit_brl, 'R$')}</span>`,
      `${x.count} venda${x.count === 1 ? '' : 's'}${x.pending ? ' · ' + x.pending + ' pend.' : ''}${since ? ' · ' + since : ''}`,
      `onclick="selectPeriod('${k}')"`, 'click' + (on === k ? ' on' : ''));
  });
  // lucro de cada repassador (segue os filtros da tabela)
  // com filtro de repassador ligado, o outro card nao zera: usa os numeros de antes do filtro
  const onP = $('fpasser').value;
  if (!onP || !PCACHE) PCACHE = passers;
  const src = onP ? PCACHE : passers;
  const pas = PASSERS.map(n => {
    const x = (src || []).find(v => v.name === n) || {count: 0, profit_usd: 0, profit_brl: 0};
    return kcard(PASSER_COLORS[n] || '#64748b', 'user', 'Lucro ' + esc(n), `${fmt(x.profit_usd)} <span>${fmt(x.profit_brl, 'R$')}</span>`,
      `${x.count} boost${x.count === 1 ? '' : 's'}${x.pending ? ' · ' + x.pending + ' pend.' : ''}`,
      `onclick="selectPasser('${esc(n)}')" title="Clique para ver só os pedidos do ${esc(n)}"`, 'click' + (onP === n ? ' on' : ''), n);
  });
  $('pcards').innerHTML = per.concat(pas).join('');
}
function selectPeriod(k) { $('fperiod').value = $('fperiod').value === k ? '' : k; load(); }
function selectPasser(n) { $('fpasser').value = $('fpasser').value === n ? '' : n; load(); }
function oidOf(x) {
  if (x.order_id) return String(x.order_id);
  const m = /Eldorado #([0-9a-f-]{8,})/i.exec(x.notes || '');
  return m ? m[1] : '';
}
const noteOf = x => /^\s*Eldorado #[0-9a-f-]{8,}\s*$/i.test(x.notes || '') ? '' : (x.notes || '');
const AV_COLORS = ['#3d8bf2', '#ec4899', '#14b8a6', '#f7931e', '#8b5cf6', '#22b573', '#e9496a', '#0ea5e9'];
function avatar(name) {
  const n = String(name || '?'); let h = 0;
  for (const ch of n) h = (h * 31 + ch.charCodeAt(0)) >>> 0;
  return `<span class="av" style="background:${AV_COLORS[h % AV_COLORS.length]}">${esc(n.trim().charAt(0).toUpperCase() || '?')}</span>`;
}
function rowHtml(x) {
  const oid = oidOf(x), note = noteOf(x);
  return `<tr>
    <td class="w" title="${esc(x.date)}">${shortDate(x.date)}</td>
    <td class="clip" title="${esc(x.client)}${oid ? ' · pedido ' + esc(oid) : ''}"><span class="cl">${avatar(x.client)}<span>${esc(x.client)}</span></span></td>
    <td class="w gc">${gameCell(x.game)}</td>
    <td>${trackerCell(x)}</td>
    <td>${boosterCell(x)}</td>
    <td>${passerCell(x)}</td>
    <td class="n">${fmt(x.sold)}<span class="s2">taxa ${x.fee_pct}%</span></td>
    <td class="n"><span class="recv">${fmt(x.received)}</span>${x.refund ? `<span class="s2 neg">reemb. ${fmt(x.refund)}</span>` : ''}</td>
    <td class="n">${x.paid ? `<span class="paidv">${fmt(x.paid)}</span>` : '—'}${x.paid && x.paid_on ? `<span class="s2 pos">pago ${shortDate(x.paid_on)}</span>` : ''}</td>
    <td class="n ${cls(x.profit_usd)}">${fmt(x.profit_usd)}<span class="s2 ${cls(x.profit_brl)}">${fmt(x.profit_brl, 'R$')}</span></td>
    <td class="w"><span class="st st-${esc(x.status)}">${esc(x.status)}</span></td>
    <td class="clip obs" title="${esc(note)}">${esc(note)}</td>
    <td class="act">${x.status !== 'feito' ? `<button class="done" title="Marcar como entregue" onclick="setStatus(${x.id},'feito')">✓</button>` : ''}<button title="Editar" onclick="edit(${x.id})">✎</button><button title="Excluir" onclick="del(${x.id})">×</button></td>
  </tr>`;
}
function renderRows() {
  $('rows').innerHTML = current.length ? current.map(rowHtml).join('')
    : '<tr><td colspan="13" class="sub" style="padding:14px 8px">Nenhuma venda encontrada com esses filtros.</td></tr>';
}
let LAST = null;
function render() {
  if (!LAST) return;
  const r = LAST, s = r.summary;
  renderPendentes();
  fillPurchaseOptions();
  renderTabs(r.games);
  renderPasserTabs();
  renderPeriods(r.periods, r.passers);
  $('games').innerHTML = r.games.map(x => `<option>${esc(x)}</option>`).join('');

  $('passers_tbl').innerHTML = passerTable(r.passers);
  renderRows();
}
// uma linha por repassador: quantos boosts passou e quanto deram de lucro
function passerTable(list) {
  list = (list || []).filter(p => p.name !== '(sem repassador)' || p.count || p.canceled);
  if (!list.length) return '<div class="empty">Sem dados.</div>';
  const t = {count: 0, done: 0, pending: 0, sold: 0, fee: 0, paid: 0, profit_usd: 0, profit_brl: 0};
  list.forEach(p => Object.keys(t).forEach(k => t[k] += p[k]));
  t.avg_profit = t.count ? t.profit_usd / t.count : 0;
  t.margin = t.sold ? t.profit_usd / t.sold * 100 : 0;
  const tr = (p, name, c) => `<tr class="${c || ''}"><td>${name}</td><td>${p.count}</td><td>${p.done}</td><td>${p.pending}</td>` +
    `<td>${fmt(p.sold)}</td><td>${fmt(-p.fee)}</td><td>${fmt(-p.paid)}</td>` +
    `<td class="${cls(p.profit_usd)}">${fmt(p.profit_usd)}</td><td class="${cls(p.profit_brl)}">${fmt(p.profit_brl, 'R$')}</td>` +
    `<td class="${cls(p.avg_profit)}">${fmt(p.avg_profit)}</td><td>${pct(p.margin)}</td></tr>`;
  return '<table class="mt pt"><thead><tr><th>Repassador</th><th>Boosts</th><th>Feitos</th><th>Pend.</th><th>Vendido</th>' +
    '<th>Taxas</th><th>Pago boosters</th><th>Lucro US$</th><th>Lucro R$</th><th>Lucro/boost</th><th>Margem</th></tr></thead><tbody>' +
    list.map(p => tr(p, esc(p.name) + (p.canceled ? ` <span class="sub">(${p.canceled} canc.)</span>` : ''))).join('') +
    (list.length > 1 ? tr(t, 'Total', 'tot') : '') + '</tbody></table>';
}
function params() {
  return new URLSearchParams({q: $('q').value, game: $('fgame').value, status: $('fstatus').value,
    period: $('fperiod').value, passer: $('fpasser').value, rate: $('rate').value});
}
async function load() {
  const seq = ++loadSeq;
  let r;
  try { r = await api('/api/sales?' + params()); }
  catch (e) { $('conn').textContent = '⚠ sem resposta do app: ' + e.message; return; }
  if (seq !== loadSeq) return;  // resposta antiga chegou depois de uma mais nova
  $('conn').textContent = '';
  PHOTOS = r.photos || {};
  current = r.sales; BOOSTERS = r.boosters; PURCHASES = r.purchases || [];
  PENDING = r.pending_purchases || []; FEES = r.fees || {}; LAST = r;
  render();
  preview();
}
function setStatus(id, status) { return tryDo(async () => { await api('/api/sales/' + id + '/status', 'POST', {status}); await load(); }); }
function del(id) {
  if (!confirm('Excluir esta venda? Ela também some do histórico.')) return;
  return tryDo(async () => { await api('/api/sales/' + id, 'DELETE'); await load(); });
}
async function importText() {
  const f = $('impfile').files[0];
  let text = $('imptext').value;
  if (f && !text) text = await f.text();
  if (!text.trim()) { $('impmsg').textContent = 'Escolha um arquivo ou cole o texto primeiro.'; return; }
  try {
    const j = await api('/api/import', 'POST', {text, date: $('impdate').value, passer: $('imppasser').value});
    $('impmsg').textContent = `Importadas: ${j.inserted} | Já existiam: ${j.duplicates} | Não reconhecidas: ${j.unparsed.length}` +
      (j.unparsed.length ? ' -> ' + j.unparsed.join(' / ') : '');
    load();
  } catch (e) { $('impmsg').textContent = 'Erro: ' + e.message; }
}
async function saveTxt(kind, qs, btn) {
  const t = btn ? btn.textContent : '';
  try {
    const r = await api('/api/export-txt', 'POST', {kind, qs});
    if (btn) { btn.textContent = 'Salvo em Downloads'; btn.title = r.path || ''; setTimeout(() => btn.textContent = t, 3000); }
  } catch (e) {
    window.location = '/api/' + (kind === 'hist' ? 'history' : 'export') + '.txt?' + qs;
  }
}
function exportCsv(ev) { saveTxt('sales', params(), ev && ev.currentTarget); }

/* ---- integração ---- */
// cor do fundo: troca as variaveis do tema e guarda no navegador do app
const THEMES = {
  grafite: ['Grafite', '#0a0d10', '#0f1317', '#151b21', '#1f2830'],
  marinho: ['Azul-marinho', '#070d1a', '#0d1526', '#131d32', '#1d2a44'],
  roxo: ['Roxo noite', '#0e0a17', '#151022', '#1c162d', '#2a2140'],
  verde: ['Verde floresta', '#07110d', '#0c1914', '#12221b', '#1b3328'],
  vinho: ['Vinho', '#140a0d', '#1d0f14', '#26151b', '#3a2029'],
  cafe: ['Café', '#110d09', '#19130e', '#221a13', '#33271d'],
  preto: ['Preto', '#000000', '#0b0b0c', '#131315', '#202024'],
  ardosia: ['Ardósia', '#151a21', '#1c232c', '#232c37', '#313c4a'],
  claro: ['Claro', '#eef1f6', '#ffffff', '#f4f6f9', '#dfe4ec', {text: '#1e2633', muted: '#6b7685', gold: '#0a84c6', pos: '#12a150', neg: '#e5383b', warn: '#c98a00', yel: '#b8860b', hov: '#000'}],
};
// cores de texto/destaque padrao (tema escuro); o tema claro troca essas
const THEME_BASE = {text: '#dfe7ee', muted: '#7b8994', gold: '#3ec5ff', pos: '#2fd49a', neg: '#ff5c5c', warn: '#f5c542', yel: '#facc15', hov: '#fff'};
function applyTheme(k) {
  const t = THEMES[k] || THEMES.grafite, r = document.documentElement.style;
  r.setProperty('--bg', t[1]); r.setProperty('--surface', t[2]); r.setProperty('--surface2', t[3]); r.setProperty('--line', t[4]);
  const extra = Object.assign({}, THEME_BASE, t[5] || {});
  for (const [n, v] of Object.entries(extra)) r.setProperty('--' + n, v);
  document.documentElement.classList.toggle('light', !!t[5]);
  document.documentElement.style.colorScheme = t[5] ? 'light' : 'dark';
  document.querySelectorAll('#thbox .sw').forEach(b => b.classList.toggle('on', b.dataset.k === k));
}
function setTheme(k) { try { localStorage.setItem('tema', k); } catch (e) {} applyTheme(k); }
function toggleThemes(ev) {
  ev.stopPropagation();
  const box = $('thbox');
  if (!box.innerHTML) box.innerHTML = '<div class="thh">Cor do fundo</div>' + Object.entries(THEMES).map(([k, t]) =>
    `<button type="button" class="sw" data-k="${k}" onclick="setTheme('${k}')"><i style="background:${t[4]};box-shadow:inset 0 0 0 5px ${t[3]},0 0 0 1px ${t[4]}"></i>${t[0]}</button>`).join('') +
    `<label class="solid"><input type="checkbox" id="solid_ck" onchange="setSolid(this.checked)"> Cores sólidas <span>(sem brilho e sem transparência)</span></label>`;
  box.hidden = !box.hidden;
  $('solid_ck').checked = document.documentElement.classList.contains('solid');
  let cur = 'grafite'; try { cur = localStorage.getItem('tema') || 'grafite'; } catch (e) {}
  applyTheme(cur);
}
function setSolid(on) { try { localStorage.setItem('solido', on ? '1' : ''); } catch (e) {} document.documentElement.classList.toggle('solid', on); }
try { document.documentElement.classList.toggle('solid', localStorage.getItem('solido') === '1'); } catch (e) {}
document.addEventListener('click', e => { const b = $('thbox'); if (b && !b.hidden && !b.contains(e.target)) b.hidden = true; });
try { applyTheme(localStorage.getItem('tema') || 'grafite'); } catch (e) { applyTheme('grafite'); }
function showView(v) {
  VIEW = v;
  for (const k of ['vendas', 'hist', 'integ']) {
    $(k).style.display = k === v ? '' : 'none';
    $('nav-' + k).classList.toggle('on', k === v);
  }
  if (v === 'integ') loadConfig();
  if (v === 'hist') loadHist();
}
async function loadConfig() {
  const c = await api('/api/config');
  $('c_id').value = c.client_id;
  $('c_token').value = c.token_url;
  $('c_base').value = c.api_base;
  $('c_orders').value = c.orders_url || '';
  $('c_purchases').value = c.purchases_url || '';
  $('ud_url').value = location.origin + '/eldorado.user.js';
  api('/api/eldorado/ingest-status').then(j => {
    $('ing_status').textContent = j.last ? `Último envio do leitor: ${j.last.replace('T', ' ')} · linhas: ${j.rows} · novas: ${j.new} · ligadas: ${j.matched}` : 'O leitor ainda não enviou nada.';
    const sy = j.sync || {};
    $('sync_status').textContent = sy.last_error ? 'Última sincronização automática falhou: ' + sy.last_error
      : (sy.last_run ? `Última sincronização automática: ${sy.last_run} · pedidos novos: ${sy.last_new}` : '');
  }).catch(() => {});
  $('c_secret').value = '';
  $('c_secret').placeholder = c.has_secret ? '•••••• salvo (deixe vazio para manter)' : 'cole o Client Secret';
}
function configBody() {
  return {client_id: $('c_id').value, token_url: $('c_token').value,
    api_base: $('c_base').value, orders_url: $('c_orders').value, purchases_url: $('c_purchases').value,
    client_secret: $('c_secret').value};
}
async function saveConfig() {
  try { await api('/api/config', 'POST', configBody()); $('c_msg').textContent = 'Salvo.'; }
  catch (e) { $('c_msg').textContent = e.message; }
  loadConfig();
}
async function testConfig() {
  await saveConfig();
  $('c_msg').textContent = 'Testando...';
  try { $('c_msg').textContent = (await api('/api/eldorado/test', 'POST', {})).message; }
  catch (e) { $('c_msg').textContent = e.message; }
}
async function probeConfig() {
  await saveConfig();
  $('c_probe').textContent = 'Testando endereços, isso pode levar alguns segundos...';
  try {
    const j = await api('/api/eldorado/probe', 'POST', {});
    $('c_probe').textContent = j.results.map(r =>
      `[${r.status ?? 'erro'}] ${r.url}\n    ${(r.body || '').slice(0, 200).replace(/\n/g, ' ')}`).join('\n\n');
  } catch (e) { $('c_probe').textContent = e.message; }
}
async function syncNow() {
  await saveConfig();
  $('c_probe').textContent = 'Sincronizando...';
  try {
    const j = await api('/api/eldorado/sync', 'POST', {});
    let msg = `Pedidos novos cadastrados: ${j.new}`;
    if (j.new === 0 && j.sample) msg += '\n\nNenhum pedido novo foi reconhecido. Exemplo da resposta recebida (me envie este texto):\n' + JSON.stringify(j.sample, null, 2).slice(0, 1500);
    $('c_probe').textContent = msg;
    load();
  } catch (e) { $('c_probe').textContent = 'Erro: ' + e.message; }
}
async function syncPurchasesNow() {
  await saveConfig();
  $('c_probe').textContent = 'Sincronizando compras...';
  try {
    const j = await api('/api/eldorado/sync-purchases', 'POST', {});
    let msg = `Compras novas cadastradas: ${j.new}`;
    if (j.new === 0 && j.sample) msg += '\n\nNenhuma compra nova foi reconhecida. Exemplo da resposta recebida (me envie este texto):\n' + JSON.stringify(j.sample, null, 2).slice(0, 1500);
    $('c_probe').textContent = msg;
    load();
  } catch (e) { $('c_probe').textContent = 'Erro: ' + e.message; }
}

/* ---- histórico ---- */
let VIEW = 'vendas', HIST = null, histShown = 100, histSeq = 0, hRange = '30d';
try { hRange = localStorage.getItem('hist_range') || '30d'; } catch (e) {}
const HRANGES = [['7d', '7 dias'], ['30d', '30 dias'], ['90d', '90 dias'], ['month', 'Este mês'],
  ['lastmonth', 'Mês passado'], ['year', 'Este ano'], ['all', 'Tudo'], ['custom', 'Personalizado']];
const dstr = d => d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0') + '-' + String(d.getDate()).padStart(2, '0');
const pct = v => (Math.round(v * 10) / 10).toLocaleString('pt-BR', {minimumFractionDigits: 1, maximumFractionDigits: 1}) + '%';

function initHist() {
  $('h_seg').innerHTML = HRANGES.map(([v, l]) =>
    `<button class="seg ${v === hRange ? 'on' : ''}" data-r="${v}" onclick="setHRange(this.dataset.r)">${l}</button>`).join('');
  $('h_custom').style.display = hRange === 'custom' ? '' : 'none';
}
function setHRange(v) {
  hRange = v;
  try { localStorage.setItem('hist_range', v); } catch (e) {}
  if (v === 'custom' && !$('h_from').value) {
    const d = new Date(); $('h_to').value = dstr(d);
    d.setDate(d.getDate() - 29); $('h_from').value = dstr(d);
  }
  initHist();
  loadHist();
}
function histParams() {
  const p = new URLSearchParams({range: hRange, mode: $('h_mode').value, game: $('h_game').value,
    booster: $('h_booster').value, passer: $('h_passer').value, rate: $('rate').value});
  if (hRange === 'custom') { if ($('h_from').value) p.set('from', $('h_from').value); if ($('h_to').value) p.set('to', $('h_to').value); }
  return p;
}
async function loadHist() {
  const seq = ++histSeq;
  let r;
  try { r = await api('/api/history?' + histParams()); }
  catch (e) { $('h_err').textContent = e.message; return; }
  if (seq !== histSeq) return;
  $('h_err').textContent = '';
  HIST = r; histShown = 100;
  renderHist();
}
function exportHist(ev) { saveTxt('hist', histParams(), ev && ev.currentTarget); }
function fillSel(id, list, first) {
  const el = $(id), cur = el.value;
  el.innerHTML = `<option value="">${first}</option>` + list.map(x => `<option value="${esc(x)}" ${x === cur ? 'selected' : ''}>${esc(x)}</option>`).join('');
}
function periodTitle(k, group) { return group === 'month' ? k.slice(5, 7) + '/' + k.slice(0, 4) : shortDate(k); }

function renderHist() {
  const r = HIST, s = r.summary;
  fillSel('h_game', r.games, 'Todos os jogos');
  fillSel('h_booster', r.boosters, 'Todos os boosters');
  const delta = r.delta_pct == null ? '' :
    `<small class="${r.delta_pct >= 0 ? 'pos' : 'neg'}">${r.delta_pct >= 0 ? '▲' : '▼'} ${pct(Math.abs(r.delta_pct))} vs período anterior</small>`;
  $('h_cards').innerHTML = [
    ['#22b573', 'usd', 'Lucro', `${fmt(s.profit_usd)} <span>${fmt(s.profit_brl, 'R$')}</span>`, delta],
    ['#6366f1', 'bag', 'Vendas', s.count, r.prev ? `antes: ${r.prev.count}` : ''],
    ['#0ea5e9', 'up', 'Vendido', fmt(s.sold), 'ticket médio ' + fmt(r.avg_ticket)],
    ['#f7931e', 'gauge', 'Margem', pct(r.margin), 'lucro por venda ' + fmt(r.avg_profit)],
  ].map(([c, i, t, v, sub]) => kcard(c, i, t, v, String(sub).replace(/<[^>]+>/g, ''))).join('');

  const bits = [];
  if (r.best_period) bits.push(`<span class="i">Melhor ${r.group === 'month' ? 'mês' : 'dia'}: <b>${periodTitle(r.best_period.k, r.group)}</b> (${fmt(r.best_period.profit)} · ${r.best_period.count} venda${r.best_period.count === 1 ? '' : 's'})</span>`);
  if (r.best_game) bits.push(`<span class="i">Melhor jogo: <b>${esc(r.best_game.name)}</b> (${fmt(r.best_game.profit)})</span>`);
  if (r.best_booster) bits.push(`<span class="i">Melhor booster: <b>${esc(r.best_booster.name)}</b> (${fmt(r.best_booster.profit)})</span>`);
  if (r.mode === 'feito' && r.pending.count) bits.push(`<span class="i">Pendentes (não contam): <b>${r.pending.count}</b> · lucro previsto <b>${fmt(r.pending.profit_usd)}</b></span>`);
  if (r.range.from) bits.push(`<span class="i">Período: <b>${shortDate(r.range.from)}</b> a <b>${shortDate(r.range.to)}</b></span>`);
  $('h_stats').innerHTML = bits.join('');

  drawChart();
  $('h_passers').innerHTML = passerTable(r.passers);
  $('h_games').innerHTML = barList(r.by_game);
  $('h_boosters').innerHTML = barList(r.by_booster);
  $('h_wd').innerHTML = barList(r.by_weekday, true);
  $('h_clients').innerHTML = barList(r.top_clients);
  $('h_months').innerHTML = r.by_month.length
    ? `<table class="mt"><thead><tr><th>Mês</th><th>Vendas</th><th>Lucro US$</th><th>Lucro R$</th></tr></thead><tbody>` +
      r.by_month.map(m => `<tr><td>${m.k.slice(5, 7)}/${m.k.slice(0, 4)}</td><td>${m.count}</td>` +
        `<td class="${cls(m.profit)}">${fmt(m.profit)}</td><td class="${cls(m.profit_brl)}">${fmt(m.profit_brl, 'R$')}</td></tr>`).join('') + '</tbody></table>'
    : '<div class="empty">Sem dados.</div>';
  renderHistRows();
}
function barList(items, keepZero) {
  const list = keepZero ? items : items.filter(i => i.count || i.profit);
  if (!list.length) return '<div class="empty">Sem dados no período.</div>';
  const max = Math.max(1, ...list.map(i => Math.abs(i.profit)));
  return list.map(i => `<div class="bl"><div class="blt"><span class="nm">${esc(i.name)} <span class="sub">${i.count}x</span></span>` +
    `<b class="${i.profit ? cls(i.profit) : ''}">${fmt(i.profit)}</b></div>` +
    `<div class="blb"><i class="${i.profit < 0 ? 'n' : ''}" style="width:${Math.round(Math.abs(i.profit) / max * 100)}%"></i></div></div>`).join('');
}
function renderHistRows() {
  const r = HIST, shown = r.rows.slice(0, histShown);
  $('h_count').textContent = `· ${r.rows_total} no período`;
  $('h_rows').innerHTML = shown.length ? shown.map(x => `<tr>
    <td class="w">${shortDate(x.date)}</td>
    <td class="clip" title="${esc(x.client)}"><span class="cl">${avatar(x.client)}<span>${esc(x.client)}</span></span></td>
    <td class="w gc">${gameCell(x.game)}</td>
    <td>${esc(x.booster) || '—'}</td>
    <td>${esc(x.passer) || '—'}</td>
    <td class="n">${fmt(x.sold)}</td>
    <td class="n">${x.fee ? fmt(-x.fee) : '—'}</td>
    <td class="n">${x.refund ? fmt(-x.refund) : '—'}</td>
    <td class="n">${x.paid ? `<span class="paidv">${fmt(-x.paid)}</span>` : '—'}</td>
    <td class="n ${cls(x.profit_usd)}">${fmt(x.profit_usd)}</td>
    <td class="n ${cls(x.profit_brl)}">${fmt(x.profit_brl, 'R$')}</td>
    <td class="w"><span class="st st-${esc(x.status)}">${esc(x.status)}</span></td>
    <td class="clip" title="${esc(x.order_id || '')}">${x.order_id ? '#' + esc(String(x.order_id).slice(0, 8)) : ''}</td></tr>`).join('')
    : '<tr><td colspan="13" class="sub" style="padding:14px 8px">Nenhuma venda neste período com esses filtros.</td></tr>';
  const left = Math.min(r.rows.length, r.rows_total) - shown.length;
  $('h_more').innerHTML = left > 0
    ? `<button onclick="histShown += 100; renderHistRows()">Mostrar mais ${Math.min(100, left)}</button> <span class="sub">exibindo ${shown.length} de ${r.rows_total}</span>` : '';
}
function drawChart() {
  const r = HIST, el = $('h_chart'), ser = r.series;
  $('h_ctitle').textContent = r.group === 'month' ? 'Lucro por mês' : 'Lucro por dia';
  if (!ser.length || ser.every(p => !p.count && !p.profit)) { el.innerHTML = '<div class="empty">Nenhuma venda neste período.</div>'; return; }
  const W = Math.max(el.clientWidth, 320), H = 230, L = 46, R = 52, T = 10, B = 22;
  const iw = W - L - R, ih = H - T - B, n = ser.length;
  const hi = Math.max(0, ...ser.map(p => p.profit)), lo = Math.min(0, ...ser.map(p => p.profit)), span = (hi - lo) || 1;
  const y = v => T + ih * (hi - v) / span;
  const chi = Math.max(0, ...ser.map(p => p.cum)), clo = Math.min(0, ...ser.map(p => p.cum)), cspan = (chi - clo) || 1;
  const yc = v => T + ih * (chi - v) / cspan;
  const bw = iw / n, barW = Math.max(1, Math.min(30, bw * 0.72));
  const ax = v => span < 10 ? v.toFixed(1) : String(Math.round(v));
  let g = '';
  for (let i = 0; i <= 3; i++) {
    const v = lo + span * i / 3, yy = y(v);
    g += `<line class="gl" x1="${L}" x2="${W - R}" y1="${yy}" y2="${yy}"/><text x="${L - 6}" y="${yy + 3}" text-anchor="end">${ax(v)}</text>`;
  }
  g += `<line class="gl z" x1="${L}" x2="${W - R}" y1="${y(0)}" y2="${y(0)}"/>`;
  g += `<text class="tg" x="${W - R + 6}" y="${yc(chi) + 3}">${Math.round(chi)}</text>`;
  if (clo < 0) g += `<text class="tg" x="${W - R + 6}" y="${yc(clo) + 3}">${Math.round(clo)}</text>`;
  const step = Math.max(1, Math.ceil(n / Math.max(2, Math.floor(iw / 56))));
  let line = '';
  ser.forEach((p, i) => {
    const cx = L + bw * (i + .5), y0 = y(0), h = p.profit === 0 ? 0 : Math.max(1, Math.abs(y(p.profit) - y0));
    g += `<rect class="${p.profit >= 0 ? 'bp' : 'bn'}" x="${(cx - barW / 2).toFixed(1)}" y="${(p.profit >= 0 ? y0 - h : y0).toFixed(1)}" width="${barW.toFixed(1)}" height="${h.toFixed(1)}" rx="1"/>`;
    line += `${cx.toFixed(1)},${yc(p.cum).toFixed(1)} `;
    if (i % step === 0) {
      const lab = r.group === 'month' ? p.k.slice(5, 7) + '/' + p.k.slice(2, 4) : p.k.slice(8, 10) + '/' + p.k.slice(5, 7);
      g += `<text x="${cx.toFixed(1)}" y="${H - 6}" text-anchor="middle">${lab}</text>`;
    }
  });
  if (n > 1) g += `<polyline class="cl" points="${line.trim()}"/>`;
  ser.forEach((p, i) => {
    const tip = `${periodTitle(p.k, r.group)}: ${p.count} venda${p.count === 1 ? '' : 's'} · lucro ${fmt(p.profit)} · acumulado ${fmt(p.cum)}`;
    g += `<rect class="hv" x="${(L + bw * i).toFixed(1)}" y="${T}" width="${bw.toFixed(1)}" height="${ih}"><title>${esc(tip)}</title></rect>`;
  });
  el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" width="${W}" height="${H}">${g}</svg>`;
}
let resizeT = null;
window.addEventListener('resize', () => { clearTimeout(resizeT); resizeT = setTimeout(() => { if (VIEW === 'hist' && HIST) drawChart(); }, 150); });

// girar a rodinha do mouse sobre um campo numérico focado alterava o valor sem querer
document.addEventListener('wheel', () => {
  const a = document.activeElement;
  if (a && a.type === 'number') a.blur();
}, {passive: true});

$('impdate').value = todayStr();
initPassers();
initHist();
resetForm();
load();
autoRate();
setInterval(autoRate, 600000);
setInterval(() => {  // atualização automática, sem atrapalhar quem está mexendo na tabela
  const a = document.activeElement;
  if (QB_ID !== null || (a && a.closest && a.closest('#rows'))) return;
  if (VIEW === 'hist') { if (!(a && a.closest && a.closest('.hbar'))) loadHist(); return; }
  if (VIEW === 'vendas') load();
}, 60000);
</script>
</body></html>
"""


CONFIG_PATH = os.path.join(BASE, "config.json")


CRED_TARGET = "ControleBoosts/eldorado-client-secret"

if os.name == "nt":
    import ctypes
    from ctypes import wintypes

    class _CRED(ctypes.Structure):
        _fields_ = [("Flags", wintypes.DWORD), ("Type", wintypes.DWORD), ("TargetName", wintypes.LPWSTR),
                    ("Comment", wintypes.LPWSTR), ("LastWritten", wintypes.FILETIME),
                    ("CredentialBlobSize", wintypes.DWORD), ("CredentialBlob", ctypes.POINTER(ctypes.c_char)),
                    ("Persist", wintypes.DWORD), ("AttributeCount", wintypes.DWORD),
                    ("Attributes", ctypes.c_void_p), ("TargetAlias", wintypes.LPWSTR),
                    ("UserName", wintypes.LPWSTR)]


def secret_get():
    """client secret guardado no gerenciador de credenciais do windows (fora do onedrive)"""
    if os.name != "nt":
        return None
    p = ctypes.POINTER(_CRED)()
    if not ctypes.windll.advapi32.CredReadW(CRED_TARGET, 1, 0, ctypes.byref(p)):
        return None
    try:
        return ctypes.string_at(p.contents.CredentialBlob, p.contents.CredentialBlobSize).decode("utf-16-le")
    finally:
        ctypes.windll.advapi32.CredFree(p)


def secret_set(value):
    blob = value.encode("utf-16-le")
    buf = ctypes.create_string_buffer(blob, len(blob))
    c = _CRED()
    c.Type = 1  # CRED_TYPE_GENERIC
    c.TargetName = CRED_TARGET
    c.UserName = "eldorado"
    c.CredentialBlobSize = len(blob)
    c.CredentialBlob = ctypes.cast(buf, ctypes.POINTER(ctypes.c_char))
    c.Persist = 2  # CRED_PERSIST_LOCAL_MACHINE
    if not ctypes.windll.advapi32.CredWriteW(ctypes.byref(c), 0):
        raise OSError("não consegui gravar o Client Secret no cofre do Windows")


def _write_config(d):
    with open(CONFIG_PATH, "w", encoding="utf-8") as f:
        json.dump(d, f, indent=2)


def load_config():
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            d = json.load(f)
    except (OSError, ValueError):
        d = {}
    if os.name == "nt":
        old = d.pop("client_secret", None)
        if old:  # secret antigo no arquivo: passa pro cofre e tira do config.json
            try:
                secret_set(old)
                _write_config(d)
            except OSError:
                d["client_secret"] = old
                return d
        v = secret_get()
        if v:
            d["client_secret"] = v
    return d


def save_config(d):
    d = dict(d)
    if os.name == "nt" and d.get("client_secret"):
        sec = d.pop("client_secret")
        try:
            if secret_get() != sec:
                secret_set(sec)
        except OSError:
            d["client_secret"] = sec
    _write_config(d)


class _KeepMethodRedirect(__import__("urllib.request", fromlist=["HTTPRedirectHandler"]).HTTPRedirectHandler):
    """urllib troca POST por GET ao seguir redirect 301/302/303, o que gera
    405 em endpoints que só aceitam POST. Este handler mantém o método e o
    corpo originais no redirecionamento."""
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        import urllib.request
        new = urllib.request.Request(
            newurl, data=req.data, headers=req.headers,
            origin_req_host=req.origin_req_host, unverifiable=True,
            method=req.get_method(),
        )
        new.redirect_chain = getattr(req, "redirect_chain", [req.full_url]) + [newurl]
        return new


def eldorado_token(cfg):
    """Client credentials: troca client_id/client_secret por um access token."""
    import urllib.parse
    import urllib.request
    opener = urllib.request.build_opener(_KeepMethodRedirect)
    if not (cfg.get("token_url") and cfg.get("client_id") and cfg.get("client_secret")):
        raise ValueError("Preencha URL do token, Client ID e Client Secret.")
    payload = {"client_id": cfg["client_id"], "client_secret": cfg["client_secret"]}
    full_payload = {**payload, "grant_type": "client_credentials"}
    pascal = {"ClientId": cfg["client_id"], "ClientSecret": cfg["client_secret"]}
    camel = {"clientId": cfg["client_id"], "clientSecret": cfg["client_secret"]}
    # O servidor só aceita JSON (formulário dá 415) e espera os nomes dos campos
    # em PascalCase: tentamos primeiro o formato que bate com o erro já visto.
    attempts = [
        ("JSON PascalCase (ClientId/ClientSecret)", "application/json",
         json.dumps(pascal).encode(), {}),
        ("JSON camelCase (clientId/clientSecret)", "application/json",
         json.dumps(camel).encode(), {}),
        ("JSON snake_case + grant_type", "application/json",
         json.dumps(full_payload).encode(), {}),
    ]
    errors = []
    for label, ctype, data, extra in attempts:
        req = urllib.request.Request(cfg["token_url"], data=data, method="POST", headers={
            "Content-Type": ctype,
            "Accept": "application/json",
            "User-Agent": "ControleBoosts/1.0",
            **extra,
        })
        try:
            with opener.open(req, timeout=20) as r:
                final = r.geturl()
                note = f" (redirecionado para {final})" if final != cfg["token_url"] else ""
                note += f" Formato aceito: {label}."
                return {**json.loads(r.read()), "_note": note}
        except urllib.error.HTTPError as e:
            body = e.read().decode("utf-8", "replace")[:180]
            final = e.geturl() if hasattr(e, "geturl") else cfg["token_url"]
            where = f" -> {final}" if final != cfg["token_url"] else ""
            errors.append(f"[{label}] HTTP {e.code}{where}: {body or '(resposta vazia)'}")
        except urllib.error.URLError as e:
            raise ValueError(f"Não consegui conectar: {e.reason}")
    raise ValueError("Nenhum formato foi aceito.\n" + "\n".join(errors))


_TOKEN = {"key": None, "access": None, "exp": 0.0}
_TOKEN_LOCK = threading.Lock()


def access_token(cfg, fresh=False):
    """pede token so quando o anterior venceu (antes era 2 pedidos por minuto)"""
    key = (cfg.get("token_url"), cfg.get("client_id"), cfg.get("client_secret"))
    with _TOKEN_LOCK:
        if not fresh and _TOKEN["key"] == key and time.time() < _TOKEN["exp"]:
            return _TOKEN["access"]
        tok = eldorado_token(cfg)
        access = tok.get("access_token") or tok.get("accessToken") or tok.get("token")
        if not access:
            raise ValueError("Token recebido, mas sem campo de access_token.")
        try:
            life = float(tok.get("expires_in") or tok.get("expiresIn") or 600)
        except (TypeError, ValueError):
            life = 600
        _TOKEN.update(key=key, access=access, exp=time.time() + max(30, life - 60))
        return access


def api_get(cfg, url):
    """GET autenticado; se o token caiu (401) pede outro e tenta uma vez de novo"""
    import urllib.error
    import urllib.request
    for fresh in (False, True):
        req = urllib.request.Request(url, method="GET", headers={
            "Authorization": f"Bearer {access_token(cfg, fresh)}",
            "Accept": "application/json",
            "User-Agent": "ControleBoosts/1.0",
        })
        try:
            with build_opener_keep().open(req, timeout=20) as r:
                return json.loads(r.read())
        except urllib.error.HTTPError as e:
            if e.code == 401 and not fresh:
                continue
            raise


CANDIDATE_PATHS = [
    "seller/orders", "orders", "seller-orders", "seller/order",
    "v1/seller/orders", "seller/orders?page=1&pageSize=5",
    "seller/offers", "offers", "seller/me", "me", "seller/account",
    "seller/profile", "account",
]


def eldorado_probe(cfg):
    """Tenta uma lista de endereços prováveis para achar onde ficam os pedidos.
    Só faz GET (leitura), nunca POST/PUT/DELETE, para não alterar nada."""
    import urllib.error
    import urllib.request
    tok = eldorado_token(cfg)
    access = tok.get("access_token") or tok.get("accessToken") or tok.get("token")
    if not access:
        raise ValueError(f"Token recebido, mas sem campo de access_token. Resposta: {tok}")

    parsed_base = cfg.get("api_base", "").strip().rstrip("/")
    bases = [parsed_base] if parsed_base else []
    # Deriva a base do endereço do token (ex: https://www.eldorado.gg/api/authentication/seller/token -> https://www.eldorado.gg/api)
    tu = cfg["token_url"]
    if "/api/" in tu:
        bases.append(tu.split("/api/")[0] + "/api")
    bases.append("https://www.eldorado.gg/api")
    bases = list(dict.fromkeys(b for b in bases if b))

    opener = urllib.request.build_opener(_KeepMethodRedirect)
    results = []
    seen = set()
    for base in bases:
        for path in CANDIDATE_PATHS:
            url = f"{base}/{path}"
            if url in seen:
                continue
            seen.add(url)
            req = urllib.request.Request(url, method="GET", headers={
                "Authorization": f"Bearer {access}",
                "Accept": "application/json",
                "User-Agent": "ControleBoosts/1.0",
            })
            try:
                with opener.open(req, timeout=12) as r:
                    body = r.read(400).decode("utf-8", "replace")
                    results.append({"url": url, "status": r.status, "body": body})
            except urllib.error.HTTPError as e:
                body = e.read(400).decode("utf-8", "replace")
                results.append({"url": url, "status": e.code, "body": body})
            except urllib.error.URLError as e:
                results.append({"url": url, "status": None, "body": str(e.reason)})
    return results


SYNC_STATE = {"last_run": None, "last_new": 0, "last_error": None, "sample": None}


def _pick(d, *keys):
    for k in keys:
        if isinstance(d, dict) and d.get(k) not in (None, ""):
            return d[k]
    return None


def extract_orders(data):
    """Aceita lista direta ou objeto com items/data/results/orders."""
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        for k in ("items", "data", "results", "orders", "content"):
            if isinstance(data.get(k), list):
                return data[k]
    return []


def fetch_sold_orders(cfg):
    import urllib.request
    url = cfg.get("orders_url", "").strip()
    if not url:
        raise ValueError("Informe a URL da lista de pedidos vendidos na aba Integração.")
    return api_get(cfg, url)


def _amount(o):
    p = _pick(o, "price", "amount", "total", "totalPrice")
    if isinstance(p, dict):
        p = p.get("amount")
    try:
        return float(p or 0)
    except (TypeError, ValueError):
        return 0.0


def _state_str(o):
    s = _pick(o, "status", "orderStatus")
    if s is None and isinstance(o.get("state"), dict):
        s = o["state"].get("state")
    return str(s or "")


def local_dt(s):
    """data da api vem em utc (termina em Z): converte pro horario do pc.
    antes cortava o texto e venda feita depois das 21h caia no dia seguinte"""
    s = str(s or "").strip()
    if not s:
        return None
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
    except ValueError:
        m = re.match(r"^(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2})(?:\.\d+)?(Z|[+-]\d{2}:\d{2})?$", s)
        if not m:
            return None
        dt = datetime.fromisoformat(m.group(1) + (m.group(2) or "").replace("Z", "+00:00"))
    if dt.tzinfo is not None:
        dt = dt.astimezone().replace(tzinfo=None)
    return dt


def _date_str(o):
    d = _pick(o, "createdDate", "orderedAt", "createdAt", "ordered_date", "date")
    if d is None and isinstance(o.get("state"), dict):
        d = o["state"].get("createdDate")
    dt = local_dt(d)
    return dt.date().isoformat() if dt else str(d or "")[:10]


def _name_of(v):
    """Aceita texto direto ou objeto com name/title/gameName/username."""
    if isinstance(v, dict):
        return _pick(v, "name", "title", "gameName", "game", "username", "displayName") or ""
    return v or ""


def _game_str(o):
    """Procura o nome do jogo em vários formatos possíveis do Eldorado."""
    candidates = [
        o.get("game"), o.get("gameName"), o.get("orderName"), o.get("order_name"),
        o.get("title"), o.get("itemName"), o.get("productName"),
    ]
    for key in ("offer", "item", "product", "listing"):
        sub = o.get(key)
        if isinstance(sub, dict):
            candidates += [sub.get("game"), sub.get("gameName"), sub.get("title"), sub.get("name")]
    for g in candidates:
        name = _name_of(g)
        if name and str(name).strip():
            return norm_game(str(name))
    od = o.get("orderOfferDetails")
    gid = str(od.get("gameId") or "") if isinstance(od, dict) else ""
    return game_from_id(gid or o.get("gameId") or o.get("game_id"))


def game_from_id(gid):
    gid = str(gid or "").strip()
    if not gid:
        return ""
    ids = {**GAME_IDS, **{str(k): v for k, v in (load_config().get("game_ids") or {}).items()}}
    return norm_game(ids.get(gid, ""))


def _seller_of(o):
    """Quem vendeu (o booster, para compras)."""
    for k in ("seller", "sellerName", "seller_name", "sellerUsername"):
        v = o.get(k)
        name = _name_of(v) if isinstance(v, dict) else v
        if name and str(name).strip():
            return str(name).strip()
    return ""


def status_from_eldorado(raw):
    """Converte o estado do Eldorado para o status do app."""
    s = (raw or "").lower()
    if "cancel" in s:
        return "cancelado"
    if any(k in s for k in ("pend", "await", "progress", "process", "pendente", "andamento")):
        return "pendente"  # antes "Pending delivery" caía em "feito" por conter "deliver"
    if any(k in s for k in ("complet", "deliver", "finish", "conclu", "feito")):
        return "feito"
    return "pendente"


def sync_once():
    """Busca pedidos vendidos e cadastra só os novos. Retorna quantos entraram."""
    cfg = load_config()
    data = fetch_sold_orders(cfg)
    orders = extract_orders(data)
    SYNC_STATE["sample"] = orders[0] if orders else data
    new = 0
    c = conn()
    for o in orders:
        if not isinstance(o, dict):
            continue
        ptype = str(_pick(o, "type", "orderType", "category") or "").lower()
        if ptype and "boost" not in ptype:
            continue  # ignora doações e itens que não são boost
        order_id = str(_pick(o, "id", "orderId", "order_id") or "")
        if not order_id:
            continue
        seen = c.execute("SELECT sale_id, eldo_status FROM orders_seen WHERE order_id=?", (order_id,)).fetchone()
        if seen:
            state = status_from_eldorado(_state_str(o))
            # só mexe na venda quando o Eldorado MUDOU de estado; antes, a cada minuto o app
            # voltava para "pendente" o que você tinha marcado como feito/sumiu à mão
            if seen["eldo_status"] is not None and seen["eldo_status"] != state:
                c.execute("UPDATE sales SET status=? WHERE id=? AND status<>'cancelado'",
                          (state, seen["sale_id"]))
            if seen["eldo_status"] != state:
                c.execute("UPDATE orders_seen SET eldo_status=? WHERE order_id=?", (state, order_id))
            continue
        buyer = str(_pick(o, "buyer", "buyerName", "buyer_name", "buyerUsername") or "")
        if isinstance(_pick(o, "buyer"), dict):
            buyer = str(_pick(o["buyer"], "username", "name") or "")
        game = _game_str(o)
        price = _amount(o)
        when = _date_str(o)
        status = status_from_eldorado(_state_str(o))
        if price <= 0:
            continue
        cur = c.execute(
            "INSERT INTO sales (date, client, game, buyer, booster, sold, fee_pct, paid, refund, status, notes, order_id) "
            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
            (when or date.today().isoformat(), buyer or "eldorado", norm_game(game), buyer,
             "", price, fee_for(game), 0, 0, status, f"Eldorado #{order_id}", order_id),
        )
        c.execute("INSERT INTO orders_seen (order_id, sale_id, eldo_status) VALUES (?,?,?)", (order_id, cur.lastrowid, status))
        new += 1
    c.commit()
    c.close()
    SYNC_STATE.update(last_run=date.today().isoformat(), last_new=new, last_error=None)
    return new


PURCHASE_STATE = {"last_new": 0, "last_error": None, "sample": None}


def sync_purchases():
    """Baixa os pedidos que você comprou dos boosters e guarda os novos."""
    cfg = load_config()
    url = cfg.get("purchases_url", "").strip()
    if not url:
        raise ValueError("Informe a URL dos pedidos comprados na aba Integração.")
    import urllib.error
    try:
        data = api_get(cfg, url)
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", "replace")[:300]
        if e.code == 403 and "Seller API" in body:
            PURCHASE_STATE["blocked"] = True
            raise ValueError(
                "O Eldorado não libera a lista de compras para a API de vendedor (HTTP 403). "
                "Use o botão \"+ comprei de...\" na linha da venda para registrar o booster e o valor.")
        raise ValueError(f"Eldorado recusou (HTTP {e.code}). Resposta: {body or '(vazia)'}")
    PURCHASE_STATE["blocked"] = False
    orders = extract_orders(data)
    PURCHASE_STATE["sample"] = orders[0] if orders else data
    new = 0
    c = conn()
    for o in orders:
        if not isinstance(o, dict):
            continue
        oid = str(_pick(o, "id", "orderId", "order_id") or "")
        if not oid or c.execute("SELECT 1 FROM purchases WHERE order_id=?", (oid,)).fetchone():
            continue
        seller = _seller_of(o)
        game = _game_str(o)
        price = _amount(o)
        when = _date_str(o)
        status = _state_str(o)
        if not seller or price <= 0:
            continue
        c.execute(
            "INSERT INTO purchases (order_id, seller, game, price, status, date, sale_id) VALUES (?,?,?,?,?,?,NULL)",
            (oid, seller, game, price, status, when),
        )
        new += 1
    c.commit()
    c.close()
    PURCHASE_STATE.update(last_new=new, last_error=None)
    return new


def build_opener_keep():
    import urllib.request
    return urllib.request.build_opener(_KeepMethodRedirect)


def _poller():
    import time
    while True:
        time.sleep(60)
        cfg = load_config()
        if cfg.get("orders_url") and cfg.get("client_id"):
            try:
                sync_once()
            except Exception as e:  # não derruba o app se a API falhar
                SYNC_STATE["last_error"] = str(e)
            finally:
                close_leaked()
        if cfg.get("purchases_url") and cfg.get("client_id") and not PURCHASE_STATE.get("blocked"):
            try:
                sync_purchases()
            except Exception as e:
                PURCHASE_STATE["last_error"] = str(e)
            finally:
                close_leaked()

# ---------------------------------------------------------------- cotação do dólar (google finance)
RATE_URL = "https://www.google.com/finance/quote/USD-BRL"
_RATE = {"rate": None, "at": 0.0, "quote_ts": None}
_RATE_LOCK = threading.Lock()


def usd_brl():
    """cotacao USD/BRL do google finance, guardada por 10 min"""
    import urllib.request
    with _RATE_LOCK:
        if _RATE["rate"] and time.time() - _RATE["at"] < 600:
            return dict(_RATE)
        req = urllib.request.Request(RATE_URL, headers={
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130 Safari/537.36",
            "Accept-Language": "en-US"})
        with urllib.request.urlopen(req, timeout=15) as r:
            html = r.read().decode("utf-8", "replace")
        m = re.search(r'"USD / BRL",\d+,null,\[([\d.]+),[^\]]*\],null,[\d.]+,null,null,null,\[(\d+)\]', html) \
            or re.search(r'"USD / BRL",\d+,null,\[([\d.]+),', html) \
            or re.search(r'data-last-price="([\d.]+)"', html)
        if not m:
            raise ValueError("Não achei a cotação na página do Google Finance.")
        rate = round(float(m.group(1)), 4)
        if not 1 < rate < 20:
            raise ValueError(f"Cotação estranha vinda do Google: {rate}")
        ts = m.group(2) if m.lastindex and m.lastindex >= 2 else None
        _RATE.update(rate=rate, at=time.time(),
                     quote_ts=datetime.fromtimestamp(int(ts)).isoformat(timespec="minutes") if ts else None)
        return dict(_RATE)


# ---------------------------------------------------------------- leitor automático de compras
INGEST_STATE = {"last": None, "rows": 0, "new": 0, "matched": 0}
INGEST_DAYS = 7  # só aceita compras dos últimos 7 dias (evita puxar o histórico antigo)
SERVER_PORT = {"port": PORT}


def get_ingest_token():
    cfg = load_config()
    t = cfg.get("ingest_token")
    if not t:
        t = secrets.token_hex(16)
        cfg["ingest_token"] = t
        save_config(cfg)
    return t


def parse_eldorado_date(s):
    iso = local_dt(s) if re.match(r"^\d{4}-\d{2}-\d{2}T", str(s or "")) else None
    if iso:
        return iso
    s = re.sub(r"\s+", " ", str(s or "").replace("\u202f", " ").replace("\xa0", " ")).strip()
    for f in ("%b %d, %Y, %I:%M:%S %p", "%b %d, %Y, %I:%M %p", "%b %d, %Y"):
        try:
            return datetime.strptime(s, f)
        except ValueError:
            pass
    return None


def parse_money(v):
    m = re.sub(r"[^\d.,]", "", str(v or ""))
    try:
        return parse_num(m) if m else 0.0
    except ValueError:
        return 0.0


def unlink_purchase(c, order_id, sale_id):
    """Compra cancelada: desfaz o vínculo e tira booster/valor da venda."""
    if sale_id:
        c.execute("UPDATE sales SET booster='', paid=0, paid_on=NULL WHERE id=? AND paid_on IS NULL", (sale_id,))
    c.execute("UPDATE purchases SET sale_id=NULL WHERE order_id=?", (order_id,))


def ingest_purchases(rows):
    """Recebe as linhas lidas da página de compras do Eldorado e cadastra as novas."""
    cutoff = date.today() - timedelta(days=INGEST_DAYS)
    new = 0
    c = conn()
    for r in rows:
        seller = str(r.get("seller") or "").strip()
        price = parse_money(r.get("price"))
        dt = parse_eldorado_date(r.get("ordered"))
        status = str(r.get("status") or "").strip()
        game = norm_game(str(r.get("game") or "")) or game_from_id(r.get("game_id"))
        typ = str(r.get("type") or "")
        if not seller or price <= 0 or not dt:
            continue
        if typ and "boost" not in typ.lower():
            continue
        if dt.date() < cutoff:
            continue
        ts = dt.isoformat(timespec="seconds")
        oid = str(r.get("order_id") or "").strip()
        if not oid:
            oid = "web-" + hashlib.sha1(f"{seller}|{ts}|{price}".encode()).hexdigest()[:12]
        ex = c.execute(
            "SELECT order_id, sale_id FROM purchases WHERE order_id=? OR (seller=? AND ts=? AND price=?)",
            (oid, seller, ts, price)).fetchone()
        if ex:
            c.execute("UPDATE purchases SET status=? WHERE order_id=?", (status, ex["order_id"]))
            if "cancel" in status.lower():
                unlink_purchase(c, ex["order_id"], ex["sale_id"])
            continue
        c.execute(
            "INSERT INTO purchases (order_id, seller, game, price, status, date, sale_id, ts) VALUES (?,?,?,?,?,?,NULL,?)",
            (oid, seller, game, price, status, dt.date().isoformat(), ts))
        new += 1
    c.commit()
    c.close()
    matched = auto_match()
    INGEST_STATE.update(last=datetime.now().isoformat(timespec="seconds"),
                        rows=len(rows), new=new, matched=matched)
    return new, matched


def auto_match():
    """Liga cada compra nova à venda mais antiga ainda sem booster, do mesmo jogo.
    Janela: venda de até 2 dias antes até 1 dia depois da compra; venda precisa ser maior que o valor pago."""
    c = conn()
    purchases = c.execute(
        "SELECT order_id, game, price, date FROM purchases WHERE sale_id IS NULL AND ts IS NOT NULL "
        "AND lower(COALESCE(status,'')) NOT LIKE '%cancel%' ORDER BY ts ASC").fetchall()
    matched = 0
    for p in purchases:
        try:
            pd = date.fromisoformat(p["date"])
        except (TypeError, ValueError):
            continue
        lo = (pd - timedelta(days=2)).isoformat()
        hi = (pd + timedelta(days=1)).isoformat()
        sale = c.execute(
            "SELECT id FROM sales WHERE COALESCE(booster,'')='' AND status<>'cancelado' AND paid=0 "
            "AND COALESCE(order_id,'')<>'' "  # so venda que veio do eldorado; manual sem booster e de proposito
            "AND date BETWEEN ? AND ? AND sold>? AND (game=? OR COALESCE(game,'')='') "
            "ORDER BY (game=?) DESC, date ASC, id ASC LIMIT 1",
            (lo, hi, p["price"], p["game"], p["game"])).fetchone()
        if not sale:
            continue
        seller = c.execute("SELECT seller FROM purchases WHERE order_id=?", (p["order_id"],)).fetchone()[0]
        c.execute("UPDATE sales SET booster=?, paid=?, paid_on=NULL, payable_hidden=0 WHERE id=?",
                  (seller, p["price"], sale["id"]))
        c.execute("UPDATE purchases SET sale_id=? WHERE order_id=?", (sale["id"], p["order_id"]))
        matched += 1
    c.commit()
    c.close()
    return matched


USERSCRIPT = r"""// ==UserScript==
// @name         Controle de Boosts - leitor de compras Eldorado
// @namespace    controle-boosts
// @version      1.3
// @description  Lê suas compras do Eldorado e envia para o app no seu PC
// @match        https://www.eldorado.gg/*
// @match        https://eldorado.gg/*
// @grant        GM_xmlhttpRequest
// @grant        GM_setClipboard
// @connect      127.0.0.1
// @connect      localhost
// @run-at       document-idle
// @updateURL    http://127.0.0.1:__PORT__/eldorado.user.js
// @downloadURL  http://127.0.0.1:__PORT__/eldorado.user.js
// ==/UserScript==
(function () {
  const PORTS = __PORTS__;      // o app sempre abre numa dessas
  let port = __PORT__;
  const TOKEN = '__TOKEN__';
  const RELOAD_SECONDS = 180;   // so no modo tabela: recarrega a pagina de compras (0 = desligado)
  // mesma lista que a pagina "Purchased orders" do eldorado pede (getBuyerOrders), com a sessao do navegador
  const API = '/api/v1/orders/me/buyer/orders?cursorValue=' + encodeURIComponent('9999-99-99 99:99:99.999999999999999-9999-9999-9999-999999999999') +
    '&pageSize=50&pageDirection=Next&isAscendingDateOrder=false&ignorePendingReviewOrders=false&displayFilter=DisplayBuyingOrders&orderGroup=Regular';
  const API_EVERY = 60000;
  const PENDING = /^(paid|initialized|inprogress|in progress|delivering|pending)/i;
  let lastSig = '', lastSent = 0, reloadTimer = null, diag = '', mode = 'api', apiFails = 0, lastApi = 0, domSince = 0;
  // com varias abas do eldorado abertas, so uma le (antes cada aba pedia a lista sozinha)
  const ME = Math.random().toString(36).slice(2), LEAD = 'cb_leitor_aba';
  function isLeader() {
    try {
      const cur = JSON.parse(localStorage.getItem(LEAD) || 'null');
      if (cur && cur.id !== ME && Date.now() - cur.t < 20000) return false;
      localStorage.setItem(LEAD, JSON.stringify({ id: ME, t: Date.now() }));
    } catch (e) {}
    return true;
  }
  window.addEventListener('beforeunload', () => { try { const cur = JSON.parse(localStorage.getItem(LEAD) || 'null'); if (cur && cur.id === ME) localStorage.removeItem(LEAD); } catch (e) {} });

  const badge = document.createElement('div');
  badge.style.cssText = 'position:fixed;right:12px;bottom:12px;z-index:2147483647;background:#15181c;color:#e8eaed;border:2px solid #d9a94e;border-radius:8px;padding:8px 12px;font:12px Segoe UI,Arial;cursor:pointer;max-width:340px';
  (document.body || document.documentElement).appendChild(badge);
  badge.onclick = () => { if (diag) { GM_setClipboard(diag); badge.textContent += ' [diagnóstico copiado: cole no chat]'; } };
  const say = (t, color) => { badge.style.borderColor = color || '#d9a94e'; badge.textContent = t; };
  say('Leitor Controle de Boosts ativo. Procurando a tabela de compras...');

  const txt = e => (e.innerText || e.textContent || '').replace(/\s+/g, ' ').trim();
  const GUID = /[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}/i;

  function mapHeader(low) {
    const map = {};
    low.forEach((s, j) => {
      if (s.startsWith('order name')) map.game = j;
      else if (s === 'type') map.type = j;
      else if (s === 'seller') map.seller = j;
      else if (s.startsWith('ordered date')) map.ordered = j;
      else if (s.startsWith('order status')) map.status = j;
      else if (s === 'price') map.price = j;
    });
    return (map.seller != null && map.ordered != null && map.status != null && map.price != null) ? map : null;
  }

  function toRow(el, cs, map) {
    const ordered = cs[map.ordered] || '', price = cs[map.price] || '';
    if (!/\d{4}/.test(ordered) || !/\d/.test(price)) return null;
    const m = el.outerHTML.match(GUID);
    return { game: cs[map.game], type: map.type != null ? cs[map.type] : '', seller: cs[map.seller],
             ordered, status: cs[map.status], price, order_id: m ? m[0] : '' };
  }

  function scanTable() {
    const rows = Array.from(document.querySelectorAll('tr,[role="row"]'));
    const cellsOf = r => { let c = r.querySelectorAll('th,td,[role="columnheader"],[role="cell"],[role="gridcell"]'); if (!c.length) c = r.children; return Array.from(c); };
    for (let i = 0; i < rows.length; i++) {
      const map = mapHeader(cellsOf(rows[i]).map(txt).map(s => s.toLowerCase()));
      if (!map) continue;
      const out = [];
      for (let k = i + 1; k < rows.length; k++) { const r = toRow(rows[k], cellsOf(rows[k]).map(txt), map); if (r) out.push(r); }
      diag = 'metodo=tabela map=' + JSON.stringify(map) + '\n' + (rows[i + 1] ? rows[i + 1].outerHTML.slice(0, 2500) : '');
      return out;
    }
    return null;
  }

  function scanDivs() {
    const all = Array.from(document.querySelectorAll('body *'));
    const leaf = e => e.children.length <= 1 && txt(e).length < 40;
    const od = all.find(e => leaf(e) && txt(e).toLowerCase().startsWith('ordered date'));
    if (!od) return null;
    let hdr = od;
    while (hdr.parentElement && !(/seller/i.test(txt(hdr)) && /order status/i.test(txt(hdr)) && /price/i.test(txt(hdr)))) hdr = hdr.parentElement;
    while (hdr.children.length === 1) hdr = hdr.children[0];
    const hc = Array.from(hdr.children);
    const map = mapHeader(hc.map(txt).map(s => s.toLowerCase()));
    if (!map) { diag = 'metodo=div cabecalho nao mapeou: ' + JSON.stringify(hc.map(txt)); return null; }
    const out = [];
    for (const e of all) {
      if (e === hdr || hdr.contains(e) || !(hdr.compareDocumentPosition(e) & 4)) continue;
      if (e.children.length !== hc.length) continue;
      const r = toRow(e, Array.from(e.children).map(txt), map);
      if (r) out.push(r);
    }
    diag = 'metodo=div map=' + JSON.stringify(map) + '\nlinhas=' + out.length + '\n' + hdr.outerHTML.slice(0, 1200);
    return out;
  }

  async function viaApi() {
    const r = await fetch(API, { credentials: 'include', headers: { Accept: 'application/json' } });
    if (!r.ok) throw new Error('HTTP ' + r.status);
    const j = await r.json();
    const list = Array.isArray(j) ? j : (j.results || j.items || j.orders || []);
    if (!Array.isArray(list)) throw new Error('formato inesperado');
    return list.map(o => {
      const st = (o.state && o.state.state) || o.status || '', od = o.orderOfferDetails || {};
      return { order_id: o.id || '', seller: o.sellerUsername || '', price: String((o.totalPrice && o.totalPrice.amount) || ''),
               ordered: o.createdDate || (o.state && o.state.createdDate) || '', status: PENDING.test(st) ? 'Pending delivery' : st,
               game: '', game_id: od.gameId || '', type: od.category || od.gameCategoryTitle || '' };
    });
  }

  function send(rows, how, i) {
    i = i || 0;
    const order = [port, ...PORTS.filter(p => p !== port)];
    if (i >= order.length) { say('Controle de Boosts: não consegui falar com o app. Ele está aberto no PC?', '#e5645b'); return; }
    GM_xmlhttpRequest({
      method: 'POST', url: 'http://127.0.0.1:' + order[i] + '/api/eldorado/ingest', data: JSON.stringify({ rows }),
      headers: { 'Content-Type': 'application/json', 'X-Token': TOKEN }, timeout: 8000,
      onload: r => {
        let j = null;
        try { j = JSON.parse(r.responseText); } catch (e) {}
        if (r.status === 200 && j) { port = order[i]; say('Controle de Boosts (' + how + '): ' + rows.length + ' compras lidas · novas: ' + j.new + ' · ligadas a vendas: ' + j.matched, '#3fb68b'); }
        else if (r.status === 403 && j && /token/.test(j.error || '')) say('Controle de Boosts: ' + j.error, '#e5645b');
        else send(rows, how, i + 1);  // outra coisa nessa porta: tenta a proxima
      },
      onerror: () => send(rows, how, i + 1),
      ontimeout: () => send(rows, how, i + 1),
    });
  }

  function push(rows, how) {
    const sig = JSON.stringify(rows);
    if (sig !== lastSig || Date.now() - lastSent > 120000) { lastSig = sig; lastSent = Date.now(); send(rows, how); }
  }

  async function tick() {
    if (!isLeader()) { say('Controle de Boosts: outra aba do Eldorado já está lendo as compras.', '#8a9099'); return; }
    if (mode === 'dom' && Date.now() - domSince > 600000) mode = 'api';  // de tempos em tempos tenta a api de novo
    if (mode === 'api') {
      if (Date.now() - lastApi < API_EVERY) return;
      lastApi = Date.now();
      try { const rows = await viaApi(); apiFails = 0; if (rows.length) push(rows, 'API'); else say('Controle de Boosts: nenhuma compra na sua conta ainda.'); return; }
      catch (e) { diag = 'api: ' + e; if (++apiFails < 2) return; mode = 'dom'; domSince = Date.now(); }
    }
    let rows = null;
    try { rows = scanTable(); if (rows === null || !rows.length) { const d = scanDivs(); if (d !== null) rows = d; } } catch (e) { diag = 'erro: ' + e; }
    if (rows === null) { diag = diag || ''; if (!diag) diag = 'URL=' + location.href + '\n' + txt(document.body).slice(0, 1500); say('Leitor ativo, mas não achei a tabela de compras nesta página. Abra Compras (Orders). Se já está nela, clique aqui e cole no chat.', '#e0a93b'); return; }
    if (!rows.length) { say('Leitor ativo: achei a tabela mas nenhuma linha válida. Clique aqui e cole no chat.', '#e0a93b'); return; }
    push(rows, 'tabela');
    if (RELOAD_SECONDS > 0 && !reloadTimer) {
      reloadTimer = setTimeout(() => {
        const a = document.activeElement;
        // so recarrega se a aba estiver em segundo plano, pra nao atrapalhar quem esta usando
        if (!document.hidden || (a && /input|textarea|select/i.test(a.tagName))) { reloadTimer = null; return; }
        location.reload();
      }, RELOAD_SECONDS * 1000);
    }
  }
  setInterval(tick, 5000);
  setTimeout(tick, 2000);
})();
"""

def build_userscript():
    return (USERSCRIPT.replace("__PORTS__", json.dumps(PORTS)).replace("__PORT__", str(SERVER_PORT["port"]))
            .replace("__TOKEN__", get_ingest_token())).encode("utf-8")



def page_html():
    names = json.dumps(PASSERS).replace("'", "\\u0027").replace("</", "<\\/")
    return HTML.replace("__PASSERS__", names)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def send_bytes(self, body, ctype, code=200, extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def send_json(self, obj, code=200):
        self.send_bytes(json.dumps(obj).encode("utf-8"),
                        "application/json; charset=utf-8", code)

    def read_body(self):
        n = int(self.headers.get("Content-Length", 0))
        return json.loads(self.rfile.read(n) or b"{}")

    def handle_api(self, fn):
        try:
            fn()
        except ValueError as e:
            self.send_json({"error": str(e)}, 400)
        except Exception as e:
            self.send_json({"error": str(e)}, 500)
        finally:
            close_leaked()

    def allowed(self, check_origin=True):
        """Só aceita pedidos feitos pelo próprio app. Sem isso, qualquer site aberto no
        navegador conseguia chamar 127.0.0.1 e apagar vendas ou trocar a URL do token."""
        port = SERVER_PORT["port"]
        hosts = {f"127.0.0.1:{port}", f"localhost:{port}"}
        if (self.headers.get("Host") or "").lower() not in hosts:
            self.send_json({"error": "host não permitido"}, 403)
            return False
        origin = (self.headers.get("Origin") or "").lower()
        if check_origin and origin and origin not in {"http://" + h for h in hosts}:
            self.send_json({"error": "origem não permitida"}, 403)
            return False
        return True

    def sid(self, path, idx=3):
        try:
            return int(path.split("/")[idx])
        except (ValueError, IndexError):
            self.send_json({"error": "não encontrado"}, 404)
            return None

    def do_GET(self):
        if not self.allowed(check_origin=False):
            return
        u = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(u.query).items()}
        if u.path == "/":
            self.send_bytes(page_html().encode("utf-8"), "text/html; charset=utf-8", extra={"Cache-Control": "no-store"})
        elif u.path == "/api/ping":
            self.send_json({"app": "controle-boosts"})
        elif u.path == "/api/rate":
            self.handle_api(lambda: self.send_json(usd_brl()))
        elif u.path == "/favicon.ico":
            self.send_bytes(b"", "image/x-icon", 204)
        elif u.path == "/api/sales":
            self.handle_api(lambda: self.send_json(list_sales(q)))
        elif u.path == "/api/config":
            def cfg_view():
                c = load_config()
                self.send_json({
                    "client_id": c.get("client_id", ""),
                    "token_url": c.get("token_url", ""),
                    "api_base": c.get("api_base", ""),
                    "orders_url": c.get("orders_url", ""),
                    "purchases_url": c.get("purchases_url", ""),
                    "has_secret": bool(c.get("client_secret")),
                })
            self.handle_api(cfg_view)
        elif u.path == "/eldorado.user.js":
            self.send_bytes(build_userscript(), "text/javascript; charset=utf-8")
        elif u.path == "/api/eldorado/ingest-status":
            self.send_json({**INGEST_STATE, "sync": {k: SYNC_STATE.get(k) for k in ("last_run", "last_new", "last_error")}})
        elif u.path == "/api/history":
            self.handle_api(lambda: self.send_json(history(q)))
        elif u.path == "/api/history.csv":
            self.handle_api(lambda: self.send_bytes(sales_csv(_hist_rows(q)["rows"]), "text/csv; charset=utf-8", extra={
                "Content-Disposition": "attachment; filename=historico.csv"}))
        elif u.path == "/api/history.txt":
            self.handle_api(lambda: self.send_bytes(sales_txt(_hist_rows(q)["rows"]), "text/plain; charset=utf-8", extra={
                "Content-Disposition": "attachment; filename=historico.txt"}))
        elif u.path == "/api/export.txt":
            self.handle_api(lambda: self.send_bytes(sales_txt(list_sales(q)["sales"]), "text/plain; charset=utf-8", extra={
                "Content-Disposition": "attachment; filename=clientes_boost.txt"}))
        elif u.path == "/api/export.csv":
            self.handle_api(lambda: self.send_bytes(export_csv(q), "text/csv; charset=utf-8", extra={
                "Content-Disposition": "attachment; filename=vendas.csv"}))
        else:
            self.send_json({"error": "não encontrado"}, 404)

    def do_POST(self):
        path = urlparse(self.path).path
        # o leitor do Chrome (Tampermonkey) é protegido por token, então não passa pela checagem de origem
        if not self.allowed(check_origin=(path != "/api/eldorado/ingest")):
            return
        if path == "/api/sales":
            def run_insert():
                body = self.read_body()
                pid = str(body.get("purchase_id") or "")
                if pid:
                    c = conn()
                    ok = c.execute("SELECT 1 FROM purchases WHERE order_id=?", (pid,)).fetchone()
                    c.close()
                    if not ok:
                        raise ValueError("Esse pedido de compra não existe.")
                sale_id = insert_sale(body)
                if pid:
                    assign_purchase(sale_id, pid)
                self.send_json({"ok": True})
            self.handle_api(run_insert)
        elif path.startswith("/api/sales/") and path.endswith("/status"):
            sid = self.sid(path)
            if sid is None:
                return
            def run_status():
                set_status(sid, self.read_body().get("status"))
                self.send_json({"ok": True})
            self.handle_api(run_status)
        elif path == "/api/passer-photo":
            def run_photo():
                b = self.read_body()
                set_passer_photo(b.get("name"), b.get("data"))
                self.send_json({"ok": True})
            self.handle_api(run_photo)
        elif path.startswith("/api/sales/") and path.endswith("/tracker"):
            sid = self.sid(path)
            if sid is None:
                return
            def run_tracker():
                set_tracker(sid, self.read_body().get("tracker"))
                self.send_json({"ok": True})
            self.handle_api(run_tracker)
        elif path == "/api/open":
            def run_open():
                u = clean_url(self.read_body().get("url"))
                if u:
                    webbrowser.open(u)
                self.send_json({"ok": True})
            self.handle_api(run_open)
        elif path.startswith("/api/sales/") and path.endswith("/passer"):
            sid = self.sid(path)
            if sid is None:
                return
            def run_passer():
                set_passer(sid, self.read_body().get("passer"))
                self.send_json({"ok": True})
            self.handle_api(run_passer)
        elif path == "/api/export-txt":
            def run_txt():
                b = self.read_body()
                self.send_json({"ok": True, "path": save_txt(b.get("kind"), b.get("qs"))})
            self.handle_api(run_txt)
        elif path == "/api/config":
            def cfg_save():
                b = self.read_body()
                c = load_config()
                for k in ("client_id", "token_url", "api_base", "orders_url", "purchases_url"):
                    c[k] = (b.get(k) or "").strip()
                if b.get("client_secret"):  # campo vazio mantém o secret salvo
                    c["client_secret"] = b["client_secret"].strip()
                save_config(c)
                self.send_json({"ok": True})
            self.handle_api(cfg_save)
        elif path == "/api/eldorado/ingest":
            def run_ingest():
                if self.headers.get("X-Token") != get_ingest_token():
                    self.send_json({"error": "token inválido: reinstale o leitor"}, 403)
                    return
                new, matched = ingest_purchases(self.read_body().get("rows") or [])
                self.send_json({"ok": True, "new": new, "matched": matched})
            self.handle_api(run_ingest)
        elif path == "/api/eldorado/sync-purchases":
            def run_sync_purchases():
                new = sync_purchases()
                self.send_json({"ok": True, "new": new, "sample": PURCHASE_STATE["sample"]})
            self.handle_api(run_sync_purchases)
        elif path == "/api/eldorado/sync":
            def run_sync():
                new = sync_once()
                self.send_json({"ok": True, "new": new, "sample": SYNC_STATE["sample"]})
            self.handle_api(run_sync)
        elif path == "/api/eldorado/probe":
            def run_probe():
                self.send_json({"results": eldorado_probe(load_config())})
            self.handle_api(run_probe)
        elif path == "/api/eldorado/test":
            def run_test():
                tok = eldorado_token(load_config())
                msg = "Conexão OK. Token recebido." + tok.get("_note", "")
                self.send_json({"ok": True, "expires_in": tok.get("expires_in"), "message": msg})
            self.handle_api(run_test)
        elif path.startswith("/api/sales/") and path.endswith("/quick-buy"):
            sid = self.sid(path)
            if sid is None:
                return
            def run_quick_buy():
                quick_buy(sid, self.read_body())
                self.send_json({"ok": True})
            self.handle_api(run_quick_buy)
        elif path.startswith("/api/sales/") and path.endswith("/assign"):
            sid = self.sid(path)
            if sid is None:
                return
            def run_assign():
                body = self.read_body()
                if body.get("purchase_id"):
                    assign_purchase(sid, str(body["purchase_id"]))
                else:
                    assign_booster(sid, body.get("booster"), clear=bool(body.get("clear")))
                self.send_json({"ok": True})
            self.handle_api(run_assign)
        elif path == "/api/purchases":
            def run_add_purchase():
                add_purchase(self.read_body())
                self.send_json({"ok": True})
            self.handle_api(run_add_purchase)
        elif path == "/api/boosters/remove":
            def run_remove():
                b = self.read_body()
                remove_payable(None if b.get("all") else (b.get("booster") or "").strip() or "__nenhum__")
                self.send_json({"ok": True})
            self.handle_api(run_remove)
        elif path == "/api/boosters/restore":
            def run_restore():
                restore_payables()
                self.send_json({"ok": True})
            self.handle_api(run_restore)
        elif path == "/api/backup":
            def run_backup():
                self.send_json({"ok": True, "path": backup_db()})
            self.handle_api(run_backup)
        elif path == "/api/boosters/pay":
            def run_pay():
                pay_booster(self.read_body().get("booster"))
                self.send_json({"ok": True})
            self.handle_api(run_pay)
        elif path == "/api/import":
            def run():
                b = self.read_body()
                self.send_json(import_text(b.get("text", ""), b.get("date"), b.get("passer")))
            self.handle_api(run)
        else:
            self.send_json({"error": "não encontrado"}, 404)

    def do_PUT(self):
        if not self.allowed():
            return
        path = urlparse(self.path).path
        if path.startswith("/api/sales/"):
            sid = self.sid(path, -1)
            if sid is None:
                return
            def run_update():
                body = self.read_body()
                pid = str(body.get("purchase_id") or "")
                if pid:
                    c = conn()
                    ok = c.execute("SELECT 1 FROM purchases WHERE order_id=?", (pid,)).fetchone()
                    c.close()
                    if not ok:
                        raise ValueError("Esse pedido de compra não existe.")
                update_sale(sid, body)
                if pid:  # antes, escolher "Boost comprado de" ao editar não ligava a compra à venda
                    assign_purchase(sid, pid)
                self.send_json({"ok": True})
            self.handle_api(run_update)
        else:
            self.send_json({"error": "não encontrado"}, 404)

    def do_DELETE(self):
        if not self.allowed():
            return
        path = urlparse(self.path).path
        if path.startswith("/api/purchases/"):
            from urllib.parse import unquote
            oid = unquote(path.rsplit("/", 1)[1])
            self.handle_api(lambda: (delete_purchase(oid), self.send_json({"ok": True})))
        elif path.startswith("/api/sales/"):
            sid = self.sid(path, -1)
            if sid is None:
                return
            self.handle_api(lambda: (delete_sale(sid), self.send_json({"ok": True})))
        else:
            self.send_json({"error": "não encontrado"}, 404)


class Server(ThreadingHTTPServer):
    # no windows SO_REUSEADDR deixava uma 2a copia do app abrir na MESMA porta,
    # as duas sincronizando junto. agora a porta e exclusiva
    allow_reuse_address = False
    daemon_threads = True

    def server_bind(self):
        if hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        super().server_bind()


def running_app(port):
    import urllib.request
    try:
        with urllib.request.urlopen(f"http://127.0.0.1:{port}/api/ping", timeout=2) as r:
            return json.loads(r.read()).get("app") == "controle-boosts"
    except Exception:
        return False


def main():
    server = None
    for p in PORTS:  # sempre uma dessas portas, que o leitor do chrome conhece
        try:
            server = Server(("127.0.0.1", p), Handler)
            break
        except OSError:
            if running_app(p):  # ja tem um aberto: so mostra ele
                webbrowser.open(f"http://127.0.0.1:{p}")
                return
    if server is None:
        raise SystemExit("Nenhuma porta livre entre %d e %d." % (PORTS[0], PORTS[-1]))
    init_db()
    SERVER_PORT["port"] = server.server_address[1]
    url = f"http://127.0.0.1:{server.server_address[1]}"
    threading.Thread(target=server.serve_forever, daemon=True).start()
    threading.Thread(target=_poller, daemon=True).start()

    try:
        import webview  # pywebview: janela nativa do Windows
    except ImportError:
        print("pywebview não instalado. Abrindo no navegador:", url)
        webbrowser.open(url)
        try:
            threading.Event().wait()
        except KeyboardInterrupt:
            pass
        return

    window = webview.create_window("Controle de Boosts", url, width=1600, height=950, min_size=(1000, 650))
    webview.start(lambda: window.maximize(), private_mode=False)
    server.shutdown()


if __name__ == "__main__":
    main()
