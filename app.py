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


def assign_booster(sale_id, booster):
    booster = (booster or "").strip()
    if not booster:
        raise ValueError("Escolha um booster.")
    c = conn()
    row = c.execute("SELECT game FROM sales WHERE id=?", (sale_id,)).fetchone()
    c.close()
    if not row:
        raise ValueError("Venda não encontrada.")
    price = last_paid(booster, row["game"] or "")
    c = conn()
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


# ---------------------------------------------------------------- interface
HTML = r"""<!doctype html>
<html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Controle de Boosts</title>
<style>
:root{--bg:#0d0f11;--surface:#15181c;--surface2:#1b1f24;--line:#262b32;--text:#e8eaed;--muted:#8a9099;--gold:#d9a94e;--pos:#3fb68b;--neg:#e5645b;--warn:#e0a93b}
*{box-sizing:border-box}
html{color-scheme:dark}
body{font-family:"Segoe UI",Inter,Arial,sans-serif;margin:0;background:var(--bg);color:var(--text);font-size:13px;-webkit-font-smoothing:antialiased}
header{position:sticky;top:0;z-index:5;background:rgba(13,15,17,.94);backdrop-filter:blur(6px);border-bottom:1px solid var(--line);padding:6px 20px;display:flex;align-items:center;gap:16px}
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
option{background:#1b1f24;color:var(--text)}
input::placeholder{color:#5c636d}
input:focus,select:focus,textarea:focus{outline:none;border-color:var(--gold);box-shadow:0 0 0 3px rgba(217,169,78,.15)}
input[type=number]{appearance:textfield;-moz-appearance:textfield}
input[type=number]::-webkit-inner-spin-button,input[type=number]::-webkit-outer-spin-button{-webkit-appearance:none;margin:0}
input[type=date]::-webkit-calendar-picker-indicator{filter:invert(.65);cursor:pointer}
button{cursor:pointer;transition:background .15s;white-space:nowrap}
button:hover{background:#242a31}
button.primary{background:var(--gold);border-color:var(--gold);color:#15181c;font-weight:600}
button.primary:hover{background:#e6b766}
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
form.f.editing{border-color:var(--gold);box-shadow:0 0 0 1px rgba(217,169,78,.35)}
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
tbody tr:hover td{background:#1a1e23}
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
button.seg.on{color:var(--gold);border-color:rgba(217,169,78,.6);background:rgba(217,169,78,.08)}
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
.gl{stroke:var(--line);stroke-width:1}.gl.z{stroke:#3a414a}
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

::-webkit-scrollbar{height:10px;width:10px}
::-webkit-scrollbar-track{background:var(--bg)}
::-webkit-scrollbar-thumb{background:#33393f;border-radius:5px}
::-webkit-scrollbar-thumb:hover{background:#40474f}

@media (max-width:1180px){
  .c1{grid-column:span 3}.c2{grid-column:span 4}.c3{grid-column:span 5}.c4{grid-column:span 4}
  .duo{grid-template-columns:1fr}
  .grid2{grid-template-columns:1fr 1fr}
}
</style></head><body>
<header>
  <h2>Controle de Boosts</h2>
  <span class="conn" id="conn"></span>
  <nav class="views">
    <button class="tab on" id="nav-vendas" onclick="showView('vendas')">Vendas</button>
    <button class="tab" id="nav-hist" onclick="showView('hist')">Histórico</button>
    <button class="tab" id="nav-integ" onclick="showView('integ')">Integração Eldorado</button>
  </nav>
  <label class="rate">Cotação (R$ por US$)
    <input id="rate" type="number" step="0.0001" min="0" value="5.50" onchange="saveRate(); load(); if (VIEW === 'hist') loadHist()">
    <span class="sub" id="rate_src" style="cursor:pointer;white-space:nowrap" onclick="useGoogleRate()"></span>
  </label>
</header>
<main>
<section id="vendas">
  <div class="cards pcards" id="pcards" title="Clique para filtrar a tabela por esse período"></div>
  <div class="cards" id="cards"></div>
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
      <button onclick="exportCsv()">Exportar CSV</button>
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
      <button onclick="exportHist()">Exportar CSV</button>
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
    <div class="ptitle" style="padding:7px 12px 0"><span>Histórico de vendas <span class="sub" id="h_count"></span></span></div>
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
const GAME_ICONS = {'fortnite': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACgAAAAoCAYAAACM/rhtAAAFxklEQVR42qVYTW/UVhQ95/l5JglSJBgIKHRBu4hUWPBRqUIqKyTEMhIfReqiGxZVqER2lVj1F/QH0TXqoi0qLKhQi6gKIYV8kcnHfNnv3S5sz/jZz54ZsJSMZ/xsH997z7nnmmcXrwm8GwFWHKGCIgFIuoajcyDZIs/pBNLzrJX0VBauTWdfE/kboAKU+6OJY/RjUwCX2yN9T+WsC8MQDJQXGMDhcu29WBVSAtYKFk4dx8Kp4zDGFID5zmPhI8nM2qu3ONzvQKkAoCB31LmgHgsqd0gphV6ni+Wvr2Fl9RsYYxHkolC/JakVAUQsvvv2R/z2y1PMzQWwUn6QDKxmLahCfaRrm40Qs3MzmG6T4d1FgF63B6UU0kos1WP2XVdntzr1cRxDRPDkjye4v3ofcRwnNxM/34IgQKfTxc2bN/DgwQP0en0c7HVApWrBJTVYVdTe1I+YTRLtvTYePXo0cQyvXPkKJGFig8PDLgKV5EQccHTqdWqSJP+SY0opNBoNxHEMkpURDMMQURRhcfE0AOBgv4NBbwBSJeBEvAQBkclMpl4cg7EM2loLa20twCiKYK1Fq3UMALCzvQtjLKiYSilL5Mj+aYAeqfADYj3PnU0pBZJD4EoptFrHE4A7e4iMAakcMO5uymKRAhapJogIUtaNh2mtLf127OjRBOBWG3Fk0NAakhThSIjIYTMCCc0CY6VObsiJI3j79m2cO3cOg8EAADAzM4OlpSUAwO7OHkxswGYDYnNCQy+L6a8ysoI2rJHNUR3evXsX169fL0Q1Obb7fh9xnNQtM31kFYvHiPPEnaawdbtdWGthjEEQBEOApMJ/bzYh1qZV5geX7WhOAYjM/sYDFRGH4SShdYB3b7fw+Nc/MTc3m0SUow6VJwdqO0mtw5ksivPz89BaQ2v3Fv3uAL1uP3EyBCj0eYpRDXIiDeRE4PI6uLq6ilarBaUUrLW4d+8e7ty5gzg2MFlUQUjOUxbBMdNBTijKTIkwSQyfPXvmfF9eXk7qUCxEJJdWeiOX1aOeKoWcnCSZUAdBAGMMjhw5kppdAxOZkXJ5HHyeLEMdlKls/3RCbYxBGIYjsRcBqDJlLtyKrh+sUjf5CHBZBPOfGcA4NogiAxVkNQiXyYW46Lq5oSzRnDjLWQSzz0yaBJI+vqoAV5CZsSkuOYXqXpzvJCsrK7h48SKMMej3+7h8+XKijUYQxxZBoAulXyZLTYoLvZk++16/3bp1C1evXvV4Qw1jBFSEWPG3Uv/QxJphLJfiCauw3W4jjmMc7B9ia3MXBDE7N4NX/6wnKWamgfSCo2tYcymulRwZ9btxQwIJrTWePP4LP3z/E6gIRcJawezsDKyxrjiDpeHMmYur6OEAp8K0m4hg0I+gAg4H8oQwecIVIufWYP0MUkjAFH4mP9WpxN7nr0W3jrxMJqBYCGnVgJRTuOmjWKQBa3pB4aD2zQLVF2fymuJDwlhM6QQaOEox6w1C/sn5YdC85xXB+crNmUmkSqhZTLH7ikwpNWxp1lrHdrEk8uU3Ce6sQ6f2dZm/LiipGTpJDl1zcYorirDP740DN7JbNe6lblAyxqDZbOLEiRNYXFzE0tISzp8/jwsXLuDSpS8gIuk8Up3KSnBZBLNwy0QzSdIBgvRF0dnPz+Lhw5/x6ZkzOP3J6ZoK9KTVo4NuBjOSFIRaamcSNdI1EgsnF7BwcmG4bDCI8Ob1O6yvbWD99SZevljD09+fD8VZahjNErt9dgtlXzb0hrnfet0BdrbbaL/fx8sXa/j7+b948fwV1tc2sL21i82NXRzsd6DDAM1GA2EzhKB6tHRFu1CfX352Q2SKSc4KcPTYPFSgsLnxHiYysCKwxkIFCmFDIwxDBEFSBjZ10ETFW9Si9tIzdubnUhnjnpUidrbbAARhoBFqnfTWzFeKQCCIY1PTMjyRqxRqspK1UtGCtA6G8wVSQOlboGr5QE3NOevdtf8Do236o4brNBQAAAAASUVORK5CYII=', 'valorant': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACgAAAAoCAYAAACM/rhtAAAFE0lEQVR42u2YS4hbZRTHf+d7JCOWoi5GUVR8gFDdaFGLCrfamelDrM6kQbGIqFQUV+IDxEXIxicIilpBENFSq7edQtuVMy3NprgRRWVAUHduCvVV1Cb3+77jYpJhppNkpjbWLnrgrnKT75dzzv9/zr1wLs7FWRRKzZz1DAry/8EtcbZuuP+a/yuTnTN1rHrt4g9r7Q9Ht+zXkcoTAJpl7ozBtc/S0cpTOlo5MJ9pNlMzM53UBkrlt/Wu8Zuk0Qhardr/HK5atdJoBF1XuRHv3wIp5jOdVEptYo3Fu92aVS+RPI+66J6B9pyRPI+6qXoJzuzGOgPanH/PwjIKlhAUY6+iHHdptToGRM1zEdCBC6JaFf3pQk/4dRfWXk0IipgFVVucHREhFE28z/gtvi15HsmywZc6y6zkeeSiX97B+4xQNBFZpOLu5ROxFK1AaWibjlaelkYjDFI0mmVOGo2gIxPPUCpto2gFRLomoTugqgCWoog494aOTGwaFOQc3GhlI869TigCYNtnLhOw05GahJQU63bo+up1p6vsOcXeWb0OY3eiCikZ+hh0f4WKGFJKGHMhyqRu2LqSPE8djzplI87zpBu2rsTrHoy5gJQSIn1/a+mDRCyxCHi3itT6WECZmZFTGYmzim17bTqxE+evJxY9+64PoPSwEnEURcD7zTq65fVTVvbq1U7yPDK65TV8+e7ZvpNl9bM5SRyG3n7nKFoB75/VkfFHlisazTInX35Z6LrKo3j/LEUrLPLfBcnuBnj0qLRlUSAiSC9ItcQY8aXtOnLfHUuJZk4UY5XbcO5dYoygtpckZ30whflMs4Br16b2JH6ZEH5HjEU1dWtIUhSUMtZ/qmP3Xy55HruJRmu12TE2Ur0CsZ8hlElRYLEZo5oQYwnFH6h5dT6TAZB6PWmtZuTQnm9I4SGMEcRo13KLGGKIWHspxFyzh4dO3uUUhHodzbIhhBxrLiOG2EOxihhFjBDSVpnKv9ZazUi9nhb0oNTrSbPMydTkfkLxPN5ZIPZUdigCvnQr5T/fl3o9LRBNDRFIlIe3490tFEWznam44IIABLy3hPCcHNxzQLPMdeDoZpBzTj828SF+6GGKZj/FBXzJ0fz7RZne+5JmmWPt2iT1etKxykuct+IFWs2uVW0Dg3XQPPGBTO1+rHP2wtbsvmUYjh93pBUHcf52ilbs4VkKkrDGEloTMrV3r1arVvI86vrKvagbIgXFmMWEkpQkBiN/sWbVAep1bQNpX8C5PQ2Sjmy+FFf+AszlxNDd9VUVYxTkT6LeLtP5tx3IQSwW0tci8jzqyPgaXOkQqiW0x9xUjThnifFHmn4NjU+Osfpxx4rvl94hh4eVPE+99k1Z5lr0EKXyR4QQQHv0owZcyVG0prjthg3MzEi/g5cbfWdxZ1rI9OTHtFqv4L1rK6/7OAytQKk8ypHv3hzUoivLGvRZ1pkIk/jS+Oy46qNs5x2t1pMyvee9bsocKGBHNNRq8NVX53OidATrbiAUPZStCiZhjFIUG+Xg5PTpiMYs818kZmZE9u07DjJOisew1oIWqKaFBoxCUlQFZ3fonRNX9hqHAwMEkDyPmmVOPs9/IKUHQQLOe5w3OG/nXQbrHSKWUvlinEzrPQ9c/G9fq5zyFzpzUteN34x1VxNjwHR7nnCgRcL68yk4JIfyn3V2pgz08bUn5Jl6LSKnBXn4sGF4uH9Gjh4VGo14RjJ3Ls7FfxD/AKcsk3CDl4PhAAAAAElFTkSuQmCC', 'rocket league': 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAACgAAAAoCAYAAACM/rhtAAAG9UlEQVR42r2YbYxdVRWGn3XvmZnSqa3QAZ3pB7TyIaO10qTSYmnkQ6ziVzX6wxjxD5poCH8QE0OCRuMfFWMwmhhrjVFQFKKxJVQ0ViMftmCADhgqFqHD0KEttENnpnO/Xn/wnsnO7r3TaRndyc45956z9177Xe9619oncJNUAYiIFkmTVAVaESG/E+4kVyWd5FlwYkvfU0SIGVrYiK6IqPt+A7AMOA78PSJGJMXJJjqd5s1XbXAzBwcgysUlXQJ8BlgHvMkG/hP4HfBzoAd4G7AcmA/0AW8ECqDLz7uBihesudeBo8A4cAQ4CLwEjETEaGZw4dtmCUhhI88GbgSuyzZwMbAWeAX4E/Bx4BM2sP8UAWvZsGHgeeAZSU8CzwIHgBciYiKl3DSikm6U9LKkuntTUsP3kvSwpG5J35LU8rNG8v7JesNztmvHJG2TdL2k8yT1Sprmbgnp24Ez7Y6uZNc1X99iXu4DDgFnG5HqHFCxF9gEXGEq7ABuB/4hqVLxSz1JhOUR1/RG5tvVR9u8N+u4SHrLXd5oSZtPAj+V9EVApYH7gYajum6jGsngMfNmvpHOFysXbLq3kt+tNtITDqZKws+G1z4DWAVcHRGq2N/3A4/ZvV02qgDmAVPALz14I7DYC1TbLFjKRiX5XWmjkbnUVRI1mDS1jlNOFBE77fd9loMaMGF33gF8D1gDXGJD623cVvfYcd/XvDnNINrtWtVyFQBFRDSdQX4m6QHgo8D5Xug+YDew1Bq4HXgKWG1X1zxZDXgCeMSovxsYtYRsBC7twMV2hpdun5iOYkmDid7dZQQKYAC4Enir0bvdi/Z7p5cC7zU3h4GF3sgi4EFgK/Br4Mseswi4IEWojeEnGmiDPmxDdjooCiPVC/wVeMHZY1dEDHtjC7zYk1aCG4CLEnT6gQXA3Rb4SeA/wJuB54DLfN9KDKvYI4cAChcApb4NuqdtyK4dAN4BLJY0CizxxEPALuAc0+ElR+S/rZd9wB889n3m9UGvubpDkXHYqkHhIGlIGknkpepd9HjCwzZwzAutdHraZq6u99gdzs8vuo9FxMtGeyuwAths1DdlgUGC/IipNO1ibPER4KyEvFVH7zeBH5uj3cC9wEPAMeByB0SXA+JXnkvAPEkrvNlR4PPAA8B3syzUzORoxFSgSODdD+x1sBQJJ84ArjVqXX72/Yi4T9JKb+oNLiyOAbVSGSQNANc4MH5iQ/uBLeZgn7m5NBHsqtEbllQtgJbFeo85tD7JIiXCXXZt2db6OuAcXaapAlgv6S/e4Hpv7DlvpGLKXGxPHAC+4VrgelNqHPhXRNQlFaUBlYgYlbTDO+rPyqRmws9uYIWkNXb5Umvichv+LpN/wsg+DvwmIiYl9TqIPuB5XgRuBX5oUf8C8DSwx6BpurKVFJIWSrpB0oik4zOUSC1JuyVdJ+kaSbdJej57Z0zSHZI2eY3Fkq6V9B1JT7kEK9ttks6S9FtJX3V9+lpNmBSIZWXd48DYDHzMpRYdqpwJIzzP7snFt+ag+CBwnjWy5PRGy1CPRf4me2TIyBIRihnOCwPAuS7/zzXRL/QiyztUzJHJRZgW28zvQdNnuwuUcSeCPr/3SERMnnBoyg8yZRRm//dYx1Ya1VUOnDVJkdtMdE1Z6nrGiC0C/mgD9zlongX2R8RUWU2XZ5LogF44BS2zS8YsIUeBg+VgSZfZXRts8JkZDSIresnSWkmD3ztNjkZEKz1FFrlhESFzcR1ws/PzsI0cBvZK2uPq5YmIeFDSEp8IP210e7Kzc5FQoJIUtA3zd9C0OZCMUSfkyvurJD3kKGs4cuuSJiW9KumgpPsl3SJpdclbSd/2O5I0pc6tlRzK7pHUlX5AONmBumLJ+VpyguvUDkt6TNJWSZslLZF0uaSdfl63MXkrjdsl6cr8C8dJDfT1fO+uRLGWXGttFt3ro+nVkt4jaUuGWHktj66vSrrZgJzaCTGB/IpEhJuZeJcLTWUG75P0WUkbJN2ZGNfM0PyFpMHTNbDqgQskfU7S0cw17Voze75F0jpJf2tzeH9a0lqv1X26H3fKI8FCST+SNN7GiJnalKR7zc3diYGHJL2/DMo0OE/VwEgmWebc2pqFka0ksCYlfcVBJEmv2P3V2QRFzMbI14Q9WpLeCXwJ+JQfN7IDeLt8LefW7da8/cDXXcVXZvONcLZo9vi6yuQ+kiDWaCMleUDdJGmlpHMSKQuY2w+O3b72WU4Oz5KHf5Z0UTnHnBvWIdP0SvqQpEczJOuJ5ExI+oH1NP5nhrUT8USKVllsH8+yxJ2SPuI8zelGa7wOJKsR0fDvef7CsMHnlCFge0QMzfSB/v+CZi6ykhal2UhS8XpcG3PIzUpW72kuEPsvQNLtbOLEXYMAAAAASUVORK5CYII='};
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
function boosterCell(x) {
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
  return `<div class="bwrap"><select class="bsel" onchange="pickPurchase(${x.id}, this.value)"><option value="">escolher pedido...</option>${opts}</select>` +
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
function pickPurchase(id, orderId) {
  if (!orderId) return;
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
function renderPeriods(p) {
  if (!p) return;
  const on = $('fperiod').value;
  const t = d => d.slice(8, 10) + '/' + d.slice(5, 7);
  $('pcards').innerHTML = [['today', 'Lucro de hoje', ''], ['week', 'Lucro da semana', 'desde ' + t(p.week.from)],
    ['month', 'Lucro do mês', 'desde ' + t(p.month.from)]].map(([k, label, since]) => {
    const x = p[k];
    return `<div class="card panel ${on === k ? 'on' : ''}" onclick="selectPeriod('${k}')">${label}` +
      `<b class="${cls(x.profit_usd)}">${fmt(x.profit_usd)} <span style="font-size:12px;font-weight:500">${fmt(x.profit_brl, 'R$')}</span></b>` +
      `<small class="sub">${x.count} venda${x.count === 1 ? '' : 's'}${x.pending ? ' · ' + x.pending + ' pendente' + (x.pending === 1 ? '' : 's') : ''}${since ? ' · ' + since : ''}</small></div>`;
  }).join('');
}
function selectPeriod(k) { $('fperiod').value = $('fperiod').value === k ? '' : k; load(); }
function selectPasser(n) { $('fpasser').value = $('fpasser').value === n ? '' : n; load(); }
function oidOf(x) {
  if (x.order_id) return String(x.order_id);
  const m = /Eldorado #([0-9a-f-]{8,})/i.exec(x.notes || '');
  return m ? m[1] : '';
}
const noteOf = x => /^\s*Eldorado #[0-9a-f-]{8,}\s*$/i.test(x.notes || '') ? '' : (x.notes || '');
function rowHtml(x) {
  const oid = oidOf(x), note = noteOf(x);
  return `<tr>
    <td class="w" title="${esc(x.date)}">${shortDate(x.date)}</td>
    <td class="clip" title="${esc(x.client)}${oid ? ' · pedido ' + esc(oid) : ''}">${esc(x.client)}</td>
    <td class="w gc">${gameCell(x.game)}</td>
    <td>${trackerCell(x)}</td>
    <td>${boosterCell(x)}</td>
    <td>${passerCell(x)}</td>
    <td class="n">${fmt(x.sold)}<span class="s2">taxa ${x.fee_pct}%</span></td>
    <td class="n">${fmt(x.received)}${x.refund ? `<span class="s2 neg">reemb. ${fmt(x.refund)}</span>` : ''}</td>
    <td class="n">${x.paid ? fmt(x.paid) : '—'}${x.paid && x.paid_on ? `<span class="s2 pos">pago ${shortDate(x.paid_on)}</span>` : ''}</td>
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
  renderPeriods(r.periods);
  $('games').innerHTML = r.games.map(x => `<option>${esc(x)}</option>`).join('');
  $('cards').innerHTML = [
    ['Vendas', s.count, ''],
    ['Vendido', fmt(s.sold), ''],
    ['Taxas do site', fmt(-s.fee), ''],
    ['Reembolsos', fmt(-s.refund), ''],
    ['Pago boosters', fmt(-s.paid), ''],
    ['Lucro US$', fmt(s.profit_usd), cls(s.profit_usd)],
    ['Lucro R$', fmt(s.profit_brl, 'R$'), cls(s.profit_brl)],
  ].map(([t, v, c]) => `<div class="card panel">${t}<b class="${c}">${v}</b></div>`).join('');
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
function exportCsv() { window.location = '/api/export.csv?' + params(); }

/* ---- integração ---- */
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
function exportHist() { window.location = '/api/history.csv?' + histParams(); }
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
    ['Lucro US$', fmt(s.profit_usd), cls(s.profit_usd), delta],
    ['Lucro R$', fmt(s.profit_brl, 'R$'), cls(s.profit_brl), ''],
    ['Vendas', s.count, '', r.prev ? `<small class="sub">antes: ${r.prev.count}</small>` : ''],
    ['Vendido', fmt(s.sold), '', ''],
    ['Taxas do site', fmt(-s.fee), '', ''],
    ['Pago boosters', fmt(-s.paid), '', ''],
    ['Ticket médio', fmt(r.avg_ticket), '', ''],
    ['Lucro por venda', fmt(r.avg_profit), cls(r.avg_profit), ''],
    ['Margem', pct(r.margin), cls(r.margin), '<small class="sub">lucro ÷ vendido</small>'],
  ].map(([t, v, c, extra]) => `<div class="card panel">${t}<b class="${c}">${v}</b>${extra}</div>`).join('');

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
    <td class="clip" title="${esc(x.client)}">${esc(x.client)}</td>
    <td class="w gc">${gameCell(x.game)}</td>
    <td>${esc(x.booster) || '—'}</td>
    <td>${esc(x.passer) || '—'}</td>
    <td class="n">${fmt(x.sold)}</td>
    <td class="n">${x.fee ? fmt(-x.fee) : '—'}</td>
    <td class="n">${x.refund ? fmt(-x.refund) : '—'}</td>
    <td class="n">${x.paid ? fmt(-x.paid) : '—'}</td>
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
// @version      1.2
// @description  Lê suas compras do Eldorado e envia para o app no seu PC
// @match        https://www.eldorado.gg/*
// @match        https://eldorado.gg/*
// @grant        GM_xmlhttpRequest
// @grant        GM_setClipboard
// @connect      127.0.0.1
// @connect      localhost
// @run-at       document-idle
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
        if (a && /input|textarea|select/i.test(a.tagName)) { reloadTimer = null; return; }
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
                    assign_booster(sid, body.get("booster"))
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
