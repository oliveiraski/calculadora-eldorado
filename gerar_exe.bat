@echo off
REM Gera o ControleBoosts.exe. Rode este arquivo uma vez, na pasta do app.
REM Requer Python 3 instalado (marque "Add python.exe to PATH" na instalação).

echo Instalando dependencias...
python -m pip install --upgrade pywebview pyinstaller
if errorlevel 1 goto erro

echo Gerando o executavel...
python -m PyInstaller --noconsole --onefile --icon icone.ico --name ControleBoosts app.py
if errorlevel 1 goto erro

REM o exe vem pra pasta do app, pra usar o MESMO boosts.db (antes ficava em dist com banco vazio)
copy /Y dist\ControleBoosts.exe ControleBoosts.exe >nul
if errorlevel 1 goto erro

echo.
echo Pronto! O programa esta em: ControleBoosts.exe (nesta pasta)
echo Ele usa o boosts.db e o config.json desta pasta.
pause
exit /b 0

:erro
echo.
echo Algo deu errado. Verifique se o Python esta instalado e tente de novo.
pause
exit /b 1
