# 打包独立的 bookkeeping.exe，输出目录用 -DistPath 指定。
param(
    [string]$DistPath = (Join-Path $PSScriptRoot 'dist')
)
$tmp = Join-Path $env:TEMP 'pyi-work'
Set-Location $PSScriptRoot
python -m PyInstaller --onefile --noconsole --name bookkeeping --distpath $DistPath --workpath $tmp --specpath $tmp app.py
