# 把构建好的 APK 和当前 app.py 复制到记账文件夹。
param(
    [Parameter(Mandatory = $true)][string]$SyncDir,
    [string]$Apk = (Join-Path $PSScriptRoot '..\app\build\outputs\apk\debug\app-debug.apk'),
    [string]$AppPy = (Join-Path $PSScriptRoot '..\..\server\app.py')
)
Copy-Item $Apk (Join-Path $SyncDir 'bookkeeping-app-debug.apk') -Force
Copy-Item $AppPy (Join-Path $SyncDir 'app.py') -Force
Get-ChildItem $SyncDir | Select-Object Name, Length, LastWriteTime | Format-Table -AutoSize
try {
    $status = (Invoke-WebRequest -Uri http://127.0.0.1:8899/month -UseBasicParsing -TimeoutSec 5).StatusCode
    Write-Host "SERVICE-8899: $status"
} catch {
    Write-Host 'SERVICE-8899: not running'
}
