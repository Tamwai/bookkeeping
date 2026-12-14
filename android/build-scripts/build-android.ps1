# 在 android 目录执行 Gradle 构建，日志写到脚本同目录。
param(
    [string]$Gradle = 'gradle',
    [int]$Workers = 2
)
$ErrorActionPreference = 'Continue'
$log = Join-Path $PSScriptRoot 'build-android.log'
$root = Split-Path $PSScriptRoot -Parent
Set-Location $root
& $Gradle :app:assembleDebug --no-daemon --max-workers=$Workers --console=plain 2>&1 |
    Tee-Object -FilePath $log
$code = $LASTEXITCODE
if ($code -ne 0) {
    Add-Content -Path $log -Value "BUILD-FAILED: gradle exit code $code"
    exit 1
}
$apk = Join-Path $root 'app\build\outputs\apk\debug\app-debug.apk'
if (-not (Test-Path $apk)) {
    Add-Content -Path $log -Value 'BUILD-FAILED: APK not found'
    exit 1
}
Write-Host "BUILD-OK: $apk ($((Get-Item $apk).Length) bytes)"
