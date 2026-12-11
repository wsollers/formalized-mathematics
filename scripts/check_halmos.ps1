param([switch]$RequireComplete)
$ErrorActionPreference = 'Stop'
Push-Location (Join-Path $PSScriptRoot '..')
try {
    $checkArgs = @('scripts/check_halmos_coverage.py', '--build')
    if ($RequireComplete) { $checkArgs += '--require-complete' }
    python @checkArgs
    if ($LASTEXITCODE -ne 0) { throw 'Halmos coverage check failed' }
} finally {
    Pop-Location
}
