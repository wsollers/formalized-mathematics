param([switch]$RequireComplete)
$ErrorActionPreference = 'Stop'
Push-Location (Join-Path $PSScriptRoot '..')
try {
    $checkArgs = @('scripts/check_prawitz_coverage.py', '--build')
    if ($RequireComplete) { $checkArgs += '--require-complete' }
    python @checkArgs
    if ($LASTEXITCODE -ne 0) { throw 'Prawitz coverage check failed' }
} finally {
    Pop-Location
}
