param(
    [string]$Python = 'python',
    [Parameter(Mandatory = $true)][string]$Source,
    [switch]$RequireComplete
)
$ErrorActionPreference = 'Stop'
$Source = (Resolve-Path -LiteralPath $Source).Path
Push-Location (Split-Path -Parent $PSScriptRoot)
try {
    & $Python scripts/test_abbott_coverage.py
    if ($LASTEXITCODE -ne 0) { throw 'Abbott coverage regression tests failed.' }
    $CheckArgs = @('scripts/check_abbott_coverage.py', '--build', '--source', $Source)
    if ($RequireComplete) { $CheckArgs += '--require-complete' }
    & $Python @CheckArgs
    if ($LASTEXITCODE -ne 0) { throw 'Abbott coverage/build acceptance failed.' }
} finally {
    Pop-Location
}
