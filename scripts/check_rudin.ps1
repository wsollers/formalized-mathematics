param([switch]$RequireComplete, [string]$Source, [switch]$RequireResolved, [switch]$RequireCorrected)
$ErrorActionPreference = 'Stop'
Push-Location (Join-Path $PSScriptRoot '..')
try {
    $checkArgs = @('scripts/check_rudin_coverage.py', '--build')
    if ($RequireComplete) { $checkArgs += '--require-complete' }
    if ($RequireResolved) { $checkArgs += '--require-resolved' }
    if ($RequireCorrected) { $checkArgs += '--require-corrected' }
    if ($Source) { $checkArgs += @('--source', $Source) }
    python @checkArgs
    if ($LASTEXITCODE -ne 0) { throw 'Rudin coverage check failed' }
} finally { Pop-Location }
