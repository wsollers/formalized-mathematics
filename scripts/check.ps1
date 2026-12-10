param(
    [string]$Python = "python",
    [switch]$RequireComplete
)
$ErrorActionPreference = "Stop"
$Repo = Split-Path -Parent $PSScriptRoot
Push-Location $Repo
try {
    & $Python scripts/test_coverage.py
    if ($LASTEXITCODE -ne 0) { throw "Coverage checker regression tests failed." }
    $CoverageArgs = @("scripts/check_coverage.py", "--build")
    if ($RequireComplete) { $CoverageArgs += "--require-complete" }
    & $Python @CoverageArgs
    if ($LASTEXITCODE -ne 0) { throw "Coverage/build acceptance failed." }
} finally {
    Pop-Location
}
