param(
    [Parameter(Mandatory = $true)][string]$Directory,
    [switch]$DryRun
)
$ErrorActionPreference = 'Stop'
$Repo = Split-Path -Parent $PSScriptRoot
$Directory = (Resolve-Path -LiteralPath $Directory).Path

# Each level invokes its children's entry points before building its own modules.
foreach ($Child in (Get-ChildItem -LiteralPath $Directory -Directory | Sort-Object Name)) {
    $Entry = Join-Path $Child.FullName 'build.ps1'
    if (Test-Path -LiteralPath $Entry -PathType Leaf) {
        & $Entry -DryRun:$DryRun
    }
}

$Files = @(Get-ChildItem -LiteralPath $Directory -Filter '*.lean' -File |
    Sort-Object Name | Where-Object {
        ($Directory -ne $Repo -or $_.Name -ne 'lakefile.lean') -and
            -not (Test-Path -LiteralPath (Join-Path $Directory ($_.BaseName + '/build.ps1')))
    })
if ($Directory -ne $Repo -and (Test-Path -LiteralPath "$Directory.lean" -PathType Leaf)) {
    $Files += Get-Item -LiteralPath "$Directory.lean"
}
$Targets = @($Files | ForEach-Object {
        $Relative = $_.FullName.Substring($Repo.Length + 1)
        ($Relative -replace '\.lean$', '') -replace '[\\/]', '.'
    })
if ($Targets.Count -gt 0) {
    Write-Host "lake build $($Targets -join ' ')"
    if (-not $DryRun) {
        Push-Location $Repo
        try {
            & lake build @Targets
            if ($LASTEXITCODE -ne 0) {
                throw "Build failed in $Directory (Lake exit code $LASTEXITCODE)."
            }
        } finally {
            Pop-Location
        }
    }
}
