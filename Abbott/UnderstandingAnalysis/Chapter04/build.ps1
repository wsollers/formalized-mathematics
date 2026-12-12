param([switch]$DryRun)
$ErrorActionPreference = 'Stop'
& (Join-Path $PSScriptRoot '../../../scripts/build-tree.ps1') -Directory $PSScriptRoot -DryRun:$DryRun
