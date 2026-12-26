#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapChecks.ps1"
$built = & "$PSScriptRoot/BuildSyntax.ps1" @PSBoundParameters -UnitTest
Test-BootstrapProgram $built syntax (Split-Path -Parent $built.Executable)
