#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/resolver support $([guid]::NewGuid())").FullName
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/resolver_support.rt" -Backend LLVM -Runtime -Collections `
    -Staged -StageCache $StageCache -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run
Test-BootstrapProgram $built resolver_support $root
