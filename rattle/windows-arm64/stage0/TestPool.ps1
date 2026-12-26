#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/pool tests $([guid]::NewGuid())").FullName
$pool = New-SingleThreadPool "$root/pool"
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/pool.rt" -Library $pool -Staged -Dependencies @{ pool=@('std'); app=@('std','pool') } -Backend LLVM -Runtime `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built pool $root
