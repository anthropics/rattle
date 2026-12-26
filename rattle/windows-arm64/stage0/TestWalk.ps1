#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/walk tests $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'base/walk' "$root/walk"
$graph.Dependencies.walk = @('base','goal_lemmas','limits','std')
$graph.Dependencies.app = @('std','walk')
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/walk.rt" @graph -Backend LLVM -Runtime `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built walk $root
