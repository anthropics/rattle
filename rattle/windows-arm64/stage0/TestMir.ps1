#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/mir tests $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-StackGraph $root)
$graph.Library += Copy-CompilerCrate 'encoding' "$root/encoding"
$graph.Dependencies.encoding = @('base','goal_lemmas','std_lemmas','limits','std')
$graph.Library += Copy-CompilerCrate 'mir' "$root/mir"
$graph.Dependencies.mir = @('base','stack','encoding','goal_lemmas','std_lemmas','limits','std')
$graph.Dependencies.app = @('std','encoding','mir')
$graph.BatchSize = @{ mir=320 }
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/mir.rt" @graph -Backend LLVM -Runtime -StackReserveMiB 32 -Optimization 0 `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built mir $root
