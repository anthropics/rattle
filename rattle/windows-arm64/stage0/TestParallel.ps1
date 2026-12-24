#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/parallel tests $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += New-SingleThreadPool "$root/pool"
$graph.Dependencies.pool = @('std')
$graph.Library += Copy-CompilerCrate 'pool/parallel' "$root/parallel"
$graph.Dependencies.parallel = @('base','goal_lemmas','std_lemmas','limits','pool','std')
$graph.Dependencies.app = @('std','base','pool','parallel')
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/parallel.rt" @graph -Backend LLVM -Runtime `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built parallel $root
