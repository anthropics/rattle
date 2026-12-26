#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache, [switch]$UnitTest,
    [ValidateRange(1,16)][int]$BatchesPerCheck = 1)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/syntax tests $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'syntax' "$root/syntax"
$graph.Dependencies.syntax = @('base','goal_lemmas','std_lemmas','limits','std')
$graph.Dependencies.app = @('std','syntax')
$program = if ($UnitTest) { 'syntax' } else { 'rattle-parse' }
$opt = if ($UnitTest) { 0 } else { 2 }
& "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/$program.rt" @graph -Backend LLVM -Runtime `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -StageCache $StageCache `
    -StreamBatches -BatchesPerCheck $BatchesPerCheck -BatchSize @{ syntax=160 } -ArenaNodes 14000000 -StackReserveMiB 32 -Optimization $opt -Run:$UnitTest
