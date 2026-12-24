#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/encoding tests $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'encoding' "$root/encoding"
$graph.Dependencies.encoding = @('base','goal_lemmas','std_lemmas','limits','std')
$graph.Dependencies.app = @('std','base','encoding')
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/encoding.rt" @graph -Backend LLVM -Runtime `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built encoding $root
