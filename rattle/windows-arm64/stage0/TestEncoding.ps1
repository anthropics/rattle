#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6)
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
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run
if ($built.NativeExit -ne 42) { throw "Compiler encoding returned $($built.NativeExit)." }
foreach ($level in 0,2) {
    $exe = "$root/check$level.exe"
    New-BootstrapTestExecutable $built 'huffman/checked.c' checked_entry $level $exe
    & $exe
    if ($LASTEXITCODE -ne 42) { throw "Checked encoding returned $LASTEXITCODE at -O$level." }
    Write-Host "Compiler encoding and allocation checks passed at -O$level."
}
