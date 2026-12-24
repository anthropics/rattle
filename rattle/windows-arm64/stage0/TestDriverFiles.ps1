#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/driver files $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'driver/files' "$root/files"
$graph.Dependencies.files = @('base','goal_lemmas','std_lemmas','std')
$graph.Dependencies.app = @('std','files')
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/driver_files.rt" @graph -Backend LLVM -Runtime `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -StageCache $StageCache -Optimization 0
$source = "$root/東京 🙂.rt"
[IO.File]::WriteAllBytes($source, [byte[]](0, 255, 13, 10, 42))
foreach ($level in 0,2) {
    $exe = "$root/check$level.exe"
    New-BootstrapTestExecutable $built 'huffman/checked.c' checked_entry $level $exe
    & $exe $source $root "$root/missing.rt" "$source/child.rt"
    if ($LASTEXITCODE -ne 42) { throw "Compiler driver files returned $LASTEXITCODE at -O$level." }
    Write-Host "Compiler disk and memory files, allocation and handle checks passed at -O$level."
}
