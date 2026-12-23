#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/memo tests $([guid]::NewGuid())").FullName

# Build the original Memo implementation. Only its target changes.
$lib = [IO.Directory]::CreateDirectory("$dir/memo").FullName
$memo = [IO.File]::ReadAllText("$win/../compiler/base/memo/src/lib.rt")
[IO.File]::WriteAllText("$lib/lib.rt", $memo.Replace('#![targets("x86_64-linux")]','#![targets("aarch64-windows")]'))
$options = @{ Backend='LLVM'; Runtime=$true; Checker=$Checker; MemoryGiB=4 }
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/memo.rt" @options -Library $lib -Run -Directory "$dir/owned"
if ($built.NativeExit -ne 42) { throw "Compiler Memo returned $($built.NativeExit)." }

$race = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/race.rt" @options -Directory "$dir/shared"
# A stress run alone cannot distinguish an acquire load from a relaxed load.
$ir = [IO.File]::ReadAllText($race.LLVM)
foreach ($pattern in 'load atomic i32, .* acquire, align 4','store atomic i32 .* release, align 4',
                     'cmpxchg ptr .* acq_rel acquire, align 4','atomicrmw add ptr .* seq_cst, align 8',
                     'cmpxchg ptr .* acq_rel acquire, align 8','atomicrmw add ptr .* acq_rel, align 8') {
    if ($ir -cnotmatch $pattern) { throw "Missing atomic operation matching $pattern." }
}

function New-TestExecutable($Build, [string]$Adapter, [string]$Entry, [int]$Level, [string]$Path) {
    $objects = @($Build.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
    & clang --target=aarch64-w64-windows-gnu "-O$Level" -ffreestanding -nostdlib -Wall -Werror `
        "-Wl,--entry,$Entry,--subsystem,console" $Build.LLVM "$PSScriptRoot/$Adapter" @objects -lkernel32 -o $Path
    if ($LASTEXITCODE) { throw "Failed to link $Adapter at -O$Level." }
}

foreach ($level in 0,2) {
    New-TestExecutable $built 'huffman/checked.c' checked_entry $level "$dir/owned$level.exe"
    & "$dir/owned$level.exe"
    if ($LASTEXITCODE -ne 42) { throw "Checked Memo returned $LASTEXITCODE at -O$level." }
    New-TestExecutable $race 'bootstrap/race.c' race_entry $level "$dir/shared$level.exe"
    # A fresh process initializes a new shared static for each race.
    foreach ($round in 1..16) {
        & "$dir/shared$level.exe"
        if ($LASTEXITCODE -ne 42) { throw "Race $round returned $LASTEXITCODE at -O$level." }
    }
    Write-Host "Compiler Memo, allocation checks and 16 races with 16 threads passed at -O$level."
}
