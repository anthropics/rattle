#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/base tests $([guid]::NewGuid())").FullName

function Test-BaseProgram([string]$Name, [string]$Main, [string[]]$Modules, [hashtable]$Graph) {
    $dir = "$root/$Name"
    $app = [IO.Directory]::CreateDirectory("$dir/app").FullName
    Set-Content -LiteralPath "$app/main.rt" -Value $Main
    foreach ($file in $Modules) {
        Copy-Item -LiteralPath "$win/../compiler/base/src/$file" -Destination $app -Recurse
    }
    $built = & "$win/Stage0.ps1" $app @Graph -Backend LLVM -Runtime -Checker $Checker -MemoryGiB 4 -Run -Directory "$dir/out"
    if ($built.NativeExit -ne 42) { throw "Compiler base $Name returned $($built.NativeExit)." }
    # The global claims log owns two buffers for the lifetime of the process.
    $flags = @()
    if ($Name -eq 'claims') { $flags += '-DEXPECTED_LIVE=2' }
    foreach ($level in 0,2) {
        New-BootstrapTestExecutable $built 'huffman/checked.c' checked_entry $level "$dir/check$level.exe" $flags
        & "$dir/check$level.exe"
        if ($LASTEXITCODE -ne 42) { throw "Checked base $Name returned $LASTEXITCODE at -O$level." }
        if ($Name -eq 'filter') {
            Test-BootstrapRace $built $level "$dir/shared$level.exe"
            Write-Host "KeyFilter passed 16 races with 16 threads at -O$level."
        }
        if ($Name -eq 'source') {
            # Byte 1 splits the character and byte 3 exceeds the string length.
            foreach ($end in 1,3) {
                & "$dir/check$level.exe" $end
                if ($LASTEXITCODE -ne 256) { throw "Expected a bounds fault at byte $end at -O$level, got $LASTEXITCODE." }
            }
        }
        if ($Name -eq 'index') {
            # The compiler rejects overflowing capacity and reserved positions before allocation.
            foreach ($mode in 1,2) {
                & "$dir/check$level.exe" $mode
                if ($LASTEXITCODE -ne 256) { throw "Expected table_is_full for mode $mode at -O$level, got $LASTEXITCODE." }
            }
        }
    }
    Write-Host "Compiler base $Name and allocation checks passed at -O0 and -O2."
}

Test-BaseProgram filter (Get-FilterProbe) @('key_filter.rt') @{}
Test-BaseProgram index (Get-IndexProbe) @('item_index.rt','item_index','occurrences.rt') @{}
$reports = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/reports.rt" -Raw
Test-BaseProgram reports $reports @('span.rt','diagnostics.rt') @{}
$limits = New-LimitsGraph $root
$source = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/source.rt" -Raw
Test-BaseProgram source $source @('span.rt','source.rt') @{ Library=$limits.Library }
Test-BaseProgram values (Get-BaseProbe) @(
    'id.rt','checked.rt','small_vec.rt','boxed.rt','snapshot.rt','name.rt','buckets.rt'
) $limits
$claims = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/claims.rt" -Raw
Test-BaseProgram claims $claims @() (New-BaseGraph $root $limits)
