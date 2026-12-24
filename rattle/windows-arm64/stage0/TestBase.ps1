#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/base tests $([guid]::NewGuid())").FullName

function Test-BaseProgram([string]$Name, [string]$Main, [string[]]$Modules, [hashtable]$Graph) {
    $dir = "$root/$Name"
    $app = [IO.Directory]::CreateDirectory("$dir/app").FullName
    Set-Content -LiteralPath "$app/main.rt" -Value $Main
    foreach ($file in $Modules) {
        Copy-Item -LiteralPath "$win/../compiler/base/src/$file" -Destination $app
    }
    $built = & "$win/Stage0.ps1" $app @Graph -Backend LLVM -Runtime -Checker $Checker -MemoryGiB 4 -Run -Directory "$dir/out"
    if ($built.NativeExit -ne 42) { throw "Compiler base $Name returned $($built.NativeExit)." }
    $objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
    foreach ($level in 0,2) {
        & clang --target=aarch64-w64-windows-gnu "-O$level" -ffreestanding -nostdlib -Wall -Werror `
            '-Wl,--entry,checked_entry,--subsystem,console' $built.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$dir/check$level.exe"
        if ($LASTEXITCODE) { throw "Cannot link checked base $Name at -O$level." }
        & "$dir/check$level.exe"
        if ($LASTEXITCODE -ne 42) { throw "Checked base $Name returned $LASTEXITCODE at -O$level." }
    }
    Write-Host "Compiler base $Name and allocation checks passed at -O0 and -O2."
}

$reports = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/reports.rt" -Raw
Test-BaseProgram reports $reports @('span.rt','diagnostics.rt') @{}
Test-BaseProgram values (Get-BaseProbe) @(
    'id.rt','checked.rt','small_vec.rt','boxed.rt','snapshot.rt','name.rt','buckets.rt'
) (New-LimitsGraph $root)
