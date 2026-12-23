#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/base tests $([guid]::NewGuid())").FullName
. "$PSScriptRoot/BootstrapSources.ps1"
$graph = New-LimitsGraph $dir
$app = [IO.Directory]::CreateDirectory("$dir/app").FullName
Set-Content -LiteralPath "$app/main.rt" -Value (Get-BaseProbe)
foreach ($file in 'boxed.rt','snapshot.rt','name.rt','buckets.rt') {
    Copy-Item -LiteralPath "$win/../compiler/base/src/$file" -Destination $app
}
$built = & "$win/Stage0.ps1" $app @graph -Backend LLVM -Runtime -Checker $Checker -MemoryGiB 4 -Run -Directory "$dir/out"
if ($built.NativeExit -ne 42) { throw "Compiler base values returned $($built.NativeExit)." }
$objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
foreach ($level in 0,2) {
    & clang --target=aarch64-w64-windows-gnu "-O$level" -ffreestanding -nostdlib -Wall -Werror `
        '-Wl,--entry,checked_entry,--subsystem,console' $built.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$dir/check$level.exe"
    if ($LASTEXITCODE) { throw "Cannot link checked base values at -O$level." }
    & "$dir/check$level.exe"
    if ($LASTEXITCODE -ne 42) { throw "Checked base values returned $LASTEXITCODE at -O$level." }
}
Write-Host 'Compiler Id, Boxed, Snapshot, Name, Buckets and allocation checks passed at -O0 and -O2.'
