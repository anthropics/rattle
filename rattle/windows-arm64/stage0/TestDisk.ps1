#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/BootstrapSources.ps1"
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/disk tests $([guid]::NewGuid())").FullName
Set-Content -LiteralPath "$dir/disk.rt" -Value (Get-DiskProbe)
$built = & "$win/Stage0.ps1" "$dir/disk.rt" -Backend LLVM -Runtime `
    -Checker $Checker -MemoryGiB 4 -Directory "$dir/out"

$objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
& clang --target=aarch64-w64-windows-gnu -O0 -ffreestanding -nostdlib -Wall -Werror `
    '-Wl,--entry,checked_entry,--subsystem,console' $built.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$dir/debug.exe"
if ($LASTEXITCODE) { throw 'Failed to link checked disk test.' }

foreach ($exe in $built.Executable,"$dir/debug.exe") {
    $name = [IO.Path]::GetFileNameWithoutExtension($exe)
    $partial = "$dir/$name 東京.partial"
    $output = "$dir/$name 🙂.bin"
    & $exe $partial $output $dir
    if ($LASTEXITCODE -ne 42) { throw "$exe disk test returned $LASTEXITCODE." }
    if ((Test-Path -LiteralPath $partial) -or (Test-Path -LiteralPath $output)) {
        throw 'Disk test left temporary or output files behind.'
    }

    # Force both exclusive opens to fail and check the existing bytes independently.
    [IO.File]::WriteAllText($partial, 'keep partial')
    & $exe $partial $output $dir
    if ($LASTEXITCODE -ne 11 -or [IO.File]::ReadAllText($partial) -cne 'keep partial' -or
        [IO.File]::ReadAllText($output) -cne 'old') { throw "$exe failed the partial file collision test ($LASTEXITCODE)." }
    [IO.File]::WriteAllText($output, 'keep output')
    & $exe $partial $output $dir
    if ($LASTEXITCODE -ne 4 -or [IO.File]::ReadAllText($output) -cne 'keep output') {
        throw "$exe failed the output collision test ($LASTEXITCODE)."
    }
    Write-Host "$exe passed compiler disk, offset, replacement and collision tests."
}
