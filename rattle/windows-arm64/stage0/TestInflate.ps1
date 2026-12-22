#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 4)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$win/zlib/Filter.ps1"
$build = [IO.Directory]::CreateDirectory("$win/build/stage0/inflate tests $([guid]::NewGuid())").FullName
$built = & "$PSScriptRoot/Inflate.ps1" -Directory $build -Checker $Checker -MemoryGiB $MemoryGiB
# Reuse the same reference MIR. The checked entry counts live heap buffers.
$objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
& clang --target=aarch64-w64-windows-gnu -O0 -ffreestanding -nostdlib -Wall -Werror `
    '-Wl,--entry,checked_entry,--subsystem,console' $built.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$build/debug.exe"
if ($LASTEXITCODE) { throw 'Failed to link the checked inflater.' }

function Test-Block([byte[]]$Data, [byte[]]$Plain, [int]$Exit = 0) {
    foreach ($name in 'inflater','debug') {
        $actual = Invoke-Filter $name $Data -folder $build -expected $Exit
        if (![Linq.Enumerable]::SequenceEqual[byte]($actual,$Plain)) {
            throw "$name returned unexpected bytes for $($Data.Length) compressed bytes."
        }
    }
}

# Empty and fixed blocks, a stored block and a back-reference across blocks.
Test-Block ([Convert]::FromHexString('0300')) @()
Test-Block ([Convert]::FromHexString('63F8C7C8308A4643E01F95930100')) (@(0,254,1)*200)
Test-Block ([Convert]::FromHexString('010300FCFF0001FF')) @(0,1,255)
Test-Block ([Convert]::FromHexString('000100FEFF41030200')) (@(65)*4)

# .NET DeflateStream, with Flush after each run. Three dynamic blocks
# reuse the same tables, separated by empty stored blocks, then a fixed end.
$mixed = [Convert]::FromHexString(
    'ECC1010D000000C2A06CEF5FCA1E0E28000000A073030000FFFF' +
    'ECC1010D000000C2A06EEF1FCA1E0E08000000E8DD000000FFFF' +
    'ECC1010D000000C2A070EFDFC91E0E08000000E8DD000000FFFF0300')
Test-Block $mixed (@(65)*4096 + @(66)*4096 + @(67)*4096)
$dynamic = [Convert]::FromHexString('EDC1010D000000C2A06CEF5FCA1E0E28000000A07303')
Test-Block $dynamic (@(65)*4096)
for ($n = 0; $n -lt $dynamic.Length; $n++) {
    $prefix = [byte[]]::new($n)
    [Array]::Copy($dynamic,$prefix,$n)
    Test-Block $prefix @() 1
}
# Invalid block type, code counts, code tree, stored length, distance and trailing data.
foreach ($hex in '07','FDFFFF','05000000','010100FFFF41','030200','030000') {
    Test-Block ([Convert]::FromHexString($hex)) @() 1
}

# The inflater chooses 9 through 12 table bits based on compressed size.
$rng = [Random]::new(724)
foreach ($n in 600,3000,6000,17500,32768,32769) {
    $plain = [byte[]]::new($n)
    for ($i=0; $i -lt $n; $i++) {
        $plain[$i] = if ($n -ge 32768) { 65 } else { $rng.Next(0,5) }
    }
    $stream = [IO.MemoryStream]::new()
    $writer = [IO.Compression.DeflateStream]::new($stream,[IO.Compression.CompressionLevel]::Optimal,$true)
    try { $writer.Write($plain,0,$n) } finally { $writer.Dispose() }
    $data = $stream.ToArray()
    $stream.Dispose()
    if ($n -gt 32768) { Test-Block $data @() 2 }
    else { Test-Block $data $plain }
}
# A stored block exactly at the input limit, then one extra byte.
$limit = [Convert]::FromHexString('01FB1F04E0') + [byte[]]::new(8187)
Test-Block $limit ([byte[]]::new(8187))
Test-Block ($limit + 0) @() 3
Write-Host "Upstream inflate passed stored, fixed, dynamic, mixed, malformed and boundary tests at -O0 and -O2 in $build."
