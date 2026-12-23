#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 4)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$win/zlib/Filter.ps1"
$build = [IO.Directory]::CreateDirectory("$win/build/stage0/zlib tests $([guid]::NewGuid())").FullName
$results = & "$PSScriptRoot/Zlib.ps1" -Directory $build -Checker $Checker -MemoryGiB $MemoryGiB
foreach ($built in $results) {
    $pe = [IO.File]::ReadAllBytes($built.Executable)
    if ([BitConverter]::ToUInt16($pe, [BitConverter]::ToInt32($pe,60)+4) -ne 0xaa64) {
        throw "$($built.Executable) is not ARM64."
    }
    $dir = Split-Path -Parent $built.Executable
    $objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
    & clang --target=aarch64-w64-windows-gnu -O0 -ffreestanding -nostdlib -Wall -Werror `
        '-Wl,--entry,checked_entry,--subsystem,console' $built.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$dir/debug.exe"
    if ($LASTEXITCODE) { throw "Cannot link checked filter in $dir." }
}

function Get-ZlibStream([byte[]]$Plain) {
    $buffer = [IO.MemoryStream]::new()
    $writer = [IO.Compression.ZLibStream]::new($buffer,[IO.Compression.CompressionLevel]::Optimal)
    try { $writer.Write($Plain,0,$Plain.Length) } finally { $writer.Dispose() }
    return ,$buffer.ToArray()
}

function Test-Decode([byte[]]$Data, [byte[]]$Plain, [int]$Exit = 0) {
    foreach ($name in 'decompress','debug') {
        $actual = Invoke-Filter $name $Data -folder "$build/decompress" -expected $Exit
        if (![Linq.Enumerable]::SequenceEqual[byte]($actual,$Plain)) {
            throw "$name returned unexpected bytes for input length $($Data.Length) and status $Exit."
        }
    }
}

function Test-RoundTrip([byte[]]$Plain, [int]$BlockType) {
    $encoded = Invoke-Filter compress $Plain -folder "$build/compress"
    $debug = Invoke-Filter debug $Plain -folder "$build/compress"
    if (![Linq.Enumerable]::SequenceEqual[byte]($encoded,$debug)) { throw 'Encoder optimization mismatch.' }
    if ($encoded.Length -gt 6 + $Plain.Length + 5 * (1 + [Math]::Floor($Plain.Length/65535)) -or
        $encoded[0] -ne 0x78 -or $encoded[1] -ne 0x5e -or (($encoded[2] -shr 1) -band 3) -ne $BlockType) {
        throw "Unexpected header, block type or size for $($Plain.Length) input bytes."
    }
    Test-Decode $encoded $Plain
    $reader = [IO.Compression.ZLibStream]::new([IO.MemoryStream]::new($encoded),[IO.Compression.CompressionMode]::Decompress)
    $decoded = [IO.MemoryStream]::new()
    try { $reader.CopyTo($decoded) } finally { $reader.Dispose() }
    if (![Linq.Enumerable]::SequenceEqual[byte]($Plain,$decoded.ToArray())) { throw '.NET decode mismatch.' }
    Test-Decode (Get-ZlibStream $Plain) $Plain
}

Test-RoundTrip @() 1
Test-RoundTrip @(0,1,127,254,255) 1
$rng = [Random]::new(724)
foreach ($size in 65535,65536,196608) {
    $random = [byte[]]::new($size)
    $rng.NextBytes($random)
    Test-RoundTrip $random 0
}
$repeated = [Text.Encoding]::ASCII.GetBytes(('Rattle on ARM64 ' * 65536))
Test-RoundTrip $repeated 1
$dynamic = Get-ZlibStream $repeated
if ((($dynamic[2] -shr 1) -band 3) -ne 2) { throw 'Expected a dynamic test stream.' }

# Known empty stream, all truncations, invalid method, FCHECK, preset dictionary,
# reserved block, bad Adler-32, extra bytes and concatenated streams.
$empty = [Convert]::FromHexString('789C030000000001')
Test-Decode $empty @()
for ($i=0; $i -lt $empty.Length; $i++) {
    $prefix = [byte[]]::new($i)
    [Array]::Copy($empty,$prefix,$i)
    Test-Decode $prefix @() 1
}
foreach ($hex in '7918030000000001','789D030000000001','7820030000000001','789C0700000001','789C030000000000') {
    Test-Decode ([Convert]::FromHexString($hex)) @() 1
}
$dynamic[-1] = $dynamic[-1] -bxor 1
Test-Decode $dynamic @() 1
Test-Decode ($empty + 0) @() 1
Test-Decode ($empty + $empty) @() 1

$limit = [byte[]]::new(4MB)
Test-RoundTrip $limit 1
foreach ($name in 'compress','debug') {
    $reply = Invoke-Filter $name ([byte[]]::new(4MB+1)) -folder "$build/compress" -expected 3
    if ($reply.Length) { throw 'Oversized input produced output.' }
}
$maxStream = 4MB + 6 + 5 * (1 + [Math]::Floor(4MB/65535))
Test-Decode ([byte[]]::new($maxStream)) @() 1
Test-Decode ([byte[]]::new($maxStream+1)) @() 3
$expanded = [byte[]]::new(16MB)
Test-Decode (Get-ZlibStream $expanded) $expanded
Test-Decode (Get-ZlibStream ([byte[]]::new(16MB+1))) @() 2
Write-Host "ARM64 zlib passed .NET interoperability, framing, checksum and size tests at -O0 and -O2 in $build."
