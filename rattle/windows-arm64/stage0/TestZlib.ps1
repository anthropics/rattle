#requires -Version 7.4
[CmdletBinding()]
param(
    [string]$Checker,
    [ValidateRange(1,64)][int]$MemoryGiB = 4,
    [string]$CanterburyDirectory
)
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

function Test-RoundTrip([byte[]]$Plain, [int]$BlockType, [string]$Level = '', [int]$Final = -1, [switch]$ReturnSize) {
    $encoded = Invoke-Filter compress $Plain -level $Level -folder "$build/compress"
    $debug = Invoke-Filter debug $Plain -level $Level -folder "$build/compress"
    $levelNumber = if ($Level.Length) { [int]$Level } else { 4 }
    $flags = @(0x01,0x01,0x5e,0x5e,0x5e,0x5e,0x9c,0xda,0xda,0xda,0xda)[$levelNumber]
    if (![Linq.Enumerable]::SequenceEqual[byte]($encoded,$debug)) { throw 'Encoder optimization mismatch.' }
    if ($encoded.Length -gt 6 + $Plain.Length + 5 * (1 + [Math]::Floor($Plain.Length/65535)) -or
        $encoded[0] -ne 0x78 -or $encoded[1] -ne $flags -or
        ($Final -ge 0 -and ($encoded[2] -band 1) -ne $Final) -or (($encoded[2] -shr 1) -band 3) -ne $BlockType) {
        throw "Unexpected header, block type or size for $($Plain.Length) input bytes at level $levelNumber."
    }
    Test-Decode $encoded $Plain
    $reader = [IO.Compression.ZLibStream]::new([IO.MemoryStream]::new($encoded),[IO.Compression.CompressionMode]::Decompress)
    $decoded = [IO.MemoryStream]::new()
    try { $reader.CopyTo($decoded) } finally { $reader.Dispose() }
    if (![Linq.Enumerable]::SequenceEqual[byte]($Plain,$decoded.ToArray())) { throw '.NET decode mismatch.' }
    Test-Decode (Get-ZlibStream $Plain) $Plain
    if ($ReturnSize) { return $encoded.Length }
}

# Two disjoint literal alphabets give the planner a clear cut point.
# The same stream should stay in one coded block for levels 1 through 4.
$mix = [byte[]]::new(98304)
[Random]::new(1024).NextBytes($mix)
for ($i=0; $i -lt $mix.Length; $i++) {
    $mix[$i] = ($mix[$i] -band 15) + 128 * ($i -ge 49152)
}
foreach ($level in 0..10) {
    $kind = if ($level -eq 0) { 0 } else { 2 }
    $final = [int]($level -in 1..4)
    Test-RoundTrip $mix $kind -Level "$level" -Final $final
}
$default = Invoke-Filter compress $mix -folder "$build/compress"
$explicit = Invoke-Filter compress $mix -level '"4"' -folder "$build/compress"
if (![Linq.Enumerable]::SequenceEqual[byte]($default,$explicit)) { throw 'Expected default level 4.' }
foreach ($bad in '11','-1','01','4294967296','1 2','""','"7','x') {
    $unexpected = Invoke-Filter compress @() -level $bad -expected 4 -folder "$build/compress"
    if ($unexpected.Length) { throw "Invalid level $bad produced output." }
}

# Require all three block types from the native encoder. The decoder also
# consumes an independently encoded .NET stream for every sample.
Test-RoundTrip @() 1
Test-RoundTrip @(0,1,127,254,255) 1
$rng = [Random]::new(724)
foreach ($size in 65535,65536,196608) {
    $random = [byte[]]::new($size)
    $rng.NextBytes($random)
    Test-RoundTrip $random 0
}
$repeated = [Text.Encoding]::ASCII.GetBytes(('Rattle on ARM64 ' * 65536))
# At the 1 MiB boundary the planner samples four regions. Level 7 uses
# the resulting profile for both search effort and block splitting.
Test-RoundTrip $repeated 2 -Final 1
Test-RoundTrip $repeated 2 -Level 7 -Final 0
$noise = [byte[]]::new(1MB)
$rng.NextBytes($noise)
Test-RoundTrip $noise 0 -Level 7 -Final 0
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
Test-RoundTrip $limit 2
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

if ($CanterburyDirectory) {
    $rows = foreach ($line in Get-Content "$win/../examples/zlib/benchmark/corpus.sha256") {
        if ($line -notmatch '^([a-f0-9]{64})  corpus/canterbury/([^/]+)$') { continue }
        $hash, $file = $Matches[1], $Matches[2]
        $path = (Resolve-Path -LiteralPath (Join-Path $CanterburyDirectory $file)).Path
        if ((Get-FileHash -LiteralPath $path).Hash -ne $hash) { throw "Invalid corpus file $file." }
        $data = [IO.File]::ReadAllBytes($path)
        $size = Test-RoundTrip $data 2 -ReturnSize
        [pscustomobject]@{ File=$file; Bytes=$data.Length; Encoded=$size }
    }
    if ($rows.Count -ne 11) { throw 'Expected 11 Canterbury files.' }
    $rows | Export-Csv "$build/canterbury.csv"
    Write-Host "Canterbury compressed to $(($rows | Measure-Object Encoded -Sum).Sum) bytes."
}
Write-Host "ARM64 zlib passed levels 0-10, block selection and splitting, .NET interoperability, framing, checksum and size tests at -O0 and -O2 in $build."
