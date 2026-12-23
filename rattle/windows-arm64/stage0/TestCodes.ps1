#requires -Version 7.4
# Exercise upstream DEFLATE code assignment and decoding through reference MIR.
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 3)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/codes $([guid]::NewGuid())").FullName
$app = [IO.Directory]::CreateDirectory("$root/huffman").FullName
$build = "$root/output"
. "$win/zlib/Filter.ps1"
$common = [IO.Directory]::CreateDirectory("$root/common").FullName
# Keep the original modules byte for byte, including their contracts.
Copy-Item -LiteralPath "$PSScriptRoot/huffman/common/lib.rt" -Destination $common
foreach ($file in 'code.rt','bits.rt','tables.rt','output.rt','target.rt') {
    Copy-Item -LiteralPath "$win/../examples/zlib/common/src/$file" -Destination $common
}
Copy-Item -LiteralPath "$win/../examples/zlib/blocks/src/codes.rt","$PSScriptRoot/huffman/main.rt" -Destination $app
function Build-Probe([string]$Source, [string]$Directory) {
    $libs = @("$PSScriptRoot/huffman/bytes",$common)
    $built = & "$win/Stage0.ps1" $Source -Backend LLVM -Runtime -Library $libs -Directory $Directory -Checker $Checker -MemoryGiB $MemoryGiB
    $objects = $built.LinkInputs
    & clang --target=aarch64-w64-windows-gnu -O0 -nostdlib '-Wl,--entry,entry,--subsystem,console' $built.LLVM @objects -lkernel32 -o "$Directory/debug.exe"
    if ($LASTEXITCODE) { throw "Failed to link $Source at -O0." }
}
Build-Probe $app $build

# Traverse the code space from left to right, allocating a 15-bit interval
# per symbol in length order. The upstream module uses counts and first codes.
function Test-Alphabet([byte[]]$Lengths) {
    $inputBytes = [byte[]]::new(288)
    $Lengths.CopyTo($inputBytes,0)
    $expected = [byte[]]::new(576)
    $position = 0
    $valid = $true
    for ($bits=1; $bits -le 15; $bits++) {
        for ($symbol=0; $symbol -lt 288; $symbol++) {
            if ($inputBytes[$symbol] -gt 15) { $valid = $false }
            if ($inputBytes[$symbol] -ne $bits) { continue }
            $word = 0
            for ($i=0; $i -lt $bits; $i++) {
                $word = $word -bor ((($position -shr (14-$i)) -band 1) -shl $i)
            }
            $expected[2*$symbol] = $word -band 255
            $expected[2*$symbol+1] = $word -shr 8
            $position += 1 -shl (15-$bits)
        }
    }
    $exit = if ($valid -and $position -eq 32768) { 0 } else { 1 }
    foreach ($name in 'huffman','debug') {
        $actual = Invoke-Filter $name $inputBytes -expected $exit -folder $build
        if ($exit -eq 0) {
            if (![Linq.Enumerable]::SequenceEqual[byte]($actual,$expected)) { throw "$name produced wrong codes." }
        } elseif ($actual.Length) { throw "$name wrote codes for an invalid tree." }
    }
}
Test-Alphabet (@(8)*144 + @(9)*112 + @(7)*24 + @(8)*8)
Test-Alphabet (1..15 + 15)
Test-Alphabet @(1,0,2,3,3)
Test-Alphabet @()
Test-Alphabet @(1)
Test-Alphabet @(1,1,1)
Test-Alphabet @(1,1,16)
Test-Alphabet @(255)
$rng = [Random]::new(1951)
foreach ($count in 2,7,19,30,128,256,288) {
    $leaves = [Collections.Generic.List[byte]]::new()
    $leaves.Add(0)
    while ($leaves.Count -lt $count) {
        $chosen = $rng.Next($leaves.Count)
        if ($leaves[$chosen] -eq 15) { continue }
        $depth = $leaves[$chosen] + 1
        $leaves[$chosen] = $depth
        $leaves.Add($depth)
    }
    Test-Alphabet $leaves.ToArray()
}
Write-Host "Upstream Huffman tests passed 15 alphabets and all 32768 prefixes of each complete tree at -O0 and -O2. Output in $build."

$fixed = "$root/decoder"
Build-Probe "$PSScriptRoot/huffman/fixed" $fixed

# Raw, final fixed blocks produced with .NET DeflateStream. Cover empty
# input, a high literal, overlapping copies and extra length/distance bits.
function Test-Fixed([string]$Hex, [byte[]]$Plain, [int]$Exit = 0) {
    $data = [Convert]::FromHexString($Hex)
    foreach ($name in 'fixed','debug') {
        $actual = Invoke-Filter $name $data -expected $Exit -folder $fixed
        if (![Linq.Enumerable]::SequenceEqual[byte]($actual,$Plain)) {
            throw "$name decoded the wrong bytes for $Hex."
        }
    }
}
Test-Fixed '0300' @()
Test-Fixed 'FB0F00' @(255)
Test-Fixed '63F8C7C8308A4643E01F95930100' (@(0,254,1)*200)
Test-Fixed '6360646266616563E7E0E4E2E6E1E5E317101412166118151C0D10DEC19B1800' ((0..20)*33)
# One A followed by fifteen 258-byte matches at distance 1, then
# 225 or 226 more bytes. Only the first fits in the output buffer.
Test-Fixed '731C05A360148C8251300A46C1281805A360148C8251300A46C1B00700' (@(65)*4096)
Test-Fixed '731C05A360148C8251300A46C1281805A360148C8251300A46C1F00700' @() 1
# Missing header, truncated data, trailing byte, unsupported block type,
# reserved literal/length and distance codes and a match before any output.
foreach ($bad in '', '03', 'FB0F', '030000', '0500', '1B0300', '73043E00', '030200') {
    Test-Fixed $bad @() 1
}
Write-Host "Fixed DEFLATE block tests passed at -O0 and -O2. Output in $fixed."
