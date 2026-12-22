#requires -Version 7.4
# Exercise the real DEFLATE code assignment module through reference MIR.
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
# Keep the original module byte for byte, including its contracts.
Copy-Item -LiteralPath "$win/../examples/zlib/blocks/src/codes.rt","$PSScriptRoot/huffman/main.rt" -Destination $app
$built = & "$win/Stage0.ps1" $app -Backend LLVM -Runtime -Library "$PSScriptRoot/huffman/common" -Directory $build -Checker $Checker -MemoryGiB $MemoryGiB
$objects = $built.LinkInputs
& clang --target=aarch64-w64-windows-gnu -O0 -nostdlib '-Wl,--entry,entry,--subsystem,console' $built.LLVM @objects -lkernel32 -o "$build/debug.exe"
if ($LASTEXITCODE) { throw 'Failed to link the unoptimized Huffman test.' }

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
Write-Host "Upstream codes.rt passed 15 alphabets at -O0 and -O2. Output in $build."
