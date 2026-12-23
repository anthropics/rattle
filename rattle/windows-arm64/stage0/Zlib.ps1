#requires -Version 7.4
# Build the two entry points against the same complete codec.
[CmdletBinding()]
param(
    [string]$Directory = "$PSScriptRoot/../build/stage0/zlib",
    [string]$Checker,
    [ValidateRange(1,64)][int]$MemoryGiB = 4,
    [ValidateRange(0,3)][int]$Optimization = 2
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$zlib = "$win/../examples/zlib"
$lean = "$win/../third_party/lean-zip"
$root = [IO.Path]::GetFullPath($Directory,$PWD.Path)
$src = "$root/sources $([guid]::NewGuid())"
$common = [IO.Directory]::CreateDirectory("$src/common").FullName
Copy-Item -LiteralPath "$PSScriptRoot/huffman/common/lib.rt" -Destination $common
foreach ($file in 'code.rt','bits.rt','tables.rt','output.rt','target.rt') {
    Copy-Item -LiteralPath "$zlib/common/src/$file" -Destination $common
}
$libs = @("$PSScriptRoot/huffman/bytes","$PSScriptRoot/zlib/checksum",$common)
foreach ($crate in 'lean_blocks','lean_matches','inflate','zip') {
    $base = if ($crate.StartsWith('lean_')) { $lean } else { $zlib }
    $dest = [IO.Directory]::CreateDirectory("$src/$crate").FullName
    Copy-Item -Path "$base/$crate/src/*.rt" -Destination $dest
}
$libs += @("$src/lean_blocks","$src/lean_matches","$src/inflate","$PSScriptRoot/zlib/codec","$src/zip")
foreach ($name in 'compress','decompress') {
    & "$win/Stage0.ps1" "$PSScriptRoot/zlib/$name" -Backend LLVM -Runtime -Library $libs `
        -Directory "$root/$name" -Checker $Checker -MemoryGiB $MemoryGiB -Optimization $Optimization
}
