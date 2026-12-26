#requires -Version 7.4
# Compile each filter with the upstream implementation it uses.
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
foreach ($crate in 'lean_blocks','lean_matches','lean_optimal','lean_deflate','inflate','zip') {
    $base = if ($crate.StartsWith('lean_')) { $lean } else { $zlib }
    $dest = [IO.Directory]::CreateDirectory("$src/$crate").FullName
    Copy-Item -Path "$base/$crate/src/*.rt" -Destination $dest
}
# zip imports both directions. Keep the opposite signature for type
# checking, with no implementation or runtime binding in this executable.
foreach ($name in 'compress','decompress') {
    $filterLibs = if ($name -eq 'compress') {
        @("$src/lean_blocks","$src/lean_matches","$src/lean_optimal","$src/lean_deflate",
          "$PSScriptRoot/zlib/interfaces/inflate")
    } else {
        @("$PSScriptRoot/zlib/interfaces/lean_deflate","$src/inflate")
    }
    $crates = $libs + $filterLibs + @("$PSScriptRoot/zlib/codec","$src/zip")
    & "$win/Stage0.ps1" "$PSScriptRoot/zlib/$name" -Backend LLVM -Runtime -StreamOnly -Library $crates `
        -Directory "$root/$name" -Checker $Checker -MemoryGiB $MemoryGiB -Optimization $Optimization
}
