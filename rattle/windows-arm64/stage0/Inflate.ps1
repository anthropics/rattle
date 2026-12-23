#requires -Version 7.4
# Build the upstream raw DEFLATE decoder with the reference front end.
[CmdletBinding()]
param(
    [string]$Directory = "$PSScriptRoot/../build/stage0/inflater",
    [string]$Checker,
    [ValidateRange(1,64)][int]$MemoryGiB = 4,
    [ValidateRange(0,3)][int]$Optimization = 2
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$zlib = "$win/../examples/zlib"
$root = [IO.Path]::GetFullPath($Directory,$PWD.Path)
# Work in a fresh source tree so stale files cannot enter the crate.
$src = "$root/sources $([guid]::NewGuid())"
$common = [IO.Directory]::CreateDirectory("$src/common").FullName
$inflate = [IO.Directory]::CreateDirectory("$src/inflate").FullName
Copy-Item -LiteralPath "$PSScriptRoot/huffman/common/lib.rt" -Destination $common
foreach ($file in 'code.rt','bits.rt','tables.rt','output.rt','target.rt') {
    Copy-Item -LiteralPath "$zlib/common/src/$file" -Destination $common
}
Copy-Item -Path "$zlib/inflate/src/*.rt" -Destination $inflate
$libs = @("$PSScriptRoot/huffman/bytes",$common,$inflate)
& "$win/Stage0.ps1" "$PSScriptRoot/huffman/inflater" -Backend LLVM -Runtime -Library $libs `
    -Directory $root -Checker $Checker -MemoryGiB $MemoryGiB -Optimization $Optimization
