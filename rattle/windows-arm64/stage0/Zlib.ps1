#requires -Version 7.4
# Each direction gets its own AnTT evaluation and a fresh set of crate roots.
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
$zip = [IO.Directory]::CreateDirectory("$src/zip").FullName
Copy-Item -LiteralPath "$zlib/zip/src/lib.rt" -Destination $zip
$base = @("$PSScriptRoot/huffman/bytes","$PSScriptRoot/zlib/checksum")

foreach ($name in 'compress','decompress') {
    $common = [IO.Directory]::CreateDirectory("$src/$name/common").FullName
    Copy-Item -LiteralPath "$zlib/common/src/tables.rt" -Destination $common
    $libs = $base + $common
    if ($name -eq 'compress') {
        Copy-Item -LiteralPath "$PSScriptRoot/zlib/common/lib.rt","$zlib/common/src/target.rt" -Destination $common
        $blocks = [IO.Directory]::CreateDirectory("$src/$name/lean_blocks").FullName
        Copy-Item -LiteralPath "$PSScriptRoot/zlib/lean_blocks/lib.rt" -Destination $blocks
        foreach ($file in 'codes.rt','tokens.rt','spelling.rt','sink.rt') {
            Copy-Item -LiteralPath "$lean/lean_blocks/src/$file" -Destination $blocks
        }
        $matchesCrate = [IO.Directory]::CreateDirectory("$src/$name/lean_matches").FullName
        Copy-Item -Path "$lean/lean_matches/src/*.rt" -Destination $matchesCrate
        $libs += @($blocks,$matchesCrate)
    } else {
        Copy-Item -LiteralPath "$PSScriptRoot/huffman/common/lib.rt" -Destination $common
        foreach ($file in 'code.rt','bits.rt','output.rt') {
            Copy-Item -LiteralPath "$zlib/common/src/$file" -Destination $common
        }
        $inflate = [IO.Directory]::CreateDirectory("$src/$name/inflate").FullName
        Copy-Item -Path "$zlib/inflate/src/*.rt" -Destination $inflate
        $libs += $inflate
    }
    $libs += @("$PSScriptRoot/zlib/adapters/$name/codec",$zip)
    & "$win/Stage0.ps1" "$PSScriptRoot/zlib/$name" -Backend LLVM -Runtime -Library $libs `
        -Directory "$root/$name" -Checker $Checker -MemoryGiB $MemoryGiB -Optimization $Optimization
}
