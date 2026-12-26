#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [switch]$CompilerSource)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/file tests $([guid]::NewGuid())").FullName
if ($Checker) { $Checker = (Resolve-Path -LiteralPath $Checker).Path }

# Compile the original compiler file format with only its target changed.
$lib = [IO.Directory]::CreateDirectory("$dir/file_header").FullName
$header = [IO.File]::ReadAllText("$win/../compiler/cli/header/src/lib.rt")
[IO.File]::WriteAllText("$lib/lib.rt", $header.Replace('#![targets("x86_64-linux")]','#![targets("aarch64-windows")]'))

$compiler = 'stage0'
$inputSource = "$PSScriptRoot/bootstrap/files.rt"
$libraries = @($lib)
if ($CompilerSource) {
    # Use the same compiler_source crate and SOURCE_HASH alias as the upstream CLI.
    & "$PSScriptRoot/New-BootstrapSources.ps1" -Checker $Checker
    $source = "$win/../build/compiler/cli/source-hash/src"
    $hashCrate = "$dir/compiler_source"
    Copy-Item -LiteralPath $source -Destination $hashCrate -Recurse
    $libraries += $hashCrate
    if ([IO.File]::ReadAllText("$hashCrate/lib.rt") -cnotmatch 'pub const HASH: &\[u8\] = b"([0-9a-f]{16})";') {
        throw 'Missing generated compiler version.'
    }
    $compiler = $Matches[1]
    $main = [IO.File]::ReadAllText($inputSource)
    $alias = [IO.File]::ReadAllText("$win/../compiler/cli/src/source_hash.rt")
    $inputSource = "$dir/files.rt"
    [IO.File]::WriteAllText($inputSource, $main.Replace('b"stage0"','SOURCE_HASH') + "`n" + $alias)
}

function Assert-Artifact([string]$Source, [string]$Output) {
    # Derive the bytes independently of file_header's reader and writer.
    [byte[]]$expected = [Text.Encoding]::ASCII.GetBytes("rattle $compiler source`n") +
        [BitConverter]::GetBytes([uint64]3) + [byte[]](0,255,1) + [IO.File]::ReadAllBytes($Source)
    if (![Linq.Enumerable]::SequenceEqual[byte]($expected, [IO.File]::ReadAllBytes($Output))) {
        throw "Unexpected header or payload in $Output."
    }
}

# The driver must pass each word intact and respect the caller's working directory.
Copy-Item -LiteralPath "$win/examples/stage0.rt" -Destination "$dir/entrée 東京.rt"
Push-Location -LiteralPath $dir
try {
    $built = & "$win/Stage0.ps1" $inputSource -Backend LLVM -Runtime `
        -Library $libraries -Run -ArgumentList 'entrée 東京.rt','result 🙂.bin' -Checker $Checker -MemoryGiB 4 -Directory "$dir/out"
} finally { Pop-Location }
if ($built.NativeExit -ne 42) { throw "Relative file test returned $($built.NativeExit)." }
Assert-Artifact "$dir/entrée 東京.rt" "$dir/result 🙂.bin"

$objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
& clang --target=aarch64-w64-windows-gnu -O0 -ffreestanding -nostdlib -Wall -Werror `
    '-Wl,--entry,checked_entry,--subsystem,console' $built.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$dir/debug.exe"
if ($LASTEXITCODE) { throw 'Failed to link checked file test.' }

function Test-FileRun([string]$Exe, [string]$Source, [string]$Output, [int]$Exit) {
    & $Exe $Source $Output
    if ($LASTEXITCODE -ne $Exit) { throw "$Exe returned $LASTEXITCODE for $Source to $Output, expected $Exit." }
    if ($Exit -eq 42) { Assert-Artifact $Source $Output }
}

[IO.File]::WriteAllBytes("$dir/empty.rt", [byte[]]::new(0))
[IO.File]::WriteAllBytes("$dir/bad.rt", [byte[]](0xc3,0x28))
[IO.File]::WriteAllText("$dir/long.rt", "// λ🙂`0`r`n" * 25000)
foreach ($exe in $built.Executable,"$dir/debug.exe") {
    $name = [IO.Path]::GetFileNameWithoutExtension($exe)
    $out = "$dir/$name.bin"
    Test-FileRun $exe "$dir/long.rt" $out 42
    Test-FileRun $exe "$dir/empty.rt" $out 4
    Assert-Artifact "$dir/long.rt" $out
    Test-FileRun $exe "$dir/empty.rt" "$dir/$name empty.bin" 42
    Test-FileRun $exe "$dir/empty.rt" "$dir/missing/output" 4
    foreach ($source in "$dir/bad.rt","$dir/missing.rt",$dir) {
        Test-FileRun $exe $source "$dir/unexpected.bin" 2
        if (Test-Path -LiteralPath "$dir/unexpected.bin") { throw 'An invalid input produced an output.' }
    }
    Write-Host "$exe passed source, compiler header, binary file and error tests."
}
