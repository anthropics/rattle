#requires -Version 7.4
# Exercise the compiler and backend as separate Windows programs.
[CmdletBinding()]
param([string]$Compiler, [string]$Emitter, [string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$win/Tools.ps1"
if (!$Compiler) { $Compiler = Get-PackagedTool rattle-compile }
if (!$Compiler) { throw 'Pass the Executable from TestCompilerCrate.ps1 compile with -Compiler.' }
if (!$Emitter) { $Emitter = Get-PackagedTool rattle-arm64 }
if (!$Emitter) { throw 'Supply the ARM64 backend with -Emitter.' }
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/native compiler 東京 $([guid]::NewGuid())").FullName
$settings = @{ Compiler=$Compiler; Emitter=$Emitter; Checker=$Checker; Run=$true }
function Test-Program([string]$Name, [string]$Body, [int]$Exit) {
    $source = "$root/$Name.rt"
    [IO.File]::WriteAllText($source, '#![targets("aarch64-windows")]' + [char]10 + $Body)
    $built = & "$win/CompileArm64.ps1" $source @settings -Directory "$root/$Name"
    if ($built.NativeExit -ne $Exit -or $built.ModelExit -ne $Exit) { throw "Unexpected exit in $Name." }
    foreach ($path in $built.Mir,$built.Object,$built.Executable) {
        if ((Get-Item -LiteralPath $path).Length -eq 0) { throw "Empty output $path." }
    }
    Write-Host "$Name returned $Exit on Windows and in AnTT."
}
Test-Program literal 'fn main() -> u8 { 42 }' 42
Test-Program sum 'fn main() -> u8 { 20 + 22 }' 42
Test-Program calls 'fn bump(x: u8) -> u8 { x + 1 } fn main() -> u8 { bump(40) }' 41
Test-Program forward 'fn main() -> u8 { twice(21) } fn twice(v: u8) -> u8 { v + v }' 42
Test-Program eight @'
fn main() -> u8 { sum(1, 2, 3, 4, 5, 6, 7, 8) }
fn sum(a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8, h: u8) -> u8 {
    a + b + c + d + e + f + g + h
}
'@ 36
Test-Program comparison @'
fn above(a: u8, b: u8) -> bool { a > b }
fn main() -> u8 { if above(42, 1) { 255 } else { 0 } }
'@ 255
Test-Program breaking @'
fn main() -> u8 {
    let mut n: u8 = 0;
    loop { if n == 7 { break; } n = n + 1; }
    n * 6
}
'@ 42
Test-Program recursive @'
fn repeat(n: u8) -> u8 { if n == 0 { 0 } else { repeat(n - 1) + 2 } }
fn main() -> u8 { repeat(6) }
'@ 12
$loop = & "$win/CompileArm64.ps1" "$win/examples/stage0.rt" @settings -Directory "$root/loop"
if ($loop.NativeExit -ne 42 -or $loop.ModelExit -ne 42) { throw 'Loop failed.' }
Write-Host 'Loop with a function call returned 42 on Windows and in AnTT.'
# A rejected source file must not replace any previous successful output.
$bad = "$root/literal.rt"
$cases = [ordered]@{
    'invalid body syntax' = 'fn main() -> u8 { let x = ; 42 }'
    'type check failed' = 'fn main() -> u8 { true }'
    'name resolution failed' = 'fn main(value: Missing) -> u8 { 42 }'
    'missing main' = 'fn other() -> u8 { 42 }'
    'source does not target Windows ARM64' = '#![targets("x86_64-linux")] fn main() -> u8 { 42 }'
    'borrow check failed' = 'fn main() -> u8 { let x: u8 = 0; x = 42; x }'
    'ARM64 object step failed*unsupported or malformed*' = 'fn main() -> u8 { let x: u8 = 84; x / 2 }'
    'Machine fault*' = 'fn main() -> u8 { let x: u8 = 255; x + 1 }'
}
$expected = Get-FileHash "$root/literal/literal.*"
foreach ($case in $cases.Keys) {
    $source = $cases[$case]
    if (!$source.StartsWith('#!')) { $source = '#![targets("aarch64-windows")]' + [char]10 + $source }
    [IO.File]::WriteAllText($bad, $source)
    $pattern = if ($case.EndsWith('*')) { $case } else { "Rattle front end failed (1).*$case*" }
    try {
        & "$win/CompileArm64.ps1" $bad @settings -Directory "$root/literal"
        throw "Accepted $case."
    } catch {
        if ($_.Exception.Message -notlike $pattern) { throw }
    }
    if (Test-Path "$root/literal/candidate-*") { throw "Left temporary files after $case." }
    foreach ($entry in $expected) {
        if ((Get-FileHash -LiteralPath $entry.Path).Hash -cne $entry.Hash) { throw "Replaced $($entry.Path)." }
    }
}
Write-Host "Compiler rejection cases passed. Outputs in $root."
$loop
