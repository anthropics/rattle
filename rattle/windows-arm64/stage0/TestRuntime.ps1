#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [switch]$Smoke, [switch]$WithCodec)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$driver = "$win/Stage0.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/runtime tests $([guid]::NewGuid())").FullName
. "$win/zlib/Filter.ps1"
$build = "$root/stream"
$store = & $driver "$win/examples/store" -Library "$win/examples/checksum" -Backend LLVM -Runtime -Directory $build -Checker $Checker
$ir = [IO.File]::ReadAllText($store.LLVM)
foreach ($op in '@rt_allocate(', '@rt_release(', '@rt_read(', '@rt_write(', 'getelementptr i8') {
    if (!$ir.Contains($op)) { throw "Missing runtime operation $op." }
}
function Test-Stream([string]$Name,[byte[]]$Bytes) {
    $stream = Invoke-Filter $Name $Bytes -folder $build
    $compressed = [IO.MemoryStream]::new($stream)
    $reader = [IO.Compression.ZLibStream]::new($compressed, [IO.Compression.CompressionMode]::Decompress)
    $decoded = [IO.MemoryStream]::new()
    try {
        $reader.CopyTo($decoded)
        if (![Linq.Enumerable]::SequenceEqual[byte]($decoded.ToArray(),$Bytes)) {
            throw "$Name failed .NET zlib round trip for $($Bytes.Length) bytes."
        }
    } finally { $reader.Dispose(); $compressed.Dispose(); $decoded.Dispose() }
    if ($WithCodec) {
        $out = Invoke-Filter decompress $stream -folder "$win/build/llvm"
        if (![Linq.Enumerable]::SequenceEqual[byte]($out,$Bytes)) { throw 'Rattle decoder mismatch.' }
    }
    if ($Bytes.Length -eq 9 -and [Convert]::ToHexString($stream[-4..-1]) -cne '11E60398') {
        throw 'Incorrect Wikipedia checksum.'
    }
}
function Test-Streams([string]$Name) {
    Test-Stream $Name ([Text.Encoding]::ASCII.GetBytes('Wikipedia'))
    $rng = [Random]::new(4645)
    foreach ($length in 0,1,32767,32768,32769,120035) {
        $data = [byte[]]::new($length)
        $rng.NextBytes($data)
        Test-Stream $Name $data
    }
    Write-Host "$Name passed 7 binary stream tests."
}
Test-Streams store
if ($Smoke) { return }
$objects = $store.LinkInputs
& clang --target=aarch64-w64-windows-gnu -O0 -nostdlib '-Wl,--entry,entry,--subsystem,console' $store.LLVM @objects -lkernel32 -o "$build/debug.exe"
if ($LASTEXITCODE) { throw 'Runtime did not link at -O0.' }
Test-Streams debug

# Resolve a nested module through two ordered library crates, including a
# user function whose name matches a host import.
foreach ($path in 'first/nested','second','entry') {
    [void][IO.Directory]::CreateDirectory("$root/$path")
}
[IO.File]::WriteAllText("$root/first/lib.rt",'pub mod nested;')
[IO.File]::WriteAllText("$root/first/nested.rt",'pub mod inner;')
[IO.File]::WriteAllText("$root/first/nested/inner.rt",'pub fn read() -> u8 { 42 }')
[IO.File]::WriteAllText("$root/second/lib.rt",'pub fn answer() -> u8 { first::nested::inner::read() }')
[IO.File]::WriteAllText("$root/entry/main.rt",@'
fn main() -> u8 {
    let p = std::heap::allocate(8);
    unsafe {
        let q = std::heap::at(p, 7);
        let zero = *q;
        *q = second::answer();
        let value = *q;
        let ok = std::heap::release(p);
        if ok == 1 { value + zero } else { 0 }
    }
}
'@)
$program = & $driver "$root/entry" -Library "$root/first","$root/second" -Backend LLVM -Runtime -Run -Directory "$root/linked" -Checker $Checker
if ($program.NativeExit -ne 42) { throw 'Heap or library resolution failure.' }

function Test-Rejection([string]$Name,[string]$Source,[string]$Expected) {
    [IO.File]::WriteAllText("$root/entry/main.rt",$Source)
    $dir = "$root/$Name"
    try {
        & $driver "$root/entry" -Backend LLVM -Runtime -Directory $dir -Checker $Checker | Out-Null
    } catch {
        if ($_.Exception.Message -notlike $Expected) { throw }
        if (Test-Path "$dir/entry.exe") { throw "Published invalid executable for $Name." }
        Write-Host "$Name rejected as expected."
        return
    }
    throw "Accepted $Name."
}
Test-Rejection missing 'mod absent; fn main() -> u8 { 42 }' 'Reference front end rejected*module has no file*'
Test-Rejection unbound 'unsafe extern "Rattle" { safe fn read() -> u8; } fn main() -> u8 { read() }' 'LLVM emission failed*'
Test-Rejection impostor 'struct ExitCode(u8); fn main() -> ExitCode { ExitCode(0) }' 'Reference front end rejected*main*fn()*u8*'
Test-Rejection unsafeMain 'use std::process::ExitCode; unsafe fn main() -> ExitCode { ExitCode::SUCCESS }' 'Reference front end rejected*safe fn()*ExitCode*'
