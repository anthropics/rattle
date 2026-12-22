#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [switch]$Smoke)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/llvm tests $([guid]::NewGuid())").FullName
function Test-Program([string]$Name, [string]$Source, [string]$Reject) {
    $file = "$win/examples/$Name.rt"
    if ($Source) {
        $file = "$root/$Name.rt"
        [IO.File]::WriteAllText($file, $Source)
    }
    $dir = "$root/$Name"
    try {
        $built = & "$win/Stage0.ps1" -Backend LLVM -Source $file -Run -Directory $dir -Checker $Checker
    } catch {
        if (!$Reject -or $_.Exception.Message -notlike $Reject) { throw }
        if (Get-ChildItem -LiteralPath $dir -Filter *.exe) { throw "Published failed program $Name." }
        Write-Host "$Name rejected as expected."
        return
    }
    if ($Reject) { throw "Expected $Name to fail." }
    if ($built.NativeExit -ne 42 -or $built.Backend -ne 'LLVM') { throw "$Name failed with $($built.NativeExit)." }
    $pe = [IO.File]::ReadAllBytes($built.Executable)
    if ([BitConverter]::ToUInt16($pe, [BitConverter]::ToInt32($pe,60)+4) -ne 0xaa64) {
        throw "$Name is not ARM64."
    }
    # Keep the same MIR and exercise the unoptimized stack and branch code.
    $objects = $built.LinkInputs
    & clang --target=aarch64-w64-windows-gnu -O0 -nostdlib '-Wl,--entry,entry,--subsystem,console' $built.LLVM @objects -lkernel32 -o "$dir/debug.exe"
    if ($LASTEXITCODE) { throw "Failed to link $Name at -O0." }
    & "$dir/debug.exe"
    if ($LASTEXITCODE -ne 42) { throw "$Name returned $LASTEXITCODE at -O0." }
    Write-Host "$Name returned 42 at -O0 and -O2."
}
Test-Program aggregate
if ($Smoke) { return }
Test-Program stage0
Test-Program adler32
Test-Program recursion @'
fn fact(n: i64) -> i64 { if n <= 1 { 1 } else { n * fact(n - 1) } }
fn main() -> u8 { (fact(5) - 78) as u8 }
'@
Test-Program raw @'
unsafe fn inc(p: *mut u32) -> u32 { unsafe { *p = *p + 2; *p } }
fn main() -> u8 { let mut n: u32 = 40; unsafe { inc(&raw mut n) as u8 } }
'@
Test-Program pair @'
struct Pair { x: u32, y: u16 }
fn sum(p: Pair) -> u32 { p.x + (p.y as u32) }
fn main() -> u8 { sum(Pair { x: 30, y: 12 }) as u8 }
'@
Test-Program signed @'
fn calc(x: i32) -> i32 { ((x / 2) >> 1) + (x % 3) }
fn main() -> u8 { (-calc(-168)) as u8 }
'@
Test-Program bitwise @'
fn main() -> u8 {
    let a: u64 = 4294967296;
    let b: u16 = 21;
    ((a >> 32) + (((b << 1) ^ 3) as u64)) as u8
}
'@
Test-Program poly @'
struct Cell<T> { value: T }
fn unwrap<T>(cell: Cell<T>) -> T { cell.value }
fn id<T>(v: T) -> T { unwrap(Cell { value: v }) }
fn main() -> u8 {
    let n: u32 = id(40u32);
    let add: u8 = id(2u8);
    (n as u8) + add
}
'@
Test-Program enum @'
enum V { A, B(u8), C }
fn test(x: V) -> u8 { match x { V::A => 0, V::B(n) => n, V::C => 2 } }
fn main() -> u8 { test(V::B(42)) }
'@
Test-Program slice @'
fn get(arr: &[u8]) -> u8 { arr[arr.len() - 1] }
fn main() -> u8 { let a: [u8;2]=[1,42]; get(&a) }
'@
Test-Program bounds @'
fn get(arr: &[u8]) -> u8 { arr[2] }
fn main() -> u8 { let a: [u8;2]=[1,42]; get(&a) }
'@ 'LLVM runtime fault.'
Test-Program mem @'
fn main() -> u8 {
    let mut a = [0u8; 8];
    let mut b = [0u8; 8];
    unsafe {
        core::ptr::fill_bytes(&raw mut a[0], 40, 8);
        a[1] = 2;
        core::ptr::copy_bytes(&raw mut a[1], &raw const a[0], 7);
        core::ptr::copy_nonoverlapping(&raw mut b[0], &raw const a[0], 8);
    }
    b[1] + b[2]
}
'@
foreach ($case in @(
    @('overflow','let x: u16 = 65535; (x + 1) as u8'),
    @('signedOverflow','let x: i32 = 2147483647; (x + 1) as u8'),
    @('division','let x: u32 = 0; (42 / x) as u8'),
    @('shift','let n: u8 = 8; 1 << n'),
    @('narrow','let x: u16 = 256; x as u8'),
    @('negative','let x: i16 = -1; x as u8'),
    @('bounds','let a: [u8; 2] = [1, 2]; let i: usize = 2; a[i]')
)) {
    Test-Program $case[0] "fn main() -> u8 { $($case[1]) }" 'LLVM runtime fault.'
}
Test-Program unsupported 'fn main() -> u8 { let x: u128 = 42; x as u8 }' 'LLVM emission failed*'
Test-Program invalid 'fn main() -> u8 { true }' 'Reference front end rejected*'
