#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [switch]$Smoke)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/llvm tests $([guid]::NewGuid())").FullName
function Test-Program([string]$Name, [string]$Source, [string]$Reject, [switch]$Runtime) {
    $file = "$win/examples/$Name.rt"
    if ($Source) {
        $file = "$root/$Name.rt"
        [IO.File]::WriteAllText($file, $Source)
    }
    $dir = "$root/$Name"
    try {
        $built = & "$win/Stage0.ps1" -Backend LLVM -Runtime:$Runtime -Source $file -Run -Directory $dir -Checker $Checker -MemoryGiB 4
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
Test-Program wideIntegers @'
static LARGE: u128 = 0x8000000000000000_000000000000002a;
fn check(value: u128) -> u8 {
    match value {
        0x8000000000000000_000000000000002a => (value - (1u128 << 127)) as u8,
        _ => 1,
    }
}
fn main() -> u8 {
    let signed = -0x10000000000000000i128;
    if signed / 2 != -0x8000000000000000i128 { return 2; }
    if (u64::MAX as u128) + 1 != 0x10000000000000000u128 { return 3; }
    check(LARGE)
}
'@
Test-Program atomicWords -Runtime -Source @'
use std::intrinsics::{atomic_load_seq_cst as load, atomic_store_seq_cst as store, compare_exchange_seq_cst as compare};

fn main() -> u8 {
    let mut wide = 0u64;
    let mut small = 0i16;
    let mut byte = 0u8;
    unsafe {
        let p = &raw mut wide;
        store(p, u64::MAX);
        if compare(p, 0, 3) != u64::MAX || load(p) != u64::MAX { return 1; }
        if compare(p, u64::MAX, 4294967297) != u64::MAX || load(p) != 4294967297 { return 2; }
        store(&raw mut small, -123);
        if compare(&raw mut small, -123, 7) != -123 || load(&raw const small) != 7 { return 3; }
        store(&raw mut byte, 42);
        load(&raw const byte)
    }
}
'@
Test-Program checkedSlices @'
fn main() -> u8 {
    let bytes: &[u8] = b"abcba";
    if let Some(_) = bytes.get(4..2) { return 1; }
    if let Some(_) = bytes.get(..6) { return 2; }
    if let Some(_) = bytes.get(usize::MAX..) { return 3; }
    let Some(mid) = bytes.get(1..4) else { return 4; };
    let expected: &[u8] = b"bcb";
    if mid != expected { return 5; }
    let Some(end) = bytes.get(5..) else { return 6; };
    if !end.is_empty() { return 7; }
    let Some(rest) = bytes.strip_prefix(b"") else { return 8; };
    if rest != bytes { return 9; }
    let mut iter = bytes.iter();
    let Some(first) = iter.position(|b| *b == b'b') else { return 10; };
    let Some(second) = iter.position(|b| *b == b'b') else { return 11; };
    if first != 1 || second != 1 { return 12; }
    if let Some(_) = iter.position(|b| *b == b'b') { return 13; }
    if let Some(_) = iter.position(|_| true) { return 14; }
    if let Some(_) = usize::MAX.checked_add(1) { return 15; }
    let Some(max) = (usize::MAX - 1).checked_add(1) else { return 16; };
    if max != usize::MAX { return 17; }
    if u64::from_le_bytes([1, 2, 3, 4, 5, 6, 7, 255]) != 0xff07060504030201 { return 18; }
    42
}
'@
Test-Program functionPointers -Runtime -Source @'
fn twice(n: u8) -> u8 { n * 2 }
fn apply(f: fn(u8) -> u8, value: u8) -> u8 { f(value) }
fn identity<T>(v: T) -> T { v }
fn plus(n: u8) -> Option<u8> { Some(n + 1) }
fn main() -> u8 {
    if apply(twice, 21) != 42 || apply(identity::<u8>, 42) != 42 { return 1; }
    Some(41u8).and_then(plus).unwrap_or(0)
}
'@
# No value of it exists, but it is a part of other types.
Test-Program emptyEnum @"
enum Never {}
enum Answer<T> { Known(u8), Other(T) }
fn value_of(it: Answer<Never>) -> u8 { match it { Answer::Known(value) => value, Answer::Other(_) => 1 } }
fn main() -> u8 { value_of(Answer::Known(42)) }
"@
# A closure that is called twice needs the built-in FnOnce for its last call.
Test-Program closureOnce -Runtime -Source @"
fn once<F: FnOnce(u8) -> u8 + Drop>(f: F) -> u8 { f(2) }
fn main() -> u8 {
    let sum = 38u8;
    let f = |it: u8| sum + it;
    let first = f(0);
    once(f) + first - 36
}
"@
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
Test-Program lookup @'
static VALUES: [(u8, u16); 2] = [(1, 2), (3, 37)];
static ADD: [u8; 3] = [2; 3];
fn lookup(i: usize) -> ((u8, u16), u8) { (VALUES[i], ADD[i]) }
fn main() -> u8 {
    let ((x, y), z) = lookup(1);
    x + (y as u8) + z
}
'@
Test-Program staticSlice @'
static P: &'static [u8] = &A;
static A: [u8; 3] = [3, 42, 0];
fn main() -> u8 { P[1] }
'@
# Verify that a concrete destructor runs on scope exit and can change memory.
Test-Program destructor @'
struct Guard { p: *mut u8 }
impl core::Drop for Guard {
    fn drop(&mut self) { unsafe { *self.p = 42; } }
}
fn main() -> u8 {
    let mut result = 0u8;
    { let _guard = Guard { p: &raw mut result }; }
    result
}
'@
Test-Program split @'
fn pick(a: &[u16]) -> u8 {
    let (front, tail) = a.split_at(a.len().min(2));
    (front[1] + tail[0]) as u8
}
fn main() -> u8 { pick(&[1u16, 40, 2]) }
'@
Test-Program pastEnd @'
fn bad(a: &[u8]) -> u8 { a.split_at(3).0[0] }
fn main() -> u8 { bad(&[42u8, 41]) }
'@ 'LLVM runtime fault.'
Test-Program closure @'
#[derive(Drop)]
struct Data { n: u8 }
fn main() -> u8 {
    let n: u8 = 42;
    let mut slot = None;
    let _ = slot.get_or_insert_with(|| { Data { n } });
    slot.get_or_insert_with(|| { Data { n: 1 } }).n
}
'@
Test-Program vector -Runtime -Source @'
fn main() -> u8 {
    let mut v: Vec<u16> = vec![40; 4];
    v[1] = 42;
    let (a, b) = v.as_mut_slice().split_at_mut(2);
    b.copy_from_slice(a);
    v.as_mut_slice().split_at_mut(2).0.fill(0);
    let mut empty = vec![0u8; 0];
    empty.as_mut_slice().copy_from_slice(&[]);
    (v[0] + v[3]) as u8
}
'@
Test-Program vecBounds -Runtime -Source 'fn main() -> u8 { let a = vec![42u8; 1]; a[1] }' -Reject 'LLVM runtime fault.'
Test-Program badCopy @'
fn main() -> u8 {
    let mut data = [1u8, 2];
    let slice: &mut [u8] = &mut data;
    slice.copy_from_slice(&[42u8]);
    data[0]
}
'@ 'LLVM runtime fault.'
Test-Program badSplit @'
fn main() -> u8 {
    let mut data = [42u8, 1];
    let slice: &mut [u8] = &mut data;
    slice.split_at_mut(3).0[0]
}
'@ 'LLVM runtime fault.'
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
Test-Program ranges @'
fn main() -> u8 {
    let mut a = [0u8; 6];
    a[1..5].copy_from_slice(&0x01022a04u32.to_be_bytes());
    if &a[1..3] != &[1u8, 2].as_slice()[..2] { return 1; }
    a[3..][0]
}
'@
Test-Program growth @'
fn main() -> u8 {
    let mut v: Vec<u8> = Vec::new();
    v.push(2);
    v.extend_from_slice(&[40,0]);
    v.truncate(2);
    v[1]+v[0]
}
'@ -Runtime
Test-Program zeroed -Runtime -Source @'
fn zeros<T: std::vec::Zeroable + Copy>(count: usize) -> Vec<T> {
    let mut v = Vec::new();
    v.extend_zeroed(count);
    v
}
fn main() -> u8 {
    let mut v: Vec<u16> = zeros(3);
    v[0] = 42;
    v[1] = 99;
    v.truncate(1);
    v.extend_zeroed(2);
    if v[1] != 0 || v[2] != 0 { return 1; }
    v.extend_zeroed(4);
    if v.len() != 7 || v[6] != 0 { return 2; }
    if 0u16.leading_zeros() != 16 || 8u16.leading_zeros() != 12 { return 3; }
    if 0u32.trailing_zeros() != 32 || 8u32.trailing_zeros() != 3 { return 4; }
    v[0] as u8
}
'@
# An unused direction can have a declaration with no implementation.
# A call from any reachable function still rejects the entire build.
Test-Program unusedImport @'
unsafe extern "Rattle" { safe fn missing() -> u8; }
fn other() -> u8 { missing() }
fn main() -> u8 { 42 }
'@
Test-Program usedImport @'
unsafe extern "Rattle" { safe fn missing() -> u8; }
fn other() -> u8 { missing() }
fn main() -> u8 { other() }
'@ 'LLVM emission failed*'
Test-Program planner @'
#[derive(Drop)]
struct Header<'a> { lengths: &'a [u8], cost: u32 }
fn cost(header: Option<Header>) -> u32 {
    header.map_or(2, |h| h.cost)
}
fn main() -> u8 {
    if 65535u16.wrapping_add(1) != 0 { return 1; }
    if usize::MAX.saturating_add(1) != usize::MAX { return 2; }
    if 10usize.saturating_add(5) != 15 { return 3; }
    if 1u32.saturating_sub(2) != 0 || 7u32.saturating_sub(2) != 5 { return 4; }
    if 0u64.abs_diff(u64::MAX) != u64::MAX { return 5; }
    let bytes = 0x0807060504030201u64.to_le_bytes();
    if bytes[0] != 1 || bytes[7] != 8 { return 6; }
    let h = Header { lengths: &bytes, cost: 40 };
    (cost(Some(h)) + cost(None)) as u8
}
'@
Test-Program numeric @'
fn main() -> u8 {
    if 0usize.leading_zeros() != 64 || 1usize.leading_zeros() != 63 { return 1; }
    if 0xffff_ffffu32.wrapping_add(43) != 42 { return 2; }
    let low: i32 = -16777216;
    if (low as f32).to_bits() != 0xcb800000 { return 3; }
    if (16777216i32 as f32).to_bits() != 0x4b800000 { return 4; }
    42
}
'@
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
    @('rangePastEnd','let a = [0u8; 2]; let s = &a[..3]; s[0]'),
    @('backwards','let a = [0u8; 2]; let s = &a[2..1]; s.len() as u8'),
    @('floatHigh','let n = 33554432i32; let _ = (n as f32).to_bits(); 0'),
    @('floatLow','let n: i32 = -16777217; let _ = (n as f32).to_bits(); 0'),
    @('overflow','let x: u16 = 65535; (x + 1) as u8'),
    @('signedOverflow','let x: i32 = 2147483647; (x + 1) as u8'),
    @('division','let x: u32 = 0; (42 / x) as u8'),
    @('shift','let n: u8 = 8; 1 << n'),
    @('narrow','let x: u16 = 256; x as u8'),
    @('negative','let x: i16 = -1; x as u8'),
    @('wideSign','let x = 1u128 << 127; let _ = x as i128; 42'),
    @('wideNarrow','let x = 1u128 << 64; x as u8'),
    @('bounds','let a: [u8; 2] = [1, 2]; let i: usize = 2; a[i]')
)) {
    Test-Program $case[0] "fn main() -> u8 { $($case[1]) }" 'LLVM runtime fault.'
}
Test-Program unsupported 'fn main() -> u8 { let x: f64 = 42.0; 42 }' 'LLVM emission failed*'
Test-Program invalid 'fn main() -> u8 { true }' 'Reference front end rejected*'
