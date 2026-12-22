


                    // runs of neighbors, which share what they import; short at the start (the largest may come first) and at the end
                    for i in i..n.min(i + k) { if let Err(x) = attempt(|| f(&mut st, i)) { panic!("a failure that nothing caught: {} {}", x.kind, x.msg) } }
                    if i >= n { break }
                    let at = next.load(std::sync::atomic::Ordering::Relaxed);
                    let i = next.fetch_add(k, std::sync::atomic::Ordering::Relaxed);
                    let k = (at / 128).min(n.saturating_sub(at) / (threads * 8)).clamp(1, 256);
                FLOOR.set(&x as *const u8 as usize - std::env::var("TR_STACK_MB").ok().and_then(|s| s.parse().ok()).unwrap_or(2048usize) * (1 << 20));
                let mut st = make();
                let x = 0u8;
                loop {
                }
            std::thread::Builder::new().stack_size(4 << 30).spawn_scoped(s, || {
            }).unwrap();
        else if let Some(s) = p.downcast_ref::<&str>() { Fail { kind: "panic", msg: s.to_string() } }
        else if let Some(s) = p.downcast_ref::<String>() { Fail { kind: "panic", msg: s.clone() } }
        else { Fail { kind: "panic", msg: "?".into() } }
        for _ in 0..threads {
        for i in cuts[k]..cuts[k + 1] { f(&mut st, i) }
        for w in &mut words { self.write_u64(u64::from_le_bytes(w.try_into().unwrap())) }
        if !rest.is_empty() { self.write_u64(rest.iter().fold(1, |w, &b| w << 8 | b as u64)) }
        if k + 1 >= cuts.len() { break }
        if let Some(f) = p.downcast_ref::<Fail>() { f.clone() }
        let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut st = make();
        let mut words = bytes.chunks_exact(8);
        let rest = words.remainder();
        }
    #[inline]
    #[inline] fn finish(&self) -> u64 { self.0 ^ self.0 >> 32 }
    #[inline] fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(23) ^ x).wrapping_mul(0xd6e8_feb8_6659_fd93) }
    ($kind:expr, $($arg:tt)*) => { std::panic::panic_any($crate::util::Fail { kind: $kind, msg: format!($($arg)*) }) };
    /// The table reads the low bits and the top seven, and the product's high bits are the well mixed ones.
    CALLS.set(n);
    END.set(on.then(|| std::time::Instant::now() + std::time::Duration::from_secs(*SECS)))
    fn write(&mut self, bytes: &[u8]) {
    for i in 0..n { sum += weight(i); if sum >= most || i + 1 == n { cuts.push(i + 1); sum = 0 } }
    if (&x as *const u8 as usize) < FLOOR.get() { too_deep() }
    if n & 4095 == 0 && END.get().is_some_and(|t| std::time::Instant::now() > t) { std::panic::resume_unwind(Box::new(Fail { kind: "steps", msg: "out of time".into() })) }
    let (mut cuts, mut sum) = (vec![0], 0);
    let most = most.min((0..n).map(&weight).sum::<usize>() / 200);
    let n = CALLS.get().wrapping_add(1);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let x = 0u8;
    parallel(threads, threads, || (), |_, _| loop {
    static CALLS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    static END: std::cell::Cell<Option<std::time::Instant>> = const { std::cell::Cell::new(None) };
    static SECS: std::sync::LazyLock<u64> = std::sync::LazyLock::new(|| std::env::var("TR_SECS").ok().and_then(|s| s.parse().ok()).unwrap_or(600));
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|p| {
    std::panic::resume_unwind(Box::new(Fail { kind: "deep", msg: String::new() }))
    std::thread::scope(|s| {
    widened!(write_u8(u8), write_u16(u16), write_u32(u32), write_usize(usize));
    }
    })
    })
    })
#[cold]
#[derive(Clone, Debug)]
#[derive(Default, Clone, Copy)]
#[inline]
#[macro_export]
// Copyright 2026 Anthropic PBC
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.
// SPDX-License-Identifier: Apache-2.0
//! Hashing, and failures: a declaration that cannot be translated unwinds with a Fail.
/// As parallel, on fixed runs of indices, each about 'most' in weight and with a state of its own: f's results don't depend on the number of threads.
/// Fails where the thread's stack is nearly full.
/// From now on this thread has TR_SECS seconds (600), or no limit.
/// One multiplication for each word, and no random state.
/// Runs f on each index on so many threads with deep stacks; state is made once for each thread.
/// Runs f, and turns a failure or a panic into an Err.
/// TR_LOG=a,b: what is to be logged (arith, clauses, dec, fail, fold, paths, rule, seal).
fn too_deep() {
impl Hasher for Quick {
macro_rules! fail {
macro_rules! widened { ($($write:ident($int:ty)),*) => { $(#[inline] fn $write(&mut self, x: $int) { self.write_u64(x as u64) })* } }
pub fn attempt<T>(f: impl FnOnce() -> T) -> Result<T, Fail> {
pub fn chunked<S>(threads: usize, n: usize, weight: impl Fn(usize) -> usize, most: usize, make: impl Fn() -> S + Sync, f: impl Fn(&mut S, usize) + Sync) {
pub fn clock(on: bool) {
pub fn clock_for(secs: u64) { END.set(Some(std::time::Instant::now() + std::time::Duration::from_secs(secs))) }
pub fn deep() {
pub fn logs(what: &str) -> bool { static ON: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| std::env::var("TR_LOG").unwrap_or_default()); !ON.is_empty() && ON.split(',').any(|x| x == what) }
pub fn parallel<S>(threads: usize, n: usize, make: impl Fn() -> S + Sync, f: impl Fn(&mut S, usize) + Sync) {
pub struct Fail { pub kind: &'static str, pub msg: String }
pub struct Quick(u64);
pub type Map<K, T> = HashMap<K, T, BuildHasherDefault<Quick>>;
pub type Set<K> = HashSet<K, BuildHasherDefault<Quick>>;
thread_local! {
thread_local! { static FLOOR: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
}
}
}
}
}
}
}
}
}
