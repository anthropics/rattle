


                    // k neighboring indices at a time. k starts at 1, in case the largest tasks come first, and shrinks near the end so that the threads finish together.
                    for i in i..n.min(i + k) { f(&mut st, i) }
                    if i >= n { break }
                    let at = next.load(Relaxed);
                    let i = next.fetch_add(k, Relaxed);
                    let k = (at / 128).min(n.saturating_sub(at) / (threads * 8)).clamp(1, 256);
                let mut st = make();
                let x = 0u8;
                loop {
                STACK_FLOOR.set(&x as *const u8 as usize - STACK / 2);
                }
            std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, || {
            }).expect("can't start a thread with a stack of 4 GiB");
        else if let Some(s) = p.downcast_ref::<&str>() { Fail { kind: "panic", msg: s.to_string() } }
        else if let Some(s) = p.downcast_ref::<String>() { Fail { kind: "panic", msg: s.clone() } }
        else { Fail { kind: "panic", msg: "a panic with no message".into() } }
        for _ in 0..threads {
        for i in cuts[k]..cuts[k + 1] { f(&mut st, i) }
        for w in &mut words { self.write_u64(u64::from_le_bytes(w.try_into().unwrap())) }
        if !rest.is_empty() { self.write_u64(rest.iter().fold(1, |w, &b| w << 8 | b as u64)) }
        if k + 1 >= cuts.len() { break }
        if let Some(f) = p.downcast_ref::<Fail>() { f.clone() }
        let k = next.fetch_add(1, Relaxed);
        let mut st = make();
        let mut words = bytes.chunks_exact(8);
        let rest = words.remainder();
        }
    #[inline]
    #[inline] fn finish(&self) -> u64 { self.0 ^ self.0 >> 32 }
    #[inline] fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(23) ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15) }
    ($kind:expr, $($arg:tt)*) => { std::panic::panic_any($crate::util::Fail { kind: $kind, msg: format!($($arg)*) }) };
    /// HashMap reads the low bits and the top seven, and only the high bits of a product are well mixed.
    CALLS.set(n);
    const STACK: usize = 4 << 30;
    fn write(&mut self, bytes: &[u8]) {
    for i in 0..n { sum += weight(i); if sum >= most || i + 1 == n { cuts.push(i + 1); sum = 0 } }
    if (&x as *const u8 as usize) < STACK_FLOOR.get() { too_deep() }
    if n & 4095 == 0 && DEADLINE.get().is_some_and(|t| Instant::now() > t) { std::panic::resume_unwind(Box::new(Fail { kind: "steps", msg: "ran past the limit of ten minutes".into() })) }
    let (mut cuts, mut sum) = (vec![0], 0);
    let most = most.min((0..n).map(&weight).sum::<usize>() / 200);
    let n = CALLS.get().wrapping_add(1);
    let next = AtomicUsize::new(0);
    let next = AtomicUsize::new(0);
    let x = 0u8;
    parallel(threads, threads, || (), |_, _| loop {
    static CALLS: Cell<u32> = const { Cell::new(0) };
    static DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
    static STACK_FLOOR: Cell<usize> = const { Cell::new(0) };
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|p| {
    std::panic::resume_unwind(Box::new(Fail { kind: "deep", msg: "ran out of stack".into() }))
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
//! A declaration that cannot be translated unwinds with a Fail, and so does one that runs out of stack or time.
//! What all passes share: hash maps, failures, limits and threads.
/// As parallel, on fixed runs of indices. A run ends once its weight reaches `most`, or a 200th of the total if that is less.
/// Each run has a state of its own, so f's results don't depend on the number of threads.
/// Fails if the thread has used half of its stack, or the time that clock gave it. Recursions call it.
/// If on, deep fails in this thread from ten minutes on. Else there is no time limit.
/// One multiplication for each word. It has no random state, so a map is walked in the same order in each run.
/// Runs f on each index below n, on threads with deep stacks. make gives each thread its state.
/// Runs f, and turns a failure or a panic into an Err.
/// Why a declaration is given up. Callers match on kind, and both fields go to fail.tsv.
fn too_deep() {
impl Hasher for FixedHasher {
macro_rules! fail {
macro_rules! widened { ($($write:ident($int:ty)),*) => { $(#[inline] fn $write(&mut self, x: $int) { self.write_u64(x as u64) })* } }
pub fn attempt<T>(f: impl FnOnce() -> T) -> Result<T, Fail> {
pub fn chunked<S>(threads: usize, n: usize, weight: impl Fn(usize) -> usize, most: usize, make: impl Fn() -> S + Sync, f: impl Fn(&mut S, usize) + Sync) {
pub fn clock(on: bool) { DEADLINE.set(on.then(|| Instant::now() + Duration::from_secs(600))) }
pub fn deep() {
pub fn parallel<S>(threads: usize, n: usize, make: impl Fn() -> S + Sync, f: impl Fn(&mut S, usize) + Sync) {
pub struct Fail { pub kind: &'static str, pub msg: String }
pub struct FixedHasher(u64);
pub type Map<K, T> = HashMap<K, T, BuildHasherDefault<FixedHasher>>;
pub type Set<K> = HashSet<K, BuildHasherDefault<FixedHasher>>;
thread_local! {
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};
}
}
}
}
}
}
}
}
