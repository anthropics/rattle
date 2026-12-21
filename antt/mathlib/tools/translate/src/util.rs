// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

//! What all passes share: hash maps, failures, limits and threads.
//! A declaration that cannot be translated unwinds with a Fail, and so does one that runs out of stack or time.
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

/// One multiplication for each word. It has no random state, so a map is walked in the same order in each run.
#[derive(Default, Clone, Copy)]
pub struct FixedHasher(u64);
macro_rules! widened { ($($write:ident($int:ty)),*) => { $(#[inline] fn $write(&mut self, x: $int) { self.write_u64(x as u64) })* } }
impl Hasher for FixedHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut words = bytes.chunks_exact(8);
        for w in &mut words { self.write_u64(u64::from_le_bytes(w.try_into().unwrap())) }
        let rest = words.remainder();
        if !rest.is_empty() { self.write_u64(rest.iter().fold(1, |w, &b| w << 8 | b as u64)) }
    }
    widened!(write_u8(u8), write_u16(u16), write_u32(u32), write_usize(usize));
    #[inline] fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(23) ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15) }
    /// HashMap reads the low bits and the top seven, and only the high bits of a product are well mixed.
    #[inline] fn finish(&self) -> u64 { self.0 ^ self.0 >> 32 }
}
pub type Map<K, T> = HashMap<K, T, BuildHasherDefault<FixedHasher>>;
pub type Set<K> = HashSet<K, BuildHasherDefault<FixedHasher>>;

/// Why a declaration is given up. Callers match on kind, and both fields go to fail.tsv.
#[derive(Clone, Debug)]
pub struct Fail { pub kind: &'static str, pub msg: String }
#[macro_export]
macro_rules! fail {
    ($kind:expr, $($arg:tt)*) => { std::panic::panic_any($crate::util::Fail { kind: $kind, msg: format!($($arg)*) }) };
}
/// Runs f, and turns a failure or a panic into an Err.
pub fn attempt<T>(f: impl FnOnce() -> T) -> Result<T, Fail> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|p| {
        if let Some(f) = p.downcast_ref::<Fail>() { f.clone() }
        else if let Some(s) = p.downcast_ref::<String>() { Fail { kind: "panic", msg: s.clone() } }
        else if let Some(s) = p.downcast_ref::<&str>() { Fail { kind: "panic", msg: s.to_string() } }
        else { Fail { kind: "panic", msg: "a panic with no message".into() } }
    })
}
thread_local! {
    static STACK_FLOOR: Cell<usize> = const { Cell::new(0) };
    static CALLS: Cell<u32> = const { Cell::new(0) };
    static DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
