// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

//! Hashing, and failures: a declaration that cannot be translated unwinds with a Fail.
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// One multiplication for each word, and no random state.
#[derive(Default, Clone, Copy)]
pub struct Quick(u64);
macro_rules! widened { ($($write:ident($int:ty)),*) => { $(#[inline] fn $write(&mut self, x: $int) { self.write_u64(x as u64) })* } }
impl Hasher for Quick {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut words = bytes.chunks_exact(8);
        for w in &mut words { self.write_u64(u64::from_le_bytes(w.try_into().unwrap())) }
        let rest = words.remainder();
        if !rest.is_empty() { self.write_u64(rest.iter().fold(1, |w, &b| w << 8 | b as u64)) }
    }
    widened!(write_u8(u8), write_u16(u16), write_u32(u32), write_usize(usize));
    #[inline] fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(23) ^ x).wrapping_mul(0xd6e8_feb8_6659_fd93) }
    /// The table reads the low bits and the top seven, and the product's high bits are the well mixed ones.
    #[inline] fn finish(&self) -> u64 { self.0 ^ self.0 >> 32 }
}
pub type Map<K, T> = HashMap<K, T, BuildHasherDefault<Quick>>;
pub type Set<K> = HashSet<K, BuildHasherDefault<Quick>>;

/// TR_LOG=a,b: what is to be logged (arith, clauses, dec, fail, fold, paths, rule, seal).
pub fn logs(what: &str) -> bool { static ON: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| std::env::var("TR_LOG").unwrap_or_default()); !ON.is_empty() && ON.split(',').any(|x| x == what) }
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
        else { Fail { kind: "panic", msg: "?".into() } }
    })
}
thread_local! { static FLOOR: std::cell::Cell<usize> = const { std::cell::Cell::new(0) } }
/// Fails where the thread's stack is nearly full.
#[inline]
pub fn deep() {
    let x = 0u8;
    if (&x as *const u8 as usize) < FLOOR.get() { too_deep() }
    let n = CALLS.get().wrapping_add(1);
