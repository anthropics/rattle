// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the crate's lists grow and number their entries: what the allocator refuses ends the task.

/// A table this large (bytes of rows) grows [`BIG_TABLE_GROWTH`]-fold rather than twofold.
pub(crate) const BIG_TABLE_BYTES: usize = 16 << 20;
/// How many times its size a big table grows to at once (see [`BIG_TABLE_BYTES`]).
pub(crate) const BIG_TABLE_GROWTH: usize = 8;

/// Grow `v` so that it holds at least `needed` elements:
/// twofold while small, [`BIG_TABLE_GROWTH`]-fold once its capacity
/// occupies [`BIG_TABLE_BYTES`], never past `u32::MAX` elements (every user indexes by `u32`),
/// and by plain doubling where the larger reservation cannot be had (a `ulimit -v`, a kernel
/// that refuses to overcommit) — the reservation is an optimization, not a need. When the allocator refuses even the doubling, the
/// task ends with [`super::Resource::Memory`] — a located refusal — instead of the allocator
/// aborting the process.
#[cold]
#[inline(never)]
pub(crate) fn grow_vec<T>(v: &mut Vec<T>, needed: usize) {
    let cap = v.capacity();
    let row = std::mem::size_of::<T>().max(1);
    let big = cap.saturating_mul(row) >= BIG_TABLE_BYTES;
    let target = if big {
        cap.saturating_mul(BIG_TABLE_GROWTH)
    } else {
        cap.saturating_mul(2)
    };
    let target = target.max(needed).max(4).min(u32::MAX as usize);
    assert!(needed <= target, "a table reached its u32 row capacity");
    if big && v.try_reserve_exact(target - v.len()).is_ok() {
        return;
    }
    let fallback = cap
        .saturating_mul(2)
        .max(needed)
        .max(4)
        .min(u32::MAX as usize);
    if v.try_reserve_exact(fallback - v.len()).is_ok() {
        return;
    }
    // the allocator refused even doubling: the process is at an address-space or memory limit.
    // Refuse, rather than creep on by exact-need reallocations, which would copy the whole table
    // per push (quadratic) only to fail a little later
    refuse_growth(cap.saturating_mul(row));
}

/// End the task with the located [`super::Resource::Memory`] refusal instead of letting the
/// allocator abort the process. `held` is the bytes the refused structure had room for (for a
/// vector refused at creation, what it asked for; for a hash table an estimate: the entries it
/// could hold times an entry's size, its control bytes not counted).
#[cold]
#[inline(never)]
pub(crate) fn refuse_growth(held: usize) -> ! {
    super::raise_loudly(super::Resource::Memory, held as u64, 0)
}

/// `Vec::push` under [`grow_vec`]'s policy (eightfold once large): for a task's scratch term
/// tables. A growth the allocator refuses ends the task.
#[inline]
pub(crate) fn push_growing<T>(v: &mut Vec<T>, x: T) {
    if v.len() == v.capacity() {
        grow_vec(v, v.len() + 1);
    }
    v.push(x);
}

/// `Vec::reserve(additional)`, or the task's refusal where the allocator has no room.
#[cold]
pub(crate) fn reserve_more<T>(v: &mut Vec<T>, additional: usize) {
    if v.try_reserve(additional).is_err() {
        refuse_growth(v.capacity().saturating_mul(std::mem::size_of::<T>()));
    }
}

/// A vector with room for `cap` elements, or the task's refusal where the allocator has none.
pub(crate) fn vec_with_room<T>(cap: usize) -> Vec<T> {
    let mut v = Vec::new();
