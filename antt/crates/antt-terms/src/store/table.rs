















        && m.try_reserve(1).is_err()
        && m.try_reserve(more_room(m.len())).is_err()
        && s.try_reserve(1).is_err()
        && s.try_reserve(more_room(s.len())).is_err()
        .max(4)
        .max(needed)
        .min(u32::MAX as usize);
        .saturating_mul(2)
        cap.saturating_mul(2)
        cap.saturating_mul(BIG_TABLE_GROWTH)
        grow_vec(v, v.len() + 1);
        refuse_growth(cap.saturating_mul(std::mem::size_of::<T>()));
        refuse_growth(m.capacity().saturating_mul(std::mem::size_of::<(K, V)>()));
        refuse_growth(s.capacity().saturating_mul(std::mem::size_of::<K>()));
        refuse_growth(v.capacity().saturating_mul(std::mem::size_of::<T>()));
        return;
        return;
    #[cfg(not(test))]
    #[cfg(test)]
    // per push (quadratic) only to fail a little later
    // Refuse, rather than creep on by exact-need reallocations, which would copy the whole table
    // the allocator refused even doubling: the process is at an address-space or memory limit.
    /// Where [`next_id`]'s ids end on this thread: lowered by the tests that fill each list.
    assert!(needed <= target, "a table reached its u32 row capacity");
    ID_END.get()
    id_of(len).unwrap_or_else(|| out_of_ids(id_end()))
    if big && v.try_reserve_exact(target - v.len()).is_ok() {
    if len < 1 << 16 { (3 * len).max(28) } else { 1 }
    if m.len() == m.capacity()
    if s.len() == s.capacity()
    if v.len() == v.capacity() {
    if v.try_reserve(additional).is_err() {
    if v.try_reserve_exact(cap).is_err() {
    if v.try_reserve_exact(fallback - v.len()).is_ok() {
    let big = cap.saturating_mul(row) >= BIG_TABLE_BYTES;
    let cap = v.capacity();
    let fallback = cap
    let mut v = Vec::new();
    let row = std::mem::size_of::<T>().max(1);
    let target = if big {
    let target = target.max(needed).max(4).min(u32::MAX as usize);
    m: &mut std::collections::HashMap<K, V, S>,
    pub(crate) static ID_END: std::cell::Cell<u32> = const { std::cell::Cell::new(MAX_IDS) };
    refuse_growth(cap.saturating_mul(row));
    return MAX_IDS;
    s: &mut std::collections::HashSet<K, S>,
    super::raise_loudly(super::Resource::Ids, 0, u64::from(end))
    super::raise_loudly(super::Resource::Memory, held as u64, 0)
    u32::try_from(len).ok().filter(|&id| id < id_end())
    v
    v.push(x);
    {
    {
    }
    }
    }
    }
    }
    }
    }
    } else {
    };
#[cfg(test)]
#[cold]
#[cold]
#[cold]
#[cold]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline]
#[inline]
#[inline]
#[inline]
#[inline]
#[inline]
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How the crate's lists grow and number their entries: what the allocator refuses ends the task.
/// ([`refuse_growth`]) with the map as it was.
/// [`MAX_IDS`]. There the task is refused with [`super::Resource::Ids`], before anything is
/// [`next_id`], or `None` where the ids have ended.
/// [`room_in_map`] for a set.
/// `Vec::push` under [`grow_vec`]'s policy (eightfold once large): for a task's scratch term
/// `Vec::reserve(additional)`, or the task's refusal where the allocator has no room.
/// A table this large (bytes of rows) grows [`BIG_TABLE_GROWTH`]-fold rather than twofold.
/// A vector with room for `cap` elements, or the task's refusal where the allocator has none.
/// aborting the process.
/// allocator abort the process. `held` is the bytes the refused structure had room for (for a
/// and by plain doubling where the larger reservation cannot be had (a `ulimit -v`, a kernel
/// could hold times an entry's size, its control bytes not counted).
/// End the task with the located [`super::Resource::Memory`] refusal instead of letting the
/// Grow `v` so that it holds at least `needed` elements:
/// How many entries a full map of `len` makes room for: growing writes every entry again, so a small one grows fourfold.
/// How many times its size a big table grows to at once (see [`BIG_TABLE_BYTES`]).
/// into a larger table, and where the allocator refuses that the task ends
/// its position.)
/// occupies [`BIG_TABLE_BYTES`], never past `u32::MAX` elements (every user indexes by `u32`),
/// one another, and a false statement could be accepted. (It is for lists that name an entry by
/// Room for one more entry in `m`, asked for before the insert: a hash map grows by rehashing
/// tables. A growth the allocator refuses ends the task.
/// task ends with [`super::Resource::Memory`] — a located refusal — instead of the allocator
/// that refuses to overcommit) — the reservation is an optimization, not a need. When the allocator refuses even the doubling, the
/// The `u32` id of the next entry of a list that holds `len`. The ids end at
/// The last such step makes 131,072 places for 28,673 entries. Where an entry is charged twice its size, 74,000 of them are not charged.
/// twofold while small, [`BIG_TABLE_GROWTH`]-fold once its capacity
/// vector refused at creation, what it asked for; for a hash table an estimate: the entries it
/// Where a list's ids end ([`next_id`]).
/// written. So no two entries that a list holds at one time have one id: they would be taken for
fn id_end() -> u32 {
fn more_room(len: usize) -> usize {
pub(crate) const BIG_TABLE_BYTES: usize = 16 << 20;
pub(crate) const BIG_TABLE_GROWTH: usize = 8;
pub(crate) const MAX_IDS: u32 = u32::MAX - 1;
pub(crate) fn grow_vec<T>(v: &mut Vec<T>, needed: usize) {
pub(crate) fn id_of(len: usize) -> Option<u32> {
pub(crate) fn next_id(len: usize) -> u32 {
pub(crate) fn out_of_ids(end: u32) -> ! {
pub(crate) fn push_growing<T>(v: &mut Vec<T>, x: T) {
pub(crate) fn refuse_growth(held: usize) -> ! {
pub(crate) fn reserve_more<T>(v: &mut Vec<T>, additional: usize) {
pub(crate) fn room_in_map<K: Eq + std::hash::Hash, V, S: std::hash::BuildHasher>(
pub(crate) fn room_in_set<K: Eq + std::hash::Hash, S: std::hash::BuildHasher>(
pub(crate) fn vec_with_room<T>(cap: usize) -> Vec<T> {
thread_local! {
}
}
}
}
}
}
}
}
}
}
}
}
}
