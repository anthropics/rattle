// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A fixed-capacity hash index from caller-hashed keys to `u32` ids, written by one thread (the
//! holder of its [`IndexWriter`]) and probed lock-free by any number of readers — the dedup
//! index of an interner whose entries live in an [`AppendVec`](crate::AppendVec).
//! Open addressing, linear probing, no deletion, no resizing: a slot is
//! written ONCE (Release) and read with Acquire. A slot may name an id whose table entry the
//! prober cannot see yet — the writer inserts as it interns, and publishes its table later —
//! so the prober confirms a candidate only against a table length IT acquired (antt's
//! `Terms::find_shared`): what it cannot see it treats as absent. "Full" is reported at a
//! load factor of one half, long before probing degrades. No `unsafe` here beyond
//! viewing the zeroed reservation as atomics.
//!
//! The slots lie in TIERS, each sixteen times the one before, but for the last, which has the whole
//! capacity and may be fewer times. The writer fills one to a half and goes on to the next, so the
//! pages that are written go by the entries and not by the capacity.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use crate::reserve::{Region, ReserveError};

/// Slot layout: bit 63 set = occupied; bits 62..32 = 31 bits of the key's hash (a filter:
/// most non-matching slots are rejected without reading the table); bits 31..0 = the id.
const OCCUPIED: u64 = 1 << 63;

/// The slots of the first tier. (Few under Miri, so that its small tests reach the others.)
const FIRST_TIER: usize = if cfg!(miri) { 16 } else { 1 << 14 };

/// Where each tier of an index of `cap` slots begins, and its size.
fn tiers(cap: usize) -> impl Iterator<Item = (usize, usize)> {
    let next = move |&(at, size): &(usize, usize)| {
        (size < cap).then(|| (at.saturating_add(size), size.saturating_mul(16).min(cap)))
    };
    std::iter::successors(Some((0, FIRST_TIER.min(cap))), next)
}

pub struct AtomicIndex {
    slots: *const AtomicU64,
    /// a power of two
    cap: usize,
    /// of all tiers
    all_slots: usize,
    /// How many tiers are probed: the one that is being filled and those before it. It is stored before a tier's first slot, so whoever can see an entry sees its tier.
    in_use: AtomicUsize,
    _region: Region,
}

// SAFETY: the slots are atomics, read and written only through atomic operations; the region
// is owned and unmapped on drop after every Arc is gone.
unsafe impl Sync for AtomicIndex {}
// SAFETY: as above; nothing thread-affine.
unsafe impl Send for AtomicIndex {}

/// The one inserter of an [`AtomicIndex`] (not `Clone`; antt moves it, with the table
/// writers, into the session's one driver).
pub struct IndexWriter {
    index: Arc<AtomicIndex>,
    occupied: usize,
    /// the tier that is being filled, and its entries
    tier: (usize, usize),
    in_tier: usize,
}

/// The index holds half its capacity: inserting more would lengthen probes without bound.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexFull {
    pub cap: usize,
}

impl AtomicIndex {
    /// The slots of all tiers of an index whose capacity, a power of two, is `cap`.
    pub fn slots_for(cap: usize) -> usize {
        tiers(cap).fold(0, |all, (_, size)| all.saturating_add(size))
    }

    /// An empty index of `cap` slots (rounded up to a power of two, at least 16) and its smaller tiers, all of it
    /// committed up front (8 bytes a slot; zero pages stay shared until written).
    pub fn with_capacity(cap: usize) -> Result<(Arc<AtomicIndex>, IndexWriter), ReserveError> {
        let cap = cap
            .max(16)
            .checked_next_power_of_two()
            .ok_or(ReserveError::TooLarge)?;
        cap.checked_mul(16).ok_or(ReserveError::TooLarge)?;
        let all_slots = AtomicIndex::slots_for(cap);
        let bytes = all_slots * 8;
        let region = Region::reserve(bytes, std::mem::align_of::<AtomicU64>())?;
        region
            .ensure_writable(bytes)
            .map_err(|errno| ReserveError::CommitRefused { bytes, errno })?;
        let slots = region.start().cast::<AtomicU64>().as_ptr().cast_const();
        let index = Arc::new(AtomicIndex {
            slots,
            cap,
            all_slots,
            in_use: AtomicUsize::new(1),
            _region: region,
        });
        let writer = IndexWriter {
