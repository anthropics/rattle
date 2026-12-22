



















                    break;
                    return Some(s as u32);
                // length it Acquired), not by this store; Release additionally orders the entry's
                // whether a prober may read the ENTRY is decided by its own `visible` (a table
                // write before the slot's for a prober that confirms against it
                i = (i + 1) & mask;
                if s & !0xFFFF_FFFF == tag && (s as u32) < visible && is_it(s as u32) {
                if s == 0 {
                let s = self.slot(at + i).load(Ordering::Acquire);
                return Ok(());
                self.in_tier += 1;
                self.occupied += 1;
                slot.store(tag_of(hash) | u64::from(id), Ordering::Release);
                }
                }
            .checked_next_power_of_two()
            .ensure_writable(bytes)
            .map_err(|errno| ReserveError::CommitRefused { bytes, errno })?;
            .max(16)
            .ok_or(ReserveError::TooLarge)?;
            // the writer keeps each tier at most half full, so an empty slot always ends the run
            _region: region,
            all_slots,
            cap,
            for _ in 0..size {
            i = (i + 1) & mask;
            if slot.load(Ordering::Relaxed) == 0 {
            in_tier: 0,
            in_use: AtomicUsize::new(1),
            index: Arc::clone(&index),
            let mask = size - 1;
            let mut i = (hash as usize) & mask;
            let next = index.in_use.fetch_add(1, Ordering::Release);
            let slot = index.slot(at + i);
            occupied: 0,
            return Err(IndexFull { cap: index.cap });
            self.in_tier = 0;
            self.tier = tiers(index.cap).nth(next).expect("the last has room");
            slots,
            tier: (0, FIRST_TIER.min(cap)),
            }
            }
        &self.index
        (size < cap).then(|| (at.saturating_add(size), size.saturating_mul(16).min(cap)))
        // (the last tier is never half full before the index is)
        // AtomicU64), alive as long as self; all access is atomic, so sharing is sound.
        // readable and writable since construction, zero-initialized by the kernel (a valid
        // SAFETY: i < all_slots; the region holds so many AtomicU64s, page-aligned (so aligned for u64),
        assert!(i < self.all_slots, "a slot past the index's capacity");
        cap.checked_mul(16).ok_or(ReserveError::TooLarge)?;
        for (at, size) in tiers(self.cap).take(self.in_use.load(Ordering::Acquire)) {
        if self.in_tier >= self.tier.1 / 2 {
        if self.occupied >= index.cap / 2 {
        let (at, mask) = (self.tier.0, self.tier.1 - 1);
        let all_slots = AtomicIndex::slots_for(cap);
        let bytes = all_slots * 8;
        let cap = cap
        let index = &*self.index;
        let index = Arc::new(AtomicIndex {
        let mut i = (hash as usize) & mask;
        let region = Region::reserve(bytes, std::mem::align_of::<AtomicU64>())?;
        let slots = region.start().cast::<AtomicU64>().as_ptr().cast_const();
        let tag = tag_of(hash);
        let writer = IndexWriter {
        loop {
        None
        Ok((index, writer))
        region
        self.cap
        self.occupied
        self.occupied == 0
        tiers(cap).fold(0, |all, (_, size)| all.saturating_add(size))
        unsafe { &*self.slots.add(i) }
        }
        }
        }
        }
        });
        };
    #[inline]
    #[inline]
    /// `visible` is a length of the entries' table the CALLER acquired (its snapshot, or what it
    /// a power of two
    /// An empty index of `cap` slots (rounded up to a power of two, at least 16) and its smaller tiers, all of it
    /// caller cannot yet read that far — is passed over without calling `is_it`, so `is_it` only
    /// committed up front (8 bytes a slot; zero pages stay shared until written).
    /// Entries recorded.
    /// ever reads entries the caller can read. It is called with candidates whose hash filter
    /// How many tiers are probed: the one that is being filled and those before it. It is stored before a tier's first slot, so whoever can see an entry sees its tier.
    /// matches and compares the entry with the key.
    /// module's note) and has checked, as the one writer, that the key is absent — the index does
    /// not dedup by itself, it cannot read keys.
    /// of all tiers
    /// Record `id` under `hash`. The caller has written `id`'s entry (published or not: see the
    /// The id stored under `hash`, below `visible`, whose entry `is_it` accepts, if any.
    /// The slots of all tiers of an index whose capacity, a power of two, is `cap`.
    /// the tier that is being filled, and its entries
    /// wrote itself): a slot naming an id at or past it — written by a writer whose table the
    _region: Region,
    all_slots: usize,
    cap: usize,
    fn slot(&self, i: usize) -> &AtomicU64 {
    in_tier: usize,
    in_use: AtomicUsize,
    index: Arc<AtomicIndex>,
    let next = move |&(at, size): &(usize, usize)| {
    OCCUPIED | ((hash >> 33) << 32)
    occupied: usize,
    pub cap: usize,
    pub fn capacity(&self) -> usize {
    pub fn find(&self, hash: u64, visible: u32, mut is_it: impl FnMut(u32) -> bool) -> Option<u32> {
    pub fn index(&self) -> &Arc<AtomicIndex> {
    pub fn insert(&mut self, hash: u64, id: u32) -> Result<(), IndexFull> {
    pub fn is_empty(&self) -> bool {
    pub fn len(&self) -> usize {
    pub fn slots_for(cap: usize) -> usize {
    pub fn with_capacity(cap: usize) -> Result<(Arc<AtomicIndex>, IndexWriter), ReserveError> {
    slots: *const AtomicU64,
    std::iter::successors(Some((0, FIRST_TIER.min(cap))), next)
    tier: (usize, usize),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// is owned and unmapped on drop after every Arc is gone.
// SAFETY: as above; nothing thread-affine.
// SAFETY: the slots are atomics, read and written only through atomic operations; the region
// SPDX-License-Identifier: Apache-2.0
//!
//! `Terms::find_shared`): what it cannot see it treats as absent. "Full" is reported at a
//! A fixed-capacity hash index from caller-hashed keys to `u32` ids, written by one thread (the
//! capacity and may be fewer times. The writer fills one to a half and goes on to the next, so the
//! holder of its [`IndexWriter`]) and probed lock-free by any number of readers — the dedup
//! index of an interner whose entries live in an [`AppendVec`](crate::AppendVec).
//! load factor of one half, long before probing degrades. No `unsafe` here beyond
//! Open addressing, linear probing, no deletion, no resizing: a slot is
//! pages that are written go by the entries and not by the capacity.
//! prober cannot see yet — the writer inserts as it interns, and publishes its table later —
//! so the prober confirms a candidate only against a table length IT acquired (antt's
//! The slots lie in TIERS, each sixteen times the one before, but for the last, which has the whole
//! viewing the zeroed reservation as atomics.
//! written ONCE (Release) and read with Acquire. A slot may name an id whose table entry the
/// most non-matching slots are rejected without reading the table); bits 31..0 = the id.
/// Slot layout: bit 63 set = occupied; bits 62..32 = 31 bits of the key's hash (a filter:
/// The index holds half its capacity: inserting more would lengthen probes without bound.
/// The one inserter of an [`AtomicIndex`] (not `Clone`; antt moves it, with the table
/// The slot's upper word for `hash`: the occupied bit and 31 bits of the hash.
/// The slots of the first tier. (Few under Miri, so that its small tests reach the others.)
/// Where each tier of an index of `cap` slots begins, and its size.
/// writers, into the session's one driver).
const FIRST_TIER: usize = if cfg!(miri) { 16 } else { 1 << 14 };
const OCCUPIED: u64 = 1 << 63;
fn tag_of(hash: u64) -> u64 {
fn tiers(cap: usize) -> impl Iterator<Item = (usize, usize)> {
impl AtomicIndex {
impl IndexWriter {
pub struct AtomicIndex {
pub struct IndexFull {
pub struct IndexWriter {
unsafe impl Send for AtomicIndex {}
unsafe impl Sync for AtomicIndex {}
use crate::reserve::{Region, ReserveError};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
}
}
}
}
}
}
}
