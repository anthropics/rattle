

































                                assert_eq!(t.get(id), Some(k));
                                let id = t.push(k, ids).unwrap();
                                mine.push(id);
                            for k in 0..(200 + 37 * w + round) {
                            t.clear(ids);
                            }
                        .is_ok()
                        for round in 0..40u32 {
                        let (t, mut mine) = (Tab::<u32>::default(), Vec::new());
                        mine
                        }
                    && (ids.compare_exchange(end, new_end, Ordering::Relaxed, Ordering::Relaxed))
                    let ids = &ids;
                    return Ok(());
                    s.spawn(move || {
                    self.room.set(room + more);
                    })
                (0..100).for_each(|k| _ = t.push(k, &ids).unwrap());
                (Some(a), Some(b)) => b - a == (n - 1) as usize,
                .collect();
                .map(|w| {
                _ => false,
                assert!(a > last && t.get(b).is_none() && u.get(a).is_none());
                at: self.at.get(),
                c.checked_add(want)
                first,
                if let Some(new_end) = end.checked_add(more)
                last = a;
                len: used,
                let (a, b) = (t.push(k, &ids).unwrap(), u.push(k, &ids).unwrap());
                self.row(start),
                start.checked_add(n - 1).and_then(|end| self.row(end)),
                t.clear(&ids);
                us.push(u.push(k, &ids).unwrap());
                {
                }
                })
            (ids.try_update(Ordering::Relaxed, Ordering::Relaxed, |c| {
            (self.drew).set(self.drew.get().min(rows.len() as u32));
            ) {
            .map(|first| (first, want))
            .ok()
            // (a growth the allocator refuses ends the task in words, as `push`'s does)
            // (near the top of the id space, take what is needed and no more)
            assert_eq!((t.get(id), u.get(id)), (Some(k as u32), None));
            assert_eq!((u.get(id), t.get(id)), (Some(3 * k as u32), None));
            assert_eq!(t.get(last), None, "round {round}");
            assert_eq!(t.push(k, &ids), Ok(SCRATCH + k));
            assert_eq!(t.row(id), Some(k));
            at: Cell::new(0),
            crate::store::table::reserve_more(&mut rows, xs.len());
            drew: Cell::new(0),
            first: Cell::new(SCRATCH),
            for _ in 0..30 {
            for k in 0..300 {
            for more in [more, short] {
            hs.into_iter().map(|h| h.join().unwrap()).collect()
            if k % 3 == 0 {
            issued: Cell::new(0),
            let end = first + room;
            let hs: Vec<_> = (0..8)
            let t = Tab::<u32>::default();
            older: RefCell::new(Vec::new()),
            return Err(Spent);
            return None;
            return Some(Vec::new());
            room: Cell::new(0),
            rows.shrink_to(KEPT_CAPACITY / 4);
            rows: RefCell::new(Vec::new()),
            self.make_room(1, ids)?;
            self.make_room(1, ids)?;
            self.make_room(n, ids)?;
            self.older.borrow_mut().push(Older {
            self.row_in_an_older_extent(id)
            Some((self.at.get() + k) as usize)
            t.clear(&ids);
            t.clear(&ids);
            t.push(0, &ids).unwrap();
            Tab::default().push(0, &ids).unwrap();
            ts.push(t.push(k, &ids).unwrap());
            u.clear(&ids);
            || match (
            }
            }
            }
            }
            }
            }))
            });
        (id - e.first < e.len).then(|| (e.at + (id - e.first)) as usize)
        // (first ids rise: the last extent that starts at or below the id)
        // (what was issued, the last extent of each, and the other's first)
        // a new extent, twice `drew`; the old one's ids that were not issued, fewer than `n`, are lost
        // an id between two extents of one table (the other's, or lost) names nothing
        // lengthen it in place, if nobody has drawn since
        assert!(!t.older.borrow().is_empty() && !u.older.borrow().is_empty());
        assert!(a < b && b < c);
        assert!(drawn <= 12_000_000 + 2 * LONGEST_EXTENT, "{drawn}");
        assert!(n > room - used, "called only when there is no room");
        assert!(t.holds_run(u32::MAX, 0) && !t.holds_run(u32::MAX, 2));
        assert!(t.older.borrow().is_empty());
        assert!(ts.windows(2).all(|w| w[0] < w[1]) && us.windows(2).all(|w| w[0] < w[1]));
        assert_eq!((t.get(a), t.get(b), t.get(c)), (None, Some(2), None));
        assert_eq!((u.get(a), u.get(b), u.get(c)), (None, None, Some(3)));
        assert_eq!(drawn(), 3 * most + 1);
        assert_eq!(drawn(), 4 * most + 1);
        assert_eq!(drawn, 2_000 * (30 * 100 + 200 + FIRST_EXTENT));
        assert_eq!(flat.len(), n);
        assert_eq!(got, (u32::MAX - 5..u32::MAX).collect::<Vec<_>>());
        assert_eq!(ids.load(Ordering::Relaxed), SCRATCH + 100_000);
        assert_eq!(t.extend(&[6, 7], &ids), Err(Spent));
        assert_eq!(t.get(0), None, "a final id");
        assert_eq!(t.get(gap.first + gap.len), None);
        assert_eq!(t.get(SCRATCH + 100_000), None, "reserved, not issued");
        assert_eq!(t.get(SCRATCH + 77_777), Some(77_777));
        assert_eq!(t.get(u32::MAX - 1), Some(4));
        assert_eq!(t.get(u32::MAX), None);
        assert_eq!(t.push(5, &ids), Err(Spent));
        assert_eq!(t.run(a, 0), Some(vec![]));
        assert_eq!(t.run(a, 3), Some(vec![1, 2, 3]));
        assert_eq!(t.run(a, 4), None, "past the ids the first extent issued");
        assert_eq!(t.run(b + 1, 5_000), None);
        assert_eq!(t.run(b, 5_000), Some(long));
        AtomicU32::new(SCRATCH)
        crate::store::table::push_growing(&mut self.rows.borrow_mut(), x);
        flat.dedup();
        flat.sort_unstable();
        for (k, &id) in ts.iter().enumerate() {
        for (k, &id) in us.iter().enumerate() {
        for _ in 0..2_000 {
        for k in 0..100_000u32 {
        for k in 0..20_000u32 {
        for round in 0..20_000u32 {
        if !self.holds_run(start, n) {
        if back {
        if k < self.issued.get() {
        if n == 0 {
        if n > self.room.get() - self.issued.get() {
        if room > 0 {
        if rows.capacity() - rows.len() < xs.len() {
        if rows.capacity() > KEPT_CAPACITY {
        if self.issued.get() == self.room.get() {
        if self.room.get() == 0 {
        if used > 0 {
        let (first, order) = (self.first.get(), Ordering::Relaxed);
        let (first, room, used) = (self.first.get(), self.room.get(), self.issued.get());
        let (ids, t) = (AtomicU32::new(u32::MAX - 5), Tab::<u32>::default());
        let (ids, t) = (counter(), Tab::<u32>::default());
        let (ids, t) = (counter(), Tab::<u8>::default());
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let (ids, t, u) = (counter(), Tab::<u32>::default(), Tab::<u32>::default());
        let (most, drawn) = (LONGEST_EXTENT, || ids.load(Ordering::Relaxed) - SCRATCH);
        let (mut ts, mut us) = (Vec::new(), Vec::new());
        let (next, end) = (first + self.issued.get(), first + self.room.get());
        let a = self.row(start)?;
        let a = t.extend(&[1, 2, 3], &ids).unwrap();
        let a = t.push(1, &ids).unwrap();
        let all: Vec<Vec<u32>> = std::thread::scope(|s| {
        let b = t.extend(&long, &ids).unwrap();
        let b = t.push(2, &ids).unwrap();
        let back = next == end || ids.compare_exchange(end, next, order, order).is_ok();
        let c = u.push(3, &ids).unwrap();
        let drawn = [fresh, n].into_iter().find_map(|want| {
        let drawn = ids.load(Ordering::Relaxed) - SCRATCH;
        let drawn = ids.load(Ordering::Relaxed) - SCRATCH;
        let e = older[..older.partition_point(|e| e.first <= id)].last()?;
        let fresh = n.max((self.drew.get() * 2).clamp(FIRST_EXTENT, LONGEST_EXTENT));
        let gap = t.older.borrow()[0];
        let got: Vec<u32> = (0..5).map(|k| t.push(k, &ids).unwrap()).collect();
        let ids = counter();
        let ids = counter();
        let k = id.wrapping_sub(self.first.get());
        let len = u32::try_from(self.rows.borrow().len()).map_err(|_| Spent)?;
        let long: Vec<u32> = (0..5_000).collect();
        let more = short.max(room.clamp(FIRST_EXTENT, LONGEST_EXTENT));
        let mut flat: Vec<u32> = all.into_iter().flatten().collect();
        let mut last = 0;
        let mut rows = self.rows.borrow_mut();
        let mut rows = self.rows.borrow_mut();
        let n = flat.len();
        let n = u32::try_from(xs.len()).map_err(|_| Spent)?;
        let older = self.older.borrow();
        let short = n - (room - used);
        let Some((new_first, want)) = drawn else {
        let used = self.issued.get();
        let used = self.issued.get();
        n == 0
        Ok(())
        Ok(self.first.get() + self.issued.get())
        Ok(self.first.get() + used)
        Ok(self.first.get() + used)
        rows.clear();
        rows.extend_from_slice(xs);
        self.at.set(0);
        self.at.set(len);
        self.drew.set(want.min(LONGEST_EXTENT));
        self.first.set(new_first);
        self.first.set(next);
        self.issued.set(0);
        self.issued.set(0);
        self.issued.set(used + 1);
        self.issued.set(used + n);
        self.older.borrow_mut().clear();
        self.room.set(if back { 0 } else { end - next });
        self.room.set(want);
        self.row(id).map(|k| f(&self.rows.borrow()[k]))
        self.row(id).map(|k| self.rows.borrow()[k])
        self.rows.borrow().is_empty()
        self.rows.borrow().len()
        Some(self.rows.borrow()[a..a + n as usize].to_vec())
        t.clear(&ids);
        t.clear(&ids);
        t.extend(&vec![0; 3 * most as usize], &ids).unwrap();
        t.push(0, &ids).unwrap();
        t.push(0, &ids).unwrap();
        Tab {
        u.push(0, &ids).unwrap(); // t's extent can no longer be lengthened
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
        }
        }
        }
        }
        }
        } else {
        });
        });
        };
    #[cfg(test)]
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline]
    #[inline]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    /// `f` on the row `id` names; `None` if it names none.
    /// `id` and has not been emptied since.
    /// a read has one place where it loads a row, with the row's number coming from the newest extent
    /// A run lies in one extent, whatever has to be drawn for it.
    /// A table that draws alone lengthens its extent by a bounded stretch, or by what a run needs.
    /// A table that is emptied often with few rows draws short extents, so it loses few ids when it is dropped after another has drawn.
    /// Alone, a table has one extent, whatever it holds, and gives back what it did not issue.
    /// An id of a table that has been emptied names nothing, in that table or in any other over the
    /// Append `x`; its id.
    /// Append `xs` under consecutive ids; the first of them.
    /// At the top of the id space a table takes what is left, then is refused, and what it holds
    /// Drop every row. The ids issued are never issued again, by this table or another. The ids of
    /// every id it issues later, until it is emptied, is at or above it.
    /// Every row, in the order they were added, whatever extent their ids are of. (ONE vector, so that
    /// extent, so its first and last ids decide. An empty run names nothing and is always there.)
    /// How long the last extent was when it was drawn; after a clear that left the table no ids, at most the rows that were dropped. So extents grow
    /// How many rows the table has.
    /// Make the newest extent hold `n` ids that are not issued yet, which it does not now.
    /// many as there are rows from `at` on), and how many it holds, issued or not.
    /// Many threads, each filling and emptying its own table: no id is ever issued twice.
    /// or, by a call, from an older one. A term node is 20 bytes: were a row itself to come from two
    /// other, across extents; ids rise with time in each.
    /// places, or out of a call, every read would copy its whole node through a slot on the stack,
    /// Rows `start .. start + n` by id, copied out; `None` unless [`Tab::holds_run`].
    /// same counter, though the rows lie where the old ones lay.
    /// stays readable.
    /// The extents before it, oldest first.
    /// The id the next row gets, unless a new extent has to be drawn for it (an extent is drawn now if
    /// the newest extent that were not issued go back to the counter if nobody has drawn since, and else are this table's next.
    /// The newest extent: its first id, the row that id names, how many of its ids are issued (as
    /// The row `id` names.
    /// the table has none, so that the answer stands). Every id this table has issued is below it, and
    /// Two tables that draw in turn: every id names its own row in its own table and nothing in the
    /// What a table could not give back it issues next, so tables that are emptied often lose no id while they live.
    /// where now the compiler loads just the fields the caller uses.)
    /// Whether ids `start .. start + n` name `n` rows in a row. (A run is interned by one call, in one
    /// Which row `id` names (rows are numbered in the order they were added), if this table issued
    /// with the ids that are issued, not with the number of draws, and a table that is dropped loses at most about twice what it issued, or one first extent.
    at: Cell<u32>,
    at: u32,
    drew: Cell<u32>,
    first: Cell<u32>,
    first: u32,
    fn a_run_has_consecutive_ids() {
    fn a_table_loses_ids_by_what_it_issued() {
    fn a_table_that_draws_alone_wastes_no_id() {
    fn an_extent_is_lengthened_by_a_bounded_stretch() {
    fn an_id_is_issued_once() {
    fn counter() -> AtomicU32 {
    fn default() -> Tab<T> {
    fn make_room(&self, n: u32, ids: &AtomicU32) -> Result<(), Spent> {
    fn row_in_an_older_extent(&self, id: u32) -> Option<usize> {
    fn tables_that_interleave_have_disjoint_extents() {
    fn tables_that_interleave_keep_what_they_drew() {
    fn the_ids_run_out_in_words_not_by_wrapping() {
    fn threads_never_share_an_id() {
    issued: Cell<u32>,
    len: u32,
    older: RefCell<Vec<Older>>,
    pub(super) fn clear(&self, ids: &AtomicU32) {
    pub(super) fn extend(&self, xs: &[T], ids: &AtomicU32) -> Result<u32, Spent> {
    pub(super) fn get(&self, id: u32) -> Option<T> {
    pub(super) fn holds_run(&self, start: u32, n: u32) -> bool {
    pub(super) fn is_empty(&self) -> bool {
    pub(super) fn len(&self) -> usize {
    pub(super) fn next_id(&self, ids: &AtomicU32) -> Result<u32, Spent> {
    pub(super) fn push(&self, x: T, ids: &AtomicU32) -> Result<u32, Spent> {
    pub(super) fn row(&self, id: u32) -> Option<usize> {
    pub(super) fn run(&self, start: u32, n: u32) -> Option<Vec<T>> {
    pub(super) fn with<R>(&self, id: u32, f: impl FnOnce(&T) -> R) -> Option<R> {
    room: Cell<u32>,
    rows: RefCell<Vec<T>>,
    use super::*;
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
#[cfg(test)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (the workers of a parallel load). So an arena draws EXTENTS: a stretch of ids, 64 at first.
//! An id below [`SCRATCH`] is FINAL: it is a position in the session's shared tables, which no
//! arena that draws alone therefore has ONE extent and wastes no id, and the row of an id is one
//! extent that were not issued are given back, again if the counter still stands at its end, and else kept for the arena's next rows. An
//! Nobody knows when an arena starts how many ids it will use, and several arenas may draw at once
//! one kind come from one counter in the session's shared arena, which never goes back below an id
//! otherwise a new one is drawn, twice as long up to a bound (or, after a drop that left the arena no ids, twice what was dropped). When the scratch is dropped, the ids of the newest
//! own table ([`Tab`]) until that arena drops its scratch, whole, and nothing ever after. The ids of
//! public call leaves shorter than it found them. An id from [`SCRATCH`] up is a SCRATCH id: it names a row of one arena's
//! Scratch tables, whose ids are never issued twice.
//! subtraction. Arenas that really interleave have a handful of extents each.
//! that has been issued, so no two arenas over one session, at one time or at different times, issue
//! the same scratch id. A hand (`Globals::hand`) is another session in this: it has counters of its own.
//! When the stretch is used up it is lengthened in place if the counter still stands at its end;
/// A table with room for more entries than this gives memory back when it is emptied, down to room
/// An extent that is no longer the newest, cut down to the ids it issued: ids `first .. first + len`
/// for a quarter as many. So nearly every task finds its room in place, and touches no fresh pages.
/// How many ids an arena's first extent of a table holds. Small, because an arena that interleaves
/// How many ids are drawn at once at most, unless one run needs more: an arena that is dropped can lose that many.
/// name rows `at .. at + len`.
/// One scratch table of one arena: its rows, and which scratch ids name them.
/// The counter has no `n` ids left.
/// The first scratch id. (The shared tables hold fewer entries: `SharedTerms::reserve`.)
/// The price: an idle arena can keep room for this many rows of each table, 10 MiB for nodes.
/// with others loses what it drew and did not issue.
const FIRST_EXTENT: u32 = 1 << 6;
const KEPT_CAPACITY: usize = 1 << 19;
const LONGEST_EXTENT: u32 = 1 << 21;
impl<T: Copy> Tab<T> {
impl<T> Default for Tab<T> {
impl<T> Tab<T> {
mod tests {
pub const SCRATCH: u32 = 1 << 30;
pub(super) struct Spent;
pub(super) struct Tab<T> {
struct Older {
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU32, Ordering};
}
}
}
}
}
}
