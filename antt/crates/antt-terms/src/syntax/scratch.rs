// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scratch tables, whose ids are never issued twice.
//!
//! An id below [`SCRATCH`] is FINAL: it is a position in the session's shared tables, which no
//! public call leaves shorter than it found them. An id from [`SCRATCH`] up is a SCRATCH id: it names a row of one arena's
//! own table ([`Tab`]) until that arena drops its scratch, whole, and nothing ever after. The ids of
//! one kind come from one counter in the session's shared arena, which never goes back below an id
//! that has been issued, so no two arenas over one session, at one time or at different times, issue
//! the same scratch id. A hand (`Globals::hand`) is another session in this: it has counters of its own.
//!
//! Nobody knows when an arena starts how many ids it will use, and several arenas may draw at once
//! (the workers of a parallel load). So an arena draws EXTENTS: a stretch of ids, 64 at first.
//! When the stretch is used up it is lengthened in place if the counter still stands at its end;
//! otherwise a new one is drawn, twice as long up to a bound (or, after a drop that left the arena no ids, twice what was dropped). When the scratch is dropped, the ids of the newest
//! extent that were not issued are given back, again if the counter still stands at its end, and else kept for the arena's next rows. An
//! arena that draws alone therefore has ONE extent and wastes no id, and the row of an id is one
//! subtraction. Arenas that really interleave have a handful of extents each.

use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU32, Ordering};

/// The first scratch id. (The shared tables hold fewer entries: `SharedTerms::reserve`.)
pub const SCRATCH: u32 = 1 << 30;

/// How many ids an arena's first extent of a table holds. Small, because an arena that interleaves
/// with others loses what it drew and did not issue.
const FIRST_EXTENT: u32 = 1 << 6;

/// How many ids are drawn at once at most, unless one run needs more: an arena that is dropped can lose that many.
const LONGEST_EXTENT: u32 = 1 << 21;

/// A table with room for more entries than this gives memory back when it is emptied, down to room
/// for a quarter as many. So nearly every task finds its room in place, and touches no fresh pages.
/// The price: an idle arena can keep room for this many rows of each table, 10 MiB for nodes.
const KEPT_CAPACITY: usize = 1 << 19;

/// The counter has no `n` ids left.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Spent;

/// An extent that is no longer the newest, cut down to the ids it issued: ids `first .. first + len`
/// name rows `at .. at + len`.
#[derive(Clone, Copy, Debug)]
struct Older {
    first: u32,
    at: u32,
    len: u32,
}

/// One scratch table of one arena: its rows, and which scratch ids name them.
#[derive(Debug)]
pub(super) struct Tab<T> {
    /// Every row, in the order they were added, whatever extent their ids are of. (ONE vector, so that
    /// a read has one place where it loads a row, with the row's number coming from the newest extent
    /// or, by a call, from an older one. A term node is 20 bytes: were a row itself to come from two
    /// places, or out of a call, every read would copy its whole node through a slot on the stack,
    /// where now the compiler loads just the fields the caller uses.)
    rows: RefCell<Vec<T>>,
    /// The newest extent: its first id, the row that id names, how many of its ids are issued (as
    /// many as there are rows from `at` on), and how many it holds, issued or not.
    first: Cell<u32>,
    at: Cell<u32>,
    issued: Cell<u32>,
    room: Cell<u32>,
    /// How long the last extent was when it was drawn; after a clear that left the table no ids, at most the rows that were dropped. So extents grow
    /// with the ids that are issued, not with the number of draws, and a table that is dropped loses at most about twice what it issued, or one first extent.
    drew: Cell<u32>,
    /// The extents before it, oldest first.
    older: RefCell<Vec<Older>>,
}

impl<T> Default for Tab<T> {
    fn default() -> Tab<T> {
        Tab {
            rows: RefCell::new(Vec::new()),
            first: Cell::new(SCRATCH),
            at: Cell::new(0),
            issued: Cell::new(0),
            room: Cell::new(0),
            drew: Cell::new(0),
            older: RefCell::new(Vec::new()),
        }
    }
}

impl<T> Tab<T> {
    /// How many rows the table has.
    pub(super) fn len(&self) -> usize {
        self.rows.borrow().len()
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.rows.borrow().is_empty()
    }

    /// Which row `id` names (rows are numbered in the order they were added), if this table issued
    /// `id` and has not been emptied since.
    #[inline(always)]
    pub(super) fn row(&self, id: u32) -> Option<usize> {
        let k = id.wrapping_sub(self.first.get());
        if k < self.issued.get() {
            Some((self.at.get() + k) as usize)
        } else {
            self.row_in_an_older_extent(id)
        }
    }

    #[cold]
    #[inline(never)]
    fn row_in_an_older_extent(&self, id: u32) -> Option<usize> {
        let older = self.older.borrow();
        // (first ids rise: the last extent that starts at or below the id)
        let e = older[..older.partition_point(|e| e.first <= id)].last()?;
        (id - e.first < e.len).then(|| (e.at + (id - e.first)) as usize)
    }

    /// Whether ids `start .. start + n` name `n` rows in a row. (A run is interned by one call, in one
    /// extent, so its first and last ids decide. An empty run names nothing and is always there.)
    pub(super) fn holds_run(&self, start: u32, n: u32) -> bool {
        n == 0
            || match (
                self.row(start),
                start.checked_add(n - 1).and_then(|end| self.row(end)),
            ) {
                (Some(a), Some(b)) => b - a == (n - 1) as usize,
                _ => false,
            }
    }

    /// `f` on the row `id` names; `None` if it names none.
    #[inline(always)]
    pub(super) fn with<R>(&self, id: u32, f: impl FnOnce(&T) -> R) -> Option<R> {
        self.row(id).map(|k| f(&self.rows.borrow()[k]))
    }

    /// The id the next row gets, unless a new extent has to be drawn for it (an extent is drawn now if
    /// the table has none, so that the answer stands). Every id this table has issued is below it, and
    /// every id it issues later, until it is emptied, is at or above it.
    #[inline]
    pub(super) fn next_id(&self, ids: &AtomicU32) -> Result<u32, Spent> {
        if self.room.get() == 0 {
            self.make_room(1, ids)?;
        }
        Ok(self.first.get() + self.issued.get())
    }

    /// Make the newest extent hold `n` ids that are not issued yet, which it does not now.
    #[cold]
    #[inline(never)]
    fn make_room(&self, n: u32, ids: &AtomicU32) -> Result<(), Spent> {
        let len = u32::try_from(self.rows.borrow().len()).map_err(|_| Spent)?;
        let (first, room, used) = (self.first.get(), self.room.get(), self.issued.get());
        assert!(n > room - used, "called only when there is no room");
        let short = n - (room - used);
        let more = short.max(room.clamp(FIRST_EXTENT, LONGEST_EXTENT));
        // lengthen it in place, if nobody has drawn since
        if room > 0 {
            let end = first + room;
            // (near the top of the id space, take what is needed and no more)
            for more in [more, short] {
                if let Some(new_end) = end.checked_add(more)
                    && (ids.compare_exchange(end, new_end, Ordering::Relaxed, Ordering::Relaxed))
                        .is_ok()
                {
                    self.room.set(room + more);
                    return Ok(());
                }
            }
        }
        // a new extent, twice `drew`; the old one's ids that were not issued, fewer than `n`, are lost
        let fresh = n.max((self.drew.get() * 2).clamp(FIRST_EXTENT, LONGEST_EXTENT));
        let drawn = [fresh, n].into_iter().find_map(|want| {
            (ids.try_update(Ordering::Relaxed, Ordering::Relaxed, |c| {
                c.checked_add(want)
            }))
            .ok()
            .map(|first| (first, want))
        });
        let Some((new_first, want)) = drawn else {
            return Err(Spent);
        };
        if used > 0 {
            self.older.borrow_mut().push(Older {
                first,
                at: self.at.get(),
                len: used,
            });
        }
        self.first.set(new_first);
        self.at.set(len);
        self.issued.set(0);
        self.room.set(want);
        self.drew.set(want.min(LONGEST_EXTENT));
        Ok(())
    }

    /// Append `x`; its id.
    #[inline]
    pub(super) fn push(&self, x: T, ids: &AtomicU32) -> Result<u32, Spent> {
        if self.issued.get() == self.room.get() {
            self.make_room(1, ids)?;
        }
        let used = self.issued.get();
        crate::store::table::push_growing(&mut self.rows.borrow_mut(), x);
        self.issued.set(used + 1);
        Ok(self.first.get() + used)
    }

    /// Drop every row. The ids issued are never issued again, by this table or another. The ids of
    /// the newest extent that were not issued go back to the counter if nobody has drawn since, and else are this table's next.
    pub(super) fn clear(&self, ids: &AtomicU32) {
        let mut rows = self.rows.borrow_mut();
        let (first, order) = (self.first.get(), Ordering::Relaxed);
        let (next, end) = (first + self.issued.get(), first + self.room.get());
        let back = next == end || ids.compare_exchange(end, next, order, order).is_ok();
        if back {
            (self.drew).set(self.drew.get().min(rows.len() as u32));
        }
        rows.clear();
