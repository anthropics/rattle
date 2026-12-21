
































































                *const (dyn crate::need::Source + '_),
                *const (dyn crate::need::Source + 'static),
                return false;
                self.1(self.0).0 = None;
            (front.iter().zip(at..)).for_each(|(&word, k)| self.base.add(k).write(word));
            (rest.iter().zip(at + front.len()..)).for_each(|(&w, k)| self.base.add(k).write(w));
            (wider <= self.2).then(|| map(self.0.addr() + 8 * len, 8 * (wider - len)))??;
            -1,
            .flatten())
            .then(|| Some((FEW, most, map_few(mapped(FEW))?)))
            0,
            >(it)
            asked: Apart::default(),
            assert!(words.get(at, usize::MAX).iter().all(|&w| w == 0));
            assert_eq!((words.word(at), words.three(at)), (0, [0; 3]));
            base: base.cast(),
            bytes,
            end <= self.low
            end,
            first: next,
            flags,
            fn drop(&mut self) {
            give_back(self.base, pages(at(chunk.first + kept), at(chunk.next)));
            growing: Apart::default(),
            hint,
            if wider > self.most || map(from, mapped(wider) - mapped(len)).is_none() {
            let from = self.base.addr() + mapped(len);
            libc::PROT_READ | libc::PROT_WRITE,
            low,
            mask: AtomicUsize::new(len - 1),
            most,
            next,
            next: Apart([AtomicUsize::new(low), AtomicUsize::new(8)]),
            return None;
            rlim_cur: 0,
            rlim_max: 0,
            self.1.set(wider);
            self.mask.store(wider - 1, Release);
            self.reach(end)
            std::mem::transmute::<
            std::slice::from_raw_parts(self.base.add(at), len)
            }
            }
        )
        .chain(&words[gone..])
        .for_each(|w| w.set(0));
        .iter()
        .or_else(|| (2 * u32::from(short)..=(most / FEW.min(most)).ilog2()).find_map(fits))
        .unwrap_or_else(|| limit(Limit::Memory));
        // (a request that is refused moves `next` too, which must not wrap at 32 bits)
        // SAFETY: as in `get`.
        // SAFETY: as in `get`.
        // SAFETY: every such range is mapped, and is not written while a node in it is in use.
        // SAFETY: it changes no content.
        // SAFETY: it is mapped and aligned, and no run that is handed out holds it.
        // SAFETY: it was made just now, by a system that took the address for a hint.
        // SAFETY: it writes to `limit` alone.
        // SAFETY: neither moves, both outlive the machine, and no borrow of them leaves `with`.
        // SAFETY: only the lifetime changes, and `Back` takes the pointer away before the borrow ends.
        // SAFETY: the length is a power of two, so the place is cut to less than it.
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        // SAFETY: the mapping lives as long as `self`, and all zeros is a value.
        // SAFETY: the mapping lives as long as `self`, and all zeros is such a value.
        // SAFETY: the pointer is there only while `lend` holds the borrow, and that call is below this one.
        // SAFETY: the words lie in this thread's chunk, and nobody has their place yet.
        // SAFETY: the words lie in this thread's chunk, past all that anybody reads.
        among.with_addr(pages.start).cast_mut().cast(),
        assert!((0..1 << 14).all(|k| zero(k) == (3..5000).contains(&k)));
        assert!(c.places().end <= other.places().start);
        assert!(cells.wider((1 << 14) + 1).is_none());
        assert!(chunk.end <= self.mask() + 1);
        assert!(few.is_power_of_two() && most.is_power_of_two() && most as u64 <= 1 << 32);
        assert!(N + laid <= c.room() && c.end <= self.mask() + 1);
        assert!(past(&mut || _ = words.lay(&c, room - 4, &[1], &[])));
        assert!(past(&mut || _ = words.take(&mut c, [1], room - 4)));
        assert!(skip + len <= c.room() && c.end <= self.mask() + 1);
        assert!(words.chunk(false, (1 << 20) + 1).is_none());
        assert_eq!(c.room(), room);
        assert_eq!(room.at((1 << 14) - 1).get(), 3);
        assert_eq!(words.get(at, 4), [4, 5, 6, 7]);
        assert_eq!(words.lay(&c, 1, &[5], &[6, 7]), [5, 6, 7]);
        at as u32
        c.next = at + N + laid;
        chunk.next = chunk.first;
        f(&mut self.0)
        for at in [(1 << 20) - 1, 1 << 20, u32::MAX as usize, usize::MAX] {
        from
        if chunk.next > chunk.first + kept {
        if len < wider {
        if len < wider {
        if self.next.0[usize::from(low)].load(Relaxed) > self.most {
        impl<On> Drop for Back<'_, On> {
        it: &dyn crate::need::Source,
        let (at, len) = (c.next + skip, front.len() + rest.len());
        let (len, most, base) = (short
        let (len, wider) = (self.1.get(), need.next_power_of_two());
        let (len, wider) = (self.mask.load(Relaxed) + 1, end.next_power_of_two());
        let [mut c, other] = [0; 2].map(|_| words.chunk(false, 8).expect("room"));
        let _alone = self.growing.0.lock();
        let all = |len| reserve(len).map(|base| Cells(base, len.into(), len));
        let at = c.next;
        let at = words.take(&mut c, [4], 3) as usize;
        let at = |place: usize| self.base.addr() + 4 * place;
        let back = Back(on, slot);
        let cells = Cells::new(1 << 12, 1 << 14).expect("room");
        let end = next + size;
        let fits = |k: u32| Some((most >> k, most >> k, map(0, mapped(most >> k))?));
        let it = slot(on).0.expect("a task has a source");
        let low = (len / 4).min(1 << 26);
        let low = low && self.asked.0.fetch_add(size, Relaxed) + size < self.low / 2;
        let machine = unsafe { Machine::new(&*Arc::as_ptr(&g), &*Rc::as_ptr(&memory)) };
        let mask = self.mask();
        let memory = Rc::new(Memory::new(less)?);
        let mut limit = libc::rlimit {
        let next = self.next.0[usize::from(low)].fetch_add(size, Relaxed);
        let past = |work: &mut dyn FnMut()| catch_unwind(AssertUnwindSafe(work)).is_err();
        let room = c.room();
        let room = cells.wider(1 << 14).expect("room");
        let short = is_short() && most > FEW;
        let size = need.max(if low { 1 << 10 } else { CHUNK });
        let some = map_few(8 * few).map(|base| Cells(base.cast(), few.into(), most));
        let there = if low {
        let words = Words::new(1 << 20);
        let words = Words::new(1 << 20);
        let zero = |k: usize| room.at(k).get() == 0;
        libc::mmap(
        limit.rlim_cur as usize
        on: &mut On,
        on: &mut On,
        os::ZEROED.unwrap_or(libc::MADV_FREE),
        release(&room.all()[3..5000]);
        return None;
        return;
        Room(unsafe { std::slice::from_raw_parts(self.0, self.1.get()) })
        room.all().iter().for_each(|w| w.set(1));
        room.at(usize::MAX).set(3);
        self.0
        self.end - self.next
        self.first..self.end
        self.mask.load(Relaxed)
        self.most
        self.next - self.first
        slot(on).0 = Some(unsafe {
        slot: fn(&mut On) -> &mut Lent,
        slot: fn(&mut On) -> &mut Lent,
        Some(self.room())
        Some(Tied(Box::new(machine), memory, g))
        some.or_else(|| all(most)).or_else(|| all(few))
        struct Back<'a, On>(&'a mut On, fn(&mut On) -> &mut Lent);
        there.then_some(Chunk {
        to
        true
        unsafe {
        unsafe { AtomicU32::from_ptr(self.base.add(at & self.mask())) }
        unsafe { libc::getrlimit(of, &mut limit) };
        unsafe { libc::madvise(from, whole.len(), how) };
        unsafe { libc::munmap(p, bytes) };
        unsafe { libc::munmap(self.0.cast(), self.1 * size_of::<T>()) };
        unsafe { libc::munmap(self.0.cast(), self.1.get() * 8) };
        unsafe { libc::munmap(self.base.cast(), mapped(self.mask() + 1)) };
        unsafe { self.0.get_unchecked(place & self.0.len().wrapping_sub(1)) }
        unsafe { self.base.add(at & self.mask()).cast::<[u32; 3]>().read() }
        unsafe { self.base.add(at & self.mask()).read() }
        unsafe { self.base.add(at).cast::<[u32; N]>().write(head) };
        unsafe { std::slice::from_raw_parts(self.0, self.1) }
        unsafe { std::slice::from_raw_parts(self.base.add(at & mask), (len % LONGEST) & mask) }
        with(on, unsafe { &*it })
        with: impl FnOnce(&mut On, &dyn crate::need::Source) -> T,
        Words {
        words.take_back(&mut c, 0);
        words[from..to].iter().for_each(|w| w.set(0));
        work(back.0)
        work: impl FnOnce(&mut On) -> T,
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        });
        };
        };
    #[expect(dead_code)] Arc<Globals>,
    #[expect(dead_code)] Rc<Memory>,
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[test]
    #[test]
    #[test]
    (address_space() as u64) < 1 << 46
    (p != libc::MAP_FAILED).then_some(p.cast())
    ) -> T {
    ) -> T {
    );
    // (the machine keeps a borrow of it, which the move of a `Box` would end)
    // SAFETY: a fresh anonymous mapping aliases nothing, and this one replaces none.
    // SAFETY: each caller names memory that it alone holds and may set to zero.
    // SAFETY: it reads a number.
    // SAFETY: the layouts are the same.
    // SAFETY: the layouts are the same.
    /// `slot` finds the place in `on`, which holds the borrow while `work` runs and no longer.
    /// A power of two, less one. So many words are mapped, and as many again, or `LONGEST` if that is less.
    /// A word that is read and written through this alone, once it has been taken.
    /// All at once where address space is free; else a few, and more on need.
    /// All its places.
    /// All that was written into the chunk is taken back, and the pages past so many words are given back.
    /// At most `most` words, a power of two. Unless address space is free, they begin as a few, at an address with
    /// How many words there may be.
    /// low places lie below this
    /// much room behind it, and more are mapped there on need.
    /// next `lay` on this chunk, unless `take` has taken those words: term.rs alone calls it, once for the node in hand.
    /// None: the address space is not to be had.
    /// Room for `need` words or more; `low`: beside the other lists, while there is room.
    /// Room for so many, if it is to be had.
    /// The `len` words from place `at` on.
    /// the first place that no chunk holds, in the low part and above
    /// the words that were asked for in the low part
    /// to how many it may grow
    /// What `with` makes of the borrow and of what holds it. Nothing that the borrow lends gets out.
    /// Whether the places below `end` are there.
    /// Writes `head`, takes it with the `laid` words behind it, and gives its place.
    /// Writes two runs past the first `skip` free words, which stay free until `take`. What it gives is to be dropped before the
    4 * (len + len.min(LONGEST))
    asked: Apart<AtomicUsize>,
    base: *mut u32,
    Box<Machine<'static>>,
    end: usize,
    first: usize,
    fn a_chunk_is_written_within_its_room_alone() {
    fn cells_cut_a_place_to_their_number_and_are_released_to_zero() {
    fn deref(&self) -> &[T] {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn mask(&self) -> usize {
    fn no_chunk_lies_past_the_last_word_and_any_place_may_be_read() {
    fn reach(&self, end: usize) -> bool {
    from.next_multiple_of(page).min(to)..(to / page * page).max(from.next_multiple_of(page).min(to))
    growing: Apart<Mutex<()>>,
    if let Some(how) = os::AHEAD {
    if os::ZEROED.is_none() {
    if p != libc::MAP_FAILED && at != 0 && p != hint {
    if words.is_empty() {
    is_short().then(|| (0..2048).find_map(few))?
    let (from, how) = (
    let [from, to] = [whole.start, whole.end].map(|at| (at - all.start.addr()) / 8);
    let all = words.as_ptr_range();
    let all = words.as_ptr_range();
    let few = |k: usize| map(roomy(first + k)?, bytes);
    let first = (stack_address() >> 20) * 61;
    let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE | there;
    let from = all.start.with_addr(whole.start).cast_mut().cast();
    let gone = if give_back(all.start, whole) {
    let hint = std::ptr::without_provenance_mut(at);
    let most = [libc::RLIMIT_AS, libc::RLIMIT_DATA].map(|of| {
    let p = unsafe {
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
    let there = if at == 0 { 0 } else { os::THERE };
    let whole = pages(all.start.addr(), all.end.addr());
    let whole = pages(all.start.addr(), all.end.addr());
    low: usize,
    map(0, len.checked_mul(size_of::<T>())?).map(<*mut u8>::cast)
    mask: AtomicUsize,
    most: usize,
    most[0].min(most[1])
    next: Apart<[AtomicUsize; 2]>,
    next: usize,
    pages.is_empty() || unsafe { libc::madvise(from, pages.len(), how) } == 0
    pub const AHEAD: Option<i32> = None;
    pub const AHEAD: Option<i32> = Some(libc::MADV_POPULATE_WRITE);
    pub const THERE: i32 = 0;
    pub const THERE: i32 = libc::MAP_FIXED_NOREPLACE;
    pub const ZEROED: Option<i32> = None;
    pub const ZEROED: Option<i32> = Some(libc::MADV_DONTNEED);
    pub fn all(self) -> &'h [Cell<u64>] {
    pub fn at(self, place: usize) -> &'h Cell<u64> {
    pub fn cell(&self, at: usize) -> &AtomicU32 {
    pub fn chunk(&self, low: bool, need: usize) -> Option<Chunk> {
    pub fn get(&self, at: usize, len: usize) -> &[u32] {
    pub fn lay(&self, c: &Chunk, skip: usize, front: &[u32], rest: &[u32]) -> &[u32] {
    pub fn lend<On, T>(
    pub fn most(&self) -> usize {
    pub fn new(few: usize, most: usize) -> Option<Cells> {
    pub fn new(g: Arc<Globals>, less: u32) -> Option<Tied> {
    pub fn new(most: usize) -> Words {
    pub fn places(&self) -> Range<usize> {
    pub fn room(&self) -> Room<'_> {
    pub fn room(&self) -> usize {
    pub fn take<const N: usize>(&self, c: &mut Chunk, head: [u32; N], laid: usize) -> u32 {
    pub fn take_back(&self, chunk: &mut Chunk, kept: usize) {
    pub fn taken(&self) -> usize {
    pub fn three(&self, at: usize) -> [u32; 3] {
    pub fn wider(&self, need: usize) -> Option<Room<'_>> {
    pub fn with<On, T: 'static>(
    pub fn with<R>(&mut self, f: impl for<'a> FnOnce(&mut Machine<'a>) -> R) -> R {
    pub fn word(&self, at: usize) -> u32 {
    reserve(len).map(|base| Table(base, len))
    type Target = [T];
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) }
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) }
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use super::*;
    usize::try_from((1u64 << 45) + ((k as u64 % 2048) << 35)).ok()
    words[..from]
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
    };
    };
#[cfg(all(target_os = "linux", not(antt_any_unix)))]
#[cfg(not(all(target_os = "linux", not(antt_any_unix))))]
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[inline(always)]
#[inline(always)]
#[repr(align(128))]
);
// Copyright 2026 Anthropic PBC
// SAFETY: `ids!` makes it so.
// SAFETY: chunks are disjoint, a place is handed to others only after its run was written, and cells are atomic.
// SAFETY: it holds atomics.
// SAFETY: it is so.
// SAFETY: it owns its mapping, and a `Room` cannot leave the thread that borrows it.
// SAFETY: it owns its mapping.
// SAFETY: it owns its mapping.
// SAFETY: the machine and the memory, which it alone borrows, move together; the tables are `Sync`. No clone of an `Rc` that
// SAFETY: the same.
// SAFETY: the same.
// SPDX-License-Identifier: Apache-2.0
// they hold outlives a call of `with` outside them: those that are handed out stay in this crate, on the stack.
//! borrow that is lent to it for a call.
//! The one file with `unsafe`: memory that is mapped and committed as it is needed, a machine kept with what it borrows, and a
///
/// # Safety
/// # Safety
/// A borrow of them, in which a place is cut to their number.
/// A borrow that is handed to a value which lives longer, for the time of one call.
/// A machine, kept together with what it borrows, which is dropped after it.
/// A part of [`Words`] that one thread may write.
/// A zeroed table whose pages are committed as they are touched.
/// All zeros is a value of the type, which threads may share.
/// An address with much room behind it, at which so many bytes are mapped, if address space is not free.
/// An array of `u32` that threads extend, each through a [`Chunk`] of its own. A word is written before anyone else
/// Asks for the pages at once, which are about to be written. (An older system refuses, and nothing is lost.)
/// learns its place, and not again unless no one else has, or it is a cell, which is used atomically.
/// One of 2,048 addresses that lie 32 GiB apart. None at 32 bits.
/// pages asked for ahead.
/// Sets the words to zero, and gives their whole pages back.
/// The bytes that are mapped for so many words.
/// The bytes that the process may map: of address space, or of data if that is less.
/// The longest run.
/// The same in bytes, at the address `at` and nowhere else, unless that is 0.
/// The type is `repr(transparent)` over `u32`.
/// The whole pages between two addresses.
/// were zero before.
/// What Linux alone offers: a mapping at one address or none, pages that read as zero once they are given back, and
/// What threads write, on cache lines of its own.
/// Whether the process may map less than 64 TiB.
/// Whether these pages of the memory to which `among` points were given back. On Linux they then read as zero; elsewhere only if they
/// Words for one thread at a time, zero at first; a power of two of them, and how many they may come to.
/// Words read as a type that is one word.
/// Zeroed address space for `len` values of `T`, if there is so much.
const CHUNK: usize = 1 << 16;
const FEW: usize = 1 << 19;
fn give_back<T>(among: *const T, pages: Range<usize>) -> bool {
fn is_short() -> bool {
fn map(at: usize, bytes: usize) -> Option<*mut u8> {
fn map_few(bytes: usize) -> Option<*mut u8> {
fn mapped(len: usize) -> usize {
fn pages(from: usize, to: usize) -> Range<usize> {
fn reserve<T>(len: usize) -> Option<*mut T> {
fn roomy(k: usize) -> Option<usize> {
impl Cells {
impl Chunk {
impl Drop for Cells {
impl Drop for Words {
impl Lent {
impl Tied {
impl Words {
impl<'h> Room<'h> {
impl<T: Atomic> std::ops::Deref for Table<T> {
impl<T> Drop for Table<T> {
mod os {
mod os {
mod tests {
pub const LONGEST: usize = 1 << 23;
pub fn address_space() -> usize {
pub fn as_words<T: Word>(w: &[T]) -> &[u32] {
pub fn commit(words: &[Cell<u64>]) {
pub fn release(words: &[Cell<u64>]) {
pub fn words_as<T: Word>(w: &[u32]) -> &[T] {
pub fn zeroed<T: Atomic>(len: usize) -> Option<Table<T>> {
pub struct Apart<T>(pub T);
pub struct Cells(*mut Cell<u64>, Cell<usize>, usize);
pub struct Chunk {
pub struct Lent(Option<*const (dyn crate::need::Source + 'static)>);
pub struct Room<'h>(&'h [Cell<u64>]);
pub struct Table<T>(*mut T, usize);
pub struct Tied(
pub struct Words {
pub unsafe trait Atomic {}
pub unsafe trait Word: Copy {}
unsafe impl Atomic for AtomicU64 {}
unsafe impl Send for Cells {}
unsafe impl Send for Tied {}
unsafe impl Send for Words {}
unsafe impl Sync for Words {}
unsafe impl Word for crate::term::Level {}
unsafe impl Word for crate::term::Name {}
unsafe impl Word for crate::term::Tm {}
unsafe impl<T: Atomic> Send for Table<T> {}
unsafe impl<T: Atomic> Sync for Table<T> {}
use crate::globals::Globals;
use crate::limit::{Limit, limit, stack_address};
use crate::machine::{Machine, Memory};
use std::cell::Cell;
use std::ops::Range;
use std::rc::Rc;
use std::sync::atomic::Ordering::{Relaxed, Release};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize};
use std::sync::{Arc, Mutex};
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
}
}
}
}
}
