


















































































                return false;
            (tail.iter().zip(at + N..)).for_each(|(&word, k)| self.base.add(k).write(word));
            -1,
            .filter(|_| how != MADV_POPULATE_WRITE)
            .or_else(|| (2 * u32::from(short)..most.ilog2()).find_map(fits))
            .step_by(step)
            .try_update(Relaxed, Relaxed, |all| fits(all).then_some(all + words)))
            .unwrap_or_else(|| limit(Limit::Memory));
            // SAFETY: the caller's.
            0,
            asked: AtomicUsize::new(0),
            base: base.cast(),
            base: self.0,
            bytes,
            end <= self.low
            end,
            flags,
            g.rooms.fetch_sub(words, Relaxed);
            growing: Mutex::default(),
            hint,
            if wider > self.most || map(from, mapped(wider) - mapped(len)).is_none() {
            let from = self.base.addr() + mapped(len);
            libc::PROT_READ | libc::PROT_WRITE,
            low,
            mark: next,
            mask: AtomicUsize::new(len - 1),
            mask: self.1 - 1,
            most,
            next,
            next: Apart([AtomicUsize::new(low), AtomicUsize::new(8)]),
            of: PhantomData,
            return None;
            return None;
            rlim_cur: 0,
            rlim_max: 0,
            self.base.add(at).cast::<[u32; N]>().write(*head);
            self.mask.store(wider - 1, Release);
            self.reach(end)
            unsafe { at.byte_add(k * page).write_bytes(0, page) };
            }
        &mut self.0.meter
        &self.window(place)[0]
        (g.rooms
        (self.mark..self.next).contains(&at)
        )
        .chain(&words[gone..])
        .for_each(|w| w.set(0));
        .iter()
        .ok()?;
        // (a request that is refused moves `next` too, which must not wrap at 32 bits)
        // SAFETY: `mapped` maps 2¹⁴ words past all that `get` reaches, and the writers' callers see to it that it is not being written.
        // SAFETY: as above.
        // SAFETY: at..c.next lies in that part, which is mapped.
        // SAFETY: every such range is mapped, and the writers' callers see to it that it is not written meanwhile.
        // SAFETY: it changes no content.
        // SAFETY: it is mapped and aligned, and the rest is the caller's.
        // SAFETY: it is mapped, and the rest is the caller's.
        // SAFETY: it was made just now, by a system that took the address for a hint.
        // SAFETY: it writes to `limit` alone.
        // SAFETY: neither moves, both outlive the machine, and no borrow of them leaves `with`.
        // SAFETY: the caller's.
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        // SAFETY: the mapping is this value's own, and no borrow of it is left.
        // SAFETY: the mapping lives as long as `self`, and all zeros is such a value.
        // SAFETY: the mapping lives as long as the borrow, and all zeros is a value.
        // SAFETY: the same.
        // SAFETY: the same.
        // SAFETY: the same.
        // SAFETY: the same.
        // SAFETY: the same; the place is cut to the room, and a window more is mapped.
        // SAFETY: the test's.
        0
        0
        _mm_prefetch::<_MM_HINT_T0>(_at.cast())
        among.with_addr(pages.start).cast_mut().cast(),
        assert!(c.since_mark(at));
        assert!(len.is_power_of_two());
        assert!(N + tail.len() <= c.room() && c.end <= self.mask() + 1);
        assert!(place <= self.mask);
        at as u32
        c.next = at + N + tail.len();
        f(&mut self.0)
        fetch(self.0);
        for k in (0..len / page)
        from
        give_back(self.base, pages(at(chunk.next), at(chunk.end)));
        if len < wider {
        if self.next.0[usize::from(low)].load(Relaxed) > self.most {
        it.as_ptr().addr().wrapping_sub(self.base.addr()) / 8
        let (len, most, base) = (short.then(|| (0..2048).find_map(few)).flatten())
        let (len, wider) = (self.mask.load(Relaxed) + 1, end.next_power_of_two());
        let (page, step) = (super::page(), if how == MADV_FREE { 2 } else { 1 });
        let _alone = self.growing.lock();
        let at = c.next;
        let at = |place: usize| self.base.addr() + 4 * place;
        let bits = if words as u64 > 1 << 32 { 47 } else { 63 };
        let end = next + size;
        let few = |k: usize| Some((FEW, most, map(roomy(first + k)?, mapped(FEW))?));
        let first = (stack_address() >> 20) * 61;
        let fits = |all: usize| words <= 1 << 20 || (all + words) as u64 <= space / 2 / 14;
        let fits = |k: u32| Some((most >> k, most >> k, map(0, mapped(most >> k))?));
        let low = (len / 4).min(1 << 23);
        let low = low && self.asked.fetch_add(size, Relaxed) + size < self.low / 2;
        let machine = unsafe { Machine::new(&*Arc::as_ptr(&g), &*std::ptr::from_ref(&*memory)) };
        let mask = self.mask();
        let mask = self.mask();
        let mut limit = libc::rlimit {
        let mut other = Tied::new(self.2.clone(), words)?;
        let next = self.next.0[usize::from(low)].fetch_add(size, Relaxed);
        let size = need.max(if low { 1 << 10 } else { CHUNK });
        let Some(memory) = Memory::new(words).map(Box::new) else {
        let space = (address_space() as u64).min(1 << bits);
        let there = if low {
        libc::mmap(
        limit.rlim_cur as usize
        Near(self.base.wrapping_add(at & mask), mask, PhantomData)
        os::ZEROED.unwrap_or(libc::MADV_FREE),
        reserve(len + size_of::<Window>() / 8).map(|base| Cells(base, len))
        return None;
        Room {
        self.2.rooms.fetch_sub(self.3, Relaxed);
        self.asked.load(Relaxed)
        self.end - self.next
        self.mark = self.next;
        self.mask.load(Relaxed)
        self.next = self.mark;
        self.next.0[0].load(Relaxed)
        self.next.0[0].load(Relaxed) >= 1 << 31
        self.window(place)
        Some(other)
        Some(Tied(Box::new(machine), memory, g, words))
        std::mem::swap(&mut other.0.pen, &mut self.0.pen);
        there.then_some(Chunk {
        to
        true
        unsafe {
        unsafe { &*self.base.add(place & self.mask).cast() }
        unsafe { (*limit).rlim_cur = RLIM_INFINITY };
        unsafe { AtomicU32::from_ptr(self.base.add(at & self.mask())) }
        unsafe { libc::getrlimit(resource, &mut limit) };
        unsafe { libc::madvise(from, whole.len(), how) };
        unsafe { libc::munmap(p, bytes) };
        unsafe { libc::munmap(self.0.cast(), self.1 * 8 + size_of::<Window>()) };
        unsafe { libc::munmap(self.0.cast(), self.1 * size_of::<T>()) };
        unsafe { libc::munmap(self.base.cast(), mapped(self.mask() + 1)) };
        unsafe { self.0.add(k % 16).read() }
        unsafe { self.base.add(at & self.mask()).read() }
        unsafe { self.base.add(at & self.mask()).write(word) }
        unsafe { self.cell(at) }
        unsafe { self.mend(c, at, word) }
        unsafe { self.push(c, head, tail) }
        unsafe { self.recycle(c) }
        unsafe { std::slice::from_raw_parts(self.0, self.1) }
        unsafe { std::slice::from_raw_parts(self.0.add(k % 16), (len % LONGEST) & self.1) }
        unsafe { std::slice::from_raw_parts(self.base, self.mask + 1) }
        unsafe { std::slice::from_raw_parts(self.base.add(at & mask), (len % LONGEST) & mask) }
        use std::arch::x86_64::{_MM_HINT_T0, _mm_prefetch};
        Words {
        Words::begin(most, is_short() && most > FEW)
        words[from..to].iter().for_each(|w| w.set(0));
        {
        }
        }
        }
        }
        }
        }
        } else {
        })
        };
        };
        };
    #[cfg(target_arch = "x86_64")]
    #[cfg(test)]
    #[expect(dead_code)] Box<Memory>,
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
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline]
    (address_space() as u64) < 1 << 46
    (p != libc::MAP_FAILED).then_some(p.cast())
    );
    // SAFETY: a fresh anonymous mapping aliases nothing, and this one replaces none.
    // SAFETY: a hint, which reads nothing.
    // SAFETY: each caller names memory that it alone holds and may set to zero.
    // SAFETY: it reads a number.
    // SAFETY: the layouts are the same.
    // SAFETY: the layouts are the same.
    ///
    ///
    ///
    /// # Safety
    /// # Safety
    /// # Safety
    /// # Safety
    /// A power of two, less one. So many words are mapped, as many again, or `LONGEST` if that is less, and 2¹⁴ more.
    /// All places are given that 31 bits can name.
    /// Another over the same tables, which takes this one's room among the terms.
    /// At most `most` words, a power of two. Unless address space is free, they begin as a few, at an address with
    /// From a place that needs no cutting, unless the caller is wrong.
    /// Gives back the pages of a chunk's free part.
    /// low places lie below this
    /// more than half of it. For a heap past 2³² words it counts as 128 TiB at most, which is what systems give.
    /// much room behind it, and more are mapped there on need.
    /// No one reads it meanwhile, or holds a borrow of it.
    /// No one reads that part, or holds a borrow of it.
    /// No one reads the chunk's free part, or holds a borrow of it.
    /// No place has been given from here on.
    /// None: the address space is not to be had.
    /// Of pages that are free to be taken, every other one is.
    /// Room for `need` words or more; `low`: beside the other lists, while there is room.
    /// The `len` words from place `at` on.
    /// The `len` words from the k-th on.
    /// the first place that no chunk holds, in the low part and above
    /// the words of its heap
    /// the words that were asked for in the low part
    /// their number, less one
    /// to how many it may grow
    /// what was written from here on may be taken back
    /// Where the window begins.
    /// Whether the places below `end` are there.
    /// While the borrow lasts, and once others know its place, the word is used in this way alone.
    /// With a heap of so many words. None: the address space is not to be had, or the session's machines would take
    /// Writes `head` and `tail`, and gives the place of `head`.
    /// Writes a word again.
    4 * (len + len.min(LONGEST) + (1 << 14))
    all.min(written)
    Arc<Globals>,
    asked: AtomicUsize,
    base: *const Cell<u64>,
    base: *mut u32,
    Box<Machine<'static>>,
    end: usize,
    fetch(std::ptr::from_ref(it));
    fn begin(most: usize, short: bool) -> Words {
    fn deref(&self) -> &[T] {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn link(&self, at: usize) -> &AtomicU32 {
    fn mask(&self) -> usize {
    fn mended(&self, c: &mut Chunk, at: usize, word: u32) {
    fn pushed<const N: usize>(&self, c: &mut Chunk, head: &[u32; N], tail: &[u32]) -> u32 {
    fn reach(&self, end: usize) -> bool {
    fn recycled(&self, c: &mut Chunk) {
    fn window(self, place: usize) -> &'h Window {
    from.next_multiple_of(page).min(to)..(to / page * page).max(from.next_multiple_of(page).min(to))
    growing: Mutex<()>,
    if let Some(how) = os::AHEAD {
    if os::ZEROED.is_none() {
    if p != libc::MAP_FAILED && at != 0 && p != hint {
    let (from, how) = (
    let [all, written] = [libc::RLIMIT_AS, libc::RLIMIT_DATA].map(|resource| {
    let [from, to] = [whole.start, whole.end].map(|at| (at - all.start.addr()) / 8);
    let all = words.as_ptr_range();
    let all = words.as_ptr_range();
    let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE | there;
    let from = all.start.with_addr(whole.start).cast_mut().cast();
    let gone = if give_back(all.start, whole) {
    let hint = std::ptr::without_provenance_mut(at);
    let p = unsafe {
    let page = page();
    let there = if at == 0 { 0 } else { os::THERE };
    let whole = pages(all.start.addr(), all.end.addr());
    let whole = pages(all.start.addr(), all.end.addr());
    low: usize,
    map(0, len.checked_mul(size_of::<T>())?).map(<*mut u8>::cast)
    mark: usize,
    mask: AtomicUsize,
    mask: usize,
    most: usize,
    next: Apart<[AtomicUsize; 2]>,
    next: usize,
    of: PhantomData<&'h Cell<u64>>,
    pages.is_empty() || unsafe { libc::madvise(from, pages.len(), how) } == 0
    pub const AHEAD: Option<i32> = None;
    pub const AHEAD: Option<i32> = Some(libc::MADV_POPULATE_WRITE);
    pub const MAP_NORESERVE: c_int = 0;
    pub const THERE: i32 = 0;
    pub const THERE: i32 = libc::MAP_FIXED_NOREPLACE;
    pub const ZEROED: Option<i32> = None;
    pub const ZEROED: Option<i32> = Some(libc::MADV_DONTNEED);
    pub fn all(self) -> &'h [Cell<u64>] {
    pub fn another(&mut self, words: usize) -> Option<Tied> {
    pub fn at(self, place: usize) -> &'h Cell<u64> {
    pub fn chunk(&self, low: bool, need: usize) -> Option<Chunk> {
    pub fn ended(&self) -> bool {
    pub fn fetch(self) {
    pub fn from(self, place: usize) -> &'h Window {
    pub fn get(&self, at: usize, len: usize) -> &[u32] {
    pub fn low_taken(&self) -> usize {
    pub fn mark(&mut self) {
    pub fn meter(&mut self) -> &mut Meter {
    pub fn near(&self, at: usize) -> Near<'_> {
    pub fn new(g: Arc<Globals>, words: usize) -> Option<Tied> {
    pub fn new(len: usize) -> Option<Cells> {
    pub fn new(most: usize) -> Words {
    pub fn place(self, it: &Window) -> usize {
    pub fn room(&self) -> Room<'_> {
    pub fn room(&self) -> usize {
    pub fn run(self, k: usize, len: usize) -> &'a [u32] {
    pub fn since_mark(&self, at: usize) -> bool {
    pub fn take_back(&mut self) {
    pub fn top(&self) -> usize {
    pub fn with<R>(&mut self, f: impl for<'a> FnOnce(&mut Machine<'a>) -> R) -> R {
    pub fn word(&self, at: usize) -> u32 {
    pub fn word(self, k: usize) -> u32 {
    pub unsafe fn cell(&self, at: usize) -> &AtomicU32 {
    pub unsafe fn getrlimit(_: __rlimit_resource_t, limit: *mut rlimit) -> c_int {
    pub unsafe fn madvise(at: *mut c_void, len: usize, how: c_int) -> c_int {
    pub unsafe fn mend(&self, c: &mut Chunk, at: usize, word: u32) {
    pub unsafe fn push<const N: usize>(&self, c: &mut Chunk, head: &[u32; N], tail: &[u32]) -> u32 {
    pub unsafe fn recycle(&self, chunk: &mut Chunk) {
    pub use ::libc::*;
    reserve(len).map(|base| Table(base, len))
    type Target = [T];
    unsafe {
    unsafe { libc::sysconf(libc::_SC_PAGESIZE) as usize }
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) }
    unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) }
    usize,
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
#[cfg(miri)]
#[cfg(not(all(target_os = "linux", not(antt_any_unix))))]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
#[derive(Default)]
#[inline(always)]
#[inline(always)]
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
// SAFETY: the machine and the memory, which it alone borrows, move together; the tables are `Sync`.
// SAFETY: the same.
// SAFETY: the same.
// SPDX-License-Identifier: Apache-2.0
//! The file with the `unsafe` code, four calls of which term.rs answers for: memory that is reserved whole and committed as it is touched.
///
/// # Safety
/// # Safety
/// A borrow of them, in which a place is cut to their number.
/// A machine, kept together with what it borrows, which is dropped after it.
/// A part of [`Words`] that one thread may write.
/// A place in [`Words`]. Its readers take `k` modulo 16, so they go at most 15 words past what `get` reaches.
/// A zeroed table whose pages are committed as they are touched.
/// All zeros is a value of the type, which threads may share.
/// An array of `u32` that threads extend, each through a [`Chunk`] of its own. A word is written before anyone else
/// Asks for the pages at once, which are about to be written. (An older system refuses, and nothing is lost.)
/// For the tests, in which Miri judges each call.
/// learns its place, and not again unless no one else has; but for [`Words::cell`]s, which are atomic from then on.
/// Miri has not these three: what the system may do is done here.
/// One of 2,048 addresses that lie 32 GiB apart. None at 32 bits.
/// only if they were zero before.
/// pages asked for ahead.
/// Sets the words to zero, and gives their whole pages back.
/// So many words of a room, and of what is mapped past its end, that no `u16` lies outside.
/// The bytes that are mapped for so many words.
/// The bytes that the process may map, or those that it may write if they are fewer.
/// The longest run.
/// The same in bytes, at the address `at` and nowhere else, unless that is 0.
/// The type is `repr(transparent)` over `u32`.
/// The whole pages between two addresses.
/// What Linux alone offers: a mapping at one address or none, pages that read as zero once they are given back, and
/// What threads write, on cache lines of its own.
/// Whether the process may map less than 64 TiB.
/// Whether they were given back, of the memory to which `among` points. On Linux they then read as zero; elsewhere
/// Words for one thread at a time, zero at first; a power of two of them.
/// Words read as a type that is one word.
/// Zeroed address space for `len` values of `T`, if there is so much.
const CHUNK: usize = 1 << 16;
const FEW: usize = 1 << 19;
fn fetch<T>(_at: *const T) {
fn give_back<T>(among: *const T, pages: Range<usize>) -> bool {
fn map(at: usize, bytes: usize) -> Option<*mut u8> {
fn mapped(len: usize) -> usize {
fn page() -> usize {
fn pages(from: usize, to: usize) -> Range<usize> {
fn reserve<T>(len: usize) -> Option<*mut T> {
fn roomy(k: usize) -> Option<usize> {
impl Cells {
impl Chunk {
impl Drop for Cells {
impl Drop for Tied {
impl Drop for Words {
impl Tied {
impl Words {
impl Words {
impl<'a> Near<'a> {
impl<'h> Room<'h> {
impl<T: Atomic> std::ops::Deref for Table<T> {
impl<T> Drop for Table<T> {
mod libc {
mod os {
mod os {
mod tests;
pub const LONGEST: usize = 1 << 23;
pub fn address_space() -> usize {
pub fn as_words<T: Word>(w: &[T]) -> &[u32] {
pub fn commit(words: &[Cell<u64>]) {
pub fn is_short() -> bool {
pub fn prefetch<T>(it: &T) {
pub fn release(words: &[Cell<u64>]) {
pub fn words_as<T: Word>(w: &[u32]) -> &[T] {
pub fn zeroed<T: Atomic>(len: usize) -> Option<Table<T>> {
pub struct Apart<T>(pub T);
pub struct Cells(*mut Cell<u64>, usize);
pub struct Chunk {
pub struct Near<'a>(*const u32, usize, PhantomData<&'a Words>);
pub struct Room<'h> {
pub struct Table<T>(*mut T, usize);
pub struct Tied(
pub struct Words {
pub type Window = [Cell<u64>; 1 << 16];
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
use crate::limit::{Limit, Meter, limit, stack_address};
use crate::machine::{Machine, Memory};
use std::cell::Cell;
use std::marker::PhantomData;
use std::ops::Range;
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
}
}
}
}
}
