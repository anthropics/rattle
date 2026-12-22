






































            "AppendVec of a zero-sized type"
            "Reader::slice({start}..{end}) with a snapshot of {}",
            "Writer::publish_to({n}): published {len}, written {}",
            "Writer::slice({start}..{end}) with {} written",
            "Writer::truncate({n}): published {len}, written {}",
            .checked_add(xs.len())
            .checked_mul(std::mem::size_of::<T>())
            .ensure_writable((i + 1) * std::mem::size_of::<T>())
            .ensure_writable(end * std::mem::size_of::<T>())
            .filter(|&e| e <= self.cap)
            .map_err(|errno| Full::Commit { errno })?;
            .map_err(|errno| Full::Commit { errno })?;
            .ok_or(Full::Capacity { cap: self.cap })?;
            .ok_or(ReserveError::TooLarge)?;
            .region
            .region
            _owns: PhantomData,
            buf,
            buf,
            buf: self.buf,
            cap,
            cap,
            len <= n && n <= self.used,
            len <= n && n <= self.used,
            len: Cell::new(self.len()),
            len: Published(AtomicUsize::new(0)),
            live: false,
            out_of_bounds("AppendVec::get", i, len);
            out_of_bounds("Reader::get", i, self.len.get());
            out_of_bounds("Writer::get", i, self.used);
            region,
            return Err(Full::Capacity { cap: self.cap });
            return Ok(first);
            self.len.get()
            self.len.set(self.vec.len());
            self.used
            self.used
            self.used
            self.vec.len.0.store(n, Ordering::Release);
            start <= end && end <= self.used,
            start <= end && self.covers(end),
            std::mem::size_of::<T>() > 0,
            std::ptr::copy_nonoverlapping(xs.as_ptr(), self.buf.as_ptr().add(first), xs.len())
            used: 0,
            vec: Arc::clone(&vec),
            vec: Arc::clone(self),
        &self.vec
        &self.vec
        );
        );
        );
        );
        );
        // (constructed once, not Clone, &mut here), so no other thread writes it.
        // Acquire; the writer wrote slot i before its Release store of a len > i and never
        // and writable memory; nobody else writes below used while &self is borrowed (pushes
        // be reading it — readers stay below a published len —; and self is the only Writer
        // held it before — whatever handed it over (a mutex, a channel, a spawn) ordered those
        // initialized, immutable from now on, inside the mapping the Arc keeps alive for at
        // least as long as &self; see Reader::get.
        // length loaded with Acquire (in reader/refresh/now) by this thread or by one that then sent
        // need &mut self; no other Writer exists); T: Copy so the slice is plain initialized data.
        // overlap (xs is a safe slice the caller holds; the tail is reachable only through self).
        // Release: every slot write below n happens-before any Acquire load that sees this value
        // reservation (len <= cap), and not being written.
        // SAFETY: (the read side's canonical argument) i < self.len, a value of the published
        // SAFETY: as push, for the slots first..end: inside the reservation (end <= cap),
        // SAFETY: as Reader::get (the canonical argument), with len loaded here.
        // SAFETY: i < cap, so the slot is inside the reservation, and ensure_writable made it
        // SAFETY: i < used <= cap: written through this Writer, on this thread or on one that
        // SAFETY: start..end ⊆ 0..len, a published length acquired as for `get`: the slots are
        // SAFETY: start..end ⊆ 0..used: every slot written by this writer, inside the reservation
        // this Reader — itself a synchronizing edge, so the read happens-after that
        // writable, at or above len, written by the one writer; source and destination cannot
        // writable; i >= len (used never drops below len: truncate asserts it), so no reader can
        // writes a slot below a published len again; so the slot is initialized, within the
        // writes before this read; nobody else writes it.
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        debug_assert!(now >= self.len.get());
        if i >= len {
        if i >= self.cap {
        if i >= self.len.get() && i >= self.now() {
        if i >= self.used {
        if n > len {
        if self.live {
        if xs.is_empty() {
        let buf = region.start().cast::<T>();
        let bytes = cap
        let end = first
        let first = self.used;
        let i = self.used;
        let len = self.len();
        let len = self.published();
        let len = self.published();
        let now = self.vec.len();
        let region = reserve::Region::reserve(bytes, std::mem::align_of::<T>())?;
        let vec = Arc::new(AppendVec {
        let writer = Writer {
        n <= self.len.get() || n <= self.now()
        Ok((vec, writer))
        Ok(first)
        Ok(i)
        Reader {
        Reader { live, ..self }
        self.cap
        self.cap
        self.len() == 0
        self.len.0.load(Ordering::Acquire)
        self.len.get()
        self.len.get()
        self.len.get() == 0
        self.len.set(now);
        self.publish_to(self.used);
        self.used
        self.used = end;
        self.used = i + 1;
        self.used = n;
        self.vec
        self.vec
        self.vec.len.0.load(Ordering::Relaxed)
        unsafe {
        unsafe { self.buf.as_ptr().add(i).read() }
        unsafe { self.buf.as_ptr().add(i).read() }
        unsafe { self.buf.as_ptr().add(i).read() }
        unsafe { self.buf.as_ptr().add(i).write(x) };
        unsafe { std::slice::from_raw_parts(self.buf.as_ptr().add(start), end - start) }
        unsafe { std::slice::from_raw_parts(self.buf.as_ptr().add(start), end - start) }
        }
        }
        }
        }
        }
        }
        }
        }
        });
        };
        };
    #[cfg(test)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// (no push can happen while the borrow lives: both take `self`).
    /// [`publish`]: Writer::publish
    /// `Reader<&'long X>` to read after it died. (The kernel's element types carry no lifetimes;
    /// A snapshot reader: the published length is loaded once, here, and `get` is then one
    /// Append `x` to the unpublished tail; its index. Visible to readers after [`publish`].
    /// Append every element of `xs`; the index of the first.
    /// compare and one load. Refresh it ([`Reader::refresh`]) to see later publications.
    /// Forget the unpublished slots from `n` on: the next push writes slot `n`. Never below
    /// If `end > self.now()` or `start > end`.
    /// If `end > used` or `start > end`.
    /// If `i >= self.now()` — for a reader that is not live, also when the slot has been published since: refresh first.
    /// If `i >= used`.
    /// If `i` is not below the published length.
    /// If `n` is below the published length or above what was written.
    /// If `n` is below what is already published or above what is written.
    /// index readable before stays readable.
    /// INVARIANT in `T` (`fn(T) -> T`), as a `Cell<T>` is: the `Writer` writes `T`s into storage
    /// it looks again at what is published before it refuses an index
    /// keeps the mapping alive
    /// keeps the mapping alive (and is where `len` is published); invariant in `T` through it
    /// Make everything written so far visible to readers.
    /// Make the slots below `n` visible to readers, keeping `[n, used)` unpublished (a prefix
    /// Reserve `cap` slots (address space only: memory is committed as slots are written) and
    /// return the vector, shareable, with its one writer.
    /// shrunk to `Writer<&'short X>` by covariance could publish a short-lived reference for a
    /// Slot `i` of what this writer has written, published or not.
    /// Slot `i`, below the snapshot.
    /// Slots `start..end` of what this writer has written, published or not, borrowed in place
    /// Slots `start..end`, all below the snapshot, borrowed in place.
    /// Slots published (a plain read of what this writer itself last stored).
    /// Slots published: everything below is immutable and readable.
    /// Slots reserved.
    /// Slots written (published or not).
    /// slots written so far (published or not): `len <= used <= cap`
    /// start of the reservation: `cap` slots of `T`, never moved or freed while `self` lives
    /// Take a new snapshot of the published length (Acquire). Lengths only grow, so every
    /// that is final while the tail above it may still be truncated).
    /// the published length, and no memory is returned.
    /// The published slot `i` (the crate's tests; antt reads through [`Reader`] and [`Writer`]).
    /// the readers read back at the type the vector was made with, so a `Writer<&'long X>`
    /// The snapshot's length, after a live reader has taken a new snapshot.
    /// The snapshot's length: slots below it are readable through this reader.
    /// The vector this writes (to hand out readers from the writing side).
    /// the vector's `buf` and `cap`, copied so that a fetch is pointer-plus-index with no hop
    /// the vector's `buf`, copied: a fetch is one compare against `len` and one load
    /// this keeps the crate sound for any `T`.)
    /// This reader, following what is published from now on if `live`.
    /// through the `Arc` (the driver's checks read through the writer: docs/parallelism.md)
    /// Whether the first `n` entries can be read.
    _owns: PhantomData<fn(T) -> T>,
    buf: NonNull<T>,
    buf: NonNull<T>,
    buf: NonNull<T>,
    cap: usize,
    cap: usize,
    Capacity { cap: usize },
    Commit { errno: i32 },
    len: Cell<usize>,
    len: Published,
    live: bool,
    panic!("{what}({i}) with {len} readable")
    pub fn capacity(&self) -> usize {
    pub fn capacity(&self) -> usize {
    pub fn covers(&self, n: usize) -> bool {
    pub fn extend_from_slice(&mut self, xs: &[T]) -> Result<usize, Full> {
    pub fn get(&self, i: usize) -> T {
    pub fn get(&self, i: usize) -> T {
    pub fn get(&self, i: usize) -> T {
    pub fn is_empty(&self) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn len(&self) -> usize {
    pub fn len(&self) -> usize {
    pub fn live(self, live: bool) -> Reader<T> {
    pub fn now(&self) -> usize {
    pub fn publish(&mut self) {
    pub fn publish_to(&mut self, n: usize) {
    pub fn published(&self) -> usize {
    pub fn push(&mut self, x: T) -> Result<usize, Full> {
    pub fn reader(self: &Arc<Self>) -> Reader<T> {
    pub fn refresh(&mut self) {
    pub fn slice(&self, start: usize, end: usize) -> &[T] {
    pub fn slice(&self, start: usize, end: usize) -> &[T] {
    pub fn truncate(&mut self, n: usize) {
    pub fn used(&self) -> usize {
    pub fn vec(&self) -> &Arc<AppendVec<T>> {
    pub fn vec(&self) -> &Arc<AppendVec<T>> {
    pub fn with_capacity(cap: usize) -> Result<(Arc<AppendVec<T>>, Writer<T>), ReserveError> {
    region: reserve::Region,
    used: usize,
    vec: Arc<AppendVec<T>>,
    vec: Arc<AppendVec<T>>,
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
#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]
#[cfg(test)]
#[cold]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[inline(never)]
#[repr(align(128))]
// be sent and shared. `T` is invariant (`_owns`), so what is read back has exactly the type —
// Copyright 2026 Anthropic PBC
// lifetimes included — of what was written.
// moves the right to write with it (it is the only one).
// raw pointer is a copy of the vector's own.
// read published slots — immutable `T: Copy` values written-before (Release/Acquire on `len`)
// SAFETY: `AppendVec<T>` owns its reservation and plain `T: Copy` values; moving it to another
// SAFETY: a Reader reads only published, immutable slots of a Sync vector it keeps alive; the
// SAFETY: a Writer is plain data plus an Arc to a Sync vector; the raw pointer is a copy of the
// SAFETY: the only interior mutation is (a) the writer's slot writes above `len`, reached
// SPDX-License-Identifier: Apache-2.0
// thread moves nothing thread-affine.
// through the one `Writer` (below), and (b) the atomic `len`; a `&AppendVec<T>` lets a thread
// vector's own and is used only under the protocol above. Moving the writer to another thread
// — and nothing else. So sharing `&AppendVec<T>` across threads is sound when `T` itself may
//!
//! `Clone` — writes slots at positions `len..` and then PUBLISHES a new `len` with a Release
//! and it has nothing to do with vectors.
//! Append-only vectors of FIXED capacity that exactly one thread appends to while any number
//! here only because it too needs `unsafe`, which its caller antt-text forbids. The kernel does not call it,
//! never moves them ([`reserve`]); its [`Writer`] — one value, returned by the constructor, not
//! of threads read the already-published prefix without a lock — the storage under antt's
//! reader holds was issued by THIS vector. No SAFETY comment leans on that: an index from another
//! session term arena (docs/parallelism.md).
//! slot happens-after that slot's one write, and nothing races (the SAFETY comments below say
//! stands beneath it); the kernel itself keeps `#![forbid(unsafe_code)]`. The module [`sha_ni`] is
//! store; readers ([`Reader`]) read a slot only below a `len` they loaded
//! The protocol, once: an [`AppendVec`] reserves `cap` slots of address space up front and
//! this again where it is relied on). What the types here do NOT know: whether an index that a
//! This is the one crate of antt's own with `unsafe` code that `antt-terms` depends on (`libc`
//! vector reads the slot it names here, or panics (docs/parallelism.md, "The duty on indices").
//! with Acquire. No slot below a published `len` is ever written again. So every read of a
///
///     w
/// [`Writer::publish`]. Invariant in `T`, like the vector — this must not compile:
/// ```
/// ```compile_fail
/// `Clone`; whoever holds it is the one writer (antt moves a session's writers, together, into
/// `ResourceLimit`), or the operating system would not commit more of the reservation.
/// A fixed-capacity vector of `T: Copy` whose published prefix is immutable and readable from
/// A reader with a SNAPSHOT of the published length: `get` is one compare against the snapshot
/// and one load, no atomic. Keep one per task and [`refresh`](Reader::refresh) it between
/// any thread. Created together with its one [`Writer`] by [`AppendVec::with_capacity`].
/// every thread reads — docs/parallelism.md, "stage two, landed", on per-item handles).
/// fn shrink<'a>(w: antt_appendvec::Writer<&'static str>) -> antt_appendvec::Writer<&'a str> {
/// holds `buf`/`cap`, which every `get` reads, keeps those reads from missing when it moves.
/// its one driver). Writes go to the unpublished tail `[len, used)` and become visible only at
/// snapshots it) while the writer stores it at every publication; keeping it off the line that
/// tasks rather than making a new one (a new one clones an `Arc`: an atomic write to a line
/// The out-of-line failure of a bounds check (the checks sit on the evaluator's hottest path, so
/// The published length, on a cache line of its own: readers load it (rarely — a [`Reader`]
/// THE writer of one [`AppendVec`]: the only value through which slots are written. Not
/// their panic's formatting must not be inlined with them).
/// Why a push was refused: the vector is at capacity (the arena turns this into a located
/// }
fn out_of_bounds(what: &str, i: usize, len: usize) -> ! {
impl<T: Copy> AppendVec<T> {
impl<T: Copy> Reader<T> {
impl<T: Copy> Writer<T> {
mod index;
mod reserve;
mod tests;
pub enum Full {
pub mod sha_ni;
pub struct AppendVec<T> {
pub struct Reader<T> {
pub struct Writer<T> {
pub use index::{AtomicIndex, IndexFull, IndexWriter};
pub use reserve::{ReserveError, address_space_limit};
struct Published(AtomicUsize);
unsafe impl<T: Copy + Send + Sync> Send for AppendVec<T> {}
unsafe impl<T: Copy + Send + Sync> Send for Reader<T> {}
unsafe impl<T: Copy + Send + Sync> Send for Writer<T> {}
unsafe impl<T: Copy + Send + Sync> Sync for AppendVec<T> {}
use std::cell::Cell;
use std::marker::PhantomData;
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
}
}
}
}
}
}
}
}
