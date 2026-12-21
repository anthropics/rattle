// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Append-only vectors of FIXED capacity that exactly one thread appends to while any number
//! of threads read the already-published prefix without a lock — the storage under antt's
//! session term arena (docs/parallelism.md).
//! This is the one crate of antt's own with `unsafe` code that `antt-terms` depends on (`libc`
//! stands beneath it); the kernel itself keeps `#![forbid(unsafe_code)]`. The module [`sha_ni`] is
//! here only because it too needs `unsafe`, which its caller antt-text forbids. The kernel does not call it,
//! and it has nothing to do with vectors.
//!
//! The protocol, once: an [`AppendVec`] reserves `cap` slots of address space up front and
//! never moves them ([`reserve`]); its [`Writer`] — one value, returned by the constructor, not
//! `Clone` — writes slots at positions `len..` and then PUBLISHES a new `len` with a Release
//! store; readers ([`Reader`]) read a slot only below a `len` they loaded
//! with Acquire. No slot below a published `len` is ever written again. So every read of a
//! slot happens-after that slot's one write, and nothing races (the SAFETY comments below say
//! this again where it is relied on). What the types here do NOT know: whether an index that a
//! reader holds was issued by THIS vector. No SAFETY comment leans on that: an index from another
//! vector reads the slot it names here, or panics (docs/parallelism.md, "The duty on indices").
#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]

use std::cell::Cell;
use std::marker::PhantomData;
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

mod index;
mod reserve;
pub mod sha_ni;
pub use index::{AtomicIndex, IndexFull, IndexWriter};
pub use reserve::{ReserveError, address_space_limit};

/// The published length, on a cache line of its own: readers load it (rarely — a [`Reader`]
/// snapshots it) while the writer stores it at every publication; keeping it off the line that
/// holds `buf`/`cap`, which every `get` reads, keeps those reads from missing when it moves.
#[repr(align(128))]
struct Published(AtomicUsize);

/// A fixed-capacity vector of `T: Copy` whose published prefix is immutable and readable from
/// any thread. Created together with its one [`Writer`] by [`AppendVec::with_capacity`].
pub struct AppendVec<T> {
    /// start of the reservation: `cap` slots of `T`, never moved or freed while `self` lives
    buf: NonNull<T>,
    cap: usize,
    len: Published,
    region: reserve::Region,
    /// INVARIANT in `T` (`fn(T) -> T`), as a `Cell<T>` is: the `Writer` writes `T`s into storage
    /// the readers read back at the type the vector was made with, so a `Writer<&'long X>`
    /// shrunk to `Writer<&'short X>` by covariance could publish a short-lived reference for a
    /// `Reader<&'long X>` to read after it died. (The kernel's element types carry no lifetimes;
    /// this keeps the crate sound for any `T`.)
    _owns: PhantomData<fn(T) -> T>,
}

// SAFETY: the only interior mutation is (a) the writer's slot writes above `len`, reached
// through the one `Writer` (below), and (b) the atomic `len`; a `&AppendVec<T>` lets a thread
// read published slots — immutable `T: Copy` values written-before (Release/Acquire on `len`)
// — and nothing else. So sharing `&AppendVec<T>` across threads is sound when `T` itself may
// be sent and shared. `T` is invariant (`_owns`), so what is read back has exactly the type —
// lifetimes included — of what was written.
unsafe impl<T: Copy + Send + Sync> Sync for AppendVec<T> {}
// SAFETY: `AppendVec<T>` owns its reservation and plain `T: Copy` values; moving it to another
// thread moves nothing thread-affine.
unsafe impl<T: Copy + Send + Sync> Send for AppendVec<T> {}

/// The out-of-line failure of a bounds check (the checks sit on the evaluator's hottest path, so
/// their panic's formatting must not be inlined with them).
#[cold]
#[inline(never)]
fn out_of_bounds(what: &str, i: usize, len: usize) -> ! {
    panic!("{what}({i}) with {len} readable")
}

/// Why a push was refused: the vector is at capacity (the arena turns this into a located
/// `ResourceLimit`), or the operating system would not commit more of the reservation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Full {
    Capacity { cap: usize },
    Commit { errno: i32 },
}

impl<T: Copy> AppendVec<T> {
    /// Reserve `cap` slots (address space only: memory is committed as slots are written) and
    /// return the vector, shareable, with its one writer.
    pub fn with_capacity(cap: usize) -> Result<(Arc<AppendVec<T>>, Writer<T>), ReserveError> {
        assert!(
            std::mem::size_of::<T>() > 0,
            "AppendVec of a zero-sized type"
        );
        let bytes = cap
            .checked_mul(std::mem::size_of::<T>())
            .ok_or(ReserveError::TooLarge)?;
        let region = reserve::Region::reserve(bytes, std::mem::align_of::<T>())?;
        let buf = region.start().cast::<T>();
        let vec = Arc::new(AppendVec {
            buf,
            cap,
            len: Published(AtomicUsize::new(0)),
            region,
            _owns: PhantomData,
        });
        let writer = Writer {
            buf,
            cap,
            vec: Arc::clone(&vec),
            used: 0,
        };
        Ok((vec, writer))
    }

    /// Slots reserved.
    pub fn capacity(&self) -> usize {
        self.cap
    }

    /// Slots published: everything below is immutable and readable.
    #[inline]
    pub fn len(&self) -> usize {
        self.len.0.load(Ordering::Acquire)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The published slot `i` (the crate's tests; antt reads through [`Reader`] and [`Writer`]).
    ///
    /// # Panics
    /// If `i` is not below the published length.
    #[cfg(test)]
    pub fn get(&self, i: usize) -> T {
        let len = self.len();
        if i >= len {
            out_of_bounds("AppendVec::get", i, len);
        }
        // SAFETY: as Reader::get (the canonical argument), with len loaded here.
        unsafe { self.buf.as_ptr().add(i).read() }
    }

    /// A snapshot reader: the published length is loaded once, here, and `get` is then one
    /// compare and one load. Refresh it ([`Reader::refresh`]) to see later publications.
    pub fn reader(self: &Arc<Self>) -> Reader<T> {
        Reader {
            buf: self.buf,
            len: Cell::new(self.len()),
            live: false,
            vec: Arc::clone(self),
        }
    }
}

/// THE writer of one [`AppendVec`]: the only value through which slots are written. Not
/// `Clone`; whoever holds it is the one writer (antt moves a session's writers, together, into
/// its one driver). Writes go to the unpublished tail `[len, used)` and become visible only at
/// [`Writer::publish`]. Invariant in `T`, like the vector — this must not compile:
///
/// ```compile_fail
/// fn shrink<'a>(w: antt_appendvec::Writer<&'static str>) -> antt_appendvec::Writer<&'a str> {
///     w
/// }
/// ```
pub struct Writer<T> {
    /// the vector's `buf` and `cap`, copied so that a fetch is pointer-plus-index with no hop
    /// through the `Arc` (the driver's checks read through the writer: docs/parallelism.md)
    buf: NonNull<T>,
    cap: usize,
    /// keeps the mapping alive (and is where `len` is published); invariant in `T` through it
    vec: Arc<AppendVec<T>>,
    /// slots written so far (published or not): `len <= used <= cap`
    used: usize,
}

// SAFETY: a Writer is plain data plus an Arc to a Sync vector; the raw pointer is a copy of the
// vector's own and is used only under the protocol above. Moving the writer to another thread
// moves the right to write with it (it is the only one).
unsafe impl<T: Copy + Send + Sync> Send for Writer<T> {}

impl<T: Copy> Writer<T> {
    /// Append `x` to the unpublished tail; its index. Visible to readers after [`publish`].
    ///
    /// [`publish`]: Writer::publish
    #[inline]
    pub fn push(&mut self, x: T) -> Result<usize, Full> {
        let i = self.used;
        if i >= self.cap {
            return Err(Full::Capacity { cap: self.cap });
        }
        self.vec
            .region
            .ensure_writable((i + 1) * std::mem::size_of::<T>())
            .map_err(|errno| Full::Commit { errno })?;
        // SAFETY: i < cap, so the slot is inside the reservation, and ensure_writable made it
        // writable; i >= len (used never drops below len: truncate asserts it), so no reader can
        // be reading it — readers stay below a published len —; and self is the only Writer
        // (constructed once, not Clone, &mut here), so no other thread writes it.
        unsafe { self.buf.as_ptr().add(i).write(x) };
        self.used = i + 1;
        Ok(i)
    }

    /// Append every element of `xs`; the index of the first.
    #[inline]
    pub fn extend_from_slice(&mut self, xs: &[T]) -> Result<usize, Full> {
        let first = self.used;
        let end = first
            .checked_add(xs.len())
            .filter(|&e| e <= self.cap)
