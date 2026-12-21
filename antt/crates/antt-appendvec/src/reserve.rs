














                        " — an address-space limit such as ulimit -v is the usual cause"
                        ""
                        "cannot reserve {:.1} GiB",
                        bytes as f64 / (1u64 << 30) as f64
                        f,
                    " of address space: {}{}",
                    )?;
                    f,
                    if errno == libc::ENOMEM {
                    libc::PROT_READ | libc::PROT_WRITE,
                    self.start.as_ptr().add(have).cast(),
                    std::io::Error::from_raw_os_error(errno),
                    want - have,
                    write!(
                    write!(f, "cannot reserve {} MiB", bytes.div_ceil(1 << 20))?;
                    }
                    } else {
                 all but spent"
                 are 32-bit), or a byte size that overflows"
                 strict overcommit accounting, or a memory limit on the process, is the usual cause",
                 the operating system would not commit its memory, or the thread's stack budget is \
                "a table size does not fit: more than 2147483647 entries (term ids and offsets \
                "cannot commit {} MiB for an interner index: {} — the system's commit limit under \
                "there is no room for the kernel's built-in definitions: a table is sized too small, \
                )
                )
                -1,
                0,
                access,
                bytes.div_ceil(1 << 20),
                bytes: len,
                errno: errno(),
                f,
                f,
                f,
                if bytes >= 1 << 30 {
                len,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                libc::mprotect(
                return Err(errno());
                std::io::Error::from_raw_os_error(errno)
                std::ptr::null_mut(),
                write!(
                }
                } else {
            "alignment {align} above the page size {page}: mmap cannot guarantee it"
            "asked to make bytes writable past the reservation's end"
            )
            ),
            ),
            ),
            * page;
            .checked_add(page - 1)
            .max(1)
            .ok_or(ReserveError::TooLarge)?
            / page
            // multiples of the page size), and making our own anonymous pages accessible affects
            // no other memory.
            // page-aligned at both ends (have and want are multiples of CHUNK or equal len, all
            // SAFETY: [start + have, start + want) lies inside this mapping (want <= len), is
            align <= page,
            if r != 0 {
            len,
            let r = unsafe {
            libc::mmap(
            libc::PROT_NONE
            libc::PROT_READ | libc::PROT_WRITE
            ReserveError::CommitRefused { bytes, errno } => write!(
            ReserveError::NoRoom => write!(
            ReserveError::Refused { bytes, errno } => {
            ReserveError::TooLarge => write!(
            return Err(ReserveError::Refused {
            return Err(ReserveError::TooLarge);
            return Ok(());
            start,
            upto <= self.len,
            writable: AtomicUsize::new(0),
            }
            }
            });
            };
        );
        );
        // (checked only past the early return, which most calls take; that return needs no check, since
        // 64-bit mmap refuses such a size anyway, a 32-bit one might not
        // `have` never exceeds `len`)
        // access rights, so touching it before ensure_writable faults (which is the point) —
        // addresses (it returns EINVAL otherwise — every later push would be refused, no UB)
        // advance by whole chunks, never past the reservation
        // arguments are valid for mmap(2).
        // at least one page, a whole number of pages
        // ensure_writable advances the frontier by whole CHUNKs and mprotect wants page-aligned
        // except under Miri, where it is accessible at once (see MIRI). It aliases nothing. The
        // hold Arcs to it) goes.
        // offsets into one allocation must fit an isize (`ptr::add`, `slice::from_raw_parts`); a
        // SAFETY: an anonymous private mapping at an address of the kernel's choosing, with no
        // SAFETY: start/len are exactly the mapping reserve made; it is unmapped once, here,
        // when the last owner (the AppendVec, dropped after every Reader and the Writer, which
        assert!(
        assert!(
        assert_eq!(CHUNK % page, 0, "CHUNK is not a whole number of pages");
        debug_assert_eq!(r, 0, "munmap failed: errno {}", errno());
        if !MIRI {
        if len > isize::MAX as usize {
        if p == libc::MAP_FAILED {
        if upto <= have {
        let access = if MIRI {
        let have = self.writable.load(Ordering::Relaxed);
        let len = bytes
        let p = unsafe {
        let page = page_size();
        let r = unsafe { libc::munmap(self.start.as_ptr().cast(), self.len) };
        let start = NonNull::new(p.cast::<u8>()).expect("mmap returned null without MAP_FAILED");
        let want = upto.div_ceil(CHUNK).saturating_mul(CHUNK).min(self.len);
        match *self {
        Ok(())
        Ok(Region {
        return None;
        rlim_cur: 0,
        rlim_max: 0,
        self.start
        self.writable.store(want, Ordering::Relaxed);
        }
        }
        }
        }
        }
        } else {
        })
        };
        };
    #[inline]
    // SAFETY: getrlimit only writes the rlimit struct passed to it; RLIMIT_AS exists on every
    // SAFETY: sysconf has no preconditions.
    // unix this builds for.
    /// `mmap` refused: usually the process's address-space limit (`RLIMIT_AS`, `ulimit -v`) is
    /// `mprotect` refused to make an interner index's reservation writable (the index is
    /// accounting, or a memory limit on the process; `errno` says.
    /// below what was asked; `errno` says.
    /// bytes from `start` that are readable and writable; only grows; advanced by the one
    /// committed whole when made): usually the system's commit limit under strict overcommit
    /// its own on the way. No function of this crate returns it: the owner does.
    /// Make at least the first `upto` bytes writable (no-op if they already are). Called by the
    /// more (strict overcommit accounting, or a resident-memory limit).
    /// one writer before it writes below `upto`. `Err(errno)` if the system will not commit
    /// only the Writer calls it — a relaxed atomic is enough for its own later reads, and
    /// readers never consult it: they stay below the published length, which is below it)
    /// Reserve `bytes` (rounded up to whole pages) aligned to at least `align`.
    /// small, the operating system would not commit the memory, or the owner met another limit of
    /// the owner could not put in what it puts into every new reservation: a table was sized too
    /// the sizes asked for overflow the address computations
    /// writer (ensure_writable takes &self because the Region sits in the shared AppendVec, but
    CommitRefused { bytes: usize, errno: i32 },
    fn drop(&mut self) {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    if rc != 0 || rl.rlim_cur == libc::RLIM_INFINITY {
    len: usize,
    let mut rl = libc::rlimit {
    let p = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    let rc = unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut rl) };
    NoRoom,
    pub(crate) fn ensure_writable(&self, upto: usize) -> Result<(), i32> {
    pub(crate) fn reserve(bytes: usize, align: usize) -> Result<Region, ReserveError> {
    pub(crate) fn start(&self) -> NonNull<u8> {
    Refused { bytes: usize, errno: i32 },
    start: NonNull<u8>,
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
    TooLarge,
    usize::try_from(p).ok().filter(|&p| p > 0).unwrap_or(4096)
    usize::try_from(rl.rlim_cur).ok()
    writable: AtomicUsize,
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! address-space limit (`ulimit -v`) shows HERE, at reservation, as an error the caller reports
//! and exits on; nothing faults later on that account.
//! mapped `PROT_NONE` — committed nowhere, charged against no overcommit limit in any Linux
//! mode or on macOS — and made readable-writable in chunks, by the writer, as the written
//! prefix approaches the writable frontier. A too-small
//! The reservation under an [`AppendVec`](crate::AppendVec): `cap` bytes of address space
/// `PROT_NONE` (under Miri all of it is accessible: see `MIRI`). Unmapped on drop.
/// `writable` (a multiple of `CHUNK`, or `len`) are `PROT_READ | PROT_WRITE` and the rest
/// against Rust's aliasing and memory models (docs/parallelism.md, "Tested how"). Miri models an
/// anonymous mapping only as readable and writable, and has no `mprotect`; so under it a
/// ever true of one.
/// frontier. `false` in every other build, where its two uses fold away — and harmless were it
/// has a finite one: what every reservation here counts against. For a caller sizing its
/// How much of the reservation is made writable at a time: large enough that the system call
/// is rare (one per 64 MiB written), small enough that commit charge tracks use.
/// One anonymous private mapping: `len` bytes (whole pages) from `start`, of which the first
/// reservation is mapped accessible at once and [`Region::ensure_writable`] only moves the
/// reservations to fit (antt's default arena under a limit).
/// The process's address-space limit (`RLIMIT_AS`, what `ulimit -v` sets), in bytes, if it
/// True only under Miri (`cargo miri` alone sets `cfg(miri)`), which checks the crate's `unsafe`
/// Why a reservation failed.
const CHUNK: usize = 64 << 20;
const MIRI: bool = cfg!(miri);
fn errno() -> i32 {
fn page_size() -> usize {
impl Drop for Region {
impl Region {
impl std::error::Error for ReserveError {}
impl std::fmt::Display for ReserveError {
pub enum ReserveError {
pub fn address_space_limit() -> Option<usize> {
pub(crate) struct Region {
use std::ptr::NonNull;
use std::sync::atomic::{AtomicUsize, Ordering};
}
}
}
}
}
}
}
}
