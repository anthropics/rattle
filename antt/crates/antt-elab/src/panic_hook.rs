// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A panic hook for programs that link antt. A panic hook is process-global state, so nothing here
//! installs one or reads the environment: a program's `main` takes Rust's hook, reads
//! `RUST_BACKTRACE` once and sets what [`quiet_resource_limit_unwinds`] returns, or a hook of its
//! own around that.

use antt_terms::store::{Resource, ResourceLimitExceeded};
use std::panic::PanicHookInfo;

/// Puts a [`ResourceLimitExceeded`] into words, for a program that catches it and reports it itself.
pub use antt_text::words::in_words;

/// A panic hook as `std::panic::take_hook` returns one and `std::panic::set_hook` takes one.
pub type Hook = Box<dyn Fn(&PanicHookInfo<'_>) + Sync + Send + 'static>;

/// The hook to install in place of `default` (Rust's own). `backtrace_asked`: `RUST_BACKTRACE` is
/// set and not `0`; the caller reads it once, because reading it inside the hook would allocate.
///
/// The kernel refuses an item that runs past one of its limits by unwinding with a
/// `ResourceLimitExceeded` payload that the task's front door catches and turns into the item's
/// `[ResourceLimit]` rejection (antt-terms `store`). A limit that a task's value store raises
/// itself (bytes, rows, steps, stack) never calls a panic hook, and neither does the stack limit that
/// the elaborator's own walks raise inside a task (`MetaCxt::probe_stack`). The others do (the term arena's
/// capacity, an allocation the system refused, the printer's limit, the end of a list's ids), because they can unwind where
/// nothing catches them, and for those Rust's default hook would print "thread '…' panicked at …"
/// to stderr ahead of the proper error, and would not say which limit.
///
/// For that payload this hook writes one line to stderr: `antt: `, the limit's own sentence (a
/// fixed one for refused memory) and who says it. It does so the first time it sees each kind of
/// limit in the process; later ones of that kind are silent. It cannot tell whether the unwind will
/// be caught. A program that catches the payload everywhere and reports it wraps this hook in one
/// of its own, which returns at once for that payload, as `antt`'s `main.rs` does.
///
/// Any other panic goes to `default`, but for one
/// case: when a backtrace was asked for and [`BACKTRACE_ROOM`] bytes cannot be had at that
/// instant, the hook prints the panic's line itself, with no backtrace. Rust's hook holds std's
/// backtrace lock while it prints a backtrace, and an allocation that fails under that lock runs
/// std's allocation-error hook, which takes the same lock on the same thread: the process then
/// waits for ever instead of ending (std `alloc.rs`, `default_alloc_error_hook`). The session's
/// task boundary lets a run go on after a panic, so a process can meet several. The test lowers
/// the odds and is no proof: memory can still run out while a backtrace is printed.
///
/// Call it on the main thread, before anything can panic: only that thread's handle is made at its
/// first use, which allocates. Made here, so that printing a panic's line later allocates nothing.
pub fn quiet_resource_limit_unwinds(default: Hook, backtrace_asked: bool) -> Hook {
    let _ = std::thread::current();
    // one bit for each kind of limit
    let said = std::sync::atomic::AtomicU32::new(0);
    Box::new(move |info| {
        if let Some(limit) = info.payload().downcast_ref::<ResourceLimitExceeded>() {
            let bit = 1 << kind(limit.resource);
            if said.fetch_or(bit, std::sync::atomic::Ordering::Relaxed) & bit == 0 {
                limit_line(limit);
            }
            return;
        }
        if backtrace_asked && Vec::<u8>::new().try_reserve_exact(BACKTRACE_ROOM).is_err() {
            plain_panic_line(info);
        } else {
            default(info);
        }
