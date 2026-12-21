








                limit_line(limit);
            "antt: the process could not allocate more memory: raise its address-space or memory limit (ulimit -v, the container's memory cap); if none is set, the computation is too large for this machine {WHO}"
            default(info);
            err,
            if said.fetch_or(bit, std::sync::atomic::Ordering::Relaxed) & bit == 0 {
            let bit = 1 << kind(limit.resource);
            plain_panic_line(info);
            return;
            }
        "note: this process is too short of memory to print a backtrace"
        ),
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("Box<dyn Any>");
        _ => writeln!(err, "antt: {} {WHO}", in_words(limit)),
        err,
        if backtrace_asked && Vec::<u8>::new().try_reserve_exact(BACKTRACE_ROOM).is_err() {
        if let Some(limit) = info.payload().downcast_ref::<ResourceLimitExceeded>() {
        None => writeln!(err, "\nthread '{name}' panicked:\n{message}"),
        Resource::Body => 11,
        Resource::Ids => 5,
        Resource::Memory => 6,
        Resource::Memory => writeln!(
        Resource::Rows => 4,
        Resource::Stack => 1,
        Resource::Steps => 2,
        Resource::StoreBytes => 0,
        Resource::TermArena(ArenaFull::Commit) => 8,
        Resource::TermArena(ArenaFull::IdSpace) => 9,
        Resource::TermArena(ArenaFull::ScratchIds) => 10,
        Resource::TermArena(ArenaFull::Table { .. }) => 7,
        Resource::Toil => 3,
        Some(at) => writeln!(err, "\nthread '{name}' panicked at {at}:\n{message}"),
        }
        }
        } else {
    );
    // one bit for each kind of limit
    Box::new(move |info| {
    const WHO: &str = "[said by antt's panic hook, once for each kind of limit; if nothing catches the limit, the process ends here with status 101]";
    let _ = match info.location() {
    let _ = match limit.resource {
    let _ = std::thread::current();
    let _ = writeln!(
    let message = (payload.downcast_ref::<&str>().copied())
    let mut err = std::io::stderr().lock();
    let mut err = std::io::stderr().lock();
    let name = thread.name().unwrap_or("<unnamed>");
    let payload = info.payload();
    let said = std::sync::atomic::AtomicU32::new(0);
    let thread = std::thread::current();
    match resource {
    use antt_terms::syntax::ArenaFull;
    use std::io::Write;
    use std::io::Write;
    }
    })
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `RUST_BACKTRACE` once and sets what [`quiet_resource_limit_unwinds`] returns, or a hook of its
//! A panic hook for programs that link antt. A panic hook is process-global state, so nothing here
//! installs one or reads the environment: a program's `main` takes Rust's hook, reads
//! own around that.
///
///
///
///
/// ([`quiet_resource_limit_unwinds`]). Chosen generously, not measured: what Rust's printer
/// `[ResourceLimit]` rejection (antt-terms `store`). A limit that a task's value store raises
/// `Display` allocates.
/// `limit` in one line on stderr. For refused memory the sentence is fixed, because [`in_words`]'s
/// `ResourceLimitExceeded` payload that the task's front door catches and turns into the item's
/// A number below 32 for each kind of limit, which no other kind has.
/// A panic hook as `std::panic::take_hook` returns one and `std::panic::set_hook` takes one.
/// A panic printed in the shape of Rust's own line (thread, place, message) straight to stderr,
/// and a second line saying why no backtrace follows: no allocation, no backtrace.
/// Any other panic goes to `default`, but for one
/// backtrace lock while it prints a backtrace, and an allocation that fails under that lock runs
/// be caught. A program that catches the payload everywhere and reports it wraps this hook in one
/// Call it on the main thread, before anything can panic: only that thread's handle is made at its
/// capacity, an allocation the system refused, the printer's limit, the end of a list's ids), because they can unwind where
/// case: when a backtrace was asked for and [`BACKTRACE_ROOM`] bytes cannot be had at that
/// first use, which allocates. Made here, so that printing a panic's line later allocates nothing.
/// fixed one for refused memory) and who says it. It does so the first time it sees each kind of
/// For that payload this hook writes one line to stderr: `antt: `, the limit's own sentence (a
/// instant, the hook prints the panic's line itself, with no backtrace. Rust's hook holds std's
/// itself (bytes, rows, steps, stack) never calls a panic hook, and neither does the stack limit that
/// limit in the process; later ones of that kind are silent. It cannot tell whether the unwind will
/// needs for these binaries' debug information is not known.
/// nothing catches them, and for those Rust's default hook would print "thread '…' panicked at …"
/// of its own, which returns at once for that payload, as `antt`'s `main.rs` does.
/// Puts a [`ResourceLimitExceeded`] into words, for a program that catches it and reports it itself.
/// set and not `0`; the caller reads it once, because reading it inside the hook would allocate.
/// std's allocation-error hook, which takes the same lock on the same thread: the process then
/// task boundary lets a run go on after a panic, so a process can meet several. The test lowers
/// The address space that must still be obtainable for a panic's backtrace to be attempted
/// the elaborator's own walks raise inside a task (`MetaCxt::probe_stack`). The others do (the term arena's
/// The hook to install in place of `default` (Rust's own). `backtrace_asked`: `RUST_BACKTRACE` is
/// The kernel refuses an item that runs past one of its limits by unwinding with a
/// the odds and is no proof: memory can still run out while a backtrace is printed.
/// to stderr ahead of the proper error, and would not say which limit.
/// waits for ever instead of ending (std `alloc.rs`, `default_alloc_error_hook`). The session's
fn kind(resource: Resource) -> u32 {
fn limit_line(limit: &ResourceLimitExceeded) {
fn plain_panic_line(info: &PanicHookInfo<'_>) {
pub const BACKTRACE_ROOM: usize = 512 << 20;
pub fn quiet_resource_limit_unwinds(default: Hook, backtrace_asked: bool) -> Hook {
pub type Hook = Box<dyn Fn(&PanicHookInfo<'_>) + Sync + Send + 'static>;
pub use antt_text::words::in_words;
use antt_terms::store::{Resource, ResourceLimitExceeded};
use std::panic::PanicHookInfo;
}
}
}
}
