









        .join()
        .name("antt-terms".into())
        .spawn(move || f(StackBudget::at_thread_entry(STACK_BYTES)))?;
        .stack_size(STACK_BYTES)
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    const fn send<T: Send>() {}
    const fn send_sync<T: Send + Sync>() {}
    f: impl FnOnce(StackBudget) -> T + Send + 'static,
    let thread = std::thread::Builder::new()
    Ok(thread
    send::<globals::Kept>();
    send::<globals::PreparedItem>();
    send::<Globals>();
    send_sync::<data::DataDecl>();
    send_sync::<Error>();
    send_sync::<globals::Checking>();
    send_sync::<globals::Def>();
    send_sync::<published::Board>();
    send_sync::<record::RecordDecl>();
    send_sync::<syntax::SharedTerms>();
    send_sync::<trace::Trace>();
    try_with_large_stack(f).expect("spawning the kernel thread")
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[allow(dead_code)]
#[allow(dead_code)]
#[allow(dead_code, clippy::wrong_self_convention)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[path = "../../antt-bytes/src/hash.rs"]
#[path = "../../antt-text/src/digest.rs"]
#[path = "../../antt-text/src/print.rs"]
#[path = "../../antt-text/src/words.rs"]
) -> std::io::Result<T> {
// and an item's verdict (`Error`). Checked here at compile time, so that an `Rc` or a `Cell`
// Copyright 2026 Anthropic PBC
// creeping into one of them is a build error.
// or hands from one to another must be `Send + Sync`: the shared term arena every task reads, the
// records a finished item publishes (`Def`, `DataDecl`, `RecordDecl`, each with its `Trace`),
// SPDX-License-Identifier: Apache-2.0
// The unit tests print and hash by antt-text's files, which say `antt_terms::…`.
// What the parallel checker (`docs/parallelism.md`, stage two) shares between worker threads
//!
//!
//! by which an item or a judgment is put to a kernel ([`behind`]). Nothing here types or evaluates a term.
//! Deep terms recurse deeply: work on a thread with a large stack ([`with_large_stack`], [`stack`]).
//! What the elaborator and the programs share: terms, levels, the tables of a session, what is derived from a declaration, and the doors
//! | [`data`], [`record`] | `signatures.md`, `eliminators.md`, `indexed-families.md`, `hits.md` |
//! | [`globals`], [`published`], [`error`] | `interface.md`, `parallelism.md` |
//! | [`interval`] | `cubical.md` (the cofibration theory) |
//! | [`level`] | `core.md` "Universes" |
//! | [`native`] | `native-extensions.md` |
//! | [`prelude`] | `universe.md` (the built-in definitions) |
//! | [`syntax`] | `core.md` "Raw syntax" |
//! | `scope` | `raw-terms.md` |
//! | module | document |
//! |---|---|
///
/// (`Limits::with_stack`, through `Globals::with_limits`) it turns recursion deeper than the
/// [`with_large_stack`] for a program that has something better to do than panic when the thread
/// `f` receives the thread's [`StackBudget`], measured in its first frame: handed to the kernel
/// binary does for its default arena).
/// caller that ignores it keeps the abort.
/// cannot be started. Under an address-space limit (`ulimit -v`) there may be no room for its
/// is raised again on the calling thread, as in `with_large_stack`.
/// Panics if the thread cannot be started: [`try_with_large_stack`] returns the reason instead.
/// recursion follows the depth of the terms given, and Rust cannot grow the main thread's stack,
/// Run `f` on a fresh thread with [`STACK_BYTES`] of stack and return its result. The depth of
/// so callers create their `Globals` and do all kernel work inside this.
/// stack can hold into an `ErrorKind::ResourceLimit` for the item instead of a process abort; a
/// stack. `Err` holds the operating system's reason, and `f` has not been called. A panic in `f`
/// The process's address-space limit, for a driver sizing its arena to fit (as the `antt`
/// The stack the kernel expects: 1 GiB reserved (committed lazily by the OS).
/// Whether this crate was compiled with debug assertions. Only tests read it.
/// Why a session's term arena could not be reserved (`Globals::try_with_limits`).
const _: () = {
extern crate self as antt_terms;
mod digest;
mod hash;
mod print;
mod tests;
mod token;
mod words;
pub const DEBUG_ASSERTIONS: bool = cfg!(debug_assertions);
pub const STACK_BYTES: usize = 1 << 30;
pub fn try_with_large_stack<T: Send + 'static>(
pub fn with_large_stack<T: Send + 'static>(f: impl FnOnce(StackBudget) -> T + Send + 'static) -> T {
pub mod behind;
pub mod data;
pub mod error;
pub mod eval;
pub mod globals;
pub mod interval;
pub mod level;
pub mod native;
pub mod prelude;
pub mod published;
pub mod quote;
pub mod record;
pub mod stack;
pub mod store;
pub mod syntax;
pub mod trace;
pub mod trust;
pub mod value;
pub use antt_appendvec::address_space_limit;
pub use antt_appendvec::ReserveError;
pub use error::{Error, ErrorKind};
pub use globals::Globals;
pub use stack::StackBudget;
pub(crate) mod inline_buf;
pub(crate) mod scope;
pub(crate) mod sexp;
use antt_appendvec::sha_ni::compress as sha256_by_the_cpu;
}
}
};
