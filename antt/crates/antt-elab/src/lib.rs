









    clippy::disallowed_fields,
    clippy::disallowed_methods,
    deny(clippy::print_stderr, clippy::print_stdout, clippy::dbg_macro)
    elided_lifetimes_in_paths,
    let cst = parse::parse(src, &toks, stack)?;
    let raw = token::lex_with(src, token::Guests::new(plugins, stack))?;
    let raw = token::lex_with(src, token::Guests::none_on(stack))?;
    let toks = layout::layout(src, raw)?;
    not(test),
    Ok((toks, cst))
    parse_lexed(src, raw, stack)
    parse_lexed(src, raw, stack)
    plugins: &plugin::Plugins,
    raw: token::Tokens,
    reason = "a signature that leaves out the `'t` of a name's table (`names::Brand`) is given a new one there, and then nothing holds the name to its table"
    reason = "a test reads what it likes"
    src: &str,
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
#![cfg_attr(
#![deny(
#![forbid(unsafe_code)]
#[allow(
#[cfg(antt_second_reading)]
#[cfg(test)]
#[doc(hidden)]
#[doc(hidden)]
) -> Result<(token::Tokens, cst::Cst), SyntaxError> {
) -> Result<(token::Tokens, cst::Cst), SyntaxError> {
) -> Result<(token::Tokens, cst::Cst), SyntaxError> {
)]
)]
)]
// (Cargo's lint table says so too, for the whole workspace. A build that does not go through Cargo never reads that table,
// (for `shaped!`, which another crate expands)
// (so that files that are also compiled outside the crate can name it as they do there:
// (these macros panic when a write fails: a line for standard error goes through `report::say`)
// `tests/common/sexp.rs`, which the unit tests share with a test outside)
// and Rattle's Bazel build compiles this crate.)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!                                                            └─scope (with fixity)→ AST ─elab→ kernel terms
//! (not all of it is translated yet).
//! [`antt_terms`]: ../antt_terms/index.html
//! ```
//! ```text
//! `docs/surface-syntax.md`. This crate is outside the trusted base: everything it will produce
//! antt's surface language. The specification is `docs/elaborator/` (its `README.md` indexes
//! bytes ─token→ tokens ─layout→ tokens with virtual ⟨ ;; ⟩ ─parse→ CST ─fmt→ text
//! editor front end over those (`ide`, `docs/tooling.md`); and elaboration of the explicit
//! enters the kernel through [`antt_terms`]'s front door (`Globals::add_definition` and its
//! language into kernel terms (`elab`; spec §4), driven over a file by `session`
//! mixfix resolution into the abstract syntax (`scope`, `fixity`, `ast`; spec §§2.4, 3); the
//! numbers are stable across the chapter files); the language itself is the page of examples
//! Phases (spec §1.2), one module each:
//! siblings) and is re-checked there.
//! So far: the formatter `antt fmt` (spec §7.5) over the concrete syntax; scope checking with
//! the chapters; "spec §2.2" in this crate's comments means a section there, and section
///
/// ([`parse::parse`]); `StackBudget::UNLIMITED` probes nothing.
/// ([`plugin::Plugin::extent`]). A text that uses syntax of a module for which none of them stands is refused: nobody here
/// [`parse_file_with`].
/// [`parse_file`] with the host's plug-ins, each of which says where a use of its own syntax ends
/// [`plugin::uses_in_file`]. That is where a check ends it only if its plug-in leaves [`plugin::Plugin::extent`] alone. Otherwise:
/// and hand it that thread's `stack` budget: text nested deeper than the thread can follow is then
/// it on a large stack, as the `antt` command does (`antt_terms::with_large_stack` gives one),
/// knows where such a use ends.
/// Lex, lay out and parse a file: the CST together with the token table its leaves index.
/// No plug-in is asked anything: a use of imported syntax ends where its pair, counted, says ([`plugin::LexScope::pair`]), as for
/// refused with a located `ResourceLimit` error instead of overflowing the stack
/// The parser recurses as deep as the brackets it reads, so callers handling arbitrary input run
extern crate self as antt_elab;
fn parse_lexed(
mod appended;
mod atomic_write;
mod by_need;
mod deep;
mod directory;
mod evacuate;
mod habits;
mod judged;
mod live_scope;
mod nearest;
mod pieces;
mod sparse;
mod tests;
mod trees;
mod values;
mod wired;
pub fn parse_file(
pub fn parse_file_with(
pub mod artifact;
pub mod ast;
pub mod build;
pub mod carried;
pub mod cst;
pub mod elab;
pub mod error;
pub mod exports;
pub mod fillings;
pub mod fixity;
pub mod fmt;
pub mod hash;
pub mod ide;
pub mod incr;
pub mod interface;
pub mod items;
pub mod layout;
pub mod long;
pub mod matter;
pub mod message;
pub mod names;
pub mod panic_hook;
pub mod parse;
pub mod passes;
pub mod plugin;
pub mod print;
pub mod project;
pub mod pvec;
pub mod records;
pub mod report;
pub mod scope;
pub mod second_reading;
pub mod session;
pub mod shared;
pub mod tactic;
pub mod token;
pub use antt_bytes::span;
pub use antt_text::wire;
use antt_text::checksum;
use error::SyntaxError;
}
}
}
