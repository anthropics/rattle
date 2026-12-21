// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's surface language. The specification is `docs/elaborator/` (its `README.md` indexes
//! the chapters; "spec §2.2" in this crate's comments means a section there, and section
//! numbers are stable across the chapter files); the language itself is the page of examples
//! `docs/surface-syntax.md`. This crate is outside the trusted base: everything it will produce
//! enters the kernel through [`antt_terms`]'s front door (`Globals::add_definition` and its
//! siblings) and is re-checked there.
//!
//! Phases (spec §1.2), one module each:
//!
//! ```text
//! bytes ─token→ tokens ─layout→ tokens with virtual ⟨ ;; ⟩ ─parse→ CST ─fmt→ text
//!                                                            └─scope (with fixity)→ AST ─elab→ kernel terms
//! ```
//!
//! So far: the formatter `antt fmt` (spec §7.5) over the concrete syntax; scope checking with
//! mixfix resolution into the abstract syntax (`scope`, `fixity`, `ast`; spec §§2.4, 3); the
//! editor front end over those (`ide`, `docs/tooling.md`); and elaboration of the explicit
//! language into kernel terms (`elab`; spec §4), driven over a file by `session`
//! (not all of it is translated yet).
//!
//! [`antt_terms`]: ../antt_terms/index.html

// (Cargo's lint table says so too, for the whole workspace. A build that does not go through Cargo never reads that table,
// and Rattle's Bazel build compiles this crate.)
#![forbid(unsafe_code)]
// (these macros panic when a write fails: a line for standard error goes through `report::say`)
#![cfg_attr(
    not(test),
    deny(clippy::print_stderr, clippy::print_stdout, clippy::dbg_macro)
)]
#![deny(
    elided_lifetimes_in_paths,
    reason = "a signature that leaves out the `'t` of a name's table (`names::Brand`) is given a new one there, and then nothing holds the name to its table"
)]

mod appended;
pub mod artifact;
pub mod ast;
mod atomic_write;
pub mod build;
mod by_need;
pub mod carried;
pub mod cst;
mod deep;
mod directory;
pub mod elab;
pub mod error;
mod evacuate;
pub mod exports;
pub mod fillings;
pub mod fixity;
pub mod fmt;
mod habits;
pub mod hash;
pub mod ide;
pub mod incr;
pub mod interface;
pub mod items;
mod judged;
pub mod layout;
mod live_scope;
pub mod long;
pub mod matter;
pub mod message;
pub mod names;
mod nearest;
pub mod panic_hook;
pub mod parse;
pub mod passes;
mod pieces;
pub mod plugin;
pub mod print;
pub mod project;
