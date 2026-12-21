// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the elaborator and the programs share: terms, levels, the tables of a session, what is derived from a declaration, and the doors
//! by which an item or a judgment is put to a kernel ([`behind`]). Nothing here types or evaluates a term.
//!
//! | module | document |
//! |---|---|
//! | [`level`] | `core.md` "Universes" |
//! | [`syntax`] | `core.md` "Raw syntax" |
//! | `scope` | `raw-terms.md` |
//! | [`interval`] | `cubical.md` (the cofibration theory) |
//! | [`globals`], [`published`], [`error`] | `interface.md`, `parallelism.md` |
//! | [`prelude`] | `universe.md` (the built-in definitions) |
//! | [`data`], [`record`] | `signatures.md`, `eliminators.md`, `indexed-families.md`, `hits.md` |
//! | [`native`] | `native-extensions.md` |
//!
//! Deep terms recurse deeply: work on a thread with a large stack ([`with_large_stack`], [`stack`]).
#![forbid(unsafe_code)]

pub mod behind;
pub mod data;
pub mod error;
pub mod eval;
pub mod globals;
pub(crate) mod inline_buf;
pub mod interval;
pub mod level;
pub mod native;
pub mod prelude;
pub mod published;
pub mod quote;
pub mod record;
pub(crate) mod scope;
pub(crate) mod sexp;
pub mod stack;
pub mod store;
pub mod syntax;
mod token;
pub mod trace;
pub mod trust;
pub mod value;

// The unit tests print and hash by antt-text's files, which say `antt_terms::…`.
#[cfg(test)]
extern crate self as antt_terms;
#[cfg(test)]
use antt_appendvec::sha_ni::compress as sha256_by_the_cpu;
#[cfg(test)]
#[allow(dead_code)]
#[path = "../../antt-text/src/digest.rs"]
mod digest;
#[cfg(test)]
#[allow(dead_code, clippy::wrong_self_convention)]
#[path = "../../antt-bytes/src/hash.rs"]
mod hash;
#[cfg(test)]
#[allow(dead_code)]
#[path = "../../antt-text/src/print.rs"]
mod print;
#[cfg(test)]
#[allow(dead_code)]
#[path = "../../antt-text/src/words.rs"]
mod words;

#[cfg(test)]
