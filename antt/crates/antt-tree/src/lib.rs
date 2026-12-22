


#![forbid(unsafe_code)]
#[path = "../../antt-bytes/src/made.rs"]
// (the one printer and parser of names; this crate compiles the file by its path)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! - *blank*: an unknown term, which unification may solve. *Hole*: a written `?`. *Horizon*: where all that waits is solved or refused.
//! - *core*: `antt-refiner`. *Host*: the program that calls it and implements [`looks::Looks`]; each method of that trait is a *look*.
//! - *group*: declarations that are elaborated together. *Item*: what the kernel holds under an id. *Row*: what the host knows of a name.
//! - *guest*: text that a plug-in has had antt read.
//! - *read*: a fact about another declaration on which a verdict rests, recorded for the cache.
//! - *run for words*: a second run over a group that is refused or left open, which gathers what its message shows.
//! - *wire*: the kernel's byte format (docs/kernel/wire.md). *Part*: one item, body or question in that format. To *put* a part is to send it.
//! Nothing here evaluates a term. A refusal of the text holds no sentence; a fault of antt's own, and what is declined, hold a short one.
//! of a tactic's call ([`call`]).
//! The data that the parts of the elaborator hand each other (docs/elaborator/crates.md): the tree of a declaration group ([`syntax`]),
//! what a group may learn of other declarations ([`looks`], [`rows`]), what it gives back ([`made`]), refusals ([`finding`]) and the task
//! Words of these crates:
mod walk;
pub mod bytes;
pub mod call;
pub mod finding;
pub mod ids;
pub mod looks;
pub mod made;
pub mod names;
pub mod rows;
pub mod syntax;
pub use finding::Finding;
pub use syntax::{Item, Name, Place, Tree};
