// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The prelude's tactics (docs/elaborator/crates.md): each is a function from a call's task to its answer (s4 §4.13). A tactic reads no text and
//! works on a machine of its own. Nothing here is trusted: the kernel judges the term that comes back.
#![forbid(unsafe_code)]
#![allow(clippy::type_complexity)]

pub mod list;
pub mod no;
mod task;
pub mod tc;

mod calls;
mod clauses;
pub mod lemma;
pub mod matcher;
pub mod motive;
pub mod walk;
pub mod written;

// (by its path, so that the files which it lists stand beside it)
#[path = "ours.rs"]
pub mod ours;

pub use antt_tree::finding::Kind;
pub use antt_tree::{self as tree, Place};
pub use antt_values as values;
pub use list::{Entry, Function, Given, Head, Is, Opened, Read};
pub use no::{Class, Fields, No, Part, Res};
pub use task::{CEILING, Loaded, MOST_STEPS, Rows, Tactics, broke_off};
pub use tc::Tc;
