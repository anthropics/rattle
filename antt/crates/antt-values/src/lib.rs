// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The values of the elaborator (docs/elaborator/crates.md): the evaluator, conversion and typing rules of `antt-judge`,
//! copied, with blanks, a read-back to terms, and a writer of the wire's bytes. It is a copy so that the kernel links no
//! code that knows of blanks. The kernel judges what is written; that a term says what its text means, and that the reads
//! are whole, it cannot judge. A page that a comment names with no folder is in docs/kernel/.
//!
//! Words:
//! - *wire*: the kernel's byte format (wire.md). *Part*: one item, body or question in it. *Gift*: a body that comes later.
//! - *core*: `antt-refiner`, which is the *host* of a comparison. *Task*: one run of a machine, whose values go with it.
//! - *blank*: an unknown term or level. *Horizon*: where the core solves or refuses all that waits.
//! - *text*: a term that a value holds. *Reading*: a term that is read back from a value. *Read*: see [`reads`].
//! - *frame*: one elimination of a stuck value, or a stretch of the machine's stack.
//! - *pen*: what a thread builds terms with. *Draft*: the terms of one task.
//! - *trial*: work within an allowance, given up when that is spent. *Attempt*: see [`conv`].
#![deny(unsafe_code)]
#![allow(clippy::type_complexity)]

#[cfg(panic = "abort")]
compile_error!("a limit unwinds to whoever catches it: antt-values needs panic = \"unwind\"");

mod audit;
pub mod bitset;
pub mod blank;
mod check;
pub mod close;
pub mod cof;
pub mod conv;
pub mod cube;
pub mod eval;
mod force;
pub mod forced;
pub mod globals;
pub mod hash;
pub mod hold;
mod kan;
pub mod kept;
pub mod level;
pub mod limit;
