



#![allow(clippy::type_complexity)]
#![deny(unsafe_code)]
#[allow(unsafe_code)]
#[cfg(panic = "abort")]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! - *blank*: an unknown term or level. *Horizon*: where the core solves or refuses all that waits.
//! - *core*: `antt-refiner`, which is the *host* of a comparison. *Task*: one run of a machine, whose values go with it.
//! - *frame*: one elimination of a stuck value, or a stretch of the machine's stack.
//! - *pen*: what a thread builds terms with. *Draft*: the terms of one task.
//! - *text*: a term that a value holds. *Reading*: a term that is read back from a value. *Read*: see [`reads`].
//! - *trial*: work within an allowance, given up when that is spent. *Attempt*: see [`conv`].
//! - *wire*: the kernel's byte format (wire.md). *Part*: one item, body or question in it. *Gift*: a body that comes later.
//! are whole, it cannot judge. A page that a comment names with no folder is in docs/kernel/.
//! code that knows of blanks. The kernel judges what is written; that a term says what its text means, and that the reads
//! copied, with blanks, a read-back to terms, and a writer of the wire's bytes. It is a copy so that the kernel links no
//! The values of the elaborator (docs/elaborator/crates.md): the evaluator, conversion and typing rules of `antt-judge`,
//! Words:
compile_error!("a limit unwinds to whoever catches it: antt-values needs panic = \"unwind\"");
mod audit;
mod check;
mod force;
mod kan;
mod native;
mod open;
mod place;
mod raw;
mod share;
mod show;
mod subst;
pub mod bitset;
pub mod blank;
pub mod close;
pub mod cof;
pub mod conv;
pub mod cube;
pub mod eval;
pub mod forced;
pub mod globals;
pub mod hash;
pub mod hold;
pub mod kept;
pub mod level;
pub mod limit;
pub mod machine;
pub mod moved;
pub mod read;
pub mod scope;
pub mod term;
pub mod value;
pub mod view;
pub mod write;
pub use bitset::BitSet;
pub use blank::{Blank, Frozen, LARGE_SOLUTION, News, Open, Opening};
pub use check::RefusedBy;
pub use cof::Subst;
pub use conv::{Pairs, Unfinished};
pub use cube::FIELDS;
pub use globals::{ConId, DataId, DefId, RecId, SymId, data, held, need, reads, shape};
pub use hash::{Map, Set};
pub use held::Held;
pub use level::{FIRST_BLANK, GONE, MAX_WRITTEN};
pub use limit::{Limit, narrow};
pub use machine::{Exact, Machine};
pub use moved::{Puts, Reach};
pub use need::{Late, Limits, Session, Source, Worker};
pub use place::{At, Given};
pub use read::{Ren, Sent, Stop, Way, Why};
pub use scope::{Cx, Entry, Scope};
pub use term::{Binder, BlankId, DIM, LEVEL, Labels, Level, Levels, Name, Node, SYM, Tm, tag};
pub use value::{Kind, Lenv, Run, Tag, Val};
pub use view::{Sort, Stopped, View};
pub use write::Writer;
use globals::{load, text};
