// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The core of the elaborator (docs/elaborator/crates.md): from the tree of a group to the parts that the kernel is given, or to a
//! refusal as data.
//! Each rule is a method of `El`. A comparison solves a blank only where the solution is forced, and what cannot be told yet waits
//! (wait.rs).
//! One run over a group decides whether it is admitted. A group that was read as a sketch and met no hole is read anew as finished text.
//! Further runs find the words of a refusal, one of them by guessing what is left open; none admits a declaration (drive.rs).
//! Comments cite docs/elaborator/: "s4 §4.5" is a chapter and its section, "matches 11.8" a section of matches/.
//!
//! Words: a *blank* is a metavariable, and a *stand-in* a blank in the place of a term whose check is postponed. A *walk* is one run of
//! the unifier over a pair. The *horizon* is the end of a text, where all that is postponed gets every means, and a postponed term its
//! *last word*: what it does if nothing else decides it. A *sketch* is a group with a hole in its text. Text is *owed* until the kernel
//! has been asked about it; a recursive call is *served* by its hypothesis. The *wire* is the byte format in which parts go to the
//! kernel, and the *copy* is the evaluator of antt-values.
//! A *holder* is the definition that has the body of an abstract function, a *twin* an `abbrev` over just the parameters that it uses,
//! and a *guest* text that a plug-in has had read.
#![forbid(unsafe_code)]
#![allow(clippy::type_complexity)]

#[cfg(test)]
extern crate self as antt_refiner;

mod ahead;
mod audit;
mod block;
mod call;
mod con;
mod cube;
mod cx;
mod data;
mod data_cons;
mod data_faces;
mod decl;
mod derived;
mod determined;
mod drive;
mod ends;
mod face;
mod fit;
mod former;
mod head;
mod hole;
mod hover;
mod items;
mod keys;
mod lam;
mod lead;
mod levels;
mod lift;
mod literal;
mod look;
mod matches;
mod open;
mod pass;
mod pattern;
mod record;
mod record_decl;
mod reread;
mod rules;
mod seal;
mod section;
mod skeleton;
mod solver;
mod task;
mod text;
mod told;
mod unify;
mod wait;

pub use drive::{Items, Worker, group, limit_of};
pub use reread::{LeftOut, Reread, There, reread};
pub use solver::Solver;
pub use task::{
    has_one_element_at_sight, holds_data, holds_types, is_a_statement_at_sight, is_plainly_data,
    may_hold_data,
};

use antt_tree::call::Tactics;
use antt_tree::looks::Looks;
use antt_tree::made::Mode;
use antt_tree::{Finding, Place, Tree};
use antt_values::{Machine, Name, Node, Tm, Val};
use cx::{Ambient, Called, Cx, Named};
use rules::{Goal, Sort};

type Res<T = ()> = Result<T, Finding>;
