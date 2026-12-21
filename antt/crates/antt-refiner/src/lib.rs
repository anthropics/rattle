













                ..out
                val: self.later(cx, out.tm),
            _ => out,
            self.spelled[n.ix()] = self.m.name(self.tree.name(n));
            Val::NONE => Out {
            },
        if self.spelled[n.ix()] == Name(0) {
        let val = Val::NONE;
        match out.val {
        Out { tm, val }
        self.m.out().mk(node)
        self.spelled[n.ix()]
        }
        }
    /// a hole is written in the group's text
    /// comparisons with nothing open may be left to the kernel
    /// the first refusal for what was not admitted that a rule has passed over
    /// The kernel's name of this spelling.
    /// the kernel's names for the tree's; 0 until asked
    /// the same, for the looks that each group takes again of what is found aside (ends.rs)
    /// this run guesses what nothing forces, for notes alone
    /// this run is made for a refusal's words
    /// With its value. The term's check has held.
    calls: call::State,
    decls: decl::State,
    ends: ends::State,
    Err(Finding::declined(at, why))
    faces: face::State,
    fn mk(&mut self, node: Node<'_>) -> Tm {
    fn name(&mut self, n: antt_tree::Name) -> Name {
    fn term(tm: Tm) -> Out {
    fn valued(&mut self, cx: Cx, out: Out) -> Out {
    guessing: bool,
    has_one_element_at_sight, holds_data, holds_types, is_a_statement_at_sight, is_plainly_data,
    items: items::State,
    keys: keys::State,
    leaves: bool,
    levels: levels::State,
    lifts: lift::State,
    looked: look::State,
    looks: &'a dyn Looks,
    m: &'a mut Machine<'h>,
    matches: matches::State,
    may_hold_data,
    mode: &'a Mode,
    names: cx::Names,
    now: wait::Now,
    read: text::Reading,
    records: record::State,
    rests_on: Option<Finding>,
    sees: &'a dyn Looks,
    skeletons: skeleton::Skeletons,
    sketch: bool,
    spelled: Vec<Name>,
    tactics: &'a dyn Tactics,
    tasks: task::State,
    tm: Tm,
    told: told::Told,
    tree: &'a Tree,
    unifier: unify::State,
    val: Val,
    w: wait::Waiting,
    wording: bool,
    }
    }
    }
    }
#![allow(clippy::type_complexity)]
#![forbid(unsafe_code)]
#[cfg(test)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (wait.rs).
//! *last word*: what it does if nothing else decides it. A *sketch* is a group with a hole in its text. Text is *owed* until the kernel
//! A *holder* is the definition that has the body of an abstract function, a *twin* an `abbrev` over just the parameters that it uses,
//! and a *guest* text that a plug-in has had read.
//! Comments cite docs/elaborator/: "s4 §4.5" is a chapter and its section, "matches 11.8" a section of matches/.
//! Each rule is a method of `El`. A comparison solves a blank only where the solution is forced, and what cannot be told yet waits
//! Further runs find the words of a refusal, one of them by guessing what is left open; none admits a declaration (drive.rs).
//! has been asked about it; a recursive call is *served* by its hypothesis. The *wire* is the byte format in which parts go to the
//! kernel, and the *copy* is the evaluator of antt-values.
//! One run over a group decides whether it is admitted. A group that was read as a sketch and met no hole is read anew as finished text.
//! refusal as data.
//! The core of the elaborator (docs/elaborator/crates.md): from the tree of a group to the parts that the kernel is given, or to a
//! the unifier over a pair. The *horizon* is the end of a text, where all that is postponed gets every means, and a postponed term its
//! Words: a *blank* is a metavariable, and a *stand-in* a blank in the place of a term whose check is postponed. A *walk* is one run of
/// A term that has been built, and its value if that is at hand (else `Val::NONE`).
/// One run over one group.
/// The run ends with no verdict on the text.
extern crate self as antt_refiner;
fn declined<T>(at: Place, why: &'static str) -> Res<T> {
impl El<'_, '_> {
impl Out {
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
struct El<'a, 'h> {
struct Out {
type Res<T = ()> = Result<T, Finding>;
use antt_tree::call::Tactics;
use antt_tree::looks::Looks;
use antt_tree::made::Mode;
use antt_tree::{Finding, Place, Tree};
use antt_values::{Machine, Name, Node, Tm, Val};
use cx::{Ambient, Called, Cx, Named};
use rules::{Goal, Sort};
}
}
}
}
}
};
