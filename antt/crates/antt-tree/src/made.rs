// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a group is asked for, what it puts to the kernel, and what it gives back.

use crate::Name;
use crate::call::{self, No, Task};
use crate::finding::parts::Sortless;
use crate::finding::{
    Blank, BlankOrigin, Finding, KernelKind, Limit, Said, Shown, Sym, Thing, Told, Unsolved,
};
use crate::ids::{Item, Level, Place};
use crate::rows::{Fixity, How, Implicit, Kernel};
use crate::syntax::{TmId, Var};

#[derive(Clone, Debug, PartialEq)]
pub struct Mode {
    pub ask: Ask,
    /// a declaration with holes stands by its signature
    pub allow_holes: bool,
    /// [`Made::hovers`] are wanted
    pub hovers: bool,
    /// a tactic that refuses may try more, to add advice to its words
    pub advice: bool,
    pub asked: Asked,
    /// The run tries a probe `{! e !}`: the tree has `e` where the probe stood, at this place. `true`: only the notes of the tactics in
    /// `e` are wanted.
    pub probe: Option<(Place, bool)>,
    /// the limits of the group's task: steps, bytes of values, the lowest address of the stack
    pub steps: u64,
    pub bytes: u64,
    pub floor: usize,
}

/// What else an editor asks, where hovers are wanted, or a host.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Asked {
    /// types only of what lies inside this stretch
    pub within: Option<Place>,
    /// the terms of the nodes that cover this stretch ([`Shows::Term`])
    pub terms_over: Option<Place>,
    /// [`Made::filled`], and no types; a term is read only if its place touches this stretch
    pub fillings: Option<Place>,
    /// the expected types around a refusal, and with hovers around a hole, of which the host wants parts ([`Shows::Goal`])
    pub goals: bool,
    /// the work that reading one type back may take, if more than a message's term gets
    pub work: u64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Ask {
    Whole,
    /// An abstract function by its signature: the symbol, the holder with no body yet, the constant. The body is not read.
    Statement,
    /// Up to the `open` line at which the tree is cut off, for [`Made::opened`]. Nothing is put.
    UpToTheOpen,
    /// What is derived from the tree's data declaration, which was admitted under this id before the prelude was whole.
    Derived(u32),
}

/// One part for the kernel (docs/kernel/wire.md).
#[derive(Clone, Debug, PartialEq)]
pub struct Part {
    pub what: What,
    /// whether a refusal is to say more than its kind
    pub worded: bool,
    /// the item's whole name; empty for a question
    pub name: String,
    /// a part of tag 1, 2, 3 or 5 (docs/kernel/wire.md), whose names and levels count from 0
    pub bytes: Vec<u8>,
    /// where a refusal of it stands, unless it names one of these nodes
    pub place: Place,
    pub places: Vec<(u32, Place)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum What {
    Def(Role),
    /// the whole names of the sorts and of the constructors
    Data(Vec<String>, Vec<String>),
    Record,
    Question(About),
}

/// Names and shapes: s4 §4.12, §4.14, §4.15; Appendix B.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// what the row stands for: a definition, an axiom, a sealed constant
    Declared,
    /// a declaration with holes, by its type alone
    Assumed,
    Symbol,
    /// `f.@unfolding`
    Holder,
    Twin,
    Where,
    Call,
    Shared,
    /// `x.@unfold-k`, and what holds its body
    Form,
    HolderOfAForm,
    /// `R.f`
    Projection,
    /// s6 §6.7
    Derived,
    /// `h.@clauses`
    Clauses,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum About {
    /// a written clause, or a case of an `elim`, computes as written
    Clause,
    /// text that was read and is in no term
    Dropped,
    /// a tactic's proof, which it writes another way after a no
    Proof,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    Yes,
    /// of a question: the sides differ
    Differ,
    /// the session keeps the words under that number
    No(KernelKind, Said, Option<Place>),
    Limit(Limit, Said),
}

#[derive(Debug, Default)]
pub struct Made {
    /// Refused, declined or at a limit. `None`: admitted, or with holes or open blanks.
    pub stop: Option<Finding>,
    /// One for each name, in order: a function; a block's members; a record, then its fields; each sort, then its constructors; what an
    /// `open` defines.
    /// Empty where the group stopped before it knew: all are then unadmitted.
    pub rows: Vec<Declared>,
    /// Of a data declaration. If one of these, or a record's projection, is refused, `stop` says so and `rows` still name the type, which
    /// stays.
    pub derived: Vec<(crate::ids::Sort, crate::rows::Derived)>,
    /// of an `open`: what each listed name is
    pub opened: Option<Vec<Opened>>,
    /// Of functions with holes or open blanks: what their bodies have put lies after this mark and goes once all is told. The signatures
    /// that were put last stay.
    pub lifted: Option<crate::looks::Mark>,
    /// how far the signature got by itself
    pub signature: Signature,
    pub holes: Vec<Hole>,
    /// blanks that nothing determined
    pub unsolved: Vec<Unsolved>,
    pub notes: Vec<Note>,
    pub hovers: Vec<Hover>,
    pub filled: Vec<Filled>,
    /// by the blank of a hole
    pub found_again: Vec<(Blank, FoundAgain)>,
    /// What tactics have said, by the numbers in `Matter::ByATactic` and `NoteKind::Tactic`, each with the number of its task if it shows
    /// terms.
    pub nos: Vec<(No, Option<u32>)>,
    pub remarks: Vec<(call::Note, Option<u32>)>,
    pub tasks: Vec<Task>,
    /// what the handles of all these stand for; a term is the number of a node of `shown`
    pub told: Told<u32, Level>,
    /// nodes as on the wire, whose names and levels count from 0, and one form more, which no kernel reads: a blank is tag 51, its number,
    /// how many of the first variables it shares, how many it skips, and the terms for the rest of its context; level blank k is parameter
    /// 65536 + k
    pub shown: Vec<u8>,
    /// Filling in `told` and `shown` stopped, at this limit or on a fault: they are empty.
    pub untold: Option<Option<Limit>>,
    /// of a definition in blocks: which of their parameters it uses
    pub uses: Option<Vec<bool>>,
    /// the holes that a group may hold though it is admitted: those of a term in reserve that was never read
    pub holes_spared: Vec<crate::syntax::TmId>,
    /// what was said where the core's code broke, in any run
    pub broke: Vec<String>,
    /// some of that was before the verdict, and not where words were made
    pub broke_deciding: bool,
    pub steps: u64,
    /// if a limit stopped the search for what determines implicit arguments: whose they are, and their names
    pub examined: Option<(Thing, Vec<String>)>,
    /// if a single charge was larger than the limit: the steps before it
    pub one_charge: Option<u64>,
    /// those of the run that took most
    pub largest: u64,
    /// the most work beside evaluation that a run did, five units to a step
    pub beside: u64,
    /// Each time a tactic was run, with the steps of its task; a note's `@making` is a number here. One that is no case of the call (it
    /// waited, or is of an earlier run) has no call.
    pub calls: Vec<(Option<crate::syntax::TmId>, u64)>,
    /// `steps`, by [`Phase`]
    pub phases: [u64; 6],
    /// a run that has guessed what is left open, and ended with nothing open: its `told.fits`
    pub guessed: Option<Box<Made>>,
    pub peak_bytes: u64,
    /// how many terms cost too much to be compared with what they were made from
    pub unheld: u32,
    /// the words of a panic while terms were compared with what they were made from, which moves no verdict
    pub hold_broke: Option<String>,
    /// of a run of many steps: the definitions that it unfolded, with how often
    pub unfolded: Vec<(u32, u64)>,
    /// the longest first
    pub solved_late: Vec<SolvedLate>,
    /// of a run of many steps: the solutions that took long to write out, the largest first
    pub large: Vec<SolvedLate>,
    /// the most steps first
    pub own_work: Vec<OwnWork>,
    /// blanks made and solved
    pub blanks: (u32, u32),
    /// clauses whose right side was carried over from the compiled case (s6 §6.8): by a rule of the text, and since it could not be read
    /// apart
    pub carried: (u32, u32),
}

/// A blank with its place, its origin and its binder's name (s7 §7.1). `steps`: in `solved_late`, how long comparisons went on without
/// it; in `large`, how long writing its solution took.
#[derive(Clone, Debug)]
pub struct SolvedLate {
    pub at: Place,
    pub origin: BlankOrigin,
    pub binder: Option<(Sym, String)>,
    pub steps: u64,
}

/// Work that no text asks for by name, where it took many steps (s7 §7.1).
#[derive(Clone, Debug)]
pub struct OwnWork {
    pub doing: Doing,
    pub whose: Option<LeftOut>,
    pub steps: u64,
    /// of the term that it made: its nodes as a graph, and as a tree if that could be counted
    pub term: Option<(u64, Option<u64>)>,
}
