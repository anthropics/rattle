// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a read-back of values and the printers of its terms have in common.

use antt_terms::published::Items;
use antt_terms::syntax::{Terms, Tm, TmId};

/// How many steps the read-back of one value for a refusal's message is granted. A value that needs more is not shown. The bound is needed
/// because read-back walks a shared part once for each mention: a value of forty shared nodes can take 2⁴⁰ steps.
pub const SHOWN_STEPS: u64 = 65_536;

/// Once a clause of a function has been taken, its recursive call is the eliminator's induction hypothesis, and a match that is left over is a stuck eliminator. Neither has a name.
/// A hypothesis at a constructor runs wherever it is read, under binders too, so written out it can double with each constructor. So a reading that leaves definitions folded
/// writes such a hypothesis as the function's call, if it is still a function, and so a stuck eliminator whose cases name one.
///
/// This is the table that a session carries for that (`Globals::carrying`). It maps a motive, with a digest of the eliminator's own arguments if the reader has one, to a call, but only where the call unfolds wherever
/// it stands and [`EliminatorOf::holds_no_more`].
#[allow(clippy::type_complexity)]
pub struct CallsTold(
    pub Box<dyn Fn(&Terms, Items<'_>, (TmId, Option<u64>)) -> Option<EliminatorOf> + Send + Sync>,
);

/// How a definition is a function by cases.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ByCases {
    /// its body computes to its eliminator
    Plainly,
    /// its body hands a step that holds the eliminator to the data type's `rec_below`: it recurses two constructors down
    ThroughAMemo,
}

/// An eliminator in a function's body: its own, or one inside a case. A stuck eliminator's motive is a closure over that body's term, whose environment
/// holds what the function was called with. A hypothesis or a Kan operation goes on with the same closure, so the environment is out of date for
/// what the eliminator is applied to and for what hangs on that.
#[derive(Clone, Debug)]
pub struct EliminatorOf {
    pub function: antt_terms::syntax::DefId,
    /// how many entries the motive's environment has
    pub env: u32,
    /// how many arguments the eliminator takes after what it eliminates
    pub after: u32,
    /// The arguments of the function's call that the stuck eliminator is, as steps that each put one term on a stack. What is left there at the
    /// end are the arguments, the first at the bottom.
    pub args: Vec<ArgumentFrom>,
    /// The call is only PROPOSED: nothing has been argued from the function's body. It is shown only where the evaluator finds that it computes to the stuck value.
    pub proposed: bool,
    /// For each of `args`, whether nothing has been argued of its type. If any is marked, the call is shown only if its values are found to have the declared types.
    /// Empty: the call was argued, or proposed where no type can move.
    pub unsure: Vec<bool>,
    /// The call is not only proposed, and holds nothing that the eliminator's own text does not name: each argument from the environment is named there, or is a field whose hypothesis is.
    /// (To compute the cases can still drop what they name.)
    pub holds_no_more: bool,
    /// of each hypothesis that the eliminator's text names, where it and its field stand in the environment
    pub recurses_on: Vec<(u32, u32)>,
}

/// Where an argument of an [`EliminatorOf`]'s call, or a part of one, is found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgumentFrom {
    /// in the environment of the motive, counted from the outermost
    Env(u32),
    /// what the eliminator is stuck on
    StuckOn,
    /// among the arguments that the stuck eliminator is applied to, counted from the first
    After(u32),
    /// a constructor at as many fields, which are the last terms on the stack
    Con(antt_terms::syntax::ConRef, u32),
}

