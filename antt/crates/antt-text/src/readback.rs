











        (0..ls.len()).for_each(|j| ts.level_arg_id(ls, j).hash(h));
        _ => {}
        applied = f;
        parts.push(p);
        Tm::Con(c, _) | Tm::PathCon(c, _) => c.hash(h),
        Tm::DataTy(s, _) | Tm::Elim(s, _) => s.hash(h),
        Tm::Def(d, _) | Tm::CofSym(d) => d.hash(h),
        Tm::Lit(l) => l.hash(h),
        Tm::Proj(_, f) => f.hash(h),
        Tm::Rec(fs) | Tm::RecTy(fs) => (0..fs.len()).for_each(|j| ts.field(fs, j).0.hash(h)),
        Tm::RecordTy(r, _) => r.hash(h),
        Tm::Type(l) => l.hash(h),
        Tm::Var(i) => i.hash(h),
    (parts[1..].iter()).fold(parts[0], |f, &p| ts.add(Tm::App(f, p)))
    /// (To compute the cases can still drop what they name.)
    /// a constructor at as many fields, which are the last terms on the stack
    /// a goal's type, the result of a Π that stands so, or a component of a Σ or a record type that stands so
    /// among the arguments that the stuck eliminator is applied to, counted from the first
    /// and any other as it was written, but for a pattern's call, whose arguments are all computed. It is a term of the context in which `computed` stands, and no part of the term that was read.
    /// anywhere else, and the type of a hypothesis that fits its line: rule 4 does not apply
    /// Empty: the call was argued, or proposed where no type can move.
    /// end are the arguments, the first at the bottom.
    /// For each of `args`, whether nothing has been argued of its type. If any is marked, the call is shown only if its values are found to have the declared types.
    /// how many arguments the eliminator takes after what it eliminates
    /// how many entries the motive's environment has
    /// how many variables the context has in which the three stand
    /// in the environment of the motive, counted from the outermost
    /// its body computes to its eliminator
    /// its body hands a step that holds the eliminator to the data type's `rec_below`: it recurses two constructors down
    /// of each hypothesis that the eliminator's text names, where it and its field stand in the environment
    /// The arguments of the function's call that the stuck eliminator is, as steps that each put one term on a stack. What is left there at the
    /// The call is not only proposed, and holds nothing that the eliminator's own text does not name: each argument from the environment is named there, or is a field whose hypothesis is.
    /// The call is only PROPOSED: nothing has been argued from the function's body. It is shown only where the evaluator finds that it computes to the stuck value.
    /// The call: a definition applied to arguments. One that `computed` holds too, or that is stuck itself, is read as the rest of the value is,
    /// the type of a field or of a hypothesis that is too wide for its line, or the result of a Π that stands so: rule 4 applies to it, and not to its components
    /// what the call has come to: a part of the term that was read
    /// what the eliminator is stuck on
    /// what the outermost eliminator that waits in `computed` is stuck on: a part of `computed`; none for constructors
    After(u32),
    AsAGoal,
    AsAHypothesis,
    Con(antt_terms::syntax::ConRef, u32),
    Env(u32),
    if let Tm::Def(_, ls)
    Inside,
    let mut parts = Vec::new();
    let node = ts.get(t);
    let parts = ts.arg_vec(run);
    match node {
    matches!(ts.get(applied), Tm::DataTy(..)).then(|| ts.add(Tm::Spec(ts.args(&parts))))
    parts.push(applied);
    parts.reverse();
    Plainly,
    pub after: u32,
    pub args: Vec<ArgumentFrom>,
    pub Box<dyn Fn(&Terms, Items<'_>, (TmId, Option<u64>)) -> Option<EliminatorOf> + Send + Sync>,
    pub call: TmId,
    pub computed: TmId,
    pub depth: u32,
    pub env: u32,
    pub function: antt_terms::syntax::DefId,
    pub holds_no_more: bool,
    pub proposed: bool,
    pub recurses_on: Vec<(u32, u32)>,
    pub stuck_on: Option<TmId>,
    pub unsure: Vec<bool>,
    std::mem::discriminant(&node).hash(h);
    StuckOn,
    ThroughAMemo,
    use std::hash::Hash;
    while let Tm::App(f, p) = ts.get(applied) {
    {
    | Tm::DataTy(_, ls)
    | Tm::Elim(_, ls)
    | Tm::PathCon(_, ls)
    | Tm::RecordTy(_, ls) = node
    }
    }
    }
#[allow(clippy::type_complexity)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Clone, Debug)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a read-back of values and the printers of its terms have in common.
///
/// A call that has come to a stuck eliminator that the match would not show as a call, or a pattern's call that has come to constructors. It stands written in the value, or is read off the eliminator's closure.
/// A hypothesis at a constructor runs wherever it is read, under binders too, so written out it can double with each constructor. So a reading that leaves definitions folded
/// An eliminator in a function's body: its own, or one inside a case. A stuck eliminator's motive is a closure over that body's term, whose environment
/// because read-back walks a shared part once for each mention: a value of forty shared nodes can take 2⁴⁰ steps.
/// Hashes what the node `t` holds beside its children and the name of its binder.
/// holds what the function was called with. A hypothesis or a Kan operation goes on with the same closure, so the environment is out of date for
/// How a definition is a function by cases.
/// How many steps the read-back of one value for a refusal's message is granted. A value that needs more is not shown. The bound is needed
/// it stands and [`EliminatorOf::holds_no_more`].
/// Once a clause of a function has been taken, its recursive call is the eliminator's induction hypothesis, and a match that is left over is a stuck eliminator. Neither has a name.
/// The line of a `tcoe` that is written `X p̄`, if `applied` begins with the name of a data type.
/// The term `X p̄` for the line of a `tcoe` whose parts are `run`.
/// This is the table that a session carries for that (`Globals::carrying`). It maps a motive, with a digest of the eliminator's own arguments if the reader has one, to a call, but only where the call unfolds wherever
/// what the eliminator is applied to and for what hangs on that.
/// Where a value stands whose computed form is shown.
/// Where an argument of an [`EliminatorOf`]'s call, or a part of one, is found.
/// writes such a hypothesis as the function's call, if it is still a function, and so a stuck eliminator whose cases name one.
pub const SHOWN_STEPS: u64 = 65_536;
pub enum ArgumentFrom {
pub enum ByCases {
pub enum Stands {
pub fn hash_the_node(ts: &antt_terms::syntax::Terms, t: TmId, h: &mut impl std::hash::Hasher) {
pub fn spec_as_a_term(ts: &Terms, run: antt_terms::syntax::Args) -> TmId {
pub fn spec_of(ts: &Terms, mut applied: TmId) -> Option<TmId> {
pub struct CallsTold(
pub struct EliminatorOf {
pub struct WrittenCall {
use antt_terms::published::Items;
use antt_terms::syntax::{Terms, Tm, TmId};
}
}
}
}
}
}
}
}
