// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Recursion (section 11).
//!
//! A split is a plain case analysis and gives no hypothesis. Recursion is a node of its own in the
//! tree, on one variable y of the state at which it stands. Where the nodes stand, which of two forms
//! each takes and which earlier arguments each lets a call vary are read from the clauses' text and
//! from declarations; the judgments that are asked are premises, whose "no" refuses. 11.3's
//! step 3 is the one that does otherwise, and the section's "Stability" says why it is harmless.
//!
//! **Who calls what.** [`crate::tree::node`] asks [`place`] at every node, once 4.5 has named the
//! column. On [`Placed::Ind`] it hands the [`NodeAt`] to [`crate::split::split`], which makes 11.6's
//! node; on [`Placed::Rec`] it calls [`node`], which makes 11.7's and calls the tree back for what
//! stands beneath. At a leaf with a call still unserved it refuses by [`left_at_a_leaf`]. The
//! elaborator calls [`serve()`] from inside a body, wherever it meets a call (11.8, 19.8).
//!
//! Functions declared together (11.9) are [`together()`]'s.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

use crate::deriv::{NodeAt, Outcome, Rec, RecParts, Split};
use crate::judge::{self, Formed};
use crate::sem::{
    Ask, Asked, At, Bound, Declared, ElimHead, FaceKind, Hint, Open, Premise, Rule, SegEntry, Sem,
    SortOf, Tm, TypeHead, Typed, Types, V, Var,
};
use crate::state::{
    Down, Entry, InAStep, Label, Named, NodeId, NodeKind, NodeRecord, Nodes, Part, Parts, Role,
    State, Variable, served_among,
};

use crate::text::{CallArg, CallId, Clause, Function, Pat, PatPlace, PatVar, Pool, Unserved};
use crate::tree::{self, Alive};
use crate::why::{
    CallAt, Column, Descent, EntryKind, FailedOf, Fault, HeadKind, Invariant, Made, Passed,
    PassedWhy, Why, WhyEntry,
};
use crate::{faces, lower, split, unify};

pub(crate) mod descent;
#[cfg(test)]
mod fixtures;
#[cfg(test)]
mod from_text;
mod reach;
mod serve;
#[cfg(test)]
mod tests;
mod together;

pub use serve::serve;

/// The names in what `clause` writes at column j; none if it writes no constructor or tuple there (11.2a).
pub fn names_beneath<T: Types>(
    f: &Function<T>,
    clause: &Clause<T>,
    j: usize,
) -> Option<Vec<PatVar>> {
    let Some(descent::Written::Pat(p @ (Pat::Con { .. } | Pat::Tuple { .. }))) =
        descent::column(f, clause, j)
    else {
        return None;
    };
    let (mut todo, mut names) = (vec![p], Vec::new());
    while let Some(p) = todo.pop() {
        match p {
            Pat::Variable { name, .. } => names.push(*name),
            Pat::Con {
                explicit, named, ..
            } => todo.extend(explicit.iter().chain(named.iter().map(|n| &n.pat))),
            Pat::Tuple { parts, .. } => todo.extend(parts),
            Pat::Blank { .. } | Pat::Dimension { .. } | Pat::WithHypothesis { .. } => {}
        }
    }
    Some(names)
}

/// Whether `a` is what `clause` writes at column j, written again; a blank inside `a` fits whatever the clause writes there (11.2).
pub fn is_written_again<T: Types>(
    f: &Function<T>,
    clause: &Clause<T>,
    j: usize,
    a: &CallArg<T>,
) -> bool {
    descent::column(f, clause, j).is_some_and(|p| descent::same(a, &p))
}

/// The part of what `clause` writes at column j to which `steps` lead, each a constructor and a position among its explicit arguments; none if the clause does not write them (11.2a).
pub fn part_written<'c, T: Types>(
    f: &Function<T>,
    clause: &'c Clause<T>,
    j: usize,
    steps: &[(T::Con, usize)],
) -> Option<&'c Pat<T>> {
    let descent::Written::Pat(whole) = descent::column(f, clause, j)? else {
        return None;
    };
    steps.iter().try_fold(whole, |p, (c, k)| match p {
        Pat::Con { cons, explicit, .. } if cons.contains(c) => explicit.get(*k),
        _ => None,
    })
}

pub use together::together;

use descent::{InClause, Reads};

/// What 11.3 says at a tree node N.
pub enum Placed<T: Types> {
    /// No recursion node stands at N.
    Nothing,
    /// N's own split is an `ind` node (11.6). What it serves leaves S.
    Ind(NodeAt<T>),
    /// A `rec` node on this variable is to stand above N, on account of this text, and a cube bars it (14.4 (a)): the variable is to be moved, and
    /// the search made again.
    InsideACube(T::Var, T::At),
    /// A `rec` node stands above N (11.7); the search is then made again at N. What it serves leaves
    /// S.
    Rec {
        /// y.
        y: T::Var,
        /// What 11.3 to 11.5 found for it.
        at: NodeAt<T>,
    },
}

/// A call's id and span, as a refusal tells them.
fn call_at<T: Types>(c: InClause<'_, T>) -> CallAt<T> {
    CallAt::of(c.call)
}

/// Whether `place` is `above`, or lies beneath it.
pub(crate) fn at_or_beneath<T: Types>(place: &PatPlace<T>, above: &PatPlace<T>) -> bool {
    place.column == above.column && place.path.starts_with(&above.path)
}

/// [`Alive::reads_at`], of the call's clause.
fn read_at<'a, T: Types>(
    alive: &'a [Alive<T>],
    c: &InClause<'_, T>,
    place: &'a PatPlace<T>,
) -> &'a PatPlace<T> {
    let clause = alive.iter().find(|a| a.clause == c.clause.id);
    clause.map_or(place, |a| a.reads_at(place))
}

pub(crate) fn same_place<T: Types>(a: &PatPlace<T>, b: &PatPlace<T>) -> bool {
    a.path.len() == b.path.len() && at_or_beneath(a, b)
}

/// Beneath N₀, a split at a type that is declared with a path constructor, an entry is **later** if it
/// stands after the place where N₀'s variable stood: the reach's copies, Δ₂, and what splits and openings
/// have made of them. Any other is **earlier**: what stood before, and a case's own fields (11.3, "Beneath a
/// split at a higher inductive type"). Later entries answer to each other across N₀'s cases by their
/// places. `node` is N₀'s record.
fn later<T: Types>(node: &NodeRecord<T>, place: &PatPlace<T>) -> bool {
    node.telescope.iter().any(|row| {
        matches!(row.part, Part::Reach | Part::After)
            && row
                .place
                .as_ref()
                .is_some_and(|above| at_or_beneath(place, above))
    })
}

/// The constructor that the path has taken at a place that it has split: the label has it there.
fn taken_at<T: Types>(label: &Label<T>, place: &PatPlace<T>) -> Option<T::Con> {
    let mut slot = *label.columns.get(place.column)?;
    for step in place.path.iter() {
        slot = label.row(slot).parts.at(*step)?;
    }
    match &label.row(slot).parts {
        Parts::Con(c, _) => Some(*c),
        Parts::Whole | Parts::Tuple(..) => None,
    }
}

/// S for a candidate, with what the pool's rule wants known of it.
struct Searched<'a, T: Types> {
    /// S: the node's own; for a later candidate, S⁺(N) together with the node's own.
    calls: Vec<CallId>,
    /// The records of all the splits with a pool that the candidate is later than, N₀'s, the outermost's, first. Empty: it
    /// is later than no such split.
    later_than: Vec<&'a NodeRecord<T>>,
}

impl<T: Types> Searched<'_, T> {
    /// S for a candidate that is later than no N₀: the node's own.
    fn own(unserved: &Unserved) -> Self {
        Searched {
            calls: unserved.own.clone(),
            later_than: Vec::new(),
        }
    }
}

/// The place of the variable that a node has in hand, if it stands at one.
fn place_in_hand<T: Types>(node: &NodeRecord<T>) -> Option<&PatPlace<T>> {
    let in_hand = node.telescope.iter().find(|row| row.part == Part::InHand);
    in_hand.and_then(|row| row.place.as_ref())
}

/// S, for a candidate that stands at `place` (11.3, "Beneath a split at a higher inductive type"). A candidate
/// that is later than no N₀ above has the node's own. One that is later has S⁺(N), made from the
/// [`crate::text::Pool`] of the outermost such N₀, together with the node's own.
fn s_at<'a, S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &'a State<S::T>,
    unserved: &Unserved,
    place: &PatPlace<S::T>,
) -> Made<S, Searched<'a, S::T>> {
    let is_later = |node: u32| later(st.node(NodeId(node)), place);
    let Some(pool) = unserved.pools.iter().find(|pool| is_later(pool.node)) else {
        return Ok(Searched::own(unserved));
    };
    // "Later" is told against every split with a pool that the candidate is later than, N₀ first.
    let later_than: Vec<&NodeRecord<S::T>> = (unserved.pools.iter())
        .filter(|pool| is_later(pool.node))
        .map(|pool| st.node(NodeId(pool.node)))
        .collect();
    let by = Asked::new(Rule::Search, Premise::Declared);
    // S⁺ is the pool, which is S at N₀ less what N₀ itself serves, less each call that descends at a place
    // beneath such a split's column in its own clause: that one stays in its own case's S.
    let mut calls = Vec::new();
    for c in descent::calls(f, &pool.calls) {
        let mut for_its_own_case = false;
        for x in later_than.iter().filter_map(|n| place_in_hand(n)) {
            let descends = descent::descends_beneath(s, f, c, x);
            for_its_own_case |= st.asked(descends, s, by, &[], c.call.at)?;
        }
        if !for_its_own_case {
            calls.push(c.call.id);
        }
    }
    for (number, node) in st.nodes.iter().enumerate().skip(pool.node as usize + 1) {
        let Some(split_at) = place_in_hand(node) else {
            continue;
        };
        // An earlier node takes nothing out and restricts nothing.
        if !later_than.iter().all(|n| later(n, split_at)) {
            continue;
        }
        // What a later node above N serves leaves S⁺(N).
        if let NodeKind::Ind(recursion) | NodeKind::Rec(recursion) = &node.kind {
            calls.retain(|c| served_among(&recursion.serves, *c).is_none());
        }
        // A `rec` node and an opening restrict nothing. A split with a pool of its own restricts unless the
        // candidate is later than that split too.
        let another_pool = |pool: &Pool| pool.node as usize == number && is_later(pool.node);
        if matches!(node.kind, NodeKind::Rec(_) | NodeKind::Opening(_))
            || unserved.pools.iter().any(another_pool)
        {
            continue;
        }
        // Kept are the calls whose clause writes, at the place that was split, the constructor of the case taken.
        let Some(taken) = taken_at(&st.label, split_at) else {
            continue;
        };
        let mut kept = Vec::new();
        for c in descent::calls(f, &calls) {
            let written = descent::pattern_at(s, f, c.clause, split_at, c.call.at);
            if let Some(descent::Written::Pat(pattern)) =
                st.asked(written, s, by, &[], c.call.at)?
                && descent::writes(pattern, taken)
            {
                kept.push(c.call.id);
            }
        }
        calls = kept;
    }
    // S⁺(N), together with the node's own.
    let already: HashSet<CallId> = calls.iter().copied().collect();
    calls.extend(unserved.own.iter().filter(|c| !already.contains(c)));
    Ok(Searched { calls, later_than })
}

/// The head form of a variable's type at a data type, with the declaration.
struct AtData<T: Types> {
    declared: Rc<Declared<T>>,
    sort: T::Sort,
    levels: Vec<T::Lv>,
    ps: Vec<Typed<T::V>>,
    indices: Vec<Typed<T::V>>,
}

/// The head form of a candidate's type at a data type (11.3, 3; 11.9.2, 1). None: it is another former's, and the
/// candidate is passed over. A type with no head form refuses where it is asked (2.2).
fn at_data<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    candidate: &Variable<S::T>,
    at: At<S>,
) -> Made<S, Option<AtData<S::T>>> {
    let y = candidate.bound.typed();
    let by = Asked::new(Rule::Search, Premise::TypeHead);
    let (head, _) = st.formed(s, y.ty, by, at, |s| {
        let why = Why::NotData {
            x: Some(st.tell(&Entry::Variable(candidate.clone()))),
            scrutinee: y,
            pattern: at,
            head: HeadKind::Stuck,
        };
        st.refused(s, why, at)
    })?;
    let Formed::Data {
        sort,
        levels,
        ps,
        indices,
    } = head
    else {
        return Ok(None);
    };
    let declared = s.declared(sort, at);
    let by = Asked::new(Rule::Search, Premise::Declared);
    let declared = st.asked(declared, s, by, &[y], at)?;
    Ok(Some(AtData {
        declared,
        sort,
        levels,
        ps,
        indices,
    }))
}

/// The search at a tree node N (11.3, 11.4, 11.5): the first recursion candidate that is not passed
/// over, with what its node generalizes. `column` is N's split variable, if N is a split; `alive`
/// are the clauses alive at N; `unserved` is S. It asks all of 11.5's premises and refuses there. It
/// changes no state: [`crate::tree::node`] acts on the answer.
pub fn place<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    column: Option<Var<S>>,
    alive: &[Alive<S::T>],
    unserved: &Unserved,
) -> Made<S, Placed<S::T>> {
    let search = Search {
        f,
        st,
        column: column.and_then(|x| st.position(x)),
        alive,
        unserved,
    };
    // 11.3, 2: N's split variable, then Δ's order.
    let others = (0..st.delta.len()).filter(|&i| Some(i) != search.column);
    for i in search.column.into_iter().chain(others) {
        if let Some(placed) = search.at_the_candidate(s, i, false)? {
            return Ok(placed);
        }
    }
    if let Some(i) = search.column
        && let Some(placed) = search.at_the_candidate(s, i, true)?
    {
        return Ok(placed);
    }
    search.at_a_face_that_names_a_field(s)
}

/// The rule and premise under which the text and the declarations are read.
const TEXT: Asked = Asked {
    rule: Rule::Search,
    premise: Premise::Declared,
};

/// What [`place`] has in hand at N.
struct Search<'a, T: Types> {
    f: &'a Function<T>,
    st: &'a State<T>,
    /// The position of N's split variable.
    column: Option<usize>,
    alive: &'a [Alive<T>],
    unserved: &'a Unserved,
}

/// The calls of S as a candidate sorts them (11.3, 1): those that descend, each with its steps and with how many
/// arguments an infinitary part has; and those that repeat.
type Sorted<'f, T> = (
    Vec<(InClause<'f, T>, Vec<Down<T>>, usize)>,
    Vec<InClause<'f, T>>,
);

impl<'a, T: Types> Search<'a, T> {
    fn is_alive(&self, c: &InClause<'_, T>) -> bool {
        self.alive.iter().any(|a| a.clause == c.clause.id)
    }

    /// The pattern that a clause writes at a place, if it writes one there.
    fn pattern<S: Sem<T = T>>(
        &self,
        s: &mut S,
        clause: &'a Clause<T>,
        place: &PatPlace<T>,
        at: T::At,
    ) -> Result<Option<&'a Pat<T>>, FailedOf<S>> {
        let pattern = descent::pattern_at(s, self.f, clause, place, at);
        Ok(match self.st.asked(pattern, s, TEXT, &[], at)? {
            Some(descent::Written::Pat(p)) => Some(p),
            Some(descent::Written::Unwritten) | None => None,
        })
    }

    /// 11.3, 1 to 4, 11.4 and 11.5 for the entry at position `i`. None: it is no candidate, or is passed over.
    /// `keeping`: the second try, in which a call may keep the place.
    fn at_the_candidate<S: Sem<T = T>>(
        &self,
        s: &mut S,
        i: usize,
        keeping: bool,
    ) -> Made<S, Option<Placed<T>>> {
        let (f, st) = (self.f, self.st);
        // A dimension's pattern holds no constructor, so no call descends at one.
        let Some((y, place)) = st.delta[i]
            .as_variable()
            .and_then(|y| Some((y, y.place.as_ref()?)))
        else {
            return Ok(None);
        };
        let searched = s_at(s, f, st, self.unserved, place)?;
        if !searched.later_than.is_empty()
            && !self.a_later_candidate_may_be_taken(s, &searched.later_than, place)?
        {
            return Ok(None);
        }
        let calls = descent::calls(f, &searched.calls);
        let Some((read, span)) = self.by_the_text(s, &calls, place, keeping)? else {
            return Ok(None);
        };
        if keeping && !s.a_call_may_keep() {
            return Ok(None);
        }
        // 11.3, 3, its first half. It is asked before 11.3, 1 is through, for X.
        let Some(data) = at_data(s, st, y, span)? else {
            return Ok(None);
        };
        let Some((served, left)) = self.sorted_at(s, read, place, &data, keeping)? else {
            return Ok(None);
        };
        // 11.3, 3, its second half.
        let splits = Some(i) == self.column;
        if !splits && data.declared.below != Open::Open {
            return Ok(None);
        }
        // 11.4.
        let deep = served.iter().find(|(_, steps, _)| steps.len() > 1);
        let form = match (deep, data.declared.below) {
            (None, _) if splits => reach::Form::Ind,
            (_, Open::Open) => reach::Form::Rec,
            (Some((c, steps, _)), Open::ClosedByShape(closed_by)) => {
                let pattern = self.pattern(s, c.clause, place, c.call.at)?;
                let why = Why::NoBelow {
                    call: call_at(*c),
                    pattern: pattern.map_or(c.call.at, Pat::at),
                    depth: steps.len() as u32,
                    family: data.sort,
                    closed_by,
                };
                return Err(st.refused(s, why, c.call.at).into());
            }
            // Not the split variable, and no `Below`: it was passed over above.
            (None, Open::ClosedByShape(_)) => return Ok(None),
        };
        // (N's own variable has been moved already, if it can be)
        if !splits && faces::first_that_bars(&st.delta[..i]).is_some() {
            return Ok(Some(Placed::InsideACube(y.bound.var, span)));
        }
        // 11.3, 4, and 11.5.
        let node = reach::Node {
            y: i,
            form,
            declared: &data.declared,
            ps: &data.ps,
            indices: &data.indices,
            served,
            left,
            beneath: searched.later_than,
            whole: None,
            at: span,
        };
        let at = reach::find(s, f, st, self.alive, node)?;
        Ok(Some(match form {
            reach::Form::Ind => Placed::Ind(at),
            reach::Form::Rec => Placed::Rec { y: y.bound.var, at },
        }))
    }

    /// A later candidate is taken only at a tree node whose own variable is later, and only where a clause alive at N
    /// writes a constructor at the candidate's place (11.3, "Beneath a split at a higher inductive type").
    fn a_later_candidate_may_be_taken<S: Sem<T = T>>(
        &self,
        s: &mut S,
        later_than: &[&NodeRecord<T>],
        place: &PatPlace<T>,
    ) -> Result<bool, FailedOf<S>> {
        let own = (self.column).and_then(|x| self.st.delta[x].as_variable()?.place.as_ref());
        if !own.is_some_and(|own| later_than.iter().all(|n| later(n, own))) {
            return Ok(false);
        }
        let is_alive = |c: &&Clause<T>| self.alive.iter().any(|a| a.clause == c.id);
        for clause in self.f.clauses.iter().filter(is_alive) {
            let pattern = self.pattern(s, clause, place, clause.at)?;
            if pattern.is_some_and(descent::is_a_constructors) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// 11.3, 1, as far as the text and the declarations say it, before any type is asked: what each call of S writes
    /// at the place, and the span of the first that writes there what is not the pattern again. None: the entry is no
    /// candidate.
    fn by_the_text<'f, S: Sem<T = T>>(
        &self,
        s: &mut S,
        calls: &[InClause<'f, T>],
        place: &PatPlace<T>,
        keeping: bool,
    ) -> Result<Option<(Vec<(InClause<'f, T>, Reads<'f, T>)>, T::At)>, FailedOf<S>> {
        let mut read = Vec::new();
        for c in calls {
            let reads = descent::reads(s, self.f, *c, read_at(self.alive, c, place));
            read.push((*c, self.st.asked(reads, s, TEXT, &[], c.call.at)?));
        }
        let mut others = read
            .iter()
            .filter(|(_, reads)| matches!(reads, Reads::Other { .. }));
        let Some(span) = others.next().map(|(c, _)| c.call.at) else {
            return Ok(None);
        };
        // "A proper part at X" (11.2) wants X, but a text that is a proper part of the pattern at the data type of NO
        // candidate of the pattern's is one at no X. So where no call descends at any X, or a call alive here does
        // neither at every X, the entry is no candidate, and its type is not asked. (Of a pooled call that is not alive
        // here, "neither" is not final until X is known: [`Search::sorted_at`].)
        let (mut descends_at_some, mut neither_at_every) = (false, false);
        for (c, reads) in &read {
            match reads {
                Reads::Repeats => {}
                Reads::Neither => neither_at_every |= self.is_alive(c),
                Reads::Other { r, p } => {
                    let part = descent::a_part_by_some_candidate(s, r, p, c.call.at);
                    match self.st.asked(part, s, TEXT, &[], c.call.at)? {
                        true => descends_at_some = true,
                        false => {
                            let keeps = match keeping {
                                true => descent::keeps_by_some_candidate(s, r, p, c.call.at),
                                false => Ok(false),
                            };
                            let keeps = self.st.asked(keeps, s, TEXT, &[], c.call.at)?;
                            neither_at_every |= !keeps && self.is_alive(c);
                        }
                    }
                }
            }
        }
        Ok((descends_at_some && !neither_at_every).then_some((read, span)))
    }

    /// 11.3, 1, the rest, at X: every call of S descends or repeats at the place, and one descends. None: some call does
    /// neither, or none descends.
    fn sorted_at<'f, S: Sem<T = T>>(
        &self,
        s: &mut S,
