// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk (13.3): a clause's patterns read against the declared type, in the tree's order; its outcomes (13.5).
//!
//! The walk has its own reading of the patterns and its own state, Λ ([`super::lambda`]). It asks the judgments that
//! the tree asks, by the tree's own functions for what the two share to the letter: 3.8's start
//! ([`State::initial_knowing`]), 4.7 on the one clause ([`tree::indirect`]), 4.6's sorting of a pattern's parts ([`tree::sort`]),
//! section 7's steps ([`unify::equations`]) and 8.1's change of state ([`unify::open`]). What is written here is what
//! differs: which pattern is taken next, how a constructor pattern's case starts, and the pattern's own solution.
//!
//! **It takes one thing from the tree:** the order in which the clause's constructor and tuple patterns were met
//! ([`Alive::met`]). Recursion nodes do not figure: the statement has no reach, no hypothesis and no `H`.

use std::rc::Rc;
use std::slice;

use super::lambda::{begins_with, same_place};
use crate::deriv::{DataHead, Outcome};
use crate::judge::{self, Formed};
use crate::lower::carry;
use crate::sem::{
    Asked, At, Bound, Declared, Hint, Premise, Rule, Sem, SortOf, Typed, Types, V, Var,
};
use crate::state::{
    CaseInHand, Cube, CubeOrigin, Entry, Equation, FieldNow, NodeKind, NodeRecord, Role, RootSorts,
    Slot, State, TargetPlace, Variable,
};
use crate::text::{ClauseId, Form, Function, Pat, PatPlace, PatStep};
use crate::tree::{self, Alive};
use crate::unify;
use crate::why::{HeadKind, Invariant, Made, Why};

/// How the function is applied to its columns (14.1): what the left side of a statement goes by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Applied {
    /// One column: an argument, a dimension argument too, by the plain application.
    Plainly,
    /// This many columns: the dimensions of an extension type in the declared type itself (14.1 (b)), which are
    /// applied together, by that type's application.
    Together(usize),
}

/// How the function is applied to the columns of a state's label, from the left. A dimension is never solved, so each
/// cube that the declared type's own extension type gave, or a copy of it, stands in the state with its columns' places.
pub(super) fn how_applied<T: Types>(st: &State<T>) -> Vec<Applied> {
    let (mut columns, mut k) = (Vec::new(), 0);
    while k < st.label.columns.len() {
        let together = (st.delta.iter().filter_map(Entry::as_cube)).find(|c| {
            let first = c.places.first().and_then(Option::as_ref);
            matches!(c.origin, CubeOrigin::Goal) && first.is_some_and(|p| p.column == k)
        });
        let n = together.map_or(1, |c| c.dims.len());
        columns.push(together.map_or(Applied::Plainly, |_| Applied::Together(n)));
        k += n;
    }
    columns
}

/// A clause over a state: what a statement is made of. Either what a walk that ends in *yes* leaves, Λ and σ (13.5); or
/// the clause's own leaf (20.7).
pub(super) struct ClauseOver<T: Types> {
    /// The state, with no equation in it. Its label's columns are the left side's arguments (p̄σ), and its goal is their
    /// type (`T[p̄σ]`; T' where 3.8's rider brought binders in).
    pub(super) state: State<T>,
    /// The clause over it: each name's slot, and each place's.
    pub(super) clause: Alive<T>,
}

/// The most binders that a walk's Λ may have. (In a math library a clause's Λ has 7.2 on average; no maximum has been counted.)
const LONGEST: usize = 1 << 10;

/// 13.5's outcomes, but for *stuck* and *a limit*, which end the walk as they end a tree.
pub(super) enum End<T: Types> {
    /// Λ and σ.
    Yes(Box<ClauseOver<T>>),
    /// An equation was refuted: the clause states nothing.
    NoInstance,
    /// Λ has grown to this many binders, past [`LONGEST`]: the walk is given up.
    TooLong(usize),
}

fn by(premise: Premise) -> Asked {
    Asked::new(Rule::Statement, premise)
}

/// The walk of a clause (13.3). `met` is the tree's order; `root`, what 3.8 asked at the tree's root, if it ran there. The binders of Λ are made in the scope in which this is
/// called.
pub(super) fn walk<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    clause: ClauseId,
    met: &[PatPlace<S::T>],
    root: Option<&Rc<RootSorts<S::T>>>,
) -> Made<S, End<S::T>> {
    // 1. One binder for each column, in order, at Θ's types; then Λᵍ. It is 3.8's rule, and the tree's columns. (The sorts
    // that the rule asks were asked at the tree's root.)
    let mut st = State::initial_knowing(s, Form::Statement, f, root)?;
    for entry in &mut st.delta {
        if let Entry::Cube(c) = entry {
            // Λ has no cube with a face: the faces are no part of the statement (13.4, 7).
            c.faces.clear();
        }
    }
    let mut one = tree::at_the_root(&st, f)
        .into_iter()
        .find(|a| a.clause == clause)
        .expect("the clause is one of the function's");
    let at = tree::clause(f, clause).at;
    loop {
        // Met from right to left, k columns give 2^(k+1) − 2 binders (13.4): a walk that grows so is given up.
        if st.delta.len() > LONGEST {
            return Ok(End::TooLong(st.delta.len()));
        }
        // 5. A pattern at a place whose value is no live binder: 4.7, applied as the tree applies it at each node.
        let mut alone = vec![one];
        let to_open = tree::indirect(s, f, &mut st, &mut alone)?;
        one = alone.pop().expect("only a copy is dropped");
        if let Some((w, at)) = to_open {
            open(s, &mut st, &mut one, w, at)?;
            continue;
        }
        // 2. The order is the tree's.
        let rank = |place: &PatPlace<S::T>| met.iter().position(|m| same_place(m, place));
        let Some(next) = (one.open.iter()).min_by_key(|(.., place)| rank(place)) else {
            break;
        };
        let (slot, tuple, pattern_at) = (next.0, tree::is_tuple(&next.1), next.1.at());
        // The tree has taken every pattern of a clause that has come to its leaf; and 4.7 has left direct slots alone.
        let (Some(_), Some(b)) = (rank(&next.2), st.label.row(slot).own) else {
            return Err(st.broken(s, Invariant::Slots, at).into());
        };
        if tuple {
            // 4.
            open(s, &mut st, &mut one, b, pattern_at)?;
            continue;
        }
        // 3.
        st = match constructor_pattern(s, f, st, &mut one, slot, b, pattern_at)? {
            Some(st) => st,
            None => return Ok(End::NoInstance),
        };
    }
    Ok(End::Yes(Box::new(ClauseOver {
        state: st,
        clause: one,
    })))
}

/// 13.3, 3: a constructor pattern `c p̄'` at a place whose value is the live binder `b : A`. None: an equation was
/// refuted.
fn constructor_pattern<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    mut st: State<S::T>,
    one: &mut Alive<S::T>,
    slot: Slot,
    b: Var<S>,
    at: At<S>,
) -> Made<S, Option<State<S::T>>> {
    let (Some(position), Some(variable)) = (st.position(b), st.variable(b).cloned()) else {
        // (a pattern at a dimension is refused by the tree: 15.5 (a))
        return Err(st.broken(s, Invariant::Slots, at).into());
    };
    let bound = variable.bound;

    // A's head form is `X ps ē`; c is a constructor of X, written with its fields (4.6, 18.7).
    let not_data = |s: &mut S, st: &State<S::T>, head| {
        let why = Why::NotData {
            x: Some(st.tell(&st.delta[position])),
            scrutinee: bound.typed(),
            pattern: at,
            head,
        };
        st.refused(s, why, at)
    };
    let asked = by(Premise::TypeHead);
    let (head, _) = st.formed(s, bound.ty, asked, at, |s| {
        not_data(s, &st, HeadKind::Stuck)
    })?;
    let kind = HeadKind::from(&head);
    let (
        Formed::Data {
            sort,
            levels,
            ps,
            indices,
        },
        SortOf::Kan(level),
    ) = (head, variable.sort)
    else {
        return Err(not_data(s, &st, kind).into());
    };
    let declared = s.declared(sort, at);
    let declared: Rc<Declared<S::T>> =
        st.asked(declared, s, by(Premise::Declared), &[bound.typed()], at)?;
    let alone = slice::from_ref(one);
    tree::held_to_the_declaration(s, f, &st, slot, sort, bound.ty, &declared, alone)?;
    let taken = (one.open.iter()).find(|(at_slot, ..)| *at_slot == slot);
    let Some((
        _,
        Pat::Con {
            cons,
            explicit,
            named,
            ..
        },
        place,
    )) = taken
    else {
        return Err(st.broken(s, Invariant::Slots, at).into());
    };
    let Some((nth, con, decl)) = declared.pick(cons) else {
        return Err(st.broken(s, Invariant::Slots, at).into());
    };
    let place = place.clone();
    let written = tree::spread(s, &st.label, decl, nth, explicit, named, at)?;
