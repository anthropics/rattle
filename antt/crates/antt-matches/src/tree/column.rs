// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a node is: a leaf (4.4), the column (4.5), the absurd clause (4.8).

use super::cases::held_to_the_declaration;
use super::{Alive, clause, clause_at, first_at, has_no_part, is_con, is_labeled, is_tuple};
use crate::judge::Formed;
use crate::sem::{Asked, Premise, Rule, Sem, Typed, Types};
use crate::state::{Entry, Slot, State};

use crate::text::{Body, Function, Pat};
use crate::why::{Ended, HeadKind, Made, Why, WhyEntry};

/// What the node at a state is (4.3), before 11.3 is asked.
pub(super) enum Next<T: Types> {
    /// A leaf (4.4), of this clause.
    Leaf(Alive<T>),
    /// An absurd split (4.8).
    Absurd {
        /// y.
        y: T::Var,
        /// The absurd clause's span.
        at: T::At,
    },
    /// A split of the column's variable (4.5, first bullet).
    Split {
        /// x.
        x: T::Var,
        /// The first constructor pattern there.
        at: T::At,
    },
    /// An opening (4.5, second bullet; 4.7, row 6).
    Open {
        /// x.
        x: T::Var,
        /// The first pattern that asks for it.
        at: T::At,
    },
}

/// 4.4: behind a clause whose constraints are all solved, a copy is not alive.
pub(super) fn without_the_copies_behind_a_match<T: Types>(alive: &mut Vec<Alive<T>>) {
    let mut matched = false;
    alive.retain(|a| {
        let stays = !(matched && a.is_a_copy());
        matched |= a.open.is_empty();
        stays
    });
}

/// 4.4: the first clause whose constraints are all solved takes the case. A later clause that is no copy is refused.
pub(super) fn first_match<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &mut Vec<Alive<S::T>>,
) -> Made<S, ()> {
    without_the_copies_behind_a_match(alive);
    let first = alive.iter().position(|a| a.open.is_empty());
    if let Some(all @ [takes, second, ..]) = first.map(|first| &alive[first..]) {
        let clauses = all.iter().map(|a| clause_at(f, a.clause)).collect();
        let matched_there = |slot| {
            takes.copied.contains(&slot) || alive.iter().any(|a| a.open_at(slot).any(is_con))
        };
        let names = (takes.names.iter())
            .filter_map(|&(x, slot)| {
                Some((x, st.label.row(slot).held.as_held().1?, matched_there(slot)))
            })
            .collect();
        let at = clause(f, second.clause).at;
        let whole_from = match first {
            Some(0) => usize::from(takes.is_a_copy()),
            _ => all.len(),
        };
        let why = Why::Overlap {
            clauses,
            names,
            whole_from,
        };
        return Err(st.refused(s, why, at).into());
    }
    Ok(())
}

/// 4.4, 4.5 and 4.8's absurd clause, at a state at which 4.7 has been applied: every unsolved
/// constraint stands at a direct slot.
pub(super) fn next<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
) -> Made<S, Next<S::T>> {
    if alive.iter().all(|a| a.open.is_empty()) {
        return solved(s, f, st, alive);
    }
    // The open columns, in their order (4.2).
    let mut open: Vec<Slot> = st
        .label
        .in_order()
        .into_iter()
        .filter(|&slot| alive.iter().any(|a| a.open_at(slot).next().is_some()))
        .collect();
    // (8.1: tuples of no part come last, when the other patterns have told their types)
    open.sort_by_key(|&slot| alive.iter().all(|a| a.open_at(slot).all(has_no_part)));
    let writes_a_constructor = |a: &Alive<S::T>, slot: Slot| a.open_at(slot).any(is_con);
    let has_nothing_open = |a: &Alive<S::T>, slot: Slot| a.open_at(slot).next().is_none();
    let in_every = |slot| alive.iter().all(|a| writes_a_constructor(a, slot));
    let by_the_first = alive.len() == 1
        || !(open.iter()).any(|&slot| in_every(slot) || within_tuples(alive, slot));
    for &slot in &open {
        let x = (st.label.row(slot).own).expect("4.7 has left no constraint at an indirect slot");
        let entry = &st.delta[st
            .position(x)
            .expect("a direct slot's variable is live (4.2)")];
        // 15.5 (a): "refused from the text and the sort".
        let variable = match entry {
            Entry::Variable(variable) if !variable.sort.is_pretype() => variable,
            _ => return Err(at_a_pretype(s, st, alive, slot, entry)),
        };
        let some = |which: fn(&_) -> bool| alive.iter().any(|a| a.open_at(slot).any(which));
        let split = match by_the_first {
            false => in_every(slot),
            true => {
                let fits = |a| writes_a_constructor(a, slot) || has_nothing_open(a, slot);
                writes_a_constructor(&alive[0], slot) && alive.iter().all(fits)
            }
        };
        let opening =
            some(is_tuple) && !some(is_con) && !(by_the_first && has_nothing_open(&alive[0], slot));
        if !split && !opening {
            continue;
        }
        let which: fn(&_) -> bool = if split { is_con } else { is_tuple };
        let at = first_at(alive, slot, which).expect("some clause has such a pattern there");
        let by = |premise| Asked::new(Rule::Column, premise);
        let about = [variable.bound.typed()];
        // The column is taken by the text. A type with no head form refuses where it is asked: no column is passed
        // over for its type (4.5).
        let (head, _) = st.formed(s, variable.bound.ty, by(Premise::TypeHead), at, |s| {
            let first = alive
                .iter()
                .flat_map(|a| a.open_at(slot))
