




                None => judge::dims_equal(s, carried, label),
                None => judge::dims_equal(s, carried, label),
                None => return Err(st.broken(s, Invariant::Slots, at).into()),
                Some(ty) => judge::converts(s, carried, label, ty),
                Some(ty) => judge::converts(s, carried, label, ty),
                Some(value) => value,
            Err(st.refused(s, Why::Internal(fault), at).into())
            let (label, ty) = st.label.read(s, *theirs)?;
            let (label, ty) = st.label.read(s, theirs)?;
            let (mine, _) = lambda.label.read(s, *mine)?;
            let (mine, _) = lambda.label.read(s, mine)?;
            let carried = s.under(mine, &delta_hat)?;
            let carried = s.under(mine, &delta_hat)?;
            let fault = Fault::LeafDiffers { differs, name };
            match ty {
            match ty {
            return Err(st.broken(s, Invariant::Slots, at).into());
            StandsFor::BroughtIn(nth, dim) => match lambda::brought_in_now(st, nth, dim) {
            StandsFor::Place(place) => lambda::value_at(s, st, &one.places, &place, at)?,
            }
            }
            },
        ..Asking::of(Asked::new(Rule::Statement, Premise::Conversion), Vec::new())
        Err(differs) => {
        held(s, st, answer, None, at)?;
        held(s, st, answer, Some(name), at)?;
        judge::types_convert(s, carried, st.goal)
        let answer = (|| {
        let answer = (|| {
        let carried = s.under_type(lambda.goal, &delta_hat)?;
        let Some(&(_, theirs)) = one.names.iter().find(|n| n.0 == name) else {
        let value = match stands_for {
        Ok(_) => Ok(()),
        puts.push((x, value));
        return Err(lambda.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        stage: Some(Stage::Leaf),
        }
        })();
        })();
        };
        };
    // 1.
    // 2.
    // A written name.
    answer: Ask<Result<Yes, Differs<S::T>>>,
    at: At<S>,
    f: &Function<S::T>,
    for &(name, mine) in &stated.clause.names {
    for (mine, theirs) in lambda.label.columns.iter().zip(&st.label.columns) {
    for (x, stands_for) in all {
    held(s, st, answer, None, at)?;
    if lambda.label.columns.len() != st.label.columns.len() {
    let answer = (|| {
    let asking = || Asking {
    let at = tree::clause(f, one.clause).at;
    let delta_hat = s.bind(&puts);
    let lambda = &stated.state;
    let mut puts = Vec::with_capacity(all.len());
    let Some(all) = lambda::all_binders(lambda) else {
    match settle(answer, s, asking, &st.label, at)? {
    name: Option<PatVar>,
    Ok(())
    one: &Alive<S::T>,
    s: &mut S,
    s: &mut S,
    st: &State<S::T>,
    st: &State<S::T>,
    stated: &ClauseOver<S::T>,
    }
    }
    }
    }
    }
    })();
    };
    };
) -> Made<S, ()> {
) -> Made<S, ()> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! label's value at its place, and a binder of Λᵍ to the present value of its entry.
//! The leaf: where the append-only Λ meets a state that drops (13.8).
//! The tree's Δ drops a solved variable, puts last what a step binds again, and copies a reach. Λ does none of these.
//! They meet at the clause's leaf, through the label alone: **δ̂ : Λ → (Γ , Δ⋆)** sends each binder, live or dead, to the
///
///
/// 1. `(p̄σ)[δ̂] ≡` the label, column by column, at Θ's types;
/// 2. `T[p̄σ][δ̂] ≡ G⋆` (at a pretype goal, T' at Λᵍ for T);
/// A conversion at the leaf: its yes passes; its "no" is antt's own failure (13.8).
/// and that no written name has one value in the label and another under δ̂. A "no" is antt's own failure: the tree's
/// label and the clause's own statement, which were made apart, do not speak of one left-hand side. Nothing crosses from
/// the statement to the leaf. `st` is the leaf's state, `one` the clause as the tree has it there.
/// δ̂ is made, and this is asked at the leaf, by conversion:
fn held<S: Sem, Yes>(
pub(super) fn to_the_leaf<S: Sem>(
use crate::judge::{self, Differs};
use crate::sem::{Ask, Asked, At, Premise, Rule, Sem, Stage};
use crate::state::State;
use crate::stop::{Asking, settle};
use crate::text::{Function, PatVar};
use crate::tree::{self, Alive};
use crate::why::{Fault, Invariant, Made, Why};
use super::lambda::{self, StandsFor};
use super::walk::ClauseOver;
}
}
