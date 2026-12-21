// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pattern at an indirect slot (4.7).
//!
//! "A solution or an opening can give a slot a value that is not its own variable: the text then asks
//! for a split at a position whose variable has left Δ, and **no split is made there**." The PATTERN
//! picks the row first, then a head form; the first row that fits is taken.
//!
//! The slots are taken in the order of columns, and at each slot all the clauses alive at once: a
//! slot has one value, so one question answers for them all, and a slot's parts are made once.

use super::cases::spread;
use super::{Alive, clause_at, first_at, has_no_part, held_to_the_fields, is_con, is_tuple};
use crate::judge::{self, Elements, Formed, Head};
use crate::sem::{Asked, At, Con, Premise, Rule, Sem, Sort, Typed, Types, V, Var};
use crate::state::{Parts, Slot, State};

use crate::text::{Function, Pat, PatStep};
use crate::unify;
use crate::why::{HeadKind, Invariant, Made, Why};

/// 4.7, applied to every unsolved constraint at an indirect slot, and to those that it makes in
/// their stead, until each stands at a direct slot. `None`: they all do.
///
/// `Some((w, at))` is row 6: a constructor pattern, at `at`, has met a component of the live variable
/// w, which is to be opened as a node of the tree. The rule is then applied again at the node beneath,
/// where every slot holds its new value. What this call has done so far stands in `st` and `alive`.
pub(crate) fn indirect<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &mut State<S::T>,
    alive: &mut Vec<Alive<S::T>>,
) -> Made<S, Option<(Var<S>, At<S>)>> {
    loop {
        let met = st.label.in_order().into_iter().find(|&slot| {
            st.label.row(slot).own.is_none()
                && alive.iter().any(|a| a.open_at(slot).next().is_some())
        });
        let Some(slot) = met else {
            return Ok(None);
        };
        // (a tuple of no part asks nothing here)
        (alive.iter_mut()).for_each(|a| drop(a.take(slot, has_no_part)));
        let Some(at) = (alive.iter()).find_map(|a| a.open_at(slot).next().map(Pat::at)) else {
            continue;
        };
        let held = st.label.brought_up(s, slot);
        let (value, ty) = st.carried(held, s, at)?;
        // A dimension has no type (3.5), and no rule makes a dimension's slot indirect: a pattern at one
        // is refused at its direct slot (15.5 (a)).
        let t = Typed {
            value,
            ty: ty.unwrap_or(value),
        };
        if let Some(at) = first_at(alive, slot, is_tuple) {
            tuples(s, st, slot, t, at, alive)?;
        }
        if let Some(at) = first_at(alive, slot, is_con)
            && let Some(w) = constructors(s, f, st, slot, t, at, alive)?
        {
            return Ok(Some((w, at)));
        }
    }
}

/// Rows 1 and 2: the tuple patterns at `slot`, whose value is t : A. Only A's head form is asked:
/// "Nothing is opened, also where t IS a live variable".
fn tuples<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    slot: Slot,
    t: Typed<V<S>>,
    at: At<S>,
    alive: &mut [Alive<S::T>],
) -> Made<S, ()> {
    let by = Asked::new(Rule::IndirectSlot, Premise::TypeHead);
    let written = alive.iter().flat_map(|a| a.open_at(slot)).collect();
    let Formed::Record { fields, tele, .. } =
        held_to_the_fields(s, st, (None, t), (by, at), written)?
    else {
        unreachable!("it has said yes of a record type")
    };
    // Row 1: `t.fⱼ /? pⱼ`, each at a new, indirect slot.
    let mut values = Vec::new();
    let mut parts = Vec::new();
    for &field in &fields {
        let ty = s.tele_type(&tele, &values);
        let ty = st.asked(
            ty,
            s,
            Asked::new(Rule::IndirectSlot, Premise::Carrying),
            &[t],
            at,
        )?;
        let value = s.project(t.value, field);
        let value = st.asked(
            value,
            s,
            Asked::new(Rule::IndirectSlot, Premise::Carrying),
            &[t],
            at,
        )?;
        values.push(value);
        parts.push(st.label.add_whole(value, Some(ty), None, false));
    }
    st.label.row_mut(slot).parts = Parts::Tuple(parts, unify::labels(s, &fields, at));
    (alive.iter_mut()).for_each(|a| a.hand_on_the_parts(&st.label, slot));
    Ok(())
}

/// Rows 3 to 7: the constructor patterns at `slot`, whose value is t : A. `Some(w)` is row 6.
///
/// "A constructor pattern is met at a data type, which has more than one element or none, so rows 5 and
/// 6 are well defined." That A is one is asked first: at any other head form, and at none, the pattern is refused
/// as 5.1 refuses it at a direct slot. t's own head form is asked at a data type alone (2.3).
fn constructors<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &mut State<S::T>,
    slot: Slot,
    t: Typed<V<S>>,
    at: At<S>,
    alive: &mut Vec<Alive<S::T>>,
) -> Made<S, Option<Var<S>>> {
    let not_data = |s: &mut S, st: &State<S::T>, head| {
        let why = Why::NotData {
            x: None,
            scrutinee: t,
            pattern: at,
            head,
        };
        st.refused(s, why, at)
    };
    let by = Asked::new(Rule::IndirectSlot, Premise::TypeHead);
