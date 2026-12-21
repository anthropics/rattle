// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refute (7.4): conflict and cycle. Either closes the case: its outcome is *refuted* (5.3).

use std::rc::Rc;

use super::{InHand, Sides, after_the_equation, what_stays};
use crate::deriv::{Conflict, ConflictParts, Cycle, CycleLayer, CycleParts, DataHead, Frame, Step};
use crate::judge::{self, AllStay, Head, LivesBefore, MoreThanOne};
use crate::sem::{
    Ask, Asked, Con, Declared, Open, Premise, Rule, Sem, Side, TypeHead, Typed, Types, V, Var,
};
use crate::state::State;
use crate::why::Made;

const RULE: Rule = Rule::Refute;

/// T's head form, if it is a data type Y in whose signature no constructor is a path constructor: the first half of the
/// guards of 7.4 and of 7.7, read from the declaration.
pub(super) fn data_with_no_path<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    rule: Rule,
) -> Made<S, Option<(DataHead<S::T>, Rc<Declared<S::T>>)>> {
    let TypeHead::Data {
        sort, levels, ps, ..
    } = head
    else {
        return Ok(None);
    };
    let ty = Typed::a_type(hand.q.equation.ty);
    let declared = st.asked(
        s.declared(*sort, hand.at),
        s,
        Asked::new(rule, Premise::Declared),
        &[ty],
        hand.at,
    )?;
    if declared.paths_in_the_signature {
        return Ok(None);
    }
    let data = DataHead {
        sort: *sort,
        levels: levels.clone(),
        ps: ps.clone(),
        // T's own level, which the equation carries (3.6, 9.5).
        level: hand.q.equation.level,
    };
    Ok(Some((data, declared)))
}

/// ī of `Y ps ī`.
pub(super) fn indices_of<T: Types>(head: &TypeHead<T>) -> Vec<T::V> {
    match head {
        TypeHead::Data { indices, .. } => indices.iter().map(|i| i.value).collect(),
        _ => Vec::new(),
    }
}

/// Refute (7.4). The two guards exclude each other: two heads against a side that is a variable
/// (7.11).
pub(super) fn refute<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    sides: &mut Sides<S::T>,
) -> Made<S, Option<Step<S::T>>> {
    let Some((data, declared)) = data_with_no_path(s, st, hand, head, RULE)? else {
        return Ok(None);
    };
    let plain = declared.no_confusion == Open::Open;
    let target = sides.head(s, st, hand, Side::Target, RULE)?;
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    match (&*target, &*scrutinee) {
        (Head::Con { con: c, .. }, Head::Con { con: d, .. }) if c != d => {
            let (frame, stays) = premises(s, st, hand)?;
            let parts = ConflictParts {
                q: hand.q.clone(),
                data,
                heads: (*c, *d),
                indices: (!plain).then(|| indices_of(head)),
                frame,
            };
            Ok(Some(Step::Conflict(Conflict::new(stays, parts))))
        }
        _ if !plain => Ok(None),
        (Head::Variable(x), Head::Con { con, fields }) => {
            let at = &sides.at;
            cycle(
                s,
                st,
                hand,
                data,
                &declared,
                at,
                Side::Target,
                *x,
                *con,
                fields,
            )
        }
        (Head::Con { con, fields }, Head::Variable(x)) => cycle(
            s,
            st,
            hand,
            data,
            &declared,
            &sides.at,
            Side::Scrutinee,
            *x,
            *con,
            fields,
        ),
        _ => Ok(None),
    }
}

/// What both terms need: `Π Ξ. G`, Ξ being every movable entry after q; and 15.2's premise, with q in
/// hand. No state is left, so nothing is bound again and no witness is wanted.
fn premises<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
) -> Made<S, (Frame<S::T>, AllStay<S::T>)> {
    let goal_level = hand.goal_level(s, st, RULE)?;
    let (xi, from) = after_the_equation(st, hand);
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;
    let frame = Frame {
        xi: st.entries(&xi),
        goal: st.goal,
        goal_level,
    };
    Ok((frame, stays))
}

/// The cycle (7.4). *Guard:* Y has a `Below`; one side IS a live variable x of Δ; the search from the
/// other side, `con fields`, finds x. `side` is the side on which x stands.
fn cycle<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    data: DataHead<S::T>,
    declared: &Declared<S::T>,
    at: &MoreThanOne<S::T>,
    side: Side,
    x: Var<S>,
    con: Con<S>,
    fields: &[Typed<V<S>>],
) -> Made<S, Option<Step<S::T>>> {
