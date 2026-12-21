// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One element (7.1), which goes by the equation's type alone; and Record (7.2), with the two of its guards that stand
//! here: at an opened place (7.2a), where neither side is read, and by the sides (7.2b).

use super::{
    InHand, Sides, after_the_equation, case_of, put_the_witnesses_of_what_stays, solve, stuck,
    what_stays,
};
use crate::depend;
use crate::deriv::{Apart, Emitted, Frame, OneElementStep, RecordParts, RecordStep, Step};
use crate::judge::{self, MoreThanOne, NotAsked, Shut};
use crate::lower::{self, RecordShape};
use crate::sem::{
    Ask, Asked, Bound, Field, Hint, Lv, Premise, Rule, Sem, Side, SortOf, Tele, TypeHead, Typed,
    Types, V,
};
use crate::state::{
    Entry, Equation, EquationAt, FieldNow, Role, State, TargetPlace, TargetStep, Variable,
};
use crate::why::{Invariant, Made, StuckAt};

/// One element (7.1). *Guard:* T's head form is no data type and no universe, which `not_asked` says, and T has one
/// element (2.6). q leaves Δ, and everything goes through `[refl/q]`. No variable is solved. The guard's no is the token
/// with which a side's head form may be asked.
pub(super) fn one_element<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &InHand<S>,
    not_asked: NotAsked<S::T>,
) -> Made<S, Result<Step<S::T>, MoreThanOne<S::T>>> {
    const RULE: Rule = Rule::OneElement;
    let ty = hand.q.equation.ty;
    let one = judge::one_element(s, not_asked);
    let guard = Asked::new(RULE, Premise::Guard);
    let one = match st.asked(one, s, guard, &[Typed::a_type(ty)], hand.at)? {
        Ok(one) => one,
        Err(more) => return Ok(Err(more)),
    };
    let goal_level = hand.goal_level(s, st, RULE)?;
    let (xi, from) = after_the_equation(st, hand);
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;

    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, RULE)?;
    spare_the_field(st, &hand.q.equation);
    let goal = st.goal;
    // `refl : Id T v u`, because u ≡ v at T.
    let refl = s.refl_at(ty, hand.q.equation.target.value);
    let carrying = Asked::new(RULE, Premise::Carrying);
    let again = st.bind_again(s, vec![(hand.var(), refl)], &[hand.var()], &xi, carrying);
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    let frame = Frame {
        xi: again.old,
        goal,
        goal_level,
    };
    let step = OneElementStep::new(hand.q.clone(), one, stays, frame, again.new);
    Ok(Ok(Step::OneElement(step)))
}

/// 3.7: a field held by a bare place whose equation One element (7.1) discharged remains a variable
/// of the case, and is out of later blocks. Only the case in hand's own equations count. A field
/// that has been opened counts as its components. Where the place holds a component of a field
/// that has NOT been opened, or the equation is the rest of a longer record's (7.2, n ≥ 3), what
/// was discharged is no entry of Δ, and nothing is marked.
fn spare_the_field<T: Types>(st: &mut State<T>, q: &Equation<T>) {
    let (Some(case), Some(place)) = (&mut st.case, &q.place) else {
        return;
    };
    if case.node != q.put_by || !q.later_fields.is_empty() {
        return;
    }
    let held = case.declared.cons[case.con].at_place(place);
    let Some((position, path)) = held.bare() else {
        return;
    };
    if let (field, []) = case.fields[position].reach_mut(path) {
        spare(field);
    }
}

/// Every unsolved component of the field becomes spared (3.7). It is a loop, since a field opens as
/// deep as its type.
fn spare<T: Types>(field: &mut FieldNow<T>) {
    let mut to_spare = vec![field];
    while let Some(field) = to_spare.pop() {
        match field {
            FieldNow::Unsolved(x) => *field = FieldNow::Spared(*x),
            FieldNow::Opened(parts) => {
                to_spare.extend(parts.make_mut().iter_mut().map(|(_, part)| part));
            }
            FieldNow::Solved | FieldNow::Spared(_) => {}
        }
    }
}

/// The first half of each of Record's guards (7.2a, 7.2b; 7.5 and 7.6's pass on): T's head form is a record type with one
/// field or more.
pub(super) fn has_fields<T: Types>(head: &TypeHead<T>) -> bool {
    matches!(head, TypeHead::Record { fields, .. } if !fields.is_empty())
}

/// The two ways in which an equation at a record type goes by Record before any side is read (7.0, 7.2a). Both are read
/// from the derivation so far and from a declaration (Decl, Ind).
///
/// - **It is the q₂ of a Record step at three fields or more:** its parent chose.
/// - **7.2a:** its place (3.6) is bare, and the field that the place holds has been opened. The field counts as its
///   components (3.7), and only the fields' own equations can reach those.
pub(super) fn apart_by_its_place<T: Types>(
    st: &State<T>,
    q: &EquationAt<T>,
    head: &TypeHead<T>,
) -> Option<Apart<T>> {
    if !has_fields(head) {
        return None;
    }
    if !q.equation.later_fields.is_empty() {
        return Some(Apart::TheRestOfARecord);
    }
    let case = case_of(st, q)?;
    let held = case.declared.cons[case.con].at_place(q.equation.place.as_ref()?);
    let (position, path) = held.bare()?;
    matches!(case.fields[position].reach(path), (FieldNow::Opened(_), _))
        .then_some(Apart::AtAnOpenedPlace)
}

/// Record by the sides (7.2b). *Guard:* T's head form is a record type with one field or more, no step above has fired, and
/// **each side is shut** (2.3e). None: T is no such type. At such a type the guard's no is stuck, under a name of its own
/// (7.8): a side that is not shut could be a variable at an instance, where Binder would solve it whole, so no road from
/// here stays the same.
///
/// A target's side that IS a field of this case, or a component of one, counts as shut: 7.6 never makes it a candidate, and
/// Var keeps what it IS. (Field's guard has said no of it: its place is not bare, or holds a field that is solved.)
pub(super) fn apart_by_the_sides<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    sides: &mut Sides<S::T>,
) -> Made<S, Option<Apart<S::T>>> {
    const RULE: Rule = Rule::Record;
    if !has_fields(head) {
        return Ok(None);
    }
    let v = sides.head(s, st, hand, Side::Target, RULE)?;
    let target = match solve::is_a_field_of_the_case(st, &hand.q, &v) {
        true => None,
        false => Some(the_side_is_shut(s, st, hand, Side::Target)?),
    };
    let scrutinee = the_side_is_shut(s, st, hand, Side::Scrutinee)?;
    Ok(Some(Apart::BySides { target, scrutinee }))
}

/// 7.2b's question of one side. Its no is stuck.
fn the_side_is_shut<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    side: Side,
) -> Made<S, Shut<S::T>> {
    let guard = Asked::new(Rule::Record, Premise::Guard);
    let t = hand.side(side);
    let answer = depend::shut(s, st, t);
    match st.asked(answer, s, guard, &[t], hand.at)? {
        Ok(shut) => Ok(shut),
        Err(no) => {
            let at = StuckAt::ASideMayBecomeAVariable {
                side,
                could_be: st.told_of(no.could_be),
                part: no.free,
            };
            Err(stuck(s, st, hand, None, at))
        }
    }
}

/// Record (7.2). `by` is the guard's yes: why the equation is taken apart; with it T's head form is a record type with one
/// field or more. The step takes one field and the rest: q₁, and q₂ unless one field was all, stand where q stood, and
/// everything goes through `[ap(u, q₁, q₂)/q]`.
pub(super) fn record<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    by: Apart<S::T>,
) -> Made<S, Step<S::T>> {
    const RULE: Rule = Rule::Record;
    let TypeHead::Record { fields, tele, .. } = head else {
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
    };
    if fields.is_empty() {
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
    }
    let goal_level = hand.goal_level(s, st, RULE)?;
    let (xi, from) = after_the_equation(st, hand);
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;

    let emission = Asked::new(RULE, Premise::Emission);
    let sides = [hand.q.equation.target, hand.q.equation.scrutinee];
    let made = first_and_rest(s, &hand.q, fields, tele);
    let Some((entries, parts, later, ap)) = st.asked(made, s, emission, &sides, hand.at)? else {
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
    };

    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, RULE)?;
    let goal = st.goal;
    let position = st.position(hand.var()).expect("q is live (3.4)");
    let carrying = Asked::new(RULE, Premise::Carrying);
    let again = st.bind_again(
        s,
