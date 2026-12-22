












                        path.push(layer());
                        return Ok(Found::At(path));
                    Found::At(mut path) => {
                    Found::Ended => return Ok(Found::Ended),
                    Found::Nowhere => {}
                    }
                &declared,
                *con,
                *x,
                // Another live variable of Δ, or a component of one: it cannot hold x, and conversion and an instance
                // keep the answer. It is passed over.
                at,
                con,
                continue;
                continue;
                continue;
                data,
                data,
                fields,
                fields: fields.to_vec(),
                frame,
                hand,
                Head::Con { con, fields } => match self.among_the_fields_of(s, con, &fields)? {
                Head::Other => return Ok(Found::Ended),
                Head::Variable(_) | Head::Component { .. } => {}
                Head::Variable(y) if y == self.x => return Ok(Found::At(vec![layer()])),
                heads: (*c, *d),
                indices: (!plain).then(|| indices_of(head)),
                nth: recursive.nth,
                position,
                q: hand.q.clone(),
                s,
                self.passed_over.push(yes);
                Side::Target,
                st,
                to_ask.extend(fields.iter().rev().map(|field| (*field, left - 1)));
                },
            &declared,
            &sides.at,
            )
            *con,
            *x,
            // (A direct recursive field of Y, which has no index, stands at T.)
            // answer: such a field cannot hold x.
            // Asked before the head form, so that a literal is not walked to its end. It changes no
            // Built only where it is kept.
            // The fields of the last layer are not asked.
            continue;
            cycle(
            data,
            fields,
            hand,
            if left > 1 {
            if let Some(yes) = judge::holds_before(s, *field, self.x, self.from)? {
            if recursive.binders > 0 {
            let (frame, stays) = premises(s, st, hand)?;
            let at = &sides.at;
            let layer = || CycleLayer {
            let parts = ConflictParts {
            let Some(recursive) = decl.fields[position].recursive else {
            match judge::value_head(s, field.value, self.at)? {
            Ok(Some(Step::Conflict(Conflict::new(stays, parts))))
            return Ok(Found::Ended);
            return Ok(true);
            s,
            Side::Scrutinee,
            st,
            }
            }
            }
            }
            };
            };
            };
        &[ty],
        &mut self,
        (Head::Con { con, fields }, Head::Variable(x)) => cycle(
        (Head::Con { con: c, .. }, Head::Con { con: d, .. }) if c != d => {
        (Head::Variable(x), Head::Con { con, fields }) => {
        ),
        // (The field's type converts with `small`'s, which is T.)
        // constructor there is Y's. Were it another's, the guard says no.
        // T's own level, which the equation carries (3.6, 9.5).
        // The recursion goes as deep as the value does, so the stack is probed.
        // Y has a `Below`, so it is alone in its signature (18.6, D1): a recursive field stands at Y itself, and a head
        _ => Ok(None),
        _ => Vec::new(),
        _ if !plain => Ok(None),
        Asked::new(rule, Premise::Declared),
        at,
        con: Con<S>,
        data,
        declared,
        fields,
        fields: &[Typed<V<S>>],
        for (position, field) in fields.iter().enumerate() {
        frame,
        from: &from,
        goal: st.goal,
        goal_level,
        guard,
        hand.at,
        hand.at,
        if judge::converts(s, field.value, small.value, small.ty)?.is_ok() {
        if judge::types_convert(s, field.ty, small.ty)?.is_err() {
        if let Head::Con { fields, .. } = judge::value_head(s, field.value, at)? {
        let Some((_, decl)) = self.declared.con(con) else {
        level: hand.q.equation.level,
        levels: levels.clone(),
        Ok(Found::Nowhere)
        passed_over: Vec::new(),
        path,
        ps: ps.clone(),
        q: hand.q.clone(),
        return Ok(None);
        return Ok(None);
        return Ok(None);
        return Ok(None);
        return Ok(None);
        return Ok(None);
        s,
        s,
        s.declared(*sort, hand.at),
        s.probe_stack();
        s: &mut S,
        search.among_the_fields_of(s, con, fields),
        side,
        sort, levels, ps, ..
        sort: *sort,
        to_ask.extend(fields.iter().rev().map(|field| (*field, layers)));
        TypeHead::Data { indices, .. } => indices.iter().map(|i| i.value).collect(),
        x,
        x,
        xi: st.entries(&xi),
        }
        }
        }
        }
        }
        }
        };
    ) -> Ask<Found<S>> {
    )?
    )?;
    // Depth first, as the fields stand; each with how many layers may still be gone down from it.
    // entry from x on, including what stays. A final segment always has a well-typed copy (6.1), so no
    // its head form.
    // premise is asked here. A field that names something that stays gets a "no", and the search goes by
    // The search asks "lives before x" in a GUARD, whose "no" must refuse nothing. So its copy takes every
    // The search gives the innermost layer first; `CycleParts` takes the outermost first.
    /// A direct recursive field that does not live before x, is no live variable of Δ and has no head constructor,
    /// or a head constructor that is not Y's, has ended the whole search (7.4).
    /// T, which is Y: a data type, so it has more than one element.
    /// The direct recursive fields are visited in order, depth first.
    /// The fields ran out.
    /// x, at the end of this way, the innermost layer first.
    Ask, Asked, Con, Declared, Open, Premise, Rule, Sem, Side, TypeHead, Typed, Types, V, Var,
    At(Vec<CycleLayer<S::T>>),
    at: &'a MoreThanOne<S::T>,
    at: &MoreThanOne<S::T>,
    at: &MoreThanOne<S::T>,
    con: Con<S>,
    data: DataHead<S::T>,
    declared: &'a Declared<S::T>,
    declared: &Declared<S::T>,
    else {
    else {
    Ended,
    fields: &[Typed<V<S>>],
    fields: &[Typed<V<S>>],
    fn among_the_fields_of(
    from: &'a AllStay<S::T>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    head: &TypeHead<S::T>,
    if declared.below != Open::Open || declared.mutual() {
    if declared.paths_in_the_signature {
    if layers > 0 {
    layers: usize,
    let (frame, stays) = premises(s, st, hand)?;
    let (xi, from) = after_the_equation(st, hand);
    let data = DataHead {
    let declared = st.asked(
    let Found::At(mut path) = st.asked(
    let frame = Frame {
    let from = judge::whole_from(st, st.delta[position].key());
    let goal_level = hand.goal_level(s, st, RULE)?;
    let guard = Asked::new(RULE, Premise::Guard);
    let mut search = Search {
    let mut to_ask: Vec<(Typed<V<S>>, usize)> = Vec::new();
    let parts = CycleParts {
    let passed_over = search.passed_over;
    let plain = declared.no_confusion == Open::Open;
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let Some((data, declared)) = data_with_no_path(s, st, hand, head, RULE)? else {
    let Some(position) = st.position(x) else {
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;
    let target = sides.head(s, st, hand, Side::Target, RULE)?;
    let ty = Typed::a_type(hand.q.equation.ty);
    let TypeHead::Data {
    match (&*target, &*scrutinee) {
    match head {
    Nowhere,
    Ok((frame, stays))
    Ok(false)
    Ok(Some((data, declared)))
    Ok(Some(Step::Cycle(Cycle::new(stays, passed_over, parts))))
    passed_over: Vec<LivesBefore<S::T>>,
    path.reverse();
    rule: Rule,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    side: Side,
    sides: &mut Sides<S::T>,
    small: Typed<V<S>>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    while let Some((field, left)) = to_ask.pop() {
    x: Var<S>,
    x: Var<S>,
    }
    }
    }
    }
    }
    }
    }
    } = head
    };
    };
    };
    };
    };
    };
    };
    };
) -> Ask<bool> {
) -> Made<S, (Frame<S::T>, AllStay<S::T>)> {
) -> Made<S, Option<(DataHead<S::T>, Rc<Declared<S::T>>)>> {
) -> Made<S, Option<Step<S::T>>> {
) -> Made<S, Option<Step<S::T>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Refute (7.4): conflict and cycle. Either closes the case: its outcome is *refuted* (5.3).
/// (7.11).
/// 7.4's search.
/// field of one with a head constructor, converts with `small`. It looks `layers` deep and no deeper,
/// For a refusal's words alone (18.3, `ACycleAtNoLiveVariable`): whether one of these fields, or a
/// guards of 7.4 and of 7.7, read from the declaration.
/// hand. No state is left, so nothing is bound again and no witness is wanted.
/// other side, `con fields`, finds x. `side` is the side on which x stands.
/// Refute (7.4). The two guards exclude each other: two heads against a side that is a variable
/// so that a literal is not walked to its end; what it misses is a word of advice.
/// T's head form, if it is a data type Y in whose signature no constructor is a path constructor: the first half of the
/// The cycle (7.4). *Guard:* Y has a `Below`; one side IS a live variable x of Δ; the search from the
/// What a search from a value with a head constructor comes to.
/// What both terms need: `Π Ξ. G`, Ξ being every movable entry after q; and 15.2's premise, with q in
/// ī of `Y ps ī`.
const RULE: Rule = Rule::Refute;
enum Found<S: Sem> {
fn cycle<S: Sem>(
fn premises<S: Sem>(
impl<S: Sem> Search<'_, S> {
pub(super) fn data_with_no_path<S: Sem>(
pub(super) fn holds<S: Sem>(
pub(super) fn indices_of<T: Types>(head: &TypeHead<T>) -> Vec<T::V> {
pub(super) fn refute<S: Sem>(
struct Search<'a, S: Sem> {
use crate::deriv::{Conflict, ConflictParts, Cycle, CycleLayer, CycleParts, DataHead, Frame, Step};
use crate::judge::{self, AllStay, Head, LivesBefore, MoreThanOne};
use crate::sem::{
use crate::state::State;
use crate::why::Made;
use std::rc::Rc;
use super::{InHand, Sides, after_the_equation, what_stays};
}
}
}
}
}
}
}
}
}
};
