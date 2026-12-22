



















                could_be: st.told_of(no.could_be),
                first: then(*f1),
                first: then(*f1),
                first: then(*f1),
                goal,
                goal_level,
                later_fields: later.to_vec(),
                later_fields: Vec::new(),
                later_fields: Vec::new(),
                part: no.free,
                rest: None,
                rest: q.place.clone(),
                rest: then(*f2),
                side,
                to_spare.extend(parts.make_mut().iter_mut().map(|(_, part)| part));
                xi: again.old,
            [] => unreachable!("the guard: one field or more"),
            [f1, f2] => Places {
            [f1, later @ ..] => Places {
            [f1] => Places {
            ap,
            Err(stuck(s, st, hand, None, at))
            false => q.later_fields.clone(),
            FieldNow::Opened(parts) => {
            FieldNow::Solved | FieldNow::Spared(_) => {}
            FieldNow::Unsolved(x) => *field = FieldNow::Spared(*x),
            fields,
            fields: fields.clone(),
            first_level,
            frame: Frame {
            later,
            later: &[],
            let at = StuckAt::ASideMayBecomeAVariable {
            parts,
            q: hand.q.clone(),
            rebound: again.new,
            rest_level: None,
            return Ok(None);
            tele,
            tele: tele.clone(),
            true => fields.iter().map(|f| TargetStep::Field(*f)).collect(),
            ty: at_u,
            ty: at_v,
            value: the_rest(s, u, at_u, &fields[1..])?,
            value: the_rest(s, v, at_v, &fields[1..])?,
            }
            },
            },
            },
            },
            };
        &[hand.var()],
        &xi,
        .collect::<Ask<Vec<_>>>()?;
        .iter()
        .map(|f| s.project(w, *f))
        .then_some(Apart::AtAnOpenedPlace)
        bound: Bound::fresh(s, emitted, Hint::Equation),
        by,
        carrying,
        Emitted<S::T>,
        equation: (**equation).clone(),
        Err(more) => return Ok(Err(more)),
        Err(no) => {
        false => Some(the_side_is_shut(s, st, hand, Side::Target)?),
        fields,
        first_level,
        goal,
        goal_level,
        index: q.index,
        index: q.index,
        later
        later: &later,
        later_fields: places.later_fields,
        later_fields: Vec::new(),
        let ap = lower::record_ap(s, in_hand, &shape, &only)?;
        let names: Vec<TargetStep<T>> = match q.later_fields.is_empty() {
        let only = [as_an_equation(&first)];
        let shape = RecordShape {
        let then = |step: TargetStep<T>| q.place.as_ref().map(|p| p.then(step));
        let TypeHead::Record { fields: later, .. } = judge::type_head_or_none(s, at_u)?.0 else {
        level: first_level,
        level: rest_level,
        match &names[..] {
        match field {
        Ok(one) => one,
        Ok(shut) => Ok(shut),
        place: None,
        place: places.first,
        place: places.rest,
        put_by: q.put_by,
        put_by: q.put_by,
        q: entry.bound,
        RecordParts {
        rest_level: Some(rest_level),
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
        return None;
        return Ok(None);
        return Ok(None);
        return Ok(None);
        return Ok(Some((vec![first], Vec::from(only), Vec::new(), ap)));
        return s.project(w, *f2);
        return Some(Apart::TheRestOfARecord);
        return;
        return;
        return;
        role: Role::Equation(Box::new(equation)),
        s,
        scrutinee: Typed {
        scrutinee: Typed { value: u1, ty: a1 },
        sort: SortOf::Kan(equation.level),
        SortOf::Kan(level) => Some(level),
        SortOf::Pretype => None,
        spare(field);
        stays,
        target: Typed {
        target: Typed { value: v1, ty: a1 },
        tele,
        true => None,
        ty: a1,
        ty: at_u,
        unreachable!("made as an equation")
        vec![(hand.var(), ap.value)],
        Vec::new()
        Vec<EquationAt<S::T>>,
        Vec<Field<S>>,
        Vec<Variable<S::T>>,
        xi: again.old,
        }
        }
        }
        },
        },
        },
        };
        };
        };
    );
    );
    )>,
    // `refl : Id T v u`, because u ≡ v at T.
    // At three fields or more the rest is the × type of the later ones, made by `tele_rest`, and the shape wants that
    // type's own field names. At two it is the second field's type, which is not looked into.
    /// `fields` are those of T's own head form. Where q is itself the q₂ of a longer record, T is "the
    /// branches; that is not checked here.
    /// For q₂ at n ≥ 3: the fields that it has still to read, by the names that a place knows.
    /// which q has kept. They are taken to be as many as `fields`, on whose number `first_and_rest`
    /// × type" of that record's later fields, and a place goes by the record's own names for them,
    Ask, Asked, Bound, Field, Hint, Lv, Premise, Rule, Sem, Side, SortOf, Tele, TypeHead, Typed,
    by: Apart<S::T>,
    const RULE: Rule = Rule::OneElement;
    const RULE: Rule = Rule::Record;
    const RULE: Rule = Rule::Record;
    emitted: V<S>,
    Entry, Equation, EquationAt, FieldNow, Role, State, TargetPlace, TargetStep, Variable,
    equation: Equation<S::T>,
    EquationAt {
    fields: &[Field<S>],
    first: Option<TargetPlace<T>>,
    fn of(q: &Equation<T>, fields: &[T::Field]) -> Places<T> {
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    head: &TypeHead<S::T>,
    head: &TypeHead<T>,
    if !has_fields(head) {
    if !has_fields(head) {
    if !q.equation.later_fields.is_empty() {
    if case.node != q.put_by || !q.later_fields.is_empty() {
    if fields.is_empty() {
    if fields.len() == 1 {
    if let (field, []) = case.fields[position].reach_mut(path) {
    if let [f2] = later {
    in_hand: &EquationAt<S::T>,
    InHand, Sides, after_the_equation, case_of, put_the_witnesses_of_what_stays, solve, stuck,
    later_fields: Vec<TargetStep<T>>,
    let (at_v, at_u) = (s.tele_rest(tele, &[v1])?, s.tele_rest(tele, &[u1])?);
    let (position, path) = held.bare()?;
    let (Some(case), Some(place)) = (&mut st.case, &q.place) else {
    let (v, u) = (q.target.value, q.scrutinee.value);
    let (v1, u1) = (s.project(v, fields[0])?, s.project(u, fields[0])?);
    let (xi, from) = after_the_equation(st, hand);
    let (xi, from) = after_the_equation(st, hand);
    let a1 = s.tele_type(tele, &[])?;
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    let again = st.bind_again(
    let again = st.bind_again(s, vec![(hand.var(), refl)], &[hand.var()], &xi, carrying);
    let answer = depend::shut(s, st, t);
    let ap = lower::record_ap(s, in_hand, &shape, &both)?;
    let both = [as_an_equation(&first), as_an_equation(&rest)];
    let carrying = Asked::new(RULE, Premise::Carrying);
    let carrying = Asked::new(RULE, Premise::Carrying);
    let case = case_of(st, q)?;
    let emission = Asked::new(RULE, Premise::Emission);
    let emitted = lower::record_rest_type(s, in_hand, &shape, first.bound.value)?;
    let emitted = s.id_type(first_level, a1, v1, u1);
    let first = Equation {
    let first = equation_entry(s, emitted, first);
    let frame = Frame {
    let goal = st.goal;
    let goal = st.goal;
    let goal_level = hand.goal_level(s, st, RULE)?;
    let goal_level = hand.goal_level(s, st, RULE)?;
    let guard = Asked::new(RULE, Premise::Guard);
    let guard = Asked::new(Rule::Record, Premise::Guard);
    let held = case.declared.cons[case.con].at_place(place);
    let held = case.declared.cons[case.con].at_place(q.equation.place.as_ref()?);
    let later = if fields.len() > 2 {
    let made = first_and_rest(s, &hand.q, fields, tele);
    let mut to_spare = vec![field];
    let one = judge::one_element(s, not_asked);
    let one = match st.asked(one, s, guard, &[Typed::a_type(ty)], hand.at)? {
    let parts = later
    let places = Places::of(q, fields);
    let position = st.position(hand.var()).expect("q is live (3.4)");
    let q = &in_hand.equation;
    let refl = s.refl_at(ty, hand.q.equation.target.value);
    let rest = Equation {
    let rest = equation_entry(s, emitted, rest);
    let Role::Equation(equation) = &entry.role else {
    let scrutinee = the_side_is_shut(s, st, hand, Side::Scrutinee)?;
    let shape = RecordShape {
    let sides = [hand.q.equation.target, hand.q.equation.scrutinee];
    let Some((entries, parts, later, ap)) = st.asked(made, s, emission, &sides, hand.at)? else {
    let Some((position, path)) = held.bare() else {
    let Some(first_level) = level_of(s, a1)? else {
    let Some(rest_level) = level_of(s, at_u)? else {
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;
    let step = OneElementStep::new(hand.q.clone(), one, stays, frame, again.new);
    let step = RecordStep::new(
    let t = hand.side(side);
    let target = match solve::is_a_field_of_the_case(st, &hand.q, &v) {
    let ty = hand.q.equation.ty;
    let TypeHead::Record { fields, tele, .. } = head else {
    let v = sides.head(s, st, hand, Side::Target, RULE)?;
    match st.asked(answer, s, guard, &[t], hand.at)? {
    matches!(case.fields[position].reach(path), (FieldNow::Opened(_), _))
    matches!(head, TypeHead::Record { fields, .. } if !fields.is_empty())
    not_asked: NotAsked<S::T>,
    Ok(match s.sort(ty)? {
    Ok(Ok(Step::OneElement(step)))
    Ok(s.tuple(at, &parts))
    Ok(Some((vec![first, rest], Vec::from(both), later, ap)))
    Ok(Some(Apart::BySides { target, scrutinee }))
    Ok(Step::Record(step))
    Option<(
    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, RULE)?;
    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, RULE)?;
    q: &EquationAt<T>,
    rest: Option<TargetPlace<T>>,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    side: Side,
    sides: &mut Sides<S::T>,
    spare_the_field(st, &hand.q.equation);
    st.insert(position, entries.into_iter().map(Entry::Variable).collect());
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<T>,
    tele: &Tele<S::T>,
    Types, V,
    Variable {
    what_stays,
    while let Some(field) = to_spare.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    })
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
) -> Ask<
) -> Made<S, Option<Apart<S::T>>> {
) -> Made<S, Result<Step<S::T>, MoreThanOne<S::T>>> {
) -> Made<S, Shut<S::T>> {
) -> Made<S, Step<S::T>> {
) -> Option<Apart<T>> {
) -> Variable<S::T> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! here: at an opened place (7.2a), where neither side is read, and by the sides (7.2b).
//! One element (7.1), which goes by the equation's type alone; and Record (7.2), with the two of its guards that stand
///
///
///
///   components (3.7), and only the fields' own equations can reach those.
/// (7.8): a side that is not shut could be a variable at an instance, where Binder would solve it whole, so no road from
/// **each side is shut** (2.3e). None: T is no such type. At such a type the guard's no is stuck, under a name of its own
/// - **7.2a:** its place (3.6) is bare, and the field that the place holds has been opened. The field counts as its
/// - **It is the q₂ of a Record step at three fields or more:** its parent chose.
/// 3.7: a field held by a bare place whose equation One element (7.1) discharged remains a variable
/// 7.2b's question of one side. Its no is stuck.
/// `ap` are J's, which only a term can state: the lowering writes both, and they are evaluated.
/// A new equation's entry, at its emitted type. An `Id` at T is a Kan type at T's level, so its sort
/// A target's side that IS a field of this case, or a component of one, counts as shut: 7.6 never makes it a candidate, and
/// An equation's entry as a step has it in hand.
/// at n ≥ 3 it is q's, "and the step that takes q₂ reads the fields from f₂ on".
/// carried forward into it, always: `Id L[u₁] (J A₁ v₁ (λ k _. L[k]) v⁺ u₁ q₁) u⁺`. That type and the
/// deep as its type.
/// element (2.6). q leaves Δ, and everything goes through `[refl/q]`. No variable is solved. The guard's no is the token
/// equation's own is (15.5 (b)). None: it is answered to be a pretype, which is antt's own fault.
/// Every unsolved component of the field becomes spared (3.7). It is a loop, since a field opens as
/// everything goes through `[ap(u, q₁, q₂)/q]`.
/// field or more.
/// field or more. The step takes one field and the rest: q₁, and q₂ unless one field was all, stand where q stood, and
/// from the derivation so far and from a declaration (Decl, Ind).
/// here stays the same.
/// is not asked (15.5 (b); 9.5).
/// of the case, and is out of later blocks. Only the case in hand's own equations count. A field
/// One element (7.1). *Guard:* T's head form is no data type and no universe, which `not_asked` says, and T has one
/// q₁ and q₂ (7.2), as entries of Δ and as equations in hand; the fields of L's own head form, where
/// q₁ is `Id A₁ v₁ u₁`. q₂ stands at the scrutinee's side's type, and the target's side's rest is
/// Record (7.2). `by` is the guard's yes: why the equation is taken apart; with it T's head form is a record type with one
/// Record by the sides (7.2b). *Guard:* T's head form is a record type with one field or more, no step above has fired, and
/// that has been opened counts as its components. Where the place holds a component of a field
/// that has NOT been opened, or the equation is the rest of a longer record's (7.2, n ≥ 3), what
/// The first half of each of Record's guards (7.2a, 7.2b; 7.5 and 7.6's pass on): T's head form is a record type with one
/// The places of q₁ and q₂ (7.2): q₁'s is q's followed by f₁; q₂'s is q's followed by f₂ at n = 2, and
/// The two ways in which an equation at a record type goes by Record before any side is read (7.0, 7.2a). Both are read
/// them at `L`.
/// three fields or more are in hand; and `ap(u, q₁, q₂)`, which the state has for q.
/// Var keeps what it IS. (Field's guard has said no of it: its place is not bare, or holds a field that is solved.)
/// was discharged is no entry of Δ, and nothing is marked.
/// with which a side's head form may be asked.
/// w⁺: the later fields of w as ONE value (7.2): `w.f₂` where one is left, otherwise the tuple of
/// ℓ, where `ty : Type ℓ`: of the type of a part of an equation, which is a Kan type as the
> {
fn first_and_rest<S: Sem>(
fn spare<T: Types>(field: &mut FieldNow<T>) {
fn spare_the_field<T: Types>(st: &mut State<T>, q: &Equation<T>) {
fn the_rest<S: Sem>(s: &mut S, w: V<S>, at: V<S>, later: &[Field<S>]) -> Ask<V<S>> {
fn the_side_is_shut<S: Sem>(
impl<T: Types> Places<T> {
pub(super) fn apart_by_its_place<T: Types>(
pub(super) fn apart_by_the_sides<S: Sem>(
pub(super) fn as_an_equation<T: Types>(entry: &Variable<T>) -> EquationAt<T> {
pub(super) fn equation_entry<S: Sem>(
pub(super) fn has_fields<T: Types>(head: &TypeHead<T>) -> bool {
pub(super) fn level_of<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<Lv<S>>> {
pub(super) fn one_element<S: Sem>(
pub(super) fn record<S: Sem>(
struct Places<T: Types> {
use crate::depend;
use crate::deriv::{Apart, Emitted, Frame, OneElementStep, RecordParts, RecordStep, Step};
use crate::judge::{self, MoreThanOne, NotAsked, Shut};
use crate::lower::{self, RecordShape};
use crate::sem::{
use crate::state::{
use crate::why::{Invariant, Made, StuckAt};
use super::{
}
}
}
}
}
}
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
};
};
