


















                    (None, None) => return None,
                    (None, Some(nth)) => StandsFor::BroughtIn(nth, k),
                    (Some(place), _) => StandsFor::Place(place),
                    *f = FieldNow::Solved;
                    ..c.clone()
                    copied_by: Some(by),
                    dims,
                _ => {}
                earlier.push(s.project(value, *f)?);
                FieldNow::Unsolved(x) | FieldNow::Spared(x) if *x == was => *x = copy,
                hand_over(st, x, copy);
                if f.holds(x) {
                let bound = Bound::fresh(s, ty, Hint::Like(v.bound.var));
                let dims = s.fresh_dims(&hints);
                let hints: Vec<Hint<S::T>> = c.dims.iter().map(|d| Hint::Like(d.0)).collect();
                let so_far = s.bind(&puts);
                let ty = s.under_type(v.bound.ty, &so_far)?;
                match (place, brought_in) {
                new.push(Entry::Cube(Cube {
                new.push(Entry::Variable(Variable { bound, ..v.clone() }));
                None => return Err(st.broken(s, Invariant::Slots, at).into()),
                puts.extend(c.dims.iter().zip(&dims).map(|(was, new)| (was.0, new.1)));
                puts.push((v.bound.var, bound.value));
                Some(value) => value,
                st.dead.push(copy);
                st.dead.push(x);
                x,
                }
                }));
                },
            && let Role::Equation(e) = &mut v.role
            && let Role::Equation(e) = &mut v.role
            ));
            ..
            all.push((
            carry(s, e, &rho)?;
            carry(s, e, &rho)?;
            continue;
            continue;
            continue;
            Entry::Cube(c) => c.places.clone(),
            Entry::Cube(c) => {
            Entry::Variable(v) => vec![v.place.clone()],
            Entry::Variable(v) => {
            field.for_each_var(&mut |f| match f {
            field.for_each_var(&mut |f| {
            for f in &fields[..*k] {
            if was_dead {
            let mut earlier = Vec::new();
            Ok((s.project(value, fields[*k])?, s.tele_type(&tele, &earlier)?))
            return Err(no_record(s).into());
            return Err(no_record(s).into());
            return Err(st.broken(s, Invariant::Slots, at).into());
            role: Role::Equation(_),
            row.own = None;
            row.own = Some(copy);
            StandsFor::BroughtIn(nth, dim) => match brought_in_now(st, nth, dim) {
            StandsFor::Place(place) => value_at(s, st, places, &place, at)?,
            v.bound.ty = s.under_type(v.bound.ty, &rho)?;
            }
            }
            }
            }
            } else {
            });
            });
            },
        (value, ty) = (part, Some(part_ty));
        .filter(|(known, _)| begins_with(place, known))
        .iter()
        .max_by_key(|(known, _)| known.path.len())
        .retain(|e| !(is_an_equation(e) && (in_xi(e) || leaves(e))));
        .unwrap_or(&column);
        // (What was opened stands at a record type, and a head form that shows is kept: 2.9.)
        entry,
        Entry::Cube(c) => c.dims.get(dim).map(|d| d.1),
        Entry::Cube(c) => c.dims.iter().map(|d| d.0).collect(),
        Entry::Variable(v) => Some(v.bound.value),
        Entry::Variable(v) => vec![v.bound.var],
        Entry::Variable(Variable {
        for (k, (x, place)) in binders(entry).into_iter().zip(places).enumerate() {
        for (x, copy) in binders(was).into_iter().zip(binders(now)) {
        for field in &mut case.fields {
        for field in &mut case.fields {
        if !st.is_dead(x) {
        if *k >= fields.len() {
        if in_xi(entry) || leaves(entry) {
        if is_an_equation(was) {
        if let Entry::Variable(v) = entry
        if let Entry::Variable(v) = entry
        if row.own == Some(was) {
        if row.own == Some(x) {
        let (part, part_ty) = st.asked(next, s, by, &[whole], at)?;
        let (PatStep::Tuple(k, _), Some(record)) = (step, ty) else {
        let brought_in = entry.brought_in();
        let by = Asked::new(Rule::Statement, Premise::Carrying);
        let by = Asked::new(Rule::Statement, Premise::TypeHead);
        let Formed::Record { fields, tele, .. } = st.formed(s, record, by, at, no_record)?.0 else {
        let next = (|| {
        let no_record = |s: &mut S| st.broken(s, Invariant::Slots, at);
        let places: Vec<Option<PatPlace<T>>> = match entry {
        let value = match stands_for {
        let was_dead = st.is_dead(was.key());
        let whole = Typed { value, ty: record };
        let_go(st, *x);
        match entry {
        puts.push((x, value));
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Ok(Vec::new());
        return;
        side.ty = s.under_type(side.ty, rho)?;
        side.value = s.under(side.value, rho)?;
        st.label.brought_up(s, Slot(slot as u32))?;
        {
        {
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
        })
        })();
        };
        };
        };
        };
    )
    // (A column has its slot from the start, also an implicit one that the clause does not write.)
    // (a leaf's own state has no dead binder; and its hypotheses stand for no place)
    // (in a statement every slot is brought up to date at every step: a walk is as long as one clause's patterns are deep)
    // What is read under σ̂. (An equation that is neither bound again nor leaves keeps its binder.)
    // Who is dead, and who stands for what.
    /// A place of the clause's patterns, or a component beneath one.
    /// An entry of Λᵍ, by its number in the order of the bringing in (15.4), and which of its dimensions.
    a.path.len() == b.path.len() && begins_with(a, b)
    at: At<S>,
    at: At<S>,
    BoundAgain, Cube, Entry, Equation, FieldNow, Label, Role, Slot, State, Variable,
    BroughtIn(u32, usize),
    by: Asked,
    e.ty = s.under_type(e.ty, rho)?;
    for (was, now) in old.iter().zip(&new) {
    for (x, stands_for) in all {
    for entry in &mut new {
    for entry in &mut st.delta {
    for entry in &old {
    for entry in &st.delta {
    for row in &mut st.label.rows {
    for row in &mut st.label.rows {
    for side in [&mut e.target, &mut e.scrutinee] {
    for slot in 0..st.label.rows.len() {
    for step in &place.path[known.path.len()..] {
    for x in leave {
    if equation {
    if let Some(case) = &mut st.case {
    if let Some(case) = &mut st.case {
    if st.dead.is_empty() {
    leave: &[Var<S>],
    let (known, slot) = places
    let (mut value, mut ty) = st.carried(label.read(s, *slot), s, at)?;
    let column = (PatPlace::column(place.column), *column);
    let entry = (st.delta.iter()).find(|e| e.brought_in() == Some(nth) && !st.is_dead(e.key()))?;
    let equation = (st.delta.iter()).any(|e| e.binds(x) && is_an_equation(e));
    let in_xi = |e: &Entry<S::T>| xi.contains(&e.key());
    let label: &Label<S::T> = &st.label;
    let leaves = |e: &Entry<S::T>| leave.iter().any(|x| e.binds(*x));
    let mut all = Vec::new();
    let mut new: Vec<Entry<S::T>> = Vec::with_capacity(old.len());
    let mut puts = Vec::new();
    let old: Vec<Entry<S::T>> = st.delta.iter().filter(|e| in_xi(e)).cloned().collect();
    let rho = Rc::new(rho);
    let rho = s.bind(&puts);
    let Some(all) = all_binders(st) else {
    let Some(column) = label.columns.get(place.column) else {
    match entry {
    match entry {
    matches!(
    mut puts: Vec<(Var<S>, V<S>)>,
    Ok(())
    Ok(BoundAgain { old, new, rho })
    Ok(puts)
    Ok(value)
    Place(PatPlace<T>),
    place.column == prefix.column && place.path.starts_with(&prefix.path)
    place: &PatPlace<S::T>,
    places: &[(PatPlace<S::T>, Slot)],
    places: &[(PatPlace<S::T>, Slot)],
    s: &mut S,
    s: &mut S,
    s: &mut S,
    Some(all)
    st.dead.push(x);
    st.delta
    st.delta.extend(new.iter().cloned());
    st.goal = s.under_type(st.goal, &rho)?;
    st.label.trail.push(rho.clone());
    st: &mut State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    xi: &[Var<S>],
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
    }
    }
    }
    };
    };
) -> Ask<BoundAgain<S::T>> {
) -> Made<S, V<S>> {
) -> Made<S, Vec<(Var<S>, V<S>)>> {
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 13.2: places
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! **σ̂ goes by places** (13.2): every binder stands for one place of the clause's patterns, or for one entry of Λᵍ,
//! `delta` is ALL of Λ, live and dead, in Λ's order; [`State::dead`] lists the dead. While a constructor pattern's
//! and is sent to the value that the label has there ([`value_at`], [`sigma_hat`]).
//! binders of Λ: no binder is typed over one, because the binder of the pattern in hand stays live until the
//! equations are taken they stand at `delta`'s end, after the pattern's fields, as entries like a tree's. They are no
//! pattern's own solution (13.3, 3), and each has left by the time that Λ is read off.
//! So "lives before" is asked in Λ's order with ρ copying every binder from w on, live or dead (13.4, 3), by the
//! state, and that is [`bind_again`].
//! very functions that ask it of a tree's state: they go by position in `delta`. What differs is the change of
//! Λ, the telescope of a clause's statement (13.2), held as a [`State`] from which nothing leaves (13.4).
///
///
///    **The type of a binder that stands already is left as it is:** every name that it spells is bound before it.
///    and if it was an unsolved field of the case in hand, that field is solved.
///    case's field), and the old binder is dead; a dead binder's copy is dead.
///    made so far. No binder is asked whether its type changes.
/// 1. Each entry of `xi` (keys, in Λ's order), live or dead, gets a copy, at its type under `puts` and the copies
/// 2. Each binder listed in `leave` is dead from now on. It keeps its place and its type. Its slot turns indirect,
/// 3. The copies are appended at the end, in order. A live binder's copy takes over the place (the slot, the
/// 4. The whole substitution goes through what is read under σ̂: the equations' sides, the goal, every slot's value.
/// [`State::bind_again`] in a statement (13.4, items 5 and 6): **nothing leaves Λ.**
/// A live binder's copy takes over the place: its slot, and its field of the case in hand.
/// again as in a tree, with nothing left behind.
/// An entry's binders: a variable's one, a cube's dimensions.
/// An equation is no binder of Λ (13.4, 2): one that is listed in `leave` does leave, and one in `xi` is bound
/// An equation's T and its two sides, through a substitution.
/// Every binder of Λ, live and dead, in Λ's order, with what it stands for. None: a binder stands for nothing, which
/// is antt's own fault.
/// opened beneath one: its value is the projection, field by field, of the value at the last place above it
/// patterns has got ([`crate::tree::Alive::places`]). A place that is no pattern's is a component that 8.2 or 4.7 has
/// place's value, and is left out.
/// that a pattern has. `st` is the state whose label it is, for a refusal's sake.
/// The present value of an entry of Λᵍ, or of Δᵍ: that of the live entry with its number (15.4).
/// The value that a label has at a place (13.2). `places` is the clause's own list of which slot each place of its
/// What a binder of Λ stands for (13.2).
/// Whether `place` is `prefix`, or lies beneath it.
/// Whether the two are one place.
/// x is solved, split or opened: it is dead, unless it is an equation, which is no binder of Λ.
/// σ̂ : Λ → Λ (13.2), as what it puts: each DEAD binder to the value of its place under σ. A live binder is its
fn carry<S: Sem>(s: &mut S, e: &mut Equation<S::T>, rho: &crate::sem::Rho<S::T>) -> Ask<()> {
fn hand_over<T: Types>(st: &mut State<T>, was: T::Var, copy: T::Var) {
fn let_go<T: Types>(st: &mut State<T>, x: T::Var) {
pub(crate) fn bind_again<S: Sem>(
pub(super) enum StandsFor<T: Types> {
pub(super) fn all_binders<T: Types>(st: &State<T>) -> Option<Vec<(T::Var, StandsFor<T>)>> {
pub(super) fn begins_with<T: Types>(place: &PatPlace<T>, prefix: &PatPlace<T>) -> bool {
pub(super) fn binders<T: Types>(entry: &Entry<T>) -> Vec<T::Var> {
pub(super) fn brought_in_now<T: Types>(st: &State<T>, nth: u32, dim: usize) -> Option<T::V> {
pub(super) fn is_an_equation<T: Types>(entry: &Entry<T>) -> bool {
pub(super) fn same_place<T: Types>(a: &PatPlace<T>, b: &PatPlace<T>) -> bool {
pub(super) fn sigma_hat<S: Sem>(
pub(super) fn value_at<S: Sem>(
use crate::judge::Formed;
use crate::sem::{Ask, Asked, At, Bound, Hint, Premise, Rule, Sem, Typed, Types, V, Var};
use crate::state::{
use crate::text::{PatPlace, PatStep};
use crate::why::{Invariant, Made};
use std::rc::Rc;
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
