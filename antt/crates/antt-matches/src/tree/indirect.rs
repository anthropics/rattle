







                    a.constrain(part, pat, place.then(PatStep::Con(c, k)));
                    candidates: cons.clone(),
                    case: Box::new(st.label_now(s, *pat_at)?),
                    clause: clause_at(f, a.clause),
                    dropped_by: vec![t],
                    family: sort,
                    place: *pat_at,
                    refuted_by: None,
                    step: None,
                    ty: t.ty,
                && alive.iter().any(|a| a.open_at(slot).next().is_some())
                a.send_on(slot, own);
                at: pat_at,
                cons,
                cons, at: pat_at, ..
                continue;
                continue;
                explicit,
                for (k, (&part, pat)) in parts.iter().zip(written).enumerate() {
                let nth = cons.iter().position(|con| *con == c).unwrap_or(0);
                let written = spread(s, &st.label, decl, nth, explicit, named, *pat_at)?;
                named,
                None => Why::WrongConstructor {
                pattern: at,
                slot: t,
                Some(_) => Why::Unreachable {
                Some(_) if a.is_a_copy() => continue,
                }
                },
                },
            && let Some(w) = constructors(s, f, st, slot, t, at, alive)?
            &[t],
            &[t],
            Asked::new(Rule::IndirectSlot, Premise::Carrying),
            Asked::new(Rule::IndirectSlot, Premise::Carrying),
            at,
            at,
            at_a_constructor(s, f, st, slot, t, sort, at, con, &fields, alive)?;
            continue;
            else {
            Err(st.refused(s, why, at).into())
            for a in alive {
            head,
            if cons.contains(&c) {
            if let Pat::Con {
            let own = own_slot_or_this(st, slot, w);
            let Pat::Con {
            let why = match declared.pick(cons) {
            let why = Why::Inaccessible {
            Ok(None)
            Ok(None)
            pattern: at,
            return Err(st.refused(s, why, *pat_at).into());
            return Ok(None);
            return Ok(Some((w, at)));
            s,
            s,
            scrutinee: t,
            st.label.row(slot).own.is_none()
            tuples(s, st, slot, t, at, alive)?;
            ty,
            ty: ty.unwrap_or(value),
            value,
            value,
            x: None,
            {
            }
            }
            }
            } = &pat
            } = pat
            };
            };
            };
        &[t],
        &[t],
        (alive.iter_mut()).for_each(|a| drop(a.take(slot, has_no_part)));
        (Formed::Data { sort, .. }, Elements::MoreThanOne(data)) => (sort, data),
        (head, _) => return Err(not_data(s, st, HeadKind::from(&head)).into()),
        )?;
        )?;
        .collect();
        .map(|(field, d)| (st.label).add_whole(field.value, Some(field.ty), None, d.implicit))
        // (a tuple of no part asks nothing here)
        // A dimension has no type (3.5), and no rule makes a dimension's slot indirect: a pattern at one
        // is refused at its direct slot (15.5 (a)).
        // Row 5.
        // Row 6.
        // Row 7. 2.3's `con` is a point constructor, so a path constructor's value answers *other*.
        Asked::new(Rule::IndirectSlot, Premise::Declared),
        Asked::new(Rule::IndirectSlot, Premise::ValueHead),
        at,
        at,
        at_hand
        declared,
        for (pat, place) in a.take(slot, is_con) {
        for pat in a.open_at(slot) {
        head,
        Head::Component { of, .. } => Ok(Some(of)),
        Head::Con { con, fields } => {
        Head::Other => {
        Head::Variable(w) => {
        held_to_the_fields(s, st, (None, t), (by, at), written)?
        if let Some(at) = first_at(alive, slot, is_con)
        if let Some(at) = first_at(alive, slot, is_tuple) {
        let (value, ty) = st.carried(held, s, at)?;
        let held = st.label.brought_up(s, slot);
        let met = st.label.in_order().into_iter().find(|&slot| {
        let Some(at) = (alive.iter()).find_map(|a| a.open_at(slot).next().map(Pat::at)) else {
        let Some(slot) = met else {
        let t = Typed {
        let ty = s.tele_type(&tele, &values);
        let ty = st.asked(
        let value = s.project(t.value, field);
        let value = st.asked(
        let why = Why::NotData {
        parts.push(st.label.add_whole(value, Some(ty), None, false));
        return Err(st.broken(s, Invariant::Slots, at).into());
        s,
        s,
        st.label.row_mut(at_hand).own = Some(w);
        st.refused(s, why, at)
        unreachable!("it has said yes of a record type")
        values.push(value);
        {
        }
        }
        }
        }
        }
        }
        }
        });
        };
        };
        };
        };
    (alive.iter_mut()).for_each(|a| a.hand_on_the_parts(&st.label, slot));
    )? {
    )?;
    // A value whose head form is the constructor c stands at c's data type (2.3): anything else is antt's own fault.
    // c's declaration: row 3 reads from it which of c's fields are implicit.
    // now reaches no leaf, and 4.9 refuses it. A pattern none of whose candidates is the type's is told as at a
    // Row 1: `t.fⱼ /? pⱼ`, each at a new, indirect slot.
    // Row 3: `āⱼ /? pⱼ`, each at a new, indirect slot.
    // Row 4: "the clause is **not alive** in this case". A clause that is no copy is alive on no other path, so it
    // split (18.7).
    alive.retain(|a| !a.open_at(slot).any(another));
    alive: &mut [Alive<S::T>],
    alive: &mut Vec<Alive<S::T>>,
    alive: &mut Vec<Alive<S::T>>,
    alive: &mut Vec<Alive<S::T>>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    c: Con<S>,
    else {
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    fields: &[Typed<V<S>>],
    for &field in &fields {
    for a in alive {
    for a in alive.iter() {
    let (sort, data) = match st.formed(s, t.ty, by, at, |s| not_data(s, st, HeadKind::Stuck))? {
    let another = |pat: &Pat<S::T>| matches!(pat, Pat::Con { cons, .. } if !cons.contains(&c));
    let by = Asked::new(Rule::IndirectSlot, Premise::TypeHead);
    let by = Asked::new(Rule::IndirectSlot, Premise::TypeHead);
    let declared = s.declared(sort, at);
    let declared = st.asked(
    let Formed::Record { fields, tele, .. } =
    let head = judge::value_head(s, t.value, &data);
    let mut parts = Vec::new();
    let mut values = Vec::new();
    let not_data = |s: &mut S, st: &State<S::T>, head| {
    let parts: Vec<Slot> = (fields.iter().zip(&decl.fields))
    let Some((_, decl)) = declared.con(c) else {
    let written = alive.iter().flat_map(|a| a.open_at(slot)).collect();
    loop {
    match st.asked(
    Ok(())
    Ok(())
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    slot: Slot,
    slot: Slot,
    slot: Slot,
    sort: Sort<S>,
    st.label.row_mut(slot).parts = Parts::Con(c, parts.clone());
    st.label.row_mut(slot).parts = Parts::Tuple(parts, unify::labels(s, &fields, at));
    st.label.slot_of(w).unwrap_or_else(|| {
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    t: Typed<V<S>>,
    t: Typed<V<S>>,
    t: Typed<V<S>>,
    }
    }
    }
    }
    }
    })
    };
    };
    };
    };
) -> Made<S, ()> {
) -> Made<S, ()> {
) -> Made<S, Option<(Var<S>, At<S>)>> {
) -> Made<S, Option<Var<S>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! "A solution or an opening can give a slot a value that is not its own variable: the text then asks
//! A pattern at an indirect slot (4.7).
//! for a split at a position whose variable has left Δ, and **no split is made there**." The PATTERN
//! picks the row first, then a head form; the first row that fits is taken.
//! slot has one value, so one question answers for them all, and a slot's parts are made once.
//! The slots are taken in the order of columns, and at each slot all the clauses alive at once: a
///
///
///
/// "A constructor pattern is met at a data type, which has more than one element or none, so rows 5 and
/// "Nothing is opened, also where t IS a live variable".
/// 4.7, applied to every unsolved constraint at an indirect slot, and to those that it makes in
/// 6 are well defined." That A is one is asked first: at any other head form, and at none, the pattern is refused
/// `rec` node; a component that 8.2 opened) takes as its own the leftmost slot among those at which a
/// `Some((w, at))` is row 6: a constructor pattern, at `at`, has met a component of the live variable
/// as 5.1 refuses it at a direct slot. t's own head form is asked at a data type alone (2.3).
/// clause alive has a constructor pattern that row 5 sends to it at this node.
/// Row 5: w's own slot, which is direct. A variable with no slot of its own (an index variable of a
/// Rows 1 and 2: the tuple patterns at `slot`, whose value is t : A. Only A's head form is asked:
/// Rows 3 and 4: t's head form is `c ā`, at the data type `sort`.
/// Rows 3 to 7: the constructor patterns at `slot`, whose value is t : A. `Some(w)` is row 6.
/// That is the slot at hand, since [`indirect`] takes the slots from the left; no other slot is asked
/// their stead, until each stands at a direct slot. `None`: they all do.
/// w, which is to be opened as a node of the tree. The rule is then applied again at the node beneath,
/// what it holds (2.10).
/// where every slot holds its new value. What this call has done so far stands in `st` and `alive`.
fn at_a_constructor<S: Sem>(
fn constructors<S: Sem>(
fn own_slot_or_this<T: Types>(st: &mut State<T>, at_hand: Slot, w: T::Var) -> Slot {
fn tuples<S: Sem>(
pub(crate) fn indirect<S: Sem>(
use crate::judge::{self, Elements, Formed, Head};
use crate::sem::{Asked, At, Con, Premise, Rule, Sem, Sort, Typed, Types, V, Var};
use crate::state::{Parts, Slot, State};
use crate::text::{Function, Pat, PatStep};
use crate::unify;
use crate::why::{HeadKind, Invariant, Made, Why};
use super::cases::spread;
use super::{Alive, clause_at, first_at, has_no_part, held_to_the_fields, is_con, is_tuple};
}
}
}
}
}
