









                        .and_then(|x| st.position(x))
                        .map(|i| st.tell(&st.delta[i])),
                        .own
                        constructor,
                        constructor,
                        field,
                        name,
                        name,
                        place,
                        place,
                    candidates: cons.clone(),
                    case: Box::new(st.label_now(s, *at)?),
                    clause: clause_at(f, a.clause),
                    constructor,
                    dropped_by: vec![held(s, *at)?],
                    family,
                    head: HeadKind::Data,
                    labeled: is_labeled(pat),
                    name: name.name_at,
                    None => Why::NoSuchField {
                    pattern: pat.at(),
                    place: *at,
                    place: at,
                    refuted_by: None,
                    slot: held(s, pat.at())?,
                    Some(field) => Why::FieldNamedAgain {
                    step: None,
                    too_late,
                    ty,
                    x: row
                    },
                    },
                "a clause at a split has patterns of one constructor at the slot, and no other pattern"
                a.constrain(part, pat, place.then(PatStep::Con(decl.con, k)));
                a.is_a_copy() || !a.open_at(slot).any(names_c),
                at,
                at,
                case: Box::new(case),
                clause,
                cons,
                cons,
                constructor,
                continue;
                dimensions: decl.dims as u32,
                dropped_by: Vec::new(),
                explicit,
                explicit,
                fields: fields as u32,
                found: explicit.len() as u32,
                let why = Why::ExpectedRecord {
                let why = Why::Unreachable {
                let why = Why::WrongConstructor {
                match taken {
                named,
                named,
                parts[*k].get_or_insert_with(|| name.pat.clone());
                place: at,
                refuted_by: refuting(&steps).map(Box::new),
                return refuse(s, why, *at);
                return refuse(s, why, *at);
                return refuse(s, why, pat.at());
                s,
                s,
                step: Some(Asked::new(Rule::Refute, Premise::Guard)),
                Why::NamedOutOfOrder {
                },
                },
                };
                };
                };
            );
            );
            );
            .collect(),
            .copied()
            .filter(stands_beneath)
            .iter()
            .own
            // (the constructor has the field, and an earlier pattern has taken it; or it has none of that name)
            a.is_copied_at(slot);
            assert!(
            continue;
            continue;
            cursor = next.map_or(decl.fields.len(), |k| k + 1);
            else {
            else {
            Err(label.refused(s, why, clause.at).into())
            Err(super::missing(s, f, &state, at, absurd).into())
            for (k, (&part, pat)) in parts.iter().zip(written).enumerate() {
            if *first.get_or_insert(decl.con) != decl.con && !a.is_a_copy() {
            if let Some(Some(k)) = name.positions.get(nth) {
            let (name, place) = (name.name_at, at);
            let carrying = Asked::new(Rule::Refute, Premise::Carrying);
            let case = label.asked(label.settled(s), s, carrying, &[], clause.at)?;
            let clause = clause_at(f, first.clause);
            let next = (cursor..decl.fields.len()).find(|k| !decl.fields[*k].implicit);
            let nth = cons.iter().position(|c| *c == decl.con).unwrap_or(0);
            let Pat::Con {
            let Pat::Con {
            let rest = node(s, f, *state, alive, unserved)?;
            let Some((nth, _, decl)) = declared.pick(cons) else {
            let taken = position.filter(|k| parts.get(*k).is_some_and(Option::is_some));
            let why = Why::Unreachable {
            let written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
            Ok((steps, Some(rest)))
            return refuse(
            return refuse(
            s,
            spread(s, &st.label, decl, nth, explicit, named, *at)?;
            taken += 1;
            ty: ty.unwrap_or(value),
            value,
            Why::ConstructorArity {
            }
            }
            }
            } = &pat
            } = pat
            },
            };
            };
            };
            };
        (Outcome::Refuted { steps }, None) => Ok((steps, None)),
        (Outcome::Refuted { steps }, Some(first)) => {
        (Outcome::Yes { state, .. }, _) if alive.is_empty() => {
        (Outcome::Yes { state, steps }, _) => {
        );
        *part = Some(name.pat.clone());
        .chain(of_dims)
        .chain(written)
        .collect())
        .collect();
        .collect();
        .collect();
        .fields
        .flat_map(|a| clause(f, a.clause).calls.iter().map(|c| c.id))
        .into_iter()
        .iter()
        .map(|(field, d)| (field.value, Some(field.ty), field.var, d.implicit));
        .map(|(value, ty, own, implicit)| st.label.add_whole(value, ty, Some(own), implicit))
        .map(|field| if field.implicit { None } else { written.next() })
        .map(|part| part.unwrap_or(Pat::blank(at)))
        _ => None,
        cursor = k + 1;
        for (pat, place) in a.take(slot, is_con) {
        for pat in a.open_at(slot) {
        here.push(a);
        if !a.open_at(slot).all(names_c) {
        if a.open_at(slot).next().is_none() {
        if name.passed_over {
        if too_late || decl.fields[cursor..k].iter().any(|field| !field.implicit) {
        let (value, ty) = st.carried(st.label.read(s, slot), s, at)?;
        let mut a = a.clone();
        let mut first = None;
        let position = name.positions.get(nth).copied().flatten();
        let Some((k, part @ None)) = position.and_then(|k| Some((k, parts.get_mut(k)?))) else {
        let too_late = k < cursor;
        Ok(Typed {
        own: unserved
        pools: unserved.pools.clone(),
        return refuse(
        s.holds(a.weight());
        Step::Conflict(step) => Some(step.parts().q.equation.clone()),
        Step::Cycle(step) => Some(step.parts().q.equation.clone()),
        while taken < name.after {
        |pat: &Pat<S::T>| matches!(pat, Pat::Con { cons, .. } if cons.contains(&decl.con));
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
        };
    // (what the slot holds is for a refusal's words alone: it is read where one is made)
    // `cursor`: the first field that no pattern written so far has reached; `taken`: how many explicit patterns stand before it.
    absurd: bool,
    alive: &[Alive<S::T>],
    alive: &[Alive<S::T>],
    alive: &[Alive<T>],
    alive: Vec<Alive<S::T>>,
    Asked, At, Bound, ConDecl, Declared, Premise, Rule, Sem, Sort, Tm, Typed, V, Var,
    at: At<S>,
    at: At<S>,
    decl: &ConDecl<S::T>,
    decl: &ConDecl<S::T>,
    declared: &Declared<S::T>,
    dims: &[(Var<S>, V<S>)],
    explicit: &[Pat<S::T>],
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<T>,
    family: Sort<S>,
    fields: &[Bound<S::T>],
    for a in alive {
    for a in alive {
    for name in named {
    if explicit.len() != fields + decl.dims {
    label: &Label<S::T>,
    label: &Label<S::T>,
    let (mut cursor, mut taken) = (0, 0);
    let beneath: HashSet<CallId> = (alive.iter())
    let constructor = decl.con;
    let fields = decl.fields.iter().filter(|f| !f.implicit).count();
    let held = |s: &mut S, at| {
    let mut here = Vec::new();
    let mut parts: Vec<Option<Pat<S::T>>> = decl
    let mut written = explicit.iter().cloned();
    let names_c =
    let of_dims = dims.iter().map(|&(var, value)| (value, None, var, false));
    let of_fields = (fields.iter().zip(&decl.fields))
    let parts: Vec<Slot> = of_fields
    let refuse = |s: &mut S, why, at| Err(st.refused(s, why, at));
    let refuse = |s: &mut S, why| Err(label.refused(s, why, at));
    let row = st.label.row(slot);
    let stands_beneath = |call: &CallId| beneath.contains(call);
    match (outcome, alive.iter().find(|a| !a.is_a_copy())) {
    match steps.last()? {
    named: &[Named<S::T>],
    nth: usize,
    Ok(())
    Ok(here)
    Ok(parts
    outcome: Outcome<S::T>,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    slot: Slot,
    slot: Slot,
    st.label.row_mut(slot).parts = Parts::Con(decl.con, parts.clone());
    st: &mut State<S::T>,
    st: &State<S::T>,
    ty: V<S>,
    Unserved {
    unserved: &Unserved,
    unserved: Unserved,
    }
    }
    }
    }
    }
    }
    }
    };
) -> Made<S, (Vec<Step<S::T>>, Option<Tm<S>>)> {
) -> Made<S, Vec<Alive<S::T>>> {
) -> Result<(), FailedOf<S>> {
) -> Result<Vec<Pat<S::T>>, FailedOf<S>> {
) -> Unserved {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`calls_beneath`]; and, with the equations' outcome, [`beneath`].
//! [`crate::split::case`] makes a case's state and has its equations taken; what the clauses owe and
//! are owed there is said here. It calls, in this order: [`sort`], once the case's fields are bound;
//! reaches no leaf (4.9).
//! Sorting the clauses into cases (4.6, 18.7); a case that no clause reaches (4.8); a clause that
///
///
///
///
///
///
///
/// (4.8), which has no clause in any case. It gives back the steps with *rest*, which is none where
/// (`NamedOutOfOrder`). It is a rule of the surface, the same as at an application's arguments; the names would bind
/// (`WrongConstructor`), and is written with its fields (`ConstructorArity`, `NoSuchField`). Where
/// **The names stand in the type's order:** the explicit patterns take c's explicit fields in order, and `{z = p}` is an
/// *Yes*, and a clause is alive: the subtree, by [`node`]. *Yes*, and none is: "refused (*a missing
/// 11.3's S in a case of a split: "those of S that stand in clauses beneath that case". `alive` are
/// 4.5, or at a block's root 11.9.2, has held every pattern at the slot to the declaration before the
/// 4.6, for the case of c at a split of the variable whose own slot is `slot`. "A clause alive with
/// 4.7's row 5 or 6 has sent a second constraint to the slot, "the clause goes to the case of c only
/// `alive` are the case's clauses and `unserved` its calls; `at` is the split's span; `label` is the
/// `slot` itself holds, `c Δc` at c's target, is the caller's to set (5.2).
/// `ty`: the variable's type, whose head form the caller has just taken. It goes into `WrongConstructor`
/// `x /? c p̄` goes to the case of c, its constraint replaced by `zⱼ /? pⱼ`, each at a new slot, for
/// `{z = p}` for a name that no implicit field of c has, is refused." A name that is written twice
/// all of one constructor of X, and nothing else: it goes to exactly one case.
/// any equation is made, any body read". Each pattern's constructor is one of X's
/// blank". "A pattern that writes another number of explicit arguments than c has explicit fields, or
/// c's fields z̄ … It goes to no other case." A clause with no pattern at the slot goes to every case.
/// case*), with the label as the clause skeleton" (4.8). *Refuted*, and none is alive: the case is
/// clauses of this case. `fields` is Δc and `dims` c's dimensions, as the case has bound them. What
/// closed. *Refuted*, and a clause is alive that is no copy: that clause is *unreachable* (4.9).
/// dimensions (4.6): an explicit field's in the order written, "an implicit field by name, or a
/// field, and then one for each dimension; lists them as the parts of `slot`; and gives back the
/// for the refusal's words, and nothing here looks at it.
/// if both name c; otherwise it is alive in no case, and 4.9 refuses it". The clause's own pattern
/// implicit field that no pattern before it has reached, and that stands before c's next explicit field
/// is refused too (`FieldNamedAgain`). `nth` is c's number among the pattern's candidates.
/// It makes the new slots in `st`'s label, one for each declared field, whose own variable is that
/// its own, which is the caller's to do.
/// label at the case's start, for 4.9's refusal; `absurd` says that the split is an absurd one
/// rightly without it.
/// So, once this has said yes, every clause alive has at the slot one constructor pattern or more,
/// split was made (`held_to_the_declaration`), so nothing is refused here that was not refused there, and a clause
/// that names c at the slot has nothing else there.
/// the case is refuted: what [`crate::lower::steps()`] takes.
/// the case's clauses. The pools go down as they are; a split at a type with a path constructor adds
/// The equation that the last step refuted.
/// The patterns that `c p̄` writes, one for each declared field of c and then one for each of its
/// there can be a tuple, which at a data type is `ExpectedRecord` (8.1's premise).
/// What 4.6 and 18.7 refuse at a split of the variable of `slot`, at `X ps ē`: asked "at once: before
/// What stands beneath a case once its equations are taken (5.3), with what the clauses owe there.
fn refuting<T: crate::sem::Types>(steps: &[Step<T>]) -> Option<Equation<T>> {
pub fn beneath<S: Sem>(
pub fn calls_beneath<T: crate::sem::Types>(
pub fn sort<S: Sem>(
pub fn spread<S: Sem>(
pub(crate) fn held_to_the_declaration<S: Sem>(
use crate::deriv::{Outcome, Step};
use crate::sem::{
use crate::state::{Equation, Label, Parts, Slot, State};
use crate::text::{CallId, Function, Named, Pat, PatStep, Unserved};
use crate::why::{FailedOf, HeadKind, Made, Why};
use std::collections::HashSet;
use super::{Alive, clause, clause_at, is_con, is_labeled, node};
}
}
}
}
}
}
};
