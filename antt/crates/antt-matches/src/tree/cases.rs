// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sorting the clauses into cases (4.6, 18.7); a case that no clause reaches (4.8); a clause that
//! reaches no leaf (4.9).
//!
//! [`crate::split::case`] makes a case's state and has its equations taken; what the clauses owe and
//! are owed there is said here. It calls, in this order: [`sort`], once the case's fields are bound;
//! [`calls_beneath`]; and, with the equations' outcome, [`beneath`].

use std::collections::HashSet;

use super::{Alive, clause, clause_at, is_con, is_labeled, node};
use crate::deriv::{Outcome, Step};
use crate::sem::{
    Asked, At, Bound, ConDecl, Declared, Premise, Rule, Sem, Sort, Tm, Typed, V, Var,
};
use crate::state::{Equation, Label, Parts, Slot, State};
use crate::text::{CallId, Function, Named, Pat, PatStep, Unserved};
use crate::why::{FailedOf, HeadKind, Made, Why};

/// The patterns that `c p̄` writes, one for each declared field of c and then one for each of its
/// dimensions (4.6): an explicit field's in the order written, "an implicit field by name, or a
/// blank". "A pattern that writes another number of explicit arguments than c has explicit fields, or
/// `{z = p}` for a name that no implicit field of c has, is refused." A name that is written twice
/// is refused too (`FieldNamedAgain`). `nth` is c's number among the pattern's candidates.
///
/// **The names stand in the type's order:** the explicit patterns take c's explicit fields in order, and `{z = p}` is an
/// implicit field that no pattern before it has reached, and that stands before c's next explicit field
/// (`NamedOutOfOrder`). It is a rule of the surface, the same as at an application's arguments; the names would bind
/// rightly without it.
pub fn spread<S: Sem>(
    s: &mut S,
    label: &Label<S::T>,
    decl: &ConDecl<S::T>,
    nth: usize,
    explicit: &[Pat<S::T>],
    named: &[Named<S::T>],
    at: At<S>,
) -> Result<Vec<Pat<S::T>>, FailedOf<S>> {
    let refuse = |s: &mut S, why| Err(label.refused(s, why, at));
    let constructor = decl.con;
    let fields = decl.fields.iter().filter(|f| !f.implicit).count();
    if explicit.len() != fields + decl.dims {
        return refuse(
            s,
            Why::ConstructorArity {
                constructor,
                found: explicit.len() as u32,
                fields: fields as u32,
                dimensions: decl.dims as u32,
                place: at,
            },
        );
    }
    let mut written = explicit.iter().cloned();
    let mut parts: Vec<Option<Pat<S::T>>> = decl
        .fields
        .iter()
        .map(|field| if field.implicit { None } else { written.next() })
        .collect();
    // `cursor`: the first field that no pattern written so far has reached; `taken`: how many explicit patterns stand before it.
    let (mut cursor, mut taken) = (0, 0);
    for name in named {
        if name.passed_over {
            if let Some(Some(k)) = name.positions.get(nth) {
                parts[*k].get_or_insert_with(|| name.pat.clone());
            }
            continue;
        }
        while taken < name.after {
            let next = (cursor..decl.fields.len()).find(|k| !decl.fields[*k].implicit);
            cursor = next.map_or(decl.fields.len(), |k| k + 1);
            taken += 1;
        }
        let position = name.positions.get(nth).copied().flatten();
        let Some((k, part @ None)) = position.and_then(|k| Some((k, parts.get_mut(k)?))) else {
            // (the constructor has the field, and an earlier pattern has taken it; or it has none of that name)
            let taken = position.filter(|k| parts.get(*k).is_some_and(Option::is_some));
            let (name, place) = (name.name_at, at);
            return refuse(
                s,
                match taken {
                    Some(field) => Why::FieldNamedAgain {
                        constructor,
                        field,
                        name,
                        place,
                    },
                    None => Why::NoSuchField {
                        constructor,
                        name,
                        place,
                    },
                },
            );
        };
        let too_late = k < cursor;
        if too_late || decl.fields[cursor..k].iter().any(|field| !field.implicit) {
            return refuse(
                s,
                Why::NamedOutOfOrder {
                    constructor,
                    name: name.name_at,
                    place: at,
                    too_late,
                },
            );
        }
        *part = Some(name.pat.clone());
        cursor = k + 1;
    }
    Ok(parts
        .into_iter()
        .map(|part| part.unwrap_or(Pat::blank(at)))
        .chain(written)
        .collect())
}

/// What 4.6 and 18.7 refuse at a split of the variable of `slot`, at `X ps ē`: asked "at once: before
/// any equation is made, any body read". Each pattern's constructor is one of X's
/// (`WrongConstructor`), and is written with its fields (`ConstructorArity`, `NoSuchField`). Where
/// 4.7's row 5 or 6 has sent a second constraint to the slot, "the clause goes to the case of c only
/// if both name c; otherwise it is alive in no case, and 4.9 refuses it". The clause's own pattern
/// there can be a tuple, which at a data type is `ExpectedRecord` (8.1's premise).
///
/// So, once this has said yes, every clause alive has at the slot one constructor pattern or more,
/// all of one constructor of X, and nothing else: it goes to exactly one case.
///
/// `ty`: the variable's type, whose head form the caller has just taken. It goes into `WrongConstructor`
/// for the refusal's words, and nothing here looks at it.
pub(crate) fn held_to_the_declaration<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    slot: Slot,
    family: Sort<S>,
    ty: V<S>,
    declared: &Declared<S::T>,
    alive: &[Alive<S::T>],
) -> Result<(), FailedOf<S>> {
    let refuse = |s: &mut S, why, at| Err(st.refused(s, why, at));
    let row = st.label.row(slot);
    // (what the slot holds is for a refusal's words alone: it is read where one is made)
    let held = |s: &mut S, at| {
        let (value, ty) = st.carried(st.label.read(s, slot), s, at)?;
        Ok(Typed {
            value,
            ty: ty.unwrap_or(value),
        })
    };
    for a in alive {
        let mut first = None;
        for pat in a.open_at(slot) {
            let Pat::Con {
                cons,
                explicit,
                named,
                at,
            } = pat
            else {
                let why = Why::ExpectedRecord {
                    x: row
                        .own
                        .and_then(|x| st.position(x))
                        .map(|i| st.tell(&st.delta[i])),
                    slot: held(s, pat.at())?,
                    pattern: pat.at(),
                    head: HeadKind::Data,
                    labeled: is_labeled(pat),
                };
