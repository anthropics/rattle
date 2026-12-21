// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Call, column, pattern place (11.1); descends, repeats (11.2).
//!
//! Everything here reads the clauses' text and declarations. No value is read and no judgment is
//! asked: the operations of [`Sem`] that are used are [`Sem::declared`] and [`Sem::declared_by`],
//! which give declared facts (2.8).
//!
//! **A constructor's name can be overloaded,** so a pattern and a call hold candidates, and a type
//! picks among them. Along a place's path the step names the
//! constructor. "Written again" needs no pick: the two texts are held against each other, and must
//! share a candidate that has the names they write. "A proper part at X" (11.2) needs X's
//! declaration, which says which candidate is X's and which of its fields are recursive: so that half
//! is a function of its own, [`proper_part`], and whoever asks it brings X.

use std::collections::HashSet;
use std::rc::Rc;

use crate::sem::{Ask, At, Con, ConDecl, Declared, Recursive, Sem, Types};
use crate::state::{Down, Label, Parts, Slot};
use crate::text::{
    Call, CallArg, CallId, Clause, Function, Labels, Named, Pat, PatPlace, PatStep, Plicity,
};
use crate::why::Descent;

/// A call with the clause in whose body it stands.
pub(super) struct InClause<'f, T: Types> {
    /// The clause.
    pub clause: &'f Clause<T>,
    /// The call.
    pub call: &'f Call<T>,
}

impl<T: Types> Clone for InClause<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T: Types> Copy for InClause<'_, T> {}

/// Every call in a function's clauses, in the text's order, each with its clause.
pub(super) fn all_calls<T: Types>(f: &Function<T>) -> impl Iterator<Item = InClause<'_, T>> {
    f.clauses.iter().flat_map(|clause| {
        let in_it = move |call| InClause { clause, call };
        clause.calls.iter().map(in_it)
    })
}

/// The listed calls, in the text's order.
pub(super) fn calls<'f, T: Types>(f: &'f Function<T>, ids: &[CallId]) -> Vec<InClause<'f, T>> {
    let ids: HashSet<CallId> = ids.iter().copied().collect();
    all_calls(f).filter(|c| ids.contains(&c.call.id)).collect()
}

/// A pattern as a clause has it at a position: written, or left out, which is a blank (4.1).
pub(crate) enum Written<'a, T: Types> {
    /// Written.
    Pat(&'a Pat<T>),
    /// An implicit that is not written, or a field for which `..` stands.
    Unwritten,
}

/// A call's text at a position: written, or left out, which is a blank (11.1).
enum Given<'a, T: Types> {
    Text(&'a CallArg<T>),
    LeftOut,
}

/// The pattern under a name for its hypothesis: `(r → h)` is r's pattern (12.4).
fn under_its_name<T: Types>(mut p: &Pat<T>) -> &Pat<T> {
    while let Pat::WithHypothesis { field, .. } = p {
        p = field;
    }
    p
}

/// Where field k of a constructor stands in a text that writes explicit arguments in order and
/// implicit ones by name: c's dimensions count as its last fields, and are written last among the
/// explicit arguments (11.1).
enum Stands {
    /// Among the explicit arguments, at this position.
    Explicit(usize),
    /// It is an implicit field: written by name, or not at all.
    ByName,
}

fn stands<T: Types>(decl: &ConDecl<T>, k: usize) -> Stands {
    let explicit_before = |n: usize| decl.fields[..n].iter().filter(|f| !f.implicit).count();
    match decl.fields.get(k) {
        Some(field) if field.implicit => Stands::ByName,
        Some(_) => Stands::Explicit(explicit_before(k)),
        // A dimension: it stands after all the explicit fields.
        None => {
            let fields = decl.fields.len();
            Stands::Explicit(explicit_before(fields) + (k - fields))
        }
    }
}

/// Field k of a constructor pattern whose `nth` candidate is `decl`'s constructor. `None`: the text has
/// too few explicit arguments, which 4.6 refuses.
pub(crate) fn field_of_a_pattern<'a, T: Types>(
    decl: &ConDecl<T>,
    nth: usize,
    explicit: &'a [Pat<T>],
    named: &'a [Named<T>],
    k: usize,
) -> Option<Written<'a, T>> {
    match stands(decl, k) {
        Stands::Explicit(i) => explicit.get(i).map(Written::Pat),
        Stands::ByName => {
            let written = named
                .iter()
                .find(|n| !n.passed_over && n.positions.get(nth) == Some(&Some(k)));
            Some(written.map_or(Written::Unwritten, |n| Written::Pat(&n.pat)))
        }
    }
}

/// The part of a call's tuple or record value to which `step` leads.
fn field_of_a_value<'a, T: Types>(
    args: &'a [CallArg<T>],
    labels: &Labels<T>,
    step: PatStep<T>,
) -> Option<Given<'a, T>> {
    (labels.part_or_rest(args, step)).map(|it| it.map_or(Given::LeftOut, Given::Text))
}

/// The same of a call's constructor.
fn field_of_a_call<'a, T: Types>(
    decl: &ConDecl<T>,
    nth: usize,
    explicit: &'a [CallArg<T>],
    named: &'a [(Vec<Option<usize>>, CallArg<T>)],
    k: usize,
) -> Option<Given<'a, T>> {
    match stands(decl, k) {
        Stands::Explicit(i) => explicit.get(i).map(Given::Text),
        Stands::ByName => {
            let written = named
                .iter()
                .find(|(positions, _)| positions.get(nth) == Some(&Some(k)));
            Some(written.map_or(Given::LeftOut, |(_, arg)| Given::Text(arg)))
        }
    }
}

/// A clause's pattern at a column. A column is a binder of the declared telescope that a pattern can
/// fill: a `[φ]` binder is none, and a binder beyond the written list's end is explicit (3.8). A named
/// pattern of the clause itself has no candidates to pick among: its first position is its binder's
/// number in that telescope.
pub(super) fn column<'a, T: Types>(
    f: &Function<T>,
    clause: &'a Clause<T>,
    j: usize,
) -> Option<Written<'a, T>> {
    let (mut columns, mut explicit) = (0, 0);
    for (binder, plicity) in f.binders.iter().enumerate() {
        match plicity {
            Plicity::Constraint => continue,
            Plicity::Implicit if columns == j => {
                let written = clause
                    .named
                    .iter()
                    .find(|n| n.positions.first() == Some(&Some(binder)));
                return Some(written.map_or(Written::Unwritten, |n| Written::Pat(&n.pat)));
            }
            Plicity::Explicit if columns == j => break,
            Plicity::Implicit => {}
            Plicity::Explicit => explicit += 1,
        }
        columns += 1;
    }
    clause
        .explicit
        .get(explicit + (j - columns))
        .map(Written::Pat)
}

/// c's declaration, with c's position in it.
fn declaration<S: Sem>(
    s: &mut S,
    c: Con<S>,
    at: At<S>,
) -> Ask<Option<(Rc<Declared<S::T>>, usize)>> {
    let declared = s.declared_by(c, at)?;
    let position = declared.con(c).map(|(position, _)| position);
    Ok(position.map(|position| (declared, position)))
}

/// `p|π` (11.1): a clause's pattern at a place. `None`: it is not defined, since the clause's pattern
/// at π's column does not write the path's constructors.
pub(super) fn pattern_at<'a, S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    clause: &'a Clause<S::T>,
    place: &PatPlace<S::T>,
    at: At<S>,
) -> Ask<Option<Written<'a, S::T>>> {
    let Some(mut here) = column(f, clause, place.column) else {
        return Ok(None);
    };
    for step in place.path.iter() {
        let Written::Pat(p) = here else {
            return Ok(None);
        };
        let next = match (under_its_name(p), step) {
            (
                Pat::Con {
                    cons,
                    explicit,
                    named,
                    ..
                },
                PatStep::Con(c, k),
            ) => match (cons.iter().position(|d| d == c), declaration(s, *c, at)?) {
                (Some(nth), Some((declared, i))) => {
                    field_of_a_pattern(&declared.cons[i], nth, explicit, named, *k)
                }
                _ => None,
            },
            (Pat::Tuple { parts, labels, .. }, _) => (labels.part_or_rest(parts, *step))
                .map(|part| part.map_or(Written::Unwritten, Written::Pat)),
            _ => None,
        };
        let Some(next) = next else {
            return Ok(None);
        };
        here = next;
    }
    Ok(Some(here))
}

/// `r|π` (11.1): the call's text at a place.
enum CallAtPlace<'a, T: Types> {
    /// A blank was met on the way, or stands there; and after how many steps the way last met a record's value.
    Blank(Option<usize>),
    /// The text there, and whether it lies in an argument that stands again.
    Text(&'a CallArg<T>, bool),
    /// Something else was met on the way.
    Undefined,
}

fn call_at<'a, S: Sem>(
    s: &mut S,
    call: &'a Call<S::T>,
    place: &PatPlace<S::T>,
) -> Ask<CallAtPlace<'a, S::T>> {
    let Some(mut here) = call.args.get(place.column) else {
        return Ok(CallAtPlace::Undefined);
    };
    let (mut again, mut by_a_label) = (false, None);
    for (steps, step) in place.path.iter().enumerate() {
        let next = match (here, step) {
            (CallArg::Blank, _) => return Ok(CallAtPlace::Blank(by_a_label)),
            (
                CallArg::Con {
                    cons,
                    explicit,
                    named,
                },
                PatStep::Con(c, k),
            ) => match (
                cons.iter().position(|d| d == c),
                declaration(s, *c, call.at)?,
            ) {
                (Some(nth), Some((declared, i))) => {
                    field_of_a_call(&declared.cons[i], nth, explicit, named, *k)
                }
                _ => None,
            },
            (CallArg::Tuple(args, labels), _) => {
                by_a_label = labels.written().map(|_| steps).or(by_a_label);
                field_of_a_value(args, labels, *step)
            }
            _ => None,
        };
        here = match next {
            Some(Given::Text(CallArg::Again(next))) => {
                again = true;
                &next[0]
            }
            Some(Given::Text(next)) => next,
            None if !again => return Ok(CallAtPlace::Undefined),
            Some(Given::LeftOut) | None => return Ok(CallAtPlace::Blank(by_a_label)),
        };
    }
    Ok(match here {
        CallArg::Blank => CallAtPlace::Blank(by_a_label),
        text => CallAtPlace::Text(text, again),
    })
}

/// The blanks of the call's text at column j, from the left, each with its place and its slot: as far as the text and `label` go down together
/// through point constructors and tuples.
pub(super) fn blanks_at<S: Sem>(
    s: &mut S,
    label: &Label<S::T>,
    call: &Call<S::T>,
    j: usize,
) -> Ask<Vec<(PatPlace<S::T>, Slot)>> {
    let whole = call.args.get(j).zip(label.columns.get(j));
    let whole = whole.map(|(text, slot)| (PatPlace::column(j), *slot, Given::Text(text)));
    let (mut todo, mut blanks): (Vec<_>, _) = (whole.into_iter().collect(), Vec::new());
    while let Some((place, slot, given)) = todo.pop() {
        match (given, &label.row(slot).parts) {
            (Given::Text(CallArg::Blank) | Given::LeftOut, _) => blanks.push((place, slot)),
            (
                Given::Text(CallArg::Con {
                    cons,
                    explicit,
                    named,
                }),
                Parts::Con(c, parts),
            ) => {
                if let Some(nth) = cons.iter().position(|d| d == c)
                    && let Some((declared, i)) = declaration(s, *c, call.at)?
                    && declared.cons[i].dims == 0
                {
                    todo.extend(parts.iter().enumerate().rev().filter_map(|(k, part)| {
                        let given = field_of_a_call(&declared.cons[i], nth, explicit, named, k)?;
                        Some((place.then(PatStep::Con(*c, k)), *part, given))
                    }));
                }
            }
            (Given::Text(CallArg::Tuple(args, labels)), whole @ Parts::Tuple(parts, _))
                if args.len() == parts.len() || labels.rest() =>
            {
                todo.extend(whole.steps().rev().filter_map(|(step, part)| {
                    let given = field_of_a_value(args, labels, step)?;
                    Some((place.then(step), part, given))
                }));
            }
            _ => {}
        }
    }
    Ok(blanks)
}

/// Whether the text r is the pattern p, constructor for constructor and binder for binder (11.2).
///
/// "A blank reads as the pattern again": a blank inside a constructor or a tuple that the call writes, a
/// `_` or an implicit left out, is whatever the pattern writes at that field, named or not. (Where
/// `r|π` itself is a blank the call repeats, and this function is not asked.) A part that a `pattern abbrev`
/// determines, in either text, is passed over. 11.8's step 3 compares the values in any case.
pub(super) fn same<T: Types>(r: &CallArg<T>, p: &Written<'_, T>) -> bool {
    // A loop: a text nests as deep as it is written. The pairs that are still to be held together.
    let mut pairs: Vec<(&CallArg<T>, Option<&Pat<T>>)> = vec![(
        r,
        match p {
            Written::Pat(p) => Some(p),
            Written::Unwritten => None,
        },
    )];
    while let Some((r, p)) = pairs.pop() {
        let p = match (r, p) {
            (CallArg::Blank, _) => continue,
            (_, None) => return false,
            (_, Some(p)) => under_its_name(p),
        };
        match (r, p) {
            (CallArg::Variable(x, 0), Pat::Variable { name, .. }) if x == name => {}
            (CallArg::Variable(x, 0), Pat::Dimension { name, .. }) if Some(*x) == *name => {}
            (
                CallArg::Con {
                    cons: called,
                    explicit: given,
                    named: given_by_name,
                },
                Pat::Con {
                    cons,
                    explicit,
                    named,
                    ..
                },
            ) => {
                let position =
                    |positions: &[Option<usize>], nth: usize| positions.get(nth).copied().flatten();
                let named = || named.iter().filter(|n| !n.passed_over);
                // A candidate that the two share and that has every name that they write: by it a name of
                // the one text is found in the other. (A name is one field of a candidate, so all such
                // candidates pair the names alike, and their order decides nothing.)
                let shared = cons.iter().enumerate().find_map(|(i, c)| {
                    let j = called.iter().position(|d| d == c)?;
                    (named().all(|n| position(&n.positions, i).is_some())
                        && (given_by_name.iter()).all(|(at, _)| position(at, j).is_some()))
                    .then_some((i, j))
                });
                let Some((i, j)) = shared else {
                    return false;
                };
                if given.len() != explicit.len() {
                    return false;
                }
                pairs.extend(still_to_pair(given, explicit));
                // An implicit that the pattern writes: the call writes it again, or leaves it out.
                for n in named() {
                    let k = position(&n.positions, i);
                    let again = (given_by_name.iter()).find(|(at, _)| position(at, j) == k);
                    pairs.extend(again.map(|(_, r)| (r, Some(&n.pat))));
                }
                // An implicit that the call writes and the pattern does not.
                for (at, r) in given_by_name {
                    let k = position(at, j);
                    if !named().any(|n| position(&n.positions, i) == k) {
                        pairs.push((r, None));
                    }
                }
            }
            (CallArg::Tuple(args, given), Pat::Tuple { parts, labels, .. })
                if args.len() == parts.len() || labels.rest() || given.rest() =>
            {
                for (k, part) in parts.iter().enumerate() {
                    let Some(r) = given.part_or_rest(args, labels.step(k)) else {
                        return false;
                    };
                    pairs.extend(still_to_pair(r, std::slice::from_ref(part)));
                }
                // A field that the call writes and the pattern does not.
                let beside = (args.iter().enumerate())
                    .filter(|(k, _)| labels.part(parts, given.step(*k)).is_none())
                    .filter(|(_, r)| !matches!(r, CallArg::Again(_)));
                pairs.extend(beside.map(|(_, r)| (r, None)));
            }
            _ => return false,
        }
    }
    true
