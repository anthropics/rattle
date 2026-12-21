// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names that the text gives to what a refusal speaks of, and where each stands in the text's patterns.
//!
//! The crate names a binder after a hint: the signature's binder, a constructor's declared field, the pattern of some clause that was alive at a split, or nothing. A refusal is read by
//! whoever wrote the clauses, and mends them by it. So, before anything is printed, each live variable that stands at a pattern place (11.1) takes the name that the text writes at that place:
//! first the clause in which the refusal lies, then the function's other clauses, in the text's order. What no clause names keeps the crate's name, and its [`m::Stands`] says so, and says which
//! argument it is, or of which argument it is a part. The cases of an `elim` expression are read as clauses are ([`Row`]). No verdict reads anything here.

use super::super::Member;
use super::*;
use crate::ast::{self, ArgPat, PatHead, TmRef};
use crate::elab::shows::{WrittenAs, kept_from_an_unwritable_binder};
use crate::scope::{self, ClauseLhs};
use crate::token::TokIx;
use antt_matches::text::Body;
use antt_terms::syntax::{Ix, Tm};

/// What a clause writes at a pattern place.
enum Writes {
    /// a name, at the place itself
    Name(TokIx),
    /// A name at a place above it: the clause has a variable where the match has taken a value apart, as an opening in the equations does with a variable at a record type (8.2).
    NameAbove(TokIx),
    /// a blank, `_`, at the place itself
    Blank(TokIx),
    /// another constructor on the way, or no pattern at all
    Nothing,
}

/// Why a clause writes no pattern at a place.
enum NoPattern {
    /// it has a name at a place above it
    NameAbove(TokIx),
    /// it leaves the place open: a blank above it, an implicit argument or field that it does not write, or a left-hand side with no patterns
    LeftOpen,
    /// another constructor, or another form of pattern, stands on the way
    Another,
}

/// A row of the text's patterns: a clause of a function, or a case of an `elim` expression.
#[derive(Clone, Copy)]
enum Row<'p, 'a> {
    Clause(&'p Member<'a>, &'p scope::Clause),
    /// Its pattern `c p̄`; its body and the body's span, and its own span. `column`: the column at which the pattern stands, that of what the `elim` matches on; none under a written motive, where the case is a match
    /// of its own and its columns are c's fields and dimensions (12.1).
    Case {
        pattern: &'p ast::Pat,
        column: Option<usize>,
        body: (TmRef, Span),
        whole: Span,
    },
}

impl Row<'_, '_> {
    /// the whole clause, or the whole case
    fn span(&self) -> Span {
        match self {
            Row::Clause(_, clause) => clause.span,
            Row::Case { whole, .. } => *whole,
        }
    }

    fn body(&self) -> Span {
        match self {
            Row::Clause(member, clause) => member.ast.span(clause.body),
            Row::Case { body, .. } => body.1,
        }
    }
}

/// Where the variables of a refusal stand, and the refusal's context with the text's names in it.
pub(super) struct Named {
    pub(super) here: Cx,
    pub(super) stands: Vec<(MVar, m::Stands)>,
    /// An entry's old binder, with the binder by which the entry was bound again: two that stand at one place. A name of the text can be given to one binder only (`Cx::alias`): the later has it, and the
    /// earlier is shown as the later.
    pub(super) bound_again: Vec<(MVar, MVar)>,
    /// The variables at whose places the clause, or the case, in which the refusal lies writes a tuple or a record's pattern of names and blanks. The match has not taken
    /// such a variable apart where the refusal is made, and the text has no name for it ([`Reads::with_the_texts_tuples`]).
    pub(super) tuples: Vec<reads::WrittenApart>,
    /// The whole arguments of a function by clauses, still variables where the refusal is made, that some clause MATCHES: it writes a constructor's pattern there. Each with its number, from 1. The
    /// text has no place to name such a one ([`Reads::closed_by_its_reason`]).
    pub(super) matched: Vec<(MVar, u32)>,
    /// The components of the variables that the match has opened and the text writes whole ([`Judge::with_what_was_opened`]).
    pub(super) opened: Vec<Opened>,
    /// The names that the clause, or the case, in which the refusal lies writes where an index equation has decided the value, each with its slot ([`Judge::with_what_was_decided`]).
    pub(super) decided: Vec<(TokIx, Slot)>,
}

/// A live component for which the text has no name: the whole's name, the component's place, and how many of that place's steps lead to the whole.
pub(super) type Opened = (Whole, PatPlace<K>, usize);

/// An opened variable, as a refusal names it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Whole {
    pub(super) name: Name,
    id: ast::BinderId,
    /// False: it is an implicit argument that no clause binds. It goes by the signature's name, as if the clause bound it so, which the refusal advises.
    pub(super) bound: bool,
}

impl<'a, 'g, 'v> Judge<'_, 'a, 'g, 'v> {
    /// The function in whose clauses `at` lies, or at whose name, by its position among those that are compiled together. None in a judge that compiles no function, and for a span that lies in
    /// neither.
    pub(super) fn member_at(&self, at: Span) -> Option<usize> {
        let within = |outer: Span| outer.start <= at.start && at.end <= outer.end;
        // (a refusal of the function as a whole is told at its name)
        (self.members.iter()).position(|m| {
            within(self.el.toks.span(m.of.name)) || m.clauses.iter().any(|c| within(c.span))
        })
    }

    /// The rows of the match of which a refusal is told: the clauses of the function `member`; in a judge for an `elim` expression, its cases, whose patterns stand at the last of the label's
    /// `columns` columns (12.2: the implicit binders that the form opens come before what it matches on). Empty in a judge that has neither.
    fn rows(&self, member: Option<usize>, columns: usize) -> Vec<Row<'_, 'a>> {
        if let Some(member) = member.and_then(|i| self.members.get(i)) {
            return (member.clauses.iter())
                .map(|c| Row::Clause(member, c))
                .collect();
        }
        let (Some(cases), Some(column)) = (self.local.as_deref(), columns.checked_sub(1)) else {
            return Vec::new();
        };
        (cases.written())
            .map(|(pattern, body, whole)| Row::Case {
                pattern,
                column: (!cases.with_a_motive).then_some(column),
                body: (body, self.el.span(body)),
                whole,
            })
            .collect()
    }

    /// `here`, a refusal's context, with each of `places` under the name that the text gives it, in the clauses of the function `member` or in the cases of the `elim` expression; and where each
    /// stands. `its_own_names`: the refusal's terms are read in the clause in which `at` lies, where another clause's names mean nothing.
    pub(super) fn as_the_text_names_them(
        &self,
        mut here: Cx,
        places: &[(MVar, PatPlace<K>)],
        member: Option<usize>,
        label: &Label<K>,
        at: Span,
        its_own_names: bool,
    ) -> Named {
        let rows = self.rows(member, label.columns.len());
        if rows.is_empty() {
            return Named {
                here,
                stands: Vec::new(),
                bound_again: Vec::new(),
                tuples: Vec::new(),
                matched: Vec::new(),
                opened: Vec::new(),
                decided: Vec::new(),
            };
        }
        // the clause, or the case, in which the refusal lies comes first
        let in_hand = |row: &Row<'_, '_>| row.span().start <= at.start && at.end <= row.span().end;
        let first = rows.iter().position(in_hand);
        // (under a written motive the label's columns are those of the one case: another case's patterns say nothing of them)
        let alone =
            matches!(rows[0], Row::Case { column: None, .. }) || (its_own_names && first.is_some());
        let others = (0..rows.len()).filter(|k| !alone && Some(*k) != first);
        let clauses = first.into_iter().chain(others);
        let decided: Vec<(TokIx, Slot)> = (first.into_iter())
            .flat_map(|k| decided_in(label).into_iter().map(move |at| (k, at)))
            .filter_map(|(k, (slot, place))| match self.writes_at(rows[k], &place) {
                Writes::Name(tok) if self.el.binder_id(tok).nameable() => Some((tok, slot)),
                _ => None,
            })
            .collect();
        let mut names: Vec<Option<TokIx>> = vec![None; places.len()];
        let mut above: Vec<Option<TokIx>> = vec![None; places.len()];
        // where the clause in which the refusal lies writes `_`
        let mut blanks: Vec<Option<TokIx>> = vec![None; places.len()];
        for clause in clauses {
            for (k, (_, place)) in places.iter().enumerate() {
                if names[k].is_some() {
                    continue;
                }
                match self.writes_at(rows[clause], place) {
                    // (a name that a host generated is no name to write the variable by: `Cx::alias`)
                    Writes::Name(tok) if !self.el.binder_id(tok).nameable() => {}
                    // (One spelling names one PLACE: a later clause's `n` is not put beside another place's `n`. Two binders can stand at one place, an entry's old binder and the one that it was
                    // bound again by: they are one entry, and go by one name.)
                    Writes::Name(tok) => {
                        let alike = |t: TokIx| self.el.text(t) == self.el.text(tok);
                        let taken = (names.iter().zip(places)).any(|(t, (_, other))| {
                            t.is_some_and(alike) && !same_place(other, place)
                        }) || decided.iter().any(|(t, _)| *t != tok && alike(*t));
                        if !taken {
                            names[k] = Some(tok);
                        }
                    }
                    Writes::NameAbove(tok) => above[k] = above[k].or(Some(tok)),
                    Writes::Blank(tok) if first == Some(clause) => {
                        blanks[k] = Some(tok);
                    }
                    Writes::Blank(_) | Writes::Nothing => {}
                }
            }
        }
        // (where no clause writes anything for an implicit argument that the match has opened: the signature's name for it, unless that spelling means something here, which to bind it so would hide)
        let passed_over: Vec<Option<&str>> = (places.iter().enumerate())
            .map(|(k, (_, place))| {
                let (Row::Clause(member, _), None, None) = (rows[0], names[k], above[k]) else {
                    return None;
                };
                let binder = *member.of.columns.get(place.column)?;
                let name = &*member.of.skeleton.get(binder)?.as_ref()?.name;
                let left_out = |row: &Row<'_, 'a>| {
                    matches!(
                        self.pattern_at(*row, &up_to(place, 0)),
                        Err(NoPattern::LeftOpen)
                    )
                };
                let projections = !place.path.is_empty()
                    && (place.path.iter()).all(|step| matches!(step, PatStep::Tuple(..)));
                let means_something = || {
                    let (el, ts) = (&*self.el, self.el.terms());
                    (names.iter().chain(&above).flatten()).any(|t| el.text(*t) == name)
                        || (here.writable_in(ts).iter().flatten())
                            .any(|(x, _)| *ts.name_str(*x) == *name)
                        || kept_from_an_unwritable_binder(el.seen, &el.brought_here(), name)
                };
                (projections && rows.iter().all(left_out) && !means_something()).then_some(name)
            })
            .collect();
        let mut stands = Vec::with_capacity(places.len());
        let mut bound_again = Vec::new();
        for (k, (x, place)) in places.iter().enumerate() {
            let later = (places.iter())
                .filter(|(y, other)| {
                    y.0.0 > x.0.0 && y.0.0 < here.lvl().0 && same_place(other, place)
                })
                .map(|(y, _)| *y)
                .max_by_key(|y| y.0.0);
            match later {
                Some(later) => bound_again.push((*x, later)),
                // (A binder that no clause names, and that the clause in hand writes as `_`, is tied to that `_`: then a refusal that shows it says where the text binds it, and to write a name
                // there: `Cx::blank_that_binds`.)
                None => {
                    if let Some(tok) = names[k].or(blanks[k]).filter(|_| x.0.0 < here.lvl().0) {
                        here = here.alias(x.0, self.el.name(tok), self.el.binder_id(tok));
                    }
                }
            }
            // ("argument 2": of a FUNCTION's clauses alone. The columns of an `elim` expression are no arguments of anything that the text declares: what it matches on, or, under a written
            // motive, the fields of a case's constructor.)
            if !matches!(rows[0], Row::Clause(..)) {
                continue;
            }
            stands.push((
                *x,
                m::Stands {
                    argument: place.column as u32 + 1,
                    whole: place.path.is_empty(),
                    named_in_the_text: names[k].is_some(),
                    part_of: above[k]
                        .filter(|_| names[k].is_none())
                        .map(|tok| self.el.named_at(tok))
                        .or_else(|| Some(self.el.named_bare(passed_over[k]?, None))),
                },
            ));
        }
        let names_alone = |parts: &[ast::Pat]| {
            (parts.iter())
                .map(|p| match p {
                    ast::Pat::Var(x) => Some(Some(*x)),
                    ast::Pat::Anon(_) => Some(None),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
        };
        let tuples = (first.into_iter())
            .flat_map(|k| places.iter().map(move |(x, place)| (k, *x, place)))
            .filter(|(_, x, _)| x.0.0 < here.lvl().0 && !bound_again.iter().any(|it| it.0 == *x))
            .filter_map(|(k, x, place)| match self.pattern_at(rows[k], place) {
                Ok(ast::Pat::Tuple(parts)) => Some((x, names_alone(parts)?, None)),
                Ok(ast::Pat::Record(_, labels, parts)) => {
                    let labels = labels.iter().map(|t| self.el.name(*t)).collect();
                    Some((x, names_alone(parts)?, Some(labels)))
                }
                _ => None,
            })
            .collect();
        // (not where the one clause that gives names writes `_`: there a name can be written)
        let matched = (places.iter().zip(&blanks))
            .filter_map(|(place, blank)| (!alone || blank.is_none()).then_some(place))
            .filter(|(x, place)| x.0.0 < here.lvl().0 && place.path.is_empty())
            .filter(|(_, place)| {
                rows.iter().any(|row| {
                    matches!(row, Row::Clause(..))
                        && matches!(self.pattern_at(*row, place), Ok(ast::Pat::Con { .. }))
                })
            })
            .map(|(x, place)| (*x, place.column as u32 + 1))
            .collect();
        // (one spelling names one place, as above; and what lies between the whole and the component is projections alone)
        let taken =
            |tok: TokIx| (names.iter().flatten()).any(|t| self.el.text(*t) == self.el.text(tok));
        let opened = (places.iter().enumerate())
            .filter(|(k, (x, _))| {
                names[*k].is_none() && !bound_again.iter().any(|(old, _)| old == x)
            })
            .filter_map(|(k, (_, place))| {
                if let Some(name) = passed_over[k] {
                    let whole = Whole {
                        name: self.el.terms().name(name),
                        // (no text is read here: the id only says that the name can be written)
                        id: ast::BinderId::at(at),
                        bound: false,
                    };
                    return Some((whole, place.clone(), 0));
                }
                let whole =
                    above[k].filter(|tok| !taken(*tok) && self.el.binder_id(*tok).nameable())?;
                let steps = (0..place.path.len()).find(|steps| {
                    let there = up_to(place, *steps);
                    (rows.iter()).any(
                        |row| matches!(self.writes_at(*row, &there), Writes::Name(t) if t == whole),
                    )
                })?;
                (place.path[steps..]
                    .iter()
                    .all(|step| matches!(step, PatStep::Tuple(..))))
                .then(|| {
                    let whole = Whole {
                        name: self.el.name(whole),
                        id: self.el.binder_id(whole),
                        bound: true,
                    };
                    (whole, place.clone(), steps)
                })
            })
            .collect();
        Named {
            here,
            stands,
            bound_again,
            tuples,
            matched,
            opened,
            decided,
        }
    }

    /// `here`, with each name of `decided` ([`Named::decided`]) defined as what its slot holds, as at a leaf (20.7a, 2): so no other variable is shown by it. A name that `here`
    /// binds already, such as the whole of what was opened, is left alone, and so is a dimension's.
    pub(super) fn with_what_was_decided(
        &mut self,
        mut here: Cx,
        label: &Label<K>,
        decided: &[(TokIx, Slot)],
    ) -> Cx {
        for (tok, slot) in decided {
            let id = self.el.binder_id(*tok);
            let bound = (here.writable_in(self.el.terms()).iter().flatten()).any(|(_, y)| *y == id);
            if let (false, (value, Some(ty))) = (bound, label.row(*slot).held.as_held()) {
                here = here.define(self.st, self.el.name(*tok), id, ty, value);
            }
        }
        here
    }

    /// `here`, with each variable that the match has opened defined under the text's name as what its slot now holds, as at a leaf (20.7a, 2); and with the notes by which a refusal shows that value
    /// as `a`, and a component as `a.left`: the text can write neither `left` nor the record of the components. `Cx` reads only so many notes, the newest first: so the wholes are noted last,
    /// and a record's first fields, at which its equations are taken first, after its later ones.
    pub(super) fn with_what_was_opened(
        &mut self,
        here: Cx,
        label: &Label<K>,
        opened: &[Opened],
    ) -> Cx {
        if opened.is_empty() {
            return here;
        }
        let (mut here, ts) = (here.at_a_leaf(), self.el.terms());
        let mut wholes: Vec<(Whole, Lvl, Val)> = Vec::new();
        for (name, place, steps) in opened {
            if !wholes.iter().any(|(defined, ..)| defined == name)
                && let Some(slot) = slot_at(label, &up_to(place, *steps))
                && let (value, Some(ty)) = label.row(slot).held.as_held()
            {
                wholes.push((*name, here.lvl(), value));
                here = here.define(self.st, name.name, name.id, ty, value);
            }
        }
        let mut noted: crate::hash::Set<Vec<usize>> = Default::default();
        for (name, place, steps) in opened.iter().rev() {
            let Some(&(_, level, mut value)) = wholes.iter().find(|(defined, ..)| defined == name)
            else {
                continue;
            };
            let mut written = ts.add(Tm::Var(Ix(here.lvl().0 - 1 - level.0)));
            let mut way = vec![level.0 as usize];
            for step in &place.path[*steps..] {
                let forced = self.st.force(value).v;
                let (PatStep::Tuple(k, _), antt_values::View::Rec(labels, fields)) =
                    (step, self.st.m.view(forced))
                else {
                    break;
                };
                if *k >= fields.len() {
                    break;
                }
                let label = self.st.name(self.st.m.terms.labels(labels)[*k]);
                (value, written) = (fields.get(*k), ts.add(Tm::Proj(written, label)));
                way.push(*k);
                if noted.insert(way.clone()) {
                    here.the_text_writes(value, WrittenAs::Term(written, here.lvl()), None);
                }
            }
        }
        for (_, level, value) in wholes {
            here.the_text_writes(value, WrittenAs::Name(level), None);
        }
        here
    }

    /// Whether the clause, or the case, in which `at` lies writes a name at `place`.
    pub(super) fn names_the_place(
        &self,
        member: Option<usize>,
        columns: usize,
        at: Span,
        place: &PatPlace<K>,
    ) -> bool {
        let rows = self.rows(member, columns);
        let in_hand = |row: &&Row<'_, '_>| row.span().start <= at.start && at.end <= row.span().end;
        rows.iter().find(in_hand).is_some_and(|row| {
            matches!(self.writes_at(*row, place), Writes::Name(x) if self.el.binder_id(x).nameable())
        })
    }

    /// [`Self::rows`], but under a written motive only the cases of the constructor whose fields the columns are.
    fn rows_of_these_columns(&self, member: Option<usize>, columns: usize) -> Vec<Row<'_, 'a>> {
        let (mut rows, data) = (self.rows(member, columns), self.el.seen.directory());
        rows.retain(|row| match row {
            Row::Case {
                pattern:
                    ast::Pat::Con {
                        con: PatHead::Con(candidates) | PatHead::As(_, candidates),
                        ..
                    },
                column: None,
                ..
            } => (candidates.iter()).any(|g| data.con_ref(*g) == self.cases_of),
            _ => true,
