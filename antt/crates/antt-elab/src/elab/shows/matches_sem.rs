// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of matches: what the core tells of a match, in the text's names.

pub(crate) mod forms;
pub(crate) mod given;
mod local;
mod owned;
pub(crate) mod scan;
mod text;
use crate::ast::{ImplicitBinder, TmRef};
use crate::elab::shows::error::ElabError;
use crate::elab::shows::kcx::*;
use crate::elab::shows::{Cx, Elab, TypeTold};
use crate::hash::Set;
use crate::span::Span;
use crate::token::TokIx;
use antt_matches::sem::{MayWrite, Types};
use antt_matches::text::Call;
use antt_matches::why::{Failed, Undesigned, Why};
use antt_terms::syntax::{ConRef, Ix, LevelId, MetaId, Name, SortRef, Tm as K, TmId};
use std::rc::Rc;

/// A binder that the match made: its level.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MVar(pub(crate) Lvl);

/// The types of what `antt_matches` tells.
pub struct Kernel;

impl Types for Kernel {
    type V = Val;
    /// a cofibration, as a value
    type Cof = Val;
    type Sort = SortRef;
    type Con = ConRef;
    type Record = antt_terms::syntax::RecordId;
    /// a field's label
    type Field = Name;
    /// `None`: something open that is no term's metavariable (a level's, say)
    type Meta = Option<MetaId>;
    type At = Span;
    type Clo = Val;
    type Lv = LevelId;
    type Tm = ();
    type Var = MVar;
    /// (a limit unwinds)
    type Limit = std::convert::Infallible;
    type Kernel = Box<ElabError>;
}

type T = Kernel;

/// The match of which something is told.
pub(crate) struct Judge<'e, 'a, 'g, 'v> {
    el: &'e mut Elab<'a>,
    st: &'e mut Reader<'g, 'v>,
    /// the match's own binders
    made: Vec<Lvl>,
    of: Rc<Match>,
    /// the tokens of the names that left-hand sides bind (`PatVar(n)` is the n-th)
    names: Rc<Vec<Vec<TokIx>>>,
    /// of a local `elim`: its cases
    local: Option<Rc<local::Cases>>,
    /// the functions that are compiled together, in the block's order; none where a call is served, or for a local `elim`
    members: Vec<Member<'a>>,
    /// where a call is served: the function that is called
    callee: Option<TokIx>,
    /// Γ, where functions are being compiled
    gamma: Option<Cx>,
    /// the missing cases, each as the clause to write; and the variables of the next at which an absurd split was admitted
    missing: Vec<crate::matter::matches::Missing>,
    empty: Vec<MVar>,
    /// under a written motive, the constructor whose cases are being gone through
    cases_of: Option<ConRef>,
    calls_as_told: Option<given::Hypotheses>,
    /// [`AsTold::in_a_copy`]
    in_a_copy: Option<ElabError>,
}

/// A function that is being compiled, with its text.
struct Member<'a> {
    of: Rc<Match>,
    /// the arena that its bodies point into
    ast: &'a crate::ast::Ast,
    clauses: &'a [crate::scope::Clause],
    /// for each clause, the tokens of the names that it binds
    names: Rc<Vec<Vec<TokIx>>>,
    /// the `ClauseId` of its first clause
    first_clause: u32,
}

pub(crate) struct Match {
    /// the function's name
    name: TokIx,
    /// Γ's length
    gamma: Lvl,
    /// its declared type
    ty: Val,
    /// every call of the function, by its `CallId`: as the crate's text, and the node of the whole application
    calls: Vec<(Call<T>, TmRef)>,
    /// for each of them, and each column: the node of the argument as the call writes it; none where it leaves the column out
    written: Vec<Vec<Option<TmRef>>>,
    /// the position among the signature's binders of each column (3.8)
    columns: Vec<usize>,
    skeleton: Vec<Option<ImplicitBinder>>,
}

impl<'e, 'a, 'g, 'v> Judge<'e, 'a, 'g, 'v> {
    fn new(el: &'e mut Elab<'a>, st: &'e mut Reader<'g, 'v>, of: Rc<Match>) -> Self {
        Judge {
            el,
            st,
            made: Vec::new(),
            of,
            names: Rc::default(),
            local: None,
            members: Vec::new(),
            callee: None,
            gamma: None,
            missing: Vec::new(),
            empty: Vec::new(),
            cases_of: None,
            calls_as_told: None,
            in_a_copy: None,
        }
    }

    /// The values of `cx` with these put for its variables.
    fn under<const N: usize>(&mut self, cx: &Cx, puts: &[(MVar, Val)], all: [Val; N]) -> [Val; N] {
        let (mut these, mut reach) = (antt_values::Puts::default(), Default::default());
        for &(MVar(x), to) in puts {
            let x = cx.k.value(self.st, cx.lvl().0 - 1 - x.0);
            these.add(self.st.m, x, to);
        }
        all.map(|v| self.st.m.put(v, &mut these, &mut reach))
    }

    fn may_write(&mut self, record: antt_terms::syntax::RecordId, k: usize) -> MayWrite {
        if self.el.field_is_hidden(record, k) {
            MayWrite::Nothing
        } else if (self.el.binders_of_a_field(record, k).iter()).all(Option::is_none) {
            MayWrite::APattern
        } else {
            MayWrite::ABlank
        }
    }
}

/// A name of a leaf that is defined, or a projection of it, with its value.
struct Whole {
    name: Lvl,
    /// a term of the leaf's context
    written: TmId,
    value: Val,
    /// the value, as a term over the levels below the name
    term: TmId,
}

impl<'e, 'a, 'g, 'v> Judge<'e, 'a, 'g, 'v> {
    fn names_are_written_through(
        &mut self,
        cx: &Cx,
        opened: &[(Lvl, Val, [TmId; 2])],
        named_here: &[Lvl],
        copy_of: Option<Span>,
    ) {
        let wholes = self.parts_are_written_through(cx, opened, named_here);
        let (records, wholes): (Vec<_>, _) =
            (wholes.into_iter()).partition(|whole| self.fields_of(whole.value).is_some());
        self.records_are_written_by_name(cx, opened, named_here, records);
        cx.the_match_defines(copy_of, opened.iter().map(|it| (it.0, it.2)));
        if copy_of.is_some() {
            self.wholes_are_written_by_name(cx, opened, named_here, wholes);
        }
    }

    /// For display alone (20.7a, 2): in a copy, a constructor's value that holds a binder which no text can write is shown by the name that is defined as it, `t` for `t ≔ node x y`, or by the
    /// projection that has this value, `p.0` for `p ≔ (suc x, y)`. The arguments are [`Self::parts_are_written_through`]'s, and `wholes` is what it found.
    fn wholes_are_written_by_name(
        &self,
        cx: &Cx,
        defined: &[(Lvl, Val, [TmId; 2])],
        named: &[Lvl],
        wholes: Vec<Whole>,
    ) {
        let ts = self.el.terms();
        let cannot_be_written =
            |l: Lvl| !named.contains(&l) && self.made.contains(&l) && !cx.is_shown_as_a_part(l);
        let mut through = Vec::new();
        for whole in wholes {
            let mut wanted = false;
            crate::elab::shows::derived::free_levels(ts, whole.term, whole.name.0, &mut |l| {
                wanted |= cannot_be_written(Lvl(l));
            });
            if wanted {
                let told = match self.has_one_type(whole.value) {
                    true => TypeTold::ByTheValue,
                    false => TypeTold::ByThePlace,
                };
                cx.is_written_for_its_value((whole.name, whole.written), whole.value, told);
                through.push(whole.name);
            }
        }
        for &(name, _, [_, definition]) in defined {
            if through.contains(&name) {
                cx.defines(ts, name, definition);
            }
        }
    }

    /// For display alone (20.7a, 2): no text can write the value of a record of which it may not name every field. So each of `records` is shown by its name, or its projection, where the place
    /// has its type. A value with no variable in it is left as it is, since a print finds a value by the variables that it holds. The arguments are [`Self::wholes_are_written_by_name`]'s.
    fn records_are_written_by_name(
        &self,
        cx: &Cx,
        defined: &[(Lvl, Val, [TmId; 2])],
        named: &[Lvl],
        mut records: Vec<Whole>,
    ) {
        let ts = self.el.terms();
        records.retain(|record| !antt_text::print::free_indices(ts, record.term).0.is_empty());
        for record in &records {
            let (K::Rec(fields), Some(values)) =
                (ts.get(record.term), self.fields_of(record.value))
            else {
                continue;
            };
            let private = (0..fields.len()).filter_map(|k| {
                let (label, term) = ts.field(fields, k);
                let K::Var(Ix(i)) = ts.get(term) else {
                    return None;
                };
                let l = Lvl(record.name.0 - 1 - i);
                (!named.contains(&l) && self.made.contains(&l) && !cx.is_shown_as_a_part(l))
                    .then(|| (l, values[k], ts.add(K::Proj(record.written, label))))
            });
            cx.holds_in_private((record.name, record.written), record.value, private);
        }
        for &(name, _, [_, definition]) in defined {
            if records.iter().any(|record| record.name == name) {
                cx.defines(ts, name, definition);
            }
        }
    }

    /// Of `record`, a value of the type `ty`: the type of each field, none where the text may not name the field. `None` if `ty` computes to no record type.
    fn fields_by_the_type(&mut self, (record, ty): (Val, Val)) -> Option<Vec<Option<Val>>> {
        let fields = self.fields_of(record)?;
        let (mut tele, declared) = match view(self.st, ty) {
            View::RecTy(tele) | View::Labeled(tele) => (tele, None),
            View::Record { id, app } => (Tele::of(app.whole), Some(id)),
            _ => return None,
        };
        (fields.into_iter().enumerate())
            .map(|(k, field)| {
                let ty = tele.next_type(self.st)?;
                tele = tele.advance(field);
                let hidden = |id| self.el.seen.field_is_hidden(id, k);
                Some((!declared.is_some_and(hidden)).then_some(ty))
            })
            .collect()
    }

    /// Of a record's value, as it stands.
    fn fields_of(&self, v: Val) -> Option<Vec<Val>> {
        match self.st.m.view(self.st.peek(v)) {
            Form::Rec(_, fields) => Some(fields.to_vec()),
            _ => None,
        }
    }

    /// Whether a constructor's value tells its type's parameters: a path constructor states them, and another's fields may fix them.
    fn has_one_type(&self, value: Val) -> bool {
        let (st, whole) = (&*self.st, self.st.peek(value));
        let is_one = |v| matches!(st.m.view(v), Form::Con(..));
        if !is_one(whole) {
            return true;
        }
        let parts = |c| match st.m.view(c) {
            Form::Con(con, run) => (
                st.con(con),
                Vec::from_iter(run.iter().map(|it| st.peek(it))),
            ),
            _ => unreachable!("a constructor's value"),
        };
        // the constructors' values within it, the outer first
        let (mut within, mut next) = (vec![whole], 0);
        let mut met: Set<_> = within.iter().copied().collect();
        while let Some(&c) = within.get(next) {
            within.extend((parts(c).1.into_iter()).filter(|&it| is_one(it) && met.insert(it)));
            next += 1;
