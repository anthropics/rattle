


























                                (seen.get(k).copied().flatten()).map(|ty| (Some(ty), None))
                                name: part.name,
                                term: ts.field(terms, k).1,
                                value: field,
                                written: ts.add(K::Proj(written, label)),
                            (_, Some(seen)) => {
                            (of_the_field, ts.get(part.term))
                            (Some(types), _) => types[k].map(|ty| (None, Some(ty))),
                            ..
                            _ => named().then_some((None, None)),
                            let component = Whole {
                            todo.push((component, ty, typed));
                            what: Undesigned::Proof,
                            }
                            };
                        // (Where looking does not show the type, a component is written only if its label is a tuple's number, which is never private.)
                        _,
                        _,
                        arguments: 0,
                        at,
                        cx.is_written_as_a_part((level, value), written);
                        head,
                        if let (Some((ty, typed)), K::Rec(terms)) =
                        label,
                        let label = self.st.name(self.st.m.terms.labels(labels)[k]);
                        let named = || ts.name_str(label).parse::<u32>().is_ok();
                        let of_the_field = match (&computed, &seen) {
                        operator: false,
                        places: Vec::new(),
                        return refusal;
                        shut |= of_the_field.is_none();
                        Why::NotDesigned {
                        written_as: m::Form::Clauses,
                        {
                        }
                        },
                        };
                    ) = failed.into_parts()
                    ..of(d.name, d.ty, table.columns)
                    .clauses
                    .flat_map(|c| c.calls.iter().cloned());
                    .iter()
                    .then(|| (l, values[k], ts.add(K::Proj(record.written, label))))
                    ast: d.ast,
                    calls: calls.zip(table.calls.iter().copied()).collect(),
                    clauses: d.clauses,
                    else {
                    false => TypeTold::ByThePlace,
                    first_clause: table.first_clause,
                    for (k, field) in fields.iter().enumerate() {
                    if let Some(level) = untold(self, value) {
                    its_type(name).filter(|_| self.el.a_hole_in_the_group),
                    itself,
                    let (
                    let computed = typed.and_then(|ty| self.fields_by_the_type((value, ty)));
                    let head = Some(el.named_bare(el.text(declared[0].name), None));
                    let label = m::Skeleton {
                    let mut shut = false;
                    let of = Box::new(m::Of {
                    let seen = ty.and_then(|ty| self.el.fields_that_can_be_named(ty));
                    name,
                    names: names.clone(),
                    of: Rc::new(of),
                    return ElabError::of(at, Finding::MatchProofAmongTheArguments { of });
                    return None;
                    skeleton: d.skeleton.to_vec(),
                    Some(ty),
                    term,
                    true => TypeTold::ByTheValue,
                    use crate::matter::{matches as m, not_yet_supported::Finding};
                    value,
                    wholes.extend(shut.then_some(part));
                    written,
                    written: table.written,
                    }
                    }
                    });
                    };
                    };
                (
                (!named.contains(&l) && self.made.contains(&l) && !cx.is_shown_as_a_part(l))
                (of.st.var_lvl(value)).filter(|l| !told.contains(l) && of.made.contains(l))?;
                (ts.get(record.term), self.fields_of(record.value))
                )
                .is_some_and(|data| data.fields_fix_the_type(self.el.terms(), con, known))
                // (patterns that are written for proofs cannot be laid on the arguments)
                _ => fields[k].stuck(),
                _ => {
                ast: d.ast,
                at: d.at,
                clauses: d.clauses,
                continue;
                cx.defines(ts, name, definition);
                cx.defines(ts, name, definition);
                cx.is_written_by_the_name(ts, (level, value), name);
                cx.is_written_for_its_value((whole.name, whole.written), whole.value, told);
                Err(refusal) => {
                Form::Con(..) => typed.contains(&fields[k]),
                Form::Con(..) | Form::PathCon(..) => wholes.push(part),
                Form::PathCon(..) => true,
                Form::Rec(labels, fields) => {
                let (label, term) = ts.field(fields, k);
                let calls = function
                let hidden = |id| self.el.seen.field_is_hidden(id, k);
                let itself = Whole {
                let K::Var(Ix(i)) = ts.get(term) else {
                let l = Lvl(record.name.0 - 1 - i);
                let of = Match {
                let told = match self.has_one_type(whole.value) {
                let ty = tele.next_type(self.st)?;
                let written = whole(name);
                members.push(Member {
                name: d.name,
                Ok(texts) => texts,
                proofs,
                skeleton: d.skeleton,
                Some((!declared.is_some_and(hidden)).then_some(ty))
                st.con(con),
                tele = tele.advance(field);
                through.push(whole.name);
                ty: d.ty,
                typed.insert(c);
                Vec::from_iter(declared.iter().map(|d| proofs_of(cx, st, d.skeleton, d.ty)));
                Vec::from_iter(run.iter().map(|it| st.peek(it))),
                wanted |= cannot_be_written(Lvl(l));
                }
                }
                }
                });
                };
                };
                };
                };
            (wholes.into_iter()).partition(|whole| self.fields_of(whole.value).is_some());
            ),
            .collect()
            .collect();
            .filter(|(_, value, _)| is_built(*value))
            .map(|&(name, value, [ty, term])| {
            .map(|(k, field)| {
            _ => None,
            _ => return None,
            _ => unreachable!("a constructor's value"),
            break;
            break;
            callee: None,
            calls: Vec::new(),
            calls_as_told: None,
            cases_of: None,
            columns,
            crate::elab::shows::derived::free_levels(ts, whole.term, whole.name.0, &mut |l| {
            cx.holds_in_private((record.name, record.written), record.value, private);
            el,
            else {
            empty: Vec::new(),
            for (d, (function, table)) in declared.iter().zip(texts) {
            Form::Con(con, run) => (
            Form::Rec(_, fields) => Some(fields.to_vec()),
            gamma: cx.lvl(),
            gamma: None,
            if (self.el.data_read(con.data))
            if let Some(level) = untold(self, value) {
            if records.iter().any(|record| record.name == name) {
            if through.contains(&name) {
            if wanted {
            in_a_copy: None,
            let (con, fields) = parts(c);
            let (K::Rec(fields), Some(values)) =
            let (value, written) = (part.value, part.written);
            let known = |k: usize| match st.m.view(fields[k]) {
            let level =
            let mut wanted = false;
            let private = (0..fields.len()).filter_map(|k| {
            let proofs =
            let texts = match text::block(el, cx, st, &Vec::from_iter(written)) {
            let written = (declared.iter().zip(&proofs)).map(|(d, proofs)| text::Written {
            let x = cx.k.value(self.st, cx.lvl().0 - 1 - x.0);
            local: None,
            made: Vec::new(),
            match self.st.m.view(self.st.peek(value)) {
            MayWrite::ABlank
            MayWrite::APattern
            MayWrite::Nothing
            members: Vec::new(),
            missing: Vec::new(),
            name,
            names: Rc::default(),
            next += 1;
            of,
            return true;
            self.wholes_are_written_by_name(cx, opened, named_here, wholes);
            skeleton: Vec::new(),
            Some(level)
            st,
            these.add(self.st.m, x, to);
            told.push(level);
            ty,
            View::Record { id, app } => (Tele::of(app.whole), Some(id)),
            View::RecTy(tele) | View::Labeled(tele) => (tele, None),
            within.extend((parts(c).1.into_iter()).filter(|&it| is_one(it) && met.insert(it)));
            written: Vec::new(),
            {
            |l: Lvl| !named.contains(&l) && self.made.contains(&l) && !cx.is_shown_as_a_part(l);
            }
            }
            }
            }
            }
            }
            }
            })
            })
            });
            });
            });
            };
            };
            };
        &mut self,
        &mut self,
        &self,
        &self,
        (fields.into_iter().enumerate())
        // a type that has one. And what stands under a face was admitted under it, and may be evaluated only where it is assumed: beneath `[ j = 0 ] → [ j = 1 ] →` stands the
        // Nothing is looked at beyond the first. A match that would bring a hypothesis `[φ]` in is refused whatever follows it (3.8; 21.2.52), and 3.8's rider comes to every binder of
        // system with no clause, which the kernel's evaluator takes for a broken invariant anywhere else.
        // the constructors' values within it, the outer first
        all.map(|v| self.st.m.put(v, &mut these, &mut reach))
        copy_of: Option<Span>,
        cx.the_match_defines(copy_of, opened.iter().map(|it| (it.0, it.2)));
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        defined: &[(Lvl, Val, [TmId; 2])],
        defined: &[(Lvl, Val, [TmId; 2])],
        defined: &[(Lvl, Val, [TmId; 2])],
        Err(node) => local = Some(Rc::new(local::cases_as_told(el, *node))),
        for &(MVar(x), to) in puts {
        for &(name, _, [_, definition]) in defined {
        for &(name, _, [_, definition]) in defined {
        for &(name, value, _) in defined {
        for c in within.into_iter().rev() {
        for record in &records {
        for whole in wholes {
        if !is_one(whole) {
        if copy_of.is_some() {
        if proof {
        if self.el.field_is_hidden(record, k) {
        Judge {
        judge.callee = all.get(callee as usize).map(|m| m.of.name);
        judge.empty = empty;
        judge.of = all.iter().find(caller).map_or(judge.of, |m| m.of.clone());
        let (mut tele, declared) = match view(self.st, ty) {
        let (mut these, mut reach) = (antt_values::Puts::default(), Default::default());
        let (mut within, mut next) = (vec![whole], 0);
        let (records, wholes): (Vec<_>, _) =
        let (st, whole) = (&*self.st, self.st.peek(value));
        let all = std::mem::take(&mut judge.members);
        let caller = |m: &&Member<'_>| m.clauses.iter().any(|c| c.span.covers(at));
        let cannot_be_written =
        let fields = self.fields_of(record)?;
        let form = |v| self.st.m.view(self.st.peek(v));
        let is_built = |v| matches!(form(v), Form::Rec(..) | Form::Con(..) | Form::PathCon(..));
        let is_one = |v| matches!(st.m.view(v), Form::Con(..));
        let its_type = |name: Lvl| Some(cx.k.lookup(self.st, cx.lvl().0 - 1 - name.0)?.ty);
        let mut met: Set<_> = within.iter().copied().collect();
        let mut through = Vec::new();
        let mut todo: Vec<(Whole, Option<TmId>, Option<Val>)> = (defined.iter())
        let mut told: Vec<Lvl> = named.to_vec();
        let mut typed: Set<_> = Set::default();
        let mut untold = |of: &Self, value: Val| {
        let mut wholes = Vec::new();
        let parts = |c| match st.m.view(c) {
        let proof = matches!(view(st, dom), View::PrfType(_));
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ts = self.el.terms();
        let value = under.k.value(st, 0);
        let View::Pi { name, dom, cod } = view(st, rest) else {
        let whole = |level: Lvl| ts.add(K::Var(Ix(cx.lvl().0 - 1 - level.0)));
        let wholes = self.parts_are_written_through(cx, opened, named_here);
        match self.st.m.view(self.st.peek(v)) {
        Match {
        mut records: Vec<Whole>,
        named: &[Lvl],
        named: &[Lvl],
        named: &[Lvl],
        named_here: &[Lvl],
        Ok(declared) => {
        opened: &[(Lvl, Val, [TmId; 2])],
        owned::a_missing_case(&mut judge, case);
        proofs.push(proof);
        records.retain(|record| !antt_text::print::free_indices(ts, record.term).0.is_empty());
        rest = st.inst(cod, value);
        self.records_are_written_by_name(cx, opened, named_here, records);
        typed.contains(&whole)
        under = under.bind_hidden(st, name, dom);
        while let Some(&c) = within.get(next) {
        while let Some((part, ty, typed)) = todo.pop() {
        wholes
        wholes: Vec<Whole>,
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
        } else if (self.el.binders_of_a_field(record, k).iter()).all(Option::is_none) {
        } else {
        };
        };
        };
        };
    (judge.calls_as_told, judge.in_a_copy) = (told.calls, told.in_a_copy);
    (judge.members, judge.local, judge.names) = (members, local, names);
    (own, named): (Vec<Lvl>, &[Lvl]),
    ) -> Vec<Whole> {
    ) {
    ) {
    ) {
    /// (a limit unwinds)
    /// [`AsTold::in_a_copy`]
    /// `None`: something open that is no term's metavariable (a level's, say)
    /// a cofibration, as a value
    /// a field's label
    /// a term of the leaf's context
    /// every call of the function, by its `CallId`: as the crate's text, and the node of the whole application
    /// for an `elim`: `Err`, with its node
    /// For display alone (20.7a, 2): in a copy, a constructor's value that holds a binder which no text can write is shown by the name that is defined as it, `t` for `t ≔ node x y`, or by the
    /// For display alone (20.7a, 2): no text can write the value of a record of which it may not name every field. So each of `records` is shown by its name, or its projection, where the place
    /// For display alone (20.7a, 2): where a name of the leaf is defined as a binder of the match's own with no name, that binder is shown by the name. And where one is defined as a record, since the match has opened its variable, a component that is a binder of the match's own with no
    /// for each clause, the tokens of the names that it binds
    /// for each of them, and each column: the node of the argument as the call writes it; none where it leaves the column out
    /// has its type. A value with no variable in it is left as it is, since a print finds a value by the variables that it holds. The arguments are [`Self::wholes_are_written_by_name`]'s.
    /// It hands back the names and projections whose value is a constructor's, or a record of which the text may not name every field.
    /// its declared type
    /// name is shown as the projection, `p.1`. `defined`: those names' levels and values, and their types and values as terms. `named`: the binders that have a name here. Whether a field is private is read. Which record type a value is of is computed only where the text has a hole, so that no step of a finished text moves.
    /// Of `record`, a value of the type `ty`: the type of each field, none where the text may not name the field. `None` if `ty` computes to no record type.
    /// of a local `elim`: its cases
    /// Of a record's value, as it stands.
    /// projection that has this value, `p.0` for `p ≔ (suc x, y)`. The arguments are [`Self::parts_are_written_through`]'s, and `wholes` is what it found.
    /// the `ClauseId` of its first clause
    /// the arena that its bodies point into
    /// the arena that its clauses' bodies point into
    /// the function's name
    /// the functions that are compiled together, in the block's order; none where a call is served, or for a local `elim`
    /// the match's own binders
    /// the missing cases, each as the clause to write; and the variables of the next at which an absurd split was admitted
    /// the position among the signature's binders of each column (3.8)
    /// the refusal of a body, of whose case this tells
    /// the signature's
    /// the token of each `PatVar`
    /// the tokens of the names that left-hand sides bind (`PatVar(n)` is the n-th)
    /// the value, as a term over the levels below the name
    /// The values of `cx` with these put for its variables.
    /// under a written motive, the constructor whose cases are being gone through
    /// where a call is served: the function that is called
    /// where a call was being served: its place, and the number of the function that it calls
    /// Whether a constructor's value tells its type's parameters: a path constructor states them, and another's fields may fix them.
    /// Γ's length
    /// Γ, where functions are being compiled
    ast: &'a crate::ast::Ast,
    callee: Option<TokIx>,
    calls: Vec<(Call<T>, TmRef)>,
    calls_as_told: Option<given::Hypotheses>,
    cases_of: Option<ConRef>,
    clauses: &'a [crate::scope::Clause],
    columns: Vec<usize>,
    copy_of: Option<Span>,
    cx: &Cx,
    cx: &Cx,
    defined: &[(Lvl, Val, [TmId; 2])],
    el: &'e mut Elab<'a>,
    el: &mut Elab<'_>,
    el: &mut Elab<'a>,
    empty: Vec<MVar>,
    failed: Failed<Kernel, Cx>,
    first_clause: u32,
    fn aside(name: TokIx, cx: &Cx, ty: Val, columns: Vec<usize>) -> Match {
    fn fields_by_the_type(&mut self, (record, ty): (Val, Val)) -> Option<Vec<Option<Val>>> {
    fn fields_of(&self, v: Val) -> Option<Vec<Val>> {
    fn has_one_type(&self, value: Val) -> bool {
    fn may_write(&mut self, record: antt_terms::syntax::RecordId, k: usize) -> MayWrite {
    fn names_are_written_through(
    fn new(el: &'e mut Elab<'a>, st: &'e mut Reader<'g, 'v>, of: Rc<Match>) -> Self {
    fn parts_are_written_through(
    fn records_are_written_by_name(
    fn under<const N: usize>(&mut self, cx: &Cx, puts: &[(MVar, Val)], all: [Val; N]) -> [Val; N] {
    fn wholes_are_written_by_name(
    for (case, empty) in told.missing {
    for _ in skeleton {
    gamma: Lvl,
    gamma: Option<Cx>,
    if let Some((at, callee)) = told.serving {
    in_a_copy: Option<ElabError>,
    judge.cases_of = told.cases_of;
    judge.gamma = (!members.is_empty()).then(|| cx.clone());
    judge.made = own;
    judge.names_are_written_through(cx, defined, named, copy_of);
    let (cx, names) = (&told.outer, Rc::new(vec![told.names]));
    let (mut members, mut local) = (Vec::new(), None);
    let (mut under, mut rest) = (cx.clone(), ty);
    let first = first.unwrap_or_else(|| Rc::new(of(TokIx(u32::MAX), Val::NONE, vec![0])));
    let first = members.first().map(|m: &Member<'_>| m.of.clone());
    let mut judge = Judge::new(el, st, first);
    let mut judge = Judge::new(el, st, of);
    let mut proofs = Vec::with_capacity(skeleton.len());
    let of = Rc::new(Match::aside(TokIx(u32::MAX), cx, Val::NONE, Vec::new()));
    let of = |name, ty, columns| Match::aside(name, cx, ty, columns);
    let text = el.src.get(at.start as usize..at.end as usize);
    local: Option<Rc<local::Cases>>,
    made: Vec<Lvl>,
    match &told.of {
    members: Vec<Member<'a>>,
    missing: Vec<crate::matter::matches::Missing>,
    name: Lvl,
    name: TokIx,
    names: Rc<Vec<Vec<TokIx>>>,
    names: Rc<Vec<Vec<TokIx>>>,
    of: Rc<Match>,
    of: Rc<Match>,
    owned::owned(&mut judge, failed)
    proofs
    pub calls: Option<given::Hypotheses>,
    pub cases_of: Option<ConRef>,
    pub in_a_copy: Option<ElabError>,
    pub missing: Vec<(Failed<Kernel, Cx>, Vec<MVar>)>,
    pub names: Vec<TokIx>,
    pub of: Result<Vec<ByClauses<'a, 's>>, TmRef>,
    pub outer: Cx,
    pub serving: Option<(Span, u32)>,
    pub(crate) ast: &'a crate::ast::Ast,
    pub(crate) at: Span,
    pub(crate) clauses: &'a [crate::scope::Clause],
    pub(crate) name: TokIx,
    pub(crate) skeleton: &'s [Option<ImplicitBinder>],
    pub(crate) ty: Val,
    skeleton: &[Option<ImplicitBinder>],
    skeleton: Vec<Option<ImplicitBinder>>,
    st: &'e mut Reader<'g, 'v>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    term: TmId,
    text.is_some_and(|it| it.starts_with("record") && it.ends_with('}'))
    told: AsTold<'a, '_>,
    ty: Val,
    ty: Val,
    type At = Span;
    type Clo = Val;
    type Cof = Val;
    type Con = ConRef;
    type Field = Name;
    type Kernel = Box<ElabError>;
    type Limit = std::convert::Infallible;
    type Lv = LevelId;
    type Meta = Option<MetaId>;
    type Record = antt_terms::syntax::RecordId;
    type Sort = SortRef;
    type Tm = ();
    type V = Val;
    type Var = MVar;
    value: Val,
    written: TmId,
    written: Vec<Vec<Option<TmRef>>>,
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
) -> ElabError {
) -> Vec<bool> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The words of matches: what the core tells of a match, in the text's names.
/// A binder that the match made: its level.
/// A function by clauses as the elaborator hands it over.
/// A function that is being compiled, with its text.
/// A name of a leaf that is defined, or a projection of it, with its value.
/// The match of which something is told.
/// The types of what `antt_matches` tells.
/// The words of `failed`.
/// What a leaf's names let a print write, where the core has bound them. `own`: the match's binders; `defined`: the names that are `let`s, with their terms.
/// What the core tells of the match in which it made a refusal.
/// Whether the place of a blank in a pattern is a record's pattern: its `..` stands for the blank.
/// Which of a signature's binders are proofs `[φ]`, up to the first that is: the skeleton, which is read off the text, does not tell one from an explicit binder.
fn proofs_of(
impl Match {
impl Types for Kernel {
impl<'e, 'a, 'g, 'v> Judge<'e, 'a, 'g, 'v> {
impl<'e, 'a, 'g, 'v> Judge<'e, 'a, 'g, 'v> {
mod local;
mod owned;
mod text;
pub struct Kernel;
pub struct MVar(pub(crate) Lvl);
pub(crate) fn a_records_pattern_is_at(el: &Elab<'_>, at: Span) -> bool {
pub(crate) fn as_told<'a>(
pub(crate) fn names_as_told(
pub(crate) mod forms;
pub(crate) mod given;
pub(crate) mod scan;
pub(crate) struct AsTold<'a, 's> {
pub(crate) struct ByClauses<'a, 's> {
pub(crate) struct Judge<'e, 'a, 'g, 'v> {
pub(crate) struct Match {
struct Member<'a> {
struct Whole {
type T = Kernel;
use antt_matches::sem::{MayWrite, Types};
use antt_matches::text::Call;
use antt_matches::why::{Failed, Undesigned, Why};
use antt_terms::syntax::{ConRef, Ix, LevelId, MetaId, Name, SortRef, Tm as K, TmId};
use crate::ast::{ImplicitBinder, TmRef};
use crate::elab::shows::error::ElabError;
use crate::elab::shows::kcx::*;
use crate::elab::shows::{Cx, Elab, TypeTold};
use crate::hash::Set;
use crate::span::Span;
use crate::token::TokIx;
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
}
