// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The drivers: functions by clauses, blocks, the local `elim`, and a clause's leaf (matches 9.7, 12, 16; s4 §4.10).

use super::clauses::Whose;
use super::tm::Bound;
use super::{Judge, K, T, V, X, pats};
use crate::face::Carried;
use crate::skeleton::Implicit;
use crate::unify::Compared;
use crate::wait::{Because, Ends, Late, Mark, On, Role, Site, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Named, Out, Res};
use antt_matches::elim::{self, LocalForm};
use antt_matches::sem::*;
use antt_matches::state::{NodeKind, NodeRecord, Recursion, served_among};
use antt_matches::text::{
    Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Pat, PatStep, Plicity,
};
use antt_matches::tree;
use antt_matches::why::{Ended, Failed, Why};
use antt_tree::finding::parts::{Case as OfACase, CheckedOnly, ForTheKernel};
use antt_tree::finding::{
    BlankOrigin, CannotInfer, ExpectedDataType, Matter, Scope as OfScope, ScrutineeInCase, Thing,
    TypeMismatch,
};
use antt_tree::made::Phase;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{
    self, BinderKind, Case, DeclId, DeclKind, LamBinder, List, Tm as Text_, TmId, Var,
};
use antt_tree::{Finding, Place as At};
use antt_values::globals::Sort;
use antt_values::hash::Set;
use antt_values::{Binder, BlankId, DataId, Kind, Lenv, Node, Open, Scope, Tm, Val};
use std::rc::Rc;

/// What the text of a match holds beside its patterns.
pub struct Text {
    pub at: At,
    pub local: bool,
    /// Γ
    pub outer: Cx,
    /// by `ClauseId`
    pub clauses: Vec<Written>,
    /// by `ClauseId`: the patterns that definitions head
    pub uses: Vec<pats::Uses>,
    /// if there are some in a form: for each motive, or else once, a type whose binders end in what is matched, and how many precede it
    pub over: Vec<(Val, usize)>,
    /// the subject's type
    pub under_a_motive: Option<Val>,
    /// the name that the cases may not use, and whether a case names its hypothesis
    pub subject: Option<(Var, bool)>,
    /// the functions that are compiled, with their types
    pub members: Vec<(DeclId, Val)>,
}

/// A subject's name in a case.
#[derive(Clone, Copy)]
pub struct Hidden {
    pub x: Var,
    pub outside: Named,
    case: syntax::PatId,
    pub entered_again: bool,
}

#[derive(Clone, Copy)]
pub enum Left {
    /// of the member of this number, which takes so many of its written binders
    Clause(u32, List<syntax::ArgPat>, u32),
    Case(syntax::PatId),
}

#[derive(Clone, Copy)]
pub struct Written {
    pub at: At,
    pub left: Left,
    pub body: TmId,
    pub wheres: List<DeclId>,
    /// the implicit places that lie ahead of the body
    pub ahead: u32,
    /// none: it is not checked
    pub whose: Option<Whose>,
}

impl Text {
    /// With no clause.
    pub fn aside(at: At, outer: Cx) -> Text {
        Text {
            at,
            local: false,
            outer,
            clauses: Vec::new(),
            uses: Vec::new(),
            over: Vec::new(),
            under_a_motive: None,
            subject: None,
            members: Vec::new(),
        }
    }
}

#[derive(Default)]
pub struct State {
    /// for what the match has stopped
    pub waited: Option<On>,
    /// no body is read: the run finds out whether a judgment waits
    pub dry: bool,
    /// the cases of a flat form: the constructor, the binders of its method, and what stands under them
    pub flat: Vec<(antt_values::ConId, Vec<Option<X>>, T)>,
    /// a body has been read, which is not read again
    pub has_read: bool,
    /// what a case has left open outside the form, for which the later cases wait
    pub behind: Option<On>,
    /// the witnesses of types
    pub witnessed: Vec<[Val; 2]>,
    /// under a written motive, the constructor whose cases are gone through
    pub cases_of: Option<antt_values::ConId>,
    /// the function whose clause has last taken a case
    pub member: usize,
    /// the last context in which binders were put out of reach: as it was, their levels, and as it became
    restated: Option<(antt_values::Cx, Vec<u32>, antt_values::Cx)>,
}

/// A term that was read, with its type.
type Read = (Out, Val);
/// A name's binder, type and value.
type Let = (X, T, T);

/// How a match ended short of its term.
pub enum Short {
    Waits(On, Finding),
    Refused(Box<Why<K>>, Finding),
}

impl From<Short> for Finding {
    fn from(short: Short) -> Finding {
        match short {
            Short::Waits(on, no) => no.about(crate::told::meta(on)),
            Short::Refused(_, no) => no,
        }
    }
}

impl El<'_, '_> {
    fn nothing_is_owed(&self) -> bool {
        let owed = |b| self.is_open(b) && matches!(self.role(b), Role::Free | Role::Instance);
        self.m.open_blanks()[1] == 0 && !(0..self.mark().blanks).map(BlankId).any(owed)
    }

    /// The text has a hole, or a clause was left open.
    pub fn is_not_to_be_admitted(&self) -> bool {
        self.sketch || self.matches.left_open.is_some()
    }

    /// A clause was left open, and what was open has been decided by other text.
    pub fn a_clause_was_left_open(&mut self) -> Res {
        // (or by a guess, which is no fault, unless the run before was refused for it)
        let guessed = |no: &Finding| self.guessing && self.told.refused_at != Some(no.at);
        match self.matches.left_open.take().filter(|no| !guessed(no)) {
            Some(no) if self.nothing_is_owed() && !self.sketch => Err(no),
            _ => Ok(()),
        }
    }

    /// `a_clause_was_left_open` at the end of its match; `refused`: the match is.
    fn a_clause_was_left_open_by(&mut self, refused: bool) -> Res {
        // (the match's own refusal stands, unless it may come of a call that was left as it is written)
        let of_a_call = |no: &Finding| matches!(no.matter, Matter::OfAMatch { .. });
        (self.matches.left_open).take_if(|no| refused && !of_a_call(no));
        match self.matches.left_open.is_some() && (refused || self.nothing_is_owed()) {
            true => self.a_clause_was_left_open(),
            false => Ok(()),
        }
    }

    /// Refuses a level that is still open: one that is left out is one level, in every copy of a case.
    fn leaves_no_level(&mut self, cx: Cx, mark: Mark, body: Tm, at: At) -> Res {
        let mut open = Vec::new();
        if !self.sketch && self.m.open_blanks()[1] > 0 {
            self.all_open(body, &mut open);
        }
        open.retain(|&on| !self.born_before(mark, on));
        self.stay_in_their_copy(cx, mark.levels);
        match open.first() {
            Some(&on) if open.iter().all(|on| matches!(on, On::Level(_))) => {
                let (what, open, through) = (ForTheKernel::Clause, crate::told::meta(on), None);
                Err(CannotInfer::TermForTheKernelMentionsSomethingOpen {
                    what,
                    open,
                    through,
                }
                .at(at))
            }
            _ => Ok(()),
        }
    }

    /// The first of these, or of what they wait for, that is older than the mark.
    fn waited_for_outside(&self, mark: Mark, open: &[On]) -> Option<On> {
        let (mut work, mut seen) = (Vec::from_iter(open.iter().rev().copied()), Vec::new());
        while let Some(on) = work.pop() {
            match on {
                _ if self.born_before(mark, on) => return Some(on),
                On::Blank(b) if !seen.contains(&b) => {
                    seen.push(b);
                    work.extend(self.waits_for(b).unwrap_or_default());
                }
                _ => {}
            }
        }
        None
    }

    /// What is open in the term, and in the values of the `let`s that it names other than as what a blank may read.
    fn open_with_its_lets(&mut self, cx: Cx, body: Tm) -> Vec<On> {
        let (mut open, mut work, mut seen) = (Vec::new(), vec![(body, 0)], Set::default());
        self.all_open(body, &mut open);
        while let Some((t, under)) = work.pop() {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
                continue;
            }
            self.m.meter.walk(1);
            match (self.m.terms.var(t), self.m.node(t)) {
                (Some(x), _) => {
                    let value = self.m.at_level(cx.k.env, cx.depth() + under - 1 - x);
                    self.open_in_value(value, &mut open);
                }
                (_, Node::Blank(_)) => {}
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
            }
        }
        open
    }

    /// The name at which a whole body is `elim y [ ]` (matches 4.8).
    fn body_form(&self, body: TmId, binds: impl Fn(Var) -> bool) -> Body {
        if let Text_::Elim {
            subject: Some(y),
            motives,
            cases,
        } = self.tree[body]
            && !self.built_as_a_dimension(y)
            && let Text_::Var(y) = self.tree[y]
            && motives.is_empty()
            && cases.is_empty()
            && binds(y)
        {
            return Body::ElimOfNoCase(pats::pat_var(y));
        }
        Body::Term
    }

    /// A body with no case is the compiler's to read.
    pub fn pass_over_no_case(&mut self, body: TmId) {
        if let Body::ElimOfNoCase(_) = self.body_form(body, |_| true) {
            self.pass_over(body, crate::text::Rule::NoCase);
        }
    }

    /// The leading binders of a signature as it is written.
    pub fn written_binders(&self, mut ty: TmId) -> Vec<(BinderKind, Option<Var>)> {
        let mut all = Vec::new();
        while let Text_::Pi(binders, cod) = self.tree[ty] {
            for b in &self.tree[binders] {
                all.extend(self.tree[b.vars].iter().map(|&x| (b.kind, Some(x))));
                all.extend(b.vars.is_empty().then_some((b.kind, None)));
            }
            ty = cod;
        }
        all
    }

    /// A function's clauses, numbered from `text.clauses.len()` on, with no call listed yet.
    fn function_text(&mut self, id: u32, d: DeclId, ty: Val, text: &mut Text) -> Res<Function<K>> {
        let DeclKind::Function {
            ty: signature,
            clauses: written,
        } = self.tree[d].kind
        else {
            unreachable!("a function")
        };
        let (binders, first) = (self.written_binders(signature), text.clauses.len());
        // the place behind so many explicit binders
        let places = (binders.iter().enumerate()).filter(|it| it.1.0 == BinderKind::Explicit);
        let nth = |k| places.clone().nth(k).map_or(binders.len(), |it| it.0 + 1);
        let past = |explicit: usize| explicit.checked_sub(1).map_or(0, nth);
        let (mut clauses, skeleton) = (Vec::new(), self.skeleton_of(d));
        for clause in &self.tree[written] {
            let (pats, mut next) = (clause.pats.unwrap_or_default(), 0);
            let mut position = |el: &mut El, by, after, rest| {
                let from = past(after).max(next);
                let ahead = el.past(skeleton, from as u32);
                next = from + el.place_named(d, *clause, rest, by, ahead)? + 1;
                Ok(vec![Some(next - 1)])
            };
            let mut walk = Vec::new();
            let (explicit, named) = self.patterns(&mut walk, pats, &mut position, &[])?;
            text.uses.push(walk);
            let all = || explicit.iter().chain(named.iter().map(|it| &it.pat));
            let body = self.body_form(clause.body, |y| all().any(|p| pats::binds(p, y)));
            let left = Left::Clause(id, pats, 0);
            let id = ClauseId(text.clauses.len() as u32);
            let (at, calls) = (clause.at, Vec::new());
            text.clauses.push(Written {
                at,
                left,
                body: clause.body,
                wheres: clause.wheres,
                ahead: 0,
                whose: (body == Body::Term).then_some(Whose::Function(d, clauses.len() as u32)),
            });
            clauses.push(Clause {
                id,
                at,
                explicit,
                named,
                body,
                calls,
            });
        }
        let explicit = clauses[0].explicit.len();
        let named = clauses
            .iter()
            .flat_map(|c| &c.named)
            .map(|it| it.positions[0].expect("found") + 1);
        let columns = named.fold(past(explicit), usize::max) as u32;
        for (c, it) in text.clauses[first..].iter_mut().zip(&clauses) {
            c.ahead = self.past(skeleton, columns);
            let own = it
                .named
                .iter()
                .map(|it| it.positions[0].expect("found") + 1);
            let own = own.fold(past(it.explicit.len()), usize::max) as u32;
            self.binds_no_column(
                c.body,
                self.past(skeleton, own),
                columns.saturating_sub(own),
            )?;
            if let Left::Clause(.., all) = &mut c.left {
                *all = columns;
            }
        }
        let plicity = |it: &(BinderKind, _)| match it.0 {
            BinderKind::Explicit => Plicity::Explicit,
            BinderKind::Implicit | BinderKind::Instance => Plicity::Implicit,
            BinderKind::Cof => Plicity::Constraint,
        };
        Ok(Function {
            id: FunctionId(id),
            at: self.tree[d].name.at,
            ty: ty.into(),
            binders: binders.iter().map(plicity).collect(),
            explicit,
            clauses,
        })
    }

    /// A body's `λ {x}` is for the first place of that name past its own left side. Where that is among the columns that other clauses
    /// write, it is not for a later one.
    fn binds_no_column(&mut self, body: TmId, ahead: u32, columns: u32) -> Res {
        if let Text_::Lam(binders, _) = self.tree[body]
            && let Some(&LamBinder::Implicit(label, _)) = self.tree[binders].first()
        {
            let (name, instance) = (self.name(label.label.name), label.instance);
            let mut named = (self.places(ahead).zip(0..))
                .filter(|it| it.0 == Some(Implicit { name, instance }))
                .map(|it| it.1);
            if named.clone().next().is_some_and(|k| k < columns) && named.any(|k| k >= columns) {
                let written = Thing::Label(label.label.name, label.instance);
                let it = CannotInfer::ImplicitBinderAnswersNothing { written };
                return Err(it.at(label.label.at));
            }
        }
        Ok(())
    }

    /// The body of a function by clauses, at its type.
    pub fn clauses(&mut self, cx: Cx, d: DeclId, ty: Val) -> Res<Tm> {
        Ok(self.functions(cx, &[(d, ty)], false)?[0])
    }

    /// The bodies of a block's functions.
    pub fn clauses_together(&mut self, cx: Cx, members: &[(DeclId, Val)]) -> Res<Vec<Tm>> {
        self.functions(cx, members, true)
    }

    fn functions(&mut self, cx: Cx, members: &[(DeclId, Val)], block: bool) -> Res<Vec<Tm>> {
        let first = self.tree[members[0].0].name;
        let mut text = Text::aside(first.at, cx);
        text.members = members.to_vec();
        let all = members
            .iter()
            .zip(0..)
            .map(|(&(d, ty), k)| self.function_text(k, d, ty, &mut text));
        let all = all.collect::<Res<Vec<_>>>()?;
        self.with_their_calls(members, &text, all, block)
    }

    /// One run of the compiler. `cx` extends `text.outer`, under which the terms stand.
    pub fn compiled(
        &mut self,
        cx: Cx,
        text: &Text,
        all: &[Function<K>],
        block: bool,
        dry: bool,
    ) -> Result<Vec<Tm>, Short> {
        let left = self.matches.left_open.is_some();
        let found = self.in_phase(Phase::Clauses, |el| {
            el.compiled_once(cx, text, all, block, dry)
        });
        if !left {
            let decided = self.a_clause_was_left_open_by(found.is_err());
            decided.map_err(|no| Short::Refused(Why::RefusedOutside.into(), no))?;
        }
        found
    }

    fn compiled_once(
        &mut self,
        cx: Cx,
        text: &Text,
        all: &[Function<K>],
        block: bool,
        dry: bool,
    ) -> Result<Vec<Tm>, Short> {
        let mut j = Judge::new(self, cx, text);
        (j.functions, j.drive.dry) = (all, dry);
        // (with no call counted, each function has its own tree)
        let made = match block && !j.el.reads_blanks(cx) {
            true => tree::compile_block(&mut j, all),
            false => all
                .iter()
                .map(|f| j.scope(|j| tree::compile(j, f)))
                .collect(),
        };
        j.finished(made)
    }

    fn cases_text(
        &mut self,
        cx: Cx,
        e: TmId,
        cases: List<Case>,
        opens: Option<usize>,
        ahead: u32,
    ) -> Res<(Text, Function<K>)> {
        let at = self.tree.at(e);
        let (mut written, mut clauses, mut calls) = (Vec::new(), Vec::new(), 0..);
        let mut uses = Vec::new();
        for (case, k) in self.tree[cases].iter().zip(0..) {
            let mut walk = Vec::new();
            let pattern = self.pattern(&mut walk, case.pat)?;
            if let (Pat::Tuple { .. }, Some(it)) = (&pattern, walk.first()) {
                return Err(self.heads_no_case(it.0, it.1));
            }
            uses.push(walk);
            let at = crate::told::up_to(self.tree.pat_at(case.pat), self.tree.at(case.body));
            let mut named = Vec::new();
            // a name for a hypothesis is a call of the form's own function at the field (matches 12.4)
            if let (
                Pat::Con {
                    explicit,
                    named: by_name,
                    ..
                },
                Some(opens),
            ) = (&pattern, opens)
            {
                for field in explicit.iter().chain(by_name.iter().map(|it| &it.pat)) {
                    if let Pat::WithHypothesis {
                        field,
                        hypothesis: Some(_),
                        at,
                    } = field
                        && let Pat::Variable { name, .. } = **field
                    {
                        let args = (0..opens)
                            .map(|_| CallArg::Blank)
                            .chain([CallArg::Variable(name, 0)]);
                        let id = CallId(calls.next().expect("a number"));
                        named.push(Call {
                            id,
                            at: *at,
                            of: FunctionId(0),
                            args: args.collect(),
                        });
                    }
                }
            }
            let body = self.body_form(case.body, |y| pats::binds(&pattern, y));
            written.push(Written {
                at,
                left: Left::Case(case.pat),
                body: case.body,
                wheres: List::EMPTY,
                ahead,
                whose: None,
            });
            clauses.push(Clause {
                id: ClauseId(k),
                at,
                explicit: vec![pattern],
                named: Vec::new(),
                body,
                calls: named,
            });
        }
        let implicit = std::iter::repeat_n(Plicity::Implicit, opens.unwrap_or(0));
        let binders = implicit.chain([Plicity::Explicit]).collect();
        let mut text = Text::aside(at, cx);
        (text.local, text.clauses, text.uses) = (true, written, uses);
        let (id, ty) = (FunctionId(0), Val::NONE.into());
        Ok((
            text,
            Function {
                id,
                at,
                ty,
                binders,
                explicit: 1,
                clauses,
            },
        ))
    }

    /// `form` is given the terms that the author wrote as values that carry them.
    fn local(
        &mut self,
        text: &Text,
        cases: &Function<K>,
        form: &dyn Fn(&mut Judge) -> LocalForm<V>,
        may_wait: bool,
    ) -> Result<Tm, Short> {
        let run = |el: &mut Self, dry| {
            let mut j = Judge::new(el, text.outer, text);
            (j.drive.dry, j.functions) = (dry, std::slice::from_ref(cases));
            j.faces.began = Some(j.el.mark());
            let form = form(&mut j);
            let since = j.el.matches.clauses.mark();
            let outer = j.el.phase(Phase::Clauses);
            let made = elim::local(&mut j, form, cases);
            j.el.phase(outer);
            let made = made.inspect(|&t| j.holds_as_it_stands(t, since));
            j.finished(made.map(|t| vec![t]))
        };
        // Whether a judgment waits is asked first, with no body read: so the whole match waits, and nothing is dropped (matches 16.3).
        if may_wait {
            let trial = self.begin_trial();
            let found = run(self, true);
            self.drop_trial(trial).does_not_count(Because::AskedAgain);
            if let Err(waits @ Short::Waits(..)) = found {
                return Err(waits);
            }
        }
        Ok(run(self, false)?[0])
    }

    /// The form at its subject and motives, which have been read; it waits whole for what a judgment waits on.
    fn form_at(
        &mut self,
        cx: Cx,
        e: TmId,
        subject: Option<(Out, Val)>,
        motives: Vec<(Out, Val)>,
        goal: Goal,
        when: When,
    ) -> Res<Out> {
        self.m.meter.probe();
        let Text_::Elim {
            subject: written,
            cases,
            ..
        } = self.tree[e]
        else {
            unreachable!("an elim")
        };
        if self.wording && written.is_none() && goal.ahead != 0 {
            let named = |it: Option<crate::skeleton::Implicit>| {
                it.map(|it| crate::call::binder(it.name, it.instance))
            };
            let ahead = self.places(goal.ahead).map(named).collect();
            self.told.ahead.push((e, ahead));
        }
        let at = self.tree.at(e);
        let subject = (subject.map(|it| self.out_of_its_subtypes(cx, e, it))).transpose()?;
        let again = move |subject, motives| {
            move |el: &mut El, when| el.form_at(cx, e, subject, motives, goal, when)
        };
        let can_wait = when == When::Ready && self.now.around > 0;
        if motives.is_empty() && can_wait && self.m.open_in(goal.ty) == Open::Terms {
            let on = self.first_open(goal.ty).expect("something is open");
            if self.ambient(cx).compared > 0 {
                self.matches.late_forms.push(e);
            }
            // (at last it is read as if no call stood around, and may still have to wait)
            let go = move |el: &mut El, when| {
                let around = el.now.around;
                el.now.around *= u32::from(when == When::Ready);
                let found = again(subject, motives)(el, When::Ready);
                el.now.around = around;
                found
            };
            return self.wait(
                cx,
                goal.ty,
                at,
                Until::Solved(on),
                Speaks::AsThingsStand,
                go,
            );
        }
        self.narrow_what_waits(subject.map_or(goal.ty, |it| it.1));
        let (mut opens, mut ahead) = (0, goal.ahead);
        while subject.is_none() {
            let implicit;
            (implicit, ahead) = self.place(ahead);
            if implicit.is_none() {
                break;
            }
            opens += 1;
        }
        let (mut text, cases) =
            self.cases_text(cx, e, cases, motives.is_empty().then_some(opens), ahead)?;
        if let Some(Text_::Var(x)) = written.map(|t| self.tree[t]).filter(|_| motives.is_empty()) {
            text.subject = Some((x, cases.clauses.iter().any(|c| !c.calls.is_empty())));
        }
        text.under_a_motive = subject.filter(|_| !motives.is_empty()).map(|it| it.1);
        if text.uses.iter().any(|it| !it.is_empty()) {
            text.over = match subject {
                None => vec![(goal.ty, opens)],
                Some((_, ty)) if motives.is_empty() => {
                    let (dom, cod) = (self.quote(cx, ty), self.mk(Node::Interval));
                    let over = self.mk(Node::Pi(dom, cod));
                    vec![(self.eval(cx, over), 0)]
                }
                Some((_, ty)) => {
                    let sorts = &self.m.data(DataId(self.m.aux(ty))).sorts;
                    let own = self.m.indices(ty).len();
                    let each = |(it, sort): (&(_, Val), &Sort)| {
                        (
                            it.1,
                            if motives.len() == 1 {
                                own
                            } else {
                                sort.indices.len()
                            },
                        )
                    };
                    motives.iter().zip(sorts).map(each).collect()
                }
            };
        }
        let checked =
            self.form_to_check(e, &mut text, &cases, subject.map(|it| it.1), goal.ty, opens);
        let own = subject.filter(|_| motives.len() > 1).map_or(0, |(_, ty)| {
            self.m.part(ty, 1).as_nat().expect("a sort") as usize
        });
        let form = |j: &mut Judge| {
            let mut typed = |(out, ty): (Out, Val)| Typed {
                value: j.written(out.tm, out.val),
                ty: ty.into(),
            };
            let expected = Some(goal.ty.into());
            match subject.map(&mut typed) {
                None => LocalForm::Lambda { expected },
                Some(scrutinee) if motives.is_empty() => LocalForm::NoMotive {
                    scrutinee,
                    expected,
                },
                Some(scrutinee) => {
                    let mut others = Vec::from_iter(motives.iter().copied().map(typed));
                    let motive = others.remove(own);
                    LocalForm::Motive {
                        scrutinee,
                        motive,
                        others,
                    }
                }
            }
        };
        let given = (subject.iter().chain(&motives)).flat_map(|it| [it.0.val, it.1]);
        let open = |v| self.m.open_in(v) != Open::Nothing;
        let may_wait =
            when == When::Ready && given.skip(subject.iter().len()).chain([goal.ty]).any(open);
        match self.local(&text, &cases, &form, may_wait) {
            Ok(tm) => {
                self.compiled_form(checked, tm);
                self.became_at_a_leaf(cx, e, tm, goal.ty);
                Ok(Out::term(tm))
            }
            Err(Short::Waits(on, _)) if when == When::Ready => self.wait(
                cx,
                goal.ty,
                at,
                Until::Solved(on),
                Speaks::Refuses,
                again(subject, motives),
            ),
            Err(short) => Err(short.into()),
        }
    }

    /// The subject at the proofs of its faces and out of its subtypes, with the head form of its type.
    pub fn out_of_its_subtypes(
        &mut self,
        cx: Cx,
        e: TmId,
        (out, ty): (Out, Val),
    ) -> Res<(Out, Val)> {
        let Text_::Elim {
            subject: Some(e), ..
        } = self.tree[e]
        else {
            unreachable!("an elim with its subject")
        };
        let head = self.m.former(ty);
        let (out, inside) = self.unwrapped(cx, self.tree.at(e), out, head)?;
        let form = self.m.former(inside);
        // (for words: what is no data type is shown as it was stated)
        let none = self.m.kind_of(form) != Some(Kind::Data) && self.m.blocker(form).is_none();
        let stated = (self.wording && none && inside == head).then(|| self.m.peek(ty));
        let stated = stated.filter(|&ty| self.m.blocker(ty).is_none());
        Ok((self.valued(cx, out), stated.unwrap_or(form)))
    }

    /// The motives at the subject's type, each with its type, and the type of the whole (s4 §4.10).
    pub fn motives(
        &mut self,
        cx: Cx,
        e: TmId,
        (subject, ty): (Out, Val),
        goal: Option<Val>,
    ) -> Res<(Vec<Read>, Val, At)> {
        let Text_::Elim { motives, .. } = self.tree[e] else {
            unreachable!("an elim")
        };
        let (at, motives) = (self.tree.at(e), &self.tree[motives]);
