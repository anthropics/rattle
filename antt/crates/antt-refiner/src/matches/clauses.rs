// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check that each written clause holds by computation (s6 §6.8). The left side is stated from the text; the right side is the term
//! that was read at the leaf, with each call as it is written; the kernel judges the equation of the function that it has admitted.

use super::drive::Text;
use super::stated::{Left, Stated, Wanted, Writes, fits, flat_names};
use super::witness::{Barred, Walk};
use super::{Judge, K, T, X, pats};
use crate::text::UNFOLD;
use crate::unify::Compared;
use crate::wait::{Because, Ends, Late, On, Role::StandIn, Site};
use crate::{Called, Cx, El, Goal, Named, Res};
use antt_matches::sem::{Ask, Covers, Hint, Leaf};
use antt_matches::state::{Label, Nodes, Part, Parts};
use antt_matches::text::{Body, Clause, ClauseId, Form as Of, Function, Pat};
use antt_matches::why::{ClauseAt, Failed, Why};
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{About, Ask as Asked, NoteKind, Role};
use antt_tree::syntax::{self, DeclId, DeclKind, LamBinder, Origin, Tm as Written, TmId, Var};
use antt_tree::{Finding, Place as At};
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::{Map, Set};
use antt_values::value::ATOMS;
use antt_values::{
    Binder, BitSet, ConId, Entry, Kind, Lenv, Machine, Name, Node, Puts, Scope, Tag, Tm, Val, View,
};
use std::rc::Rc;

/// How many forms of a nest, from the innermost, are asked of the kernel.
const NEST: u32 = 8;

/// Behind so many `let`s a form is first asked without their values.
const LETS: usize = 8;

/// Whose clause it is.
#[derive(Clone, Copy, PartialEq)]
pub enum Whose {
    /// a function's, by its number among them
    Function(DeclId, u32),
    /// of the local form of this number, a case by its number; under a written motive, in the method of this constructor
    Form(u32, u32, Option<ConId>),
}

/// A clause at one of its leaves.
struct Noted {
    number: usize,
    whose: Whose,
    at: At,
    covers: Covers<K>,
    /// in which the body was read
    cx: Cx,
    base: u32,
    own: Vec<Option<X>>,
    /// Γ, and the levels of the functions' variables
    outer: Cx,
    functions: Rc<[(DeclId, u32)]>,
    /// the reading of the `where` function in which Γ stands
    around: u32,
    named_hypotheses: Vec<Var>,
    /// an instance field stands behind a definition's name
    unnamed: bool,
    /// the name that the case may not use
    subject: Option<Var>,
    /// levels
    live: Vec<u32>,
    hypotheses: Vec<u32>,
    nodes: Nodes<K>,
    body: Tm,
    against: Val,
}

/// A local form, at this goal.
#[derive(Clone, Copy)]
struct Form {
    e: TmId,
    goal: Val,
    /// how many implicit binders it opens
    opens: usize,
    flat: bool,
    /// one more than the form in whose case it stands
    around: u32,
    tm: Tm,
}

#[derive(Default)]
pub struct State {
    noted: Vec<Rc<Noted>>,
    there: Vec<There>,
    pub carried: (u32, u32),
    made: usize,
    forms: Vec<Form>,
    /// the kernel has refused the last definition
    pub refused: bool,
    /// the forms with no subject that are a clause's whole body, or a case's of such a form
    whole_bodies: Option<Set<TmId>>,
}

impl State {
    pub fn mark(&self) -> usize {
        self.made
    }

    pub fn back_to(&mut self, mark: usize) {
        while self.noted.pop_if(|it| it.number >= mark).is_some() {}
    }
}

/// The indices of these levels, as a mask of a term at this depth: a filter, which may say too much.
pub fn bits(levels: &[u32], depth: u32) -> u64 {
    levels
        .iter()
        .fold(0, |all, l| all | 1 << (depth - 1 - l).min(63))
}

impl El<'_, '_> {
    /// The term with one side of each call: as it is served, or as it is written.
    pub fn one_side(&mut self, t: Tm, depth: u32, functions: &[u32], written: bool) -> Tm {
        fn side(
            m: &mut Machine,
            t: Tm,
            at: (u32, &[u32], bool),
            done: &mut Map<(Tm, u32), Tm>,
        ) -> Tm {
            let (depth, functions, written) = at;
            if m.terms.mask(t) & bits(functions, depth) == 0 {
                return t;
            }
            if let Some(&known) = done.get(&(t, depth)) {
                return known;
            }
            m.deeper();
            let names = |all: BitSet| functions.iter().any(|l| all.has((depth - 1 - l) as usize));
            let new = match m.node(t) {
                Node::Both(..) if !names(m.variables_in(t)) => t,
                Node::Both(served, call) => side(m, if written { call } else { served }, at, done),
                Node::Var(_) => t,
                _ => {
                    let kids = m
                        .terms
                        .kids(t)
                        .map(|(c, k)| side(m, c, (depth + k, functions, written), done));
                    let kids = Vec::from_iter(kids);
                    m.out().remake(t, &kids)
                }
            };
            done.insert((t, depth), new);
            new
        }
        side(self.m, t, (depth, functions, written), &mut Map::default())
    }

    /// `f : ty` at these values, the dimensions of a cube together; and the type that is left.
    pub fn applied(&mut self, cx: Cx, mut f: Tm, mut ty: Val, mut args: &[Val]) -> (Tm, Val) {
        let mut run = Vec::new();
        while !args.is_empty() {
            let former = self.m.force(ty);
            let now;
            (now, args) = args.split_at(self.m.binds(former));
            let from = run.len();
            run.extend(now.iter().map(|&v| self.quote(cx, v)));
            ty = match self.m.view(former) {
                View::Ext(..) => {
                    f = self.m.out().app(f, &run[..from]);
                    f = self.mk(Node::ExtApp(f, &run[from..]));
                    run.clear();
                    let dims = self.m.run_of(now);
                    self.m.family(former, dims)
                }
                _ => self.m.pi_cod(former, now[0]),
            };
        }
        (self.m.out().app(f, &run), ty)
    }

    /// `λ w̄. elim cases ī (field w̄)`
    fn hypothesis(&mut self, cx: Cx, cases: Val, field: Val, ty: Val) -> Val {
        self.m.meter.probe();
        let ty = self.m.force(ty);
        if self.m.kind(ty) == Kind::Data {
            let sort = self.m.part(ty, 1).as_nat().expect("a sort") as u32;
            return self.m.elim(sort, cases, self.m.indices(ty), field);
        }
        let dom = self.m.pi_dom(ty);
        let (inner, x) = self.bind(cx, Called::Hint(Name(0)), dom);
        let (field, ty) = (self.m.app(field, x), self.m.pi_cod(ty, x));
        let body = self.hypothesis(inner, cases, field, ty);
        let body = self.quote(inner, body);
        let whole = self.mk(Node::Lam(Binder::Term, body));
        self.eval(cx, whole)
    }

    /// What a form's eliminator is applied to, at these columns but the matched one.
    fn cases_of(&mut self, noted: &Noted, cx: Cx, head: u32, columns: &[(Val, Val)]) -> Val {
        let Whose::Form(form, _, None) = noted.whose else {
            let cases = self.m.value_at(cx.k, head);
            return self.m.force(cases);
        };
        let levels = Vec::from_iter(noted.functions.iter().map(|it| it.1));
        let (f, (matched, before)) = (
            self.function_of_a_form(form, None, noted.outer, &levels).0,
            columns.split_last().expect("one"),
        );
        let x = self.m.assume(cx.k, matched.1).1;
        let mut stuck = self.m.apps(f, before.iter().map(|it| it.0).chain([x]));
        while let now = self.m.force(stuck)
            && self.m.kind(now) != Kind::Elim
        {
            assert!(self.m.is_frame(now), "a form is stuck on what it matches");
            stuck = self.m.part(now, 0);
        }
        let stuck = self.m.force(stuck);
        self.m.part(stuck, 1)
    }

    /// No clause that has a term for its body is left out.
    fn each_is_there(&self, bodies: impl Iterator<Item = TmId>, all: &[Rc<Noted>]) -> Res {
        let there = |k| {
            all.iter().any(
                |it| matches!(it.whose, Whose::Function(_, j) | Whose::Form(_, j, _) if j == k),
            )
        };
        let absurd = |t| matches!(self.tree[t], Written::Elim { subject: Some(_), cases, .. } if cases.is_empty());
        match bodies
            .zip(0..)
            .find(|&(t, k)| !self.sketch && !absurd(t) && !there(k))
        {
            Some((t, _)) => Err(Finding::internal(
                self.tree.at(t),
                "the compiled match uses the body of this clause nowhere",
            )),
            None => Ok(()),
        }
    }

    /// The clauses of these functions, each of which stands as that term, of that type, in `outer`.
    pub fn check_clauses(&mut self, outer: Cx, stands_for: &[(DeclId, [Tm; 2])]) -> Res {
        for &(d, [f, ty]) in stands_for {
            self.note_the_lift(outer, d, [f, ty]);
            let reading = self.ambient(outer).reading;
            let mine = |it: &mut Rc<Noted>| {
                matches!(it.whose, Whose::Function(f, _) if f == d)
                    && it.outer.k.env == outer.k.env
                    && it.around == reading
            };
            let all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
            let direct = all.is_empty() && self.is_direct(d);
            if let (DeclKind::Function { clauses, .. }, false) = (self.tree[d].kind, direct) {
                self.each_is_there(self.tree[clauses].iter().map(|c| c.body), &all)?;
            }
            if let Some(first) = all.first() {
                let cx = self.with_values(outer, self.m.outer(first.cx.k, first.base));
                let given = first.functions.iter().map(|&(g, level)| {
                    let it = stands_for.iter().find(|it| it.0 == g).expect("each member");
                    (level, self.m.shift(it.1[0], level - outer.depth()))
                });
                let given = Vec::from_iter(given);
                let head = first
                    .functions
                    .iter()
                    .find(|it| it.0 == d)
                    .expect("a member")
                    .1;
                self.hold(&all, cx, &given, head, (0, false))?;
            }
            // A form that is all its body, under its binders, stands for its clauses.
            let (e, forms) = (
                direct
                    .then(|| self.bare_elim(self.text_of(Whose::Function(d, 0)).0))
                    .flatten(),
                &self.matches.clauses.forms,
            );
            let mine = |it: &mut Rc<Noted>| {
                matches!(it.whose, Whose::Form(k, ..) if Some(forms[k as usize].e) == e)
                    && it.around == reading
            };
            let mut all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
            while let Some((Whose::Form(form, ..), cx)) = all.first().map(|it| (it.whose, it.outer))
            {
                let visit = Vec::from_iter(all.extract_if(.., |it| it.outer.k == cx.k));
                let Form { goal, opens, .. } = self.matches.clauses.forms[form as usize];
                let (ty, face) = (self.eval(outer, ty), self.faces_since(outer, cx));
                let (ty, args) = (
                    self.m.subst(ty, face),
                    self.m.entries_from(cx.k.env.list, outer.depth()),
                );
                // (behind a subtype it is held as any form is)
                if !self.takes(cx, ty, &args, goal) {
                    let noted = &mut self.matches.clauses.noted;
                    noted.extend(visit);
                    noted.sort_by_key(|it| it.number);
                    continue;
                }
                let f = self.weaken(f, outer, cx);
                let (f, ty) = self.applied(cx, f, ty, &args);
                let inner = self.bind(cx, Called::Hint(Name(0)), ty).0;
                self.each_case_is_there(form, &visit)?;
                self.hold(
                    &visit,
                    inner,
                    &[(cx.depth(), f)],
                    cx.depth(),
                    (opens, false),
                )?;
            }
        }
        Ok(())
    }

    /// A function of type `ty` takes these arguments, and is then of type `rest`.
    fn takes(&mut self, cx: Cx, mut ty: Val, mut args: &[Val], rest: Val) -> bool {
        while !args.is_empty() {
            let former = self.m.force(ty);
            let Some(now) = args.split_off(..self.m.binds(former)) else {
                return false;
            };
            ty = match self.m.view(former) {
                View::Pi(..) => self.m.pi_cod(former, now[0]),
                View::Ext(..) => {
                    let dims = self.m.run_of(now);
                    self.m.family(former, dims)
                }
                _ => return false,
            };
        }
        self.m.conv_ty(cx.depth() as usize, ty, rest)
    }

    fn each_case_is_there(&self, form: u32, all: &[Rc<Noted>]) -> Res {
        let Written::Elim { cases, .. } = self.tree[self.matches.clauses.forms[form as usize].e]
        else {
            unreachable!("an elim")
        };
        self.each_is_there(self.tree[cases].iter().map(|c| c.body), all)
    }

    /// The body, and whether it has a `where` block.
    pub fn text_of(&self, whose: Whose) -> (TmId, bool) {
        let tree = self.tree;
        match whose {
            Whose::Function(d, k) => match tree[d].kind {
                DeclKind::Function { clauses, .. } => {
                    let it = tree[clauses][k as usize];
                    (it.body, !it.wheres.is_empty())
                }
                _ => unreachable!("a function"),
            },
            Whose::Form(form, k, _) => match tree[self.text_of_a_form(form)] {
                Written::Elim { cases, .. } => (tree[cases][k as usize].body, false),
                _ => unreachable!("an elim"),
            },
        }
    }

    /// The form with no subject that is all of this body.
    fn bare_elim(&self, mut body: TmId) -> Option<TmId> {
        let tree = self.tree;
        while let Written::Lam(xs, inner) = tree[body]
            && tree[xs]
                .iter()
                .all(|x| matches!(x, LamBinder::Implicit(..)))
        {
            body = inner;
        }
        matches!(tree[body], Written::Elim { subject: None, .. }).then_some(body)
    }

    pub fn no_clause_is_noted(&self) -> bool {
        self.matches.clauses.noted.is_empty()
    }

    /// Nothing of the group is admitted, so no clause is checked.
    pub fn forget_the_clauses(&mut self) {
        self.matches.clauses.noted.clear();
    }

    pub fn nothing_is_read_again(&self) -> bool {
        self.matches.again.is_empty()
    }

    /// The cases of the local forms that have been read, and then each body once more.
    pub fn check_forms(&mut self) -> Res {
        let mine = |it: &mut Rc<Noted>| matches!(it.whose, Whose::Form(..));
        let mut all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
        self.but_the_tall(&mut all);
        self.hold_forms(all, false)?;
        let first = self.first_readings(&|_, _| true);
        self.read_again(first)
    }

    fn hold_forms(&mut self, mut all: Vec<Rc<Noted>>, owed: bool) -> Res {
        let function = |it: &Rc<Noted>| match it.whose {
            Whose::Form(form, _, c) => (
                form,
                c.map(|c| {
                    self.m.data(self.m.con_ref(c).data).cons[self.m.con_ref(c).at as usize].sort
                }),
            ),
            Whose::Function(..) => unreachable!("a form"),
        };
        all.sort_by_key(function);
        for cases in all.chunk_by(|a, b| function(a).0 == function(b).0) {
            self.each_case_is_there(function(&cases[0]).0, cases)?;
        }
        for cases in Vec::from_iter(all.chunk_by(|a, b| function(a) == function(b))) {
            let (Whose::Form(form, _, cases_of), cx) = (cases[0].whose, cases[0].outer) else {
                unreachable!("a form")
            };
            let levels = Vec::from_iter(cases[0].functions.iter().map(|it| it.1));
            let (value, ty, opens) = self.function_of_a_form(form, cases_of, cx, &levels);
            let inner = self.define(cx, Called::Hint(Name(0)), ty, value);
            self.hold(cases, inner, &[], cx.depth(), (opens, owed))?;
        }
        Ok(())
    }

    pub fn all_clauses_are_checked(&self) -> Res {
        match self.matches.clauses.noted.first() {
            Some(it) if self.mode.ask == Asked::Whole && !self.guessing => {
                Err(Finding::internal(it.at, "a clause was not checked"))
            }
            _ => Ok(()),
        }
    }

    /// The kernel's refusal of a definition, told of the first clause whose body it refuses in the same way.
    pub fn at_its_clause(&mut self, no: Finding) -> Finding {
        if !self.matches.clauses.refused || crate::drive::at_a_limit(&no) {
            return no;
        }
        let all = std::mem::take(&mut self.matches.clauses.noted);
        let found = all.iter().find_map(|it| {
            let levels = Vec::from_iter(it.functions.iter().map(|f| f.1));
            let (ty, body) = (self.quote(it.cx, it.against), self.m.zonk(it.cx.k, it.body));
            let body = self.one_side(body, it.cx.depth(), &levels, false);
            let refused = self
                .ask_kernel(it.cx, About::Clause, &[ty, body], (&[], &[]), it.at)
                .err();
            refused.filter(|its| its.kind() == no.kind())
        });
        found.unwrap_or(no)
    }

    fn is_a_whole_body(&mut self, e: TmId) -> bool {
        let tree = self.tree;
        let all = self.matches.clauses.whole_bodies.get_or_insert_with(|| {
            let clauses = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
                DeclKind::Function { clauses, .. } => &tree[clauses],
                _ => &[],
            });
            let (mut work, mut all) = (Vec::from_iter(clauses.map(|c| c.body)), Set::default());
            while let Some(t) = work.pop() {
                match tree[t] {
                    Written::Lam(xs, body)
                        if tree[xs]
                            .iter()
                            .all(|x| matches!(x, LamBinder::Implicit(..))) =>
                    {
                        work.push(body)
                    }
                    Written::Elim {
                        subject: None,
                        cases,
                        ..
                    } if all.insert(t) => work.extend(tree[cases].iter().map(|c| c.body)),
                    _ => {}
                }
            }
            all
        });
        all.contains(&e)
    }

    /// A number for a local form, whose cases are to be checked.
    pub fn form_to_check(
        &mut self,
        e: TmId,
        text: &mut Text,
        cases: &Function<K>,
        subject: Option<Val>,
        goal: Val,
        opens: usize,
    ) -> u32 {
        let form = self.matches.clauses.forms.len() as u32;
        for (clause, it) in text.clauses.iter_mut().zip(&cases.clauses) {
            clause.whose = (it.body == Body::Term).then_some(Whose::Form(form, it.id.0, None));
        }
        let flat = self.is_flat(e, text, cases, subject, goal, opens).is_some();
        let around = self.ambient(text.outer).form;
        self.matches.clauses.forms.push(Form {
            e,
            goal,
            opens,
            flat,
            around,
            tm: Tm(0),
        });
        form
    }

    /// Whether the form is the kernel's own rule, and stands for no clauses.
    fn is_flat(
        &mut self,
        e: TmId,
        text: &Text,
        cases: &Function<K>,
        subject: Option<Val>,
        goal: Val,
        opens: usize,
    ) -> Option<()> {
        let flat = |c: &Clause<K>| match &c.explicit[0] {
            Pat::Con {
                explicit, named, ..
            } => explicit
                .iter()
                .chain(named.iter().map(|it| &it.pat))
                .all(Pat::is_solved),
            _ => false,
        };
        (cases.clauses.iter().all(flat) && !self.is_a_whole_body(e)).then_some(())?;
        let (mut cx, mut matched) = (text.outer.k, subject.unwrap_or(goal));
        for k in (0..=opens).rev().filter(|_| subject.is_none()) {
            let pi =
                Some(self.m.force(matched)).filter(|&pi| self.m.kind_of(pi) == Some(Kind::Pi))?;
            let (dom, x);
            dom = self.m.pi_dom(pi);
            (cx, x) = self.m.assume(cx, dom);
            matched = if k == 0 { dom } else { self.m.pi_cod(pi, x) };
        }
        let matched = self.m.force(matched);
        let indexed =
            self.m.kind_of(matched) == Some(Kind::Data) && !self.m.indices(matched).is_empty();
        (!indexed || text.under_a_motive.is_some()).then_some(())
    }

    /// It is compiled, and not the kernel's own rule.
    pub fn is_compiled(&self, whose: Option<Whose>) -> bool {
        match whose {
            Some(Whose::Form(form, ..)) => !self.matches.clauses.forms[form as usize].flat,
            whose => whose.is_some(),
        }
    }

    fn text_of_a_form(&self, form: u32) -> TmId {
        self.matches.clauses.forms[form as usize].e
    }

    /// The text stands in a case of a form that is written in `e`.
    pub fn in_a_case_within(&self, cx: Cx, e: TmId) -> bool {
        let form = self.ambient(cx).form.checked_sub(1);
        form.is_some_and(|it| {
            self.find_text(e, |t| t == self.text_of_a_form(it))
                .is_some()
        })
    }

    pub fn compiled_form(&mut self, form: u32, tm: Tm) {
        self.matches.clauses.forms[form as usize].tm = tm;
    }

    /// The text beneath is a case of this form.
    pub fn beneath_a_form(&mut self, cx: Cx, whose: Option<Whose>) -> Cx {
        let form = match whose {
            Some(Whose::Form(form, ..)) => form + 1,
            _ => 0,
        };
        self.with_ambient(cx, |it| it.form = form)
    }

    /// Of a nest the inner forms are asked of the kernel, so that a text is not asked more often than that; a note tells of the others.
    fn but_the_tall(&mut self, all: &mut Vec<Rc<Noted>>) {
        let forms = &self.matches.clauses.forms;
        let form = |it: &Noted| match it.whose {
            Whose::Form(form, ..) => form as usize,
            Whose::Function(..) => unreachable!("a form"),
        };
        let (mut asked, mut height) = (vec![false; forms.len()], vec![0; forms.len()]);
        all.iter()
            .for_each(|it| asked[form(it)] = !forms[form(it)].flat);
        for (k, it) in forms.iter().enumerate().rev() {
            height[k] += u32::from(asked[k]);
            if let Some(around) = it.around.checked_sub(1) {
                height[around as usize] = height[around as usize].max(height[k]);
            }
        }
        let tall = |k: usize| asked[k] && height[k] > NEST;
        all.retain(|it| !tall(form(it)));
        let (mut beneath, mut told) = (vec![false; forms.len()], Vec::new());
        for (k, it) in forms.iter().enumerate() {
            let around = it.around.checked_sub(1).map(|it| it as usize);
            beneath[k] = around.is_some_and(|it| beneath[it] || tall(it));
            told.extend((tall(k) && !beneath[k]).then_some(it.e));
        }
        told.sort_unstable();
        told.dedup();
        (told.into_iter())
            .for_each(|e| self.note(self.tree.at(e), NoteKind::NestNotChecked, Vec::new()));
    }

    /// The forms in a call's entries are held before the entries' blanks go; their equations are owed, as text that is dropped is.
    pub fn owe_forms(&mut self, here: &dyn Fn(&Self, Cx) -> bool) -> Res {
        let all = std::mem::take(&mut self.matches.clauses.noted).into_iter();
        let waits = |el: &Self, on| matches!(on, On::Blank(b) if el.role(b) == StandIn);
        let built =
            |it: &Rc<Noted>| here(self, it.outer) && self.form_names(it, &waits) == Some(false);
        let (these, others) = all.partition(built);
        self.matches.clauses.noted = others;
        self.hold_forms(these, true)?;
        let first = self.first_readings(here);
        self.read_again(first)
    }

    /// A form in which a check waits for what goes with a call has no term to state.
    pub fn forms_go_with(&mut self, gone: &[On], here: &dyn Fn(&Self, Cx) -> bool) {
        let all = std::mem::take(&mut self.matches.clauses.noted).into_iter();
        let mut goes = |it: &Rc<Noted>| {
            here(self, it.outer) && self.form_names(it, &|_, on| gone.contains(&on)) == Some(true)
        };
        self.matches.clauses.noted = all.filter(|it| !goes(it)).collect();
    }

    /// Whether such a blank or level is open in the form of which this is a case. None: it is no form that has been compiled.
    fn form_names(&mut self, it: &Noted, such: &dyn Fn(&Self, On) -> bool) -> Option<bool> {
        let Whose::Form(form, ..) = it.whose else {
            return None;
        };
        let tm = Some(self.matches.clauses.forms[form as usize].tm).filter(|&it| it != Tm(0))?;
        let (tm, mut open) = (self.m.zonk(it.outer.k, tm), Vec::new());
        self.all_open(tm, &mut open);
        Some(open.into_iter().any(|on| such(self, on)))
    }

    /// The function that a form defines in `cx`, its type, and how many columns stand before the matched one.
    fn function_of_a_form(
        &mut self,
        form: u32,
        cases_of: Option<ConId>,
        cx: Cx,
        functions: &[u32],
    ) -> (Val, Val, usize) {
        let Form {
            e, goal, opens, tm, ..
        } = self.matches.clauses.forms[form as usize];
        let tm = match self.m.node(tm) {
            Node::Moved(closed, []) if cx.depth() == 0 => closed,
            Node::Moved(..) => self.m.zonk(cx.k, tm),
            _ => tm,
        };
        if let (
            Node::Let(dom, _, body),
            Written::Elim {
                subject: Some(_), ..
            },
            None,
        ) = (self.m.node(tm), self.tree[e], cases_of)
        {
            // (the body is finished under a variable, so that no solution is written as the `let`'s name)
            let bound = self.eval(cx, dom);
            let inner = self.m.assume(cx.k, bound).0;
            let (dom, body, cod) = (
                self.m.zonk(cx.k, dom),
                self.m.zonk(inner, body),
                self.m.quote(inner, goal),
            );
            let body = self.one_side(body, inner.depth, functions, false);
            let both = [
                self.mk(Node::Lam(Binder::Term, body)),
                self.mk(Node::Pi(dom, cod)),
            ];
            let [f, ty] = both.map(|t| self.eval(cx, t));
            return (f, ty, 0);
        }
        let tm = self.m.zonk(cx.k, tm);
        let tm = self.one_side(tm, cx.depth(), functions, false);
        match cases_of {
            None => (self.eval(cx, tm), goal, opens),
            Some(c) => {
                let (_, data, con, _) = self.m.con_of(c);
                let (head, steps) = self.spine(tm);
                let cases = self.stepped(
                    head,
                    &steps[..data.params.len() + data.sorts.len() + data.cons.len()],
                );
                let cases = self.eval(cx, cases);
                let f = self.m.elim_part(cases, Some(con.sort));
                let (ty, args) = self.m.function(f);
                (
                    f,
                    self.m.along(ty, args, false),
                    data.sorts[con.sort as usize].indices.len(),
                )
            }
        }
    }

    /// The clauses of the function that is the entry `head` of `cx`, with the `given` terms for the functions. They are asked together;
    /// if the answer is no yes, one by one, since a refusal and a limit are a clause's. Those of a flat form are compared here.
    fn hold(
        &mut self,
        all: &[Rc<Noted>],
        cx: Cx,
        given: &[(u32, Tm)],
        head: u32,
        (opens, owed): (usize, bool),
    ) -> Res {
        let (rows, mut equations) = (self.rows(&all[0], opens), Vec::new());
        let copied = all.iter().any(|it| !it.covers.is_empty());
        let writes = Writes::of(self, if copied { &rows } else { &[] });
        for noted in all {
            let equation = self.equation(noted, (&rows, &writes), cx, head);
            equations.push(equation.map_err(|what| Finding::internal(noted.at, what))?);
        }
        let differs = |el: &mut Self, noted: &Noted, it: &Equation| {
            let (Whose::Function(_, k) | Whose::Form(_, k, _), at) = (noted.whose, noted.at);
            let [left, right] = [it.left, it.right].map(|t| el.later(it.cx, t).into());
            let (clause, over, ty) = (
                ClauseAt {
                    id: ClauseId(k),
                    at,
                },
                Vec::new(),
                it.ty.into(),
            );
            let why = Why::ClauseNotConfirmed {
                clause,
                over,
                left,
                right,
                ty,
            };
            let failed = Failed::new(why, Label::empty(Of::Clauses), at, it.cx);
            let mut text = Text::aside(at, noted.outer);
            match noted.whose {
                Whose::Function(d, _) => text.members = vec![(d, el.m.type_at(cx.k, head))],
                Whose::Form(form, ..) => {
                    (text.local, text.at) = (true, el.tree.at(el.text_of_a_form(form)))
                }
            }
            Err(Judge::new(el, it.cx, &text).short(failed).into())
        };
        if !self.is_compiled(Some(all[0].whose)) {
            return all.iter().zip(&equations).try_for_each(|(noted, it)| {
                let [left, right] = [it.left, it.right].map(|t| self.later(it.cx, t));
                match self.m.conv(it.cx.depth() as usize, it.ty, left, right) {
                    true => Ok(()),
                    false => differs(self, noted, it),
                }
            });
        }
        let kept = match !given.is_empty()
            && (self
                .looks
                .for_a_test(antt_tree::looks::ForATest::NoClausesKept))
            .is_none()
            && !self.looks.around().prefix.starts_with("Prim.")
        {
            true => self.keep(all, &equations, given, head)?,
            false => vec![false; all.len()],
        };
        let rest = || {
            equations
                .iter()
                .zip(&kept)
                .filter(|it| !it.1)
                .map(|it| it.0)
        };
        let from = self.in_common(rest());
        let together = equations.iter().zip(&kept).map(|it| {
            if *it.1 {
                None
            } else {
                self.by_refl(from, it.0)
            }
        });
        let together = Vec::from_iter(together);
        let first = self.matches.below.first.clone();
        let shared = self.with_values(
            cx,
            self.m.outer(rest().next().map_or(cx, |it| it.cx).k, from),
        );
        let asked = match Vec::from_iter(together.iter().flatten().copied())[..] {
            [] => None,
            [one] => Some(one),
            ref several => {
                let [low, high] = [0, 1]
                    .map(|l| self.m.level_nat(l))
                    .map(|l| self.mk(Node::Type(l)));
                let both = self.m.out().pis(&[high, high], high);
                let one = self.m.out().lams(2, low);
                let both = self.mk(Node::The(both, one));
                Some([high, self.each_holds(several, low, both)])
            }
        };
        if owed {
            let all_of_them = asked.filter(|_| together.iter().all(Option::is_some));
            let Some([ty, tm]) = all_of_them else {
                return Err(Finding::internal(
                    all[0].at,
                    "the equations of these clauses need the prelude, which is not checked yet",
                ));
            };
            self.owe_term(shared, [tm, ty], all[0].at, false);
            return Ok(());
        }
        // (behind many `let`s, the cases of a form often hold whatever their values are)
        let lets = (0..head)
            .rev()
            .filter(|&l| self.m.entry_at(cx.k, l) == Entry::Let);
        let (lets, put) = (lets.take(LETS).count(), self.looks.mark());
        if let Some(it) = asked.filter(|_| given.is_empty() && lets == LETS) {
            let (past, first) = ((head, all[0].at), (&[][..], &first[..]));
            if together.iter().all(Option::is_some)
                && self.ask_kernel_past_lets(shared, About::Clause, &it, first, past) == Ok(true)
            {
                return Ok(());
            }
            self.looks.back_to(put);
        }
        // (the limit is each clause's own)
        let alone = together.iter().flatten().count() == 1;
        let at = all[together.iter().position(Option::is_some).unwrap_or(0)].at;
        let held = match asked
            .filter(|_| alone || !self.wording)
            .map(|it| self.ask_kernel(shared, About::Clause, &it, (given, &first), at))
        {
            Some(Err(no)) if alone && (crate::drive::at_a_limit(&no) || no.is_declined()) => {
                return Err(no);
            }
            answer => answer == Some(Ok(true)),
        };
        if !held {
            self.looks.back_to(put);
        }
        for (((noted, it), asked), kept) in all.iter().zip(&equations).zip(together).zip(kept) {
            if kept || held && asked.is_some() {
                continue;
            }
            let ty = self.quote(it.cx, it.ty);
            if !self.ask_kernel(
                it.cx,
                About::Clause,
                &[ty, it.left, it.right],
                (given, &first),
                noted.at,
            )? {
                return differs(self, noted, it);
            }
        }
        Ok(())
    }

    /// How many entries their contexts have in common.
    fn in_common<'e>(&self, all: impl Iterator<Item = &'e Equation>) -> u32 {
        let common = all
            .map(|it| it.cx.k.env.list)
            .reduce(|a, b| self.m.common(a, b));
        common.map_or(0, |it| self.m.count(it))
    }

    /// The equations of recursive clauses are put as one definition (s6 §6.8). Returns which of them it holds.
    fn keep(
        &mut self,
        all: &[Rc<Noted>],
        equations: &[Equation],
        given: &[(u32, Tm)],
        head: u32,
    ) -> Res<Vec<bool>> {
        let functions = Vec::from_iter(given.iter().map(|it| it.0));
        let keeps = |it: &Equation| {
            let (ty, cube) = (self.m.force(it.ty), |l| {
                matches!(
                    self.m.entry_at(it.cx.k, l),
                    Entry::Dim | Entry::Cof | Entry::Fixed
                )
            });
            (functions.iter()).any(|l| {
                self.m
                    .terms
                    .mentions(it.right, it.cx.index(*l), it.cx.index(*l) + 1)
            }) && self.m.kind_of(ty) != Some(Kind::Ext)
                && !(0..it.cx.depth()).any(cube)
                && self.m.sort_of(it.cx.depth(), ty).level().is_ok()
        };
        let mut kept = Vec::from_iter(equations.iter().map(keeps));
        for (kept, noted) in kept.iter_mut().zip(all) {
            let (tree, (body, helpers)) = (self.tree, self.text_of(noted.whose));
            let lifts = |t| {
                matches!(tree[t], Written::Unfold(..))
                    || given.len() > 1 && matches!(tree[t], Written::Where(_))
            };
            let lifts =
                (helpers || self.group_holds(UNFOLD)) && self.find_text(body, lifts).is_some();
            *kept &= !lifts && self.bare_elim(body).is_none();
        }
        let these = || {
            equations
                .iter()
                .zip(&kept)
                .filter(|it| *it.1)
                .map(|it| it.0)
        };
        let h = given.iter().find(|it| it.0 == head).expect("given").1;
        let (Some(first), Some((h, _))) =
            (these().next(), self.m.terms.def(self.m.terms.head_of(h)))
        else {
            return Ok(vec![false; all.len()]);
        };
        let common = self.in_common(these());
        let from = (head..common)
            .find(|&l| self.m.entry_at(first.cx.k, l) == Entry::Let)
            .unwrap_or(common);
        let (mut types, mut proofs, mut labels) = (Vec::new(), Vec::new(), Vec::new());
        for (k, it) in these().enumerate() {
            let [ty, proof] = self.by_refl(from, it).expect("a Kan type");
            types.push(self.m.shift(ty, k as u32));
            proofs.push(proof);
            labels.push(self.m.out().position(k));
        }
        let labels = self.m.out().labels(&labels);
        let ty = self.mk(Node::RecTy(labels, &types));
        // (no `let` stands before the record)
        let (mut given, whole) = (given.to_vec(), first.cx.k);
        for l in self.free_in(ty).into_iter().map(|x| from - 1 - x) {
            if self.m.entry_at(first.cx.k, l) == Entry::Let {
                let (mut at, value) = (self.m.outer(whole, l), self.m.value_at(whole, l));
                at.lets = Val::NONE;
                let [ty, value] = [self.m.type_at(whole, l), value].map(|v| self.m.quote(at, v));
                given.push((l, self.mk(Node::The(ty, value))));
            }
        }
        let put = |m: &mut Machine, l| match given.iter().find(|it| it.0 == l) {
            Some(it) => Some(m.shift(it.1, from - l)),
            None => Some(m.out().var(from - 1 - l)),
        };
        let ty = self
            .m
            .moved_by(ty, [from, from, 0], &put)
            .expect("a variable of the term was given no value");
        let (cx, both) = (
            self.with_values(first.cx, self.m.outer(first.cx.k, from)),
            [ty, self.mk(Node::Rec(labels, &proofs))],
        );
        let at = all[kept.iter().position(|it| *it).expect("one")].at;
        let symbols = self.symbols(cx);
        let c = self.closing(cx, &symbols, &both, false);
        let c = c.map_err(|_| {
            Finding::internal(
                at,
                "the equations of these clauses name something that is not solved",
            )
        })?;
        let name = antt_tree::names::Made::Clauses
            .below(self.looks.name_of(Ref(Table::Def, self.m.outer_id(h.0).1)));
        let put = self.put_closed(&c, Role::Clauses, &name, at);
        self.matches.clauses.refused = false;
        match put {
            Err(no) if crate::drive::at_a_limit(&no) => Err(no),
            put => Ok(kept.into_iter().map(|it| it && put.is_ok()).collect()),
        }
    }

    /// What each clause or case writes at the columns.
    fn rows(&mut self, of: &Noted, opens: usize) -> Vec<Vec<Wanted>> {
        let tree = self.tree;
        match of.whose {
            Whose::Function(d, _) => {
                let DeclKind::Function { clauses, .. } = tree[d].kind else {
                    unreachable!("a function")
                };
                let columns = of.nodes.label.columns.len();
                let row = |c: &syntax::Clause| {
                    Left::of_a_clause(self, d, c.pats.unwrap_or_default(), columns)
                };
                tree[clauses].iter().map(row).collect()
            }
            Whose::Form(form, ..) => {
                let Written::Elim { cases, .. } = tree[self.matches.clauses.forms[form as usize].e]
                else {
                    unreachable!("an elim")
                };
                let row = |c: &syntax::Case| {
                    [vec![Wanted::Nothing; opens], vec![Wanted::Pat(c.pat)]].concat()
                };
                tree[cases].iter().map(row).collect()
            }
        }
    }

    /// `Π Δ. Id T left right` and `λ Δ. refl`, Δ being the entries from that level on; at a pretype, `left` in `T [ ⊤ ↦ right ]`.
    fn by_refl(&mut self, from: u32, it: &Equation) -> Option<[Tm; 2]> {
        let (prim, ty) = (self.looks.prim()?, self.quote(it.cx, it.ty));
        let mut both = match self.m.sort_of(it.cx.depth(), it.ty).level() {
            Ok(level) => {
                let (id, level) = (self.m.data_id(prim.id.data), self.m.levels(&[level]));
                let id = self.m.reference(Node::Data(id, 0, level));
