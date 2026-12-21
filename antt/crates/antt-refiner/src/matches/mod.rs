// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses and `elim`, by the compiler of matches: its trait `Sem` over the values.

pub mod abbrev;
mod again;
mod below;
mod blanks;
mod called;
mod calls;
mod clauses;
mod declared;
mod drive;
mod faces;
mod given;
mod heads;
mod pats;
mod scope;
mod stated;
mod subject;
mod tm;
mod told;
mod witness;

use crate::wait::On;
use crate::{Cx, El};
use antt_matches::judge::Key;
use antt_matches::sem::*;
use antt_matches::state::Trail;
use antt_matches::stop::{Stop, Stopped};
use antt_matches::text::{ClauseId, FieldLabel};
use antt_matches::why::{Fault, Invariant};
use antt_tree::{Finding, Place as At};
use antt_values::hash::Map;
use antt_values::view::Sort as Of;
use antt_values::{
    Binder, ConId, DataId, DefId, Entry, Held, Level, Levels, Name, Node, RecId, Ren, Subst, Val,
};
use std::rc::Rc;
use tm::E;

/// The family of types that cross to the compiler.
pub struct K;

/// A value, and the term of which it is the value if the author wrote it.
#[derive(Clone, Copy)]
pub struct V {
    pub val: Val,
    pub text: T,
}

impl From<Val> for V {
    fn from(val: Val) -> V {
        V { val, text: T::NONE }
    }
}

/// An emitted term (tm.rs).
#[derive(Clone, Copy, PartialEq)]
pub struct T(u32);

impl T {
    pub const NONE: T = T(0);
}

/// A binder that a match has made.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct X(u32);

pub type SortId = (DataId, u32);

impl Types for K {
    type V = V;
    type Cof = Val;
    type Sort = SortId;
    type Con = ConId;
    type Record = RecId;
    type Field = Name;
    type Meta = On;
    type At = At;
    type Clo = Val;
    type Lv = Level;
    type Tm = T;
    type Var = X;
    type Limit = ();
    type Kernel = ();
}

/// The prelude's items, by the machine's ids.
#[derive(Clone, Copy)]
pub struct Prim {
    pub id: DataId,
    pub refl: ConId,
    pub j: DefId,
    pub j_sym: DefId,
    pub unit: RecId,
}

#[derive(Default)]
pub struct State {
    store: tm::Store,
    prim: Option<Prim>,
    declared: Map<(SortId, Held), Rc<Declared<K>>>,
    /// the types of an eliminator's parameters, motives and methods
    shared: Map<DataId, Rc<[antt_values::Tm]>>,
    bodies: Map<(DefId, Levels, Option<antt_values::Tm>), (u32, antt_values::Tm)>,
    pub reach: antt_values::Reach,
    /// those that head a pattern of the group, the longest first
    named: Rc<[(antt_tree::Item, At, Rc<abbrev::Spelled>)]>,
    leaves: Vec<Rc<given::AtALeaf>>,
    /// the `elim`s with which an application, a projection or an `elim` that is checked begins
    heads: antt_values::hash::Set<antt_tree::syntax::TmId>,
    /// the forms that have waited in a recursive call
    late_forms: Vec<antt_tree::syntax::TmId>,
    /// where the group writes `_` in a pattern
    blank_patterns: Option<Rc<antt_values::hash::Set<At>>>,
    rests: Vec<(antt_values::Scope, antt_values::Tm)>,
    shared_by_clauses: stated::Shared,
    hidden: Vec<drive::Hidden>,
    unwritten: Vec<Name>,
    /// a clause was left open, with the refusal that is told if other text has decided it
    left_open: Option<Finding>,
    /// in the clause at hand a face has met a case that was left open
    case_left_open: bool,
    /// what a face waits for outside its form, the stand-in, and the refusal
    faces_wait: Vec<(On, antt_values::BlankId, Finding)>,
    spelled: Map<antt_tree::Item, Rc<abbrev::Spelled>>,
    /// the definition whose mark `pattern` is held
    marked: Option<Rc<abbrev::Spelled>>,
    /// by a substitution's number
    prepared: Map<u64, antt_values::Puts>,
    numbers: u64,
    /// those that hold something
    used: Vec<u64>,
    again: again::State,
    below: below::State,
    /// the stand-ins for subtrees whose faces are owed
    pub(crate) owed: Vec<antt_values::BlankId>,
    seen: faces::Seen,
    calls: calls::State,
    clauses: clauses::State,
}

impl State {
    pub fn calls_met(&self) -> usize {
        self.calls.mark()
    }

    /// The recursive calls that were met since, and are `gone` by text and term, tell nothing. `alone`: nothing has waited in between.
    pub fn forget_calls(
        &mut self,
        since: usize,
        alone: bool,
        gone: impl Fn(antt_tree::syntax::TmId, antt_values::Tm) -> bool,
    ) {
        self.calls.forget(since, alone, |it| gone(it.0, it.2));
    }

    pub fn carried(&self) -> (u32, u32) {
        self.clauses.carried
    }

    pub fn refused(&mut self, the_last_definition: bool) {
        self.clauses.refused = the_last_definition;
    }

    /// What a subject's name stands for outside its case.
    pub fn outside(&self, hidden: u32) -> crate::Named {
        self.hidden[hidden as usize].outside
    }

    pub fn mark(&self) -> [usize; 7] {
        let left = self.left_open.is_some().into();
        [
            self.clauses.mark(),
            self.below.mark(),
            left,
            self.again.mark(),
            self.calls.mark(),
            self.late_forms.len(),
            self.case_left_open.into(),
        ]
    }

    pub fn heads_a_check(&mut self, tree: &antt_tree::Tree, mut h: antt_tree::syntax::TmId) {
        use antt_tree::syntax::Tm::{App, Elim, Let, Proj, ProjN};
        while let App(f, _) | Proj(f, _) | ProjN(f, ..) | Let { body: f, .. } = tree[h] {
            h = f;
        }
        if let Elim { .. } = tree[h] {
            self.heads.insert(h);
        }
    }

    /// What a trial that is dropped has noted and made once goes with it.
    pub fn back_to(&mut self, [noted, made, left, read, met, late, case]: [usize; 7]) {
        self.late_forms.truncate(late);
        self.case_left_open &= case == 1;
        self.calls.back_to(met);
        self.again.back_to(read);
        self.left_open.take_if(|_| left == 0);
        self.clauses.back_to(noted);
        self.below.back_to(made);
    }
}

/// One match, or one call that is served.
pub struct Judge<'j, 'a, 'h> {
    pub el: &'j mut El<'a, 'h>,
    /// Γ and every binder that is in force
    pub cx: Cx,
    /// the faces that are assumed
    pub face: Subst,
    /// the hypotheses that are bound, entries of the match or not
    pub hypotheses: Vec<X>,
    /// the records of hypotheses
    pub records: Vec<X>,
    /// the context in which the match assumed its first face
    pub before_the_faces: Option<antt_values::Cx>,
    /// the bodies beneath are evaluated: they stand under a cube with a face, or in a case of a type with paths
    pub evaluates: bool,
    /// the first level of the match's own
    pub base: u32,
    /// by level from there on: the binder, if the match made it
    pub own: Vec<Option<X>>,
    pub text: &'j drive::Text,
    stopped: bool,
    first: Option<Stopped<K>>,
    /// what the elaborator refused in a body
    pub refusal: Option<Finding>,
    pub drive: drive::State,
    pub faces: faces::State,
    told: told::State,
    /// what is compiled, for a refusal's place
    pub functions: &'j [antt_matches::text::Function<K>],
}

impl<'j, 'a, 'h> Judge<'j, 'a, 'h> {
    pub fn new(el: &'j mut El<'a, 'h>, cx: Cx, text: &'j drive::Text) -> Self {
        Judge {
            el,
            cx,
            face: Subst::ID,
            before_the_faces: None,
            hypotheses: Vec::new(),
            records: Vec::new(),
            evaluates: false,
            base: cx.depth(),
            own: Vec::new(),
            text,
            stopped: false,
            first: None,
            refusal: None,
            drive: Default::default(),
            faces: Default::default(),
            told: Default::default(),
            functions: &[],
        }
    }

    /// After the first stop nothing is answered.
    pub fn going(&self) -> Ask<()> {
        match self.stopped {
            true => Err(Stop::made_by_the_implementation()),
            false => Ok(()),
        }
    }

    pub fn stop<R>(&mut self, why: Stopped<K>) -> Ask<R> {
        if !std::mem::replace(&mut self.stopped, true) {
            self.first = Some(why);
        }
        Err(Stop::made_by_the_implementation())
    }

    pub fn waits<R>(&mut self, on: On) -> Ask<R> {
        self.drive.waited = Some(on);
        self.stop(Stopped::waits_on(on))
    }

    /// The stop is forgotten (matches 16.6 (b)).
    pub fn go_on(&mut self) {
        (self.stopped, self.first, self.drive.waited) = (false, None, None);
    }

    /// What the elaborator says, with its refusal as a stop.
    pub fn outside<R>(&mut self, found: crate::Res<R>) -> Ask<R> {
        found.or_else(|no| {
            self.refusal.get_or_insert(no);
            self.stop(Stopped::refused_outside())
        })
    }

    pub fn broken<R>(&mut self, what: &'static str) -> Ask<R> {
        self.outside(Err(Finding::internal(self.text.at, what)))
    }

    /// None, and a stop, while they are being declared.
    pub fn prim(&mut self) -> Option<Prim> {
        if let (None, Some(prim)) = (self.el.matches.prim, self.el.looks.prim()) {
            let m = &mut *self.el.m;
            self.el.matches.prim = Some(Prim {
                id: m.data_id(prim.id.data),
                refl: m.con_id(prim.refl.data, prim.refl.con),
                j: m.def_id(prim.j),
                j_sym: m.def_id(prim.j_sym),
                unit: m.record_id(prim.unit),
            });
        }
        if self.el.matches.prim.is_none() {
            _ = self.broken::<()>("this match needs Prim, which isn't checked yet");
        }
        self.el.matches.prim
    }
}

fn vals(vs: &[V]) -> Vec<Val> {
    vs.iter().map(|v| v.val).collect()
}

impl Sem for Judge<'_, '_, '_> {
    type T = K;
    type Here = Cx;

    fn type_head_plainly(&mut self, ty: V, _: Key) -> Ask<TypeHead<K>> {
        self.type_head(ty.val)
    }
    fn value_head_plainly(&mut self, v: Typed<V>, _: Key) -> Ask<ValueHead<K>> {
        self.value_head(v)
    }
    fn neutral_plainly(&mut self, v: Typed<V>, _: Key) -> Ask<Option<Neutral<K>>> {
        self.neutral(v.value.val, true)
    }
    fn type_is_inert_plainly(&mut self, ty: V, _: Key) -> Ask<bool> {
        Ok(self.neutral(ty.val, false)?.is_some())
    }
    fn converts_plainly(&mut self, a: V, b: V, ty: V) -> Ask<bool> {
        self.converts(Some(ty.val), a.val, b.val)
    }
    fn types_convert_plainly(&mut self, a: V, b: V) -> Ask<bool> {
        self.converts(None, a.val, b.val)
    }
    fn sort(&mut self, ty: V) -> Ask<SortOf<Level>> {
        let ty = ty.val;
        self.going()?;
        let ty = self.amb(ty);
        match self.el.m.sort_of(self.cx.depth(), ty) {
            // (a function has no later text to wait for, and is not compiled at a type that is a hole)
            Of::Kan(l) if !self.text.local && self.el.m.terms.has_blank(l) => {
                match self.el.first_open(ty) {
                    Some(on @ On::Blank(_)) if !self.el.is_left_by_helpers(l) => self.waits(on),
                    _ => Ok(SortOf::Kan(l)),
                }
            }
            Of::Kan(l) => Ok(SortOf::Kan(l)),
            Of::Pre | Of::Binder => Ok(SortOf::Pretype),
            Of::Open(Some(b)) => self.waits(On::Blank(b)),
            Of::Open(None) => self.broken("the universe of a type in this match isn't known"),
        }
    }
    fn compares_with_a_copy(&mut self, does: bool) {
        self.el.m.reads_empty_types = does;
    }
    fn one_element_plainly(&mut self, ty: V) -> Ask<bool> {
        self.one_element(ty.val)
    }
    fn lv_absorbs(&mut self, big: Level, small: Level) -> Ask<bool> {
        self.going()?;
        let [big, small] = [big, small].map(|l| self.el.m.solved_level(l));
        Ok(self.el.m.level_max(big, small) == big)
    }
    fn dims_equal(&mut self, a: V, b: V) -> Ask<bool> {
        self.going()?;
        Ok(self.amb(a.val) == self.amb(b.val))
    }
    /// The value does not name these binders, as it is spelled.
    fn surely_free_of(&mut self, v: V, seg: &Segment<K>, _: Key) -> bool {
        self.is_free_of(v.val, seg)
    }
    fn a_call_may_keep(&mut self) -> bool {
        self.may_keep()
    }

    fn fresh(&mut self, ty: V, hint: Hint<K>) -> (X, V) {
        let new = self.binder(ty.val, hint);
        match hint {
            Hint::Hypothesis(_) => self.hypotheses.push(new.0),
            Hint::Below => self.records.push(new.0),
            _ => {}
        }
        new
    }
    fn fresh_dims(&mut self, hints: &[Hint<K>]) -> Vec<(X, V)> {
        hints
            .iter()
            .map(|&it| self.binder(Val::INTERVAL, it))
            .collect()
    }
    fn scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let (cx, state) = (self.cx, &self.el.matches);
        let outer = (self.face, self.before_the_faces, self.evaluates);
        let (made, used) = (state.numbers, state.used.len());
        let (witnessed, hypotheses) = (self.drive.witnessed.len(), self.hypotheses.len());
        let found = f(self);
        self.hypotheses.truncate(hypotheses);
        self.drive.witnessed.truncate(witnessed);
        self.cx = cx;
        (self.face, self.before_the_faces, self.evaluates) = outer;
        self.own.truncate((cx.depth() - self.base) as usize);
        let state = &mut self.el.matches;
        for k in state.used.split_off(used) {
            match k <= made {
                true => state.used.push(k),
                false => _ = state.prepared.remove(&k),
            }
        }
        found
    }
    fn assume(&mut self, face: Val) -> Ask<bool> {
        self.going()?;
        if self.drive.dry || !self.text.local && self.el.reads_blanks(self.cx) {
            return Ok(false);
        }
        let face = self.amb(face);
        let mut clauses = self.el.m.clauses(face);
        match (clauses.next(), clauses.next()) {
            (None, _) => Ok(false),
            (Some(s), None) => {
                self.before_the_faces.get_or_insert(self.cx.k);
                self.cx = self.el.face(self.cx, s);
                self.face = self.el.m.compose(self.face, s);
                Ok(true)
            }
            _ => self.stop(Stopped::internal(Fault::StateBroken {
                invariant: Invariant::Telescope,
                state: Vec::new(),
            })),
        }
    }
    fn a_face_check_waits(&mut self, face: Val, found: V, demanded: V, goal: V, at: At) -> Waited {
        self.face_check_waits(face, found, demanded, goal, at)
    }
    fn the_faces_of_a_node<R>(&mut self, checks: impl FnOnce(&mut Self) -> R) -> (R, bool) {
        let outer = self.el.open_a_guard();
        self.faces.waits.clear();
        let found = checks(self);
        self.faces.owed = self.el.close_run(outer);
        (found, self.faces.owed.is_some())
    }
    fn stands_for_what_is_owed(
        &mut self,
        whole: T,
        ty: T,
        above: (&[X], &Trail<K>),
        at: At,
    ) -> Ask<T> {
        self.stands_for(whole, ty, above, at)
    }

    fn copy(&mut self, seg: &Segment<K>) -> Ask<Copied<K>> {
        self.going()?;
        let (mut rho, mut entries) = (self.numbered(Vec::new()), Vec::new());
        for entry in &seg.entries {
            entries.push(match entry {
                SegEntry::Variable(was) => {
                    let ty = self.moved(was.ty.val, &rho).into();
                    let new = Bound::fresh(self, ty, Hint::Like(was.var));
                    rho = rho.and(was.var, new.value);
                    SegEntry::Variable(new)
                }
                SegEntry::Cube(dims) => {
                    let mut new = Vec::new();
                    for was in dims {
                        new.push(self.binder(Val::INTERVAL, Hint::Like(was.0)));
