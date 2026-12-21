// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core matches on, and what it builds values and terms with.

use crate::data::ConInfo;
use crate::globals::*;
use crate::held::Held;
use crate::limit::Limit;
use crate::machine::Machine;
use crate::scope::{Entry, Scope};
use crate::term::{self, Binder, BlankId, Builder, Labels, Level, Levels, Name, Node, Terms, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// The outermost form of a value as it stands: nothing is computed to give it. Where no parts are given, `Kind` lays them out.
#[derive(Clone, Copy, Debug)]
pub enum View<'h> {
    /// `NONE` or `DEAD`
    Nothing,
    Nat(u64),
    Big,
    Char(u32),
    Str,
    Zero,
    One,
    Dim(Atom),
    Star,
    Interval,
    CofSort,
    Top,
    Bot,
    CofVar(Atom),
    Symbol(SymId),
    Eq(Val, Val),
    And(Val, Val),
    Or(Val, Val),
    ProofSort(Val),
    /// not read through solutions: `solved_level`
    Type(Level),
    /// closures: `scope_of` has their environment
    Pi(Tm, Tm),
    RecTy(Labels, &'h [Tm]),
    Ext(u32, Tm, &'h [[Tm; 2]]),
    /// a λ as it was written
    Lam(Binder, Tm),
    /// any other function that is no neutral: a line, a partial element, cases, a constant short of arguments
    Function,
    /// parameters, then indices
    Data(DataId, u32, Lenv, Run<'h>),
    Record(RecId, Lenv, Run<'h>),
    Con(ConId, Run<'h>),
    /// parameters, fields, dimensions
    PathCon(ConId, Lenv, Run<'h>),
    Rec(Labels, Run<'h>),
    /// a function of the dimension
    ExtLam(Val),
    /// A, φ, a partial element
    Sub(Val, Val, Val),
    InS(Val),
    /// V, VIn, Box, HComType, FHCom, FCoe
    Cube(Kind),
    Var(u32),
    Blank(BlankId, Scope),
    /// an axiom, or a sealed constant outside its face
    Rigid(DefId, Lenv, Run<'h>),
    /// a definition, folded
    Call(DefId, Lenv, Run<'h>),
    // Eliminations, stuck (`Val::stuck`) or waiting (`Val::waits`).
    App(Val, Run<'h>),
    Proj(Val, Name),
    ExtApp(Val, Run<'h>),
    OutS(Val),
    /// sort, scrutinee, cases (`elim_part` spells them out), indices
    Elim(u32, Val, Val, Run<'h>),
    /// VProj, Cap, and coercions and compositions that are stuck or put off
    Kan(Kind),
    /// a computation put off: `open`
    Lazy,
}

/// What a type is a type of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Kan(Level),
    Pre,
    /// 𝕀, 𝔽 or a sort of proofs
    Binder,
    /// not known yet
    Open(Option<BlankId>),
}

impl Sort {
    /// Err: it hangs on this blank; or there is none.
    pub fn level(self) -> Result<Level, Option<BlankId>> {
        match self {
            Sort::Kan(l) => Ok(l),
            Sort::Open(on) => Err(on),
            Sort::Pre | Sort::Binder => Err(None),
        }
    }
}

/// How a piece of work ended short of its result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stopped {
    Limit(Limit),
    /// an ill-typed value was met, or the code is wrong
    Broke,
}

impl Stopped {
    /// Unwinds further.
    pub fn go_on(self) -> ! {
        match self {
            Stopped::Limit(it) => crate::limit::limit(it),
            Stopped::Broke => resume_unwind(Box::new(())),
        }
    }
}

impl Terms {
    /// Of a reference: its levels.
    pub fn levels_at(&self, t: Tm) -> Option<Levels> {
        match self.node(t) {
            Node::Def(_, ls) | Node::Record(_, ls) | Node::PathCon(_, ls) => Some(ls),
            Node::Data(_, _, ls) | Node::Elim(_, _, ls, ..) => Some(ls),
            _ => None,
        }
    }

    /// What an application, projection, path application or `out` eliminates.
    #[inline]
    pub fn eliminated(&self, t: Tm) -> Option<Tm> {
        match self.node(t) {
            Node::App(it, _) | Node::Proj(it, _) | Node::ExtApp(it, _) | Node::OutS(it) => Some(it),
            _ => None,
        }
    }

    /// The head under all applications.
    pub fn head_of(&self, mut t: Tm) -> Tm {
        while let Some((f, _)) = self.app(t) {
            t = f;
        }
        t
    }
}

impl<'h> Machine<'h> {
    #[inline]
    pub fn view(&self, v: Val) -> View<'h> {
        use View::*;
        let p = |k| self.part(v, k);
        let from = |k| self.words_of(v).from(k);
        let lv = || Lenv::of(self.part(v, 0));
        let n = v.number();
        match v.tag() {
            Tag::Nat => return Nat(v.0 >> 1),
            Tag::Dim => {
                return v
                    .atom()
                    .map_or(if v == Val::ZERO { Zero } else { One }, Dim);
            }
            Tag::Con0 => return Con(ConId(v.payload() as u32), Run::EMPTY),
            Tag::Imm => {
                return match v.payload() & 15 {
                    1 => Star,
                    2 => Interval,
                    3 => CofSort,
                    4 => Top,
                    5 => Bot,
                    6 => Type(Level(n)),
                    7 => CofVar(n),
                    8 => Symbol(SymId(n)),
                    9 => Char(n),
                    _ => Nothing,
                };
            }
            _ => {}
        }
        let header = self.header(v);
        let aux = header.aux();
        match header.kind() {
            Kind::Var => Var(aux),
            Kind::Blank => Blank(BlankId(aux), self.place_of(v)),
            Kind::Rigid => Rigid(DefId(aux), lv(), from(1)),
            Kind::Call | Kind::Op => Call(DefId(aux), lv(), from(1)),
            Kind::App => App(p(0), from(1)),
            Kind::Proj => Proj(p(0), Name(aux)),
            Kind::ExtApp => ExtApp(p(0), from(1)),
            Kind::OutS => OutS(p(0)),
            Kind::Elim => Elim(aux, p(0), p(1), from(2)),
            Kind::Con => Con(ConId(aux), from(0)),
            Kind::Rec => Rec(Labels(aux), from(0)),
            Kind::Data => Data(DataId(aux), (p(1).0 >> 1) as u32, lv(), from(2)),
            Kind::Record => Record(RecId(aux), lv(), from(1)),
            Kind::PathCon => PathCon(ConId(aux), lv(), from(1)),
            Kind::Pi | Kind::RecTy | Kind::Ext | Kind::Clo => match self.terms.node(Tm(aux)) {
                Node::Pi(a, b) => Pi(a, b),
                Node::RecTy(labels, fields) => RecTy(labels, fields),
                Node::Ext(n, family, faces) => Ext(n, family, faces),
                Node::Lam(binder, body) => Lam(binder, body),
                _ => unreachable!(),
            },
            Kind::Thunk | Kind::Moved | Kind::Put => Lazy,
            Kind::Big => Big,
            Kind::Str => Str,
            Kind::ExtLam => ExtLam(p(0)),
            Kind::Sub => Sub(p(0), p(1), p(2)),
            Kind::InS => InS(p(0)),
            Kind::ProofSort => ProofSort(p(0)),
            Kind::CofEq => Eq(p(0), p(1)),
            Kind::CofAnd => And(p(0), p(1)),
            Kind::CofOr => Or(p(0), p(1)),
            kind if v.tag() == Tag::Lam => {
                _ = kind;
                Function
            }
            kind if v.neutral() => Kan(kind),
            kind => Cube(kind),
        }
    }

    /// Panics unless `v` is an object of such a kind.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn assert_kind(&self, v: Val, is: impl FnOnce(Kind) -> bool) {
        let kind = self.kind_of(v);
        assert!(kind.is_some_and(is), "a value of another kind: {kind:?}");
    }

    /// `assert_kind` in test builds alone, for places where it would cost too much.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn assert_kind_in_tests(&self, v: Val, is: impl FnOnce(Kind) -> bool) {
        if crate::hold::HOLDS {
            self.assert_kind(v, is)
        }
    }

    /// The text of a closure.
    #[inline]
    #[track_caller]
    pub fn text_in(&self, v: Val) -> Tm {
        self.assert_kind(v, Kind::is_closure);
        Tm(self.aux(v))
    }

    /// Its text is `aux`, and `scope_of` has its environment.
    pub fn is_closure(&self, v: Val) -> bool {
        self.kind(v).is_closure()
    }

    /// Its part 0 is levels and symbols.
    pub fn has_lenv(&self, v: Val) -> bool {
        use Kind::*;
        self.is_closure(v)
            || matches!(
                self.kind(v),
                ElimPart | DataPart | RecordPart | PathConPart | Data | Record | PathCon
            )
            || matches!(self.kind(v), Rigid | Call | Op)
    }

    /// An elimination of part 0.
    #[inline]
    pub fn is_frame(&self, v: Val) -> bool {
        v.neutral() && self.kind(v).tag() == Tag::Flex
    }

    /// What the frames of a neutral stand on.
    pub fn principal_of(&mut self, start: Val) -> Val {
        let (mut v, mut walked) = (start, 0);
        while self.is_frame(v) {
            walked += 1;
            let known = (walked > 4).then(|| self.conv.heads.get(v, v));
            // (on a blank that has moved on it may compute)
            let known = known.flatten().filter(|&head| self.peek(head) == head);
            v = known.unwrap_or_else(|| self.open(self.part(v, 0)));
        }
        self.meter.tick(walked / 4);
        // (a pile grows by a few frames at a time, and is read from the top down)
        let (head, mut v) = (v, start);
        for k in 1..if walked > 32 { walked } else { 0 } {
            if k <= 8 || k % 8 == 0 {
                self.conv.heads.put(v, v, head);
            }
            v = self.open(self.part(v, 0));
        }
        head
    }

    /// Through what waits, up to a folded call (perhaps under frames) or a head form.
    pub fn to_call(&mut self, mut v: Val) -> Val {
        loop {
            v = self.open(v);
            let folded = |m: &mut Self| m.principal_of(v).tag() == Tag::Call;
            if !v.waits() || v.tag() != Tag::Cell && folded(self) {
                return v;
            }
            v = self.step(v);
        }
    }

    /// The sort of a type whose variables are below `depth`.
    pub fn sort_of(&mut self, depth: u32, ty: Val) -> Sort {
        let ty = if self.kind_of(ty) == Some(Kind::Thunk) {
            self.uncover(ty)
        } else {
            ty
        };
        let stated = match self.as_applied(ty) {
            Some((f, args)) => self.along(self.part(f, 1), args, false),
            None if self.away(ty).is_some() => self.blank_type(ty),
            None => Val::NONE,
        };
        if let Some(l) = self.force(stated).as_universe() {
            return Sort::Kan(self.solved_level(l));
        }
        let ty = self.open(ty);
        if !matches!(ty.tag(), Tag::Pi | Tag::Obj) {
            return self.sort_anew(depth, ty);
        }
        // (what turns on a blank holds until one is solved)
        let (lasting, now) = ([ty.0, 0], [ty.0, u64::from(self.moves()) + 1]);
        let known = match self.blanks.sorts.get(lasting) {
            0 if ty.meta() => self.blanks.sorts.get(now),
            known => known,
        };
        match known {
            0 => {}
            1 => return Sort::Pre,
            2 => return Sort::Open(None),
            l if l >> 32 == 0 => return Sort::Kan(Level(l as u32)),
            b => return Sort::Open(Some(BlankId(b as u32))),
        }
        let sort = self.sort_anew(depth, ty);
        let kept = match sort {
            Sort::Binder => 0,
            Sort::Pre => 1,
            Sort::Open(None) => 2,
            Sort::Kan(l) => l.0.into(),
            Sort::Open(Some(b)) => 1 << 32 | u64::from(b.0),
        };
        let lasts = match sort {
            Sort::Kan(l) => !self.terms.has_blank(l),
            Sort::Open(_) => false,
            _ => true,
        };
        (self.blanks.sorts).put(if lasts || !ty.meta() { lasting } else { now }, kept);
        sort
    }

    /// A subtype, or a Π with one, or over 𝕀, 𝔽 or a proof.
    pub fn is_pretype(&mut self, depth: u32, ty: Val) -> bool {
        let ty = self.open(ty);
        if ty.tag() != Tag::Pi {
            return self.kind_of(ty) == Some(Kind::Sub);
        }
        let key = [
            ty.0,
            1 << 32 | u64::from(if ty.meta() { self.moves() } else { 0 }),
        ];
        if let known @ 1.. = self.blanks.sorts.get(key) {
            return known == 1;
        }
        self.deeper();
        let dom = self.pi_dom(ty);
        let dom = self.open(dom);
        let (class, x) = self.variable(depth, dom);
        let is = class != Entry::Var || self.is_pretype(depth, dom) || {
            let cod = self.pi_cod(ty, x);
            self.is_pretype(depth + 1, cod)
        };
        self.blanks.sorts.put(key, 2 - u64::from(is));
        is
    }

    /// The element, which is closed, of a record type all of whose fields have just one, or of a function type into such.
    pub fn only_element(&mut self, depth: u32, ty: Val) -> Option<Tm> {
        self.meter.probe();
        let ty = self.force(ty);
        if !matches!(
            self.kind_of(ty),
            Some(Kind::Pi | Kind::Record | Kind::RecTy)
        ) {
            return None;
        }
        let key = [
            ty.0,
            2 << 32 | u64::from(if ty.meta() { self.moves() } else { 0 }),
        ];
        if let known @ 1.. = self.blanks.sorts.get(key) {
            return (known > 1).then_some(Tm(known as u32));
        }
        self.deeper();
        let one = self.element_anew(depth, ty);
        self.blanks.sorts.put(key, one.map_or(1, |t| t.0.into()));
        one
    }

    fn element_anew(&mut self, depth: u32, ty: Val) -> Option<Tm> {
        if ty.tag() == Tag::Pi {
            let dom = self.pi_dom(ty);
            let (class, x) = self.variable(depth, dom);
            let binder = match class {
                Entry::Var => Binder::Term,
                Entry::Dim => Binder::Dim,
                Entry::Cof => Binder::Cof,
                _ => return None,
            };
            let cod = self.pi_cod(ty, x);
            let body = self.only_element(depth + 1, cod)?;
            return Some(self.out().mk(Node::Lam(binder, body)));
        }
        let (mut terms, mut values) = (Vec::new(), Vec::new());
        for k in 0..self.tele(ty, crate::cube::FIELDS).len() {
            let field = self.entry_type(ty, crate::cube::FIELDS, k, |_, j| values[j]);
            terms.push(self.only_element(depth, field)?);
            values.push(self.closed(Lenv::NONE, terms[k]));
        }
        let labels = self.labels(ty);
        Some(self.out().mk(Node::Rec(labels, &terms)))
    }

    /// A number that equal values share, of a value that is made of declared types, constructors and variables that are read.
    pub fn print_of(&mut self, v: Val) -> Option<u64> {
        let v = self.open(v);
        let front = match self.view(v) {
            _ if matches!(v.tag(), Tag::Nat | Tag::Con0) => return Some(v.0),
            View::Var(l) => {
                let ty = self.open(self.part(v, 0));
                return (ty.tag() == Tag::Data || ty.as_universe().is_some()).then_some(l.into());
            }
            View::Con(c, x) if c.0 == self.zero.0 + 1 && self.open(x.get(0)).tag() == Tag::Nat => {
                return None;
            }
            View::Con(..) => 0,
            View::Data(..) | View::Record(..) => 1,
            _ => return None,
        };
        let key = [
            v.0,
