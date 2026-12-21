// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms of the cube: how they evaluate, and the rules that need no look at a type's former. The type of a neutral.

use crate::globals::{ConId, DataId, DefId, RecId};
use crate::kan::Rule;
use crate::machine::Machine;
use crate::term::{Labels, Name, Node, Tm};
use crate::value::*;

/// Which telescope of a type is meant: a constructor's fields by its place, or one of these.
pub const FIELDS: u32 = u32::MAX - 1;
pub const INDICES: u32 = u32::MAX;
const RECORDS: &[Kind] = &[Kind::RecTy, Kind::Record];
pub const SORTS: &[Kind] = &[Kind::Data, Kind::DataPart];

impl<'h> Machine<'h> {
    /// A dimension or a cofibration. A large text is evaluated once for all its mentions.
    fn atomic(&mut self, env: Env, t: Tm) -> Val {
        let v = match self.terms.node(t) {
            Node::Zero => return Val::ZERO,
            Node::One => return Val::ONE,
            _ if self.terms.weight(t) < u8::MAX => self.eval(env, t),
            _ => self.close(Kind::Thunk, env, t),
        };
        self.force(v)
    }

    fn dimension(&mut self, env: Env, t: Tm) -> Val {
        let r = self.atomic(env, t);
        assert!(r.tag() == Tag::Dim);
        r
    }

    pub(crate) fn cofibration(&mut self, env: Env, t: Tm) -> Val {
        let c = self.atomic(env, t);
        assert!(self.is_cof(c));
        c
    }

    fn holds(&mut self, env: Env, t: Tm) -> bool {
        match self.terms.node(t) {
            Node::Eq(r, s) => self.dimension(env, r) == self.dimension(env, s),
            _ => self.cofibration(env, t) == Val::TOP,
        }
    }

    /// The body of the first face that holds.
    fn first_face(&mut self, env: Env, faces: &[[Tm; 2]]) -> Option<Val> {
        self.meter.many(faces.len());
        let [_, body] = faces.iter().find(|f| self.holds(env, f[0]))?;
        Some(self.eval(env, *body))
    }

    /// A function of the dimension; of `z. f z`, f.
    fn short_line(&mut self, env: Env, t: Tm) -> Val {
        if let Node::App(f, &[z]) = self.terms.node(t)
            && let (Node::Var(f @ 1..), Node::Var(0)) = (self.terms.node(f), self.terms.node(z))
        {
            return self.fetch(env, f - 1);
        }
        self.line(env, t)
    }

    /// The text under the first face that holds; if none does, pushes each face that can, with its line or partial element.
    fn push_faces(
        &mut self,
        env: Env,
        faces: impl Iterator<Item = [Tm; 2]>,
        lines: bool,
    ) -> Option<Tm> {
        let mark = self.sp;
        self.meter.many(faces.size_hint().0);
        for [face, body] in faces {
            match self.cofibration(env, face) {
                Val::TOP => {
                    self.sp = mark;
                    return Some(body);
                }
                Val::BOT => {}
                face => {
                    self.push(face);
                    self.push(Val::nat(body.0.into()));
                }
            }
        }
        for at in (mark + 1..self.sp).step_by(2) {
            let body = Tm((self.slot(at).get() >> 1) as u32);
            let body = if lines {
                self.short_line(env, body)
            } else {
                self.delay(env, body)
            };
            self.slot(at).set(body.0);
        }
        None
    }

    /// Every node from `Interval` to `VProj` but `Ext`, and `Prim`.
    pub fn eval_cube(&mut self, env: Env, t: Tm) -> Val {
        let mark = self.sp;
        match self.terms.node(t) {
            Node::Interval => Val::INTERVAL,
            Node::CofSort => Val::COF_SORT,
            Node::Zero => Val::ZERO,
            Node::One => Val::ONE,
            Node::Top => Val::TOP,
            Node::Bot => Val::BOT,
            Node::Star => Val::STAR,
            Node::Sym(p) if self.symbol_holds(env.lv.held(), p) => Val::TOP,
            Node::Sym(p) => Val::imm(Imm::Symbol, p.0),
            Node::Eq(r, s) => {
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                self.cof_eq(r, s)
            }
            node @ (Node::And(a, b) | Node::Or(a, b)) => {
                let (a, b) = (self.cofibration(env, a), self.cofibration(env, b));
                match node {
                    Node::And(..) => self.cof_and(a, b),
                    _ => self.cof_or(a, b),
                }
            }
            Node::PrfSort(c) => {
                let c = self.cofibration(env, c);
                self.mk(Kind::ProofSort, 0, [c])
            }
            Node::ExtLam(body) => {
                let line = self.line(env, body);
                self.mk(Kind::ExtLam, 0, [line])
            }
            Node::ExtApp(e, rs) => {
                let e = self.eval(env, e);
                for &r in rs {
                    let r = self.dimension(env, r);
                    self.push(r);
                }
                self.ext_app(e, self.pushed(mark), Val::NONE)
            }
            Node::Sub(a, c, u) => {
                let parts = [
                    self.later(env, a),
                    self.cofibration(env, c),
                    self.delay(env, u),
                ];
                self.mk(Kind::Sub, 0, parts)
            }
            Node::InS(x) => {
                let x = self.later(env, x);
                self.mk(Kind::InS, 0, [x])
            }
            Node::OutS(x) => {
                let x = self.eval(env, x);
                self.out_s(x)
            }
            Node::Sys(faces) => self
                .first_face(env, faces)
                .expect("a face of the system holds"),
            node @ (Node::Coe([r, s, a, x])
            | Node::FCoe([r, s, a, x])
            | Node::TCoe([r, s, a, x], _)) => {
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                if r == s {
                    return self.later(env, x);
                }
                let (line, x) = (self.short_line(env, a), self.later(env, x));
                match node {
                    Node::Coe(_) => self.coe(r, s, line, x),
                    Node::TCoe(_, ix) => {
                        let indices = self.values(crate::eval::Args::Terms(env, ix));
                        self.tcoe(r, s, line, indices, x)
                    }
                    _ => self.fcoe(r, s, line, x),
                }
            }
            node @ (Node::HCom([r, s, a, x], tubes) | Node::Cap([r, s, a, x], tubes)) => {
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                if r == s {
                    return self.eval(env, x);
                }
                match (node, self.push_faces(env, tubes.iter().copied(), true)) {
                    (Node::HCom(..), Some(tube)) => {
                        let env = self.on_top(env, t);
                        let env = self.bind(env, s);
                        self.eval(env, tube)
                    }
                    (_, Some(tube)) => {
                        let (line, x) = (self.short_line(env, tube), self.later(env, x));
                        self.coe(s, r, line, x)
                    }
                    _ => {
                        let (a, x) = (self.later(env, a), self.later(env, x));
                        match node {
                            Node::HCom(..) => self.hcom(r, s, a, x, self.pushed(mark)),
                            _ => self.cap(r, s, a, self.pushed(mark), x),
                        }
                    }
                }
            }
            Node::Box([r, s, _, cap], sides) => {
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                if let Some(side) = self.push_faces(env, sides.iter().map(|x| [x[0], x[2]]), false)
                {
                    return self.eval(env, if r == s { cap } else { side });
                }
                let cap = self.later(env, cap);
                self.mk_box(r, s, cap, self.pushed(mark))
            }
            Node::VIn([r, .., a, b]) | Node::V([r, a, b, _])
                if let end @ (Val::ZERO | Val::ONE) = self.dimension(env, r) =>
            {
                self.eval(env, if end == Val::ZERO { a } else { b })
            }
            Node::VIn([r, .., u, v]) => {
                let (r, u, v) = (
                    self.dimension(env, r),
                    self.delay(env, u),
                    self.later(env, v),
                );
                self.vin(r, u, v)
            }
            Node::VProj([r, .., x]) if self.dimension(env, r) == Val::ONE => self.eval(env, x),
            Node::VProj([r, .., e, x]) if self.dimension(env, r) == Val::ZERO => {
                let (e, x) = (self.eval(env, e), self.later(env, x));
                self.equiv_app(e, x)
            }
            node @ (Node::V([r, a, b, e]) | Node::VProj([r, a, b, e, _])) => {
                let (r, a) = (self.dimension(env, r), self.delay(env, a));
                let (b, e) = (self.later(env, b), self.delay(env, e));
                match node {
                    Node::VProj([.., x]) => {
                        let x = self.eval(env, x);
                        self.vproj(r, a, b, e, x)
                    }
                    _ => self.v_type(r, a, b, e),
                }
            }
            Node::Prim(op, kids) => {
                let args = self.values(crate::eval::Args::Terms(env, kids));
                self.prim(op, args)
            }
            _ => unreachable!("a form of the cube"),
        }
    }

    /// A `DimClo` or a `Native` at one argument.
    pub fn inst_cube(&mut self, f: Val, a: Val) -> Val {
        self.meter.probe();
        let r = self.force(a);
        match self.kind(f) {
            Kind::DimClo => self.inst_dim_clo(f, r),
            _ => self.inst_native(f, r),
        }
    }

    /// A `Moved`, `Coe`, `TCoe` or `HCom` cell, computed; the result may wait.
    pub fn force_cube(&mut self, v: Val) -> Val {
        match self.kind(v) {
            Kind::Moved => self.carry_out(v),
            Kind::Coe => self.compute_coe(v),
            Kind::TCoe => {
                let p = self.parts(v);
                self.compute_tcoe(p.get(0), p.get(1), p.get(2), p.from(4), p.get(3))
            }
            _ => {
                // a nest of composites is gone into by the cap, from this small frame
                let ty = self.force(self.part(v, 2));
                if ty.tag() == Tag::Data && self.data_decl(DataId(self.aux(ty))).info().plain {
                    self.force(self.part(v, 3));
                }
                self.compute_hcom(v)
            }
        }
    }

    /// An `ExtApp`, `OutS`, `VProj` or `Cap` frame, made on `on`.
    pub fn replay_cube(&mut self, frame: Val, on: Val) -> Val {
        self.cube_frame(self.kind(frame), on, self.parts(frame))
    }

    /// The same from the frame's parts, the first of which is not read.
    pub(crate) fn cube_frame(&mut self, kind: Kind, on: Val, parts: Run<'h>) -> Val {
        let p = |k| parts.get(k);
        match kind {
            Kind::ExtApp => self.ext_app(on, parts.from(1), Val::NONE),
            Kind::OutS => self.out_s(on),
            Kind::VProj => self.vproj(p(1), p(2), p(3), p(4), on),
            _ => self.cap(p(1), p(2), p(3), parts.from(4), on),
        }
    }

    /// An extension type's parts at dimensions. Whoever asks puts `sp` back.
    pub(crate) fn enter_ext(&mut self, ty: Val, dims: Run<'h>) -> (Env, Tm, &'h [[Tm; 2]]) {
        self.as_kind(ty, &[Kind::Ext]);
        let (env, t) = self.enter(ty);
        let Node::Ext(n, family, faces) = self.terms.node(t) else {
            unreachable!("an extension type")
        };
        assert!(dims.len() == n as usize);
        (self.frame(env.lv, dims.iter()), family, faces)
    }

    pub(crate) fn family(&mut self, ty: Val, dims: Run<'h>) -> Val {
        let mark = self.sp;
        let (env, family, _) = self.enter_ext(ty, dims);
        let v = self.eval(env, family);
        self.sp = mark;
        v
    }

    pub(crate) fn on_a_face(&mut self, ty: Val, dims: Run<'h>) -> Option<Val> {
        let mark = self.sp;
        let (env, _, faces) = self.enter_ext(ty, dims);
        let v = self.first_face(env, faces);
        self.sp = mark;
        v
    }

    /// `e @ r̄`. `known`: the type of `e` in head form, if it is in hand.
    pub fn ext_app(&mut self, e: Val, dims: Run<'h>, mut known: Val) -> Val {
        let e = self.open(e);
        if !e.neutral() {
            let mut e = e;
            for r in dims.iter() {
                e = self.force(e);
                e = self.app(self.as_kind(e, &[Kind::ExtLam]).get(0), r);
            }
            return e;
        }
        if known == Val::NONE {
            known = self.type_of(e);
            known = self.force(known);
        }
        self.on_a_face(known, dims)
            .unwrap_or_else(|| self.mk_frame(Kind::ExtApp, 0, e, dims.iter()))
    }

    pub fn out_s(&mut self, v: Val) -> Val {
        let v = self.open(v);
        if !v.neutral() {
            return self.as_kind(v, &[Kind::InS]).get(0);
        }
        let ty = self.type_of(v);
        let ty = self.force(ty);
        match self.as_kind(ty, &[Kind::Sub]).get(1) {
            Val::TOP => self.app(self.part(ty, 2), Val::STAR),
            _ => self.mk_frame(Kind::OutS, 0, v, []),
        }
    }

    /// `a` and `e` are partial elements on r = 0.
    pub fn v_type(&mut self, r: Val, a: Val, b: Val, e: Val) -> Val {
        match r {
            Val::ZERO => self.app(a, Val::STAR),
            Val::ONE => b,
            _ => self.mk(Kind::V, 0, [r, a, b, e]),
        }
    }

    pub fn vin(&mut self, r: Val, u: Val, v: Val) -> Val {
        match r {
            Val::ZERO => self.app(u, Val::STAR),
            Val::ONE => v,
            _ => self.mk(Kind::VIn, 0, [r, u, v]),
        }
    }

    /// e.0 u
    pub fn equiv_app(&mut self, e: Val, u: Val) -> Val {
        let f = self.proj(e, self.rules().first);
        self.app(f, u)
    }

    pub fn vproj(&mut self, r: Val, a: Val, b: Val, e: Val, v: Val) -> Val {
        if r == Val::ZERO {
            let e = self.app(e, Val::STAR);
