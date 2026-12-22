

























                        m.entry_type(ty, con.at, k, |_, j| fields.get(j))
                        m.entry_type(ty, FIELDS, k, |_, j| fields.get(j))
                    _ => Val::NONE,
                    _ => Val::NONE,
                    all.push(self.untyped(d, field, form)?);
                    earlier.push(self.tc.m.read_var(d, field));
                    let field = self.tc.m.eval_with(at, &earlier, field);
                    let part = self.tc.m.elim_part(v, None);
                    let whole = tc.m.force(v);
                    return if whole.neutral() { v } else { whole };
                    return self.constant(d, part, 2, form);
                    ty if matches!(m.view(ty), View::Data(d, ..) if d == con.data) => {
                    ty if matches!(m.view(ty), View::RecTy(..) | View::Record(..)) => {
                    }
                    }
                (shared.to(first), shared.from(first))
                0 => self.term(d, v, ty, Form::As(How::Folded)),
                _ => break,
                _ => return self.as_it_stands(d, v, ty),
                _ => Some(self.tc.mk(Node::Star)),
                _ => Val::NONE,
                _ if unfolded && tc.m.is_eliminated(v) => {
                for (&field, d) in fields.iter().zip(d..) {
                if !self.tc.m.is_of_a_rule(self.tc.m.text_in(v)) =>
                if moves_terms =>
                Kind::Cases => {
                Kind::ElimPart | Kind::DataPart => return self.constant(d, v, 2, form),
                Kind::RecordPart => return self.constant(d, v, 1, form),
                let (at, mut earlier, mut all) = (self.tc.m.scope_of(v), Vec::new(), Vec::new());
                let all = self.each(d, fields, &at, form)?;
                let all = self.each(d, fields, &at, form)?;
                let at = |m: &mut Machine<'h>, k| match ty {
                let at = |m: &mut Machine<'h>, k| match ty {
                let con = self.tc.m.con_ref(c);
                let dims = m.new_dims(d, ty);
                let dims = self.each(d, dims, &|_, _| Val::NONE, form)?;
                let dom = pi.map_or(Val::NONE, |pi| m.pi_dom(pi));
                let first = data.params.len() + data.sorts.len();
                let head = self.untyped(d, f, form)?;
                let head = self.untyped(d, of, form)?;
                let v = self.tc.fold(v);
                m.family(ty, dims)
                m.read_var(d, dom)
                Node::Pi(..) => tc.unfolding(v),
                return self.applied(d, v, head, args, form);
                return self.as_it_stands(d, v, ty);
                return self.as_it_stands(d, v, Val::NONE);
                return self.coercion(d, v, form);
                return self.constant(d, v, 1, form);
                return self.function(d, v, binder, ty, form);
                return self.moved(d, v, form);
                return Some(self.tc.mk(Node::Con(c, &all)));
                return Some(self.tc.mk(Node::ExtApp(head, &dims)));
                return Some(self.tc.mk(Node::Rec(labels, &all)));
                return Some(self.tc.mk(Node::RecTy(labels, &all)));
                self.by.env
                self.tc.m.force(v)
                ty(m, k)
                Val::NONE
                Val::NONE
                View::Data(..) => m.entry_type(ty, INDICES, k, |_, j| indices.get(j)),
                x = self.tc.m.force(x);
                }
                }
                }
                };
                };
            && !self.may_name(v, level)
            && let v = self.tc.fold(v)
            && v.tag() != Tag::Lam
            ..Ren::own(bare(cx))
            _ => (shared, Run::EMPTY),
            _ => p.get(2),
            _ => return self.as_it_stands(d, v, Val::NONE),
            _ => return Some(whole),
            _ => Val::NONE,
            _ => {
            Binder::Dim => Val::dim(d),
            calls: !matches!(form, Form::As(How::Letter | How::Ordered | How::Computed)),
            depth: d,
            env: if v.meta() || ty.meta() {
            false => Val::NONE,
            form,
            Form::As(How::Computed) => self.functions_unfolded(v),
            Form::As(How::Folded | How::Letter | How::Ordered) => self.tc.fold(v),
            Form::As(How::Folded | How::Letter) => {
            Form::As(How::From(_)) | Form::Whole => {
            Form::Evaluated => self.tc.fold_calls(v),
            held: self.by.home.held(),
            if form == Form::Whole {
            it.kept().terms.clear();
            Kind::FCoe => m.app(p.get(2), p.get(0)),
            Kind::TCoe | Kind::StuckTCoe => m.tcoe_type(p.get(0), p.get(0), p.get(2), p.from(4)),
            let (from, ty) = passed.get();
            let (Some(s), 0) = (clauses.next(), clauses.len()) else {
            let face = self.as_it_stands(inner, face, Val::NONE)?;
            let face = self.tc.m.atomic_in(at, face);
            let m = &mut *self.tc.m;
            let m = &mut *self.tc.m;
            let mut clauses = self.tc.m.clauses(face);
            let mut x = self.tc.fold(x);
            let there = m.subst_scope(at, s);
            let ty = if wants_a_type(m, x) {
            let ty = m.along(ty, shared.to(k).from(from), false);
            let ty = m.force(ty);
            let ty = m.function(v).0;
            let ty = m.type_of(on);
            let ty = tc.m.type_text(d);
            let u = m.eval_in(there, u);
            m.along(ty, args.to(k), true)
            m.along(ty, Run::EMPTY, true)
            match m.view(ty) {
            Node::Coe([ends[0], ends[1], line, moved]),
            Node::HCom(..) | Node::TCoe(..) | Node::FCoe(..) => kids[3] = moved,
            passed.set((k, ty));
            return match level {
            return self.as_it_stands(d, v, Val::NONE);
            return self.as_it_stands(d, v, Val::NONE);
            return Some(known);
            rows.push([face, self.untyped(inner, u, form)?]);
            self.kept().terms.insert(key, t);
            self.tc.m.holds_beside(2 * size_of::<(Key, Tm)>());
            self.tc.m.name("i"),
            self.tc.spend(1);
            self.term(d, x, ty, form)
            shared.push(self.as_it_stands(d, method, Val::NONE)?);
            tc.m.tick();
            true => self.tc.m.force(ty),
            ty,
            unfolded = true;
            unreachable!("an eliminator")
            unreachable!("an extension type")
            v = match tc.m.node(ty) {
            v,
            View::App(f, args) => {
            View::Con(c, fields) => {
            View::Data(..) => return self.constant(d, v, 2, form),
            View::Elim(..) => return self.eliminated(d, v, form),
            View::Ext(..) => return self.extension_type(d, v, form),
            View::Ext(1, ..) => {
            View::ExtApp(of, dims) => {
            View::ExtLam(line) => return self.path(d, v, line, ty, form),
            View::Function => match self.tc.m.kind(v) {
            View::Kan(Kind::Coe | Kind::StuckCoe) if moves_terms => {
            View::Kan(Kind::HCom | Kind::StuckHCom | Kind::TCoe | Kind::StuckTCoe)
            View::Lam(..) | View::InS(_) | View::Cube(Kind::VIn | Kind::Box) => {
            View::Lam(binder @ (Binder::Term | Binder::Dim), _)
            View::OutS(of) => Node::OutS(self.untyped(d, of, form)?),
            View::Pi(..) => return self.pi(d, v, form),
            View::Proj(of, label) => Node::Proj(self.untyped(d, of, form)?, label),
            View::Rec(labels, fields) => {
            View::Record(..) | View::PathCon(..) | View::Rigid(..) | View::Call(..) => {
            View::RecTy(labels, fields) => {
            {
            {
            | View::Cube(Kind::FHCom | Kind::FCoe)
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
            } else {
            } else {
            },
            },
            };
            };
            };
            };
        &mut self,
        (own, until): (Option<&'r mut Written>, Option<u64>),
        (self.until.is_none_or(|it| self.tc.steps() <= it)).then_some(())
        (v, ty): (Val, Val),
        );
        // (the arguments are many, so their types are found in one pass: how many are passed, and the type that is left)
        all.iter().enumerate().map(one).collect()
        all: Run<'h>,
        args.push(self.untyped(d, on, form)?);
        cx: Cx,
        d: u32,
        for &[face, u] in faces {
        for method in methods.iter() {
        form: Form,
        form: Form,
        if let (Some(t), Some(())) = (t, self.in_time()) {
        if let Form::As(How::From(level)) = form
        if let Some(&known) = self.kept().terms.get(&key) {
        if let View::ProofSort(_) = m.view(dom) {
        if self.tc.m.kind_of(v).is_none_or(|it| it == Kind::Var) {
        if self.until.is_some() {
        if std::mem::replace(&mut it.kept().moves, moves) != moves {
        it.term(cx.depth, v, ty, form)
        let (a, b) = (self.untyped(d, dom, form)?, self.untyped(d + 1, cod, form)?);
        let (computed, methods) = match form {
        let (head, (ty, shared)) = (m.constant_node(part), m.function(part));
        let (head, args) = (self.tc.m.constant_node(v), self.tc.m.parts(v).from(front));
        let (m, inner) = (&mut *self.tc.m, d + n);
        let (moves, mut it) = (tc.m.moves(), Reader { tc, own, until, by });
        let (mut v, mut unfolded) = (tc.fold(v), false);
        let (name, body) = (m.terms.binder(m.text_in(v)), m.app(v, x));
        let (name, body) = (Name(m.aux(v)), m.app(line, Val::dim(d)));
        let (name, cod) = (m.terms.binder(m.text_in(v)), m.pi_cod(v, x));
        let (node, i) = (
        let (p, kind) = (self.tc.m.parts(v), self.tc.m.kind(v));
        let (written, mut rows) = (self.untyped(inner, family, form)?, Vec::new());
        let args = self.each(d, args, &at, form)?;
        let at = m.push_all(m.scope_of(v), (d..inner).map(Val::dim));
        let at = |m: &mut Machine<'h>, k| {
        let at = |m: &mut Machine<'h>, k| {
        let at = |m: &mut Machine<'h>, k| {
        let body = self.term(d + 1, body, cod, form)?;
        let body = self.term(d + 1, body, family, form)?;
        let by = Ren {
        let cod = pi.map_or(Val::NONE, |pi| m.pi_cod(pi, x));
        let data = m.data(DataId(m.aux(part)));
        let dom = m.open(dom);
        let dom = m.pi_dom(v);
        let ends = self.each(d, p.to(2), &|_, _| Val::NONE, form)?;
        let family = m.eval_in(at, family);
        let family = match m.view(ty) {
        let head = self.tc.app(head, &shared);
        let key = Key {
        let line = self.tc.m.app(p.get(2), Val::dim(d));
        let line = self.untyped(d + 1, line, form)?;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let moved = self.term(d, p.get(3), start, form)?;
        let moved = self.term(d, p.get(3), start, form)?;
        let moves_terms = matches!(form, Form::Evaluated | Form::Whole);
        let mut args = self.each(d, indices, &at, form)?;
        let mut kids = self.tc.m.terms.children(whole).to_vec();
        let mut shared = self.each(d, computed, &at, form)?;
        let names = self.tc.m.terms.dimensions(self.tc.m.text_in(v));
        let node = match self.tc.m.view(v) {
        let one = |(k, x)| {
        let own = self.own.as_deref_mut();
        let p = self.tc.m.parts(v);
        let part = m.elim_part(cases, Some(sort));
        let passed = Cell::new((0, ty));
        let pi = Some(ty).filter(|it| it.tag() == Tag::Pi);
        let start = match kind {
        let start = self.tc.m.app(p.get(2), p.get(0));
        let t = self.anew(d, v, ty, form);
        let tc = &mut *self.tc;
        let ty = match wants_a_type(self.tc.m, v) {
        let v = self.head(v, form);
        let View::Elim(sort, on, cases, indices) = m.view(v) else {
        let View::Ext(n, family, faces) = self.tc.m.view(v) else {
        let whole = self.as_it_stands(d, v, Val::NONE)?;
        let x = m.read_variable(d, dom).1;
        let x = match binder {
        match form {
        match self.tc.m.node(whole) {
        own.is_none_or(|it| it.may_name(self.tc, v, level))
        self.applied(d, v, head, args, form)
        self.in_time()?;
        self.own.as_deref_mut().unwrap_or(&mut self.tc.normals)
        self.tc.m.deeper();
        self.tc.m.meter.enters();
        self.tc.m.meter.leaves();
        self.tc.m.meter.probe();
        self.tc.m.read_at(&self.by, v, ty, d).ok()
        self.term(d, v, Val::NONE, form)
        Some((self.tc.m.out()).named(Node::Ext(n, written, &rows), names))
        Some(self.tc.app(head, &args))
        Some(self.tc.app(head, &args))
        Some(self.tc.m.out().lam(name, binder, body))
        Some(self.tc.m.out().named(node, &[i]))
        Some(self.tc.m.out().named(Node::ExtLam(body), &[name]))
        Some(self.tc.m.out().pi(name, a, b))
        Some(self.tc.m.out().remake(whole, &kids))
        Some(self.tc.mk(node))
        t
        tc: &'r mut Tc<'a, 'h>,
        ty: &dyn Fn(&mut Machine<'h>, usize) -> Val,
        v
        while let Some(d) = tc.called(v) {
        {
        || matches!(m.kind_of(v), Some(ExtLam | InS | VIn | Box))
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Option<Tm> {
    ) -> Option<Vec<Tm>> {
    /// [`Tc::evaluated`]
    /// `v` is an application, or a constant at arguments.
    /// `v` under `d` variables, those of the context and those that the reading has bound.
    /// A constant at its arguments, which follow the first `front` parts of `v`.
    /// A Kan operation as it stands, but for the term that it moves.
    /// A path abstraction, at its first dimension. The type of its body is known only if `ty` has one dimension.
    /// A λ as it was written, over a term or a dimension.
    /// An eliminator at all its arguments: parameters, motives and cases, then indices and what it eliminates.
    /// By the machine's read-back.
    /// Each boundary term is read under its face, which has to be one clause; else the whole stays as it stands.
    /// Each of `all`, at the type that `ty` gives for its number.
    /// For a type, or a value that tells its own.
    /// None if some part has no reading, or if `until` has passed.
    /// of a bounded reading: the count of steps past which it gives up
    /// The head of `How::Computed`.
    /// The parts of `v`, whose head has been computed, under its former.
    /// the renaming for what is left to the machine's read-back
    /// the same, with every call unfolded
    /// where readings are kept; if none, in `tc.normals`
    As(How),
    Binder, Cx, DataId, FIELDS, Held, Kind, Machine, Name, Node, Ren, Run, Tag, Tm, Val, View,
    by: Ren,
    depth: u32,
    env: Val,
    Evaluated,
    fn anew(&mut self, d: u32, v: Val, ty: Val, form: Form) -> Option<Tm> {
    fn applied(&mut self, d: u32, v: Val, head: Tm, args: Run<'h>, form: Form) -> Option<Tm> {
    fn as_it_stands(&mut self, d: u32, v: Val, ty: Val) -> Option<Tm> {
    fn coercion(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
    fn constant(&mut self, d: u32, v: Val, front: usize, form: Form) -> Option<Tm> {
    fn each(
    fn eliminated(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
    fn extension_type(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
    fn function(&mut self, d: u32, v: Val, binder: Binder, ty: Val, form: Form) -> Option<Tm> {
    fn functions_unfolded(&mut self, v: Val) -> Val {
    fn head(&mut self, v: Val, form: Form) -> Val {
    fn in_time(&self) -> Option<()> {
    fn kept(&mut self) -> &mut Written {
    fn may_name(&mut self, v: Val, level: u32) -> bool {
    fn moved(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
    fn path(&mut self, d: u32, v: Val, line: Val, ty: Val, form: Form) -> Option<Tm> {
    fn pi(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
    fn term(&mut self, d: u32, v: Val, ty: Val, form: Form) -> Option<Tm> {
    fn untyped(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
    form: Form,
    held: Held,
    matches!(v.tag(), Tag::Lam | Tag::Rec | Tag::Con)
    own: Option<&'r mut Written>,
    pub fn read(
    tc: &'r mut Tc<'a, 'h>,
    ty: Val,
    until: Option<u64>,
    use Kind::{Box, ExtLam, InS, VIn};
    v: Val,
    Whole,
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
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Which bounded readings succeed turns on the steps charged here: beside what computing costs, one for each value that is new.
//! Writes a value as a term in one of the forms: its head is computed as far as the form asks, and then its parts are written, each at its type.
/// Its reading may turn on its type.
/// of the context (`env`); for anything else the depth and the symbols that hold are enough.
/// What a reading depends on: the value, its type if it is an introduction, the form and the place. How a blank is written depends on the values
fn wants_a_type(m: &Machine, v: Val) -> bool {
impl<'r, 'a, 'h> Reader<'r, 'a, 'h> {
pub(super) enum Form {
pub(super) struct Key {
pub(super) struct Reader<'r, 'a, 'h> {
use antt_values::cube::INDICES;
use antt_values::{
use crate::tc::Tc;
use std::cell::Cell;
use super::{How, Written, bare};
}
}
}
}
}
};
