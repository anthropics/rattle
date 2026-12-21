// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The boundary of a path constructor, by the closed grammar of faces (s4 §4.9).

use crate::data::{At, Con, Field, Sig};
use crate::rules::of_a_term;
use crate::unify::Asked;
use crate::wait::{Ending, Ends, Role};
use crate::{Called, Cx, El, Goal, Named, Res};
use antt_tree::finding::{ConstructorArity, KernelKind, Kind, NotASignature, Thing, TypeMismatch};
use antt_tree::made::Dead;
use antt_tree::syntax::{ArgKind, Coercion, Face, LamBinder, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{BlankId, ConId, Name, Node, Open, Scope, Subst, Tm, Val};

#[derive(Clone, Copy)]
pub enum Faces {
    Written(List<Face>),
    /// the two ends of a path type
    Ends(TmId, TmId),
}

/// The constructor whose faces are read.
struct Of<'s> {
    sig: &'s Sig,
    con: &'s Con,
    /// the parameters and the external fields
    outside: Scope,
}

/// Where a face term stands: a sort at these indices.
#[derive(Clone)]
struct Position {
    sort: u32,
    indices: Vec<Val>,
}

impl El<'_, '_> {
    /// `fields`: where the fields were read.
    pub fn boundary_of(
        &mut self,
        (sig, fields): (&Sig, Cx),
        con: &mut Con,
        dims: &[Called],
        faces: Faces,
    ) -> Res {
        let (params, again) = (
            &sig.sorts[con.sort as usize].params,
            self.ambient(fields).again,
        );
        let mut cx = self.with_ambient(params.cx, |it| it.again = again);
        let (mut outside, mut dead) = (params.cx.k.env, Vec::new());
        for (x, field) in &con.fields {
            let ty = match *field {
                Field::Ext((_, ty)) => self.m.eval_in(outside, ty),
                Field::Rec { .. } => Val::STAR,
            };
            let (inner, v) = self.bind(cx, x.map_or(Called::Hint(Name(0)), Called::Var), ty);
            match field {
                Field::Ext(_) => outside = self.m.push_on(outside, v),
                Field::Rec { .. } => dead.push(cx.depth()),
            }
            cx = inner;
        }
        let live = self.m.restate(cx.k, &dead);
        cx = self.with_values(cx, live);
        cx = dims
            .iter()
            .fold(cx, |cx, &i| self.bind(cx, i, Val::INTERVAL).0);
        let at = Position {
            sort: con.sort,
            indices: self.values_in(outside, &con.indices),
        };
        let (of, mut all) = (Of { sig, con, outside }, Vec::new());
        match faces {
            Faces::Written(faces) => {
                for face in &self.tree[faces] {
                    let phi = self.cof(cx, face.cof, face.at)?;
                    let inner = match self.branches(phi.val)[..] {
                        [s] => self.assume(cx, s, [0, 1, 0]),
                        _ => cx,
                    };
                    all.push([
                        (cx.k, phi.tm),
                        (inner.k, self.whole_face(&of, inner, face.body, &at)?),
                    ]);
                }
            }
            Faces::Ends(a, b) => {
                let first = self.whole_face(&of, cx, a, &at)?;
                let second = if a == b {
                    first
                } else {
                    self.whole_face(&of, cx, b, &at)?
                };
                for (end, t) in [(Node::Zero, first), (Node::One, second)] {
                    let (i, end) = (self.mk(Node::Var(0)), self.mk(end));
                    all.push([(cx.k, self.mk(Node::Eq(i, end))), (cx.k, t)]);
                }
            }
        }
        con.boundary = all;
        con.faces_at = match faces {
            Faces::Written(faces) => self.tree[faces]
                .iter()
                .map(|it| self.tree.at(it.body))
                .collect(),
            Faces::Ends(a, b) => vec![self.tree.at(a), self.tree.at(b)],
        };
        con.dims = dims.iter().map(|&i| self.binder_name(i)).collect();
        Ok(())
    }

    fn values_in(&mut self, at: Scope, all: &[At]) -> Vec<Val> {
        all.iter().map(|it| self.m.eval_in(at, it.1)).collect()
    }

    /// A check waits to the end of its face.
    fn whole_face(&mut self, of: &Of, cx: Cx, t: TmId, at: &Position) -> Res<Tm> {
        let mark = self.mark();
        let tm = self.face_term(of, cx, t, at, None)?;
        self.horizon(mark, Ends::ItsOwn)?;
        while self.a_last_word(mark, Ending::Text, false)? {
            self.horizon(mark, Ends::ItsOwn)?;
        }
        Ok(tm)
    }

    /// While they or a blank are open, the indices at which a term lands are those of its position. A variable stands
    /// for the sort.
    fn lands_at(&mut self, of: &Of, cx: Cx, found: &Position, wanted: &Position, at: Place) -> Res {
        if found.sort != wanted.sort || wanted.indices.is_empty() {
            return Ok(());
        }
        let sort = &of.sig.sorts[wanted.sort as usize];
        let zero = self.m.level_nat(0);
        let family = (sort.indices.iter().rev()).fold(self.mk(Node::Type(zero)), |cod, it| {
            self.m.out().pi(it.0, it.1.1, cod)
        });
        let list = self.m.cut(cx.k.env.list, sort.params.tele.len() as u32);
        let family = self.m.eval_in(Scope { list, ..cx.k.env }, family);
        let name = antt_tree::names::bare(self.tree.name(self.tree[sort.d].name.name));
        let name = self.m.name(name);
        let (cx, x) = self.bind(cx, Called::Hint(name), family);
        let both = [found, wanted].map(|it| self.m.apps(x, it.indices.iter().copied()));
        let mut blanks = (0..self.mark().blanks).map(BlankId);
        let left = |b| self.is_open(b) && self.role(b) != Role::Hole;
        if self.nothing_open()
            || !blanks.any(left) && both.iter().all(|&it| self.m.open_in(it) == Open::Nothing)
        {
            self.decls.landings.push((cx, both, at));
            return Ok(());
        }
        self.same_types(cx, at, both, false, of_a_term)
    }

    /// The kernel has refused the declaration. If the fault is in a face, the refusal stands there.
    pub fn look_for_the_fault_in_a_face(&mut self, sig: &Sig, kind: Kind, part: Vec<u8>) {
        let (params, wire) = (sig.sorts[0].params.cx, sig.wire);
        let faces = Vec::from_iter(sig.cons.iter().map(|it| it.faces_at.clone()));
        self.tell_later(move |el, made| {
            let at = el.fault_in_a_face((params, wire), &faces, kind, part);
            if let (Some(at), Some(no)) = (at, &mut made.stop) {
                *no = Finding::new(at, no.matter.clone());
            }
        });
    }

    fn fault_in_a_face(
        &mut self,
        (params, wire): (Cx, u32),
        faces: &[Vec<Place>],
        kind: Kind,
        mut part: Vec<u8>,
    ) -> Option<Place> {
        match kind {
            Kind::KernelRejected(KernelKind::IndexMismatch | KernelKind::TypeMismatch) => {
                let all = std::mem::take(&mut self.decls.landings);
                return all
                    .into_iter()
                    .find(|&(cx, [a, b], _)| self.ask(cx, None, a, b) == Asked::No)
                    .map(|it| it.2);
            }
            // (the refused declaration is loaded on trust, to find the face)
            Kind::KernelRejected(KernelKind::BoundaryMismatch) => part[0] |= 16,
            _ => return None,
        }
        #[expect(
            clippy::disallowed_methods,
            reason = "the group's own, for the words of its refusal"
        )]
        let loaded = self.m.install(&part);
        loaded.ok()?;
        let data = self.m.data_id(wire);
        let data = self.m.data(data);
        for ((con, info), faces) in data.cons.iter().zip(&data.info().cons).zip(faces) {
            let mut cx = params;
            for &field in &info.fields {
                let ty = self.eval(cx, field);
                cx = self.bind(cx, Called::Hint(Name(0)), ty).0;
            }
            cx = (0..con.dims).fold(cx, |cx, _| {
                self.bind(cx, Called::Hint(Name(0)), Val::INTERVAL).0
            });
            for (k, &[phi, u]) in con.boundary.iter().enumerate() {
                for (j, &[psi, v]) in con.boundary[..k].iter().enumerate() {
                    let [phi, psi] = [phi, psi].map(|t| self.eval(cx, t));
                    let both = self.m.cof_and(phi, psi);
                    for s in self.branches(both) {
                        let inner = self.face(cx, s);
                        let [ty, u, v] =
                            [info.path.as_ref()?.target, u, v].map(|t| self.eval(inner, t));
                        if !self.m.conv(inner.depth() as usize, ty, u, v) {
                            return Some(faces[j]);
                        }
                    }
                }
            }
        }
        None
    }

    fn own_params(&mut self, of: &Of, cx: Cx) -> Vec<Tm> {
        (0..of.sig.sorts[0].params.tele.len() as u32)
            .map(|l| self.mk(Node::Var(cx.index(l))))
            .collect()
    }

    fn sort_at(&mut self, of: &Of, cx: Cx, sort: u32, indices: &[Tm]) -> Tm {
        let levels = self.own_levels();
        let (head, params) = (
            self.mk(Node::Data(of.sig.own.0, sort, levels)),
            self.own_params(of, cx),
        );
        self.m.out().app(head, &[&params, indices].concat())
    }

    /// `short`: it stands at a field of an earlier constructor, of whose arguments the λs around have bound too few.
    fn face_term(
        &mut self,
        of: &Of,
        cx: Cx,
        t: TmId,
        at: &Position,
        short: Option<NotASignature>,
    ) -> Res<Tm> {
        let tm = self.face_form(of, cx, t, at, short)?;
        self.mark_read(t);
        self.stands_at(tm, self.tree.at(t));
        Ok(tm)
    }

    fn face_form(
        &mut self,
        of: &Of,
        cx: Cx,
        t: TmId,
        at: &Position,
        short: Option<NotASignature>,
    ) -> Res<Tm> {
        use NotASignature::*;
        self.m.deeper();
        let ((head, args), place) = (self.head_and_args(t), self.tree.at(t));
        let position = Thing::Decl(of.sig.sorts[at.sort as usize].d);
        let recursive = |x| {
            (of.con.fields.iter())
                .position(|it| it.0 == Some(x) && matches!(it.1, Field::Rec { .. }))
        };
        Err(match self.tree[head] {
            Text::Var(x) if recursive(x).is_some() && !self.built_as_a_dimension(head) => {
                let k = recursive(x).expect("a field");
                let Field::Rec {
                    doms,
                    sort,
                    indices,
                } = &of.con.fields[k].1
                else {
                    unreachable!()
                };
                let before = of.con.fields[k..]
                    .iter()
                    .filter(|it| matches!(it.1, Field::Ext(_)))
                    .count() as u32;
                let list = self
                    .m
                    .cut(of.outside.list, self.m.count(of.outside.list) - before);
                let (mut scope, mut all) = (Scope { list, ..of.outside }, Vec::new());
                for (k, arg) in self.tree[args].iter().enumerate() {
                    let ArgKind::Explicit(e) = arg.kind else {
                        return Err(TypeMismatch::RecursiveFieldInAFaceAppliedOtherwise {
                            field: Thing::Var(x),
                        }
                        .at(place));
                    };
                    let Some(dom) = doms.get(k) else {
                        all.push(self.synth(cx, e, false)?.0.tm);
                        continue;
                    };
                    let ty = self.m.eval_in(scope, dom.1.1);
                    let out = self.check(cx, e, Goal::wanted(ty))?;
                    scope = self.m.push_on(scope, out.val);
                    all.push(out.tm);
                }
                if all.len() == doms.len() {
                    let found = Position {
                        sort: *sort,
                        indices: self.values_in(scope, indices),
                    };
