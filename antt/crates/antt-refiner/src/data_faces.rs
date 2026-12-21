
















                                    arguments,
                                    bound,
                                    constructor,
                                    nth_binder: bound,
                                    nth_field,
                                .at(self.tree.at(e)));
                                let found = ConstructorArity::InfinitaryFieldBindsTooMany {
                                return Err(found.at(self.tree.at(written.expect("explicit"))));
                                return Err(TypeMismatch::BinderOfAnInfinitaryFieldIsNoName {
                                }
                                };
                            (inner, v) = self.bind(inner, Called::Var(y), ty);
                            .is_empty()
                            .then_some((cx, phi.val, tube.at, Dead::TubeInAFace));
                            [info.path.as_ref()?.target, u, v].map(|t| self.eval(inner, t));
                            constructor,
                            cx,
                            field: Thing::Var(x),
                            hidden.expect("implicit"),
                            indices: self.values_in(scope, indices),
                            indices: Vec::new(),
                            let (ty, v);
                            let bound = names.len() as u32 + 1;
                            let LamBinder::Var(y) = b else {
                            let Some(dom) = doms.get(names.len()) else {
                            names.push(self.binder_name(Called::Var(y)));
                            phi.tm
                            place,
                            return Some(faces[j]);
                            scope = self.m.push_on(scope, v);
                            self.assume(cx, s, [k, branches.len(), first]),
                            self.position_under(at, s),
                            self.quote(cx, clause)
                            sort: *sort,
                            sort: *sort,
                            ty = self.m.eval_in(scope, dom.1.1);
                            ty,
                            };
                            };
                        (cx.k, phi.tm),
                        (inner.k, self.whole_face(&of, inner, face.body, &at)?),
                        (written.expect("explicit"), cx, scope, Vec::new());
                        );
                        )?,
                        .at(place));
                        .collect(),
                        .iter()
                        .iter()
                        .map(|&e| self.m.eval_with(cx.k.env, &[r], e))
                        .map(|it| it.tm),
                        [s] => self.assume(cx, s, [0, 1, 0]),
                        _ => cx,
                        all.push([phi, body]);
                        all.push(self.synth(cx, e, false)?.0.tm);
                        arguments,
                        bound,
                        branches
                        constructor,
                        continue;
                        e = body;
                        false => Position {
                        for &b in &self.tree[binders] {
                        if !self.m.conv(inner.depth() as usize, ty, u, v) {
                        indices: self.values_in(scope, indices),
                        let (inner, there) = (
                        let [ty, u, v] =
                        let body = self.face_term(of, inner, tube.body, &there, None)?;
                        let clause = self.m.clause(s);
                        let inner = self.bind(inner, Called::Var(tube.dim), Val::INTERVAL).0;
                        let inner = self.face(cx, s);
                        let line_in = Thing::Decl(of.sig.sorts[sort as usize].d);
                        let phi = if branches.len() == 1 {
                        names.push(self.binder_name(Called::Var(tube.dim)));
                        None => self.left_out_here(
                        nth_field,
                        return Err(CoeLeavesItsSort { position, line_in }.at(self.tree.at(line)));
                        return Err(TypeMismatch::RecursiveFieldInAFaceAppliedOtherwise {
                        self.face_term(of, inner, e, &there, (bound < arguments).then_some(short))?;
                        self.holes_out_of_reach(cx, phi.val, tube.body);
                        self.m.out().lam(y, antt_values::Binder::Term, t)
                        self.mark_read(e);
                        Some(e) => self.check(cx, e, Goal::wanted(ty))?,
                        sort: *sort,
                        true => Position {
                        }
                        }
                        }
                        } else {
                        },
                        },
                        };
                    .any(|it| it.0 == Some(x) && matches!(it.1, Field::Rec { .. }))
                    .count() as u32;
                    .cut(of.outside.list, self.m.count(of.outside.list) - before);
                    .filter(|it| matches!(it.1, Field::Ext(_)))
                    .find(|&(cx, [a, b], _)| self.ask(cx, None, a, b) == Asked::No)
                    .into_iter()
                    .iter()
                    .m
                    .m
                    .m
                    .map(|it| it.2);
                    .named(Node::FCoe([r.tm, s.tm, line, body]), &[z]));
                    .named(Node::HCom([r, s, ty, cap], &all), &names));
                    .out()
                    .out()
                    ]);
                    all.push([
                    all.push([(cx.k, self.mk(Node::Eq(i, end))), (cx.k, t)]);
                    all.push(names.iter().rev().fold(body, |t, &y| {
                    all.push(out.tm);
                    all.push(out.tm);
                    arguments: args.len() as u32,
                    coercion,
                    constructor,
                    doms,
                    doms,
                    field,
                    first
                    for (k, &s) in branches.iter().enumerate() {
                    for s in self.branches(both) {
                    if dead.is_some() {
                    indices,
                    indices,
                    indices: indices
                    let (i, end) = (self.mk(Node::Var(0)), self.mk(end));
                    let (mut e, mut inner, mut scope, mut names) =
                    let [phi, psi] = [phi, psi].map(|t| self.eval(cx, t));
                    let ArgKind::Explicit(e) = arg.kind else {
                    let arguments = doms.len() as u32;
                    let body =
                    let both = self.m.cof_and(phi, psi);
                    let bound = names.len() as u32;
                    let branches = self.branches(phi.val);
                    let dead =
                    let first = self.next_assumed();
                    let found = Position {
                    let inner = match self.branches(phi.val)[..] {
                    let out = match written {
                    let out = self.check(cx, e, Goal::wanted(ty))?;
                    let phi = self.cof(cx, face.cof, face.at)?;
                    let phi = self.cof(cx, tube.cof, tube.at)?;
                    let short = NotASignature::CompositionShortOfTheArgumentsOfAField {
                    let Some(dom) = doms.get(k) else {
                    let there = match bound == arguments {
                    let ty = self.m.eval_in(scope, dom.1.1);
                    let ty = self.m.eval_in(scope, ty);
                    let v = self.m.to_call(v);
                    None => return Err(CoeAlongAnotherType { position }.at(self.tree.at(line))),
                    return Err(NotInTheGrammarOfFaces.at(place));
                    scope = self.m.push_on(scope, out.val);
                    scope = self.m.push_on(scope, out.val);
                    self.bind(cx, Called::Var(dim), Val::INTERVAL).0,
                    self.dim(cx, r)?,
                    self.dim(cx, s)?,
                    self.face_term(of, cx, cap, at, None)?,
                    self.lands_at(of, cx, &found, at, place)?;
                    self.quote(cx, v)
                    self.target(of.sig, inner, (of.con.sort, at.sort), line)?
                    self.visits(tube.body, dead);
                    self.whole_face(&of, cx, b, &at)?
                    Some(sort) => {
                    Some(sort) if sort == at.sort => {}
                    sort,
                    sort,
                    sort: at.sort,
                    TypeMismatch::DimensionArgumentInAFaceNotPlain { constructor }.at(place),
                    unreachable!("a field")
                    unreachable!()
                    Vec::new(),
                    Vec::new(),
                    while let Text::Lam(binders, body) = self.tree[e] {
                    }
                    }
                    }
                    }
                    }
                    }));
                    };
                    };
                    };
                    };
                    };
                    };
                    };
                && (of.con.fields.iter())
                &Field::Ext((_, ty)) => {
                );
                );
                );
                );
                *no = Finding::new(at, no.matter.clone());
                ..
                ..
                ..
                .at(self.tree.at(e)));
                .collect(),
                .iter()
                .map(|it| self.tree.at(it.body))
                .position(|it| it.0 == Some(x) && matches!(it.1, Field::Rec { .. }))
                _ => None,
                body,
                CoeWithoutIndices { position }
                CompositionAppliedInAFace {
                constructor,
                constructor,
                cx = self.bind(cx, Called::Hint(Name(0)), ty).0;
                definition: Thing::Item(g),
                dim,
                dimensions: con.dims.len() as u32,
                else {
                Field::Ext((_, ty)) => self.m.eval_in(outside, ty),
                Field::Ext(_) => outside = self.m.push_on(outside, v),
                Field::Rec {
                Field::Rec { .. } => dead.push(cx.depth()),
                Field::Rec { .. } => Val::STAR,
                fields,
                for (end, t) in [(Node::Zero, first), (Node::One, second)] {
                for (j, &[psi, v]) in con.boundary[..k].iter().enumerate() {
                for (k, arg) in self.tree[args].iter().enumerate() {
                for face in &self.tree[faces] {
                for tube in &self.tree[tubes] {
                given,
                head: self.tree.at(head),
                if all.len() == doms.len() {
                if sort > of.con.sort || c >= of.sig.cons.len() {
                indices: at.indices.len() as u32,
                kind: Coercion::Coe,
                kind: Coercion::Formal,
                kind: Coercion::Formal,
                kind: Coercion::Formal,
                let (cap, mut all, mut names) = (
                let (mut scope, mut all) = (Scope { list, ..of.outside }, Vec::new());
                let (r, s) = (self.dim(cx, r)?.tm, self.dim(cx, s)?.tm);
                let (r, s, inner) = (
                let [from, to] = [r.val, s.val].map(|r| Position {
                let all = std::mem::take(&mut self.decls.landings);
                let before = of.con.fields[k..]
                let body = self.face_term(of, cx, body, &from, None)?;
                let c = of.sig.cons.iter().take_while(|c| c.sort < sort).count() + k as usize;
                let coercion = matches!(self.tree[head], Text::Coe { .. });
                let field = Thing::Var(x);
                let Field::Rec {
                let first = self.whole_face(&of, cx, a, &at)?;
                let indices = Vec::from_iter(
                let indices = Vec::from_iter(at.indices.iter().map(read));
                let k = recursive(x).expect("a field");
                let line = self.sort_at(of, inner, at.sort, &indices);
                let list = self
                let read = |&v| {
                let second = if a == b {
                let Some(Named::Level(l)) = self.named(cx, x) else {
                let sort = of.sig.sorts.iter().position(|s| s.d == d).expect("a sort") as u32;
                let ty = self.eval(cx, field);
                let ty = self.sort_at(of, cx, at.sort, &indices);
                let x = self.mk(Node::Var(cx.index(l)));
                let z = self.binder_name(Called::Var(dim));
                line,
                match self.own_sort(of.sig, self.head_and_args(line).0) {
                named,
                nth_field,
                position,
                r,
                return all
                return Err(
                return Err(TypeMismatch::RecursiveFieldWhereADimensionIsExpected {
                return Ok(self
                return Ok(self
                return Ok(self.m.out().app(x, &all));
                return self.earlier_constructor(of, cx, t, (c, Thing::OwnCon(d, k)), at);
                s,
                self.bind(cx, Called::Hint(Name(0)), Val::INTERVAL).0
                self.lands_at(of, cx, &to, at, place)?;
                Some(ArgKind::Named(it, _)) => Some(Thing::Label(it.label.name, it.instance)),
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
                } = &of.con.fields[k].1
                } => {
                } else {
                });
                };
                };
                };
                };
            &of.sig.cons[c],
            &self.tree[self.head_and_args(t).1],
            &sig.sorts[con.sort as usize].params,
            (of.con.fields.iter())
            .at(place));
            .at(place));
            .collect()
            .cut(cx.k.env.list, of.sig.sorts[0].params.tele.len() as u32);
            .fold(cx, |cx, &i| self.bind(cx, i, Val::INTERVAL).0);
            .iter()
            .m
            .map(|l| self.mk(Node::Var(cx.index(l))))
            // (the refused declaration is loaded on trust, to find the face)
            _ => NotInTheGrammarOfFaces,
            _ => return None,
            all.push(self.dim(cx, e)?.tm);
            args.len() as u32,
            clippy::disallowed_methods,
            con.places.implicit.iter().filter(|p| p.is_none()).count() as u32,
            cx = (0..con.dims).fold(cx, |cx, _| {
            cx = inner;
            Faces::Ends(a, b) => vec![self.tree.at(a), self.tree.at(b)],
            Faces::Ends(a, b) => {
            Faces::Written(faces) => self.tree[faces]
            Faces::Written(faces) => {
            for &field in &info.fields {
            for (k, &[phi, u]) in con.boundary.iter().enumerate() {
            if let (Some(at), Some(no)) = (at, &mut made.stop) {
            if let Text::Var(x) = self.tree[e]
            indices: at.indices.iter().map(|&v| self.m.subst(v, s)).collect(),
            indices: self.values_in(outside, &con.indices),
            indices: self.values_in(scope, &con.indices),
            Kind::KernelRejected(KernelKind::BoundaryMismatch) => part[0] |= 16,
            Kind::KernelRejected(KernelKind::IndexMismatch | KernelKind::TypeMismatch) => {
            let (inner, v) = self.bind(cx, x.map_or(Called::Hint(Name(0)), Called::Var), ty);
            let ArgKind::Explicit(e) = arg.kind else {
            let at = el.fault_in_a_face((params, wire), &faces, kind, part);
            let mut cx = params;
            let named = match args.first().map(|a| a.kind) {
            let nth_field = written.len() as u32 + 1;
            let ty = match *field {
            match field {
            match field {
            reason = "the group's own, for the words of its refusal"
            return Err(ConstructorArity::InAFace {
            return Err(TypeMismatch::NamedOrLevelArgumentInAFace {
            return Ok(());
            return Ok(());
            return Ok(self.mk(Node::Con(id, &all)));
            self.ambient(fields).again,
            self.decls.landings.push((cx, both, at));
            self.horizon(mark, Ends::ItsOwn)?;
            self.m.out().pi(it.0, it.1.1, cod)
            self.mk(Node::Data(of.sig.own.0, sort, levels)),
            self.own_params(of, cx),
            self.tree.at(t),
            sort: at.sort,
            sort: con.sort,
            sort: con.sort,
            Text::Coe {
            Text::Coe {
            Text::Coe { .. } => TcoeInAFace,
            Text::Coe { .. } if at.indices.is_empty() && short.is_none() => {
            Text::Com { .. } => ComInAFace {
            Text::Con(_) => ConstructorOfAnotherTypeInAFace {
            Text::Global(g, _) | Text::FromOutside(g) => DefinitionInAFace {
            Text::Hcom { .. }
            Text::Hcom { .. }
            Text::Hcom { r, s, cap, tubes } => {
            Text::Hole { .. } => HoleInAFace,
            Text::Lam(..) => LambdaInAFace,
            Text::OwnCon(d, k) => {
            Text::Var(x) if recursive(x).is_some() && !self.built_as_a_dimension(head) => {
            {
            | Text::Coe {
            | Text::Coe {
            || !blanks.any(left) && both.iter().all(|&it| self.m.open_in(it) == Open::Nothing)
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
            } => CoeInAFace,
            } => {
            } if !args.is_empty() => {
            } if short.is_some() => short.expect("short"),
            });
            },
            },
            },
            };
            };
            };
        #[expect(
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (0..of.sig.sorts[0].params.tele.len() as u32)
        (c, constructor): (usize, Thing),
        (params, wire): (Cx, u32),
        (sig, fields): (&Sig, Cx),
        );
        );
        );
        );
        )]
        .at(place))
        all.iter().map(|it| self.m.eval_in(at, it.1)).collect()
        at: &Position,
        at: &Position,
        at: &Position,
        con.boundary = all;
        con.dims = dims.iter().map(|&i| self.binder_name(i)).collect();
        con.faces_at = match faces {
        con: &mut Con,
        cx = dims
        cx = self.with_values(cx, live);
        cx: Cx,
        cx: Cx,
        cx: Cx,
        dims: &[Called],
        Err(match self.tree[head] {
        faces: &[Vec<Place>],
        faces: Faces,
        for ((((_, field), &hidden), written), nth_field) in each.zip(1..) {
        for ((con, info), faces) in data.cons.iter().zip(&data.info().cons).zip(faces) {
        for (x, field) in &con.fields {
        for arg in args {
        if con.dims.is_empty() {
        if found.sort != wanted.sort || wanted.indices.is_empty() {
        if self.nothing_open()
        if short && args.is_empty() || !short && args.len() != con.dims.len() {
        if short {
        kind: Kind,
        let ((head, args), place) = (self.head_and_args(t), self.tree.at(t));
        let (con, place, mut args) = (
        let (cx, x) = self.bind(cx, Called::Hint(name), family);
        let (fields, given) = (
        let (head, params) = (
        let (head, params) = (self.mk(Node::PathCon(id, levels)), self.own_params(of, cx));
        let (mut outside, mut dead) = (params.cx.k.env, Vec::new());
        let (mut scope, mut all) = (Scope { list, ..cx.k.env }, Vec::new());
        let (of, mut all) = (Of { sig, con, outside }, Vec::new());
        let (params, again) = (
        let (params, wire) = (sig.sorts[0].params.cx, sig.wire);
        let at = Position {
        let both = [found, wanted].map(|it| self.m.apps(x, it.indices.iter().copied()));
        let data = self.m.data(data);
        let data = self.m.data_id(wire);
        let each = con.fields.iter().zip(&con.places.implicit).zip(written);
        let faces = Vec::from_iter(sig.cons.iter().map(|it| it.faces_at.clone()));
        let family = (sort.indices.iter().rev()).fold(self.mk(Node::Type(zero)), |cod, it| {
        let family = self.m.eval_in(Scope { list, ..cx.k.env }, family);
        let found = Position {
        let id = ConId(of.sig.own.1.0 + c as u32);
        let left = |b| self.is_open(b) && self.role(b) != Role::Hole;
        let levels = self.own_levels();
        let levels = self.own_levels();
        let list = self
        let list = self.m.cut(cx.k.env.list, sort.params.tele.len() as u32);
        let live = self.m.restate(cx.k, &dead);
        let loaded = self.m.install(&part);
        let mark = self.mark();
        let mut blanks = (0..self.mark().blanks).map(BlankId);
        let mut cx = self.with_ambient(params.cx, |it| it.again = again);
        let name = antt_tree::names::bare(self.tree.name(self.tree[sort.d].name.name));
        let name = self.m.name(name);
        let position = Thing::Decl(of.sig.sorts[at.sort as usize].d);
        let recursive = |x| {
        let short = written.len() < con.fields.len();
        let sort = &of.sig.sorts[wanted.sort as usize];
        let tm = self.face_form(of, cx, t, at, short)?;
        let tm = self.face_term(of, cx, t, at, None)?;
        let written = self.assigned(&con.places.implicit, &mut args);
        let zero = self.m.level_nat(0);
        loaded.ok()?;
        match faces {
        match kind {
        mut part: Vec<u8>,
        None
        of: &Of,
        of: &Of,
        of: &Of,
        Ok(())
        Ok(self.m.out().app(head, &[params, all].concat()))
        Ok(tm)
        Ok(tm)
        Position {
        self.horizon(mark, Ends::ItsOwn)?;
        self.lands_at(of, cx, &found, at, place)?;
        self.m.deeper();
        self.m.out().app(head, &[&params, indices].concat())
        self.mark_read(t);
        self.same_types(cx, at, both, false, of_a_term)
        self.stands_at(tm, self.tree.at(t));
        self.tell_later(move |el, made| {
        short: Option<NotASignature>,
        short: Option<NotASignature>,
        t: TmId,
        t: TmId,
        t: TmId,
        use NotASignature::*;
        while self.a_last_word(mark, Ending::Text, false)? {
        {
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
        });
        });
        };
        };
        };
        };
    ) -> Option<Place> {
    ) -> Res {
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    /// `fields`: where the fields were read.
    /// `short`: it stands at a field of an earlier constructor, of whose arguments the λs around have bound too few.
    /// A check waits to the end of its face.
    /// for the sort.
    /// The kernel has refused the declaration. If the fault is in a face, the refusal stands there.
    /// the parameters and the external fields
    /// the two ends of a path type
    /// While they or a blank are open, the indices at which a term lands are those of its position. A variable stands
    con: &'s Con,
    Ends(TmId, TmId),
    fn earlier_constructor(
    fn face_form(
    fn face_term(
    fn fault_in_a_face(
    fn lands_at(&mut self, of: &Of, cx: Cx, found: &Position, wanted: &Position, at: Place) -> Res {
    fn own_params(&mut self, of: &Of, cx: Cx) -> Vec<Tm> {
    fn position_under(&mut self, at: &Position, s: Subst) -> Position {
    fn sort_at(&mut self, of: &Of, cx: Cx, sort: u32, indices: &[Tm]) -> Tm {
    fn values_in(&mut self, at: Scope, all: &[At]) -> Vec<Val> {
    fn whole_face(&mut self, of: &Of, cx: Cx, t: TmId, at: &Position) -> Res<Tm> {
    indices: Vec<Val>,
    outside: Scope,
    pub fn boundary_of(
    pub fn look_for_the_fault_in_a_face(&mut self, sig: &Sig, kind: Kind, part: Vec<u8>) {
    sig: &'s Sig,
    sort: u32,
    Written(List<Face>),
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
#[derive(Clone)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The boundary of a path constructor, by the closed grammar of faces (s4 §4.9).
/// The constructor whose faces are read.
/// Where a face term stands: a sort at these indices.
impl El<'_, '_> {
pub enum Faces {
struct Of<'s> {
struct Position {
use antt_tree::finding::{ConstructorArity, KernelKind, Kind, NotASignature, Thing, TypeMismatch};
use antt_tree::made::Dead;
use antt_tree::syntax::{ArgKind, Coercion, Face, LamBinder, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{BlankId, ConId, Name, Node, Open, Scope, Subst, Tm, Val};
use crate::data::{At, Con, Field, Sig};
use crate::rules::of_a_term;
use crate::unify::Asked;
use crate::wait::{Ending, Ends, Role};
use crate::{Called, Cx, El, Goal, Named, Res};
}
}
}
}
