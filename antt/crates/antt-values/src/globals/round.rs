













                            && m.are_written_so(at, indices, seen)
                            && m.is_that_telescope(over, (names, doms), seen)
                            doms,
                            indices,
                            names,
                            None => Ok(()),
                            Some(put) => want(nodes.is(m, nodes.root(r)?, put, false), CUT.0),
                            sort,
                        // (a long body comes late)
                        Field::Rec {
                        FieldOf::Rec(_, over, of, at),
                        kept.boundary.as_flattened(),
                        let its = (r.parameters()?, r.wide()?, r.u8()?);
                        match body.take_if(|_| its.2 == 0) {
                        of == sort
                        put.boundary.as_flattened(),
                        seen,
                        want((its.0, its.1, its.2 % 5) == (levels, rank, kind), CUT.0)?;
                        want(nodes.is(m, nodes.root(r)?, put, false), CUT.0)
                        want(nodes.is(m, nodes.root(r)?, ty, false), CUT.0)?;
                        }
                        },
                    && (put.fields.iter().zip(&kept.fields)).all(|both| field(m, seen, both))
                    && m.are_named_so(&Vec::from_iter(names), &kept.names)
                    && m.are_written_so(
                    && m.are_written_so(&put.indices, &kept.indices, seen)
                    && self.are_named_so(&[terms.binder(put)], &[terms.binder(kept)])
                    (
                    (&FieldOf::Ext(_, put), &Field::Ext(kept)) => m.is_written_so(put, kept, seen),
                    )
                    ) => {
                    .all(|(put, kept)| m.is_that_telescope(put, (&kept.names, &kept.indices), seen))
                    _ => false,
                    _ => return false,
                    Body::Defined(it) => it,
                    FieldOf::Ext(x, _) | FieldOf::Rec(x, ..) => x,
                    m.holds_read(s.item(0, outer), |m, nodes, r| {
                    None => Ok(()),
                    Some((put, Late::Given(part))) => m.holds_read(part, |m, nodes, r| {
                    Some(_) => Err(CUT),
                    }
                    }),
                    })?;
                && (sorts.iter().zip(&it.sorts))
                && (sorts.len(), cons.len()) == (it.sorts.len(), it.cons.len())
                && cons.iter().zip(&it.cons).all(|both| con(m, seen, both))
                && m.is_that_telescope(fields, (labels, &it.fields), seen)
                && m.is_that_telescope(params, (&it.names, &it.params), seen)
                && m.is_that_telescope(params, (&it.names, &it.params), seen)
                (item(d.0), s) == (item(e.0), r) && levels(l, m)
                (put.sort, put.fields.len()) == (kept.sort, kept.fields.len())
                _ => return false,
                if let Some((levels, rank, kind, ty)) = stated {
                let f = self.as_on_the_wire(f, false);
                let field = |m: &mut Self, seen: &mut Seen, both| match both {
                let name = |it: &FieldOf| match *it {
                let names = put.fields.iter().map(name).chain(put.dims.iter().copied());
                match body.map(|put| (put, s.late(outer))) {
                Node::App(it, _) => it,
                Node::Def(d, _) if names.next().is_some() => match self.def(d).body {
                Node::Ext(..) => return true,
                Node::Pi(_, it) | Node::Let(_, _, it) | Node::Lam(_, it) | Node::The(_, it) => it,
                self.out().app(f, args)
                terms.labels(l) == terms.labels(m)
                terms.tag(put) == terms.tag(kept)
                }
                }
                },
                };
                };
            && (put.iter().zip(kept)).all(|(&a, &b)| self.is_written_so(a, b, seen))
            && (put.iter().zip(kept)).all(|(&x, &y)| x == y || unnamed(x) && unnamed(y))
            && (xs.is_empty() || self.are_named_so(xs, ys))
            && self.are_written_so(terms.children(put), terms.children(kept), seen)
            (levels, universe) == (it.levels, it.universe)
            (levels, universe) == (it.levels, it.universe)
            (Node::Big(n), Node::Big(m)) => n == m,
            (Node::Char(c), Node::Char(d)) => c == d,
            (Node::Con(c, _), Node::Con(d, _)) => con(c) == con(d),
            (Node::Data(d, s, l), Node::Data(e, r, m))
            (Node::Def(d, l), Node::Def(e, m)) => item(d.0) == item(e.0) && levels(l, m),
            (Node::Ext(n, ..), Node::Ext(m, ..)) => n == m,
            (Node::Lam(crate::term::Binder::Proof(_), _), _) => terms.tag(put) == terms.tag(kept),
            (Node::Nat(n), Node::Nat(m)) => n == m,
            (Node::PathCon(c, l), Node::PathCon(d, m)) => con(c) == con(d) && levels(l, m),
            (Node::Proj(_, f), Node::Proj(_, g)) | (Node::Str(f), Node::Str(g)) => f == g,
            (Node::Record(d, l), Node::Record(e, m)) => d == e && levels(l, m),
            (Node::RecTy(l, _), Node::RecTy(m, _)) | (Node::Rec(l, _), Node::Rec(m, _)) => {
            (Node::Sym(p), Node::Sym(q)) => item(p.0) == item(q.0),
            (Node::Type(l), Node::Type(m)) => l == m,
            (Node::Var(x), Node::Var(y)) => x == y,
            _ => self.without_redex(t),
            _ => {
            _ if plain || self.terms.eliminated(t).is_none() => t,
            kept.is_ok()
            let con = |m: &mut Self, seen: &mut Seen, (put, kept): (&ConOf, &Con)| {
            let kept = m.asking(|m, s| {
            Node::App(f, args) if let Node::Both(..) | Node::Moved(..) = self.node(f) => {
            Node::Both(first, _) => first,
            Node::Moved(inner, with) => self.instantiate(inner, with),
            return true;
            self.as_on_the_wire(next, false)
            t
            ty = match self.node(ty) {
            | (Node::Elim(d, s, l, ..), Node::Elim(e, r, m, ..)) => {
            }
            }
            }
            }
            }
            });
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (levels, universe): (u32, Level),
        (levels, universe): (u32, Level),
        (names, types): (&[Name], &[Tm]),
        alike
        cons: &[ConOf],
        done.unwrap_or_else(|stopped| stopped.go_on())
        fields: &Named,
        if next == t {
        if put == kept || !seen.insert((put, kept)) {
        let (beside, asked) = (self.meter.for_nothing(), self.pen.asked_so_far());
        let (put, terms) = (self.as_on_the_wire(put, false), self.terms);
        let (xs, ts): (Vec<_>, Vec<_>) = put.iter().copied().unzip();
        let [xs, ys] = [put, kept].map(|t| terms.dimensions(t));
        let alike = match (terms.node(put), terms.node(kept)) {
        let con = |c| (item(self.con_place(c).0.0), self.con_place(c).1);
        let d = self.data_id(outer);
        let done = self.catch(|m| work(m, &mut Seen::default()));
        let it = self.data(d);
        let it = self.record(r);
        let item = |id: u32| self.outer_id(id).1;
        let labels = self.terms.labels(it.labels);
        let levels = |l: Levels, m: Levels| terms.levels(l) == terms.levels(m);
        let meter = std::mem::replace(&mut self.meter, beside);
        let mut names = 0..4;
        let next = match self.node(t) {
        let r = self.record_id(outer);
        let unnamed = |x: Name| x == Name(0) || self.terms.spelling(x).eq(*b"_");
        loop {
        mut body: Option<Tm>,
        outer: u32,
        outer: u32,
        outer: u32,
        params: &Named,
        params: &Named,
        put.len() == kept.len()
        put.len() == kept.len()
        put: &Named,
        seen: &mut Seen,
        self.are_named_so(&xs, names) && self.are_written_so(&ts, types, seen)
        self.at_no_charge(|m, _| {
        self.at_no_charge(|m, seen| {
        self.at_no_charge(|m, seen| {
        self.definition_is_kept(outer, Some((0, rank, 3, bound)), None)
        self.meter = meter;
        self.meter.probe();
        self.meter.probe();
        self.pen.asked_no_more(asked);
        sorts: &[Named],
        stated: Option<(u32, u128, u8, Tm)>,
        }
        }
        }
        } else {
        })
        })
        })
        };
        };
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    /// `stated`: how many levels, the rank, the kind on the wire and the type, if they are to be held.
    /// As far as the texts show. Nothing but the round trip goes by it, so no read is noted.
    /// Without what the wire has no form for at its root, and with no introduction under an elimination there.
    fn are_named_so(&self, put: &[Name], kept: &[Name]) -> bool {
    fn are_written_so(&mut self, put: &[Tm], kept: &[Tm], seen: &mut Seen) -> bool {
    fn at_no_charge(&mut self, work: impl FnOnce(&mut Self, &mut Seen) -> bool) -> bool {
    fn is_that_telescope(
    fn is_written_so(&mut self, put: Tm, kept: Tm, seen: &mut Seen) -> bool {
    pub fn data_is_kept(
    pub fn definition_is_kept(
    pub fn ends_in_a_path(&mut self, mut ty: Tm) -> bool {
    pub fn record_is_kept(
    pub fn symbol_is_kept(&mut self, outer: u32, rank: u128, bound: Tm) -> bool {
    pub(super) fn as_on_the_wire(&mut self, t: Tm, plain: bool) -> Tm {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The round trip: what the source has kept of an item that this task has put is held to the terms that were put.
impl Machine<'_> {
type Seen = Set<(Tm, Tm)>;
use crate::hash::Set;
use crate::limit::want;
use crate::load::CUT;
use crate::machine::Machine;
use crate::term::{Levels, Name, Node, Tm};
use crate::write::{ConOf, FieldOf, Named};
use super::*;
use super::need::Late;
}
