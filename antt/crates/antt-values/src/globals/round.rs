// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The round trip: what the source has kept of an item that this task has put is held to the terms that were put.

use super::need::Late;
use super::*;
use crate::hash::Set;
use crate::limit::want;
use crate::load::CUT;
use crate::machine::Machine;
use crate::term::{Levels, Name, Node, Tm};
use crate::write::{ConOf, FieldOf, Named};

type Seen = Set<(Tm, Tm)>;

impl Machine<'_> {
    /// `stated`: how many levels, the rank, the kind on the wire and the type, if they are to be held.
    pub fn definition_is_kept(
        &mut self,
        outer: u32,
        stated: Option<(u32, u128, u8, Tm)>,
        mut body: Option<Tm>,
    ) -> bool {
        self.at_no_charge(|m, _| {
            let kept = m.asking(|m, s| {
                if let Some((levels, rank, kind, ty)) = stated {
                    m.holds_read(s.item(0, outer), |m, nodes, r| {
                        let its = (r.parameters()?, r.wide()?, r.u8()?);
                        // (a long body comes late)
                        want((its.0, its.1, its.2 % 5) == (levels, rank, kind), CUT.0)?;
                        want(nodes.is(m, nodes.root(r)?, ty, false), CUT.0)?;
                        match body.take_if(|_| its.2 == 0) {
                            Some(put) => want(nodes.is(m, nodes.root(r)?, put, false), CUT.0),
                            None => Ok(()),
                        }
                    })?;
                }
                match body.map(|put| (put, s.late(outer))) {
                    None => Ok(()),
                    Some((put, Late::Given(part))) => m.holds_read(part, |m, nodes, r| {
                        want(nodes.is(m, nodes.root(r)?, put, false), CUT.0)
                    }),
                    Some(_) => Err(CUT),
                }
            });
            kept.is_ok()
        })
    }

    /// As far as the texts show. Nothing but the round trip goes by it, so no read is noted.
    pub fn ends_in_a_path(&mut self, mut ty: Tm) -> bool {
        let mut names = 0..4;
        loop {
            ty = match self.node(ty) {
                Node::Ext(..) => return true,
                Node::Pi(_, it) | Node::Let(_, _, it) | Node::Lam(_, it) | Node::The(_, it) => it,
                Node::App(it, _) => it,
                Node::Def(d, _) if names.next().is_some() => match self.def(d).body {
                    Body::Defined(it) => it,
                    _ => return false,
                },
                _ => return false,
            }
        }
    }

    pub fn symbol_is_kept(&mut self, outer: u32, rank: u128, bound: Tm) -> bool {
        self.definition_is_kept(outer, Some((0, rank, 3, bound)), None)
    }

    pub fn data_is_kept(
        &mut self,
        outer: u32,
        (levels, universe): (u32, Level),
        params: &Named,
        sorts: &[Named],
        cons: &[ConOf],
    ) -> bool {
        let d = self.data_id(outer);
        let it = self.data(d);
        self.at_no_charge(|m, seen| {
            let con = |m: &mut Self, seen: &mut Seen, (put, kept): (&ConOf, &Con)| {
                let field = |m: &mut Self, seen: &mut Seen, both| match both {
                    (&FieldOf::Ext(_, put), &Field::Ext(kept)) => m.is_written_so(put, kept, seen),
                    (
                        FieldOf::Rec(_, over, of, at),
                        Field::Rec {
                            doms,
                            names,
                            sort,
                            indices,
                        },
                    ) => {
                        of == sort
                            && m.is_that_telescope(over, (names, doms), seen)
                            && m.are_written_so(at, indices, seen)
                    }
                    _ => false,
                };
                let name = |it: &FieldOf| match *it {
                    FieldOf::Ext(x, _) | FieldOf::Rec(x, ..) => x,
                };
                let names = put.fields.iter().map(name).chain(put.dims.iter().copied());
                (put.sort, put.fields.len()) == (kept.sort, kept.fields.len())
                    && m.are_named_so(&Vec::from_iter(names), &kept.names)
                    && (put.fields.iter().zip(&kept.fields)).all(|both| field(m, seen, both))
                    && m.are_written_so(&put.indices, &kept.indices, seen)
                    && m.are_written_so(
                        put.boundary.as_flattened(),
                        kept.boundary.as_flattened(),
                        seen,
                    )
            };
            (levels, universe) == (it.levels, it.universe)
                && (sorts.len(), cons.len()) == (it.sorts.len(), it.cons.len())
