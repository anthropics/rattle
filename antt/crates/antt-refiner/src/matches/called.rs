// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hypothesis at its arguments, as the call whose value it is: matches 11.8 read backward.

use super::calls::Step;
use super::clauses::bits;
use super::{Judge, K, V};
use crate::{Cx, El};
use antt_matches::sem::{Ask, Hint, Sem};
use antt_matches::state::{ColumnThen, NodeKind, NodeRecord, Nodes, Part, Present};
use antt_values::hash::{Map, Set};
use antt_values::{Binder, Kind, Machine, Name, Node, Tag, Tm, Val};

/// The hypothesis at arguments and the call, both under so many λs.
pub type Pair = ([Tm; 2], u32);

/// The function that is called, as the node keeps it.
struct Callee<'a> {
    level: u32,
    sort: u32,
    telescope: &'a [Present<K>],
    columns: &'a [ColumnThen<K>],
    equations: usize,
    component: Option<usize>,
}

impl Judge<'_, '_, '_> {
    /// Of each of these hypotheses, at `most` parts of an argument; the longest application comes first. `of`: the levels at which the
    /// function and its block stand in `cx`.
    pub fn as_calls(
        &mut self,
        cx: Cx,
        nodes: &Nodes<K>,
        of: (u32, &[u32]),
        hypotheses: &[u32],
        (most, short): (usize, bool),
    ) -> Vec<Pair> {
        let mut pairs = Vec::new();
        for node in &nodes.list {
            let (NodeKind::Ind(it) | NodeKind::Rec(it)) = &node.kind else {
                continue;
            };
            let callees = match &it.block {
                None => vec![Callee {
                    level: of.0,
                    sort: it.sort.1,
                    telescope: &node.telescope,
                    columns: &node.columns,
                    equations: it.indices.len(),
                    component: None,
                }],
                Some(block) => Vec::from_iter(block.iter().zip(of.1).map(|(it, &level)| Callee {
                    level,
                    sort: it.sort.1,
                    telescope: &it.telescope,
                    columns: &it.columns,
                    equations: it.indices.len(),
                    component: it.component,
                })),
            };
            let outer = std::mem::replace(&mut self.cx, cx);
            for (hypothesis, part) in self
                .smaller(nodes, node, hypotheses, most)
                .unwrap_or_default()
            {
                for callee in &callees {
                    let found =
                        self.scope(|j| j.its_calls(nodes, node, callee, hypothesis, (part, short)));
                    pairs.extend(found.unwrap_or_default());
                }
            }
            self.cx = outer;
        }
        pairs
    }

    /// The recursive parts of the node's argument, each with its type and after the hypothesis at it. A memo holds, for the r-th recursive
    /// field, its hypothesis at `2r` and the memo beneath it at `2r + 1`.
    fn smaller(
        &mut self,
        nodes: &Nodes<K>,
        node: &NodeRecord<K>,
        wanted: &[u32],
        most: usize,
    ) -> Ask<Vec<(Tm, [Val; 2])>> {
        let (mut all, mut todo) = (Vec::new(), Vec::new());
        let now = |j: &mut Self, part| {
            let row = node
                .telescope
                .iter()
                .find(|row| row.part == part)
                .expect("the node's own");
            let (value, ty) = row.held.read(j, &nodes.label.trail)?;
            Ok([value.val, ty.expect("a type").val])
        };
        for row in &node.telescope {
            let (of, list) = match row.part {
                Part::Hypothesis(k) => (Part::Field(k), &mut all),
                Part::Below => (Part::InHand, &mut todo),
                _ => continue,
            };
            let h = now(self, row.part)?[0];
            if h.tag() == Tag::Var && wanted.contains(&self.el.m.aux(h)) {
                list.push((
                    self.el.mk(Node::Var(self.cx.index(self.el.m.aux(h)))),
                    now(self, of)?,
                ));
            }
        }
        while let Some((memo, [whole, ty])) = todo.pop() {
            let (whole, ty) = (self.head(whole)?, self.head(ty)?);
            let Some((c, fields)) = self.el.m.as_con(whole).filter(|_| whole.tag() == Tag::Con)
            else {
                continue;
            };
            let (fields, recs) = (
                self.fields_at(c, ty, &fields.to_vec()),
                &self.el.m.con_of(c).3.recs,
            );
            for (r, k) in (0..recs.len()).filter(|&k| recs[k].is_some()).enumerate() {
                let (part, here) = (
                    [fields[k].value.val, fields[k].ty.val],
                    self.el.component(memo, 2 * r),
                );
                all.extend((all.len() < most).then_some((here, part)));
                if all.len() < most && recs[k].as_ref().is_some_and(|it| it.doms == 0) {
                    todo.push((self.el.component(memo, 2 * r + 1), part));
                }
            }
        }
        Ok(all)
    }

    /// With a variable for each argument that a call may choose; if `short`, then with the last of them left off, one by one.
    fn its_calls(
        &mut self,
        nodes: &Nodes<K>,
        node: &NodeRecord<K>,
        callee: &Callee,
        hypothesis: Tm,
        ([mut part, ty], short): ([Val; 2], bool),
    ) -> Ask<Vec<Pair>> {
        // What stands on the hypothesis: values, a cube's by its first dimension; none: a component.
        let (from, mut on, mut names) =
            (self.cx.depth(), Vec::<(Option<Val>, _)>::new(), Vec::new());
        let mut sort = self.head(ty)?;
        while self.kind(sort) == Some(Kind::Pi) {
            let dom = self.el.m.pi_dom(sort);
            let x = self.binder(dom, Hint::Nothing).1.val;
            (part, sort) = (self.el.m.app(part, x), self.el.m.pi_cod(sort, x));
            sort = self.head(sort)?;
            on.push((Some(x), None));
            names.push(self.el.m.name("x"));
        }
        if self.el.m.part(sort, 1) != Val::nat(callee.sort.into()) {
            return Ok(Vec::new());
        }
        on.extend(callee.component.map(|_| (None, None)));
        let (mut theta, mut beyond) = (self.numbered(Vec::new()), Vec::new());
        // (the hypothesis takes a dimension of a goal that is no type as a path does, and the call as a function does)
        let brought = |row: &Present<K>| row.part == Part::BroughtIn;
        let lines = (callee.telescope.iter()).any(|row| brought(row) && row.cube.is_some());
        for row in callee.telescope {
            let past = lines && brought(row);
            let taken = past || matches!(row.part, Part::Reach | Part::After);
            let value: V = match row.part {
                Part::InHand => {
                    for _ in 0..callee.equations {
                        on.push((Some(self.refl_at(part.into(), part.into()).val), None));
                    }
                    part.into()
                }
                _ if past || taken && row.place.is_some() => {
                    names.push(self.bound(row.was).name);
                    let ty = row
