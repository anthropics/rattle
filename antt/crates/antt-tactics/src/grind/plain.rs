// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a goal is plainly a proposition, and whether it asks for a value. `search` asks both, and so does a call.

use crate::Tc;
use crate::omega::kit::{Kit, Piece};
use antt_values::cube::FIELDS;
use antt_values::globals::{Data, Field};
use antt_values::{Cx, DataId, Node, Run, Val, View};

/// How many parts are looked at, and how many more once a family is met.
const PARTS: u32 = 64;
const FOR_FAMILIES: u32 = 200;

#[derive(Clone, Copy, PartialEq)]
enum Is {
    AProposition,
    ASet,
    /// it holds nothing to compute with
    NoValue,
}

/// Whether the goal is a proposition by its form: through records and the ends of functions, each part is an order, an empty type,
/// a truncation, or a path in what is plainly a set.
pub fn is_plainly_a_proposition(tc: &mut Tc, (cx, goal): (Cx, Val), pieces: &[Piece]) -> bool {
    Kit::of(tc, pieces).is_some_and(|kit| a_proposition(tc, &kit, cx, goal))
}

/// Whether no proof of the goal holds a value that other text could compute with: each part is plainly a proposition, a stuck type
/// that is applied, or a path that cannot be a loop.
pub fn asks_for_no_value(tc: &mut Tc, (cx, goal): (Cx, Val), pieces: &[Piece]) -> bool {
    Kit::of(tc, pieces).is_some_and(|kit| no_value(tc, &kit, cx, goal))
}

pub fn a_proposition(tc: &mut Tc, kit: &Kit, cx: Cx, ty: Val) -> bool {
    each_part(tc, kit.le.0, (cx, ty), Is::AProposition)
}

pub fn no_value(tc: &mut Tc, kit: &Kit, cx: Cx, ty: Val) -> bool {
    each_part(tc, kit.le.0, (cx, ty), Is::NoValue)
}

/// A truncation: one sort, no index, and a constructor that joins any two elements.
fn truncates(tc: &Tc, data: &Data) -> bool {
    let bare = |it: &Field| matches!(it, Field::Rec { doms, .. } if doms.is_empty());
    let joins = |c: &antt_values::globals::Con| {
        // (variables under the two fields and the dimension)
        let ends = Vec::from_iter(c.boundary.iter().map(|it| tc.m.terms.var(it[1])));
        c.dims == 1
            && c.fields.len() == 2
            && c.fields.iter().all(bare)
            && c.boundary
                .iter()
                .all(|it| matches!(tc.m.node(it[0]), Node::Eq(..)))
            && (ends == [Some(1), Some(2)] || ends == [Some(2), Some(1)])
    };
    data.sorts.len() == 1 && data.sorts[0].indices.is_empty() && data.cons.iter().any(joins)
}

fn each_part(tc: &mut Tc, le: DataId, (cx, whole): (Cx, Val), is: Is) -> bool {
    let (mut todo, mut left, mut met_a_family) = (vec![(cx, whole, is)], PARTS, false);
    let mut sets = Vec::new();
    while let Some((cx, ty, is)) = todo.pop() {
        if left == 0 {
            return false;
        }
        left -= 1;
        let ty = tc.m.force(ty);
        match tc.m.view(ty) {
            View::Record(..) | View::RecTy(..) => {
                todo.extend(
                    entries(tc, cx, ty, FIELDS)
                        .into_iter()
                        .map(|it| (it.0, it.1, is)),
                );
            }
            View::Pi(..) => {
                let Some((dom, _)) = tc.term_pi(ty) else {
                    return false;
                };
                let (cx, x) = tc.m.assume(cx, dom);
                todo.push((cx, tc.m.pi_cod(ty, x), is));
            }
            View::Ext(..) => {
                let Some((_, _, line)) = tc.ends(ty) else {
                    return false;
                };
                if is != Is::NoValue {
                    todo.push((cx, line, Is::ASet));
                } else if may_be_a_loop(tc, cx, line) {
                    return false;
                }
            }
            View::Data(d, _, _, args) => {
                let data = tc.m.data(d);
                if d == le || data.cons.is_empty() && data.info().plain || truncates(tc, data) {
                    continue;
                } else if is != Is::ASet
                    || data.sorts.len() > 1
