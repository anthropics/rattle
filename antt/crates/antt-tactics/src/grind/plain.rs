












                        .into_iter()
                        .map(|it| (it.0, it.1, is)),
                        false => vec![entries(tc, cx, ty, c)],
                        let own = all.into_iter().zip(&info.recs).filter(|it| it.1.is_none());
                        todo.extend(own.map(|(it, _)| (it.0, it.1, is)));
                        true => at_each_constant(tc, cx, ty, c),
                    continue;
                    continue;
                    entries(tc, cx, ty, FIELDS)
                    for all in fields {
                    left += FOR_FAMILIES * u32::from(!std::mem::replace(&mut met_a_family, true));
                    let fields = match family {
                    let indices = entries(tc, cx, ty, antt_values::cube::INDICES);
                    return false;
                    return false;
                    return false;
                    return false;
                    todo.extend(indices.into_iter().map(|it| (it.0, it.1, is)));
                    todo.push((cx, line, Is::ASet));
                    || data.cons.iter().any(|c| c.dims > 0)
                    || data.sorts.len() > 1
                    }
                    };
                (cx, values[k]) = tc.m.assume(cx, it);
                );
                .all(|it| matches!(tc.m.node(it[0]), Node::Eq(..)))
                .iter()
                for (c, info) in (0..).zip(&data.info().cons) {
                if (sets.iter()).any(|it: &(DataId, Run)| it.0 == d && it.1.same(params)) {
                if d == le || data.cons.is_empty() && data.info().plain || truncates(tc, data) {
                if family {
                if is != Is::NoValue {
                let (cx, x) = tc.m.assume(cx, dom);
                let data = tc.m.data(d);
                let family = !data.info().plain;
                let params = args.to(data.params.len());
                let Some((_, _, line)) = tc.ends(ty) else {
                let Some((dom, _)) = tc.term_pi(ty) else {
                sets.push((d, params));
                todo.extend(
                todo.push((cx, tc.m.pi_cod(ty, x), is));
                {
                }
                }
                }
                }
                }
                } else if is != Is::ASet
                } else if may_be_a_loop(tc, cx, line) {
                };
                };
            && (ends == [Some(1), Some(2)] || ends == [Some(2), Some(1)])
            && c.boundary
            && c.fields.iter().all(bare)
            && c.fields.len() == 2
            && data.cons.iter().all(|c| c.fields.is_empty());
            && data.info().plain
            && data.sorts.len() == 1
            _ => return false,
            all.push((cx, it));
            break;
            data.cons.iter().any(|c| c.dims > 0) && !truncates(tc, data)
            if k != at {
            let data = tc.m.data(d);
            let it = tc.m.entry_type(ty, c, k, |_, j| values[j]);
            return false;
            return None;
            values.push(Val::con0(constant));
            View::App(..) | View::Elim(..) if is == Is::NoValue => {}
            View::Data(d, _, _, args) => {
            View::Ext(..) => {
            View::Pi(..) => {
            View::Record(..) | View::RecTy(..) => {
            View::Rigid(.., args) if is == Is::NoValue && !args.is_empty() => {}
            }
            }
            }
            }
            }
        (cx, at[k]) = tc.m.assume(cx, it);
        (cx, x) = tc.m.assume(cx, dom);
        (named[k] && bare).then_some((k, data.first_con.0, data.cons.len() as u32))
        // (variables under the two fields and the dimension)
        _ => false,
        all
        all.push((cx, it));
        at.push(x);
        c.dims == 1
        for k in 0..tele.len() {
        if left == 0 {
        left -= 1;
        let (it, x) = (tc.m.entry_type(ty, which, k, |_, j| at[j]), Val::NONE);
        let (mut cx, mut all, mut values) = (cx, Vec::new(), Vec::new());
        let bare = data.info().closed
        let data = tc.m.data(d);
        let ends = Vec::from_iter(c.boundary.iter().map(|it| tc.m.terms.var(it[1])));
        let head = tc.m.force(it.1);
        let Some((dom, pi)) = tc.term_pi(ty) else {
        let ty = tc.m.force(ty);
        let View::Data(d, ..) = tc.m.view(head) else {
        let x;
        match tc.m.view(ty) {
        return vec![plain];
        ty = tc.m.pi_cod(pi, x);
        View::Data(d, ..) => {
        View::Type(_) | View::Pi(..) => true,
        }
        }
        }
        }
        };
        };
    (first..first + many).map(each).collect()
    /// it holds nothing to compute with
    all
    AProposition,
    ASet,
    data.sorts.len() == 1 && data.sorts[0].indices.is_empty() && data.cons.iter().any(joins)
    each_part(tc, kit.le.0, (cx, ty), Is::AProposition)
    each_part(tc, kit.le.0, (cx, ty), Is::NoValue)
    for _ in 0..PARTS {
    for k in 0..tc.m.tele(ty, which).len() {
    Kit::of(tc, pieces).is_some_and(|kit| a_proposition(tc, &kit, cx, goal))
    Kit::of(tc, pieces).is_some_and(|kit| no_value(tc, &kit, cx, goal))
    let (mut all, mut at) = (Vec::new(), Vec::new());
    let (mut todo, mut left, mut met_a_family) = (vec![(cx, whole, is)], PARTS, false);
    let (plain, tele) = (entries(tc, cx, ty, c), tc.m.tele(ty, c));
    let bare = |it: &Field| matches!(it, Field::Rec { doms, .. } if doms.is_empty());
    let constants = |(k, it): (usize, &(Cx, Val))| {
    let each = |constant| {
    let joins = |c: &antt_values::globals::Con| {
    let mut sets = Vec::new();
    let named = tc.m.named_later(tele);
    let Some((at, first, many)) = plain.iter().enumerate().find_map(constants) else {
    let ty = tc.m.force(ty);
    match tc.m.view(ty) {
    NoValue,
    true
    while let Some((cx, ty, is)) = todo.pop() {
    }
    }
    }
    }
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Whether a goal is plainly a proposition, and whether it asks for a value. `search` asks both, and so does a call.
/// a truncation, or a path in what is plainly a set.
/// A truncation: one sort, no index, and a constructor that joins any two elements.
/// How many parts are looked at, and how many more once a family is met.
/// that is applied, or a path that cannot be a loop.
/// The same for a constructor's fields, once for each constant of the first field that is of an enumeration and named by a later type.
/// The types of a telescope, each under variables for those before it.
/// Through the ends of functions, it is a universe, or data with path constructors that is no truncation; or it is too long to tell.
/// Whether no proof of the goal holds a value that other text could compute with: each part is plainly a proposition, a stuck type
/// Whether the goal is a proposition by its form: through records and the ends of functions, each part is an order, an empty type,
const FOR_FAMILIES: u32 = 200;
const PARTS: u32 = 64;
enum Is {
fn at_each_constant(tc: &mut Tc, cx: Cx, ty: Val, c: u32) -> Vec<Vec<(Cx, Val)>> {
fn each_part(tc: &mut Tc, le: DataId, (cx, whole): (Cx, Val), is: Is) -> bool {
fn entries(tc: &mut Tc, mut cx: Cx, ty: Val, which: u32) -> Vec<(Cx, Val)> {
fn may_be_a_loop(tc: &mut Tc, mut cx: Cx, mut ty: Val) -> bool {
fn truncates(tc: &Tc, data: &Data) -> bool {
pub fn a_proposition(tc: &mut Tc, kit: &Kit, cx: Cx, ty: Val) -> bool {
pub fn asks_for_no_value(tc: &mut Tc, (cx, goal): (Cx, Val), pieces: &[Piece]) -> bool {
pub fn is_plainly_a_proposition(tc: &mut Tc, (cx, goal): (Cx, Val), pieces: &[Piece]) -> bool {
pub fn no_value(tc: &mut Tc, kit: &Kit, cx: Cx, ty: Val) -> bool {
use antt_values::cube::FIELDS;
use antt_values::globals::{Data, Field};
use antt_values::{Cx, DataId, Node, Run, Val, View};
use crate::omega::kit::{Kit, Piece};
use crate::Tc;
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
