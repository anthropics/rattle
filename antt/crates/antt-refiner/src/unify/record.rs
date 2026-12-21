// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blanks at record types, and at types with one element (s5 §5.2).

use super::Spine;
use super::solve::{extended, invert};
use super::{A_LOOK, Compared};
use crate::wait::{Mark, On, Role, Stage};
use crate::{El, Res, told};
use antt_tree::Place;
use antt_tree::finding::{BlankOrigin, Thing};
use antt_values::conv::Reads;
use antt_values::cube::FIELDS;
use antt_values::{
    At, Binder, BlankId, Cx, Entry, Kind, Machine, Node, Open, Ren, Set, Tm, Val, View,
};
use std::iter::successors;

/// The term under a λ for each variable of `inner` beyond the first `depth`.
fn abstracted(m: &mut Machine, inner: Cx, depth: u32, mut t: Tm) -> Tm {
    let x = m.name("x");
    for l in (depth..inner.depth).rev() {
        let binder = match m.entry_at(inner, l) {
            Entry::Dim => Binder::Dim,
            Entry::Cof => Binder::Cof,
            _ => Binder::Term,
        };
        t = m.out().lam(x, binder, t);
    }
    t
}

fn part_of(el: &mut El, from: BlankId, cx: Cx, ty: Val, what: BlankOrigin) -> crate::Out {
    let (id, mut out) = el.blank_like(from, cx, ty, what, Role::Free);
    let mut dead = el.m.row(from).dead().to_vec();
    dead.retain(|&l| l < el.m.row(id).cx.depth);
    if !dead.is_empty() {
        el.m.prune(id, &dead);
        out.val = el.m.peek(out.val);
    }
    out
}

/// The blank, under its applications, becomes a record of new blanks.
pub fn split(el: &mut El, spine: &Spine) -> bool {
    let (id, applied) = (spine.id, &spine.frames[..spine.applied]);
    let plain =
        |&f: &Val| el.m.kind(f) == Kind::App && el.m.parts(f).iter().all(|x| x != Val::STAR);
    if el.role(id) != Role::Free || !applied.iter().all(plain) {
        return false;
    }
    let args = applied.iter().map(|&f| el.m.parts(f).len() - 1).sum();
    let (own, Some((cx, ty))) = (el.m.row(id).cx, extended(el.m, id, args)) else {
        return false;
    };
    let ty = el.m.force(ty);
    let Some((_, fields, labels)) = el.m.record_fields(ty) else {
        return false;
    };
    let mut parts = Vec::<crate::Out>::new();
    for k in 0..fields.len() {
        let field = el.m.entry_type(ty, FIELDS, k, |_, j| parts[j].val);
        let (from, name) = (told::blank(id), el.m.terms.labels(labels)[k]);
        let what = BlankOrigin::Component {
            from,
            field: Thing::Bare(told::sym(name)),
        };
        let next = BlankId(el.m.blanks_made()[0]);
        el.unifier.field_of.insert(next, (id, name));
        parts.push(part_of(el, id, cx, field, what));
    }
    let all = Vec::from_iter(parts.iter().map(|it| it.tm));
    let record = el.mk(Node::Rec(labels, &all));
    let tm = abstracted(el.m, cx, own.depth, record);
    // (what takes the record names the blank, so that the way back reaches it)
    let value = el.m.eval_in(own.env, tm);
    let value = el.m.typed(value, el.m.row(id).ty);
    el.m.solve(id, value, Some(At { tm, cx: own }));
    el.unifier.split.push(id);
    true
}

/// With nothing open, a blank that was split is written as the variable whose fields have solved it.
pub fn contract(el: &mut El) {
    for id in std::mem::take(&mut el.unifier.split).into_iter().rev() {
        contract_one(el, id);
    }
}

/// `contract` for what is told, whatever is open.
pub fn contract_to_tell(el: &mut El) {
    for id in std::mem::take(&mut el.unifier.split).into_iter().rev() {
        el.unless_it_stops(|el| contract_one(el, id));
    }
    for id in (0..el.m.blanks_made()[0]).map(BlankId) {
        if let Some(whole) = el.m.solution(id).and_then(|v| el.m.shown_for(v))
            && let cx = el.m.row(id).cx
            && let Ok(tm) = el.m.read(&Ren::own(cx), whole)
        {
            el.m.respell(id, At { tm, cx });
        }
    }
}

fn contract_one(el: &mut El, id: BlankId) {
    let (cx, ty, value) = (
        el.m.row(id).cx,
        el.m.row(id).ty,
        el.m.solution(id)
            .expect("a split blank is solved by a record"),
    );
    // (a field that was given up has no reading)
    if el.role(id) == Role::Free && el.m.read_at(&Ren::own(cx), value, ty, cx.depth).is_ok() {
        let term = el.m.finished_term(id);
        let tm = el.m.as_found(cx, term.tm, ty);
        el.m.respell(id, At { tm, ..term });
        if !matches!(el.m.node(tm), Node::Rec(..) | Node::Lam(..)) {
            let whole = el.m.eval_in(term.cx.env, tm);
            el.m.is_shown_as(value, whole);
        }
    }
}

/// The blank has been solved: so may the last field of a record have been.
pub fn contract_above(el: &mut El, mut id: BlankId) {
    while let Some(&(whole, _)) = el.unifier.field_of.get(&id) {
        id = whole;
        let value =
            el.m.solution(id)
                .expect("a split blank is solved by a record");
        let Some(at) = el.unifier.split.iter().rposition(|&it| it == id) else {
            return;
        };
        if el.m.open_in(value) != Open::Nothing {
            return;
        }
        el.unifier.split.remove(at);
        contract_one(el, id);
    }
}

/// The stuck term of which the record's first field that is read is a field, by η; as folded as it may be.
fn source(m: &mut Machine, mut v: Val, mut ty: Val) -> Option<Val> {
    let (mut depth, mut fields) = (crate::keys::OWN, 0);
    loop {
        (v, ty) = (m.open(v), m.force(ty));
        match (m.view(ty), m.view(v)) {
            (View::Pi(..), _) => {
                let dom = m.pi_dom(ty);
                let x = Some(m.variable(depth, dom).1).filter(|&x| x != Val::STAR)?;
                (v, ty, depth) = (m.app(v, x), m.pi_cod(ty, x), depth + 1);
            }
            (View::Ext(n, ..), _) => {
                let dims = m.new_dims(depth, ty);
                (v, ty, depth) = (m.ext_app(v, dims, ty), m.family(ty, dims), depth + n);
            }
            (View::RecTy(..) | View::Record(..), View::Rec(_, all)) => {
                let read = |k| {
                    let its = m.field_type(ty, v, k);
                    let one = matches!(m.is_read(depth, its), Reads::One | Reads::AtMostOne);
                    (!one).then(|| (all.get(k), its))
                };
                ((v, ty), fields) = ((0..all.len()).find_map(read)?, fields + 1);
            }
            _ => {
                let (mut of, mut left) = (v, fields);
                while left > 0 && m.is_frame(of) {
                    left -= u32::from(m.kind(of) == Kind::Proj);
                    of = m.below(of);
                }
                if left == 0 && m.force(of).stuck() {
                    return (m.open_in(of) == Open::Nothing).then_some(of);
                }
                v = m.step(Some(v).filter(|v| v.waits())?);
            }
        }
    }
}
