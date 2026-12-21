














                        it.recs[k].is_some() || told(k)
                    && all.all(|(_, it)| each(m, (at, set), &it.fields, &|k| it.recs[k].is_some()))
                    && alone
                    (m.push_all(Scope::empty(lv), params.iter()), &one.fields[..])
                    .all(|(_, info)| each(m, at, &info.fields, &|k| info.recs[k].is_some()))
                    .filter(|it| it.0.sort == sort),
                    .iter()
                    .zip(&data.info().cons)
                    each(m, (at, false), &it.fields, &|k| {
                    let later = |k| it.recs[k + 1..].iter().filter(|it| it.is_none()).count();
                    let told = |k| tells(terms, &con.indices, later(k) as u32);
                    })
                && (0..cons.len()).all(|a| (0..a).all(|b| apart(a, b)))
                && (cons.iter())
                && cons.iter().all(|it| it.dims == 0 && small(&it.indices))
                && cons.iter().zip(&data.info().cons).all(|(con, it)| {
                && each(m, (at, true), &data.sorts[0].indices, &|_| false)
                (cx, x) = m.assume(cx, field);
                (faces.iter()).any(|face| m.eval_with(none, &[r], face[0]) == Val::TOP)
                [(_, one)] if one.recs.iter().all(Option::is_none) => {
                [_, _, ..] => return true,
                [_] if wide => return true,
                _ => return at_sight(m, cx, ty, left),
                at = m.push_on(at, x);
                con.sort == sort && any(m, at, &it.fields, &|k| it.recs[k].is_some())
                data.cons
                let field = m.eval_in(at, field);
                let none = Scope::empty(Lenv::NONE);
                let plain = recursive(k) || at_sight(m, cx, field, left);
                let x;
                plain
                return false;
                | Node::Data(..)
                | Node::Pi(..)
                | Node::Record(..)
                | Node::RecTy(..)
                | Node::Type(_)
                || set
                }
                })
            (cons.len() > 1 || cons.iter().any(|it| !it.0.fields.is_empty()))
            (cx, x) = m.assume(cx, dom);
            (cx, x) = m.assume(cx, dom);
            (cx, x) = m.assume(cx, field);
            (cx, x) = m.assume(cx, field);
            (Node::Con(..), Node::Con(..))
            (Node::Con(c, xs), Node::Con(d, ys)) if c == d => work.extend(xs.iter().zip(ys)),
            (Node::Nat(a), Node::Nat(b)) if a != b => return true,
            );
            *left += u32::from(matches!(m.node(cod), Node::Pi(..)));
            // (an empty sort beside one that has constructors has no η)
            // (binders that are written in a row are one part)
            _ => {}
            _ => {}
            _ if terms.var(t) == Some(x) => return true,
            all.any(|(con, it)| {
            all.peek().is_none() && (!by_eta || data.cons.is_empty())
            at = m.push_on(at, x);
            at = m.push_on(at, x);
            at_sight(m, cx, end, left)
            body = of;
            body = of;
            cons.len() <= less as usize
            cx = m.assume(cx, Val::INTERVAL).0;
            cx = m.assume(cx, Val::INTERVAL).0;
            Def(..) | Data(..) | Record(..) | Pi(..) | RecTy(..) | Ext(..)
            dom = m.pi_dom(ty);
            ends && of_level(m, cx, family, (true, at_sight, by_eta), left)
            found
            holds_types(m, cx, family, left)
            if matches!(m.view(dom), View::CofSort | View::ProofSort(_)) {
            let (data, at) = (m.data(d), m.push_all(Scope::empty(lv), params.iter()));
            let (data, at) = (m.data(d), m.push_all(Scope::empty(lv), params.iter()));
            let (data, at) = (m.data(d), m.push_all(Scope::empty(lv), params.iter()));
            let (data, terms) = (m.data(d), m.terms);
            let (dom, x);
            let all = data.cons.iter().zip(&data.info().cons);
            let all = data.cons.iter().zip(&data.info().cons);
            let alone = data.sorts.len() == 1 && data.sorts[0].indices.is_empty();
            let apart = |a: usize, b: usize| are_apart(terms, &cons[a].indices, &cons[b].indices);
            let at = m.push_all(Scope::empty(lv), args.to(data.params.len()).iter());
            let cons = &data.cons;
            let cons = Vec::from_iter(
            let data = m.data(d);
            let dims = m.new_dims(cx.depth, ty);
            let dims = m.new_dims(cx.depth, ty);
            let dom = m.force(dom);
            let dom = m.pi_dom(ty);
            let end = m.pi_cod(ty, x);
            let end = m.pi_cod(ty, x);
            let ends = holds(m, Val::ZERO) && holds(m, Val::ONE);
            let family = m.family(ty, dims);
            let family = m.family(ty, dims);
            let field = m.eval_in(at, field);
            let field = m.eval_in(at, field);
            let found = !own(k) && holds_types(m, cx, field, left);
            let holds = |m: &mut Machine, r| {
            let mut all = all.filter(|it| it.0.sort == sort).peekable();
            let mut all = data.cons.iter().zip(&data.info().cons);
            let mut cx = cx;
            let plain = own(k) || of_level(m, cx, field, (set, at_sight, by_eta), left);
            let small = |all: &[Tm]| all.iter().all(|&t| u32::from(terms.weight(t)) <= less);
            let ty = m.step(ty);
            let x;
            let x;
            let x;
            m.node(body),
            m.node(body),
            match Vec::from_iter(all.filter(|it| it.0.sort == sort))[..] {
            Node::Con(_, parts) => work.extend(parts),
            Node::Def(..)
            of_level(m, cx, end, (set, at_sight, by_eta), left)
            of_level(m, cx, ty, (set, at_sight, by_eta), left)
            plain
            return (cx, ty);
            return false;
            return false;
            return stands_for;
            tele.iter().enumerate().all(|(k, &field)| {
            | (Node::Con(_, [_]), Node::Nat(0)) => return true,
            | (Node::Nat(0), Node::Con(_, [_]))
            }
            }
            })
            })
            };
        (_, View::Data(..)) if wide => return true,
        (_, View::Data(d, sort, lv, params)) if m.data(d).info().plain => {
        (_, View::Ext(1, ..)) if wide => return holds_types(m, cx, ty, left),
        (_, View::Rigid(..)) => return at_sight(m, cx, ty, left),
        (_, View::Var(_)) => return true,
        (cx, x) = m.assume(cx, dom);
        (cx, x) = m.assume(cx, field);
        (Some((at, tele, _)), _) => (at, tele),
        ) && {
        );
        *left -= 1;
        // (a family over sets whose indices tell its constructors apart, and all in them that is no statement)
        _ => false,
        _ => false,
        _ => false,
        _ => return at_sight(m, cx, ty, left),
        _ if wide && ty.stuck() => return true,
        at = m.push_on(at, x);
        dom = m.pi_dom(ty);
        found
        if !stands_for || *left == 0 {
        let (dom, x);
        let field = m.eval_in(at, field);
        let found = in_a_part(m, cx, field, wide, left);
        let mut cx = cx;
        let mut cx = cx;
        let Some(mut body) = m.body_text(d, cx.held()) else {
        let Some(mut body) = m.body_text(d, cx.held()) else {
        let stands_for = matches!(
        let View::Pi(..) = m.view(ty) else {
        let x;
        match (terms.node(a), terms.node(b)) {
        match terms.node(t) {
        return !tele.is_empty() && each(m, at, tele, &|_| false);
        return !ty.waits();
        return any(m, at, tele, &|_| false);
        return each(m, (at, set), tele, &|_| false);
        return false;
        return matches!(
        return true;
        return true;
        tele.iter().enumerate().all(|(k, &field)| {
        tele.iter().enumerate().any(|(k, &field)| {
        ty = m.former(ty);
        ty = m.open(ty);
        ty = m.pi_cod(ty, x);
        ty = m.step(ty);
        use Node::{Data, Def, Ext, Pi, RecTy, Record};
        View::Data(d, _, lv, args) if at_sight && !by_eta && m.data(d).sorts.len() == 1 => {
        View::Data(d, sort, lv, params) if m.data(d).info().plain => {
        View::Data(d, sort, lv, params) if m.data(d).info().plain => {
        View::Data(d, sort, lv, params) if m.data(d).info().plain => {
        View::Ext(1, ..) => {
        View::Ext(1, _, faces) if !by_eta => {
        View::Pi(_, cod) => {
        View::Pi(dom, _) if !matches!(m.node(dom), Node::PrfSort(_)) => {
        View::Type(_) => true,
        View::Type(_) => true,
        while let Node::Lam(_, of) | Node::App(of, _) = m.node(body) {
        while let Node::Lam(_, of) | Node::App(of, _) | Node::Let(_, _, of) = m.node(body) {
        |m: &mut Machine, mut at: Scope, tele: &[Tm], recursive: &dyn Fn(usize) -> bool| {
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
        })
        })
        };
        };
        };
        };
        };
    (set, at_sight, by_eta): (bool, bool, bool),
    *left = less;
    *left = less;
    *left = less;
    *left = less;
    at_sight(m, cx, ty, &mut 64)
    false
    false
    fields.iter().any(|&field| {
    if let (true, View::Call(d, ..)) = (at_sight, m.view(ty)) {
    if let Some((at, tele, _)) = m.record_fields(ty) {
    if let Some((at, tele, _)) = m.record_fields(ty) {
    if let Some((at, tele, _)) = m.record_fields(ty) {
    in_a_part(m, cx, ty, false, &mut 64)
    in_a_part(m, cx, ty, true, &mut 64)
    left: &mut u32,
    let (mut at, fields) = match (m.record_fields(ty), m.view(ty)) {
    let (mut cx, ty) = under_its_arguments(m, cx, ty);
    let (mut cx, ty) = under_its_arguments(m, cx, ty);
    let mut any = |m: &mut Machine, mut at: Scope, tele: &[Tm], own: &dyn Fn(usize) -> bool| {
    let mut each =
    let mut each = |m: &mut Machine, (mut at, set), tele: &[Tm], own: &dyn Fn(usize) -> bool| {
    let mut ty = m.open(ty);
    let mut work = all.to_vec();
    let mut work = Vec::from_iter(these.iter().zip(those));
    let Some(less) = left.checked_sub(1) else {
    let Some(less) = left.checked_sub(1) else {
    let Some(less) = left.checked_sub(1) else {
    let Some(less) = left.checked_sub(1).filter(|_| !ty.waits()) else {
    let ty = if at_sight { m.open(ty) } else { m.former(ty) };
    let ty = m.former(ty);
    loop {
    m.meter.probe();
    m.meter.probe();
    m.meter.probe();
    m.meter.probe();
    m: &mut Machine,
    match m.view(ty) {
    match m.view(ty) {
    match m.view(ty) {
    mut cx: Cx,
    of_level(m, cx, ty, (false, false, false), &mut 64)
    of_level(m, cx, ty, (false, true, false), &mut 64)
    of_level(m, cx, ty, (false, true, true), &mut 64)
    ty: Val,
    while let Some((&a, &b)) = work.pop() {
    while let Some(t) = work.pop() {
    while let View::Call(d, ..) = m.view(ty) {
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
    })
    };
    };
    };
    };
    };
    };
    };
) -> bool {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Which goals are data.
/// `is_plainly_a_statement`, as far as it shows without running a match.
/// `is_plainly_data`, as far as it shows without running a match.
/// `set`: or that its paths have.
/// At some place they have other constructors.
/// Its head is computed; its parts are taken at sight, and what lies too deep counts as data.
/// no path, with two constructors or a field, all of whose fields are recursive or such.
/// The same with no path and no family: η makes its elements equal.
/// The same, where these count too: a type that is stuck and not sealed, a path between types, a type with indices, paths or recursion.
/// The variable stands in them under constructors alone.
/// Whether it is a universe; a record or a data type of which a field is, at any depth; or a function into such, or a path in such.
/// Whether it is, or is a sum or a variable, or a record or a type of one constructor of which a field is, at any depth; or a function into such.
/// Whether it shows that it has one element at most: a path with both ends in a set, an empty type, or records of and functions into such.
/// Whether the type is data with no statement in it: a universe; a record of such, or a function into such; a data type with no index and
fn are_apart(terms: &Terms, these: &[Tm], those: &[Tm]) -> bool {
fn at_sight(m: &mut Machine, mut cx: Cx, ty: Val, left: &mut u32) -> bool {
fn in_a_part(m: &mut Machine, cx: Cx, ty: Val, wide: bool, left: &mut u32) -> bool {
fn of_level(
fn tells(terms: &Terms, all: &[Tm], x: u32) -> bool {
fn under_its_arguments(m: &mut Machine, mut cx: Cx, mut ty: Val) -> (Cx, Val) {
pub fn has_one_element_at_sight(m: &mut Machine, cx: Cx, ty: Val) -> bool {
pub fn holds_data(m: &mut Machine, cx: Cx, ty: Val) -> bool {
pub fn holds_types(m: &mut Machine, cx: Cx, ty: Val, left: &mut u32) -> bool {
pub fn is_a_statement_at_sight(m: &mut Machine, cx: Cx, ty: Val) -> bool {
pub fn is_plainly_a_statement(m: &mut Machine, cx: Cx, ty: Val) -> bool {
pub fn is_plainly_data(m: &mut Machine, cx: Cx, ty: Val) -> bool {
pub fn may_hold_data(m: &mut Machine, cx: Cx, ty: Val) -> bool {
use antt_values::term::Terms;
use antt_values::{Cx, Lenv, Machine, Node, Scope, Tm, Val, View};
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
