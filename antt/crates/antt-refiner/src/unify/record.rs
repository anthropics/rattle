
















                        .contains(&on)
                        .get_or_insert_with(|| left_to_holes(el))
                        .then_some(ty)
                    (!one).then(|| (all.get(k), its))
                    (its != Val::NONE && m.conv(met.depth as usize, Val::NONE, its, ty))
                    continue;
                    continue;
                    continue;
                    continue;
                    el.compare_to_solve(super::Pair { ty, a, b, ..met }, site.clone())?;
                    el.m.solve_by(b, At { tm, cx });
                    el.unifier.gave[1] |= !el.is_open(id);
                    later = true;
                    left -= u32::from(m.kind(of) == Kind::Proj);
                    let (ty, (of, args)) = (m.type_of(a), m.function(of));
                    let its = m.along(of, args.to(k), true);
                    let its = m.field_type(ty, v, k);
                    let one = matches!(m.is_read(depth, its), Reads::One | Reads::AtMostOne);
                    not.insert(id);
                    of = m.below(of);
                    return (m.open_in(of) == Open::Nothing).then_some(of);
                    || el.is_older(since, on)
                    || el.m.within(A_LOOK, one) != Some(true)
                    || el.role(id) != Role::Free
                    || theirs
                ((v, ty), fields) = ((0..all.len()).find_map(read)?, fields + 1);
                (law && !theirs.contains(&on)).then_some((b, label))
                (v, ty, depth) = (m.app(v, x), m.pi_cod(ty, x), depth + 1);
                (v, ty, depth) = (m.ext_app(v, dims, ty), m.family(ty, dims), depth + n);
                .expect("a split blank is solved by a record");
                contract_above(el, id);
                el.m.is_shown_as(value, whole);
                el.m.respell(id, At { tm, cx });
                el.unifier.gave[0] = true;
                el.unifier.split.retain(|&it| it != id);
                if el.is_open(b) && el.m.at_home(b, At { tm, cx }).is_some() {
                if el.m.open_in(b) != Open::Nothing {
                if el.role(id) == Role::Hole && el.is_older(since, on) {
                if left == 0 && m.force(of).stuck() {
                if let Some(ty @ Some(_)) = el.m.within(A_LOOK, fits) {
                if not.contains(&id)
                let (_, label) = *el.unifier.field_of.get(&b).filter(|it| it.0 == id)?;
                let (mut of, mut left) = (v, fields);
                let (on, depth, own) = (On::Blank(id), el.m.row(id).cx.depth, el.m.row(id).ty);
                let a = a.meta().then(|| el.m.within(A_LOOK, |m| m.open(a)));
                let dims = m.new_dims(depth, ty);
                let dom = m.pi_dom(ty);
                let fits = |m: &mut Machine| {
                let law = el.m.is_read(el.m.row(b).cx.depth, el.m.row(b).ty) == Reads::AtMostOne;
                let one = |m: &mut Machine| m.is_read(depth, own) == Reads::AtMostOne;
                let read = |k| {
                let Some((a, View::Blank(id, _))) = a.flatten().map(|a| (a, el.m.view(a))) else {
                let tm = el.mk(Node::Proj(tm, label));
                let x = Some(m.variable(depth, dom).1).filter(|&x| x != Val::STAR)?;
                v = m.step(Some(v).filter(|v| v.waits())?);
                while left > 0 && m.is_frame(of) {
                {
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
            && el.m.conv(cx.depth as usize, ty, value, whole)
            && el.m.conv(cx.depth as usize, Val::NONE, of, ty)
            && el.m.read_at(&Ren::own(cx), value, ty, cx.depth).is_ok()
            && let cx = el.m.row(id).cx
            && let Ok(tm) = el.m.read(&Ren::own(cx), whole)
            && let Ok(tm) = el.m.read(&Ren::own(cx), whole)
            && let Some(of) = el.m.type_of(whole).some()
            && let Some(whole) = source(el.m, value, ty)
            (View::Ext(n, ..), _) => {
            (View::Pi(..), _) => {
            (View::RecTy(..) | View::Record(..), View::Rec(_, all)) => {
            .expect("a split blank is solved by a record"),
            _ => Binder::Term,
            _ => None,
            _ => {
            BlankOrigin::Refined { from, part },
            continue;
            el,
            el.m.is_shown_as(value, whole);
            el.m.respell(id, At { tm, cx });
            el.m.solution(id)
            el.m.universe_at(l),
            Entry::Cof => Binder::Cof,
            Entry::Dim => Binder::Dim,
            field: Thing::Bare(told::sym(name)),
            for (a, b, of) in [(x, y, met.b), (y, x, met.a)] {
            for (b, label) in laws {
            from,
            id,
            if el.m.open_in(value) == Open::Nothing {
            inner,
            let whole = el.m.eval_in(term.cx.env, tm);
            On::Blank(b) if el.role(b) == Role::Free && !el.is_older(since, on) => {
            return;
            return;
            }
            }
            }
            }
            }
            }
            }
            }
        && let Some(tm) = el.m.only_element(cx.depth, ty)
        && matches!(el.role(id), Role::Free | Role::Instance)
        (cx, Vec::new(), Vec::new(), el.m.level_nat(0));
        (inner, all) = (el.m.assume(inner, out.val).0, el.m.level_max(all, l));
        (v, ty) = (m.open(v), m.force(ty));
        );
        contract_above(el, id);
        contract_one(el, id);
        contract_one(el, id);
        el.inherit_age(On::Level(its), On::Blank(id));
        el.m.meter.walk(1);
        el.m.prune(id, &dead);
        el.m.respell(id, At { tm, ..term });
        el.m.row(id).cx,
        el.m.row(id).ty,
        el.m.solution(id)
        el.m.solve_by(id, At { tm, cx });
        el.open_in_value(value, &mut open);
        el.tell_as(BlankId(next.0), at, BlankOrigin::Refined { from, part });
        el.unifier.calls.extend(later.then_some((met, site)));
        el.unifier.field_of.insert(next, (id, name));
        el.unifier.split.remove(at);
        el.unless_it_stops(|el| contract_one(el, id));
        fields.push(out.tm);
        for (k, [x, y]) in xs.iter().zip(ys.iter()).map(<[Val; 2]>::from).enumerate() {
        gave && !all.is_empty(),
        id = whole;
        if !laws.is_empty()
        if !matches!(el.m.node(tm), Node::Rec(..) | Node::Lam(..)) {
        if el.m.open_in(met.a).max(el.m.open_in(met.b)) != Open::Terms {
        if el.m.open_in(value) != Open::Nothing {
        if let Some(whole) = el.m.solution(id).and_then(|v| el.m.shown_for(v))
        labels.push(el.m.out().position(k as usize));
        let ([xs, ys], mut later) = ([met.a, met.b].map(|v| el.m.parts(v).from(1)), false);
        let (cx, ty, mut open) = (el.m.row(id).cx, el.m.row(id).ty, Vec::new());
        let (from, name) = (told::blank(id), el.m.terms.labels(labels)[k]);
        let (from, part) = (told::blank(id), Thing::Position(k));
        let binder = match m.entry_at(inner, l) {
        let field = el.m.entry_type(ty, FIELDS, k, |_, j| parts[j].val);
        let its = el.m.terms.level_scope(l) - 1;
        let l = el.level_blank(at, antt_tree::finding::LevelOrigin::UniverseOf(next));
        let law = |&on: &On| match on {
        let laws = Option::<Vec<_>>::from_iter(open.iter().map(law)).unwrap_or_default();
        let next = antt_tree::finding::Blank(el.m.blanks_made()[0]);
        let next = BlankId(el.m.blanks_made()[0]);
        let out = part_of(
        let Some(at) = el.unifier.split.iter().rposition(|&it| it == id) else {
        let term = el.m.finished_term(id);
        let tm = el.m.as_found(cx, term.tm, ty);
        let value =
        let value = el.m.solution(id).expect("it is solved by a record");
        let what = BlankOrigin::Component {
        match (m.view(ty), m.view(v)) {
        out.val = el.m.peek(out.val);
        parts.push(part_of(el, id, cx, field, what));
        return false;
        return false;
        return false;
        return Ok(false);
        return Ok(false);
        return Ok(false);
        return Ok(false);
        return refine_to_product(el, ty, parts, at);
        t = m.out().lam(x, binder, t);
        took && !el.unifier.calls.is_empty(),
        {
        {
        |&f: &Val| el.m.kind(f) == Kind::App && el.m.parts(f).iter().all(|x| x != Val::STAR);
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
    (from..el.m.blanks_made()[0]).for_each(|b| give_unit(el, BlankId(b)));
    );
    // (a field that was given up has no reading)
    // (what takes the record names the blank, so that the way back reaches it)
    ];
    all.retain(|&id| !el.born_before(since, On::Blank(id)));
    all.sort_by_cached_key(|&id| (successors(Some(id), outer).last().map(|it| it.0), !id.0));
    At, Binder, BlankId, Cx, Entry, Kind, Machine, Node, Open, Ren, Set, Tm, Val, View,
    dead.retain(|&l| l < el.m.row(id).cx.depth);
    el.m.meter.probe();
    el.m.solve(id, value, Some(At { tm, cx: own }));
    el.m.solve_by(id, At { tm: product, cx });
    el.settle().map(|()| el.progress() != before)
    el.unifier.split.push(id);
    for (met, site) in std::mem::take(&mut el.unifier.calls) {
    for id in (0..el.m.blanks_made()[0]).map(BlankId) {
    for id in all.into_iter().chain(latest) {
    for id in std::mem::take(&mut el.unifier.split).into_iter().rev() {
    for id in std::mem::take(&mut el.unifier.split).into_iter().rev() {
    for k in 0..fields.len() {
    for k in 0..parts {
    for l in (depth..inner.depth).rev() {
    if !(back || beside) || older(el) {
    if !dead.is_empty() {
    if !spine.frames.is_empty() || invert(el.m, &spine, u32::MAX / 2, Stage::Horizon).is_err() {
    if el.is_open(id)
    if el.role(id) != Role::Free || !applied.iter().all(plain) {
    if el.role(id) == Role::Free && el.m.read_at(&Ren::own(cx), value, ty, cx.depth).is_ok() {
    if spine.next(el.m) == Some(Kind::Proj) && split(el, &spine) {
    let (before, mut theirs, mut not) = (el.progress(), None, Set::default());
    let (before, theirs) = (el.progress(), left_to_holes(el));
    let (cx, ty) = (el.m.row(id).cx, el.m.row(id).ty);
    let (cx, ty, value) = (
    let (id, applied) = (spine.id, &spine.frames[..spine.applied]);
    let (id, cx, sort) = (spine.id, el.m.row(spine.id).cx, el.m.row(spine.id).ty);
    let (id, mut out) = el.blank_like(from, cx, ty, what, Role::Free);
    let (mut depth, mut fields) = (crate::keys::OWN, 0);
    let (mut inner, mut fields, mut labels, mut all) =
    let (own, Some((cx, ty))) = (el.m.row(id).cx, extended(el.m, id, args)) else {
    let [back, beside] = [
    let [gave, took] = el.unifier.gave.map(|it| it || !again);
    let all = Vec::from_iter(parts.iter().map(|it| it.tm));
    let args = applied.iter().map(|&f| el.m.parts(f).len() - 1).sum();
    let labels = el.m.out().labels(&labels);
    let latest = all.clone().into_iter().rev();
    let mut all = el.unifier.split.clone();
    let mut dead = el.m.row(from).dead().to_vec();
    let mut parts = Vec::<crate::Out>::new();
    let older = |el: &mut El| el.open_now().iter().any(|&it| el.born_before(since, it));
    let outer = |id: &BlankId| Some(el.unifier.field_of.get(id)?.0);
    let plain =
    let product = el.mk(Node::RecTy(labels, &fields));
    let record = el.mk(Node::Rec(labels, &all));
    let Some((_, fields, labels)) = el.m.record_fields(ty) else {
    let Some(level) = el.m.force(sort).as_universe() else {
    let Some(spine) = Spine::of(el.m, ty).filter(|s| el.role(s.id) == Role::Free) else {
    let theirs = (el.sketch).then(|| el.belonging_to_holes(Mark::default()));
    let tm = abstracted(el.m, cx, own.depth, record);
    let ty = el.m.force(ty);
    let ty = el.m.force(ty);
    let value = el.m.eval_in(own.env, tm);
    let value = el.m.typed(value, el.m.row(id).ty);
    let x = m.name("x");
    loop {
    Ok(!matches!(el.levels_equal(level, all), Compared::Differs(_)))
    Ok(())
    Ok(back && the_way_back(el, since, all)? || beside && what_stood_beside(el, since)?)
    Ok(el.progress() != before)
    out
    Set::from_iter(theirs.into_iter().flatten().map(|it| it.0))
    t
    true
    while let Some(&(whole, _)) = el.unifier.field_of.get(&id) {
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
    }
    }
    }
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Blanks at record types, and at types with one element (s5 §5.2).
/// `contract` for what is told, whatever is open.
/// A free blank among a call's arguments takes the same argument of the call that it met, once nothing is open in that, if the types convert.
/// At the end of a text, solves blanks whose types have one element at most, and says whether it did. `again`: in a second reading, only if a first one has gone that way.
/// Past open fields: the record is the stuck term whose fields have solved all others. The oldest comes first, after those inside it;
/// The blank at the head of a type becomes a product of new types, each over the components before it.
/// The blank has been solved: so may the last field of a record have been.
/// The blank, under its applications, becomes a record of new blanks.
/// The stuck term of which the record's first field that is read is a field, by η; as folded as it may be.
/// The term under a λ for each variable of `inner` beyond the first `depth`.
/// then the latest.
/// With nothing open, a blank that was split is written as the variable whose fields have solved it.
fn abstracted(m: &mut Machine, inner: Cx, depth: u32, mut t: Tm) -> Tm {
fn contract_one(el: &mut El, id: BlankId) {
fn left_to_holes(el: &mut El) -> Set<On> {
fn part_of(el: &mut El, from: BlankId, cx: Cx, ty: Val, what: BlankOrigin) -> crate::Out {
fn source(m: &mut Machine, mut v: Val, mut ty: Val) -> Option<Val> {
fn the_way_back(el: &mut El, since: Mark, mut all: Vec<BlankId>) -> Res<bool> {
fn what_stood_beside(el: &mut El, since: Mark) -> Res<bool> {
pub fn contract(el: &mut El) {
pub fn contract_above(el: &mut El, mut id: BlankId) {
pub fn contract_to_tell(el: &mut El) {
pub fn give_laws(el: &mut El, since: Mark, again: bool) -> Res<bool> {
pub fn give_unit(el: &mut El, id: BlankId) {
pub fn give_units(el: &mut El, from: u32) -> Res {
pub fn refine_to_product(el: &mut El, ty: Val, parts: u32, at: Place) -> Res<bool> {
pub fn split(el: &mut El, spine: &Spine) -> bool {
use antt_tree::finding::{BlankOrigin, Thing};
use antt_tree::Place;
use antt_values::conv::Reads;
use antt_values::cube::FIELDS;
use antt_values::{
use crate::wait::{Mark, On, Role, Stage};
use crate::{El, Res, told};
use std::iter::successors;
use super::solve::{extended, invert};
use super::Spine;
use super::{A_LOOK, Compared};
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
};
