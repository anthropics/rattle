









                        ..part
                        a: flex,
                        b: other,
                        depth,
                    ..part
                    // (nor does its type)
                    [(a, x), (b, y)].map(|(now, was)| if applied(now) { now } else { was });
                    _ => m.var(depth as usize - 1, Val::NONE),
                    _ if m.is_cof(x) => Val::cof_var(depth - 1),
                    a,
                    b,
                    depth,
                    el.m.within(4096, |m| before_eta(m, depth, [x, y], part)) =>
                    found.extend(typed.then(|| pair(depth, Val::NONE, of, ty)));
                    found.push(Pair {
                    let [of, ty] = [flex, met].map(|v| el.m.type_of(v));
                    let typed = of != Val::NONE && ty != Val::NONE;
                    pair(depth, Val::NONE, el.m.universe_at(l), el.m.universe_at(m))
                    pair(part.depth, ty, t, u),
                    pair(part.depth, Val::NONE, of, ty),
                    ty,
                    View::Zero | View::One | View::Dim(_) => Val::dim(depth - 1),
                    |v| super::Spine::of(el.m, v).is_some_and(|s| s.applied == s.frames.len());
                    });
                && ask(el, pair(depth, Val::NONE, doms[0], doms[1])) != Asked::Yes;
                && let Some(Some(ty)) =
                && let Some(u) = beneath(el.m, rigid, &frames)
                // (a blank at its arguments shows why it waits)
                [a, b]
                [b, a]
                ]);
                all.push(pair(depth, el.m.along(of, xs.to(k), true), x, y));
                calls(el, depth + 1, cods, seen, found);
                calls(el, depth, [x, y], seen, found);
                depth += 1;
                el.m.terms.levels(lv.levels())
                found.extend([
                if !xs.is_empty() && !ys.is_empty() && el.m.header(x) == el.m.header(y) =>
                if let Some((flex, depth)) = at_new_variables(el.m, met, part.depth) {
                let (ty, a, b) = (Some(ty), x, y);
                let [a, b] =
                let [of, ty] = [t, u].map(|v| el.m.type_of(v));
                let applied =
                let cods = [el.m.pi_cod(a, x), el.m.pi_cod(b, y)];
                match view {
                return found.extend(all);
                return Pair {
                return Pair { a, b, ..part };
                todo.extend(xs.iter().zip(ys.iter()).map(<[Val; 2]>::from));
                Vec::from_iter(universes.map(|(&l, &m)| {
                |v| matches!(el.m.view(v), View::Pi(_, cod) if el.m.terms.mentions(cod, 0, 1));
                }
                }
                }));
                };
            (View::Call(.., xs), View::Call(.., ys))
            .is_some_and(applied)
            .is_some_and(|of| m.conv(part.depth as usize, of, there, side))
            .then_some(forced)
            // (what names the variable is compared only when the domains hold)
            _ => {}
            _ if el.m.within(256, alike) == Some(true) => {
            _ if let Some(depth) = whole.map(|it| it.depth).filter(|it| *it < part.depth)
            _,
            calls(el, depth, doms, seen, found);
            for (k, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
            for (x, y) in el.m.parts(a).iter().zip(el.m.parts(b).iter()) {
            for [met, other] in [both, [both[1], both[0]]] {
            if !apart && class == other && class != Entry::Proof {
            if all.iter().all(|&it| ask(el, it) != Asked::No) {
            if let Some((t, frames)) = under_cases(el.m, stuck)
            let (of, levels) = (el.m.function(a).0, |lv: Lenv| {
            let [(class, x), (other, y)] = doms.map(|dom| el.m.variable(depth, dom));
            let [a, b] = [part.a, part.b].map(|v| el.m.force(v));
            let [stuck, rigid] = if el.m.blocker(a).is_some() {
            let apart = (names(a) || names(b))
            let both = [part.a, part.b].map(|v| el.m.force(v));
            let doms = [a, b].map(|v| el.m.pi_dom(v));
            let mut all =
            let names =
            let universes = levels(f).iter().zip(levels(g));
            let whole = super::as_it_was_asked(el, part);
            return arguments_of_calls(el, whole);
            return None;
            view => {
            View::Data(..)
            View::Var(l) | View::Dim(l) | View::CofVar(l) if seen.insert(l) => x,
            {
            {
            {
            | (View::App(_, xs), View::App(_, ys))
            | (View::Con(_, xs), View::Con(_, ys))
            | (View::Data(.., xs), View::Data(.., ys))
            | (View::Record(.., xs), View::Record(.., ys))
            | (View::Rigid(.., xs), View::Rigid(.., ys))
            | View::App(..),
            | View::Con(..)
            | View::Rec(..)
            | View::Record(..)
            | View::Rigid(..)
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
            } else {
            });
            };
        (
        (el.m.open_in(v) == Open::Terms).then_some(())?;
        (View::Call(_, f, xs), View::Call(_, g, ys)) if alike => {
        (View::Pi(..), View::Pi(..)) => {
        ) if alike && !a.waits() => {
        [d, e] => d.is_some().cmp(&e.is_some()),
        [part.a, part.b],
        [Some(d), Some(e)] => el.m.precedence(d, e),
        _ => {}
        a,
        all.then_some(dims)
        b,
        calls(el, depth, [a, b], seen, found);
        depth,
        from,
        Guess::Calls => {
        Guess::Cases => {
        Guess::Places => {
        let (a, b) = (a.unwrap_or(part.a), b.unwrap_or(part.b));
        let [x, y] = both.map(|v| el.m.to_call(v));
        let a = if first.is_ge() { el.m.step(a) } else { a };
        let alike = |m: &mut Machine| [x, y].map(|v| m.force(v)) == [a, b].map(|v| m.force(v));
        let all = dims.len() as u32 == part.depth - depth && dims.iter().zip(depth..).all(its);
        let applied = |it: Spine| it.applied == it.frames.len();
        let b = if first.is_le() { el.m.step(b) } else { b };
        let bound = matches!(m.entry_at(own, l), Entry::Var | Entry::Dim | Entry::Cof);
        let forced = el.m.within(256, |m| m.force(v))?;
        let its = |(r, l)| matches!(m.view(r), View::Dim(x) if m.level_of_atom(x) == l);
        let Some(both) = todo.pop() else { break };
        let there = m.ext_app(path, dims, Val::NONE);
        let v = m.open(v);
        let View::ExtApp(_, dims) = m.view(v) else {
        let x = if bound { variable(m, x) } else { x };
        let x = super::solve::as_an_entry(m, x, crate::wait::Stage::Last);
        m.place_of(spine.head),
        m.row(spine.id).cx,
        match (el.m.view(x), el.m.view(y)) {
        match m.view(x) {
        more,
        objects && (el.m.header(a) == el.m.header(b) || [a, b].map(Val::tag) == [Tag::Pi; 2]);
        part.ty
        place = m.push_on(place, x);
        return Pair { a, b, ..part };
        return;
        Set::default(),
        Spine::of(el.m, forced)
        ty,
        Vec::from_iter(whole.map(|it| [it.a, it.b])),
        }
        }
        }
        }
        }
        }
        }
        }
        };
    (!args.contains(&Val::STAR)).then_some(())?;
    (both.into_iter().zip([part.a, part.b]).all(&mut same)).then_some(ty)
    (depth > from).then(|| (m.apps(head, args), depth))
    );
    );
    // (what an open blank is applied to is why it waits)
    // (what lies behind a proof has its type on that face alone)
    /// a blank does not look at arguments that are no distinct variables
    /// two calls of one definition have equal arguments
    /// two eliminators are stuck on the same
    calls(el, whole.depth, [whole.a, whole.b], &mut seen, &mut found);
    Calls,
    Cases,
    el.m.deeper();
    for (x, l) in m.entries_from(at.list, 0).into_iter().zip(0..) {
    for _ in 0..64 {
    found
    found
    if a == b || el.m.open_in(a).max(el.m.open_in(b)) == Open::Nothing || !seen.insert([a, b]) {
    if a.or(b).is_some() {
    if a.waits() || b.waits() {
    let (mut seen, mut found) = (Set::default(), Vec::new());
    let (mut todo, [a, b]) = (
    let (own, at, mut seen, mut depth) = (
    let (ty, more) = (ty.some(), 0);
    let [a, b] = [part.a, part.b].map(|v| {
    let [a, b] = both.map(|v| el.m.to_call(v));
    let alike =
    let args = Vec::from_iter(args.into_iter().map(|x| variable(m, x)));
    let args = Vec::from_iter(spine.frames.iter().flat_map(|&f| m.parts(f).from(1).iter()));
    let dims = [part.a, part.b].into_iter().find_map(|v| {
    let first = match [a, b].map(|v| el.m.head_call(v).0) {
    let head = m.blank(spine.id, place);
    let head = m.force(ty);
    let mut found = Vec::new();
    let mut place = Scope::empty(at.lv);
    let mut same = |(path, side)| {
    let mut variable = |m: &mut Machine, x: Val| {
    let objects = a.tag() > Tag::Lit && b.tag() > Tag::Lit;
    let spine = Spine::of(m, v).filter(|it| it.frames.iter().all(|&f| m.kind(f) == Kind::App))?;
    let ty = (both.into_iter().filter(|v| v.neutral())).find_map(|v| m.type_of(v).some())?;
    let whole = (part.more > 0).then(|| super::as_it_was_asked(el, part));
    match (el.m.view(a), el.m.view(b)) {
    match how {
    matches!(m.view(head), View::Ext(n, ..) if n as usize == dims.len()).then_some(())?;
    Pair {
    part
    Places,
    super::solve::extended(m, spine.id, args.len())?;
    }
    }
    }
    }
    }
    }
    }
    }
    });
    })?;
    };
    };
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What would fit a blank that is left open: comparisons that nothing forces, for notes alone.
/// The arguments of the first calls of one definition that the two sides show at each place.
/// The blank with a new variable for each argument that is none, or stands again; and the first level that is free.
/// The comparisons to make in the place of one that waits, in order.
/// The pair as the comparison that was asked shows it: with the calls that were unfolded on the way.
/// The type of two paths, if the part is the two at its dimensions from `depth` on.
fn at_new_variables(m: &mut Machine, v: Val, from: u32) -> Option<(Val, u32)> {
fn before_eta(m: &mut Machine, depth: u32, both: [Val; 2], part: Pair) -> Option<Val> {
fn calls(el: &mut El, depth: u32, both: [Val; 2], seen: &mut Set<[Val; 2]>, found: &mut Vec<Pair>) {
fn pair(depth: u32, ty: Val, a: Val, b: Val) -> Pair {
pub enum Guess {
pub fn arguments_of_calls(el: &mut El, whole: Pair) -> Vec<Pair> {
pub fn as_it_stood(el: &mut El, part: Pair) -> Pair {
pub fn guessed(el: &mut El, part: Pair, how: Guess) -> Vec<Pair> {
use antt_values::{Entry, Kind, Lenv, Machine, Open, Scope, Set, Tag, Val, View};
use crate::El;
use super::cases::{beneath, under_cases};
use super::{Asked, Pair, Spine, ask};
}
}
}
}
}
}
}
}
