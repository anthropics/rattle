// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What would fit a blank that is left open: comparisons that nothing forces, for notes alone.

use super::cases::{beneath, under_cases};
use super::{Asked, Pair, Spine, ask};
use crate::El;
use antt_values::{Entry, Kind, Lenv, Machine, Open, Scope, Set, Tag, Val, View};

#[derive(Clone, Copy)]
pub enum Guess {
    /// two calls of one definition have equal arguments
    Calls,
    /// two eliminators are stuck on the same
    Cases,
    /// a blank does not look at arguments that are no distinct variables
    Places,
}

fn pair(depth: u32, ty: Val, a: Val, b: Val) -> Pair {
    let (ty, more) = (ty.some(), 0);
    Pair {
        depth,
        ty,
        a,
        b,
        more,
    }
}

/// The comparisons to make in the place of one that waits, in order.
pub fn guessed(el: &mut El, part: Pair, how: Guess) -> Vec<Pair> {
    let mut found = Vec::new();
    match how {
        Guess::Calls => {
            let whole = super::as_it_was_asked(el, part);
            return arguments_of_calls(el, whole);
        }
        Guess::Cases => {
            let [a, b] = [part.a, part.b].map(|v| el.m.force(v));
            let [stuck, rigid] = if el.m.blocker(a).is_some() {
                [a, b]
            } else {
                [b, a]
            };
            if let Some((t, frames)) = under_cases(el.m, stuck)
                && let Some(u) = beneath(el.m, rigid, &frames)
            {
                let [of, ty] = [t, u].map(|v| el.m.type_of(v));
                found.extend([
                    pair(part.depth, Val::NONE, of, ty),
                    pair(part.depth, ty, t, u),
                ]);
            }
        }
        Guess::Places => {
            let both = [part.a, part.b].map(|v| el.m.force(v));
            for [met, other] in [both, [both[1], both[0]]] {
                if let Some((flex, depth)) = at_new_variables(el.m, met, part.depth) {
                    // (nor does its type)
                    let [of, ty] = [flex, met].map(|v| el.m.type_of(v));
                    let typed = of != Val::NONE && ty != Val::NONE;
                    found.extend(typed.then(|| pair(depth, Val::NONE, of, ty)));
                    found.push(Pair {
                        depth,
                        a: flex,
                        b: other,
                        ..part
                    });
                }
            }
        }
    }
    found
}

/// The arguments of the first calls of one definition that the two sides show at each place.
pub fn arguments_of_calls(el: &mut El, whole: Pair) -> Vec<Pair> {
    let (mut seen, mut found) = (Set::default(), Vec::new());
    calls(el, whole.depth, [whole.a, whole.b], &mut seen, &mut found);
    found
}

fn calls(el: &mut El, depth: u32, both: [Val; 2], seen: &mut Set<[Val; 2]>, found: &mut Vec<Pair>) {
    let [a, b] = both.map(|v| el.m.to_call(v));
    if a == b || el.m.open_in(a).max(el.m.open_in(b)) == Open::Nothing || !seen.insert([a, b]) {
        return;
    }
    el.m.deeper();
    let objects = a.tag() > Tag::Lit && b.tag() > Tag::Lit;
    let alike =
        objects && (el.m.header(a) == el.m.header(b) || [a, b].map(Val::tag) == [Tag::Pi; 2]);
    match (el.m.view(a), el.m.view(b)) {
        (View::Call(_, f, xs), View::Call(_, g, ys)) if alike => {
            let (of, levels) = (el.m.function(a).0, |lv: Lenv| {
                el.m.terms.levels(lv.levels())
            });
            let universes = levels(f).iter().zip(levels(g));
            let mut all =
                Vec::from_iter(universes.map(|(&l, &m)| {
                    pair(depth, Val::NONE, el.m.universe_at(l), el.m.universe_at(m))
                }));
            for (k, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                all.push(pair(depth, el.m.along(of, xs.to(k), true), x, y));
            }
            if all.iter().all(|&it| ask(el, it) != Asked::No) {
                return found.extend(all);
            }
        }
        (View::Pi(..), View::Pi(..)) => {
            let doms = [a, b].map(|v| el.m.pi_dom(v));
            calls(el, depth, doms, seen, found);
            // (what names the variable is compared only when the domains hold)
            let names =
                |v| matches!(el.m.view(v), View::Pi(_, cod) if el.m.terms.mentions(cod, 0, 1));
            let apart = (names(a) || names(b))
                && ask(el, pair(depth, Val::NONE, doms[0], doms[1])) != Asked::Yes;
            let [(class, x), (other, y)] = doms.map(|dom| el.m.variable(depth, dom));
            if !apart && class == other && class != Entry::Proof {
                let cods = [el.m.pi_cod(a, x), el.m.pi_cod(b, y)];
                calls(el, depth + 1, cods, seen, found);
            }
        }
        (
            View::Data(..)
            | View::Record(..)
            | View::Con(..)
            | View::Rec(..)
            | View::Rigid(..)
            | View::App(..),
            _,
        ) if alike && !a.waits() => {
            for (x, y) in el.m.parts(a).iter().zip(el.m.parts(b).iter()) {
                calls(el, depth, [x, y], seen, found);
            }
