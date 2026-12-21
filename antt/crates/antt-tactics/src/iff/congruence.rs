









                    false => tc.held(cx, x, dom),
                    true => universe(tc, cx, x).is_some_and(|it| tc.m.conv_ty(depth, it, dom)),
                (x, tc.m.quote_at(cx, x, dom))
                (x, tc.m.quote_at(cx, x, dom))
                at,
                held.then_some(()).ok_or_else(ill_typed)?;
                let (x, body) = (tc.m.name("x"), tc.m.out().var(0));
                let beneath = beneath.iter().filter_map(|it| it.1).collect();
                let held = match beneath.iter().any(side) {
                let left = tc.m.quote(at.cx, by.to);
                let same = tc.m.out().lam(x, Binder::Term, body);
                let side = tc.fold(side);
                let side = |it: &((Premise, _), _)| j == it.0.0.shown || j == it.0.0.other;
                let x = noted.of(var.key).or(of.proposed[j]).ok_or(None)?;
                other,
                return Ok(Some(walk.made(n, at, way, (by, left), beneath)));
                shown,
                tc.key_of(side)
                tuple(tc, &[same; 2])
                turned,
                || tc.instance(cx, of.vars(false), (var.ty, universe), &mut noted);
                };
            (is_shown(shown) && !is_shown(other)).then_some(Premise {
            (None, Arg::Open(var)) => {
            (None, Arg::Settled(_)) => return Err(ill_typed()),
            (None, Arg::Settled(x)) if own.is_empty() || tc.held(cx, x, dom) => {
            (Some(proof), _) => (tc.m.later_in(cx.env, proof), proof),
            .then_some(())?;
            // (it was held to its type when the list was read, but for the levels)
            continue;
            continue;
            continue;
            continue;
            Err(None) => {}
            Err(Some(why)) => walk.rules.told.not_applied(n, why),
            let (a, b) = tc.converse(tc.cx, arg.open()?.ty)?;
            let [a, b] = [a, b].map(|side| {
            let [a, b] = [argument_of(args, a?)?, argument_of(args, b?)?];
            let [shown, other] = if turned { [b, a] } else { [a, b] };
            let is_shown = |j: usize| args[j].open().is_some_and(|it| shows.of(it.key).is_some());
            let same = tc.m.conv_ty(depth, had, y);
            let shows = shows.get_or_insert_with(|| it.of.shown_in(tc, it.from));
            let takes = of.levels.is_empty()
            let turned = shows.of(b?).is_some();
            let universe = universe(tc, cx, y).ok_or(DOES_NOT_TAKE)?;
            None => {
            noted.terms.push((var.key, y));
            Ok(by) => {
            parts.push(walk.place(tc, at.cx, x, way.further(premise.at as u32))?);
            same.then_some(()).ok_or(DOES_NOT_TAKE)?;
            Some(k) => pair(tc, steps, k, premise.turned),
            takes.then_some(()).ok_or(DOES_NOT_TAKE)?;
            }
            }
            }
            }
            })
            });
        (!all.is_empty()).then_some(Congruence(all))
        (arg.open()).is_some_and(|var| noted.of(var.key).or(of.proposed[j]).is_none()) && !inside(j)
        (it.gives == Gives::Iff && it.of.open.len() > 2 && it.heads.last != Last::Any)
        // (a side that computes to its variable would lead to the place again)
        args.push(written);
        by_eta: noted.shown_by_eta,
        for (&x, premise) in shown.iter().zip(&leads.0) {
        if let Some(had) = noted.of(var.key) {
        if parts.iter().all(Option::is_none) {
        let (args, mut shows) = (&it.of.args, None);
        let (dom, pi) = tc.term_pi(ty).ok_or(None)?;
        let (x, written) = match (proofs[j], *arg) {
        let all = Vec::from_iter(args.iter().enumerate().filter_map(&mut premise));
        let beneath = Vec::from_iter(leads.0.iter().copied().zip(shown).zip(parts));
        let it = &equations[n];
        let its = tc.type_in(at.cx, x)?;
        let mut parts = Vec::with_capacity(shown.len());
        let mut premise = |(at, arg): (usize, &Arg)| {
        let Some(leads) = of(tc, it) else {
        let Some(noted) = walk.rules.fit(tc, n, at) else {
        let Some(shown) = shown(tc, it, leads, at, &noted) else {
        let var = of.args[premise.other].open().ok_or(None)?;
        let x = noted.of(it.of.args[premise.shown].open()?.key)?;
        let y = part.map_or(x, |k| tc.m.later_in(cx.env, steps[k].left));
        match applied(tc, (it, noted), at, &walk.steps, &beneath) {
        proof: tc.app(head, &args),
        proofs[premise.at] = Some(match part {
        return Err(Some(Why::CongruenceNotShown));
        served: Default::default(),
        tc.m.force(its).as_universe().map(|_| x)
        to,
        ty = tc.m.pi_cod(pi, x);
        used: of.settled_by.clone(),
        }
        }
        }
        }
        } else {
        });
        };
        };
        };
        };
        };
    (it, mut noted): (&Equation, Binds),
    /// it is `Y ↔ X`
    at: &Place,
    at: &Place,
    at: usize,
    beneath: &Beneath,
    const DOES_NOT_TAKE: Option<Why> = Some(Why::CongruenceDoesNotTake);
    for &((premise, x), part) in beneath {
    for &n in all {
    for (j, arg) in of.args.iter().enumerate() {
    if of.args.iter().enumerate().any(unshown) {
    it.known.congruence.get_or_init(look).as_ref()
    it: &Equation,
    leads.0.iter().map(one).collect()
    leads: &Congruence,
    let (a, b) = tc.converse(cx, ty).ok_or(None)?;
    let (from, to) = if it.back { (b, a) } else { (a, b) };
    let (head, mut ty) = tc.lemma_at(cx, of, &own).ok_or(None)?;
    let (of, cx, depth) = (&it.of, at.cx, at.cx.depth as usize);
    let equations = walk.rules.has.equations.clone();
    let ill_typed = || Some(Why::ill_typed(of));
    let inside = |j| beneath.iter().any(|it| j == it.0.0.at || j == it.0.0.other);
    let level = tc.m.sort_of(cx.depth, ty).level().ok()?;
    let look = || {
    let mut args = Vec::with_capacity(of.args.len());
    let mut proofs: Vec<Option<Tm>> = vec![None; of.args.len()];
    let one = |premise: &Premise| {
    let own = (of.levels_by(tc, cx, &noted)).ok_or(Some(Why::LevelNotShown))?;
    let unshown = |(j, arg): (usize, &Arg)| {
    noted: &Binds,
    Ok(Instance {
    Ok(None)
    other: usize,
    shown: usize,
    Some(tc.m.universe_at(level))
    steps: &[Step],
    tc.m.conv_ty(depth, at.v, from).then_some(()).ok_or(None)?;
    tc: &mut Tc,
    tc: &mut Tc,
    turned: bool,
    }
    }
    }
    }
    })
    };
    };
    };
#[derive(Clone, Copy)]
) -> Option<Vec<Val>> {
) -> Result<Instance, Option<Why>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Congruences, `(X ↔ Y) → (F X ↔ F Y)`: they carry a function through a former that is no function type or product.
/// A premise `X ↔ Y` between two arguments, of which the side that is found shows just `X`. The numbers count among the arguments.
/// By the first congruence among these equations beneath which something changes, and which is typed at what that leaves.
/// checked with the round's function.
/// Each premise with the type that its side shows, and what has become of that.
/// The instance at what has become of the premises' sides. Their proofs are not checked here: each is a checked instance, or is
/// The premises that lead inside.
/// What the place shows for the premises' sides, if these are types.
fn applied(
fn shown(
fn universe(tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
pub fn of<'e>(tc: &mut Tc, it: &'e Equation) -> Option<&'e Congruence> {
pub fn through(walk: &mut Walk, tc: &mut Tc, all: &[usize], at: &Place, way: Way) -> Res<Part> {
pub struct Congruence(Vec<Premise>);
struct Premise {
type Beneath = [((Premise, Val), Part)];
use antt_values::{Binder, Cx, Tm, Val};
use crate::lemma::{Arg, argument_of};
use crate::matcher::{Binds, Last};
use crate::no::Res;
use crate::rules::{Equation, Gives};
use crate::simp::apply::{Applies, Instance, Place, Why};
use crate::tc::Tc;
use crate::walk::Way;
use super::carry::{Part, Step, pair, tuple};
use super::Converses;
use super::round::Walk;
}
}
}
}
}
}
