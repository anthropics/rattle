










                    .with("@more", advice(call.fired.wanted.get(), AT_A_CALL))
                    .with("@more", advice(call.missed, LOOKED_UP))
                    .with("left", Part::Val(cx, goal))
                (tc.later).push((Remark::Advice, (tc.at, AT_A_CALL, Vec::new())));
                bound: &[],
                false => Err(NoStep::PassedOver),
                far: middle,
                names: &[],
                No::new(Refusal::TacticRefused, Class::NothingFound, code, tc.at)
                of: &instance,
                premise,
                statement,
                true => Ok((made, left)),
            "an_instance_leaves_arguments_open",
            "an_instance_runs_the_other_way",
            "and_more_stopped",
            .about(open),
            .and_then(|step| (walk.call).completed(tc, cx, (&side, step), Some(left)));
            .step(tc, &side, true)
            .with("goal", Part::Val(cx, goal))
            .with("listed", listed.unwrap_or(Part::Absent)));
            .with("needs", Part::Word(needs))
            .with("refusal", Part::Open(Part::Val(tc.cx, ty).into(), what))
            back,
            call.reflexivity(tc, cx, goal).ok_or_else(|| {
            continue;
            cx,
            determined(tc, goal, what, "WhatIsLeft")?;
            Err(_) => continue,
            Err(NoStep::NothingRewritten) => fitted = true,
            Err(NoStep::PassedOver) => {}
            if call.fired.wanted.get() {
            let code = "grw-no-reflexivity-closes-what-is-left";
            let left = call.write(tc, cx, goal, Val::NONE);
            let left = tc.m.eval_in(cx.env, left);
            let what = "what is left of the goal after the last rule";
            Ok(_) | Err(Unfit::Untold) => return Err(NoStep::PassedOver),
            Ok(instance) if tc.m.conv_ty(cx.depth as usize, instance.end, goal) => instance,
            Ok(split) => return Ok(split),
            old,
            Part::Flag(told.leaves_open),
            Part::Flag(told.runs_the_other_way),
            Part::Flag(told.stopped_at.len() > SHOWN),
            return Err(NoStep::PassedOver);
            return match tc.m.conv_ty(cx.depth as usize, made.0.end, goal) {
            tc.rest(rest, Some(left))
            ty: instance.types[near],
            wanted: Wanted {
            }
            })?
            },
            };
        (args.iter_mut()).for_each(|t| *t = tc.m.shift(*t, rests));
        )
        )
        )
        .with(
        .with(
        .with(
        .with("@more", advice(call.missed, LOOKED_UP)))
        .with("@vain", Part::Val(cx, goal))
        .with("back", Part::Flag(rule.back))
        .with("goal", Part::Val(cx, goal))
        .with("rule", quoted(rule.text))
        .with("stopped_at", Part::List(stopped.collect()))
        .with("unfinished", told.unfinished.unwrap_or(Part::Absent))
        args[left] = term;
        determined(tc, goal, "the goal", "TheGoalsTwoSides")?;
        goal = made.0.types[left];
        if let Some(made) = made {
        if tc.is_open(cx, statement) {
        let (kind, code) = (Refusal::TacticRefused, "grw-list-has-no-rule");
        let (kind, code) = (Refusal::TacticRefused, "grw-no-transitivity-fits");
        let (made, left) = step(tc, call, (rule, &congruences), goal)?;
        let (near, premise) = (sides[usize::from(back)], premises[usize::from(back)]);
        let head = tc.m.shift(instance.head, rests);
        let instance = match walk.call.settled(tc, cx, (number, notes), None) {
        let is_one = |it: &&Law| matches!(it.kind, Kind::Transitivity { .. });
        let left = premises[usize::from(!back)];
        let listed = laws.iter().find(is_one).map(|it| quoted(it.text));
        let made = walk
        let mut notes = shown.clone();
        let side = Site {
        let Some(old) = shown.value(near) else {
        let statement = instance.types[premise];
        match through(tc, &mut walk, k, goal) {
        middle,
        No::new(kind, class, "grw-goes-by-what-is-not-determined", tc.at)
        None => {
        notes.note(middle, old);
        Part::Absent
        Part::Word(code)
        premises,
        return Err(No::new(kind, Class::CallIllFormed, code, given.list_at));
        return Err(No::new(kind, Class::NothingFound, code, tc.at)
        return Err(NoStep::PassedOver);
        return Err(NoStep::PassedOver);
        return Err(NoStep::PassedOver);
        return Ok(());
        sides,
        Some(&rest) => {
        steps.push((made, left));
        term = tc.app(head, &args);
        }
        }
        }
        }
        }
        };
        };
        };
    (rule, congruences): (usize, &[usize]),
    )
    /// it does not serve as a transitivity here; if none does, that is what the refusal says
    /// it reads the goal's sides, and the rule rewrites neither
    call: &mut Call,
    congruences.sort_by_key(|&k| laws[k].links.len());
    determined(tc, goal, "the goal", "ASideOfTheGoal")?;
    else {
    Err(
    Err(No::new(kind, Class::NothingFound, code, rule.at)
    Err(NoStep::NothingRewritten)
    for ((instance, mut args), left) in steps.into_iter().rev() {
    for back in [false, true] {
    for k in 0..laws.len() {
    for rule in rules {
    goal: Val,
    if !fitted {
    if bears {
    if rules.is_empty() {
    if shown.lack_more_than(&[middle, premises[0], premises[1]]) {
    let (cx, call) = (tc.cx, &mut Call::new(&laws, &relations));
    let (cx, law) = (tc.cx, &walk.call.laws[number]);
    let (cx, told, rule) = (tc.cx, walk.told, &laws[rule]);
    let (kind, class) = (Refusal::RewriteUndetermined, Class::NotDeterminedYet);
    let (kind, code) = (Refusal::RewriteNoOccurrence, "grw-rule-rewrites-nothing");
    let (laws, mut walk, mut fitted) = (call.laws, Walk::new(call, rule, congruences), false);
    let (laws, relations) = laws::read(tc, given.list.as_deref().unwrap_or_default())?;
    let (mut goal, mut steps) = (tc.goal, Vec::new());
    let (rules, mut congruences) = (those(Kind::Rule), those(Kind::Congruence));
    let Kind::Transitivity {
    let mut term = match given.rests.first() {
    let rests = given.rests.len() as u32;
    let Some(mut shown) = walk.call.fits_all_of(tc, cx, law, goal) else {
    let Some(open) = tc.first_open(tc.cx, ty) else {
    let stopped = (told.stopped_at.iter().take(SHOWN)).map(|it| walk::shown(cx, it.1));
    let those = |kind| Vec::from_iter((0..laws.len()).filter(|&k| laws[k].kind == kind));
    NothingRewritten,
    Ok(Made::of(term))
    PassedOver,
    shown.forget(middle);
    tc: &mut Tc,
    }
    }
    }
    }
    }
    }
    }
    }
    } = law.kind
    } else {
    };
    };
    };
    };
) -> Res<Split> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `grw` (s4 §4.13): a goal `R a b` is rewritten by the rules of the list in turn. A transitivity splits the goal at a new middle, congruences
//! lead to the place, and the answer is the listed lemmas applied. It knows no relation but those of the list.
/// A step, with the premise that it leaves.
/// One rule's step, by the first transitivity that gives one.
/// Runs `grw`.
/// The refusal of what is open, if something is.
/// The rule's step on the left side of the goal, or else on the right, by the entry of this number.
/// Why an entry gives no step at a goal.
const AT_A_CALL: &str = "at-the-recursive-call";
const LOOKED_UP: &str = "looked-up-or-written";
enum NoStep {
fn advice(bears: bool, code: &'static str) -> Part {
fn determined(tc: &mut Tc, ty: Val, what: &'static str, needs: &'static str) -> Res {
fn step(
fn through(tc: &mut Tc, walk: &mut Walk, number: usize, goal: Val) -> Result<Split, NoStep> {
mod fit;
mod laws;
mod walk;
pub fn grw(tc: &mut Tc, given: Given) -> Res<Made> {
type Split = (Applied, usize);
use antt_tree::call::Remark;
use antt_tree::finding::Kind as Refusal;
use antt_values::Val;
use crate::no::{Class, Part};
use crate::rules::quoted;
use crate::{Given, Made, No, Res, Tc};
use fit::{Applied, Call, Site, Unfit, Wanted};
use laws::{Kind, Law};
use walk::{SHOWN, Walk};
}
}
}
}
}
}
