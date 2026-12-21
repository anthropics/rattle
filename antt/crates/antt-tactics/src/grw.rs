// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `grw` (s4 §4.13): a goal `R a b` is rewritten by the rules of the list in turn. A transitivity splits the goal at a new middle, congruences
//! lead to the place, and the answer is the listed lemmas applied. It knows no relation but those of the list.

mod fit;
mod laws;
mod walk;

use crate::no::{Class, Part};
use crate::rules::quoted;
use crate::{Given, Made, No, Res, Tc};
use antt_tree::call::Remark;
use antt_tree::finding::Kind as Refusal;
use antt_values::Val;
use fit::{Applied, Call, Site, Unfit, Wanted};
use laws::{Kind, Law};
use walk::{SHOWN, Walk};

const LOOKED_UP: &str = "looked-up-or-written";
const AT_A_CALL: &str = "at-the-recursive-call";

/// A step, with the premise that it leaves.
type Split = (Applied, usize);

/// Why an entry gives no step at a goal.
enum NoStep {
    /// it reads the goal's sides, and the rule rewrites neither
    NothingRewritten,
    /// it does not serve as a transitivity here; if none does, that is what the refusal says
    PassedOver,
}

/// The rule's step on the left side of the goal, or else on the right, by the entry of this number.
fn through(tc: &mut Tc, walk: &mut Walk, number: usize, goal: Val) -> Result<Split, NoStep> {
    let (cx, law) = (tc.cx, &walk.call.laws[number]);
    let Kind::Transitivity {
        sides,
        middle,
        premises,
    } = law.kind
    else {
        return Err(NoStep::PassedOver);
    };
    let Some(mut shown) = walk.call.fits_all_of(tc, cx, law, goal) else {
        return Err(NoStep::PassedOver);
    };
    shown.forget(middle);
    if shown.lack_more_than(&[middle, premises[0], premises[1]]) {
        return Err(NoStep::PassedOver);
    }
    for back in [false, true] {
        let (near, premise) = (sides[usize::from(back)], premises[usize::from(back)]);
        let Some(old) = shown.value(near) else {
            return Err(NoStep::PassedOver);
        };
        let mut notes = shown.clone();
        notes.note(middle, old);
        let instance = match walk.call.settled(tc, cx, (number, notes), None) {
            Ok(instance) if tc.m.conv_ty(cx.depth as usize, instance.end, goal) => instance,
            Ok(_) | Err(Unfit::Untold) => return Err(NoStep::PassedOver),
            Err(_) => continue,
        };
        let statement = instance.types[premise];
        if tc.is_open(cx, statement) {
            continue;
        }
        let side = Site {
            cx,
            old,
            ty: instance.types[near],
            back,
            wanted: Wanted {
                of: &instance,
                premise,
                far: middle,
                bound: &[],
                names: &[],
                statement,
            },
        };
        let left = premises[usize::from(!back)];
        let made = walk
            .step(tc, &side, true)
            .and_then(|step| (walk.call).completed(tc, cx, (&side, step), Some(left)));
        if let Some(made) = made {
            return match tc.m.conv_ty(cx.depth as usize, made.0.end, goal) {
                true => Ok((made, left)),
                false => Err(NoStep::PassedOver),
            };
        }
    }
    Err(NoStep::NothingRewritten)
}

/// The refusal of what is open, if something is.
fn determined(tc: &mut Tc, ty: Val, what: &'static str, needs: &'static str) -> Res {
    let Some(open) = tc.first_open(tc.cx, ty) else {
        return Ok(());
    };
    let (kind, class) = (Refusal::RewriteUndetermined, Class::NotDeterminedYet);
    Err(
        No::new(kind, class, "grw-goes-by-what-is-not-determined", tc.at)
            .with("refusal", Part::Open(Part::Val(tc.cx, ty).into(), what))
            .with("needs", Part::Word(needs))
            .about(open),
    )
