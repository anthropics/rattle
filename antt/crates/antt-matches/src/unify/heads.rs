// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Heads (7.7, 7.3): injectivity at a data type with no path constructor.

use super::discharge::{as_an_equation, equation_entry, level_of};
use super::refute::{data_with_no_path, indices_of};
use super::{InHand, Sides, after_the_equation, put_the_witnesses_of_what_stays, what_stays};
use crate::deriv::{DataHead, Emitted, Frame, Heads, HeadsParts, Invertible, Step};
use crate::judge::Head;
use crate::lower;
use crate::sem::{
    Ask, Asked, At, ClosedBy, Con, Declared, Derived, Layers, Open, Place, Premise, Rule, Sem,
    Side, Tele, TeleOf, TypeHead, Typed, V,
};
use crate::state::{Entry, Equation, EquationAt, State, TargetStep, Variable};
use crate::why::{Invariant, Made};

const RULE: Rule = Rule::Heads;

/// Heads (7.7). *Guard:* T's head form is a data type Y whose declaration has no index and no path
/// constructor, and both sides have the head constructor c. The step puts one new equation
/// for each field, in the fields' order, whether or not the two fields already convert, and none for
/// a constructor with no field. q̄'' stand where q stood, and everything goes through
/// `[Y.ap_c ps_Y b̄ ā q̄'' / q]`. At an indexed family c must be invertible, and the step puts one equation, between the free fields (7.3).
pub(super) fn heads<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    sides: &mut Sides<S::T>,
) -> Made<S, Option<Step<S::T>>> {
    let Some((data, declared)) = data_with_no_path(s, st, hand, head, RULE)? else {
        return Ok(None);
    };
    let target = sides.head(s, st, hand, Side::Target, RULE)?;
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let (
        Head::Con {
            con,
            fields: target_fields,
        },
        Head::Con {
            con: other,
            fields: scrutinee_fields,
        },
    ) = (&*target, &*scrutinee)
    else {
        return Ok(None);
    };
    if con != other {
        // By 7.0's order Refute (7.4) is asked before Heads, and its conflict takes two different
        // heads.
        return Ok(None);
    }
    let invertible = match declared.no_confusion {
        Open::Open => None,
        Open::ClosedByShape(_) => {
            let found = invertible(s, &declared, *con, indices_of(head), hand.at);
            match st.asked(found, s, Asked::new(RULE, Premise::Declared), &[], hand.at)? {
                None => return Ok(None),
                found => found,
            }
        }
    };
    let goal_level = hand.goal_level(s, st, RULE)?;
    let (xi, from) = after_the_equation(st, hand);
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;

    let emission = Asked::new(RULE, Premise::Emission);
    let both = [hand.side(Side::Target), hand.side(Side::Scrutinee)];
    // 7.12: two literals give up all the layers that they share at once. (Only where 9.5 pads nothing.)
    let layers = match declared.in_type_zero {
        true => s.shared_layers(both[0].value, both[1].value),
        false => None,
    };
    let beneath = layers.as_ref().map(|layers| {
        let ty = target_fields[0].ty;
        // (beneath one literal nothing is left to equate)
        [layers.target, layers.scrutinee].map(|value| match layers.same {
            true => Vec::new(),
            false => vec![Typed { value, ty }],
        })
    });
    let (target_fields, scrutinee_fields) = match &beneath {
        Some([target, scrutinee]) => (target, scrutinee),
        None => (target_fields, scrutinee_fields),
    };
    let values = [target_fields, scrutinee_fields]
        .map(|fields| fields.iter().map(|f| f.value).collect::<Vec<V<S>>>());
    let values = [&values[0][..], &values[1][..]];
    let entries = match &invertible {
        Some(c) => between_the_free_fields(s, &hand.q.equation, &data, c, values).map(Some),
        None => new_equations(
            s,
            &hand.q.equation,
            &data,
            *con,
            target_fields,
            scrutinee_fields,
        ),
    };
    let Some(entries) = st.asked(entries, s, emission, &both, hand.at)? else {
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
    };
    let parts: Vec<EquationAt<S::T>> = entries.iter().map(as_an_equation).collect();
    let ap = match &invertible {
        Some(c) => {
            let part = parts.first().map(|part| s.var(part.q.var));
            let tm = lower::ap_at_the_forced(s, &data, c, hand.q.equation.ty, values, part);
            tm.and_then(|tm| {
                let value = s.eval(&tm)?;
                Ok(Emitted { tm, value })
            })
        }
        None => ap_c(
            s,
            &data,
            (*con, layers.as_ref()),
            target_fields,
            scrutinee_fields,
            &parts,
            hand.at,
        ),
    };
    let ap = st.asked(ap, s, emission, &both, hand.at)?;

    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, RULE)?;
    let goal = st.goal;
    let position = st
        .position(hand.var())
        .expect("q is the equation in hand (7.0), and nothing above takes it out of Δ");
    let carrying = Asked::new(RULE, Premise::Carrying);
    let again = st.bind_again(
        s,
        vec![(hand.var(), ap.value)],
        &[hand.var()],
        &xi,
        carrying,
    );
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    st.insert(position, entries.into_iter().map(Entry::Variable).collect());
    let step = Heads::new(
        stays,
        HeadsParts {
            q: hand.q.clone(),
            data,
            con: *con,
            target_fields: target_fields.clone(),
            scrutinee_fields: scrutinee_fields.clone(),
            parts,
            ap,
            frame: Frame {
                xi: again.old,
                goal,
                goal_level,
            },
            rebound: again.new,
            layers,
            invertible,
        },
