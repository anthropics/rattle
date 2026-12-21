









                    s.declared_by(*c, at)?.no_confusion =>
                found => found,
                goal,
                goal_level,
                if let Open::Open | Open::ClosedByShape(ClosedBy::Host) =
                let value = s.eval(&tm)?;
                None => return Ok(None),
                Ok(Emitted { tm, value })
                todo.extend(parts);
                xi: again.old,
            &data,
            &data,
            &hand.q.equation,
            &parts,
            (*con, layers.as_ref()),
            *con,
            _ => return Ok(None),
            ap,
            con,
            con,
            con,
            con: *con,
            con: other,
            data,
            false => vec![Typed { value, ty }],
            fields,
            fields: scrutinee_fields,
            fields: target_fields,
            frame: Frame {
            free,
            hand.at,
            index: q.index,
            indices,
            invertible,
            later_fields: Vec::new(),
            layers,
            let (tm, value) = (s.refl(), s.refl_at(ty, layers.count));
            let found = invertible(s, &declared, *con, indices_of(head), hand.at);
            let part = parts.first().map(|part| s.var(part.q.var));
            let tm = lower::ap_at_the_forced(s, &data, c, hand.q.equation.ty, values, part);
            let ty = s.data_type(data.sort, &data.levels, &[], &[]);
            level,
            levels: data.levels.clone(),
            match st.asked(found, s, Asked::new(RULE, Premise::Declared), &[], hand.at)? {
            parts,
            pattern,
            place: q.place.as_ref().map(|p| p.then(TargetStep::Con(con, i))),
            Place::Con(c, parts)
            Place::Field(k, path) if path.is_empty() && !forced.contains(k) => forced.push(*k),
            ps: values(&data.ps),
            put_by: q.put_by,
            q: hand.q.clone(),
            rebound: again.new,
            return Ok(Emitted { tm, value });
            return Ok(None);
            s,
            s,
            scrutinee: *a,
            scrutinee_fields,
            scrutinee_fields,
            scrutinee_fields: scrutinee_fields.clone(),
            scrutinee_fields: values(scrutinee_fields),
            target: *b,
            target_fields,
            target_fields,
            target_fields: target_fields.clone(),
            target_fields: values(target_fields),
            tm.and_then(|tm| {
            true => Vec::new(),
            ty,
            ty: b.ty,
            value: scrutinee,
            {
            }
            }
            })
            },
        &[hand.var()],
        &xi,
        (!forced.iter().any(names_a_free_one)).then_some(Invertible {
        ),
        ),
        .expect("q is the equation in hand (7.0), and nothing above takes it out of Δ");
        .map(|fields| fields.iter().map(|f| f.value).collect::<Vec<V<S>>>());
        .position(hand.var())
        // (beneath one literal nothing is left to equate)
        // By 7.0's order Refute (7.4) is asked before Heads, and its conflict takes two different
        // heads.
        1 => (q.place.as_ref().zip(steps.pop())).map(|(place, step)| place.then(step)),
        [layers.target, layers.scrutinee].map(|value| match layers.same {
        _ => q.place.clone(),
        args.push(s.quote(layers.count)?);
        args.push(s.quote(value.value)?);
        args.push(s.var(part.q.var));
        carrying,
        earlier.push(part.bound.value);
        false => None,
        Head::Con {
        Head::Con {
        HeadsParts {
        index: q.index,
        later_fields: steps,
        len: target_fields.len(),
        let emitted = s.tele_type(&eqs, &earlier)?;
        let equation = Equation {
        let part = equation_entry(s, emitted, equation);
        let Some(level) = level_of(s, b.ty)? else {
        let ty = target_fields[0].ty;
        level,
        match place {
        None => (target_fields, scrutinee_fields),
        None => ap_c(
        None => new_equations(
        None => s.derived(data.sort, Derived::Ap(con), &data.levels, at)?,
        of: TeleOf::Eqs {
        Open::ClosedByShape(_) => {
        Open::Open => None,
        parts.push(part);
        place,
        put_by: q.put_by,
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
        return Ok(None);
        return Ok(None);
        return Ok(None);
        return Ok(None);
        return Ok(Vec::new());
        s,
        scrutinee: Typed {
        Some([target, scrutinee]) => (target, scrutinee),
        Some(c) => between_the_free_fields(s, &hand.q.equation, &data, c, values).map(Some),
        Some(c) => {
        Some(layers) => layers.ap.clone(),
        Some(layers) if layers.same => {
        stays,
        steps.clear();
        target: Typed { value: target, ty },
        true => s.shared_layers(both[0].value, both[1].value),
        ty,
        vec![(hand.var(), ap.value)],
        }
        }
        }
        }
        })
        }),
        },
        },
        },
        },
        },
        };
        };
    (con, layers): (Con<S>, Option<&Layers<S::T>>),
    )
    ) = (&*target, &*scrutinee)
    );
    );
    // 7.12: two literals give up all the layers that they share at once. (Only where 9.5 pads nothing.)
    Ask, Asked, At, ClosedBy, Con, Declared, Derived, Layers, Open, Place, Premise, Rule, Sem,
    at: At<S>,
    at: At<S>,
    c: &Invertible<S::T>,
    con: Con<S>,
    con: Con<S>,
    data: &DataHead<S::T>,
    data: &DataHead<S::T>,
    data: &DataHead<S::T>,
    declared: &Declared<S::T>,
    else {
    fields: [&[V<S>]; 2],
    for (i, (b, a)) in target_fields.iter().zip(scrutinee_fields).enumerate() {
    for part in parts {
    for value in data.ps.iter().chain(target_fields).chain(scrutinee_fields) {
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    if c.free.len() == 1 {
    if con != other {
    if let Some(layers) = layers {
    indices: Vec<V<S>>,
    let (
    let (mut forced, mut todo): (_, Vec<&Place<S::T>>) = (Vec::new(), pattern.iter().collect());
    let (target_fields, scrutinee_fields) = match &beneath {
    let (xi, from) = after_the_equation(st, hand);
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    let again = st.bind_again(
    let ap = match &invertible {
    let ap = st.asked(ap, s, emission, &both, hand.at)?;
    let beneath = layers.as_ref().map(|layers| {
    let both = [hand.side(Side::Target), hand.side(Side::Scrutinee)];
    let carrying = Asked::new(RULE, Premise::Carrying);
    let emission = Asked::new(RULE, Premise::Emission);
    let emitted = s.id_type(level, ty, target, scrutinee);
    let entries = match &invertible {
    let eqs = Tele {
    let equation = Equation {
    let fields = decl.fields.len();
    let free: Vec<usize> = (0..fields).filter(|k| !forced.contains(k)).collect();
    let goal = st.goal;
    let goal_level = hand.goal_level(s, st, RULE)?;
    let head = match layers {
    let invertible = match declared.no_confusion {
    let layers = match declared.in_type_zero {
    let mut args = Vec::new();
    let mut earlier: Vec<V<S>> = Vec::new();
    let mut parts: Vec<Variable<S::T>> = Vec::new();
    let mut steps: Vec<_> = c.free.iter().map(|k| TargetStep::Con(c.con, *k)).collect();
    let names_a_free_one = |k: &usize| free.iter().any(|f| decl.fields[*k].names.has(*f));
    let parts: Vec<EquationAt<S::T>> = entries.iter().map(as_an_equation).collect();
    let pattern = s.target_in_full(con, at)?;
    let place = match steps.len() {
    let position = st
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let Some((_, decl)) = declared.con(con) else {
    let Some((data, declared)) = data_with_no_path(s, st, hand, head, RULE)? else {
    let Some((ty, level, [target, scrutinee])) = lower::the_free_fields(s, data, c, fields)? else {
    let Some(entries) = st.asked(entries, s, emission, &both, hand.at)? else {
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;
    let step = Heads::new(
    let target = sides.head(s, st, hand, Side::Target, RULE)?;
    let tm = s.app(head, args);
    let value = s.eval(&tm)?;
    let values = [&values[0][..], &values[1][..]];
    let values = [target_fields, scrutinee_fields]
    let values = |fields: &[Typed<V<S>>]| fields.iter().map(|f| f.value).collect();
    Ok(
    Ok(Emitted { tm, value })
    Ok(Some(parts))
    Ok(Some(Step::Heads(step)))
    Ok(vec![equation_entry(s, emitted, equation)])
    parts: &[EquationAt<S::T>],
    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, RULE)?;
    q: &Equation<S::T>,
    q: &Equation<S::T>,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    scrutinee_fields: &[Typed<V<S>>],
    scrutinee_fields: &[Typed<V<S>>],
    Side, Tele, TeleOf, TypeHead, Typed, V,
    sides: &mut Sides<S::T>,
    st.insert(position, entries.into_iter().map(Entry::Variable).collect());
    st: &mut State<S::T>,
    target_fields: &[Typed<V<S>>],
    target_fields: &[Typed<V<S>>],
    while let Some(place) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
) -> Ask<Emitted<S::T>> {
) -> Ask<Option<Invertible<S::T>>> {
) -> Ask<Option<Vec<Variable<S::T>>>> {
) -> Ask<Vec<Variable<S::T>>> {
) -> Made<S, Option<Step<S::T>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Heads (7.7, 7.3): injectivity at a data type with no path constructor.
/// 7.3's q'', if a field is free. Between two or more it stands at their × type, and Record takes it apart.
/// 7.3: whether c's declared indices are a pattern over its own fields. Each place holds a field, none twice, or a constructor of a data type with no index and no path constructor; and the type
/// `[Y.ap_c ps_Y b̄ ā q̄'' / q]`. At an indexed family c must be invertible, and the step puts one equation, between the free fields (7.3).
/// `Y.ap_c ps_Y b̄ ā q̄''`, or 7.12's `apⁿ q''` or `refl`, as a term and as a value: the state has it for q.
/// a constructor with no field. q̄'' stand where q stood, and everything goes through
/// an earlier field it moves the scrutinee's side by `Prim.tr` (3.6); this crate reads
/// constructor, and both sides have the head constructor c. The step puts one new equation
/// derived definition, one part at a time, each at the earlier parts: where a field's type depends on
/// for each field, in the fields' order, whether or not the two fields already convert, and none for
/// Heads (7.7). *Guard:* T's head form is a data type Y whose declaration has no index and no path
/// of such a field names no field that the pattern does not hold.
/// q̄'': part i has the scrutinee's side āᵢ and the target's side b̄ᵢ, each at its own type, the emitted
/// that type and does not build it.
/// type that 9.6's `Eqs` gives it at (b̄ ; ā), and q's place followed by (c, i). `Eqs` is read off the
const RULE: Rule = Rule::Heads;
fn ap_c<S: Sem>(
fn between_the_free_fields<S: Sem>(
fn invertible<S: Sem>(
fn new_equations<S: Sem>(
pub(super) fn heads<S: Sem>(
use crate::deriv::{DataHead, Emitted, Frame, Heads, HeadsParts, Invertible, Step};
use crate::judge::Head;
use crate::lower;
use crate::sem::{
use crate::state::{Entry, Equation, EquationAt, State, TargetStep, Variable};
use crate::why::{Invariant, Made};
use super::discharge::{as_an_equation, equation_entry, level_of};
use super::refute::{data_with_no_path, indices_of};
use super::{InHand, Sides, after_the_equation, put_the_witnesses_of_what_stays, what_stays};
}
}
}
}
}
};
