









                    found: parts.len() as u32,
                    label_at(k).unwrap_or(*at),
                    Misfit::TakesImplicits(fields[k]),
                    pattern: *at,
                    slot,
                    wanted: fields.len() as u32,
                    x: x.map(|x| st.told_of(x)),
                (Misfit::Hidden(*record, hidden), *at)
                (Misfit::NamesAHiddenOne(*record, field), label)
                ),
                ..
                declared: Some((record, _)),
                entry: st.tell(entry),
                let why = Why::TupleArity {
                None => continue,
                None => MayWrite::APattern,
                not_before: Box::new(no.told(&st)),
                return Err(no_record(s, HeadKind::from(&head), *at, false).into());
                return Err(st.refused(s, why, *at).into());
                Some((record, _)) => s.may_write(*record, k, label_at(k)),
                Some(k) => (
                };
            (.., Some(k)) if !labels.rest() => (Misfit::LeftOut(fields[k]), *at),
            (_, _, Some(k), _) => (Misfit::NoSuchField(named[k].0), named[k].1),
            (_, Some(k), ..) => (Misfit::Twice(named[k].0), named[k].1),
            (alive.iter_mut()).for_each(|a| a.hand_on_the_parts(&st.label, slot));
            (Some((record, _)), ..) if !hidden.is_empty() && !labels.rest() => {
            (Some((record, _)), ..) if let Some((field, label)) = named_hidden => {
            .collect();
            .map(|k| match declared {
            // Other fields than a × type's go by their labels, in whatever order they stand, and a tuple's parts go by their places.
            _ => match (0..fields.len()).find(no_blank) {
            continue;
            continue;
            fields: fields.clone(),
            Formed::Record {
            head,
            if !parts.is_empty() && (declared.is_some() || its.written().is_some()) {
            if parts.len() != fields.len() {
            labeled,
            let entry = &st.delta[st.position(entry.var).expect("what stays is live")];
            let part = labels.part(parts, its.step(*k));
            let rows = split::present(&st.label, &st.delta[position + k], Part::Component(k));
            let why = Why::StaysOver {
            may[*k] == MayWrite::ABlank && !matches!(part, None | Some(Pat::Blank { .. }))
            misfit,
            None => rest,
            pattern,
            pattern,
            place,
            rest_on: s.fields_rest_on(record),
            return Err(st.refused(s, why, at).into());
            slot,
            slot,
            slot,
            Some(place),
            Some(slot),
            Some(start) => faces::check_each(s, &start, rebound, rest, at)?,
            st.node_mut(record).telescope.extend(rows);
            x: x.map(|x| st.told_of(x)),
            || (0..named.len()).filter(|_| left_out.is_some() || named.len() != fields.len());
            }
            }
            }
            }
            })
            },
            },
            };
        (
        ) if by_labels => Some(Rc::new(Fields {
        .collect();
        .flat_map(|slot| alive.iter().flat_map(move |a| a.open_at(slot)))
        // (as many labels as fields, and none left out: no label is stray or stands twice)
        // 8.1: a clause that writes the tuple at x's slot hands its parts to the components' slots. One
        // that writes a name or a blank there needs nothing done here.
        _ => None,
        at,
        columns: st.columns_now(),
        Err((entry, no)) => {
        fields, declared, ..
        for k in 0..opening.parts().components.len() {
        if let Some(slot) = slot {
        kind: NodeKind::Opening(fields),
        let (misfit, pattern) = match (declared, again, stray, left_out) {
        let again = in_doubt().find(|k| named[..*k].iter().any(|it| it.0 == named[*k].0));
        let hidden = (0..fields.len()).filter(|k| may[*k] == MayWrite::Nothing);
        let hidden: Vec<_> = hidden.map(|k| fields[k]).collect();
        let in_doubt =
        let label = st.label.copied(s);
        let label_at = |k: usize| labels.part(named, its.step(k)).map(|it| it.1);
        let left_out = (0..fields.len()).find(|k| label_at(*k).is_none());
        let lowering = Asked::new(Rule::Lowering, Premise::Emission);
        let may: Vec<MayWrite> = (0..fields.len())
        let named_hidden = (hidden.clone()).find_map(|k| Some((fields[k], label_at(k)?)));
        let no_blank = |k: &usize| {
        let opening = unify::open(s, &mut st, x, stays, true, by(Premise::Carrying), at)?;
        let Pat::Tuple { parts, labels, at } = pat else {
        let rebound = &opening.parts().rebound;
        let rest = match start {
        let rest = node(s, f, st, alive, unserved)?;
        let Some(named) = labels.written() else {
        let start = faces::any_has_a_face(rebound).then(|| st.copied(s));
        let stray = in_doubt().find(|k| its.part(fields, labels.step(*k)).is_none());
        let term = lower::opening(s, &opening, rest);
        let why = Why::ExpectedRecord {
        let why = Why::LabelsDoNotFit {
        no_record(s, HeadKind::Stuck, at, labeled)
        Ok(label.asked(term, s, lowering, &[x_typed], at)?)
        Ok(stays) => stays,
        return Err(no_record(s, HeadKind::from(&head), at, labeled).into());
        return Err(st.refused(s, why, pattern).into());
        st.refused(s, why, pattern)
        telescope: split::telescope(&st, position, &[]),
        }
        }
        }
        })),
        };
        };
        };
        };
        };
        };
        };
    (by, at): (Asked, At<S>),
    (x, slot): (Option<Var<S>>, Typed<V<S>>),
    // 3.5: the node is recorded before x leaves Δ, with the telescope and the label as they stand.
    // Once x is opened (8.1), c̄ stand at `position..`, and their rows are appended to the telescope.
    at: At<S>,
    else {
    f: &Function<S::T>,
    for pat in written {
    let (head, _) = st.formed(s, slot.ty, by, at, |s| {
    let asked = (by(Premise::TypeHead), at);
    let by = |premise| Asked::new(Rule::Opening, premise);
    let by_labels = written.iter().any(|p| is_labeled(p));
    let fields = match (head, place, slot) {
    let Formed::Record {
    let head = held_to_the_fields(s, &st, (Some(x), x_typed), asked, written)?;
    let its = unify::labels(s, fields, at);
    let labeled = (written.iter().find(|p| super::is_tuple(p))).is_some_and(|p| is_labeled(p));
    let no_record = |s: &mut S, head, pattern, labeled| {
    let place = st.variable(x).and_then(|x| x.place.clone());
    let position = st.position(x).expect("the variable to be opened is live");
    let record = NodeRecord {
    let record = st.record_node(record);
    let slot = st.label.slot_of(x);
    let stays = judge::what_stays(s, &st, x, by(Premise::Stays), &st.copy_from(x, None, &[]));
    let stays = match st.asked(stays, s, by(Premise::Stays), &[x_typed], at)? {
    let written: Vec<_> = (slot.into_iter())
    let x_typed = st.variable(x).expect("it is a variable").bound.typed();
    mut alive: Vec<Alive<S::T>>,
    mut st: State<S::T>,
    Ok(head)
    s.holds(record.weight());
    s.scope(|s| {
    s: &mut S,
    s: &mut S,
    st: &State<S::T>,
    unserved: Unserved,
    written: Vec<&Pat<S::T>>,
    x: Var<S>,
    }
    } = &head
    })
    })?;
    };
    };
    };
    };
    };
) -> Made<S, Formed<S::T>> {
) -> Made<S, Tm<S>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A record's variable is opened in the tree in two places only (8.3): at a tuple pattern at a direct
//! of state is [`crate::unify::open`]'s, which 8.2 shares; the term is [`crate::lower::opening`]'s.
//! slot, where 4.5 puts the node; and where a constructor pattern meets a component of it (4.7, row 6).
//! The opening at a node of the tree (8.1): what the text owes, and where the clauses go. The change
///
/// `open x { tree }` (8.1). `at` is the pattern on whose account x is opened.
/// a Kan type (15.4), which [`crate::unify::open`] asks after the node is recorded. Then x leaves
/// goes into the one case.
/// of its arity; a record's pattern names each field once, or with `..` at most once, where the declaration lets it. `x`: the slot's own variable. `at`: the text on whose account the type is asked.
/// Premises, in this order: T's head form is a record type, which each pattern at x's slot fits; the type of every variable after x that stays lives before x (15.2); G is
/// What the patterns `written` at a slot owe to its type (8.1; 4.7, rows 1 and 2; 13.3, 4): the head form is a record type; a tuple stands at a × type
/// Δ, the components stand where x stood, everything goes through `[⟨c̄⟩/x]`, and every clause alive
pub(crate) fn held_to_the_fields<S: Sem>(
pub(super) fn open<S: Sem>(
use crate::judge::Formed;
use crate::sem::{Asked, At, MayWrite, Premise, Rule, Sem, Tm, Typed, V, Var};
use crate::state::{Fields, NodeKind, NodeRecord, Part, State};
use crate::text::{Function, Pat, Unserved};
use crate::why::{HeadKind, Made, Misfit, Why};
use crate::{faces, judge, lower, split, unify};
use std::rc::Rc;
use super::{Alive, is_labeled, node};
}
}
