// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a call is served (11.8).

use std::ops::Range;

use super::{at_or_beneath, descent, taken_at};
use crate::judge::{self, Differs, Elements, Formed};
use crate::lower;
use crate::sem::{
    Ask, Bound, Hint, Rho, SegEntry, Segment, Sem, Tm, Typed, Types, V, ValueHead, Var,
};
use crate::state::{
    ColumnThen, Label, NodeKind, NodeRecord, Nodes, Part, Present, Recursion, Served, served_among,
};
use crate::text::{Call, CallArg, PatPlace, PatStep};
use crate::why::{CallAt, Ended, FailedOf, Fault, HeadKind, Invariant, Made, Why, as_asked};

/// How a call is served (11.8, 19.8). Finding a recursive call is the elaborator's; serving it is
/// this crate's.
///
/// `nodes` is the handle that [`crate::sem::Leaf`] gave. `call` is the call as text. `args` are
/// its arguments' values, **one for each column**: an implicit one and a blank at its value, a
/// column that the call leaves out at the variable of its η-expansion (11.1). `applied` are
/// the arguments t̄ of a part `z t̄` of an infinitary field, which no judgment can take out of the
/// part's value; [`super::descends_at`] says where they stand and how many there are.
///
/// **Nothing is settled here.** A stop goes out as it came and no refusal is made of it (11.8's
/// last paragraph); the function keeps no state, and may be called again for the same call.
pub fn serve<S: Sem>(
    s: &mut S,
    nodes: &Nodes<S::T>,
    call: &Call<S::T>,
    args: &[Typed<V<S>>],
    applied: &[Typed<V<S>>],
) -> Ask<Result<Tm<S>, FailedOf<S>>> {
    as_asked(the_calls_term(s, nodes, call, args, applied))
}

/// The node 𝒩 that 11.3 gave the call to.
struct Server<'a, T: Types> {
    record: &'a NodeRecord<T>,
    recursion: &'a Recursion<T>,
    served: &'a Served<T>,
    /// A `rec` node (11.7); otherwise `ind` (11.6).
    rec: bool,
}

fn server<'a, T: Types>(nodes: &'a Nodes<T>, call: &Call<T>) -> Option<Server<'a, T>> {
    nodes.list.iter().find_map(|record| {
        let (recursion, rec) = match &record.kind {
            NodeKind::Ind(recursion) => (recursion, false),
            NodeKind::Rec(recursion) => (recursion, true),
            NodeKind::Split | NodeKind::Opening(_) => return None,
        };
        let served = served_among(&recursion.serves, call.id)?;
        Some(Server {
            record,
            recursion,
            served,
            rec,
        })
    })
}

/// The refusals' common parts.
struct Telling<'a, T: Types> {
    label: &'a Label<T>,
    call: &'a Call<T>,
}

impl<T: Types> Telling<'_, T> {
    fn call(&self) -> CallAt<T> {
        CallAt::of(self.call)
    }

    fn failed<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>) -> FailedOf<S> {
        self.label.refused(s, why, self.call.at)
    }

    fn refused<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>) -> Ended<T, S::Here> {
        self.failed(s, why).into()
    }

    /// The node's record lacks what its maker owes it, or a present value lacks the constructor that
    /// the clause's own pattern has there: antt's own fault (18.4).
    fn fault<S: Sem<T = T>>(&self, s: &mut S) -> FailedOf<S> {
        let fault = Fault::StateBroken {
            invariant: Invariant::Slots,
            state: Vec::new(),
        };
        self.failed(s, Why::Internal(fault))
    }

    /// [`Telling::fault`], as how the call's serving ends.
    fn broken<S: Sem<T = T>>(&self, s: &mut S) -> Ended<T, S::Here> {
        self.fault(s).into()
    }
}

fn row<T: Types>(record: &NodeRecord<T>, part: Part) -> Option<&Present<T>> {
    record.telescope.iter().find(|present| present.part == part)
}

/// 11.8, 2: from the value at the place's column, down along the path: at a step `c.k` by the head
/// form, which must be c, or the call is refused; at a step `.k` by the projection of that label.
fn what_the_call_has<S: Sem>(
    s: &mut S,
    telling: &Telling<'_, S::T>,
    args: &[Typed<V<S>>],
    place: &PatPlace<S::T>,
) -> Made<S, Typed<V<S>>> {
    let Some(mut here) = args.get(place.column).copied() else {
        return Err(telling.broken(s));
    };
    let mut so_far = PatPlace::column(place.column);
    let no_record = |s: &mut S, slot, head| {
        let why = Why::ArgumentOfACallAtNoRecord {
            call: telling.call(),
            value: slot,
            head,
        };
        telling.failed(s, why)
    };
    for step in place.path.iter() {
        here = match *step {
            PatStep::Con(wanted, k) => {
                let no_head = |s: &mut S, path: &PatPlace<S::T>| {
                    let why = Why::CallHasNoHead {
                        call: telling.call(),
                        path: path.clone(),
                        value: here,
                        wanted,
                    };
                    telling.failed(s, why)
                };
                // The step wants a constructor: if the value's type is not a data type, or its form is not yet settled,
                // the call has no head there and is refused without reading the value.
                let (_, Elements::MoreThanOne(data)) =
                    judge::formed_unsettled(s, here.ty, |s| no_head(s, &so_far))??
                else {
                    return Err(no_head(s, &so_far).into());
                };
                match judge::value_head_for_a_call(s, here.value, &data)? {
                    // (A place's step names a field of the constructor's declaration: one that the value lacks
                    // is antt's own fault, not the call's.)
                    ValueHead::Con { con, fields } | ValueHead::PathCon { con, fields }
                        if con == wanted =>
                    {
                        match fields.get(k) {
                            Some(field) => *field,
                            None => return Err(telling.broken(s)),
                        }
                    }
                    _ => return Err(no_head(s, &so_far).into()),
                }
            }
            PatStep::Tuple(..) => {
                let at_none = |s: &mut S| no_record(s, here, HeadKind::Stuck);
                // (The call's earlier arguments can make the type another one than the pattern's.)
                match judge::formed_unsettled(s, here.ty, at_none)??.0 {
                    Formed::Record { fields, tele, .. }
                        if let Some(k) =
                            step.position(fields.len(), |k| s.label_of(fields[k], k)) =>
                    {
                        let mut earlier = Vec::new();
                        for f in &fields[..k] {
                            earlier.push(s.project(here.value, *f)?);
                        }
                        Typed {
                            value: s.project(here.value, fields[k])?,
                            ty: s.tele_type(&tele, &earlier)?,
                        }
                    }
                    head => return Err(no_record(s, here, HeadKind::from(&head)).into()),
                }
            }
        };
        so_far = so_far.then(*step);
    }
    Ok(here)
}

/// 11.8, 6. The term hands on the hypotheses of the nodes above `record` as they are, and each holds only at what its node keeps and at its own part. So θ must fix those:
/// as they stood at `record`, under θ, they are what they are now. The first that is not, with its place.
#[allow(clippy::type_complexity)]
fn moved_under_a_hypothesis<'n, S: Sem>(
    s: &mut S,
    telling: &Telling<'_, S::T>,
    nodes: &'n Nodes<S::T>,
    record: &NodeRecord<S::T>,
    theta: &Rho<S::T>,
) -> Made<S, Option<(Option<&'n PatPlace<S::T>>, Differs<S::T>)>> {
    let trail = &nodes.label.trail;
    let then = row(record, Part::InHand).map_or(0, |y| y.held.made_after());
    let compared = |s: &mut S, called, now, types: Option<(V<S>, V<S>)>| match types {
        Some((of_the_call, ty)) => match judge::types_convert(s, of_the_call, ty)? {
            Ok(_) => judge::converts(s, called, now, ty),
            differ => Ok(differ),
        },
        None => judge::dims_equal(s, called, now),
    };
    for node in (nodes.list.iter()).take_while(|node| !std::ptr::eq(&***node, record)) {
        let (NodeKind::Ind(recursion) | NodeKind::Rec(recursion)) = &node.kind else {
            continue;
        };
        // The recursive fields of the constructor that stands for the node's variable here, if one does.
        let mut recursive = None;
        if let Some(c) = taken_at(&nodes.label, &recursion.place) {
            let declared = s.declared_by(c, telling.call.at)?;
            let (_, decl) = declared.con(c).expect("a constructor of its type");
            let fields = decl.fields.iter().enumerate();
            let fields = fields.filter(|(_, field)| field.recursive.is_some());
            recursive = Some(fields.map(|(k, _)| k).collect::<Vec<usize>>());
        }
        // (a node that serves no call has its hypotheses for faces alone, which the kernel holds: 11.4)
        if recursion.serves.is_empty() || recursive.as_ref().is_some_and(Vec::is_empty) {
            continue;
        }
        let rec = matches!(node.kind, NodeKind::Rec(_));
        for (nth, kept) in node.telescope.iter().enumerate() {
            // (θ sends what `record` keeps to what it is now)
            let still = |it: &Present<S::T>| it.was == kept.was && it.part == Part::Before;
            let by_its_fields = match kept.part {
                Part::Before if record.telescope.get(nth).is_some_and(still) => continue,
                Part::Before => None,
                Part::Field(k) if row(node, Part::Hypothesis(k)).is_some() => None,
                Part::InHand if rec => recursive.as_ref(),
                _ => continue,
            };
            let (was, was_ty) = kept.held.read(s, &trail[..then])?;
            let (called, (now, ty)) = (s.under(was, theta)?, kept.held.read(s, trail)?);
            let of_the_call = was_ty.map(|ty| s.under_type(ty, theta)).transpose()?;
            let mut pairs = vec![(called, now, of_the_call.zip(ty))];
            if let (Some(recursive), Some((of_the_call, ty))) = (by_its_fields, pairs[0].2) {
                let mut fields = |value, ty| -> Made<S, _> {
                    let formed = judge::formed_unsettled(s, ty, |s| telling.fault(s))??;
                    let (_, Elements::MoreThanOne(data)) = formed else {
                        return Err(telling.broken(s));
                    };
                    Ok(judge::value_head_for_a_call(s, value, &data)?)
                };
                // (a type with a `Below` has no path constructor)
                if let (ValueHead::Con { con, fields: a }, ValueHead::Con { con: c, fields: b }) =
                    (fields(called, of_the_call)?, fields(now, ty)?)
                    && con == c
                {
                    let pair = |&k: &usize| (a[k].value, b[k].value, Some((a[k].ty, b[k].ty)));
                    pairs = recursive.iter().map(pair).collect();
                }
            }
            for (called, now, types) in pairs {
                if let Err(differs) = compared(s, called, now, types)? {
                    return Ok(Some((kept.place.as_ref(), differs)));
                }
            }
        }
    }
    Ok(None)
}

/// Whether a column's value, as it stood at the node, hangs on nothing that the node binds again.
fn is_kept<S: Sem>(s: &mut S, telescope: &[Present<S::T>], column: ColumnThen<S::T>) -> Ask<bool> {
    let mut entries = Vec::new();
    for row in telescope {
        if matches!(row.part, Part::Reach | Part::InHand | Part::After) {
            let (var, itself) = (row.was, s.var(row.was));
            let value = s.eval(&itself)?;
            entries.push(match row.was_ty {
                Some(ty) => SegEntry::Variable(Bound { var, value, ty }),
                None => SegEntry::Cube(vec![(var, value)]),
            });
        }
    }
    let Some(ty) = column.ty else {
        return Ok(false);
    };
    let value = column.value;
    judge::converts_with_its_copy(s, Typed { value, ty }, &Segment { entries })
}

fn the_calls_term<S: Sem>(
    s: &mut S,
    nodes: &Nodes<S::T>,
    call: &Call<S::T>,
    args: &[Typed<V<S>>],
    applied: &[Typed<V<S>>],
) -> Made<S, Tm<S>> {
    let telling = Telling {
        label: &nodes.label,
        call,
    };
    let Some(Server {
        record,
        recursion,
        served: entry,
        rec,
    }) = server(nodes, call)
    else {
        // No node above the leaf has it: 11.3, 6. The tree refuses such a call before the body is
        // read, so this is met only by a call that the elaborator did not list among the clause's calls.
        let why = Why::NotStructural {
            call: telling.call(),
            columns: Vec::new(),
            passed: Vec::new(),
            bound_by_a_local_elim: false,
        };
        return Err(telling.refused(s, why));
    };
    // In a block of functions declared together (11.9.7) the call is of a member fₖ, which may be
    // another than the fᵢ at whose leaf it stands. The node keeps each member's root telescope,
    // columns and indices: it is fₖ's that steps 2 to 5 go by. The part and the hypothesis are
    // fᵢ's own.
    let member = match &recursion.block {
        Some(block) => match block.get(entry.of) {
            Some(member) => Some(member),
            None => return Err(telling.broken(s)),
        },
        None => None,
    };
    let (telescope, columns, indices_then, goal_then) = match member {
        Some(member) => (
            &member.telescope,
            &member.columns,
            &member.indices,
            member.goal,
        ),
        None => (
            &record.telescope,
            &record.columns,
            &recursion.indices,
            recursion.goal,
        ),
    };
    if args.len() != columns.len() || applied.len() != entry.applied {
        return Err(telling.broken(s));
    }

    // The part: y's present value, followed down the steps at which the call descends. The splits
    // between 𝒩 and the leaf have given that value the shape of the clause's pattern.
    // At an `ind` node it is a field of the case itself, and is read as that: under a face of the body, a path
    // constructor's value is what its face says.
    let (from, steps) = match (rec, &entry.steps[..]) {
        (false, [down]) => (Part::Field(down.field), &[][..]),
        (_, steps) => (Part::InHand, steps),
    };
    let Some(from) = row(record, from) else {
        return Err(telling.broken(s));
    };
