// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the crate's refusal to the elaborator's error (the matches specification, 18.2): one function, [`owned`], an exhaustive `match` on `Why` and on the enums nested in it, so
//! that a variant which is added in the crate does not compile until it is answered here. Each value is read back once into a `ShownTerm`, each declared thing and each entry's name
//! into a `NamedItem`, the author's own text into a `Quoted`, each span into a `message::Place`. The findings, with their codes and their words, lie in their kinds' homes under
//! `matter/`; what they share in `matter/matches.rs`.
//!
//! [`owned`] notes the refusal, makes what every finding has, and sends each variant to the file of its sections; the files below this one hold the reading and the findings.

use super::{Judge, Kernel, MVar};
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK, Related};
use crate::elab::shows::kcx::*;
use crate::elab::shows::{Cx, Deciding, ShownMetas};
use crate::matter::matches as m;
use crate::matter::reason::{self, Reason};
use crate::matter::{self, NamedItem, NotWritten, Quoted, ShownTerm, SideIs, cannot_infer as ci};
use crate::message::Part;
use crate::span::Span;
use antt_matches::judge::{Differs, NotBefore, TypeOrValue};
use antt_matches::sem::{
    Asked, Client, ClosedBy, Derived, FaceKind, Premise, Rule, SegEntry, Segment, Side, Typed,
};
use antt_matches::state::{CubeOrigin, Equation, Label, Parts, Slot, TargetPlace, TargetStep};
use antt_matches::text::{FieldLabel, Form, FunctionId, Labels, PatPlace, PatStep, PatVar};
use antt_matches::why::{
    Across, Arose, Bar, Barred, CallAt, ClauseAt, Column, Descent, EntryKind, FaceAt, Failed,
    Fault, HeadKind, Hypothesis, HypothesisOf, Invariant, MutualWhy, Near, NoArgument, Passed,
    PassedWhy, Pulls, ReachStart, Stuck, StuckAt, Undesigned, ValueKind, Why, WhyEntry,
};
use antt_terms::syntax::{ConRef, Name, SortRef};
use std::rc::Rc;
mod ends;
mod equations;
mod names;
mod noted;
mod reads;
mod recursion;
mod skeleton;
mod small;
mod tree;
use noted::{code_and_kind, the_place_that_the_span_says};
use reads::Reads;
use small::{asked, bar, client, closed_by, descent, form, head_kind, invariant, near, value_kind};

type K = Kernel;

/// What every refusal has, whichever finding it is: where it is told, and what was noted of it before anything was read back.
struct Told {
    at: Span,
    /// the arena that the span is of
    tree: u32,
    code: &'static str,
    kind: EK,
}

impl Told {
    /// The error of a finding.
    fn error(&self, finding: matter::Matter) -> ElabError {
        debug_assert!(
            (finding.code(), finding.kind()) == (self.code, self.kind.clone()),
            "what was noted of a refusal is not what its finding says"
        );
        ElabError::of(self.at, finding).came_out_of(self.tree)
    }
}

/// What a section's file is handed beside the variant: the reader, every finding's first field, and [`Told`].
struct Teller<'j, 'e, 'a, 'g, 'v> {
    r: Reads<'j, 'e, 'a, 'g, 'v>,
    of: Box<m::Of>,
    told: Told,
}

/// The clauses that a message names by their numbers, other than the one that the error is at: the report's `related`.
fn the_clauses(clauses: &[ClauseAt<K>], at: Span) -> Vec<Related> {
    clauses
        .iter()
        // (an error that stands at a pattern or a body stands IN its clause)
        .filter(|c| !(c.at.start <= at.start && at.end <= c.at.end))
        .map(|c| Related::Clause { at: c.at })
        .collect()
}

/// What reads a refusal's data back. `here`: the context in which the refusal was made; `live`, `places`: what the crate told of its state (`Failed::among`, `Failed::placed`); `at`: its span.
/// `its_own_names`: whether only the clause in which `at` lies gives names. `defined`: for a slot that an equation has decided, whether the name that the text writes there stands for that value in what is shown.
fn reader<'j, 'e, 'a, 'g, 'v>(
    judge: &'j mut Judge<'e, 'a, 'g, 'v>,
    here: Cx,
    live: Option<Vec<MVar>>,
    mut places: Vec<(MVar, PatPlace<K>)>,
    hypotheses: &[Hypothesis<K>],
    equations: &[(MVar, Val)],
    label: &Label<K>,
    at: Span,
    its_own_names: bool,
    defined: &dyn Fn(Slot) -> bool,
) -> Reads<'j, 'e, 'a, 'g, 'v> {
    // (what the label holds stands at a place too, be it an old binder or a refusal that tells of no places)
    for (x, place) in names::places_of(label) {
        if !places.iter().any(|(y, _)| *y == x) {
            places.push((x, place));
        }
    }
    // The judge's context only grows: a binder that has left Δ still stands in it, and so does the old binder of an entry that was bound again, under the same name. They are hidden
    // while the refusal is printed, so that names are given out to Γ ; Δ first, and the author's `z` is not shown as `z'`.
    let here = match live {
        Some(live) => {
            let dead = (judge.of.gamma.0..here.lvl().0)
                .map(Lvl)
                .filter(|l| !live.contains(&MVar(*l)))
                .filter(|l| !judge.el.amb.opaque_fns.iter().any(|f| f.1 == *l));
            here.displaying(dead, [], [])
        }
        None => here,
    };
    // (A hypothesis, and the record of them that a recursion more than one constructor deep goes by, is marked as what no pattern names: then a refusal that shows one does not say "is not in scope here …
    // name it there first", which cannot be followed (`Elab::not_in_scope`). Whoever shows one says what it is.)
    let in_the_context = |x: &&Hypothesis<K>| x.0.0.0 < here.lvl().0;
    let here = here.displaying(
        [],
        [],
        hypotheses.iter().filter(in_the_context).map(|x| x.0.0),
    );
    // (so too the proof of an index equation, which no text names either)
    let proofs = (equations.iter().map(|(q, _)| q.0)).filter(|q| q.0 < here.lvl().0);
    let here = here.displaying([], [], proofs.collect::<Vec<Lvl>>());
    let member = judge.member_at(at);
    let names::Named {
        here,
        stands,
        bound_again,
        tuples,
        matched,
        opened,
        mut decided,
    } = judge.as_the_text_names_them(here, &places, member, label, at, its_own_names);
    // (of a field's hypothesis: what stands at the field's place now, by the label, which is settled where the refusal is made, or by the field's newest binder)
    let now_at = |slot: Slot| {
        let row = label.row(slot);
        let again = (bound_again.iter()).find(|(old, _)| Some(*old) == row.own);
        let newest = |(_, new): &(MVar, MVar)| here.k.value(judge.st, here.lvl().0 - 1 - new.0.0);
        again.map_or(row.held.as_held().0, newest)
    };
    let hypotheses = (hypotheses.iter())
        .map(|(x, of)| {
            let of = match of {
                HypothesisOf::Field(place) => Some(
                    (place.as_ref())
                        .and_then(|place| names::slot_at(label, place))
                        .map(now_at),
                ),
                HypothesisOf::Below => None,
            };
            (*x, of)
        })
        .collect();
    let here = judge.with_what_was_opened(here, label, &opened);
    decided.retain(|(_, slot)| defined(*slot));
    let here = judge.with_what_was_decided(here, label, &decided);
    let opened_arguments = (opened.iter())
        .filter(|(_, _, steps)| *steps == 0)
        .map(|(whole, place, _)| {
            let name = judge.el.terms().name_str(whole.name);
            let argument = place.column as u32 + 1;
            (argument, judge.el.named_bare(&name, None), whole.bound)
        })
        .collect();
    Reads {
        judge,
        here,
        stands,
        bound_again,
        tuples,
        matched,
        member,
        not_exact_at: None,
        opened_arguments,
        hypotheses,
        equations: equations.to_vec(),
        unnamed: Default::default(),
    }
}

/// A missing case, as the second run of a refused declaration comes to it. It is read back at once, while its binders stand, into the clause that is to be written for it, and
/// kept for the refusal ([`tree`]). With it goes the first variable that was found empty since the last one, and which is no private field.
pub(super) fn a_missing_case<'g, 'v>(
    judge: &mut Judge<'_, '_, 'g, 'v>,
    failed: Failed<Kernel, Cx>,
) {
    let live: Option<Vec<MVar>> = failed.live().map(<[MVar]>::to_vec);
    let places = failed.places().to_vec();
    let (_, label, at, here) = failed.into_parts();
    let empty = std::mem::take(&mut judge.empty);
    let none = |_| false;
    let mut r = reader(
        judge,
        here,
        live,
        places,
        &[],
        &[],
        &label,
        at,
        false,
        &none,
    );
    let empty = (empty.into_iter()).find(|y| !r.is_a_private_field(&label, *y));
    let split = r.judge.split_with_no_case(r.member, &label, at);
    let (mut nth, mut of) = (0, 1);
    while nth < of {
        let (case, slots) =
            r.skeleton_naming(&label, (true, true), empty, Some((nth, &mut of, split)));
        let case = r.with_its_constructor(case);
        let before = case.places.len() - slots.len();
        let split = split.and_then(|it| slots.iter().position(|slot| *slot == Some(it)));
        let split = split.map(|at| (before + at) as u32);
        let empty = empty.and_then(|y| r.variable(y));
        r.judge.missing.push(m::Missing { case, empty, split });
        nth += 1;
    }
}

/// The one function from a `Failed` to an `ElabError` (18.2). It takes the judge, and not the elaborator, which the judge holds on loan.
pub(super) fn owned<'g, 'v>(
    judge: &mut Judge<'_, '_, 'g, 'v>,
    failed: Failed<Kernel, Cx>,
) -> ElabError {
    let live: Option<Vec<MVar>> = failed.live().map(<[MVar]>::to_vec);
    let places = failed.places().to_vec();
    let hypotheses = failed.hypotheses().to_vec();
    let equations = failed.equations().to_vec();
    let (why, label, at, here) = failed.into_parts();
    debug_assert!(
        the_place_that_the_span_says(&why).is_none_or(|place| place == at),
        "a refusal ({}) holds another place than it stands at: its finding has no field for that place",
        why.name(),
    );
    // A face that is not met is told by the crate at the first clause of the path constructor's case, whole. Where ONE clause makes the case that the label says, the refusal stands at that clause's body:
    // beneath a later argument's match it can be another clause than the first.
    let told_at = at;
    let at = match (&why, label.form) {
        (Why::FaceNotMet { at: face, .. }, Form::Clauses | Form::LocalElim) => {
            let of_the_cube = match face.cube {
                CubeOrigin::Constructor(c) => Some(c),
                _ => None,
            };
            (judge.body_of_the_case(judge.member_at(at), &label, of_the_cube)).unwrap_or(at)
        }
        // An index equation that cannot be solved is told by the crate at the split: the pattern that the first clause alive there writes, whatever case the equation arose in. It stands at the
        // pattern of the case's OWN constructor, in the first clause, or case of an `elim`, that writes it.
        (Why::Stuck(stuck), Form::Clauses | Form::LocalElim) => (stuck.constructor)
            .and_then(|c| judge.pattern_of_the_case(judge.member_at(at), &label, c, stuck.split))
            .unwrap_or(at),
        (Why::NotData { .. }, Form::Clauses) => judge.elim_of_no_case(at).unwrap_or(at),
        _ => at,
    };
