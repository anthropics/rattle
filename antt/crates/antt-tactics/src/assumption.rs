// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `assumption` (s4 §4.13): the goal by its parts, from the listed terms, the hypotheses and their fields, by conversion. No lemma is applied.

use crate::added::*;
use crate::fields::{self, Cut, Fields, Structures};
use crate::no::{Class, Part};
use crate::search::fit::Rule;
use crate::search::seeker::Seeker;
use crate::search::{List, determined};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Map, Node, RecId, Tm, Val};

/// How many of the parts that have no proof a refusal shows, and the steps of the look for those after the first.
const SHOWN: (usize, u64) = (12, 1_000_000);

/// What one try puts at hand. A goal that needs less does not pay for more.
#[derive(Clone, Copy, PartialEq)]
enum Takes {
    Nothing,
    NoField,
    /// the fields within the walk's counts
    Near,
    All,
    /// also those of records above Type 0 that are no structures
    Large,
}

/// A part that has no proof; how many binders of the goal's it begins with; the outermost declared record around it, with how many of those lie inside that.
type Left = (Tm, u32, Option<(u32, Tm)>);

struct Try {
    takes: Takes,
    at_hand: Vec<(Val, Val)>,
    /// a walk over fields has met its counts
    cut: bool,
    /// a walk has met a field that may be no structure
    large: bool,
    known: Structures,
    /// the records that were built, by goal and context
    proved: Map<(Val, Val), Val>,
    /// past how many more parts with no proof the try goes on
    goes_on: Option<usize>,
    /// a longer look has more to tell
    more: bool,
    /// this is the longer look
    last: bool,
    /// the first part with no proof, if it is a declared record
    record: Option<RecId>,
}

impl Try {
    fn lay_out(&mut self, seeker: &mut Seeker, roots: &[(Val, Val)]) -> Fields {
        let walked = if matches!(self.takes, Takes::Nothing | Takes::NoField) {
            &[]
        } else {
            roots
        };
        let found = fields::once(
            seeker.tc,
            seeker.cx.depth,
            (walked, self.takes == Takes::Near),
            (self.takes == Takes::Large, &mut self.known),
        );
        self.cut |= found.missed.cut != Cut::No;
        self.large |= found.may_be_no_structure;
        self.at_hand
            .extend(roots.iter().filter(|_| self.takes != Takes::Nothing));
        self.at_hand
            .extend(found.fields.iter().map(|it| (it.value, it.ty)));
        found
    }

    /// A proof; or the parts that have none, as types of the context in hand. `whole`: it is the call's goal, beneath its binders.
    fn prove(
        &mut self,
        seeker: &mut Seeker,
        goal: Val,
        whole: bool,
    ) -> Res<Result<Val, Vec<Left>>> {
        let cx = seeker.cx;
        seeker.tc.m.deeper();
        if let Some(path) = seeker.tc.refl(cx, goal) {
            return Ok(Ok(seeker.tc.m.eval_in(cx.env, path)));
        }
        if let Some(it) = self
            .at_hand
            .iter()
            .find(|it| seeker.tc.one_former(goal, it.1) && seeker.converts(goal, it.1))
        {
            return Ok(Ok(it.0));
        }
        // a constant with levels, at the goal's
        for n in (0..seeker.rules.has.facts.len()).filter(|_| self.takes != Takes::Nothing) {
            if let Some(proof) = (seeker.fits(&Rule::Fact(n), goal)).and_then(|it| seeker.made(it))
            {
                return Ok(Ok(proof.val));
            }
        }
        let written = |seeker: &mut Seeker, ty| seeker.tc.m.quote(cx, ty);
        if let Some((dom, pi)) = seeker.tc.term_pi(goal) {
            let (had, mut left) = (self.at_hand.len(), Vec::new());
            let entered = seeker.enters(pi, |seeker, inner| {
                let bound = seeker.hypotheses.last().map(|it| (it.var, it.ty));
                self.lay_out(seeker, bound.as_slice());
                Ok(self
                    .prove(seeker, inner, whole)?
                    .map_err(|parts| left = parts)
                    .ok())
            })?;
            self.at_hand.truncate(had);
            if let Some(proof) = entered {
                return Ok(Ok(proof));
            }
            let (dom, name) = (
                written(seeker, dom),
                seeker.tc.m.terms.binder(seeker.tc.m.text_in(pi)),
            );
            let under = |it: Left| (seeker.tc.m.out().pi(name, dom, it.0), it.1 + 1, it.2);
            return Ok(Err(left.into_iter().map(under).collect()));
        }
        let head = seeker.tc.m.force(goal);
        let declared = fields::declared_record(seeker.tc.m, head);
        if let Some(&proof) = self.proved.get(&(head, cx.env.list)) {
            return Ok(Ok(proof));
        }
        let by_fields = seeker
            .tc
            .m
            .record_fields(head)
            .filter(|_| seeker.tc.goes_by_fields(cx, head));
        let Some((at, types, labels)) = by_fields else {
            self.record = self
                .record
                .or(declared.filter(|_| self.goes_on.is_some() && !self.last));
            self.goes_on = self.goes_on.and_then(|it| it.checked_sub(1));
            return Ok(Err(vec![(written(seeker, goal), 0, None)]));
        };
        let (mut parts, mut left) = (Vec::new(), Vec::new());
        for (here, &part) in types.iter().enumerate() {
            let part = seeker.tc.m.eval_with(at, &parts, part);
            parts.push(match self.prove(seeker, part, false)? {
                Ok(proof) => proof,
                Err(more) => {
                    left.extend(more);
                    self.more |= here + 1 < types.len();
                    if self.goes_on.is_none()
                        || types[here + 1..]
                            .iter()
                            .zip(0..)
                            .any(|(&ty, x)| seeker.tc.m.terms.mentions(ty, x, x + 1))
                    {
                        break;
                    }
                    Val::DEAD
                }
            });
        }
        if !left.is_empty() && !whole && declared.is_some() {
