// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rules that a goal's own shape gives: the constructor of a record type, and the congruence of a constructor.

use super::fit::Built;
use super::proof::Head;
use super::seeker::Seeker;
use crate::fields;
use crate::tc::Tc;
use antt_values::{Cx, Node, Scope, Tm, Val, View};

/// Of a record type in head form whose fields can all be written here: its value over its fields.
pub(super) fn constructor(tc: &mut Tc, cx: Cx, head: Val) -> Option<Built> {
    has_no_private_field(tc, head).then_some(())?;
    let (at, types, labels) = tc.m.record_fields(head)?;
    let fields = Vec::from_iter((0..types.len() as u32).rev().map(|x| tc.m.out().var(x)));
    let value = tc.mk(Node::Rec(labels, &fields));
    // (nobody looks at what the telescope ends in)
    let level = tc.m.level_nat(0);
    let end = tc.mk(Node::Type(level));
    let telescope = tc.m.out().pis(types, end);
    let telescope = tc.m.eval_in(at, telescope);
    let premise = match names_no_field(tc, types) {
        true => vec![true; types.len()],
        false => tc.premises(cx, telescope, &[]),
    };
    (premise.len() == types.len()).then_some(())?;
    Some((Head::Body(value), telescope, premise.into()))
}

fn has_no_private_field(tc: &mut Tc, head: Val) -> bool {
    fields::declared_record(tc.m, head).is_none_or(|r| fields::private_field(tc, r).is_none())
}

fn names_no_field(tc: &Tc, types: &[Tm]) -> bool {
    (types.iter().zip(0..)).all(|(&ty, before)| !tc.m.terms.mentions(ty, 0, before))
}

/// All fields are premises of the constructor.
pub(super) fn goes_by_fields(tc: &mut Tc, cx: Cx, head: Val) -> bool {
    let plain = has_no_private_field(tc, head)
        && (tc.m.record_fields(head)).is_some_and(|it| names_no_field(tc, it.1));
    plain || constructor(tc, cx, head).is_some_and(|it| !it.2.contains(&false))
}

impl Seeker<'_, '_, '_> {
    /// Of a path between two applications of one constructor: the path over the paths of the arguments that differ.
    /// No later argument's type, and not the constructor's own, may depend on such an argument.
    pub(super) fn congruence(&mut self, goal: Val) -> Option<Built> {
        let (cx, tc) = (self.cx, &mut *self.tc);
        let (a, b, ty) = tc.ends(goal)?;
        let line = tc.m.force(goal);
        let View::Ext(1, family, _) = tc.m.view(line) else {
            return None;
        };
        let (under, i) = tc.m.assume(cx, Val::INTERVAL);
        let along = tc.m.eval_with(tc.m.scope_of(line), &[i], family);
        tc.m.conv_ty(under.depth as usize, along, ty)
            .then_some(())?;
        let [a, b, ty] = [a, b, ty].map(|it| tc.m.force(it));
