// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Once a clause of a function has been taken, its recursive call is the eliminator's hypothesis, and a match that is left over is a stuck eliminator. Neither has a name, and written out a
//! hypothesis can double with each constructor. So a reading that leaves definitions folded writes such a hypothesis as the function's call, if it is still a function, and so a stuck
//! eliminator whose cases name one.

use super::calls::{Clause, is_app};
use super::read::{At, Frame, How, Q, Reader, Spine, Unfolding, Within};
use antt_terms::syntax::{Tm, TmId};
use antt_text::readback::{ArgumentFrom, CallsTold};
use antt_values::{Binder, Kind, Node, Tag, Val, View};
use std::cell::Cell;

/// One reading with [`CallsTold`].
pub(crate) struct FiredCalls<'a> {
    told: &'a CallsTold,
    /// how many steps the reading may take from its first such call on: a call can hold what computing the cases drops, and so be far larger than they are
    room: u64,
    /// the count of steps at which that room ends; `None`: no call has been begun
    pub(super) until: Cell<Option<u64>>,
}

/// [`FiredCalls::room`] in the first round.
const ROOM_FOR_CALLS: u64 = 1024;

impl Reader<'_, '_> {
    /// `v` read with [`FiredCalls`], if `unf` leaves definitions folded; and whether a call was begun. Either tree can be exponentially larger than the other, so they take turns: the plain
    /// one gets as many steps as the other has just taken, and that gets four times the room next. A graph takes no turns.
    #[expect(
        clippy::disallowed_methods,
        reason = "a value that holds a function's eliminator has come of its body, which is listed as read"
    )]
    pub(crate) fn with_calls(&mut self, q: Q, at: &At<'_>, v: Val, unf: How<'_>) -> (TmId, bool) {
        let told = (self.g.items().carried()).filter(|_| unf.unfolding == Unfolding::Nothing);
        let Some(told) = told.and_then(|it| it.downcast_ref()) else {
            return (self.quote_at_how(q, at, v, unf), false);
        };
        let mut room = unf.written.map_or(ROOM_FOR_CALLS, |_| u64::MAX);
        loop {
            let (until, began) = (Cell::default(), self.steps());
            let calls = FiredCalls { told, room, until };
            let within = Within {
                fired: Some(&calls),
                ..Within::room(u64::MAX)
            };
            let read = self.quote_at_how(
                q,
                at,
                v,
                How {
                    within: Some(&within),
                    ..unf
                },
            );
            if self.steps() > q.until || calls.until.get().is_none_or(|it| self.steps() <= it) {
                return (read, calls.until.get().is_some());
            }
            let bounded = q.within(2 * self.steps() - began);
            let read = self.quote_at_how(bounded, at, v, unf);
            if self.steps() > q.until || self.steps() <= bounded.until {
                return (read, false);
            }
            room = room.saturating_mul(4);
        }
    }

    fn is_a_constructor(&self, v: Val) -> bool {
        let v = self.as_computed(v, drop);
        matches!(v.tag(), Tag::Con | Tag::Con0) || self.is_a_literal(v)
    }

    /// The call that `v` is, if it is a hypothesis `h` at a constructor that is still a function, or `λ x̄. h ā x̄` where `ā` names none of `x̄`.
    #[inline(never)]
    pub(super) fn hypothesis_as_a_call(&mut self, q: Q, mut v: Val, unf: How<'_>) -> Option<TmId> {
        let mut given = Vec::new();
        if let View::Lam(Binder::Term, mut t) = self.m.view(v) {
            let (mut binders, at) = (1, self.m.scope_of(v));
            while let Node::Lam(Binder::Term, under) = self.m.node(t) {
                (t, binders) = (under, binders + 1);
            }
            let (f, args) = self.m.terms.app(t)?;
            let (own, bound) = args.split_at(args.len().checked_sub(binders as usize)?);
