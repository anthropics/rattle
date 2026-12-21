// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ↔ steps of `simp` (s4 §4.13), and what counts as `A ↔ B`.

mod carry;
mod congruence;
mod round;

pub use congruence::Congruence;
pub use round::{applied, round};

use crate::tc::Tc;
use antt_values::{Cx, Entry, Kind, Node, Scope, Tm, Val, View};

/// The form of a type's conclusion, once every term argument is supplied.
#[derive(Clone, Copy, PartialEq)]
pub enum End {
    /// over one dimension
    Path,
    Iff,
    Neither,
}

impl End {
    /// Of a type that takes no more arguments. Unless `reads_iff`, `A ↔ B` is not looked for.
    pub fn of(tc: &mut Tc, cx: Cx, end: Val, reads_iff: bool) -> End {
        let head = tc.m.force(end);
        match tc.m.view(head) {
            View::Ext(1, ..) => End::Path,
            View::RecTy(..) if reads_iff && tc.converse(cx, head).is_some() => End::Iff,
            _ => End::Neither,
        }
    }
}

pub trait Converses {
    fn ends_in(&mut self, cx: Cx, ty: Val) -> End;
    /// `A` and `B`, if the type is `A ↔ B`: a pair whose fields are written as function types, name nothing that they bind, and are
    /// converse up to conversion.
    fn converse(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val)>;
}

impl Converses for Tc<'_, '_> {
    fn ends_in(&mut self, cx: Cx, ty: Val) -> End {
        let (cx, end) = self.under_its_arguments(cx, ty, &[]);
        End::of(self, cx, end, true)
    }

    fn converse(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val)> {
        let head = self.m.force(ty);
        let View::RecTy(labels, &[there, back]) = self.m.view(head) else {
            return None;
        };
        (labels == self.m.out().positions(2) && !self.m.terms.mentions(back, 0, 1)).then_some(())?;
