






            let t = self.m.quote(cx, ty);
            return v;
            self.sort(cx, t).is_ok()
        &mut self,
        (self.written_in(cx, v, &over.terms, terms, levels)).unwrap_or(v)
        _ = self.m.first_open(v)?;
        cx: Cx,
        if !v.meta() || terms.is_empty() && levels.is_empty() {
        let by = super::without_lets(self, cx);
        let read = self.m.read_at(&by, v, Val::NONE, cx.depth);
        let t = self.without_lets(cx, v);
        levels: &[(u32, Level)],
        over: &Pattern,
        pattern.levels.is_empty() || {
        read.unwrap_or_else(|_| self.m.quote(cx, v))
        self.first_open(cx, v).is_some()
        self.m.first_in_term(t)
        terms: &[(Key, Val)],
        v: Val,
        }
        }
    ) -> Val {
    /// `v` as a term of `cx` with the `let`s of `cx` written out; where that has no reading, the plain quotation.
    /// `v` with what has been noted so far for the unknowns of `over` put in their places by `Tc::written_in`, which solves no blank.
    /// A value that holds none is not written.
    /// An unsolved blank, or as `Err` an unsolved level, that `v` still names once it is written by [`Tc::without_lets`].
    /// If nothing can be put in, or that fails, `v` stays.
    /// Whether [`Tc::first_open`] finds one.
    /// Whether an unknown's type `ty` is still a type after `noted_in`. It is checked only if the pattern has level unknowns, which alone can break it.
    pub fn first_open(&mut self, cx: Cx, v: Val) -> Option<Opening> {
    pub fn is_a_sort(&mut self, cx: Cx, ty: Val, pattern: &Pattern) -> bool {
    pub fn is_open(&mut self, cx: Cx, v: Val) -> bool {
    pub fn noted_in(
    pub fn without_lets(&mut self, cx: Cx, v: Val) -> Tm {
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The unsolved blanks and levels of a value, and a value with a pattern's unknowns put in.
impl Tc<'_, '_> {
use antt_values::{Cx, Level, Opening, Tm, Val};
use crate::matcher::Key;
use crate::motive::Pattern;
use crate::Tc;
}
