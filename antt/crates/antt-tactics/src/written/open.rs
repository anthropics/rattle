// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unsolved blanks and levels of a value, and a value with a pattern's unknowns put in.

use crate::Tc;
use crate::matcher::Key;
use crate::motive::Pattern;
use antt_values::{Cx, Level, Opening, Tm, Val};

impl Tc<'_, '_> {
    /// Whether [`Tc::first_open`] finds one.
    pub fn is_open(&mut self, cx: Cx, v: Val) -> bool {
        self.first_open(cx, v).is_some()
    }

    /// An unsolved blank, or as `Err` an unsolved level, that `v` still names once it is written by [`Tc::without_lets`].
    /// A value that holds none is not written.
    pub fn first_open(&mut self, cx: Cx, v: Val) -> Option<Opening> {
        _ = self.m.first_open(v)?;
        let t = self.without_lets(cx, v);
        self.m.first_in_term(t)
    }

    /// `v` as a term of `cx` with the `let`s of `cx` written out; where that has no reading, the plain quotation.
    pub fn without_lets(&mut self, cx: Cx, v: Val) -> Tm {
        let by = super::without_lets(self, cx);
        let read = self.m.read_at(&by, v, Val::NONE, cx.depth);
