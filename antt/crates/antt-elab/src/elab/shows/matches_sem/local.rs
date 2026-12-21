// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cases of a local `elim`, as text.

use crate::ast::{self, TmRef};
use crate::elab::shows::Elab;
use crate::span::Span;

/// What the numbers in a local form's text stand for.
pub(super) struct Cases {
    /// for each case, by its `ClauseId`: its body, and its span
    bodies: Vec<(TmRef, Span)>,
    /// for each case: `c p̄`, as one constructor's pattern. For a refusal's words and place alone ([`Cases::written`]).
    patterns: Vec<ast::Pat>,
    /// Whether a motive is written: then each case is a match of its own, whose columns are the constructor's fields and dimensions (12.1). For the same.
    pub(super) with_a_motive: bool,
}

