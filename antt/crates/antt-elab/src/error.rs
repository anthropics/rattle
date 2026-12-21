// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Errors of the syntactic phases (lexing, layout, parsing). Scope and elaboration errors are
//! their own types in later phases; the report (spec §7.2) names these two kinds `Parse` and
//! `Layout`, and a lexical error is a `Parse` error.

use crate::span::{LineMap, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SyntaxErrorKind {
    /// A lexical or grammatical error.
    Parse,
    /// An offside-rule error (spec §2.2).
    Layout,
    /// The text is nested deeper than the reading thread's stack can follow: the parser's own
    /// descent, probed against the session's stack budget (`antt_terms::stack`) — the refusal the
    /// kernel gives a too-deep value, one stage earlier, under the same name. Or the formatter would
    /// indent a line by more than [`crate::fmt::MAX_INDENT`] columns.
    ResourceLimit,
}

impl SyntaxErrorKind {
    /// The name fixtures and the report use.
    pub fn name(self) -> &'static str {
        match self {
            SyntaxErrorKind::Parse => "Parse",
            SyntaxErrorKind::Layout => "Layout",
            SyntaxErrorKind::ResourceLimit => "ResourceLimit",
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SyntaxError {
