







            kind: SyntaxErrorKind::Parse,
            kind: SyntaxErrorKind::ResourceLimit,
            message: crate::message::Message::of(finding),
            message: message.into(),
            span,
            span,
            stack_mib: (stack_bytes >> 20) as u64,
            SyntaxErrorKind::Layout => "Layout",
            SyntaxErrorKind::Parse => "Parse",
            SyntaxErrorKind::ResourceLimit => "ResourceLimit",
        format!("{l}:{c}: {}: {}", self.kind.name(), self.message)
        let (l, c) = LineMap::new(src).line_col(src, self.span.start);
        let finding = crate::matter::resource_limit::Finding::TextNestsTooDeepToRead {
        match self {
        SyntaxError {
        SyntaxError {
        }
        }
        }
        };
    #[cold]
    #[inline(never)]
    /// `line:col: Kind: message`, positions 1-based.
    /// A lexical or grammatical error.
    /// An offside-rule error (spec §2.2).
    /// descent, probed against the session's stack budget (`antt_terms::stack`) — the refusal the
    /// indent a line by more than [`crate::fmt::MAX_INDENT`] columns.
    /// kernel gives a too-deep value, one stage earlier, under the same name. Or the formatter would
    /// The name fixtures and the report use.
    /// The refusal of text nested deeper than a `stack_bytes` stack can read, at `span`. (Out of line: its callers recurse as deep as the text nests.)
    /// The text is nested deeper than the reading thread's stack can follow: the parser's own
    Layout,
    Parse,
    pub fn name(self) -> &'static str {
    pub fn parse(span: Span, message: impl Into<crate::message::Message>) -> SyntaxError {
    pub fn render(&self, src: &str) -> String {
    pub fn too_deep(span: Span, stack_bytes: usize) -> SyntaxError {
    pub kind: SyntaxErrorKind,
    pub message: crate::message::Message,
    pub span: Span,
    ResourceLimit,
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Layout`, and a lexical error is a `Parse` error.
//! Errors of the syntactic phases (lexing, layout, parsing). Scope and elaboration errors are
//! their own types in later phases; the report (spec §7.2) names these two kinds `Parse` and
impl SyntaxError {
impl SyntaxErrorKind {
pub enum SyntaxErrorKind {
pub struct SyntaxError {
use crate::span::{LineMap, Span};
}
}
}
}
