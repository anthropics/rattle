// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lexer's makers of data for its findings (`crate::matter::parse`).

use super::SyntaxImport;
use crate::matter::{EndingToken, ImportedSyntax, NotYet, Outstanding};

/// An imported syntax, as a datum. (Known as `crate::token::imported`: `plugin.rs` and the formatter find something of one too.)
pub(crate) fn imported(import: &SyntaxImport) -> Box<ImportedSyntax> {
    Box::new(ImportedSyntax::of(import))
}

/// The token at which a stretch of antt text is to end, as a datum.
pub(super) fn ending(until: &str) -> EndingToken {
    EndingToken::of(until)
