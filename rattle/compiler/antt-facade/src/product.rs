// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The form of a term, from antt's parser alone.

use std::ops::Range;

use antt_elab::cst::Cst;
use antt_elab::cst::Decl;
use antt_elab::cst::Expr;
use antt_elab::cst::Item;
use antt_elab::cst::LamBinder;
use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::ESCAPE_OPEN;
use antt_elab::token::TokIx;
use antt_elab::token::lex;
use antt_terms::StackBudget;

use crate::stacks::on_large_stack;

const PREFIX: &str = "it =\n ";

/// antt's parser reads only files, so a term is read as a definition's body. Each line gains a space,
/// since one at column 0 would start another definition.
pub(crate) fn as_file(term: &str) -> String {
    format!("{PREFIX}{}", term.replace('\n', "\n "))
}

/// Whether a name in the term may have this in it. One with an escape isn't spelled as it is written.
pub(crate) fn may_spell(term: &str, part: &str) -> bool {
    term.contains(part) || term.contains(ESCAPE_OPEN)
}

/// Where in the term an offset in that file is.
fn in_term(file: &str, offset: u32) -> usize {
    let before = file.bytes().take(offset as usize).skip(PREFIX.len());
    before.filter(|byte| *byte != b'\n').count()
}

/// The parts of `λ variable. A × B × ..`. The body is split at each outermost `×`, whatever
/// other operators it has. A text of another form has no factors.
#[derive(Default)]
pub struct Product {
    variable: String,
    factors: Vec<Factor>,
}

struct Factor {
    /// The name that it starts with, or else empty.
    head: String,
    bytes: Range<usize>,
}

impl Product {
    pub fn new(text: &str) -> Product {
        let file = as_file(text);
        on_large_stack(move |stack| read(&file, stack).unwrap_or_default())
    }

    pub fn variable(&self) -> &str {
        &self.variable
    }

    pub fn count(&self) -> usize {
        self.factors.len()
    }

    pub fn head(&self, index: usize) -> &str {
        &self.factors[index].head
    }

    pub fn start(&self, index: usize) -> usize {
        self.factors[index].bytes.start
    }

    pub fn end(&self, index: usize) -> usize {
        self.factors[index].bytes.end
    }
}

/// Whether some λ in a term has this name at any other position among its binders. It skips tuple,
/// record and implicit binders. It reads the text as a snippet at column 0, and finds no binders if
/// that doesn't parse.
pub fn binds_elsewhere(text: &str, name: &str, position: usize) -> bool {
    // This only saves parsing. A pattern counts as `_`.
    if name != "_" && !may_spell(text, name) {
        return false;
    }

