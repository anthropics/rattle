// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the parser finds, as data: how a syntax error is made of a finding, and the data that such a finding holds of the text.

use super::Parser;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::matter::Quoted;
use crate::matter::parse::{Finding, Note, Token, Wanted};
use crate::message::{Message, Parts};
use crate::span::Span;
use crate::token::TokKind;

impl SyntaxError {
    /// The error of `finding`, found at `span`: its words are the finding's. It takes the home's own type, so that the error's kind and the finding's agree whoever calls.
    pub fn of(span: Span, finding: Finding) -> SyntaxError {
        SyntaxError {
            kind: SyntaxErrorKind::Parse,
            span,
            message: Message::of(finding),
        }
    }
}

impl SyntaxError {
    /// The error of the finding that the closure makes, at `span` ([`SyntaxError::of`]). The finding is made in here, out of line: the lexer's functions call one another as deep as plug-ins'
    /// syntaxes nest, and a finding made in one of them would lie in its frame.
    #[cold]
    #[inline(never)]
    pub(crate) fn finds(span: Span, finding: impl FnOnce() -> Finding) -> SyntaxError {
        SyntaxError::of(span, finding())
    }
}

impl SyntaxError {
    /// The layout pass's error of the finding that the closure makes, at `span`. (Out of line, as [`SyntaxError::finds`] is.)
    #[cold]
    #[inline(never)]
    pub(crate) fn of_the_layout_pass(
        span: Span,
        finding: impl FnOnce() -> crate::matter::layout::Finding,
    ) -> SyntaxError {
        SyntaxError {
            kind: SyntaxErrorKind::Layout,
            span,
            message: Message::of(finding()),
        }
    }
}

impl Parser<'_> {
    /// [`Self::err`] of the finding that `finding` makes, at token `i`. It is handed the parser, so that a plain place's closure captures nothing; and the finding is made in here, out of line:
    /// the parser's functions recurse as deep as the text nests, and a finding made in one of them would lie in its frame.
    #[cold]
    #[inline(never)]
    pub(super) fn finds(&self, i: usize, finding: impl FnOnce(&Self) -> Finding) -> SyntaxError {
        self.finds_in(i, 0..0, finding)
    }

    /// [`Self::finds`] by [`Self::err_in`]: `context` is further tokens to look at for a note.
    #[cold]
    #[inline(never)]
    pub(super) fn finds_in(
        &self,
        i: usize,
        context: std::ops::Range<usize>,
        finding: impl FnOnce(&Self) -> Finding,
    ) -> SyntaxError {
        self.err_in(i, context, Message::of(finding(self)))
    }

    /// [`Self::finds`], with `note`, if there is one, after the finding's words and before whatever [`Self::err_in`] notes.
    #[cold]
    #[inline(never)]
    pub(super) fn finds_noting(
        &self,
        i: usize,
        finding: impl FnOnce(&Self) -> Finding,
        note: Option<Note>,
    ) -> SyntaxError {
        let mut message = Message::of(finding(self));
        if let Some(note) = note {
            noting(&mut message, note);
        }
        self.err(i, message)
    }

    /// The text of token `i`.
    pub(super) fn quoted(&self, i: usize) -> Quoted {
        Quoted::of_the_source(Some(self.text(i).into()))
    }

    /// Token `i`, as a sentence names it.
    pub(super) fn token(&self, i: usize) -> Token {
        // the run of block closes before end of file reads best as "end of file"
        if self.kind(i) == TokKind::VClose
            && self.toks.toks[i..]
                .iter()
                .all(|t| matches!(t.kind, TokKind::VClose | TokKind::Eof))
        {
            return Token::EndOfFile;
        }
        // (of a term read by itself, [`super::parse_term`]: the text goes on after it)
        if self.kind(i) == TokKind::Eof && (self.toks.toks[i].span.end as usize) < self.src.len() {
            return Token::EndOfTheTerm;
        }
        token_of(self.kind(i), self.text(i))
    }
}

/// What [`Parser::err_in`] asks of the message that it is handed, to choose its notes: whether this was wanted.
#[derive(Clone, Copy)]
pub(super) enum Asked {
    /// an expression was wanted, and something else stands there
    AnExpression,
    /// the finding is that one thing was wanted where another stands, or that what stands there cannot go on with a block's item
    SomethingElse,
    /// a name was wanted, or a path or a binder that a name could be
    AName,
}

/// The answer, by the message's matter.
pub(super) fn asks(message: &Message, asked: Asked) -> bool {
    let finding = match message.matter() {
        Some(crate::matter::Matter::Parse(finding)) => Some(&**finding),
        _ => None,
    };
    match asked {
