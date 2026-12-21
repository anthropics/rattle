















                            | Wanted::ALambdaBinder
                            | Wanted::ALambdaBinderOrTheDot
                            | Wanted::APath
                            | Wanted::BinderOfAField
                            | Wanted::BoundDimension
                            | Wanted::DimensionBinderOfALine
                            | Wanted::DimensionBinderOfATube
                            | Wanted::NameAfterLetInstance
                            | Wanted::NameInInstanceBrackets
                            | Wanted::NameOfAChildModule
                            | Wanted::NameOfADataType
                            | Wanted::NameOfAnImplicit
                            | Wanted::NameOfAnImplicitArgument
                            | Wanted::NameOfARecord
                            | Wanted::NameOfASet
                            | Wanted::NamesOfAnImplicitBinder
                            | Wanted::NamesOfTheDefinitionsToUnfold
                            | Wanted::NameToBind
                            | Wanted::NameToBringItInAs
                            | Wanted::NameToOpenItAs
                            | Wanted::WhatALetBinds,
                        ..
                        expected: Wanted::AConstructorName
                    | Finding::AtomicExpressionWantedHere
                    | Finding::CannotContinue { .. }
                    | Finding::EqualsWantedInACofibration
                    | Finding::ExpectedAndFound {
                    | Finding::GroupClosedByAnotherCloser { .. }
                    | Finding::GroupNotClosed { .. }
                    | Finding::UnfoldingTakesOnlyNames { .. }
                    }
                ..
                .all(|t| matches!(t.kind, TokKind::VClose | TokKind::Eof))
                .iter()
                expected: Wanted::AnExpression,
                Finding::ExpectedAndFound { .. }
                Finding::SignatureOfNoPlainName { .. }
             cases need spaces inside, `[ a, b ]`)",
             of lists, systems and `elim` cases need spaces inside, `[ a, b ]`; a tactic's list stands in parentheses)",
            " (note: `{}` was read as one name — `[` and `]` are name characters; the brackets \
            " (note: `{}` was read as one name — the brackets of lists, systems and `elim` \
            " (note: the `;` at ",
            " is the record's: the `do` block of the field before it has ended, and what follows the `;` is read as a field; to go on with a block after a `;` there, put the block in parentheses: `f = (do a; b);`)"
            && self.toks.toks[i..]
            )
            )
            *at,
            finding,
            finding,
            finding,
            kind: SyntaxErrorKind::Layout,
            kind: SyntaxErrorKind::Parse,
            message: Message::of(finding()),
            message: Message::of(finding),
            noting(&mut message, note);
            return Token::EndOfFile;
            return Token::EndOfTheTerm;
            Some(
            Some(
            Some(Finding::ExpectedAndFound {
            span,
            span,
            text(name)
            text(name)
            })
        &self,
        &self,
        )
        )
        ),
        ),
        ),
        .into(),
        .into(),
        // (of a term read by itself, [`super::parse_term`]: the text goes on after it)
        // the run of block closes before end of file reads best as "end of file"
        ],
        _ => None,
        Asked::AName => matches!(
        Asked::AnExpression => matches!(
        Asked::SomethingElse => matches!(
        context: std::ops::Range<usize>,
        finding: impl FnOnce(&Self) -> Finding,
        finding: impl FnOnce(&Self) -> Finding,
        finding: impl FnOnce() -> crate::matter::layout::Finding,
        i: usize,
        i: usize,
        if let Some(note) = note {
        if self.kind(i) == TokKind::Eof && (self.toks.toks[i].span.end as usize) < self.src.len() {
        if self.kind(i) == TokKind::VClose
        let mut message = Message::of(finding(self));
        note: Option<Note>,
        Note::IfMeantAsAName { word } => format!(" (note: {})", word.if_meant_as_a_name()).into(),
        Note::PartIsNoName { at, name } => crate::token::bad_part_note_of(*at, &text(name)),
        Note::ReadAsOneName { name } => format!(
        Note::ReadAsOneNameInShort { name } => format!(
        Note::SemicolonEndedADoBlock { at } => crate::m![
        Note::SlipOfForm { slip } => way(Some(crate::habits::of_a_slip(*slip))),
        Note::StraySign { sign } => way(crate::habits::way_of_a_stray(&text(sign))),
        Note::WrittenSoElsewhere { written } => way(crate::habits::way(&text(written))),
        Quoted::of_the_source(Some(self.text(i).into()))
        self.err(i, message)
        self.err_in(i, context, Message::of(finding(self)))
        self.finds_in(i, 0..0, finding)
        Some(crate::matter::Matter::Parse(finding)) => Some(&**finding),
        span: Span,
        SyntaxError {
        SyntaxError {
        SyntaxError::of(span, finding())
        token_of(self.kind(i), self.text(i))
        TokKind::Comma => Token::Comma,
        TokKind::Dot => Token::Dot,
        TokKind::Eof => Token::EndOfFile,
        TokKind::Hole | TokKind::NamedHole => Token::Hole { text: text() },
        TokKind::HoleClose => Token::HoleClose,
        TokKind::HoleOpen => Token::HoleOpen,
        TokKind::LBrace => Token::LeftBrace,
        TokKind::LInstance => Token::LeftInstanceBracket,
        TokKind::LParen => Token::LeftParenthesis,
        TokKind::Name => Token::Name { text: text() },
        TokKind::Numeral(_) | TokKind::BigNumeral => Token::Numeral { text: text() },
        TokKind::ProjName | TokKind::ProjNum(_) => Token::Projection { text: text() },
        TokKind::QName => Token::QualifiedName { text: text() },
        TokKind::RBrace => Token::RightBrace,
        TokKind::RInstance => Token::RightInstanceBracket,
        TokKind::RParen => Token::RightParenthesis,
        TokKind::Rw(word) => Token::Word { word },
        TokKind::Semi => Token::Semicolon,
        TokKind::SyntaxBody => Token::SyntaxBody,
        TokKind::SyntaxOpen | TokKind::SyntaxClose => Token::SyntaxDelimiter { text: text() },
        TokKind::Text => Token::QuotedText { text: text() },
        TokKind::VClose => Token::BlockEnd,
        TokKind::VOpen => Token::BlockStart,
        TokKind::VSep => Token::NewDeclaration,
        {
        |message| message.append(words),
        || Some(crate::matter::Added::NotedByTheParser { note }),
        }
        }
        }
        }
        }
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> SyntaxError {
    ) -> SyntaxError {
    ) -> SyntaxError {
    );
    /// [`Self::err`] of the finding that `finding` makes, at token `i`. It is handed the parser, so that a plain place's closure captures nothing; and the finding is made in here, out of line:
    /// [`Self::finds`] by [`Self::err_in`]: `context` is further tokens to look at for a note.
    /// [`Self::finds`], with `note`, if there is one, after the finding's words and before whatever [`Self::err_in`] notes.
    /// a name was wanted, or a path or a binder that a name could be
    /// an expression was wanted, and something else stands there
    /// syntaxes nest, and a finding made in one of them would lie in its frame.
    /// The error of `finding`, found at `span`: its words are the finding's. It takes the home's own type, so that the error's kind and the finding's agree whoever calls.
    /// The error of the finding that the closure makes, at `span` ([`SyntaxError::of`]). The finding is made in here, out of line: the lexer's functions call one another as deep as plug-ins'
    /// the finding is that one thing was wanted where another stands, or that what stands there cannot go on with a block's item
    /// The layout pass's error of the finding that the closure makes, at `span`. (Out of line, as [`SyntaxError::finds`] is.)
    /// the parser's functions recurse as deep as the text nests, and a finding made in one of them would lie in its frame.
    /// The text of token `i`.
    /// Token `i`, as a sentence names it.
    AName,
    AnExpression,
    let finding = match message.matter() {
    let text = |quoted: &Quoted| quoted.text().unwrap_or("…").to_string();
    let text = || Quoted::of_the_source(Some(text.into()));
    let way = |way: Option<&str>| format!(" (note: {})", way.expect("the table has it")).into();
    let words = note_in_words(&note);
    match asked {
    match kind {
    match note {
    message.adding(
    pub fn of(span: Span, finding: Finding) -> SyntaxError {
    pub(crate) fn finds(span: Span, finding: impl FnOnce() -> Finding) -> SyntaxError {
    pub(crate) fn of_the_layout_pass(
    pub(super) fn finds(&self, i: usize, finding: impl FnOnce(&Self) -> Finding) -> SyntaxError {
    pub(super) fn finds_in(
    pub(super) fn finds_noting(
    pub(super) fn quoted(&self, i: usize) -> Quoted {
    pub(super) fn token(&self, i: usize) -> Token {
    Quoted::of_the_source(Some(text.into()))
    SomethingElse,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the parser finds, as data: how a syntax error is made of a finding, and the data that such a finding holds of the text.
/// A note's words, of its fields alone: what [`noting`] appends, and what the audit's replay appends again.
/// A piece of the author's text, for a note.
/// A token of kind `kind` whose text is `text`, as data. ([`Token`]'s wording names it as a sentence does: "numeral `12`", "the end of a block (a line indented less)".)
/// Puts `note` after `message`, and notes it as data ([`crate::matter::Added::NotedByTheParser`]).
/// The answer, by the message's matter.
/// What [`Parser::err_in`] asks of the message that it is handed, to choose its notes: whether this was wanted.
impl Parser<'_> {
impl SyntaxError {
impl SyntaxError {
impl SyntaxError {
pub(crate) fn note_in_words(note: &Note) -> Parts {
pub(crate) fn noting(message: &mut Message, note: Note) {
pub(crate) fn quoted(text: &str) -> Quoted {
pub(crate) fn token_of(kind: TokKind, text: &str) -> Token {
pub(super) enum Asked {
pub(super) fn asks(message: &Message, asked: Asked) -> bool {
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::matter::parse::{Finding, Note, Token, Wanted};
use crate::matter::Quoted;
use crate::message::{Message, Parts};
use crate::span::Span;
use crate::token::TokKind;
use super::Parser;
}
}
}
}
}
}
}
}
}
}
