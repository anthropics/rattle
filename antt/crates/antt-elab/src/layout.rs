// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The offside rule (spec §2.2), as a token-stream transformer: after it the grammar is
//! context-free. Layout keywords are `where`, `mutual` and `do`; the file body is an implicit block
//! opened at its first token's column.
//!
//! With a stack of open block columns: (1) after a layout keyword the next token `t` opens a
//! block at `col(t)` if it is on the keyword's line, or on a later line strictly right of the
//! innermost open column; otherwise the block is empty (`⟨ ⟩`). (2) At the first token of every
//! later physical line, outside brackets: right of the innermost column is a continuation;
//! at it, a new item (`;;`); left of it closes blocks (`⟩`) until some open column is reached
//! exactly — landing strictly between two open columns is an error. (3) End of file closes
//! every block. (4) While a bracket (`( [ { {!`) is open no virtual token is emitted; such a
//! line must be indented past the innermost block column, except that a line whose first
//! token closes the innermost open bracket may stand exactly at that column (so a multi-line
//! group's closer can return to the declaration's own indentation); anything else at or left
//! of it is an error naming the open bracket.
//!
//! (5) A `do` block stands inside an expression, so it differs in three ways. It opens inside
//! brackets too, and rules (1) and (2) then hold for it there: whichever was opened last, a block
//! or a bracket, is the one a line is held to. It also ends at what belongs to the bracket that it
//! was opened in, that bracket's closer or one of its separators, and at a line that stands at its
//! column and begins with `where`, `in`, `=` or `use`: none of them begins a statement, and they are all
//! that the grammar lets follow an expression otherwise. And the line that ends it may go on with
//! the item around it (a clause's `where`, a `let`'s `in` or `=`, an `open`'s `use`), which after a block of
//! declarations is an error. There is no `parse-error(t)` rule.
//!
//! (6) Every bracket's `,` and `|` are its separators; a `;` is a separator only in the braces of
//! `record { … }` and of `record r { … }`, where `r` is one token, or one bracket group with its projections, and no declaration's name: no other bracket takes a `;`. Every other `;` is left where it is, for the
//! parser: in a `do` block it stands between two statements, as a new line at the block's column
//! does.
//!
//! (7) Behind the closer of an imported syntax, which heads no line, a block can open at or left of one
//! around it. With no bracket between the two, a later line that stands in it, and not right of that
//! one's column, could belong to either and is an error; nor does rule (1) open a block at it.

use crate::error::SyntaxError;
use crate::matter::layout::Finding;
use crate::matter::parse::Note;
use crate::message::Place;
use crate::span::Span;
use crate::token::{
    Rw, TokKind, Token, Tokens, bad_part_near, looks_tight_bracket, may_hold_a_closer,
};

/// For each column, the last token so far that is first on its line and stands at that column.
/// Gives in one lookup what a search back through the tokens would, so a declaration of n lines
/// does not cost n² token visits.
#[derive(Default)]
pub(crate) struct LineHeads {
    last: crate::hash::Map<u32, usize>,
}

impl LineHeads {
    /// Token `index` is first on its line, at column `col`.
    pub(crate) fn record(&mut self, col: u32, index: usize) {
        self.last.insert(col, index);
    }

    /// Index of the last recorded token at column `col`; `None` if no line has started there.
    pub(crate) fn last_at(&self, col: u32) -> Option<usize> {
        self.last.get(&col).copied()
    }
}

/// An open block.
#[derive(Clone, Copy)]
struct Block {
    /// the column of its items
    col: u32,
    /// how many brackets were open where it began
    depth: usize,
    /// `do` opened it (rule (5))
    of_do: bool,
    /// of the blocks around it, with no bracket between, the column furthest right, if it was opened at or left of that (rule (7))
    left_of: Option<u32>,
}

/// Insert the virtual `⟨ ;; ⟩` tokens. The input is the lexer's output (ending in `Eof`); the
/// output has the same trivia table and the same tokens with virtual ones interleaved.
pub fn layout(src: &str, raw: Tokens) -> Result<Tokens, SyntaxError> {
    lay_out(src, raw, true)
}

/// [`layout`] for one term ([`crate::token::lex_stretch`]'s output): there is no file body, so no
/// block is open but those that the term's own `do`s open, and a line may begin at any column. A
/// term with no `do` comes back as it came, and none is refused.
pub(crate) fn layout_term(src: &str, raw: Tokens) -> Result<Tokens, SyntaxError> {
    lay_out(src, raw, false)
}

fn lay_out(src: &str, raw: Tokens, file: bool) -> Result<Tokens, SyntaxError> {
    let Tokens {
        toks,
        trivia,
        spelled_otherwise,
        syntax,
        ..
    } = raw;
    let mut pass = Pass {
        src,
        toks: &toks,
        file,
        out: Vec::with_capacity(toks.len() + toks.len() / 4),
        blocks: Vec::new(),
        brackets: Vec::new(),
        records: Vec::new(),
        began: 0,
        declared: None,
        pending: None,
        line_heads: LineHeads::default(),
        last_where: None,
    };
    for i in 0..toks.len() {
        pass.token(i)?;
    }
    Ok(Tokens {
        toks: pass.out,
        trivia,
        minted: false,
        spelled_otherwise,
        syntax,
        ..Tokens::default()
    })
}

/// The state of one run over a text's tokens. `i` is always the index in `toks` of the token in hand.
struct Pass<'a> {
    src: &'a str,
    toks: &'a [Token],
    /// the text is a file, and not one term
    file: bool,
    out: Vec<Token>,
    /// the open blocks, innermost last
    blocks: Vec<Block>,
    /// the open brackets, innermost last, as indices into `toks`
    brackets: Vec<usize>,
    /// those of them that are a record's braces
    records: Vec<usize>,
    /// where the token or the bracket group that has just ended began, projections behind it apart
    began: usize,
    /// the name behind the last `record` that began a declaration
    declared: Option<usize>,
    /// a layout keyword was just emitted: the next token decides its block
    pending: Option<usize>,
    line_heads: LineHeads,
    /// the last `where` token so far, at any bracket depth
    last_where: Option<usize>,
}

impl Pass<'_> {
    fn token(&mut self, i: usize) -> Result<(), SyntaxError> {
        let t = self.toks[i];
        // (the closer of an imported syntax heads no line: it ends a raw body, whose lines stand
        // where they like)
        let first_on_line =
            i == 0 || (t.line > self.toks[i - 1].line && t.kind != TokKind::SyntaxClose);
        if i == 0 && self.file {
            self.open(i, false, None);
        }
        let starts_block = (self.pending.take()).is_some_and(|kw| self.after_a_keyword(kw, i));
        if t.kind == TokKind::Eof {
            // rule (3). Unclosed brackets are the parser's to report, with the opener's span.
            while !self.blocks.is_empty() {
                self.close(i);
            }
            self.out.push(t);
            return Ok(());
        }
        self.at_a_brackets_own_token(i);
        if first_on_line && !starts_block && i > 0 {
            self.at_a_lines_head(i)?;
        }
        if first_on_line {
            self.line_heads.record(t.col, i);
        }
        self.emit(i);
        self.note_brackets(i);
        Ok(())
    }

    fn virtual_token(&mut self, kind: TokKind, i: usize) {
        let at = &self.toks[i];
        self.out.push(Token {
            kind,
            span: Span::at(at.span.start as usize),
            line: at.line,
            col: at.col,
            leading: (at.leading.0, at.leading.0),
            trailing: (at.leading.0, at.leading.0),
        });
    }

    fn open(&mut self, i: usize, of_do: bool, left_of: Option<u32>) {
        self.blocks.push(Block {
            col: self.toks[i].col,
            depth: self.brackets.len(),
            of_do,
            left_of,
        });
        self.virtual_token(TokKind::VOpen, i);
    }

    fn close(&mut self, i: usize) {
        self.blocks.pop();
        self.virtual_token(TokKind::VClose, i);
    }

    /// The innermost block, if it was opened since the innermost open bracket.
    fn block_here(&self) -> Option<Block> {
