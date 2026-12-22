























                    at,
                    column: t.col + 1,
                    enclosing_column: c + 1,
                    header_at: Place::of(&self.toks[header]),
                    items_column: popped + 1,
                    name: crate::parse::quoted(name),
                && h + 1 != i
                && self.last_where.is_none_or(|w| w < h)
                (None, None) => Ok(()),
                (None, Some(header)) => refused(Finding::LineUnderAModuleHeaderWithNoWhere {
                (Some(popped), _) => refused(Finding::LineBetweenTwoBlocks {
                // (the header's own `_` on the next line continues it)
                // a continuation line
                bad_part_near(src, toks, i).map(|(at, name)| Note::PartIsNoName {
                before.kind,
                column: t.col + 1,
                column: t.col + 1,
                enclosing_column: around + 1,
                first_column: self.toks[0].col + 1,
                items_column: b.col + 1,
                looks_tight_bracket(w) || o.kind == TokKind::Rw(Rw::LBrack) && may_hold_a_closer(w)
                name: crate::parse::quoted(w),
                Ok(())
                popped = Some(b.col);
                self.close(i);
                self.virtual_token(TokKind::VSep, i);
                TokKind::VOpen | TokKind::VSep | TokKind::Rw(Rw::Pub)
                || [self.toks[h].kind, self.toks[h + 1].kind] == [Rw::Mod, Rw::Underscore].map(TokKind::Rw))
                })
                }),
                }),
            && !toks[i - 1].kind.opens_bracket();
            && (r == Rw::Do || (self.file && self.brackets.is_empty()))
            && (t.col < b.col || (b.of_do && t.col == b.col && begins_no_statement))
            && let Some(around) = b.left_of.filter(|around| t.col <= *around)
            && r.opens_block()
            && self.blocks.last().is_some_and(|b| !b.of_do)
            && self.declared != Some(began)
            && self.out.last().is_some_and(begins_a_declaration)
            && toks[began].kind != TokKind::LBrace
            (self.toks[h].kind == TokKind::Rw(Rw::Module)
            )
            .find(|w| {
            .map(|w| Note::ReadAsOneNameInShort {
            .map(|x| x.span.text(src))
            .or_else(|| {
            // (a term stands in no block of its own)
            // a mismatched closer is the parser's error; popping here keeps rule (4)'s
            // bookkeeping no worse than the bracket structure the parser will reject anyway
            // rule (3). Unclosed brackets are the parser's to report, with the opener's span.
            block_column: inner.col + 1,
            col: at.col,
            col: self.toks[i].col,
            column: t.col + 1,
            crate::parse::noting(&mut e.message, note);
            depth: self.brackets.len(),
            i == 0 || (t.line > self.toks[i - 1].line && t.kind != TokKind::SyntaxClose);
            if !b.of_do {
            k => k.closes_bracket(),
            kind,
            leading: (at.leading.0, at.leading.0),
            left_of,
            let of_do = self.toks[kw].kind == TokKind::Rw(Rw::Do);
            line: at.line,
            matches!(
            matches!(t.kind, TokKind::Rw(Rw::Where | Rw::In | Rw::Eq | Rw::Use));
            None => refused(Finding::LineLeftOfTheFirstDeclaration {
            None if !self.file => Ok(()),
            of_do,
            opened_at: Place::of(o),
            opener: crate::parse::token_of(o.kind, o.span.text(src)),
            return None;
            return Ok(());
            return Ok(());
            return refused(Finding::LineInABlockOpenedTooFarLeft {
            return self.in_a_bracket(open, i);
            return;
            self.at_a_lines_head(i)?;
            self.began = i;
            self.began = self.brackets.pop().unwrap_or(i);
            self.brackets.push(i);
            self.close(i);
            self.close(i);
            self.declared = Some(i + 1);
            self.last_where = Some(i);
            self.line_heads.record(t.col, i);
            self.open(i, false, None);
            self.open(i, of_do, here.filter(|_| !right_of_the_rest));
            self.out.push(t);
            self.pending = Some(i);
            self.records.pop_if(|open| *open == self.began);
            self.records.push(i);
            self.virtual_token(TokKind::VClose, i);
            self.virtual_token(TokKind::VOpen, i);
            Some(c) => match (popped, self.module_header_with_no_where(c, i)) {
            Some(c) if t.col == c => {
            span: Span::at(at.span.start as usize),
            TokKind::Comma | TokKind::Rw(Rw::Bar) => true,
            TokKind::Semi => self.records.last() == Some(open),
            trailing: (at.leading.0, at.leading.0),
            while !self.blocks.is_empty() {
            |l: u32| (toks.iter()).filter(move |x| x.line == l && x.kind == TokKind::Name);
            }
            }
            }
            })
            })
            }),
            });
            });
            },
        (self.blocks.last().copied()).filter(|b| b.depth == self.brackets.len())
        ..
        ..Tokens::default()
        // (of the blocks that a line here could belong to, the column furthest right; `here` has it unless a bracket stands between)
        // (the closer of an imported syntax heads no line: it ends a raw body, whose lines stand
        // (the last token first on its line at the block's column begins the item that this line continues, if that began a line and no closer did since)
        // `where` and `mutual` open a block only at bracket depth 0 of a file; inside brackets, and
        // in a term by itself, they are just misplaced tokens for the parser to report
        // name on the opener's line or this one, so the real closer was never seen
        // Q8's mistake: a bracket written tight (`[i = 0 ↦ a]`) lexed as part of a
        // where they like)
        began: 0,
        blocks: Vec::new(),
        brackets: Vec::new(),
        declared: None,
        Err(e)
        file,
        if !matches!(kind, TokKind::ProjName | TokKind::ProjNum(_)) {
        if first_on_line && !starts_block && i > 0 {
        if first_on_line {
        if i == 0 && self.file {
        if kind.opens_bracket() {
        if kind.opens_bracket() || kind == TokKind::Rw(Rw::Where) {
        if let (Some(&open), None) = (self.brackets.last(), here) {
        if let Some(b) = here
        if let Some(note) = note {
        if let TokKind::Rw(r) = t.kind
        if opens {
        if self.opens_a_records_fields(i) {
        if t.kind == TokKind::Eof {
        if t.kind == TokKind::Rw(Rw::Record)
        if t.kind == TokKind::Rw(Rw::Where) {
        last_where: None,
        let (src, toks, t, o) = (self.src, self.toks, &self.toks[i], &self.toks[open]);
        let (toks, began) = (self.toks, self.began);
        let after_record = |j: usize| j > 0 && toks[j - 1].kind == TokKind::Rw(Rw::Record);
        let an_update = after_record(began)
        let at = &self.toks[i];
        let begins_a_declaration = |before: &Token| {
        let begins_no_statement =
        let closes_it = o.kind.closer() == Some(t.kind);
        let finding = Finding::LineWithABracketOpen {
        let first_on_line =
        let furthest = here.or(self.blocks.last().map(|b| b.col));
        let here = self.block_here().map(|b| b.left_of.unwrap_or(b.col));
        let here = self.block_here();
        let its_own = match self.toks[i].kind {
        let kind = self.toks[i].kind;
        let kind = self.toks[i].kind;
        let mut e = SyntaxError::of_the_layout_pass(t.span, move || finding);
        let mut popped = None;
        let names_on =
        let note = ([o.line, t.line].into_iter().flat_map(names_on))
        let opens = t.kind != TokKind::Eof && (t.line == self.toks[kw].line || right_of_the_rest);
        let popped = self.close_what_the_line_ends(i);
        let refused = |finding| Err(SyntaxError::of_the_layout_pass(t.span, move || finding));
        let right_of_the_rest = furthest.is_none_or(|col| t.col > col);
        let Some(inner) = self.blocks.last().filter(too_far_left) else {
        let Some(open) = self.brackets.last() else {
        let starts_block = (self.pending.take()).is_some_and(|kw| self.after_a_keyword(kw, i));
        let t = self.toks[i];
        let t = self.toks[i];
        let t = self.toks[i];
        let t = self.toks[i];
        let t = self.toks[i];
        let too_far_left = |b: &&Block| t.col < b.col || (t.col == b.col && !closes_it);
        line_heads: LineHeads::default(),
        match here.map(|b| b.col) {
        minted: false,
        Ok(())
        opens
        out: Vec::with_capacity(toks.len() + toks.len() / 4),
        pass.token(i)?;
        pending: None,
        popped
        records: Vec::new(),
        self.at_a_brackets_own_token(i);
        self.blocks.pop();
        self.blocks.push(Block {
        self.emit(i);
        self.last.get(&col).copied()
        self.last.insert(col, index);
        self.line_heads.last_at(c).filter(|&h| {
        self.note_brackets(i);
        self.out.push(t);
        self.out.push(Token {
        self.virtual_token(TokKind::VClose, i);
        self.virtual_token(TokKind::VOpen, i);
        spelled_otherwise,
        spelled_otherwise,
        src,
        syntax,
        syntax,
        toks,
        toks: &toks,
        toks: pass.out,
        toks[i].kind == TokKind::LBrace && (after_record(i) || an_update)
        trivia,
        trivia,
        while its_own && self.block_here().is_some() {
        while let Some(b) = self.block_here()
        {
        {
        {
        {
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
        }
        }
        }
        }
        }
        }
        }
        } else if kind.closes_bracket() {
        } else {
        })
        });
        });
        };
        };
        };
        };
        };
    /// `do` opened it (rule (5))
    /// a layout keyword was just emitted: the next token decides its block
    /// as misplaced, so what is missing is said instead: unless the line goes on with the header's telescope (`(`, `{`, `[`) or is the `where` itself.
    /// Closes those of the blocks opened since the innermost open bracket that the line ends. Returns the column of the last block of DECLARATIONS among them.
    /// how many brackets were open where it began
    /// Index of the last recorded token at column `col`; `None` if no line has started there.
    /// of the blocks around it, with no bracket between, the column furthest right, if it was opened at or left of that (rule (7))
    /// Rule (4): refuses a line that stands too far left while the bracket `open` is open. That bracket was opened after every block still open.
    /// Rule (6): whether the brace at `i` opens the fields of `record { … }` or of `record r { … }`.
    /// Rules (1) and (7): opens the block of the keyword `kw` at the token, or writes it out empty. Returns whether it opened: if not, the token belongs to a block around it.
    /// Rules (2), (4), (5) and (7), at the first token of a line.
    /// Rules (5) and (6): what belongs to the innermost open bracket ends the blocks opened inside it, whatever their columns (`fmt::Around::astray` relies on this).
    /// The `module _ (…)` header with no `where` under which the line is indented, in the block at column `c`. The line would be read as a continuation of the header, and a later line
    /// the column of its items
    /// The innermost block, if it was opened since the innermost open bracket.
    /// the last `where` token so far, at any bracket depth
    /// the name behind the last `record` that began a declaration
    /// the open blocks, innermost last
    /// the open brackets, innermost last, as indices into `toks`
    /// the text is a file, and not one term
    /// those of them that are a record's braces
    /// Token `index` is first on its line, at column `col`.
    /// where the token or the bracket group that has just ended began, projections behind it apart
    /// Writes the token out, and notes what later rules want to know of it.
    began: usize,
    blocks: Vec<Block>,
    brackets: Vec<usize>,
    col: u32,
    declared: Option<usize>,
    depth: usize,
    file: bool,
    fn after_a_keyword(&mut self, kw: usize, i: usize) -> bool {
    fn at_a_brackets_own_token(&mut self, i: usize) {
    fn at_a_lines_head(&mut self, i: usize) -> Result<(), SyntaxError> {
    fn block_here(&self) -> Option<Block> {
    fn close(&mut self, i: usize) {
    fn close_what_the_line_ends(&mut self, i: usize) -> Option<u32> {
    fn emit(&mut self, i: usize) {
    fn in_a_bracket(&self, open: usize, i: usize) -> Result<(), SyntaxError> {
    fn module_header_with_no_where(&self, c: u32, i: usize) -> Option<usize> {
    fn note_brackets(&mut self, i: usize) {
    fn open(&mut self, i: usize, of_do: bool, left_of: Option<u32>) {
    fn opens_a_records_fields(&self, i: usize) -> bool {
    fn token(&mut self, i: usize) -> Result<(), SyntaxError> {
    fn virtual_token(&mut self, kind: TokKind, i: usize) {
    for i in 0..toks.len() {
    last: crate::hash::Map<u32, usize>,
    last_where: Option<usize>,
    lay_out(src, raw, false)
    lay_out(src, raw, true)
    left_of: Option<u32>,
    let mut pass = Pass {
    let Tokens {
    line_heads: LineHeads,
    of_do: bool,
    Ok(Tokens {
    out: Vec<Token>,
    pending: Option<usize>,
    pub(crate) fn last_at(&self, col: u32) -> Option<usize> {
    pub(crate) fn record(&mut self, col: u32, index: usize) {
    records: Vec<usize>,
    Rw, TokKind, Token, Tokens, bad_part_near, looks_tight_bracket, may_hold_a_closer,
    src: &'a str,
    toks: &'a [Token],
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
    }
    }
    }
    }
    }
    }
    } = raw;
    })
    };
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! (5) A `do` block stands inside an expression, so it differs in three ways. It opens inside
//! (6) Every bracket's `,` and `|` are its separators; a `;` is a separator only in the braces of
//! (7) Behind the closer of an imported syntax, which heads no line, a block can open at or left of one
//! `record { … }` and of `record r { … }`, where `r` is one token, or one bracket group with its projections, and no declaration's name: no other bracket takes a `;`. Every other `;` is left where it is, for the
//! around it. With no bracket between the two, a later line that stands in it, and not right of that
//! at it, a new item (`;;`); left of it closes blocks (`⟩`) until some open column is reached
//! block at `col(t)` if it is on the keyword's line, or on a later line strictly right of the
//! brackets too, and rules (1) and (2) then hold for it there: whichever was opened last, a block
//! column and begins with `where`, `in`, `=` or `use`: none of them begins a statement, and they are all
//! context-free. Layout keywords are `where`, `mutual` and `do`; the file body is an implicit block
//! declarations is an error. There is no `parse-error(t)` rule.
//! does.
//! every block. (4) While a bracket (`( [ { {!`) is open no virtual token is emitted; such a
//! exactly — landing strictly between two open columns is an error. (3) End of file closes
//! group's closer can return to the declaration's own indentation); anything else at or left
//! innermost open column; otherwise the block is empty (`⟨ ⟩`). (2) At the first token of every
//! later physical line, outside brackets: right of the innermost column is a continuation;
//! line must be indented past the innermost block column, except that a line whose first
//! of it is an error naming the open bracket.
//! one's column, could belong to either and is an error; nor does rule (1) open a block at it.
//! opened at its first token's column.
//! or a bracket, is the one a line is held to. It also ends at what belongs to the bracket that it
//! parser: in a `do` block it stands between two statements, as a new line at the block's column
//! that the grammar lets follow an expression otherwise. And the line that ends it may go on with
//! the item around it (a clause's `where`, a `let`'s `in` or `=`, an `open`'s `use`), which after a block of
//! The offside rule (spec §2.2), as a token-stream transformer: after it the grammar is
//! token closes the innermost open bracket may stand exactly at that column (so a multi-line
//! was opened in, that bracket's closer or one of its separators, and at a line that stands at its
//! With a stack of open block columns: (1) after a layout keyword the next token `t` opens a
/// [`layout`] for one term ([`crate::token::lex_stretch`]'s output): there is no file body, so no
/// An open block.
/// block is open but those that the term's own `do`s open, and a line may begin at any column. A
/// does not cost n² token visits.
/// For each column, the last token so far that is first on its line and stands at that column.
/// Gives in one lookup what a search back through the tokens would, so a declaration of n lines
/// Insert the virtual `⟨ ;; ⟩` tokens. The input is the lexer's output (ending in `Eof`); the
/// output has the same trivia table and the same tokens with virtual ones interleaved.
/// term with no `do` comes back as it came, and none is refused.
/// The state of one run over a text's tokens. `i` is always the index in `toks` of the token in hand.
fn lay_out(src: &str, raw: Tokens, file: bool) -> Result<Tokens, SyntaxError> {
impl LineHeads {
impl Pass<'_> {
pub fn layout(src: &str, raw: Tokens) -> Result<Tokens, SyntaxError> {
pub(crate) fn layout_term(src: &str, raw: Tokens) -> Result<Tokens, SyntaxError> {
pub(crate) struct LineHeads {
struct Block {
struct Pass<'a> {
use crate::error::SyntaxError;
use crate::matter::layout::Finding;
use crate::matter::parse::Note;
use crate::message::Place;
use crate::span::Span;
use crate::token::{
}
}
}
}
}
}
}
}
};
