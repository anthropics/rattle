// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The header of a file: the run of `use`, `from`, `mod` and `module` lines that it begins with, the first three perhaps marked `pub` or `unfoldable` (docs/packaging.md §1.1).
//!
//! The lexer has to read it, since the syntax that the `use` lines bring ([`SyntaxImport`]) says how the rest of the file is cut into tokens, and a syntax's name is one token.
//! It reads a line's tree by the parser's own function ([`use_tree::read`]), which takes each token from the lexer as it comes to it. What does not fit ends the header, and is the parser's to refuse.
//! Where a line of the header must go on no syntax is in force, so `⟦◌⟧` is a name there.

use super::*;
use crate::matter::parse::Wanted;
use crate::parse::use_tree::{self, Next, Source, Until};

/// The lexer as a [`Source`]: it reads a token when the grammar asks for it.
struct Pulled<'l, 's> {
    lx: &'l mut Lexer<'s>,
    /// how many of the lexer's tokens have been taken: what it has read beyond them has only been looked at
    taken: usize,
    /// what the lexer refused; nothing is read after it
    refused: Option<SyntaxError>,
    /// the place of the first token that stands on a line of the header and does not fit there
    slip: Option<usize>,
    /// of the named block whose lines are being read: where it begins, and their column
    in_a_block: Option<(usize, u32)>,
    /// the last token of the last line whose arguments have no parentheses round them, which only the parser can judge
    unjudged: Option<usize>,
    /// where the `use` or `from` line in hand begins; none in a host's text, which has no layout
    column: Option<u32>,
}

/// The next token does not fit, or could not be read.
struct Stop;

impl<'l, 's> Pulled<'l, 's> {
    fn new(lx: &'l mut Lexer<'s>) -> Self {
        Pulled {
            lx,
            taken: 0,
            refused: None,
            slip: None,
            in_a_block: None,
            unjudged: None,
            column: None,
        }
    }

    /// Takes the header's lines, and says whether the last one was read to its end, with nothing behind it on its line.
    fn lines(&mut self) -> bool {
        self.lx.of_a_file = true;
        let (mut whole, mut below) = (true, false);
        loop {
            let next = self.next(Next::Anything);
            let column = self.lx.out.toks.get(self.taken).map_or(0, |t| t.col);
            below |=
                ((self.in_a_block).take_if(|it| column < it.1 || next == TokKind::Eof)).is_some();
            // (a block that holds more than `use` lines is a declaration)
            let a_line = matches!(
                next,
                TokKind::Rw(Rw::Pub | Rw::Unfoldable | Rw::Use | Rw::From)
            );
            if let Some((begins, _)) = self.in_a_block.filter(|_| !a_line) {
                self.taken = begins;
                return true;
            }
            let read = match next {
                TokKind::Rw(Rw::Pub | Rw::Unfoldable) => {
                    self.take();
                    continue;
                }
                // (below a block only blocks are read on)
                TokKind::Rw(Rw::Use | Rw::From | Rw::Module)
                    if below && self.in_a_block.is_none() =>
                {
                    return whole;
                }
                TokKind::Rw(Rw::Mod) => {
                    let word = self.take().ix();
                    if self.next(Next::Name) == TokKind::Rw(Rw::Underscore) {
                        self.taken = word;
                        return whole;
                    }
                    let named = (self.name(Wanted::NameOfAChildModule, Next::Name)).is_ok();
                    let (at_where, head) = (TokKind::Rw(Rw::Where), self.taken);
                    if named && self.the_line_goes_on() {
                        self.binders(at_where);
                    }
                    if named && self.take_a(at_where).is_ok() {
                        // (with nothing below it the line is the file's own)
                        match (self.the_line_goes_on(), self.taken > head + 1) {
                            (false, _) => {}
                            (true, false) => {
                                self.in_a_block = Some((word, self.lx.out.toks[self.taken].col))
                            }
                            (true, true) => {
                                self.taken = word;
                                return whole;
                            }
                        }
                        whole = true;
                        continue;
                    }
                    named && self.taken == head
                }
                TokKind::Rw(word @ (Rw::Use | Rw::From)) => {
                    let a_mark = |t: &&Token| matches!(t.kind, TokKind::Rw(it) if it.is_a_mark());
                    let (its, before) = (self.taken, self.lx.out.toks[..self.taken].iter().rev());
                    let first = its - before.take_while(a_mark).count();
                    self.column = Some(self.lx.out.toks[first].col);
                    self.take();
                    let read = use_tree::read(self, word == Rw::From).is_ok();
                    if self.unjudged > Some(its) {
                        self.unjudged = Some(self.taken - 1);
                    }
                    read
                }
                TokKind::Rw(Rw::Module) => {
                    self.take();
                    if !self.next(Next::Sign).opens_bracket() {
                        self.taken -= 1;
                        return whole;
                    }
                    self.binders(TokKind::Eof);
                    self.refused.is_none()
                }
                _ => return whole,
            };
            whole = read && !self.the_line_goes_on();
            if !whole && self.refused.is_none() {
                self.slip.get_or_insert(self.taken);
            }
        }
    }

    /// Takes the rest of the line, up to `end`. A closing bracket may stand at the column where the line began.
    fn binders(&mut self, end: TokKind) {
        let mut open = 0usize;
        while self.the_line_goes_on() || open > 0 && self.next(Next::Sign).closes_bracket() {
            let kind = self.next(Next::Sign);
            if kind == end {
                break;
            }
            open = (open + usize::from(kind.opens_bracket()))
                .saturating_sub(kind.closes_bracket().into());
            self.take();
        }
    }

    /// Whether the layout pass will put the next token on the line of the header that has just ended.
    fn the_line_goes_on(&mut self) -> bool {
        let ends = self.next(Next::Anything) == TokKind::Eof;
        let toks = &self.lx.out.toks;
        !ends && {
            let (last, next) = (toks[self.taken - 1], toks[self.taken]);
            next.line == last.line || next.col > self.in_a_block.map_or(toks[0].col, |it| it.1)
        }
    }

    fn take_a(&mut self, kind: TokKind) -> Result<TokIx, Stop> {
        match self.next(Next::Sign) == kind {
            true => Ok(self.take()),
            false => Err(Stop),
        }
    }

    fn done(self) -> Result<(), SyntaxError> {
        self.refused.map_or(Ok(()), Err)
    }
}

impl Source for Pulled<'_, '_> {
    type Stop = Stop;

    fn next(&mut self, may_be: Next) -> TokKind {
        let may_be = match may_be {
            Next::BehindThePath if !self.lx.begins_behind_use && self.goes_on() => Next::Sign,
            Next::BehindThePath => Next::Anything,
            other => other,
        };
        if self.taken == self.lx.out.toks.len() && self.refused.is_none() {
            self.refused = self.lx.token_of_the_header(may_be).err();
        }
        (self.lx.out.toks.get(self.taken)).map_or(TokKind::Eof, |t| t.kind)
    }

    fn take(&mut self) -> TokIx {
        self.taken += 1;
        TokIx(self.taken as u32 - 1)
    }

    fn written(&self, t: TokIx) -> &str {
        self.lx.out.span(t).text(self.lx.src)
    }

    fn goes_on(&mut self) -> bool {
        let lx = &mut *self.lx;
        let (line, column) = match lx.out.toks.get(self.taken) {
            Some(next) if next.kind == TokKind::Eof => return false,
            Some(next) => (next.line, next.col),
            None => {
                if self.refused.is_none() {
                    self.refused = lx.skip().err();
                }
                if self.refused.is_some() || lx.pos == lx.src.len() {
                    return false;
                }
                (lx.line, lx.col(lx.pos))
            }
        };
        (self.column).is_none_or(|its| column > its || line == lx.out.toks[self.taken - 1].line)
    }

    fn at_an_argument(&mut self) -> bool {
        !self.lx.begins_behind_use && self.goes_on() && self.next(Next::Sign) != TokKind::Rw(Rw::As)
    }

    fn misplaced(&mut self, at: TokIx, _: fn() -> Finding) -> Stop {
        self.taken = at.ix();
        Stop
    }

    fn ahead(&self) -> TokIx {
        TokIx(self.taken as u32)
    }

    fn name(&mut self, _: Wanted, form: Next) -> Result<TokIx, Stop> {
        match self.next(form) {
            TokKind::Rw(Rw::Use | Rw::From | Rw::Mod | Rw::Pub | Rw::Unfoldable) => Err(Stop),
            // (another reserved word is the parser's to refuse, at that word: the line is read on)
            TokKind::Name | TokKind::Rw(_) => Ok(self.take()),
            TokKind::QName if form == Next::Path => Ok(self.take()),
            _ => Err(Stop),
        }
    }

    fn group(&mut self, _: TokIx, next: Next) -> Result<Option<(TokIx, TokIx)>, Stop> {
        if self.next(next) != TokKind::Dot {
            return Ok(None);
        }
        // (outside every group the line may end before the dot)
        let after = self.lx.out.toks[self.taken].span.end as usize;
        if next != Next::Sign && !self.lx.src[after..].starts_with('{') {
            return Ok(None);
        }
        Ok(Some((self.take(), self.take_a(TokKind::LBrace)?)))
    }

    fn close(&mut self, _: TokIx) -> Result<TokIx, Stop> {
        self.take_a(TokKind::RBrace)
    }

    // (with no parentheses an `as` and its name are taken too)
    fn arguments(&mut self, until: Until) -> Result<TokIx, Stop> {
        let closes = matches!(until, Until::Closer(_));
        let mut open = usize::from(closes);
        loop {
            let last = TokIx(self.taken as u32 - 1);
            let ended = open == 0 && (closes || !self.goes_on());
            let kind = (!ended).then(|| self.next(Next::Sign));
            let done = match until {
                Until::Use => open == 0 && kind == Some(TokKind::Rw(Rw::Use)),
                _ => ended,
            };
            if done {
                self.unjudged = self.unjudged.max((!closes).then_some(last.ix()));
                return Ok(last);
            }
            match kind.unwrap_or(TokKind::Eof) {
                TokKind::Eof | TokKind::Rw(Rw::Use | Rw::From | Rw::Mod) => return Err(Stop),
                kind if kind.closes_bracket() && open == 0 => return Err(Stop),
                kind => {
                    open += usize::from(kind.opens_bracket());
                    open -= usize::from(kind.closes_bracket());
                }
            }
            self.take();
        }
    }

    fn syntax(
        &mut self,
        groups: impl Iterator<Item = TokIx>,
        name: TokIx,
        alias: Option<TokIx>,
    ) -> Result<(), Stop> {
        let at = |t: TokIx| self.lx.out.span(t);
        let (groups, name, alias) = (Vec::from_iter(groups.map(at)), at(name), alias.map(at));
        let entered = self.lx.syntax_import(&groups, name, alias);
        entered.map_err(|e| {
            self.refused = Some(e);
            Stop
        })
    }
}

/// Reads a file with `lx`, which stands at its start.
pub(super) fn read_a_file(lx: &mut Lexer<'_>) -> Result<(), SyntaxError> {
    let mut header = Pulled::new(lx);
    header.lines();
    let slip = header.slip.or(header.unjudged);
    let read = header.done().and_then(|()| lx.run());
    read.map_err(|refused| the_first_fault(lx, slip, refused))
}
