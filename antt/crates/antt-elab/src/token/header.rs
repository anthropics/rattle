



































                                return whole;
                                self.in_a_block = Some((word, self.lx.out.toks[self.taken].col))
                                self.taken = word;
                            (false, _) => {}
                            (true, false) => {
                            (true, true) => {
                            }
                            }
                        // (with nothing below it the line is the file's own)
                        continue;
                        match (self.the_line_goes_on(), self.taken > head + 1) {
                        return whole;
                        return whole;
                        self.binders(at_where);
                        self.taken -= 1;
                        self.taken = word;
                        self.unjudged = Some(self.taken - 1);
                        whole = true;
                        }
                    (!words.next().is_some_and(own)).then_some(true)
                    block = code.trim_end().ends_with(" where").then_some(None);
                    continue;
                    if !self.next(Next::Sign).opens_bracket() {
                    if below && self.in_a_block.is_none() =>
                    if named && self.take_a(at_where).is_ok() {
                    if named && self.the_line_goes_on() {
                    if self.next(Next::Name) == TokKind::Rw(Rw::Underscore) {
                    if self.unjudged > Some(its) {
                    let (at_where, head) = (TokKind::Rw(Rw::Where), self.taken);
                    let (its, before) = (self.taken, self.lx.out.toks[..self.taken].iter().rev());
                    let a_mark = |t: &&Token| matches!(t.kind, TokKind::Rw(it) if it.is_a_mark());
                    let first = its - before.take_while(a_mark).count();
                    let named = (self.name(Wanted::NameOfAChildModule, Next::Name)).is_ok();
                    let own = |it| it == "where" || begins(it, &["(", "{", "⦃"]);
                    let read = use_tree::read(self, word == Rw::From).is_ok();
                    let word = self.take().ix();
                    local: crate::parse::quoted(item.text(self.src)),
                    named && self.taken == head
                    open += usize::from(kind.opens_bracket());
                    open -= usize::from(kind.closes_bracket());
                    read
                    return false;
                    return whole;
                    self.binders(TokKind::Eof);
                    self.column = Some(self.lx.out.toks[first].col);
                    self.refused = lx.skip().err();
                    self.refused.is_none()
                    self.take();
                    self.take();
                    self.take();
                    }
                    }
                    }
                    }
                    }
                ((self.in_a_block).take_if(|it| column < it.1 || next == TokKind::Eof)).is_some();
                (lx.line, lx.col(lx.pos))
                .is_some_and(|it| !begins(it, &["use", "from", "}", ")", "]", "⦄", "!}"]))
                .saturating_sub(kind.closes_bracket().into());
                .then_some(false),
                // (below a block only blocks are read on)
                _ => ended,
                _ => return whole,
                _ => {
                at: segment.span,
                break;
                earlier: imported(other),
                earlier_at: Some(at),
                Finding::WrittenNameCannotNameSyntax {
                if self.refused.is_none() {
                if self.refused.is_some() || lx.pos == lx.src.len() {
                kind => {
                kind if kind.closes_bracket() && open == 0 => return Err(Stop),
                let end = run(pair);
                let holds_a_hole = self.src[pair..end].contains(HOLE);
                next,
                None
                public |= a_mark(first);
                return (pair > word_end && holds_a_hole).then_some(end);
                return Ok(last);
                return true;
                second: imported(&import),
                self.slip.get_or_insert(self.taken);
                self.taken = begins;
                self.unjudged = self.unjudged.max((!closes).then_some(last.ix()));
                Some("_") => Some(false),
                text: atoms::canonical(segment.span.text(self.src)).into(),
                TokKind::Eof | TokKind::Rw(Rw::Use | Rw::From | Rw::Mod) => return Err(Stop),
                TokKind::Rw(Rw::Mod) => {
                TokKind::Rw(Rw::Module) => {
                TokKind::Rw(Rw::Pub | Rw::Unfoldable | Rw::Use | Rw::From)
                TokKind::Rw(Rw::Pub | Rw::Unfoldable) => {
                TokKind::Rw(Rw::Use | Rw::From | Rw::Module)
                TokKind::Rw(word @ (Rw::Use | Rw::From)) => {
                Until::Use => open == 0 && kind == Some(TokKind::Rw(Rw::Use)),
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
            && let Some(end) = self.word_and_pair(start)
            '(' => ')',
            '{' => '}',
            (0, line_start as u32)
            (groups.first().zip(groups.last())).expect("the marker is a word in a list only");
            (self.out.spelled_otherwise).push((start as u32, spelled.into(), true));
            );
            .collect();
            .map(|segment| PathSegment {
            // (a block that holds more than `use` lines ends the header)
            // (a block that holds more than `use` lines is a declaration)
            // (a pair of name characters is one run, and a space parts it from the word)
            // (another reserved word is the parser's to refuse, at that word: the line is read on)
            // (one token, as every name is. It spells the name's one spelling, however the spaces stand)
            _ => Err(Stop),
            _ => {
            at + rest.find(|c| !is_name_char(c)).unwrap_or(rest.len())
            below |=
            close: shape.close.into(),
            column: None,
            export: syntax_name_spelled(export.text(self.src)).into(),
            false => Err(Stop),
            if !whole && self.refused.is_none() {
            if done {
            if kind == end {
            if let Some((begins, _)) = self.in_a_block.filter(|_| !a_line) {
            in_a_block: None,
            it => Some(it.is_none()),
            it if in_it => it
            item,
            let (last, next) = (toks[self.taken - 1], toks[self.taken]);
            let a_line = matches!(
            let at = Place::new(self.src, &lines, other.item);
            let column = self.lx.out.toks.get(self.taken).map_or(0, |t| t.col);
            let done = match until {
            let ended = open == 0 && (closes || !self.goes_on());
            let kind = (!ended).then(|| self.next(Next::Sign));
            let kind = self.next(Next::Sign);
            let last = TokIx(self.taken as u32 - 1);
            let line_start = src[..at.start as usize].rfind('\n').map_or(0, |i| i + 1);
            let lines = crate::span::LineMap::new(self.src);
            let next = self.next(Next::Anything);
            let read = match next {
            let rest = &self.src[at..];
            let spelled = syntax_name_spelled(&self.src[start..end]);
            lx,
            match kind.unwrap_or(TokKind::Eof) {
            module: module.into(),
            module_at,
            next.line == last.line || next.col > self.in_a_block.map_or(toks[0].col, |it| it.1)
            Next::BehindThePath => Next::Anything,
            Next::BehindThePath if !self.lx.begins_behind_use && self.goes_on() => Next::Sign,
            None => {
            open = (open + usize::from(kind.opens_bracket()))
            open: shape.open.into(),
            other => other,
            path,
            refused: None,
            return Err(SyntaxError::finds(item, || Finding::OpenerOfTwoSyntaxes {
            return Err(SyntaxError::finds(item, || {
            return None;
            return None;
            return Ok(());
            return Ok(None);
            return Ok(None);
            return Some(true);
            rooted: behind_package(self.src, *first),
            segments,
            self.emit(TokKind::Name, start, end);
            self.out.syntax = syntax;
            self.refused = self.lx.token_of_the_header(may_be).err();
            self.refused = Some(e);
            self.take();
            self.take();
            slip: None,
            Some("mod") => match words.next() {
            Some(it) if begins(it, &["module", "}", ")", "]", "⦄", "!}"]) => None,
            Some(it) if begins(it, &["use", "from"]) => {
            Some(next) => (next.line, next.col),
            Some(next) if next.kind == TokKind::Eof => return false,
            Stop
            taken: 0,
            TokKind::Name | TokKind::Rw(_) => Ok(self.take()),
            TokKind::QName if form == Next::Path => Ok(self.take()),
            TokKind::Rw(Rw::Use | Rw::From | Rw::Mod | Rw::Pub | Rw::Unfoldable) => Err(Stop),
            true => Ok(self.take()),
            unjudged: None,
            whole = read && !self.the_line_goes_on();
            word: shape.word.map(Into::into),
            |at: usize| at + (self.src[at..].len() - self.src[at..].trim_start_matches(' ').len());
            }
            }
            }
            }
            }
            }
            }
            }
            })
            }));
            }));
            },
            };
            };
        !ends && {
        !self.lx.begins_behind_use && self.goes_on() && self.next(Next::Sign) != TokKind::Rw(Rw::As)
        &mut self,
        &mut self,
        (self.column).is_none_or(|its| column > its || line == lx.out.toks[self.taken - 1].line)
        (self.lx.out.toks.get(self.taken)).map_or(TokKind::Eof, |t| t.kind)
        (self.peek_at(closer) == Some(close)).then_some(closer + 1)
        .last()
        .map_or(from, |t| t.span.end as usize))
        // (`quote{◌}`)
        // (`syntax as ⟦◌⟧` renames an ordinary export that is called `syntax`)
        // (each step is taken only over a character that was seen where it starts)
        // (outside every group the line may end before the dot)
        // (the paths of the groups around the item, cut as every dotted name is)
        // (where the header may end the syntax is in force already: none begins like a word or a sign of the header's own)
        _ => format!("{first} {rest}"),
        _ if rest.is_empty() => first.to_string(),
        alias: Option<Span>,
        alias: Option<TokIx>,
        block = block.filter(|_| at > column);
        col: 0,
        column = column.min(at);
        entered.map_err(|e| {
        export: Span,
        groups: &[Span],
        groups: impl Iterator<Item = TokIx>,
        if code.contains("{-") || code.contains("--") || code.contains(['"', '\r']) {
        if let Some(other) = self.out.syntax.iter().find(|s| s.clashes_with(&import)) {
        if let Some(syntax) = put_by {
        if may_be == Next::NameOfASyntax
        if next != Next::Sign && !self.lx.src[after..].starts_with('{') {
        if rest.starts_with("--") {
        if self.next(next) != TokKind::Dot {
        if self.taken == self.lx.out.toks.len() && self.refused.is_none() {
        if word.is_empty() || word.contains(HOLE) || not_a_name(word).is_some() {
        kind: TokKind::Eof,
        leading: (trivia, trivia),
        let (at, rest) = (code.find(|c| c != ' ')?, code.trim_start_matches(' '));
        let (first, a_mark) = (words.next()?, |it| matches!(it, "pub" | "unfoldable"));
        let (first, module_at) =
        let (groups, name, alias) = (Vec::from_iter(groups.map(at)), at(name), alias.map(at));
        let (line, column) = match lx.out.toks.get(self.taken) {
        let (mut whole, mut below) = (true, false);
        let _ = use_tree::read(&mut tree, from);
        let a_mark = |t: &mut Token| matches!(t.kind, TokKind::Rw(Rw::Pub | Rw::Unfoldable));
        let after = self.lx.out.toks[self.taken].span.end as usize;
        let at = |t: TokIx| self.lx.out.span(t);
        let begins = |it: &str, with: &[&str]| with.iter().any(|a| it.starts_with(a));
        let close = match self.peek_at(pair)? {
        let closer = spaces(hole + mark.len_utf8());
        let closes = matches!(until, Until::Closer(_));
        let code = line.split(" --").next().expect("one part");
        let cut = (groups.iter()).flat_map(|group| segments(self.src, *group));
        let ends = self.next(Next::Anything) == TokKind::Eof;
        let entered = self.lx.syntax_import(&groups, name, alias);
        let hole = spaces(pair + 1);
        let import = SyntaxImport {
        let in_it = (block.as_mut()).is_some_and(|it: &mut Option<_>| *it.get_or_insert(at) == at);
        let item = alias.unwrap_or(export);
        let lx = &mut *self.lx;
        let mark = self.peek_at(hole).filter(|c| *c == HOLE)?;
        let may_be = match may_be {
        let module = (segments.iter().map(|s| &*s.text).collect::<Vec<_>>()).join(".");
        let module_at = *module_at;
        let mut open = 0usize;
        let mut open = usize::from(closes);
        let mut words = (rest.split(' ')).filter(|it| !it.is_empty() && (at == column || in_it));
        let pair = spaces(word_end);
        let path = ImportPath::Written {
        let put_by = (may_be != Next::Anything).then(|| std::mem::take(&mut self.out.syntax));
        let read = self.token();
        let run = |at: usize| {
        let segments: Box<[PathSegment]> = cut
        let Some(shape) = crate::plugin::shape(&spelled) else {
        let spaces =
        let spelled = syntax_name_spelled(item.text(self.src));
        let start = self.pos;
        let toks = &self.lx.out.toks;
        let word = &self.src[start..word_end];
        let word_end = run(start);
        line,
        loop {
        loop {
        match [first].into_iter().chain(&mut words).find(|it| !a_mark(it)) {
        match self.next(form) {
        match self.next(Next::Sign) == kind {
        name: TokIx,
        None => {
        Ok(())
        Ok(Some((self.take(), self.take_a(TokKind::LBrace)?)))
        Pulled {
        read.map(|_| ())
        return Err(the_first_fault(&mut lx, slip, refused));
        return lex_with(src, guests);
        return Ok(from);
        return Ok(lx.out);
        self.in_the_header = false;
        self.in_the_header = true;
        self.lx.of_a_file = true;
        self.lx.out.span(t).text(self.lx.src)
        self.out.syntax.push(import);
        self.refused.map_or(Ok(()), Err)
        self.skip()?;
        self.take_a(TokKind::RBrace)
        self.taken += 1;
        self.taken = at.ix();
        Some(at) if at > 0 => format!("{} {}{rest}", &first[..at], &first[at..]),
        Some(lines) => lines.line_of(at.start),
        span: Span::new(at, at),
        Stop
        TokIx(self.taken as u32 - 1)
        TokIx(self.taken as u32)
        toks.truncate(taken);
        trailing: (trivia, trivia),
        tree.next(Next::Anything);
        while self.the_line_goes_on() || open > 0 && self.next(Next::Sign).closes_bracket() {
        while toks.pop_if(a_mark).is_some() {}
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
        })
        };
        };
        };
        };
        };
        };
        };
    #[inline(never)]
    (lx.begins_behind_use, lx.a_hosts_line) = (!whole, whole);
    (out.toks).pop_if(|t| t.kind == TokKind::SyntaxOpen);
    ) -> Result<(), Stop> {
    ) -> Result<(), SyntaxError> {
    // (as [`crate::parse::parse_use_tree`], which takes no applied module)
    // (below a line that ends in `where`: the column of its block, from the block's first line on)
    // (nobody sees these tokens, so neither their lines nor their columns)
    // (what cannot be read behind the last line, a comment that is never closed say, is no part of the header)
    // (with no parentheses an `as` and its name are taken too)
    // off, the token that does not fit is kept, so that the parser reports what it reports for the whole file.)
    // What ended the header goes, and with it the marks in front of it, which are a declaration's. (If the last line broke
    /// and the pair are fit is asked later: `crate::plugin::shape`.)
    /// Enter the syntax `export`, which a leaf in the groups `groups` brings.
    /// how many of the lexer's tokens have been taken: what it has read beyond them has only been looked at
    /// of the named block whose lines are being read: where it begins, and their column
    /// Read the next token, at a place where the header may go on.
    /// Spaces may stand between the word and the pair and, in a pair of `( )` or `{ }`, round the `◌`. (Whether the word
    /// Takes the header's lines, and says whether the last one was read to its end, with nothing behind it on its line.
    /// Takes the rest of the line, up to `end`. A closing bracket may stand at the column where the line began.
    /// the last token of the last line whose arguments have no parentheses round them, which only the parser can judge
    /// the place of the first token that stands on a line of the header and does not fit there
    /// what the lexer refused; nothing is read after it
    /// Where a name of syntax that is a word and a pair ends, if one stands at `start` on a `use` line: `quote {◌}`, `asm [◌]`.
    /// where the `use` or `from` line in hand begins; none in a host's text, which has no layout
    /// Whether the layout pass will put the next token on the line of the header that has just ended.
    [child, child || public]
    at: Span,
    at: Span,
    at: Span,
    column: Option<u32>,
    end_here(&mut lx.out);
    end_here(&mut lx.out);
    fn ahead(&self) -> TokIx {
    fn arguments(&mut self, until: Until) -> Result<TokIx, Stop> {
    fn at_an_argument(&mut self) -> bool {
    fn binders(&mut self, end: TokKind) {
    fn close(&mut self, _: TokIx) -> Result<TokIx, Stop> {
    fn done(self) -> Result<(), SyntaxError> {
    fn goes_on(&mut self) -> bool {
    fn group(&mut self, _: TokIx, next: Next) -> Result<Option<(TokIx, TokIx)>, Stop> {
    fn lines(&mut self) -> bool {
    fn misplaced(&mut self, at: TokIx, _: fn() -> Finding) -> Stop {
    fn name(&mut self, _: Wanted, form: Next) -> Result<TokIx, Stop> {
    fn new(lx: &'l mut Lexer<'s>) -> Self {
    fn next(&mut self, may_be: Next) -> TokKind {
    fn syntax(
    fn syntax_import(
    fn take(&mut self) -> TokIx {
    fn take_a(&mut self, kind: TokKind) -> Result<TokIx, Stop> {
    fn the_line_goes_on(&mut self) -> bool {
    fn token_of_the_header(&mut self, may_be: Next) -> Result<(), SyntaxError> {
    fn word_and_pair(&self, start: usize) -> Option<usize> {
    fn written(&self, t: TokIx) -> &str {
    header.lines();
    if !Span::reaches(src.len()) {
    if !whole && let Err(refused) = header.done() {
    if !whole || from || tree.take_a(TokKind::Rw(Rw::Use)).is_ok() {
    if let Ok(crate::cst::UseTree::Leaf { .. }) = read.map(|it| it.tree) {
    if toks.last().is_some_and(|t| t.kind == TokKind::Eof) {
    if tree.next(Next::Path) == TokKind::LParen {
    if whole {
    in_a_block: Option<(usize, u32)>,
    let (at, line) = (out.toks.last()).map_or((0, 0), |t| (t.span.end as usize, t.line + 1));
    let (mut column, mut public) = (usize::MAX, false);
    let (taken, slip) = (header.taken, header.slip);
    let begins = match lines {
    let child = src.split('\n').find_map(decides).unwrap_or(false);
    let decides = |line: &str| {
    let first = pieces.next().unwrap_or_default();
    let from = tree.take_a(TokKind::Rw(Rw::From)).is_ok();
    let mut block = None;
    let mut header = Pulled::new(&mut lx);
    let mut header = Pulled::new(lx);
    let mut lx = Lexer::new(src, 0, (0, 0), &[], guests);
    let mut lx = Lexer::new(src, at.start as usize, begins, &[], Guests::NONE);
    let mut lx = Lexer::new(src, from, (0, from as u32), &[], Guests::NONE);
    let mut pieces = written.split(' ').filter(|p| !p.is_empty());
    let mut tree = Pulled::new(&mut lx);
    let mut tree = Pulled::new(&mut lx);
    let parsed = toks.and_then(|toks| crate::parse::parse(lx.src, &toks, lx.guests.stack));
    let read = header.done().and_then(|()| lx.run());
    let read = use_tree::read(&mut tree, false);
    let rest: String = pieces.collect();
    let slip = header.slip.or(header.unjudged);
    let Some(slip) = slip else { return refused };
    let src = &src[..at.end as usize];
    let taken = tree.taken;
    let toks = &mut lx.out.toks;
    let toks = crate::layout::layout(lx.src, std::mem::take(&mut lx.out));
    let trivia = out.trivia.len() as u32;
    let whole = header.lines();
    lex_a_hosts(src, at, lines, false)
    lex_a_hosts(src, at, lines, true)
    lines: Option<&crate::span::LineMap>,
    lines: Option<&crate::span::LineMap>,
    lines: Option<&crate::span::LineMap>,
    lx.begins_behind_use = true;
    lx.out.toks.truncate(slip + 1);
    lx.run()?;
    lx: &'l mut Lexer<'s>,
    match first.find(['(', '{']) {
    Ok(lx.out)
    Ok(lx.out)
    Ok(lx.out.toks[..taken]
    out.toks.push(Token {
    parsed.err().unwrap_or(refused)
    read.map_err(|refused| the_first_fault(lx, slip, refused))
    refused: Option<SyntaxError>,
    slip: Option<usize>,
    src: &str,
    src: &str,
    src: &str,
    taken: usize,
    tree.done()?;
    tree.done()?;
    type Stop = Stop;
    unjudged: Option<usize>,
    whole: bool,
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
    });
    };
    };
#[cold]
) -> Result<Tokens, SyntaxError> {
) -> Result<Tokens, SyntaxError> {
) -> Result<Tokens, SyntaxError> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! It reads a line's tree by the parser's own function ([`use_tree::read`]), which takes each token from the lexer as it comes to it. What does not fit ends the header, and is the parser's to refuse.
//! The header of a file: the run of `use`, `from`, `mod` and `module` lines that it begins with, the first three perhaps marked `pub` or `unfoldable` (docs/packaging.md §1.1).
//! The lexer has to read it, since the syntax that the `use` lines bring ([`SyntaxImport`]) says how the rest of the file is cut into tokens, and a syntax's name is one token.
//! Where a line of the header must go on no syntax is in force, so `⟦◌⟧` is a name there.
/// [`lex_use_tree`] for a stretch that holds a whole line, its `use` or `from` included.
/// [`lex_with`] lexes them.
/// file needs, and which children it has, is read without reading the rest. The header's lines are lexed as
/// If the parser takes the tokens up to the slip, `refused` stands.
/// its pair (`crate::plugin::shape`).
/// Lex the stretch `at` of `src`, which holds the tree of one `use` line, what a file writes behind the word `use`, and nothing else. It is read as in a file's header:
/// only there is `package.` the mark of a path that begins at the libraries, and a syntax's name one token. The syntax that
/// Puts an `Eof` behind the last token, or in the place of an opener that ends the tokens, which means nothing without its body.
/// Reads a file with `lx`, which stands at its start.
/// says yes.
/// The lexer as a [`Source`]: it reads a token when the grammar asks for it.
/// The next token does not fit, or could not be read.
/// The one spelling of a name of syntax that a `use` line writes as `written`: no space in a pair, and one between a word and
/// The tokens of `src`'s header alone, ended by an `Eof` where the header ends: what says which files a
/// the tree brings is [`Tokens::syntax`]. `lines`: `src`'s map, or `None` as for [`lex_stretch_for_spans`].
/// the tree ends it. That token is read, unless a brace has closed the tree, and is no part of it. `from` itself, if no token there can begin a tree.
/// What to tell where the lexer has `refused` something. Behind a slip in the header it may lack syntax that the file means to bring, so the parser's refusal of the slip goes first.
/// Where the tree of a `use` line that begins at byte `from` of `src` ends, for a reader of another language around it: the end of its last token. The first token that cannot go on with
/// Whether the header of `src` may declare a child, and whether it may have a line that is marked `pub`. It goes by the words with which lines begin at the file's column, and in doubt
fn end_here(out: &mut Tokens) {
fn lex_a_hosts(
fn the_first_fault(lx: &mut Lexer<'_>, slip: Option<usize>, refused: SyntaxError) -> SyntaxError {
impl Lexer<'_> {
impl Source for Pulled<'_, '_> {
impl<'l, 's> Pulled<'l, 's> {
pub(crate) fn lex_header(src: &str, guests: Guests<'_>) -> Result<Tokens, SyntaxError> {
pub(crate) fn lex_import_line(
pub(crate) fn lex_use_tree(
pub(crate) fn may_show_a_line(src: &str) -> [bool; 2] {
pub(crate) fn syntax_name_spelled(written: &str) -> String {
pub(crate) fn use_tree_end(src: &str, from: usize) -> Result<usize, SyntaxError> {
pub(super) fn read_a_file(lx: &mut Lexer<'_>) -> Result<(), SyntaxError> {
struct Pulled<'l, 's> {
struct Stop;
use crate::matter::parse::Wanted;
use crate::parse::use_tree::{self, Next, Source, Until};
use super::*;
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
