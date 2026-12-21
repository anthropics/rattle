// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parser (spec §2.3, grammar in Appendix A): hand-written recursive descent over the
//! laid-out token stream. It knows every keyword-headed form, all bracketing and binding
//! structure, and nothing about operators: between structure tokens it collects *application
//! sequences* of items for fixity resolution to shape later. Bracket groups are classified by
//! the punctuation at their top level (`,` makes a tuple; `=` a cofibration; `↦` a
//! system; `:` a binder; square brackets that are neither system nor cofibration hold a list), read from a table built in one pass per outermost group, which is
//! what keeps the descent deterministic without backtracking and linear in the file. The first
//! error stops the file (§1.2: layout makes recovery unreliable).

use crate::cst::*;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::habits::Slip;
use crate::matter::parse::{
    AfterTheLastStatement, BarGroup, Finding, MarksBefore, Note, NumeralReadAs, Wanted,
};
use crate::message::Place;
use crate::token::{
    Rw, TokIx, TokKind, Tokens, bad_part_near, looks_tight_bracket, may_hold_a_closer, segments,
};
use antt_terms::StackBudget;

mod found;
pub(crate) mod use_tree;
pub(crate) use found::{note_in_words, noting, quoted, token_of};

type PResult<T> = Result<T, SyntaxError>;

/// Parse a laid-out file. `stack` is the budget of the calling thread
/// (`antt_terms::with_large_stack` hands it to the session): the descent is as deep as the
/// program's nesting and is probed against it, so that text nested deeper than the thread can
/// follow is refused with a located `ResourceLimit` error rather than overflowing the stack —
/// `StackBudget::UNLIMITED` (tests on threads of unknown size) probes nothing.
pub fn parse(src: &str, toks: &Tokens, stack: StackBudget) -> PResult<Cst> {
    let mut p = Parser {
        src,
        toks,
        pos: 0,
        base: 0,
        tail_end: usize::MAX,
        groups: vec![None; toks.len()],
        cst: Cst::default(),
        stack,
        header: true,
        applied: None,
        blocks: Default::default(),
        open_blocks: 0,
        sections: (0, false),
    };
    p.file()?;
    if !p.blocks.is_empty() || p.sections.1 {
        (toks.in_blocks).get_or_init(|| p.cst.declared_in_blocks(src, toks).into());
    }
    Ok(p.cst)
}

/// Parse one term: `toks` is what [`crate::token::lex_stretch`] made of the stretch of `src` that
/// holds it, laid out ([`crate::layout::layout_term`]), and the term is all there is in it. The
/// tree names token `k` of `toks` as `base + k`: the number it has once `toks` is added to the stream
/// that the stretch was cut from ([`Tokens::grow`]).
pub(crate) fn parse_term(
    src: &str,
    toks: &Tokens,
    base: u32,
    stack: StackBudget,
) -> PResult<(Cst, ExprId)> {
    let mut p = Parser {
        src,
        toks,
        pos: 0,
        base,
        tail_end: usize::MAX,
        groups: vec![None; toks.len()],
        cst: Cst::default(),
        stack,
        header: false,
        applied: None,
        blocks: Default::default(),
        open_blocks: 0,
        sections: (0, false),
    };
    if p.at(TokKind::Eof) {
        return Err(p.expected(Wanted::ATerm));
    }
    let e = p.expr()?;
    if !p.at(TokKind::Eof) {
        return Err(p.expected(Wanted::EndOfTheTerm));
    }
    Ok((p.cst, e))
}

/// Parse the tree of one `use` line, what a file writes behind the word `use`: `toks` is what [`crate::token::lex_use_tree`] made of the stretch of `src` that holds it, and it is
/// all there is in it. The tree's token numbers are places in `toks`. (The stretch holds no `use` token, so `UseDecl::kw` is the tree's first token.)
pub(crate) fn parse_use_tree(src: &str, toks: &Tokens, stack: StackBudget) -> PResult<UseDecl> {
    let mut p = Parser {
        src,
        toks,
        pos: 0,
        base: 0,
        tail_end: usize::MAX,
        groups: vec![None; toks.len()],
        cst: Cst::default(),
        stack,
        header: false,
        applied: None,
        blocks: Default::default(),
        open_blocks: 0,
        sections: (0, false),
    };
    p.probe()?;
    // TODO: levels for a module in a host's text, whose level parameters have no name here
    if p.at(TokKind::LParen) {
        return Err(p.expected(Wanted::APath));
    }
    let use_tree::Read { tree, below, from } = use_tree::read(&mut p, false)?;
    if !p.at(TokKind::Eof) {
        return Err(p.expected(Wanted::EndOfTheUseLine));
    }
    Ok(UseDecl {
        kw: tree.span_tokens().0,
        tree,
        below,
        applied: None,
        in_the_body: false,
        from,
    })
}

/// Parse one whole import line with no marks: `toks` is what [`crate::token::lex_import_line`] made of it. The line is the tree's one declaration.
pub(crate) fn parse_import_line(src: &str, toks: &Tokens, stack: StackBudget) -> PResult<Cst> {
    let mut p = Parser {
        src,
        toks,
        pos: 0,
        base: 0,
        tail_end: usize::MAX,
        groups: vec![None; toks.len()],
        cst: Cst::default(),
        stack,
        header: true,
        applied: None,
        blocks: Default::default(),
        open_blocks: 0,
        sections: (0, false),
    };
    p.probe()?;
    if !p.at_rw(Rw::Use) && !p.at_rw(Rw::From) {
        return Err(p.expected(Wanted::FirstWordOfAnImportLine));
    }
    let line = p.use_decl()?;
    if !p.at(TokKind::Eof) {
        return Err(p.expected(Wanted::EndOfTheUseLine));
    }
    p.cst.push_decl(Decl::Use(line));
    Ok(p.cst)
}

/// Whether the name at place `at` begins `pattern abbrev` or `pattern unfoldable abbrev`. No other declaration begins so.
pub(crate) fn is_the_mark_pattern(src: &str, toks: &Tokens, at: usize) -> bool {
    let kind = |at: usize| toks.toks[at].kind;
    let next = at + 1 + usize::from(kind(at + 1) == TokKind::Rw(Rw::Unfoldable));
    kind(next) == TokKind::Rw(Rw::Abbreviation) && toks.written(src, TokIx(at as u32)) == "pattern"
}

/// Whether the name at place `at` is the mark `instance`: it begins a declaration, and another mark or a signature follows; or it stands between `let` and a pattern. Nothing else reads so.
pub(crate) fn is_the_mark_instance(src: &str, toks: &Tokens, at: usize) -> bool {
    let kind = |at: usize| toks.toks[at].kind;
    if at == 0 || toks.written(src, TokIx(at as u32)) != "instance" {
        return false;
    }
    match (kind(at - 1), kind(at + 1)) {
        (TokKind::Rw(Rw::Let), next) => !matches!(next, TokKind::Rw(Rw::Eq | Rw::Colon)),
        (before, TokKind::Rw(word)) => begins_after(before) && word.is_a_mark(),
        (before, TokKind::Name) if is_the_mark_pattern(src, toks, at + 1) => begins_after(before),
        (before, TokKind::Name) if begins_after(before) => {
            let ends = |k: TokKind| {
                use TokKind::{Eof, RBrace, VClose, VSep};
                matches!(
                    k,
                    RBrace | VSep | VClose | Eof | TokKind::Rw(Rw::Colon | Rw::Eq)
                )
            };
            let levels = (kind(at + 2) == TokKind::LBrace)
                .then(|| (at + 3..).find(|j| ends(kind(*j))))
                .flatten()
                .filter(|close| kind(*close) == TokKind::RBrace);
            kind(levels.map_or(at + 2, |close| close + 1)) == TokKind::Rw(Rw::Colon)
        }
        _ => false,
    }
}

/// Whether the name at place `at` begins the declaration `instances S = (…)` or `instances S = x`. Under the signature of a function of that name, or of an operator
/// with the part `instances` or `S`, the same words are a clause.
pub(crate) fn is_the_word_instances(src: &str, toks: &Tokens, at: usize) -> bool {
    use TokKind::{Eof, LBrace, LParen, Name, QName, RParen, VClose, VOpen, VSep};
    let kind = |at: usize| toks.toks.get(at).map_or(Eof, |it| it.kind);
    let text = |at: usize| toks.written(src, TokIx(at as u32));
    let shape = [Name, Name, TokKind::Rw(Rw::Eq)];
    if at == 0 || [at, at + 1, at + 2].map(kind) != shape || text(at) != "instances" {
        return false;
    }
    let mut open = 0;
    let last = (at + 3..).find(|&k| {
        open += i32::from(kind(k) == LParen) - i32::from(kind(k) == RParen);
        open <= 0 || kind(k) == Eof
    });
    let ends = last.is_some_and(|k| matches!(kind(k + 1), VSep | VClose | Eof));
    if !ends || !matches!(kind(at + 3), Name | QName | LParen) {
        return false;
    } else if !kind(at - 1).is_virtual() {
        return kind(at - 1) == TokKind::Rw(Rw::Pub) && at > 1 && kind(at - 2).is_virtual();
    }
    let mut depth = 0;
    for k in (0..at - 1).rev() {
        match kind(k) {
            VClose => depth += 1,
            VOpen if depth > 0 => depth -= 1,
            VOpen | VSep if depth == 0 && kind(at - 1) == VSep => {
                let a_mark = |j: &usize| {
                    matches!(kind(*j), TokKind::Rw(it) if it.is_a_mark())
                        || is_the_mark_instance(src, toks, *j)
                        || is_the_mark_pattern(src, toks, *j)
                };
                let first = (k + 1..at).find(|j| !a_mark(j)).unwrap_or(at);
                let levels = (kind(first + 1) == LBrace)
                    .then(|| (first..at).find(|&j| kind(j) == TokKind::RBrace));
                if kind(levels.flatten().unwrap_or(first) + 1) == TokKind::Rw(Rw::Colon) {
                    let name = text(first);
                    let is = |part: &str| {
                        let part = part.trim_matches(['«', '»']);
                        part == "instances"
                            || name.contains('◌') && part == text(at + 1).trim_matches(['«', '»'])
                    };
                    return !name.split('◌').any(is);
                }
                use Rw::{Data, From, Mod, Module, Mutual, Open, Record, Ruleset, Use};
                let ends = |it| {
                    matches!(
                        it,
                        Data | From | Mod | Module | Mutual | Open | Ruleset | Use
                    )
                };
                match kind(first) {
                    VOpen | Eof => return true,
                    TokKind::Rw(Record) if kind(first + 1) != LBrace => return true,
                    TokKind::Rw(it) if ends(it) => return true,
                    _ if kind(k) == VOpen => return true,
                    _ => {}
                }
            }
            _ => {}
        }
    }
    true
}

/// Whether a declaration, or what its marks stand before, can begin after a token of the kind `before`.
fn begins_after(before: TokKind) -> bool {
    before.is_virtual() || matches!(before, TokKind::Rw(word) if word.is_a_mark())
}

struct Parser<'a> {
    src: &'a str,
    toks: &'a Tokens,
    pos: usize,
    /// what the tree's token numbers are ahead of places in `toks` ([`parse_term`]; 0 for a file)
    base: u32,
    /// where the last λ, `let` or `do` that ended a sequence ended itself (a place in `toks`)
    tail_end: usize,
    /// for each opener token already scanned, what its group holds (`group` fills it)
    groups: Vec<Option<GroupScan>>,
    cst: Cst,
    /// probed by `expr`, `item`, `decl`, `cof_unary` and `level` — between them on every cycle
    /// of the grammar (see [`parse`])
    stack: StackBudget,
    /// the file's header is not over: so far every declaration was a `use`, `mod` or `module` line
    /// (docs/packaging.md §1.1). Only there do such lines stand
    header: bool,
    /// [`UseDecl::applied`] of the line that is being read
    applied: Option<crate::cst::Applied>,
    /// the named blocks so far
    blocks: crate::hash::TextSet<&'a str>,
    /// how many of them are open
    open_blocks: usize,
    /// how many `mod _` blocks are open, and whether one has had a line that applies nothing
    sections: (usize, bool),
}

/// `let lhs (: A)? = e`: the keyword, what it binds, the type if one is written, the `=`, the value.
type LetHead = (TokIx, LetLhs, Option<(TokIx, ExprId)>, TokIx, ExprId);

/// What a bracket group's top level contains, and where it closes.
#[derive(Default, Clone, Copy)]
struct GroupScan {
    close: usize,
    comma: bool,
    /// a `:` not belonging to a `let`
    colon: bool,
    /// an `=` not belonging to a `let`
    eq: bool,
    /// two names and a dot that is no λ's, as in `∀ i. φ`
    forall: bool,
    /// `∧` or `∨`
    sign: bool,
    /// a λ whose dot is still to come
    in_a_lambda: bool,
    mapsto: bool,
}

/// `kw Name {ℓ̄}? params : type where` — what `data` and `record` declarations share.
struct DeclHead {
    kw: TokIx,
    name: TokIx,
    levels: Option<LevelParams>,
    params: Vec<Binder>,
    colon: TokIx,
    ty: ExprId,
    where_kw: TokIx,
}

impl GroupScan {
    /// Of square brackets: a system `[ φ ↦ u | … ]` or the empty system `[ ]`.
    fn is_a_system(&self, open: usize) -> bool {
        self.mapsto || self.close == open + 1
    }

    /// Of square brackets where no binder stands: a list `[ a, b ]`.
    fn is_a_list(&self, open: usize) -> bool {
        !(self.is_a_system(open) || self.eq || self.forall)
    }
}

impl<'a> Parser<'a> {
    // ------------------------------------------------------------------ token access

    /// `Eof` past the last token.
    fn kind(&self, i: usize) -> TokKind {
        self.toks.toks.get(i).map_or(TokKind::Eof, |t| t.kind)
    }

    fn peek(&self) -> TokKind {
        self.kind(self.pos)
    }

    fn at(&self, k: TokKind) -> bool {
        self.peek() == k
    }

    fn at_rw(&self, r: Rw) -> bool {
        self.peek() == TokKind::Rw(r)
    }

    fn at_the_end_of_an_item(&self) -> bool {
        matches!(self.peek(), TokKind::VSep | TokKind::VClose | TokKind::Eof)
    }

    fn ix(&self) -> TokIx {
        TokIx(self.base + self.pos as u32)
    }

    /// The place in `toks` of a token that the tree names.
    fn pos_of(&self, t: TokIx) -> usize {
        (t.0 - self.base) as usize
    }

    fn bump(&mut self) -> TokIx {
        let t = self.ix();
        debug_assert!(self.peek() != TokKind::Eof, "bump past end of file");
        self.pos += 1;
        t
    }

    fn text(&self, i: usize) -> &'a str {
        self.toks.toks[i].span.text(self.src)
    }

    fn at_name_text(&self, s: &str) -> bool {
        self.peek() == TokKind::Name && self.text(self.pos) == s
    }

    /// An error at token `i`. When a name on that line, or among `context`, looks like a bracket
    /// written tight against its contents (`[i = 0 ↦ a]` lexes `[i` and `a]` as names), say so:
    /// it is the mistake the free-standing `[ | ]` design expects (Q8 of the surface page).
    /// And when a name before it has a part that is not a name, say that ([`bad_part_near`]).
    /// And when what stands there is written so in another language, say antt's way ([`Self::written_so_elsewhere`]).
    fn err_in(
        &self,
        i: usize,
        context: std::ops::Range<usize>,
        msg: impl Into<crate::message::Message>,
    ) -> SyntaxError {
        let mut message: crate::message::Message = msg.into();
        if !self.header
            && self.is_a_dot_before_a_brace(i)
            && found::asks(&message, found::Asked::SomethingElse)
        {
            message = crate::message::Message::of(Finding::GroupOutsideTheHeader);
        }
        let line = self.toks.toks[i].line;
        let on_line = (0..=i.min(self.toks.len() - 1))
            .rev()
            .take_while(|&j| self.toks.toks[j].line == line);
        let open = !context.is_empty() && self.kind(context.start) == TokKind::Rw(Rw::LBrack);
        let tight = on_line
            .chain(context)
            .filter(|&j| self.kind(j) == TokKind::Name)
            .map(|j| self.text(j))
            .find(|w| looks_tight_bracket(w) || open && may_hold_a_closer(w));
        if let Some(w) = tight {
            let name = found::quoted(w);
            found::noting(&mut message, Note::ReadAsOneName { name });
        }
        if let Some((at, name)) = bad_part_near(self.src, &self.toks.toks, i) {
            let name = found::quoted(name);
            found::noting(&mut message, Note::PartIsNoName { at, name });
        }
        let empty_parentheses = i > 0
            && (self.kind(i - 1), self.kind(i)) == (TokKind::LParen, TokKind::RParen)
            && found::asks(&message, found::Asked::AnExpression);
        let touch = |a: usize, b: usize| self.toks.toks[a].span.end == self.toks.toks[b].span.start;
        // (not in a pattern: left of a clause's `=`, or of a case's `↦`)
        let in_a_term = || {
            let before = (0..i).rev().map(|j| self.kind(j));
            let ends = |k: &TokKind| matches!(k, TokKind::Rw(Rw::Eq | Rw::Colon | Rw::MapsTo));
            let begins =
                |k: &TokKind| k.is_virtual() || matches!(k, TokKind::Rw(Rw::LBrack | Rw::Bar));
            (before.into_iter().find(|k| ends(k) || begins(k))).is_some_and(|k| ends(&k))
        };
        // (in a file, whose first token opens its block: a front end that hands over a term has its own words for `()`)
        let a_call = empty_parentheses
            && self.kind(0).is_virtual()
            && i > 1
            && touch(i - 2, i - 1)
            && in_a_term()
            && matches!(
                self.kind(i - 2),
                TokKind::Name | TokKind::QName | TokKind::ProjName
            );
        if a_call {
            let slip = Slip::EmptyParenthesesAfterAName;
            found::noting(&mut message, Note::SlipOfForm { slip });
        }
        let written = match empty_parentheses {
            true if a_call => None,
            true => Some("()").filter(|both| crate::habits::way(both).is_some()),
            false => self.written_so_elsewhere(i).map(|j| self.text(j)),
        };
        if let Some(written) = written {
            let written = found::quoted(written);
            found::noting(&mut message, Note::WrittenSoElsewhere { written });
        }
        // (`axiom` is reserved, and a text may still use it as a name. So where something else
        // was expected at the word, the refusal says how it is written as a name.)
        if let TokKind::Rw(word @ Rw::Axiom) = self.kind(i)
            && let Some(escaped) = word.escaped()
            && !message.finding().contains(&escaped)
            && found::asks(&message, found::Asked::SomethingElse)
        {
            found::noting(&mut message, Note::IfMeantAsAName { word });
        }
        if self.is_a_number(i) && found::asks(&message, found::Asked::AName) {
            let slip = Slip::BareNumber;
            found::noting(&mut message, Note::SlipOfForm { slip });
        }
        SyntaxError::parse(self.toks.toks[i].span, message)
    }

    /// Whether the group that opens at `open` is `(0 : A)` where a binder can stand: behind no term, and before a `→` or a `×`. The parser stands at its colon.
    fn binds_a_number(&self, open: usize) -> bool {
        let mut depth = 0;
        let close = (open..self.toks.len() - 1).find(|&j| {
            let k = self.kind(j);
            depth += i32::from(k.opens_bracket()) - i32::from(k.closes_bracket());
            depth == 0
        });
        let signs = |j: usize, more: &[Rw]| matches!(self.kind(j), TokKind::Rw(sign) if [Rw::Arrow, Rw::Times].contains(&sign) || more.contains(&sign));
        self.pos == open + 2
            && self.is_a_number(open + 1)
            && (open.checked_sub(1)).is_some_and(|j| signs(j, &[Rw::Colon, Rw::Eq]))
            && close.is_some_and(|j| signs(j + 1, &[]))
    }

    fn is_a_number(&self, i: usize) -> bool {
        matches!(self.kind(i), TokKind::Numeral(_) | TokKind::BigNumeral)
    }

    /// The token whose text, around an error at token `i`, says something in the manner of another language, of which [`crate::habits::way`] has antt's way. Looks at
    /// the token, then the declaration's first token (that first, if the token is the word right after it), then back through the declaration for an opener. A first token after which a
    /// `:` or `=` stands outside brackets is a name that the text declares. The way back ends at an `=`, before which a clause's own
    /// variables stand, and an opener with which the declaration breaks off has opened nothing.
    fn written_so_elsewhere(&self, i: usize) -> Option<usize> {
        use crate::habits::{way, way_of_an_opener};
        let before = || (0..i).rev().take_while(|&j| !self.kind(j).is_virtual());
        let declared = |first: usize| {
            let mut depth = 0;
            (first + 1..i).any(|j| {
                let k = self.kind(j);
                depth += i32::from(k.opens_bracket()) - i32::from(k.closes_bracket());
                depth == 0 && matches!(k, TokKind::Rw(Rw::Colon | Rw::Eq))
            })
        };
        // (a file's tokens begin with the one that opens its block, so `first` is 0 only in a term read alone, which is no declaration)
        let first = (before().last()).filter(|&first| first > 0 && !declared(first));
        let at_an_end = self.kind(i).is_virtual() || self.kind(i) == TokKind::Eof;
        // (`←` and `arith` are antt's own: near an error they are mostly in their place)
        let antts = |j: usize| matches!(self.text(j), "←" | "arith");
        let told = |j: usize| way(self.text(j)).filter(|_| !antts(j)).map(|_| j);
        // (in `open import M` the second word is the foreign one)
        let imports = |j: usize| [self.text(j), self.text(j + 1)] == ["open", "import"];
        let first = first.map(|j| j + usize::from(imports(j)));
        // (in `field fun : A` the second word is the text's own name)
        let a_word = self.text(i).starts_with(char::is_alphabetic);
        let leads = first.filter(|j| j + 1 == i && a_word).and_then(told);
        let near = leads.or_else(|| told(i)).or_else(|| first.and_then(told));
        near.or_else(|| {
            before()
                .take_while(|&j| self.kind(j) != TokKind::Rw(Rw::Eq))
                .filter(|&j| j + 1 < i || !at_an_end)
                .find(|&j| way_of_an_opener(self.text(j)).is_some())
        })
    }

    /// What a group `(e : A)`, after which the parser stops at the current token, may have been meant for, by where it stands in its
    /// declaration: right of a `=`, a term with its type; with neither a `:` nor a `=` outside brackets before it, a binder before the
    /// signature's colon, or, in a statement of a `do` block, which has no signature, a term with its type again. In a signature's type
    /// it is a binder as antt has them, and in a case's pattern it is neither. (Out of line, as [`Self::noting_a_slip`] is.)
    #[cold]
    #[inline(never)]
    fn slip_of_a_typed_group(&self) -> Option<Slip> {
        let begins = (0..self.pos)
            .rev()
            .take_while(|&j| !self.kind(j).is_virtual())
            .last()?;
        // (past a declaration's marks)
        let mark = |j: &usize| matches!(self.kind(*j), TokKind::Rw(word) if word.is_a_mark());
        let first = (begins..self.pos).find(|j| !mark(j))?;
        if self.kind(first) != TokKind::Name || self.at_rw(Rw::MapsTo) {
            return None;
        }
        // (the keyword of the block that the declaration or statement stands in)
        let mut closed = 0;
        let opener = (0..begins).rev().find(|&j| match self.kind(j) {
            TokKind::VClose => {
                closed += 1;
                false
            }
            TokKind::VOpen if closed > 0 => {
                closed -= 1;
                false
            }
            k => k == TokKind::VOpen,
        });
        let of_do = opener.is_some_and(|j| j > 0 && self.kind(j - 1) == TokKind::Rw(Rw::Do));
        let (mut depth, mut colon, mut eq) = (0, false, false);
        for j in first..self.pos {
            let k = self.kind(j);
            depth += i32::from(k.opens_bracket()) - i32::from(k.closes_bracket());
            colon |= depth == 0 && k == TokKind::Rw(Rw::Colon);
            eq |= depth == 0 && k == TokKind::Rw(Rw::Eq);
        }
        match (eq, colon) {
            (true, _) => Some(Slip::Ascription),
            (false, true) => None,
            (false, false) if of_do => Some(Slip::Ascription),
            (false, false) => Some(Slip::BindersBeforeTheColon),
        }
    }

    /// `e`, a refusal that the parser makes at the current token, with the hint for `slip`, unless it has a hint of
    /// [`Self::written_so_elsewhere`] already. (Out of line: its callers stand between two calls of `expr`, whose frames are to stay small.)
    #[cold]
    #[inline(never)]
    fn noting_a_slip(&self, slip: Slip, mut e: SyntaxError) -> SyntaxError {
        if self.written_so_elsewhere(self.pos).is_none() {
            found::noting(&mut e.message, Note::SlipOfForm { slip });
        }
        e
    }

    /// `e`, the refusal of the left side of a clause that begins at `start`, with the hint on copatterns if it stands at a projection.
    #[cold]
    #[inline(never)]
    fn noting_a_copattern(&self, start: usize, e: SyntaxError) -> SyntaxError {
        match (self.pos > start).then(|| self.kind(self.pos - 1)) {
            Some(TokKind::ProjName | TokKind::ProjNum(_)) => self.noting_a_slip(Slip::Copattern, e),
            _ => e,
        }
    }

    /// The refusal of binders with no `→` after them, with the hint for what the last group may have been meant for.
    #[cold]
    #[inline(never)]
    fn no_arrow_after_the_binders(&self) -> SyntaxError {
        let e = self.expected(Wanted::ArrowAfterTheBinders);
        if self.at(TokKind::LBrace) && self.kind(self.pos + 1) == TokKind::LBrace {
            return self.noting_a_slip(Slip::TwoBraces, e);
        }
        // (the last of them is `(x : A)`, not `{x : A}` or `[ φ ]`)
        let typed = self.pos > 0 && self.kind(self.pos - 1) == TokKind::RParen;
        match self.slip_of_a_typed_group().filter(|_| typed) {
            // (with something after it that could go on, the likelier slip is the arrow or the `×` that the refusal names)
            Some(Slip::Ascription) if self.item_start() => e,
            Some(slip) => self.noting_a_slip(slip, e),
            None => e,
        }
    }

    /// The refusal of a binder `(x : A)` in the middle of an expression with no `×` after it, with the hint for what it may have been meant for.
    #[cold]
    #[inline(never)]
    fn no_times_after_the_binder(&self) -> SyntaxError {
        let mut e = self.expected(Wanted::TimesAfterTheSigmaBinder);
        // (`Σ (x : A) , B`: the word stands right before the binder)
        let mut depth = 0;
        let opens = (0..self.pos).rev().find(|&j| {
            let k = self.kind(j);
            depth += i32::from(k.closes_bracket()) - i32::from(k.opens_bracket());
            depth == 0
        });
        if let Some(before) = opens.and_then(|j| j.checked_sub(1))
            && ["Σ", "Sigma"].contains(&self.text(before))
            && self.written_so_elsewhere(self.pos).is_none()
        {
            let written = found::quoted(self.text(before));
            found::noting(&mut e.message, Note::WrittenSoElsewhere { written });
            return e;
        }
        let slip = self.slip_of_a_typed_group();
        // (a term that is read alone begins at the first token, and is no declaration)
        let alone = (0..self.pos).all(|j| !self.kind(j).is_virtual());
        if self.at_rw(Rw::Arrow) && (alone || slip != Some(Slip::BindersBeforeTheColon)) {
            return self.noting_a_slip(Slip::FunctionTypeInTheMiddle, e);
        }
        match slip {
            Some(slip) => self.noting_a_slip(slip, e),
            None => e,
        }
    }

    /// The refusal of a `let`'s binding with no `in` after it, with the hint if a second binding or a type stands there.
    #[cold]
    #[inline(never)]
    fn no_in_after_a_let(&self) -> SyntaxError {
        let e = self.expected(Wanted::Word { word: Rw::In });
        match self.peek() {
            TokKind::Rw(Rw::Eq | Rw::Colon) | TokKind::Semi => {
                self.noting_a_slip(Slip::LetOfTwo, e)
            }
            k if k.is_virtual() || k == TokKind::Eof => self.noting_a_slip(Slip::LetWithNoIn, e),
            _ => e,
        }
    }

    /// `e`, with the hint if several names, with or without commas, and then a `:` stand from `start` on, or if a comma has cut an operator's name.
    #[cold]
    #[inline(never)]
    fn noting_several_names(&self, start: usize, e: SyntaxError) -> SyntaxError {
        // (`C[◌,◌]` is meant as one name)
        let cuts = |j: usize| {
            let (before, after) = (self.text(j - 1), self.text(j + 1));
            before.ends_with('◌') && after.starts_with('◌') && !after.ends_with('◌')
        };
        let listed = |&j: &usize| match self.kind(j) {
            TokKind::Name => !self.text(j).ends_with(':') && self.text(j) != "instance",
            TokKind::Comma => j > start && !cuts(j),
            _ => false,
        };
        let after = start + (start..self.toks.len()).take_while(listed).count();
        match self.kind(after) {
            TokKind::Rw(Rw::Colon) if after > start + 1 => {
                self.noting_a_slip(Slip::SeveralNamesBeforeAColon, e)
            }
            TokKind::Comma if after > start && cuts(after) => {
                self.noting_a_slip(Slip::CommaInAName, e)
            }
            _ => e,
        }
    }

    /// `e`, the refusal where the brace of `{x = e}` is to close, with the hint if a `;` or a `,` stands there.
    #[cold]
    #[inline(never)]
    fn noting_several_in_a_brace(&self, e: SyntaxError) -> SyntaxError {
        match matches!(self.peek(), TokKind::Semi | TokKind::Comma) {
            true => self.noting_a_slip(Slip::SeveralInABrace, e),
            false => e,
        }
    }

    /// `e`, the refusal of a reserved word where a λ's binder is wanted, with the hint if the word is `where`.
    #[cold]
    #[inline(never)]
    fn a_reserved_word_after_a_lambda(&self, e: SyntaxError) -> SyntaxError {
        match self.peek() {
            TokKind::Rw(Rw::Where) => self.noting_a_slip(Slip::BracesAfterALambda, e),
            _ => e,
        }
    }

    /// The refusal of what is no binder of a λ, at its `first` or a later place, with the hint if that is `()`.
    #[cold]
    #[inline(never)]
    fn no_lambda_binder(&self, first: bool) -> SyntaxError {
        let mut e = self.expected(match first {
            true => Wanted::ALambdaBinder,
            false => Wanted::ALambdaBinderOrTheDot,
        });
        if self.at(TokKind::LParen) && self.kind(self.pos + 1) == TokKind::RParen {
            let written = found::quoted("()");
            found::noting(&mut e.message, Note::WrittenSoElsewhere { written });
        }
        e
    }

    /// The kind of the first token from here on that `ends`, and of the one after it.
    fn next_that(&self, ends: impl Fn(TokKind) -> bool) -> (TokKind, TokKind) {
        let last = self.toks.len() - 1;
        let at = (self.pos..last)
            .find(|&j| ends(self.kind(j)))
            .unwrap_or(last);
        (self.kind(at), self.kind((at + 1).min(last)))
    }

    /// The name that is wanted inside the brackets that `open` opens: `in_braces`, if they are braces.
    fn name_in(&self, open: TokIx, in_braces: Wanted) -> Wanted {
        match self.kind(self.pos_of(open)) {
            TokKind::LInstance => Wanted::NameInInstanceBrackets,
            _ => in_braces,
        }
    }

    /// The refusal of a `{` or `⦃` among a λ's binders with no name after it. A brace gets a hint.
    #[cold]
    #[inline(never)]
    fn no_name_in_a_lambdas_brackets(&self, open: TokIx) -> SyntaxError {
        let e = self.expected_name(self.name_in(open, Wanted::NameOfAnImplicit));
        match self.kind(self.pos_of(open)) {
            TokKind::LBrace if !self.at_a_second_brace() => {
                self.noting_a_slip(Slip::BracesAfterALambda, e)
            }
            _ => e,
        }
    }

    /// `e`, the refusal of what stands where a λ's binder is to close, with the hint if it began with `⦃`. (A brace's: [`Self::not_closed`].)
    #[cold]
    #[inline(never)]
    fn in_a_lambdas_brackets(&self, open: TokIx, e: SyntaxError) -> SyntaxError {
        match self.kind(self.pos_of(open)) {
            TokKind::LInstance => self.noting_a_slip(Slip::InstanceBracketsAfterALambda, e),
            _ => e,
        }
    }

    /// `e`, a refusal in the head of the `data` or `record` declaration that began with `kw`, with the hint if a `data`'s head stops at `=` or `where`.
    #[cold]
    #[inline(never)]
    fn in_a_head(&self, kw: TokIx, e: SyntaxError) -> SyntaxError {
        match (self.kind(self.pos_of(kw)), self.peek()) {
            (TokKind::Rw(Rw::Data), TokKind::Rw(Rw::Eq | Rw::Where)) => {
                self.noting_a_slip(Slip::DataWithNoType, e)
            }
            _ => e,
        }
    }

    fn err(&self, i: usize, msg: impl Into<crate::message::Message>) -> SyntaxError {
        self.err_in(i, 0..0, msg)
    }

    /// The error for the numeral at the current token, too large for `u32`, where `what` is wanted.
    #[cold]
    #[inline(never)]
    fn too_large(&self, what: NumeralReadAs) -> SyntaxError {
        let finding = Finding::NumeralTooLargeFor {
            numeral: self.token(self.pos),
            read_as: what,
        };
        self.finds(self.pos, move |_| finding)
    }

    /// [`Parser::expected`] where what is expected is a NAME that may be written escaped (so not
    /// an operator on a fixity line): for a reserved word found there, the error
    /// also says how to write it as a name.
    #[cold]
    #[inline(never)]
    fn expected_name(&self, what: Wanted) -> SyntaxError {
        match self.kind(self.pos) {
            TokKind::Rw(rw) if rw.escaped().is_some() => {
                let finding = Finding::ExpectedAndFound {
                    expected: what,
                    found: self.token(self.pos),
                    as_a_name: Some(rw),
                };
                self.finds(self.pos, move |_| finding)
            }
            _ => self.expected(what),
        }
    }

    #[cold]
    #[inline(never)]
    fn expected(&self, what: Wanted) -> SyntaxError {
        if self.at_rw(Rw::Rest) {
            return self.finds(self.pos, |_| Finding::RestOutOfPlace);
        }
        // (A reserved word gets no note here: the words turn up in ordinary syntax errors, and it would be
        // noise. Where a name is expected: `expected_name`.)
        // (No instance argument stands in a record's braces or in a list of names.)
        let names = [Wanted::AFieldName, Wanted::AFieldOfTheRecord, Wanted::APath];
        let two_braces = self.at_a_second_brace() && !names.contains(&what);
        // (where a binder or its colon is wanted, and a name close by ends in one)
        let binds = matches!(
            what,
            Wanted::Word { word: Rw::Colon }
                | Wanted::ABraceGroupOfArguments
                | Wanted::ALambdaBinder
                | Wanted::ALambdaBinderOrTheDot
        );
        let near = self.pos.saturating_sub(3)..(self.pos + 2).min(self.toks.len());
        let tight =
            binds && { near }.any(|j| self.kind(j) == TokKind::Name && self.text(j).ends_with(':'));
        let finding = Finding::ExpectedAndFound {
            expected: what,
            found: self.token(self.pos),
            as_a_name: None,
        };
        let e = self.finds(self.pos, move |_| finding);
        match two_braces {
            true => self.noting_a_slip(Slip::TwoBraces, e),
            false if tight => self.noting_a_slip(Slip::ColonSetTight, e),
            false => e,
        }
    }

    /// The parser stands at the second brace of `{{`.
    fn at_a_second_brace(&self) -> bool {
        self.at(TokKind::LBrace) && self.pos > 0 && self.kind(self.pos - 1) == TokKind::LBrace
    }

    /// Refuse to descend further when the thread's stack is past its budget: the located
    /// `ResourceLimit` error at the current token. One compare on the hot path.
    #[inline]
    fn probe(&self) -> PResult<()> {
        if self.stack.exhausted() {
            return Err(self.too_deep());
        }
        Ok(())
    }

    /// `Err` of [`Self::too_deep`], as a [`PResult`] of any type, so that the caller's frame needs no slot for the error.
    #[cold]
    #[inline(never)]
    fn too_deep_for<T>(&self) -> PResult<T> {
        Err(self.too_deep())
    }

    #[cold]
    #[inline(never)]
    fn too_deep(&self) -> SyntaxError {
        let i = self.pos.min(self.toks.toks.len().saturating_sub(1));
        SyntaxError::too_deep(self.toks.toks[i].span, self.stack.bytes())
    }

    fn expect(&mut self, k: TokKind, what: Wanted) -> PResult<TokIx> {
        if self.peek() == k {
            Ok(self.bump())
        } else {
            Err(self.expected(what))
        }
    }

    /// Whether token `i` is a dot with a brace right after it. Only a `use` line and the list of an `open` line take one.
    fn is_a_dot_before_a_brace(&self, i: usize) -> bool {
        let dot = &self.toks.toks[i];
        dot.kind == TokKind::Dot && self.src[dot.span.end as usize..].starts_with('{')
    }

    /// Reads the dot that ends a binder, and refuses one with a brace right after it.
    fn binder_dot(&mut self, what: Wanted) -> PResult<TokIx> {
        match self.is_a_dot_before_a_brace(self.pos) {
            true => Err(self.expected(what)),
            false => self.expect(TokKind::Dot, what),
        }
    }

    /// Reads a name on a line of the header, or a path if `dotted`. Refuses a dotted name that begins `package`: that word stands only right behind `use`, where the lexer has taken it off the token.
    fn name_in_the_header(&mut self, what: Wanted, dotted: bool) -> PResult<TokIx> {
        let mut parts = segments(self.src, self.toks.toks[self.pos].span);
        match self.peek() {
            TokKind::QName if parts.next().map(|s| s.kind) == Some(TokKind::Rw(Rw::Package)) => {
                Err(self.finds(self.pos, |_| Finding::PackageElsewhereInAHeader))
            }
            TokKind::QName if dotted => Ok(self.bump()),
            _ => self.expect_name(what),
        }
    }

    fn expect_rw(&mut self, r: Rw) -> PResult<TokIx> {
        self.expect(TokKind::Rw(r), Wanted::Word { word: r })
    }

    fn expect_name(&mut self, what: Wanted) -> PResult<TokIx> {
        match self.peek() {
            TokKind::Name => Ok(self.bump()),
            _ => Err(self.expected_name(what)),
        }
    }

    /// A label in the braces of `record { … }`: a name, or a numeral in plain digits, `0`, `12`. (A number has one spelling as a label, as in core text.)
    fn label(&mut self) -> PResult<TokIx> {
        match self.peek() {
            TokKind::Numeral(n) if self.text(self.pos) == n.to_string() => Ok(self.bump()),
            _ => self.expect_name(Wanted::AFieldName),
        }
    }

    /// `as x` behind the label of a field of a record type, if it is next.
    fn field_alias(&mut self) -> PResult<Option<(TokIx, TokIx)>> {
        match self.at_rw(Rw::As) {
            true => Ok(Some((
                self.bump(),
                self.expect_name(Wanted::BinderOfAField)?,
            ))),
            false => Ok(None),
        }
    }

    /// Close the group opened at token `open`: the closer must be next.
    fn close(&mut self, open: TokIx) -> PResult<TokIx> {
        let want = self.kind(self.pos_of(open)).closer().expect("an opener");
        if self.peek() == want {
            Ok(self.bump())
        } else {
            Err(self.not_closed(open, want))
        }
    }

    /// [`Self::close`]'s refusal, with the hint for what stands where the closer is wanted. (Out of line: `close`'s callers go as deep as the
    /// text is nested, and what a refusal needs is to be in no frame of theirs.)
    #[cold]
    #[inline(never)]
    fn not_closed(&self, open: TokIx, want: TokKind) -> SyntaxError {
        if self.at_rw(Rw::Rest) {
            return self.finds(self.pos, |_| Finding::RestOutOfPlace);
        }
        let o = &self.toks.toks[self.pos_of(open)];
        let before = self.pos_of(open).checked_sub(1).map(|j| self.kind(j));
        let slip = match (before, self.kind(self.pos_of(open)), self.peek()) {
            // (the group is still open here, so what stands in it is passed over as inside a bracket)
            (_, TokKind::LParen, TokKind::Rw(Rw::Colon)) => {
                match self.binds_a_number(self.pos_of(open)) {
                    true => Some(Slip::BareNumber),
                    false => (self.slip_of_a_typed_group()).filter(|s| *s == Slip::Ascription),
                }
            }
            (Some(TokKind::Rw(Rw::Lambda)), TokKind::LBrace, _) => Some(Slip::BracesAfterALambda),
            (_, TokKind::LParen, TokKind::Rw(Rw::Bar)) => {
                let ends = |k| matches!(k, TokKind::RParen | TokKind::Rw(Rw::MapsTo | Rw::Eq));
                (self.next_that(|k| ends(k) || k.is_virtual()).0 == TokKind::RParen)
                    .then_some(Slip::OrPattern)
            }
            _ => None,
        };
        let finding = Finding::GroupNotClosed {
            closer: found::token_of(want, ""),
            opener: self.token(self.pos_of(open)),
            opened_at: Place::of(o),
            found: self.token(self.pos),
        };
        // (a name may have taken the `]`, lines above)
        let inside = match want {
            TokKind::Rw(Rw::RBrack) => self.pos_of(open)..self.pos,
            _ => 0..0,
        };
        let e = self.finds_in(self.pos, inside, move |_| finding);
        match slip {
            Some(slip) => self.noting_a_slip(slip, e),
            None => e,
        }
    }

    /// The bracket group opening at `open`: where it closes and what punctuation its top level
    /// holds. The first request for a group scans to its closer once, recording every group
    /// nested inside on the way, so each token is scanned once per outermost group.
    fn group(&mut self, open: usize) -> PResult<GroupScan> {
        if let Some(g) = self.groups[open] {
            return Ok(g);
        }
        // (opener index, what its top level holds so far, `let`s awaiting their `=`)
        let mut stack: Vec<(usize, GroupScan, u32)> = vec![(open, GroupScan::default(), 0)];
        let mut i = open + 1;
        loop {
            let k = self.kind(i);
            // a `do` block inside the group: what it holds is not at the group's top level. (The
            // layout pass ends it before the closer of the bracket that it was opened in.)
            let in_a_block = self.kind(stack.last().expect("nonempty").0) == TokKind::VOpen;
            match k {
                TokKind::VOpen => stack.push((i, GroupScan::default(), 0)),
                TokKind::VClose if in_a_block => {
                    stack.pop();
                }
                _ => {}
            }
            if k == TokKind::VOpen || (k.is_virtual() && in_a_block) {
                i += 1;
                continue;
            }
            if k.is_virtual() || k == TokKind::Eof {
                let (o, _, _) = *stack.last().expect("nonempty");
                let ot = &self.toks.toks[o];
                return Err(
                    self.finds_in(i, o..i, move |this| Finding::GroupNeverClosed {
                        opener: this.token(o),
                        opened_at: Place::of(ot),
                        reached: this.token(i),
                    }),
                );
            }
            if k.opens_bracket() {
                stack.push((i, GroupScan::default(), 0));
            } else if k.closes_bracket() {
                let (o, mut scan, _) = stack.pop().expect("nonempty while scanning");
                let want = self.kind(o).closer().expect("an opener");
                if k != want {
                    return Err(
                        self.finds(i, move |this| Finding::GroupClosedByAnotherCloser {
                            closer: found::token_of(want, ""),
                            found: this.token(i),
                        }),
                    );
                }
                scan.close = i;
                self.groups[o] = Some(scan);
                if stack.is_empty() {
                    return Ok(scan);
                }
            } else {
                let (_, scan, lets) = stack.last_mut().expect("nonempty");
                match k {
                    TokKind::Comma => scan.comma = true,
                    // a `let x : A = …` owns the `:` and `=` that follow it
                    TokKind::Rw(Rw::Colon) if *lets == 0 => scan.colon = true,
                    TokKind::Rw(Rw::Let) => *lets += 1,
                    TokKind::Rw(Rw::Eq) if *lets > 0 => *lets -= 1,
                    TokKind::Rw(Rw::Eq) => scan.eq = true,
                    TokKind::Name => scan.sign |= self.is_a_sign(i),
                    TokKind::Rw(Rw::Lambda) => scan.in_a_lambda = true,
                    TokKind::Dot if std::mem::take(&mut scan.in_a_lambda) => {}
                    TokKind::Dot => scan.forall |= i >= 2 && self.binds_a_dimension(i - 2),
                    TokKind::Rw(Rw::MapsTo) => scan.mapsto = true,
                    _ => {}
                }
            }
            i += 1;
        }
    }

    // ------------------------------------------------------------------ blocks and declarations

    fn file(&mut self) -> PResult<()> {
        let open = self.expect(TokKind::VOpen, Wanted::StartOfTheFile)?;
        let block = self.block_items(open, |p| p.decl())?;
        self.cst.file = block.items;
        self.lines_alone_beside_two_dots()?;
        self.under_the_module_line()?;
        if !self.at(TokKind::Eof) {
            return Err(self.expected(Wanted::EndOfFile));
        }
        Ok(())
    }

    /// A file with a line `use (a.b ..)` has no names for its parameters, so nothing in it may take them.
    fn lines_alone_beside_two_dots(&self) -> PResult<()> {
        let cst = &self.cst;
        let rest = cst.decls.iter().find_map(|d| match d {
            Decl::Use(line) => line.applied.as_ref()?.rest,
            _ => None,
        });
        let takes_them = |d: &DeclId| {
            let mut d = cst.decl(*d);
            while let Decl::Marked { inner, .. } = d {
                d = cst.decl(*inner);
            }
            match d {
                Decl::Use(line) => line.applied.as_ref().is_some_and(|it| !it.names_nothing()),
                Decl::Module {
                    levels: None,
                    params,
                    ..
                } if d.is_the_module_line() => !params.is_empty(),
                _ => !d.is_of_the_header(),
            }
        };
        match rest.filter(|_| cst.file.iter().any(takes_them)) {
            Some(rest) => Err(self.finds(self.pos_of(rest), |_| Finding::TwoDotsBesideMore)),
            None => Ok(()),
        }
    }

    /// Makes the file's declarations the body of its `module` line, if it has one, and puts that line behind the others of the header.
    fn under_the_module_line(&mut self) -> PResult<()> {
        let cst = &self.cst;
        let is_the_line = |d: &DeclId| cst.decl(*d).is_the_module_line();
        let mut lines = cst.file.iter().filter(|d| is_the_line(d));
        let Some(&line) = lines.next() else {
            return Ok(());
        };
        if let Some(second) = lines.next() {
            let at = self.pos_of(cst.first_of_a_decl(*second));
            return Err(self.finds(at, |_| Finding::SecondModuleLine));
        }
        let of_the_header = |d: &DeclId| {
            let mut d = *d;
            while let Decl::Marked { inner, .. } = cst.decl(d) {
                d = *inner;
            }
            cst.decl(d).is_of_the_header()
        };
        let others = cst.file.iter().filter(|d| **d != line);
        let (mut header, declarations): (Vec<_>, Vec<_>) = others.partition(|d| of_the_header(d));
        header.push(line);
        self.cst.file = header;
        if let Decl::Module { body, .. } = self.cst.decl_mut(line) {
            body.items = declarations;
        }
        Ok(())
    }

    /// Items of a layout block whose `VOpen` has been consumed (`kw` is the keyword, or the
    /// `VOpen` itself for the file).
    fn block_items<T>(
        &mut self,
        kw: TokIx,
        mut item: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Block<T>> {
        let mut items = Vec::new();
        if self.at(TokKind::VClose) {
            self.bump();
            return Ok(Block { kw, items });
        }
        let of_do = self.kind(self.pos_of(kw)) == TokKind::Rw(Rw::Do);
        loop {
            let start_line = self.toks.toks[self.pos].line;
            items.push(item(self)?);
            match self.peek() {
                TokKind::VSep => {
                    self.bump();
                }
                // between two statements. (A record's `;` never comes here: the layout pass has ended
                // the block before it, §2.2 (6).)
                TokKind::Semi if of_do => {
                    self.bump();
                    if matches!(self.peek(), TokKind::Semi | TokKind::VSep | TokKind::VClose) {
                        return Err(self.lone_semi(self.pos - 1, true));
                    }
                }
                TokKind::VClose => {
                    self.bump();
                    return Ok(Block { kw, items });
                }
                _ if of_do => return Err(self.cannot_go_on(true, start_line)),
                _ => return Err(self.noting_an_instance(self.cannot_go_on(false, start_line))),
            }
        }
    }

    /// `e`, with the hint on `instance` if the item in hand begins with that word, and it stands alone on its line or the item stops at a `where` or a name.
    #[cold]
    #[inline(never)]
    fn noting_an_instance(&self, e: SyntaxError) -> SyntaxError {
        let before = (0..self.pos)
            .rev()
            .take_while(|&j| !self.kind(j).is_virtual());
        let slip = |first: usize| {
            self.text(first) == "instance"
                && (self.toks.toks[first].line < self.toks.toks[first + 1].line
                    || matches!(self.peek(), TokKind::Rw(Rw::Where) | TokKind::Name))
        };
        match before.last().is_some_and(slip) {
            true => self.noting_a_slip(Slip::InstanceOfAnotherForm, e),
            false => e,
        }
    }

    /// [`Self::block_items`]'s refusal of the current token, which neither parts two items nor ends the block. `start_line`: where the item
    /// before it began.
    #[cold]
    #[inline(never)]
    fn cannot_go_on(&self, of_do: bool, start_line: u32) -> SyntaxError {
        let k = self.peek();
        // a stray token on the declaration's first line cannot be an indentation slip; on a
        // later line the likelier story is a mis-indented new declaration or continuation
        let same_line = self.toks.toks[self.pos].line == start_line;
        if same_line {
            // (what a sign of antt's own, so placed, may have meant: in a signature or a clause, which begin with
            // a name, and not beside a hint of `err_in`)
            let begins_with_a_name = (0..self.pos)
                .rev()
                .take_while(|&j| !self.kind(j).is_virtual())
                .last()
                .is_some_and(|first| self.kind(first) == TokKind::Name);
            let stray = crate::habits::way_of_a_stray(self.text(self.pos))
                .filter(|_| !of_do && begins_with_a_name)
                .filter(|_| self.written_so_elsewhere(self.pos).is_none())
                .filter(|_| !looks_tight_bracket(self.text(self.pos - 1)))
                .map(|_| Note::StraySign {
                    sign: found::quoted(self.text(self.pos)),
                });
            return self.finds_noting(
                self.pos,
                move |this| Finding::CannotContinue {
                    found: this.token(this.pos),
                    in_a_do_block: of_do,
                },
                stray,
            );
        }
        let line = self.toks.toks[self.pos].line;
        let first_on_line = (0..=self.pos)
            .rev()
            .take_while(|&j| self.toks.toks[j].line == line)
            .last()
            .unwrap_or(self.pos);
        let e = self.finds(first_on_line, move |this| {
            Finding::LineReadAsAContinuation {
                found: this.token(this.pos),
                in_a_do_block: of_do,
            }
        });
        // (a bar that begins the line, and no case of a system or an `elim` whose bracket was closed too soon)
        let a_case = (self.pos..self.toks.len())
            .take_while(|&j| self.toks.toks[j].line == line)
            .any(|j| self.kind(j) == TokKind::Rw(Rw::MapsTo));
        match k {
            TokKind::Rw(Rw::Bar) if !of_do && self.pos == first_on_line && !a_case => {
                self.noting_a_slip(Slip::LeadingBar, e)
            }
            _ => e,
        }
    }

    /// A layout keyword was just consumed as `kw`; parse its block.
    fn block<T>(
        &mut self,
        kw: TokIx,
        item: impl FnMut(&mut Self) -> PResult<T>,
    ) -> PResult<Block<T>> {
        self.expect(TokKind::VOpen, Wanted::ABlock)?;
        self.block_items(kw, item)
    }

    /// The declarations of a `mutual` block: at least one.
    fn nonempty_block(&mut self, kw: TokIx) -> PResult<Block<DeclId>> {
        let block = self.block(kw, |p| p.decl())?;
        if block.items.is_empty() {
            return Err(self.finds(self.pos_of(kw), move |_| {
                Finding::MutualBlockWithNoDeclaration
            }));
        }
        Ok(block)
    }

    fn decl(&mut self) -> PResult<DeclId> {
        // `where` blocks and modules nest declarations
        self.probe()?;
        let below_a_block = self.open_blocks == 0 && !self.blocks.is_empty();
        self.header &= self.header_line_ahead() && (!below_a_block || self.a_named_block_ahead());
        let d = match self.peek() {
            TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr) => Decl::Fixity(self.fixity()?),
            TokKind::Rw(Rw::Data) => Decl::Data(self.data()?),
            TokKind::Rw(Rw::Record) if !self.at_a_records_pattern() => Decl::Record(self.record()?),
            TokKind::Rw(Rw::Mutual) => {
                let kw = self.bump();
                Decl::Mutual(self.nonempty_block(kw)?)
            }
            // TODO: delete this word, once the texts say `mod`
            TokKind::Rw(Rw::Module) => self.module()?,
            TokKind::Rw(Rw::Mod) if self.header && self.the_files_line_at(self.pos) => {
                self.the_files_line()?
            }
            TokKind::Rw(Rw::Mod) if self.kind(self.pos + 1) == TokKind::Rw(Rw::Underscore) => {
                self.module()?
            }
            TokKind::Rw(Rw::Open) => Decl::Open(self.open_decl()?),
            // (the layout pass has opened a block after it, so the arm below does not see its `:`)
            TokKind::Rw(Rw::Do) => {
                return Err(self.finds(self.pos, move |_| Finding::DeclarationBeginsWithDo));
            }
            // a reserved word where a declaration's name stands (`use : T`, `pub : T`): say so,
            // rather than what the word's own grammar makes of the `:`
            // (`sig_ahead` scans a brace group after the word; if that group is broken, let the
            // word's own grammar report it as before — `Type {` wants "expected a universe level")
            TokKind::Rw(rw)
                if rw.is_wordlike()
                    && rw != Rw::Underscore
                    && self.sig_ahead().unwrap_or(false) =>
            {
                return Err(
                    self.finds(self.pos, move |_| Finding::ReservedWordDeclared {
                        word: rw,
                    }),
                );
            }
            TokKind::Rw(Rw::Mod) if self.a_named_block_at(self.pos) => {
                let (at, block) = (self.pos + 2, self.named_block());
                block.map_err(|e| self.unless_in_braces(at, e))?
            }
            TokKind::Rw(Rw::Mod) if self.kind(self.pos + 2) == TokKind::Rw(Rw::Eq) => {
                return Err(self.finds(self.pos + 2, |_| Finding::ModWithAnEqualsSign));
            }
            TokKind::Rw(Rw::Mod)
                if self.kind(self.pos + 1) == TokKind::QName
                    && let next = self.kind(self.pos + 2)
                    && (next == TokKind::Rw(Rw::Where) || next.opens_bracket()) =>
            {
                return Err(self.finds(self.pos + 1, |_| Finding::NamedBlockWithADottedName));
            }
            TokKind::Rw(Rw::Mod)
                if !self.header && matches!(self.kind(self.pos + 1), TokKind::Rw(_)) =>
            {
                return Err(self.finds(self.pos + 1, |_| Finding::NamedBlockWithNoName));
            }
            TokKind::Rw(line @ (Rw::Use | Rw::From | Rw::Mod))
                if line == Rw::Mod && (!self.header || self.open_blocks > 0)
                    || !self.header && !self.a_line_among_declarations() =>
            {
                let below = self.block_below().filter(|_| line != Rw::Mod);
                return Err(self.finds(self.pos, move |_| match below {
                    Some(line) => Finding::UseAboveItsBlock { line },
                    None => Finding::HeaderLineBelowADeclaration { line },
                }));
            }
            TokKind::Rw(Rw::Use | Rw::From) => Decl::Use(self.use_decl()?),
            TokKind::Rw(Rw::Mod) => {
                let kw = self.bump();
                let name = self.name_in_the_header(Wanted::NameOfAChildModule, false)?;
                Decl::Mod { kw, name }
            }
            TokKind::Rw(word) if word.is_a_mark() => self.marked()?,
            TokKind::Name if self.at_the_mark_instance() => self.instance()?,
            TokKind::Name if self.at_the_mark_pattern() => Decl::Marked {
                kw: self.bump(),
                mark: Mark::Pattern,
                inner: self.decl()?,
            },
            word if word == TokKind::Rw(Rw::Ruleset)
                || is_the_word_instances(self.src, self.toks, self.pos) =>
            {
                let kw = self.bump();
                let name = self.expect_name(Wanted::NameOfASet)?;
                let eq = self.expect_rw(Rw::Eq)?;
                let list = self.atom()?;
                Decl::Ruleset { kw, name, eq, list }
            }
            TokKind::Rw(Rw::Unfolding) if self.at_a_bundle() => self.bundle()?,
            TokKind::Rw(Rw::Unfolding) => {
                let kw = self.bump();
                let mut names = Vec::new();
                while matches!(self.peek(), TokKind::Name | TokKind::QName) {
                    names.push(self.bump());
                }
                if names.is_empty() {
                    return Err(self.expected(Wanted::NamesOfTheDefinitionsToUnfold));
                }
                if !matches!(self.peek(), TokKind::VSep | TokKind::VClose | TokKind::Eof) {
                    return Err(self.finds(self.pos, move |this| {
                        Finding::UnfoldingTakesOnlyNames {
                            found: this.token(this.pos),
                        }
                    }));
                }
                Decl::Unfolding { kw, names }
            }
            // `sig ::= Name {ℓ̄}? ':' …`; a clause never has `:` second (nor a brace group of bare
            // names before one), and may begin with any item: `(x ∷ xs) ++ ys = …`, `[] ++ ys = …`
            TokKind::Name if self.sig_ahead()? => self.sig()?,
            TokKind::QName
            | TokKind::Numeral(_)
            | TokKind::BigNumeral
            | TokKind::Rw(Rw::Underscore)
                if self.sig_ahead()? =>
            {
                return Err(
                    self.finds(self.pos, move |this| Finding::SignatureOfNoPlainName {
                        found: this.token(this.pos),
                    }),
                );
            }
            _ if self.item_start() => self.def()?,
            TokKind::Rw(Rw::Bar) => {
                return Err(
                    self.noting_a_slip(Slip::LeadingBar, self.expected(Wanted::ADeclaration))
                );
            }
            _ => return Err(self.expected(Wanted::ADeclaration)),
        };
        Ok(self.cst.push_decl(d))
    }

    /// A declaration inside a `where` block: fixities, `open` lines, signatures and definitions only
    /// (spec §4.12; D3: no `data`/`record` there).
    fn where_decl(&mut self) -> PResult<DeclId> {
        self.probe()?;
        // (the one mark that a `where` block takes)
        let instance = (self.at_the_mark_instance()).then(|| self.bump());
        if self.at(TokKind::Name) && self.at_the_mark_pattern() {
            self.bump();
        }
        if let TokKind::Rw(
            r @ (Rw::Data
            | Rw::Record
            | Rw::Mutual
            | Rw::Module
            | Rw::Use
            | Rw::From
            | Rw::Mod
            | Rw::Pub
            | Rw::Unfoldable
            | Rw::Abbreviation
            | Rw::Axiom
            | Rw::Ruleset
            | Rw::Unfolding),
        ) = self.peek()
            && !self.at_a_records_pattern()
            // (`unfolding : T` declares the word as a name: `decl`'s arm on reserved words says so)
            && !(matches!(
                r,
                Rw::Unfolding
                    | Rw::Use
                    | Rw::Mod
                    | Rw::Pub
                    | Rw::Unfoldable
                    | Rw::Abbreviation
                    | Rw::Axiom
            ) && self.sig_ahead().unwrap_or(false))
        {
            return Err(self.finds(self.pos, move |_| Finding::NotInAWhereBlock { word: r }));
        }
        let inner = match is_the_word_instances(self.src, self.toks, self.pos) {
            true => self.def().map(|it| self.cst.push_decl(it))?,
            false => self.decl()?,
        };
        Ok(match instance {
            Some(kw) => {
                let mark = Mark::Instance;
                self.cst.push_decl(Decl::Marked { kw, mark, inner })
            }
            None => inner,
        })
    }

    fn fixity(&mut self) -> PResult<Fixity> {
        let assoc = match self.peek() {
            TokKind::Rw(Rw::Infix) => Assoc::Non,
            TokKind::Rw(Rw::Infixl) => Assoc::Left,
            _ => Assoc::Right,
        };
        let kw = self.bump();
        let level = match self.peek() {
            TokKind::Numeral(_) => self.bump(),
            TokKind::BigNumeral => return Err(self.too_large(NumeralReadAs::APrecedenceLevel)),
            _ => return Err(self.expected(Wanted::APrecedenceLevel)),
        };
        let mut names = Vec::new();
        while self.at(TokKind::Name) {
            names.push(self.bump());
        }
        if names.is_empty() {
            return Err(self.expected(Wanted::OperatorNamesOfAFixity));
        }
        Ok(Fixity {
            kw,
            assoc,
            level,
            names,
        })
    }

    /// `{ℓ ℓ'}`: a brace group holding only names — after a data type's, record's, module's or
    /// definition's name. A brace group with `:` or `=` inside is not one.
    fn level_params(&mut self) -> PResult<Option<LevelParams>> {
        if !self.at(TokKind::LBrace) {
            return Ok(None);
        }
        let scan = self.group(self.pos)?;
        if scan.colon || scan.eq {
            return Ok(None);
        }
        let open = self.bump();
        let (mut names, mut bounds) = (Vec::new(), Vec::new());
        while (self.at(TokKind::Name) && !self.at_name_text("≥")) || self.at(TokKind::LParen) {
            let opened = self.at(TokKind::LParen).then(|| self.bump());
            let name = self.expect_name(Wanted::LevelParameterNames)?;
            names.push(name);
            if opened.is_some() || (names.len() == 1 && self.at_name_text("≥")) {
                if !self.at_name_text("≥") {
                    return Err(self.expected(Wanted::LevelParameterNames));
                }
                self.bump();
                let least = self.level()?;
                self.cst.bounds.push((name, least.clone()));
                let parentheses = match opened {
                    Some(opened) => Some((opened, self.close(opened)?)),
                    None => None,
                };
                bounds.push(LevelBound {
                    name,
                    least,
                    parentheses,
                });
                if opened.is_none() {
                    break;
                }
            }
        }
        if names.is_empty() || !self.at(TokKind::RBrace) {
            return Err(self.expected(Wanted::LevelParameterNames));
        }
        let close = self.close(open)?;
        Ok(Some(LevelParams {
            open,
            names,
            bounds,
            close,
        }))
    }

    /// Binders up to (not including) the token `stop`.
    fn telescope(&mut self, stop: Rw) -> PResult<Vec<Binder>> {
        let mut tele = Vec::new();
        while !self.at_rw(stop) {
            match self.binder()? {
                Some(b) => tele.push(b),
                None => {
                    return Err(self.expected(Wanted::ABinderOr { stop }));
                }
            }
        }
        Ok(tele)
    }

    /// Is a signature's head next — `Name :` or `Name {ℓ̄} :` (a brace group of bare names, then
    /// the colon)?
    fn sig_ahead(&mut self) -> PResult<bool> {
        if self.kind(self.pos + 1) == TokKind::Rw(Rw::Colon) {
            return Ok(true);
        }
        if self.kind(self.pos + 1) != TokKind::LBrace {
            return Ok(false);
        }
        let scan = self.group(self.pos + 1)?;
        Ok(!scan.colon && !scan.eq && self.kind(scan.close + 1) == TokKind::Rw(Rw::Colon))
    }

    /// `record {}`, `record { ..` or `record { x =`, with which a clause of an operator may begin.
    fn at_a_records_pattern(&self) -> bool {
        self.at_rw(Rw::Record)
            && self.kind(self.pos + 1) == TokKind::LBrace
            && (matches!(
                self.kind(self.pos + 2),
                TokKind::RBrace | TokKind::Rw(Rw::Rest)
            ) || self.kind(self.pos + 3) == TokKind::Rw(Rw::Eq))
    }

    fn at_the_mark_instance(&self) -> bool {
        self.at(TokKind::Name) && is_the_mark_instance(self.src, self.toks, self.pos)
    }

    /// `instance`, the other marks, and a signature.
    fn instance(&mut self) -> PResult<Decl> {
        let (kw, next) = (self.bump(), self.pos);
        if self.at(TokKind::Name) && self.at_the_mark_pattern() {
            return Err(self.finds(next, |_| Finding::MarksOutOfOrder));
        }
        let inner = self.decl()?;
        let mut under = inner;
        while let Decl::Marked { inner, .. } = self.cst.decl(under) {
            under = *inner;
        }
        if !matches!(self.cst.decl(under), Decl::Sig { .. }) {
            return Err(self.finds(next, |_| Finding::InstanceBeforeNoSignature));
        }
        let mark = Mark::Instance;
        Ok(Decl::Marked { kw, mark, inner })
    }

    /// At `unfolding`: whether `K =` follows.
    fn at_a_bundle(&self) -> bool {
        let kind = |k: usize| self.toks.toks.get(self.pos + k).map(|it| it.kind);
        (kind(1), kind(2)) == (Some(TokKind::Name), Some(TokKind::Rw(Rw::Eq)))
    }

    fn bundle(&mut self) -> PResult<Decl> {
        let (kw, name, eq) = (self.bump(), self.bump(), self.bump());
        let one = |p: &mut Self| match p.peek() {
            TokKind::Name | TokKind::QName => Ok(p.bump()),
            _ => Err(p.expected(Wanted::NamesOfTheDefinitionsToUnfold)),
        };
        let open = self.at(TokKind::LParen).then(|| self.bump());
        let mut names = vec![one(self)?];
        let mut last = names[0];
        if let Some(open) = open {
            if self.at(TokKind::Comma) {
                self.bump();
                names.extend(self.separated(TokKind::Comma, TokKind::RParen, one)?);
            }
            last = self.close(open)?;
        } else if matches!(self.peek(), TokKind::Name | TokKind::QName | TokKind::Comma) {
            return Err(self.finds(self.pos, |_| Finding::BundleWithoutParentheses));
        }
        Ok(Decl::Bundle {
            kw,
            name,
            eq,
            names,
            last,
        })
    }

    fn at_the_mark_pattern(&self) -> bool {
        is_the_mark_pattern(self.src, self.toks, self.pos)
    }

    /// `f {ℓ̄}? : A` — the level parameters after the name, before the colon, as on `data`,
    /// `record` and `module` heads and in the core text format: they are schematic parameters of
    /// the declaration, not binders of the type.
    fn sig(&mut self) -> PResult<Decl> {
        let name = self.bump();
        let levels = self.level_params()?;
        let colon = self.expect_rw(Rw::Colon)?;
        let ty = self.expr()?;
        Ok(Decl::Sig {
            name,
            colon,
            levels,
            ty,
        })
    }

    fn def(&mut self) -> PResult<Decl> {
        let start = self.pos;
        let lhs = self
            .seq(Vec::new())
            .map_err(|e| self.noting_a_copattern(start, e))
            .map_err(|e| self.noting_a_reserved_word(start, e))?;
        if !self.at_rw(Rw::Eq) {
            let mut neither = self.finds_in(start, start..self.pos, move |this| {
                Finding::NeitherSignatureNorDefinition {
                    begins: this.quoted(start),
                    before: this.token(this.pos),
                }
            });
            // (a symbol from another language in place of `:` or `=`; words other than `rewrite` are skipped, since a word may be a variable)
            let signs = (start..self.pos)
                .map(|j| self.text(j))
                .filter(|t| !t.starts_with(char::is_alphabetic) || *t == "rewrite");
            if self.written_so_elsewhere(start).is_none()
                && let Some(sign) = signs.into_iter().find(|t| crate::habits::way(t).is_some())
            {
                let written = found::quoted(sign);
                found::noting(&mut neither.message, Note::WrittenSoElsewhere { written });
            } else if self.text(start).ends_with(':') {
                neither = self.noting_a_slip(Slip::ColonSetTight, neither);
            } else if self.written_so_elsewhere(start).is_none() {
                neither = self.noting_several_names(start, neither);
            }
            return Err(self.noting_a_reserved_word(start, neither));
        }
        let eq = self.bump();
        let body = self.expr()?;
        let wh = if self.at_rw(Rw::Where) {
            let kw = self.bump();
            let block = self.block(kw, |p| p.where_decl())?;
            if block.items.is_empty() {
                return Err(self.finds(self.pos_of(kw), |_| Finding::WhereBlockWithNoDeclaration));
            }
            Some(block)
        } else {
            None
        };
        Ok(Decl::Def { lhs, eq, body, wh })
    }

    /// The common head of `data` and `record`: `kw Name {ℓ̄}? params : type where`.
    fn decl_head(&mut self, what: Wanted) -> PResult<DeclHead> {
        let kw = self.bump();
        let name = self.expect_name(what)?;
        let levels = self.level_params()?;
        let params = self
            .telescope(Rw::Colon)
            .map_err(|e| self.in_a_head(kw, e))?;
        let colon = self.expect_rw(Rw::Colon)?;
        let ty = self.expr()?;
        let where_kw = self
            .expect_rw(Rw::Where)
            .map_err(|e| self.in_a_head(kw, e))?;
        Ok(DeclHead {
            kw,
            name,
            levels,
            params,
            colon,
            ty,
            where_kw,
        })
    }

    fn data(&mut self) -> PResult<DataDecl> {
        let DeclHead {
            kw,
            name,
            levels,
            params,
            colon,
            ty,
            where_kw,
        } = self.decl_head(Wanted::NameOfADataType)?;
        let cons = self.block(where_kw, |p| {
            if matches!(p.peek(), TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr)) {
                return Ok(ConDecl::Fixity(p.fixity()?));
            }
            let mut names = Vec::new();
            while p.at(TokKind::Name) {
                names.push(p.bump());
            }
            if names.is_empty() {
                let e = p.expected_name(Wanted::AConstructorName);
                return Err(match p.peek() {
                    TokKind::Rw(Rw::Bar) => p.noting_a_slip(Slip::LeadingBar, e),
                    _ => e,
                });
            }
            if p.at(TokKind::LBrace) {
                return Err(p.finds(p.pos, |_| Finding::ConstructorDeclaresLevelParameters));
            }
            let colon = p.expect_rw(Rw::Colon)?;
            let ty = p.expr()?;
            Ok(ConDecl::Con { names, colon, ty })
        })?;
        Ok(DataDecl {
            kw,
            name,
            levels,
            params,
            colon,
            ty,
            cons,
        })
    }

    fn record(&mut self) -> PResult<RecordDecl> {
        let DeclHead {
            kw,
            name,
            levels,
            params,
            colon,
            ty,
            where_kw,
        } = self.decl_head(Wanted::NameOfARecord)?;
        let mut items = Vec::new();
        self.block(where_kw, |p| {
            if matches!(p.peek(), TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr)) {
                return p.fixity().map(|f| items.push(FieldDecl::Fixity(f)));
            }
            let public = p.at_rw(Rw::Pub).then(|| p.bump());
            // (`open : T` names a field by the reserved word, which `label` refuses)
            if p.at_rw(Rw::Open) && p.kind(p.pos + 1) != TokKind::Rw(Rw::Colon) {
                return p.field_open(public, items.last_mut());
            }
            let name = p.label()?;
            if p.at(TokKind::LBrace) {
                return Err(p.finds(p.pos, |_| Finding::FieldDeclaresLevelParameters));
            }
            let alias = p.field_alias()?;
            let colon = (p.expect_rw(Rw::Colon))
                .map_err(|e| p.noting_several_names(p.pos - 1, p.noting_an_instance(e)))?;
            let ty = p.expr()?;
            items.push(FieldDecl::Field {
                public,
                name,
                alias,
                colon,
                ty,
                opened: None,
            });
            Ok(())
        })?;
        let fields = Block {
            kw: where_kw,
            items,
        };
        Ok(RecordDecl {
            kw,
            name,
            levels,
            params,
            colon,
            ty,
            fields,
        })
    }

    /// `open f use *` or `open f use` and a list, in a record's body, from the word `open` on. `above`: the item before it, which must be the field `f`.
    fn field_open(&mut self, public: Option<TokIx>, above: Option<&mut FieldDecl>) -> PResult<()> {
        let kw = self.bump();
        let field = self.label()?;
        let use_kw = self.expect(TokKind::Rw(Rw::Use), Wanted::WhatAnOpenedFieldBrings)?;
        let (list, last) = match self.peek() {
            _ if self.at_name_text("*") => (None, self.bump()),
            TokKind::LBrace | TokKind::Name | TokKind::Numeral(_) => {
                let list = self.list_of_an_open(use_kw)?;
                let close = list.close;
                (Some(list), close)
            }
            _ => return Err(self.expected(Wanted::WhatAnOpenedFieldBrings)),
        };
        match above {
            Some(FieldDecl::Field {
                name,
                opened: opened @ None,
                ..
            }) if self.toks.text(self.src, *name) == self.toks.text(self.src, field) => {
                *opened = Some(FieldOpen {
                    public,
                    kw,
                    field,
                    list,
                    last,
                });
                Ok(())
            }
            _ => Err(self.finds(self.pos_of(field), |_| Finding::OpenNotUnderItsField)),
        }
    }

    fn module(&mut self) -> PResult<Decl> {
        let kw = self.bump();
        if self.header && self.open_blocks == 0 {
            let levels = self.level_params()?;
            let mut params = Vec::new();
            while let Some(binder) = self.binder()? {
                params.push(binder);
            }
            if self.at_rw(Rw::Where) {
                return Err(self.finds(self.pos, |_| Finding::ModuleLineOfAnotherForm));
            }
            let items = Vec::new();
            return Ok(Decl::Module {
                kw,
                underscore: None,
                own: None,
                name: None,
                in_the_header: false,
                again: Vec::new(),
                levels,
                params,
                body: Block {
                    kw: self.ix(),
                    items,
                },
            });
        }
        if !self.at_rw(Rw::Underscore) {
            return Err(self.finds(self.pos, |_| Finding::ModuleLineOfAnotherForm));
        }
        let underscore = Some(self.bump());
        let levels = self.level_params()?;
        let params = self.telescope(Rw::Where)?;
        let (where_kw, from) = (self.expect_rw(Rw::Where)?, self.cst.decls.len());
        self.sections.0 += 1;
        let body = self.block(where_kw, |p| p.decl())?;
        self.sections.0 -= 1;
        self.sections.1 |= self.lines_of_a_block(from, true)?;
        Ok(Decl::Module {
            kw,
            underscore,
            own: None,
            name: None,
            in_the_header: false,
            again: Vec::new(),
            levels,
            params,
            body,
        })
    }

    fn a_named_block_at(&self, i: usize) -> bool {
        let next = self.kind(i + 2);
        (self.kind(i), self.kind(i + 1)) == (TokKind::Rw(Rw::Mod), TokKind::Name)
            && (matches!(next, TokKind::Rw(Rw::Where) | TokKind::Name) || next.opens_bracket())
    }

    fn a_named_block_ahead(&self) -> bool {
        let at = self.pos + usize::from(self.at_rw(Rw::Pub));
        self.a_named_block_at(at) && !self.the_files_line_at(at)
    }

    /// `mod X {ℓ̄} Γ where` and its body.
    #[inline(never)]
    fn named_block(&mut self) -> PResult<Decl> {
        let (kw, at, name) = (self.bump(), self.pos, self.bump());
        let (levels, mut again) = (self.level_params()?, Vec::new());
        let a_name = |p: &Self| match p.peek() {
            TokKind::LBrace if p.text(p.pos + 1) == "≥" => false,
            TokKind::LBrace | TokKind::LInstance => p.kind(p.pos + 2).closes_bracket(),
            next => next == TokKind::Name,
        };
        while a_name(self) {
            again.extend(self.lam_binder()?);
        }
        let names = (self.pos + 1..).take_while(|k| self.kind(*k) == TokKind::Name);
        if self.at(TokKind::LBrace) && self.kind(self.pos + 1 + names.count()).closes_bracket() {
            return Err(self.finds(self.pos, |_| Finding::NamesOfAReopeningInOneBrace));
        }
        let params = match again.is_empty() {
            true => self.telescope(Rw::Where)?,
            false => Vec::new(),
        };
        let where_kw = self.expect_rw(Rw::Where)?;
        self.blocks
            .insert(self.toks.text(self.src, TokIx(at as u32)));
        let (from, nested) = (self.cst.decls.len(), self.open_blocks > 0);
        self.open_blocks += 1;
        let body = self.block(where_kw, |p| p.decl())?;
        self.open_blocks -= 1;
        if body.items.is_empty() {
            return Err(self.finds(at - 1, |_| Finding::NamedBlockWithNoDeclaration));
        }
        self.header &= !nested;
        self.lines_of_a_block(from, false)?;
        Ok(Decl::Module {
            kw,
            underscore: Some(name),
            own: None,
            name: Some(name),
            in_the_header: self.header,
            again,
            levels,
            params,
            body,
        })
    }

    /// `e`, unless it lies in the first line of a named block, and that breaks off behind a brace at `at`.
    #[cold]
    fn unless_in_braces(&self, at: usize, e: SyntaxError) -> SyntaxError {
        let line = |k: usize| self.toks.get(TokIx(k as u32)).line;
        let begun = (at..self.pos).any(|k| self.kind(k) == TokKind::Rw(Rw::Where));
        match self.kind(at) == TokKind::LBrace && line(at) < line(at + 1) && !begun {
            true => self.finds(at, |_| Finding::NamedBlockInBraces),
