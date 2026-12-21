// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where `antt fmt` may break a line, and how wide the text is between those places.
//!
//! A text is cut into RUNS, which nest as its terms do. A run has JOINTS, the tokens before which its line may be broken. The printer decides at a
//! run's first token, where it knows the column, whether the run is broken ([`Plan::is_broken`]). The plan goes by the tokens, their side table and the
//! comments. It does not look at the lines on which the tokens were written, so two texts that differ only there get one layout, if each comment keeps its token.

use super::{Ann, DEEPEST, Lines, Sep, space_between, spelled};
use crate::fixity::TIMES_LEVEL as TIMES;
use crate::token::{Rw, TokIx, TokKind, Tokens, Trivium};
use antt_text::atoms::HOLE;
use antt_text::show::{Assoc, Fixity};

/// How many columns a line may hold, counted in code points.
pub const WIDTH: usize = 100;

/// What a run is, which says where the lines stand that it is broken into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Shape {
    /// one joint, behind a `:`, `=`, `↦`, `←` or a binder's dot (before it, if it must begin a line)
    Head,
    /// one joint, behind the `in` of a `let`, or behind the last part of an infix operator that has several
    Body,
    /// one joint, behind the dot of a λ that follows an operator with no bracket, `m >>= λ x.`
    Bound,
    /// one joint, behind the opener of parentheses that end an application or a relation. It is broken only where they do not begin their line
    Opened,
    /// a joint before each arrow, or before each operator of one level
    Chain,
    /// a function and its arguments
    Spine,
    /// binder groups, patterns, names or brackets, as many on a line as fit
    Row,
}

/// The last piece of a run can be opened on the run's own line: a λ, a `do` block, a bracketed list, parentheses.
#[derive(Clone, Copy, Debug)]
struct Hug {
    /// the last token that stands on that line
    at: usize,
    /// it is opened there even if it would fit whole on a line of its own
    always: bool,
}

/// How a run stays unbroken though it does not fit: its tokens up to `at` fit, and what begins with `unless` would not fit on a line of its own.
#[derive(Clone, Copy, Debug)]
struct Hugged {
    at: usize,
    unless: Option<usize>,
}

#[derive(Clone, Copy, Debug)]
struct Run {
    shape: Shape,
    first: usize,
    last: usize,
    /// the first token of its last piece
    piece: usize,
    hug: Option<Hugged>,
    /// the run whose last piece this one is, if that can be opened where this one can
    ends: Option<usize>,
}

#[derive(Clone, Copy, Debug)]
struct Joint {
    run: usize,
    /// the last token of the piece that begins here
    last: usize,
    /// the line is broken here only where that piece does not fit on it
    fills: bool,
    /// a piece that fits no line of its own begins here, if it fits up to this token
    begins: Option<usize>,
}

pub(super) struct Plan {
    width: usize,
    runs: Vec<Run>,
    /// the runs by their first tokens, the outer first
    begin: Vec<(usize, usize)>,
    joints: Vec<Option<Joint>>,
    /// for each token: the columns before its text on one line (a space, a `|`)
    lead: Vec<usize>,
    /// for each token: the columns that all the tokens before it take on one line
    upto: Vec<usize>,
    /// for each token: the columns behind it, up to the next place where a line may be broken
    rest: Vec<usize>,
    /// for each token: how many tokens before it must begin a line
    musts: Vec<u32>,
    /// for a `do`: the last token of its block; for the first token of an item of a filled list: the item's last
    ends: Vec<usize>,
    /// what becomes of a separated group that does not fit, by its opener
    opens: Vec<Opens>,
    /// the arrows, `×`s and operators of one part that lead the line of their second operand where their chain is broken
    signs: Vec<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Opens {
    /// an item a line
    ByItem,
    /// as many items on a line as fit: names
    Filled,
    /// it stays shut, unless a comment opens it: a list of levels, and an empty group
    Never,
}

/// What the tokens are the tokens of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Text {
    File,
    Term,
    UseTree,
}

impl Plan {
    /// How many columns `first..=last` take on one line; `None` if a line must begin among them.
    fn flat(&self, first: usize, last: usize) -> Option<usize> {
        (self.musts[last + 1] == self.musts[first + 1])
            .then(|| self.upto[last + 1] - self.upto[first] - self.lead[first])
    }

    /// Whether `first..=last`, begun at `column`, and what must follow on the same line stay within the width.
    fn fits(&self, column: usize, first: usize, last: usize) -> bool {
        (self.flat(first, last)).is_some_and(|w| column + w + self.rest[last] <= self.width)
    }

    /// The column by which to reckon on a line that is indented by `indent` and has reached `column`. `None`: the line begins where the width ends, so that breaking it
    /// would gain nothing, and only a comment or a block breaks it.
    pub(super) fn room(&self, indent: usize, column: usize) -> Option<usize> {
        (indent < self.width).then_some(column)
    }

    fn stays(&self, column: Option<usize>, first: usize, last: usize) -> bool {
        match column {
            Some(column) => self.fits(column, first, last),
            None => self.flat(first, last).is_some(),
        }
    }

    pub(super) fn must_begin_a_line(&self, t: TokIx) -> bool {
        self.musts[t.ix() + 1] > self.musts[t.ix()]
    }

    /// The run that may be broken before `t`.
    pub(super) fn joint(&self, t: TokIx) -> Option<usize> {
        self.joints[t.ix()].map(|joint| joint.run)
    }

    pub(super) fn signs(&self) -> &[usize] {
        &self.signs
    }

    pub(super) fn shape(&self, run: usize) -> Shape {
        self.runs[run].shape
    }

    pub(super) fn runs(&self) -> usize {
        self.runs.len()
    }

    /// The `k`th run in the order in which they begin, if its first token is `t`.
    pub(super) fn begins(&self, k: usize, t: TokIx) -> Option<usize> {
        let (first, run) = *self.begin.get(k)?;
        debug_assert!(first >= t.ix(), "a run begins at a token that is written");
        (first == t.ix()).then_some(run)
    }

    /// Whether `run`, which begins at `column`, is broken at its joints, if what they break off would stand at `margin`.
    pub(super) fn is_broken(&self, run: usize, column: Option<usize>, margin: usize) -> bool {
        let r = &self.runs[run];
        let hugs = |h: Hugged| {
            (self.flat(r.first, h.at)).is_some_and(|w| column.is_none_or(|c| c + w <= self.width))
                && !(h.unless).is_some_and(|piece| self.fits(margin, piece, r.last))
        };
        !self.stays(column, r.first, r.last) && !r.hug.is_some_and(hugs)
    }

    /// Whether the piece that begins with the joint `t` goes on the line that has reached `column`, and not on one at `margin`.
    pub(super) fn goes_on(&self, column: Option<usize>, margin: usize, t: TokIx) -> bool {
        let joint = self.joints[t.ix()].expect("a joint");
        let stays = |last| self.stays(column.map(|c| c + self.lead[t.ix()]), t.ix(), last);
        let begins = joint
            .begins
            .filter(|_| !self.fits(margin, t.ix(), joint.last));
        joint.fills && (stays(joint.last) || begins.is_some_and(stays))
    }

    /// Whether the `do` block, or the item of a filled list, that begins with `t` at `column` fits on its line.
    pub(super) fn fits_from(&self, column: Option<usize>, t: TokIx) -> bool {
        self.stays(column, t.ix(), self.ends[t.ix()])
    }

    /// How the separated group `open..=close`, begun at `column`, is opened, if it is.
    pub(super) fn opened(&self, column: Option<usize>, open: TokIx, close: TokIx) -> Option<Opens> {
        let (open, close) = (open.ix(), close.ix());
        let column = column.filter(|_| self.opens[open] != Opens::Never);
        (!self.stays(column, open, close)).then_some(self.opens[open])
    }
}

/// The level of an operator whose fixity is not known, as of one that an `open` line brings from a record's body: a line is broken there last.
const UNKNOWN: u32 = u32::MAX - 1;

/// A name part of an operator.
#[derive(Clone, Copy, Debug)]
struct Part {
    level: u32,
    /// the operator does not associate, as `≡`: it has two sides, and is no link of a chain
    relates: bool,
    /// an operand stands before it, which is no inner one
    led: bool,
    /// it is not the operator's first part
    closes: bool,
    /// it is not its last
    opens: bool,
    /// an operand follows it
    hole: bool,
    /// a line may be broken before it: the first part of an infix operator, a later part of a prefix one
    joint: bool,
}

/// The parts of the operator `name`.
fn parts(name: &str, fixity: Option<Fixity>) -> Vec<(&str, Part)> {
    let atoms: Vec<&str> = antt_text::atoms::atoms(name).collect();
    let (led, tail) = (name.starts_with(HOLE), name.ends_with(HOLE));
    (atoms.iter().enumerate())
        .map(|(j, atom)| {
            let opens = j + 1 < atoms.len();
            let part = Part {
                level: fixity.map_or(UNKNOWN, |f| f.level),
                relates: led && fixity.is_some_and(|f| f.assoc == Assoc::Non),
                led: led && j == 0,
                closes: j > 0,
                opens,
                hole: opens || tail,
                joint: tail && led == (j == 0),
            };
            (*atom, part)
        })
        .collect()
}

enum Todo {
    /// the block that this virtual token opens
    Block(usize),
    /// the inside of the bracket that this token opens
    Group(usize),
    /// a term
    Term(Stretch),
    /// what stands between two parts of an operator
    Inner(usize, usize),
}

/// The operators of one level that stand side by side in a sequence, and what they span. All by the numbers of the sequence's items.
struct Chain {
    level: u32,
    from: usize,
    to: usize,
    signs: Vec<usize>,
}

#[derive(Clone, Copy)]
struct Stretch {
    from: usize,
    to: usize,
    /// the run whose last piece it is
    ends: Option<usize>,
    /// it is the last operand of an operator
    bound: bool,
}

struct Planner<'a> {
    src: &'a str,
    toks: &'a Tokens,
    ann: &'a Ann,
    /// the token behind a token, or behind the bracket, the block or the use of syntax that it opens
    past: Vec<usize>,
    /// the last token before this one that is written where it stands: no virtual token and no separator
    before: Vec<usize>,
    /// how many of the columns in [`Plan::upto`] are those of comments
    comments_upto: Vec<usize>,
    /// for a `let`: its `=`; and for a `let` or an `unfold` its `in`, which a statement has not
    lets: crate::hash::Map<usize, (Option<usize>, Option<usize>)>,
    plan: Plan,
    /// the token stands behind the `=` of a clause, and before the clause's `where`
    in_a_body: Vec<bool>,
    /// by the opener of a tuple or a list whose brackets stay beside its items, which are filled: the last token of its first item, or of that item's first if it is such a group
    filled: Vec<Option<usize>>,
    /// For each part of an operator that the text knows, the nearest parts of its spelling from there outward: a later part, a first part behind an operand, and any other first part. For a
    /// name: the nearest part in scope that is spelled so.
    known: Vec<[Option<Part>; 3]>,
    /// by two spellings: the parts that follow the first in an operator, each with the tokens among which it holds, the nearest last
    behind: crate::hash::TextMap<[&'a str; 2], Vec<(std::ops::Range<usize>, Part)>>,
    nearest: Vec<Option<usize>>,
    /// what each token was read as, in the whole of its sequence
    read: Vec<Option<Option<Part>>>,
    /// for a part of an operator: the next part, which ends the operand between them
    next_part: crate::hash::Map<usize, usize>,
    todo: Vec<Todo>,
}

/// The plan of `toks`, for lines of `width` columns.
pub(super) fn plan(
    src: &str,
    toks: &Tokens,
    ann: &Ann,
    text: Text,
    width: usize,
    lines: &Lines,
) -> Plan {
    let n = toks.len();
    let mut p = Planner {
        src,
        toks,
        ann,
        past: (1..=n).collect(),
        before: vec![0; n + 1],
        comments_upto: vec![0; n + 1],
        lets: Default::default(),
        plan: Plan {
            width,
            runs: Vec::new(),
            begin: Vec::new(),
            joints: vec![None; n],
            lead: vec![0; n],
            upto: vec![0; n + 1],
            rest: vec![0; n],
            musts: vec![0; n + 1],
            ends: vec![0; n],
            opens: vec![Opens::ByItem; n],
            signs: Vec::new(),
        },
        in_a_body: vec![false; n],
        filled: vec![None; n],
        todo: Vec::new(),
        known: Vec::new(),
        behind: Default::default(),
        nearest: vec![None; n],
        read: vec![None; n],
        next_part: Default::default(),
    };
    let mut may = p.measure(lines);
    p.operators();
    p.find_what_is_filled();
    match text {
        Text::File => p.todo.push(Todo::Block(0)),
        Text::Term => p.term(0, n - 1, None),
        Text::UseTree if p.is(0, Rw::From) => p.listing(0, n - 1),
        Text::UseTree => p.names_used(0, n - 1),
    }
    while let Some(todo) = p.todo.pop() {
        match todo {
            Todo::Block(open) => p.block(open),
            Todo::Group(open) => p.group(open),
            Todo::Term(stretch) => p.planned(stretch),
            Todo::Inner(from, to) => p.sequence(from, to, None),
        }
    }
    p.rows_of_brackets();
    // (a binder's `×` is a piece by itself, which stays on the binder's line)
    let links = |k: usize| {
        (p.plan.joints[k]).is_some_and(|j| p.plan.runs[j.run].shape == Shape::Chain && j.last > k)
    };
    let of_one_part = |k: usize| (p.read[k].flatten()).is_none_or(|p| !p.opens && !p.closes);
    p.plan.signs = (0..n).filter(|&k| links(k) && of_one_part(k)).collect();
    let mut plan = p.plan;
    // (a separated group may be broken before its items and its closer, where its last separator is then written)
    let (mut open, mut separator) = (Vec::<(usize, bool, Sep)>::new(), vec![0; n]);
    for k in 0..n {
        if let Some((_, opens, sep)) = open.pop_if(|(close, ..)| *close == k) {
            may[k] |= opens;
            separator[k] = usize::from(opens && sep != Sep::Bar);
        }
        may[k] |= plan.joints[k].is_some()
            || (ann.toks[k].item_start || toks.toks[k].kind == Sep::Bar.kind())
                && open.last().is_some_and(|(_, opens, _)| *opens);
        if let Some(g) = ann.toks[k].group
            && let Some(sep) = g.sep
        {
            open.push((g.close.ix(), plan.opens[k] != Opens::Never, sep));
        }
    }
    for k in (0..n.saturating_sub(1)).rev() {
        plan.rest[k] = match may[k + 1] {
            true => separator[k + 1],
            false => plan.upto[k + 2] - plan.upto[k + 1] + plan.rest[k + 1],
        };
    }
    plan.begin = (plan.runs.iter().enumerate())
        .map(|(k, r)| (r.first, k))
        .collect();
    plan.begin.sort_unstable();
    plan
}

impl<'a> Planner<'a> {
    fn kind(&self, k: usize) -> TokKind {
        self.toks.toks[k].kind
    }

    fn is(&self, k: usize, r: Rw) -> bool {
        self.kind(k) == TokKind::Rw(r)
    }

    /// The text of the token `k`, if it is a name.
    fn name(&self, k: usize) -> Option<&str> {
        (self.kind(k) == TokKind::Name && !self.ann.toks[k].as_it_stands)
            .then(|| self.toks.toks[k].span.text(self.src))
    }

    fn sep(&self, k: usize) -> Option<Sep> {
        self.ann.toks[k].group.and_then(|g| g.sep)
    }

    /// The tokens of `from..to` that stand in no bracket and no block that is opened there.
    fn level_with(&self, from: usize, to: usize) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(Some(from), |&k| self.past.get(k).copied())
            .take_while(move |&k| k < to)
    }

    /// The first `r` among those.
    fn find(&self, r: Rw, from: usize, to: usize) -> Option<usize> {
        self.level_with(from, to).find(|&k| self.is(k, r))
    }

    /// Whether the token `k` opens the brackets of an implicit argument or binder, or of levels.
    fn opens_braces(&self, k: usize) -> bool {
        matches!(self.kind(k), TokKind::LBrace | TokKind::LInstance)
    }

    fn is_the_mark_instance(&self, k: usize) -> bool {
        self.name(k).is_some() && crate::parse::is_the_mark_instance(self.src, self.toks, k)
    }

    fn begins_a_tail(&self, k: usize) -> bool {
        matches!(
            self.kind(k),
            TokKind::Rw(Rw::Lambda | Rw::Let | Rw::Unfold | Rw::Do)
        )
    }

    /// One walk over the tokens: how wide each is, which must begin a line, and what closes what. Gives the tokens before which a block may begin a line.
    fn measure(&mut self, lines: &Lines) -> Vec<bool> {
        let (src, toks, ann) = (self.src, self.toks, self.ann);
        let n = toks.len();
        let (grown, bodies) = (lines.grown.borrow(), lines.bodies.borrow());
        let (mut may, mut must) = (vec![false; n], vec![false; n]);
        // the open brackets; the open blocks, each with the number of brackets around it; the open lets, each with the number of both
        let (mut groups, mut blocks, mut lets) = (Vec::new(), Vec::new(), Vec::new());
        let (mut prev, mut after_comment, mut breaks, mut after_do) = (None, false, false, false);
        for k in 0..n {
            let (t, tok, a) = (TokIx(k as u32), toks.toks[k], ann.toks[k]);
            let sep = groups.last().and_then(|&g| self.sep(g));
            let separates =
                sep.is_some_and(|s: Sep| s.kind() == tok.kind) || super::ends_a_bare_list(toks, k);
            let of_do = |open: usize| open > 0 && toks.toks[open - 1].kind == TokKind::Rw(Rw::Do);
            self.before[k + 1] = self.before[k];
            let (mut lead, mut width, mut comments) = (0, 0, 0);
            let comment = |x: &Trivium| matches!(x, Trivium::Comment(_));
            breaks |= prev.is_some() && toks.leading(t).iter().any(comment);
            match tok.kind {
                TokKind::VOpen => {
                    blocks.push((k, groups.len()));
                    may[k] = true;
                    breaks |= of_do(k) && grown.contains(&toks.toks[k - 1].span.start);
                }
                TokKind::VClose => {
                    let (open, _) = blocks.pop().expect("a block was open");
                    self.past[open] = k + 1;
                    if of_do(open) {
                        self.plan.ends[open - 1] = self.before[k];
                        after_do = true;
                    }
                }
                TokKind::Eof => may[k] = true,
                // (A closer or a separator ends a do block on its line. Whatever else follows one begins a line.)
                _ if separates => after_do = false,
                TokKind::VSep | TokKind::Semi => {
                    (may[k], width, after_comment) = (true, 1, false);
                    // (in a record's braces a semicolon would end the block)
                    if let Some(&(open, around)) = blocks.last()
                        && around == groups.len()
                        && sep == Some(Sep::Semi)
                    {
                        must[open + 1] = true;
                    }
                }
                _ => {
                    let start = tok.span.start;
                    let text = spelled(src, toks, ann, t);
                    width = match tok.kind {
                        TokKind::SyntaxBody => bodies.get(&start).copied().flatten().unwrap_or(0),
                        _ => text.chars().count(),
                    };
                    let body = |at: &u32| grown.contains(at) || bodies.get(at) == Some(&None);
                    // (a print has no separators: there the item's first token ends the block)
                    let ended = tok.kind.closes_bracket() || a.item_start;
                    let follows_do = std::mem::take(&mut after_do) && !ended;
                    must[k] |= breaks
                        || follows_do
                        || (tok.kind == TokKind::SyntaxClose && body(&toks.toks[k - 1].span.start));
                    breaks = a.as_it_stands && text.contains('\n');
                    let of_syntax = matches!(tok.kind, TokKind::SyntaxBody | TokKind::SyntaxClose);
                    let spaced =
                        |p| !of_syntax && space_between(src, toks, ann, p, t, after_comment);
                    lead = usize::from(prev.is_some_and(spaced));
                    if a.item_start
                        && sep == Some(Sep::Bar)
                        && prev != groups.last().map(|&g| TokIx(g as u32))
                    {
                        lead += 2;
                    }
                    if let Some(g) = a.group {
                        self.past[k] = g.close.ix() + 1;
                        groups.push(k);
                    } else if groups.last().is_some_and(|&g| self.past[g] == k + 1) {
                        groups.pop();
                    }
                    let around = groups.last().and_then(|&g| self.sep(g));
                    if a.item_end && !a.last_item && matches!(around, Some(Sep::Semi | Sep::Comma))
                    {
                        width += 1;
                    }
                    if tok.kind == TokKind::SyntaxOpen {
                        self.past[k] = k + 3;
                    }
                    (prev, after_comment, self.before[k + 1]) = (Some(t), false, k);
                }
            }
            for x in toks.trailing(t) {
                let Trivium::Comment(at) = x else { continue };
                let text = at.text(src);
                let columns = 1 + text.chars().count();
                // (a comment behind a `|`, or where the line has ended already, goes above the next token, which then begins a line)
                let leads = breaks || separates && sep == Some(Sep::Bar);
                match leads || text.starts_with("--") || text.contains('\n') {
                    true => breaks = true,
                    // (one behind a statement's `;` is written before it)
                    false if tok.kind == TokKind::Semi && !separates => {
                        self.plan.upto[k] += columns;
                        self.comments_upto[k] += columns;
                    }
                    false => (comments, after_comment) = (comments + columns, true),
                }
            }
            // (a let ends with its bracket, its block, its item or its statement)
            let depth = groups.len() + blocks.len();
            let ends_an_item = a.item_start || matches!(tok.kind, TokKind::VSep | TokKind::Semi);
            while (lets.last()).is_some_and(|&(_, d)| d > depth || (d == depth && ends_an_item)) {
                lets.pop();
            }
            match (tok.kind, lets.last()) {
                (TokKind::Rw(Rw::Let | Rw::Unfold), _) => lets.push((k, depth)),
                (TokKind::Rw(Rw::Eq), Some(&(at, d))) if d == depth => {
                    let eq = &mut self.lets.entry(at).or_default().0;
                    *eq = eq.or(Some(k));
                }
                (TokKind::Rw(Rw::In), Some(&(at, d))) if d == depth => {
                    self.lets.entry(at).or_default().1 = Some(k);
                    lets.pop();
                }
                _ => {}
            }
            self.plan.lead[k] = lead;
            self.plan.upto[k + 1] = self.plan.upto[k] + lead + width + comments;
            self.comments_upto[k + 1] = self.comments_upto[k] + comments;
        }
        for k in 0..n {
            self.plan.musts[k + 1] = self.plan.musts[k] + u32::from(must[k]);
            may[k] |= must[k] || self.is(k, Rw::Where) && !ann.toks[k].ends_a_head;
        }
        may
    }

    /// The operators in scope: those that the text was handed, and those that it names itself, in a fixity line, in the list of an `open` line, or as a closed one,
    /// which needs no fixity. Each holds in the block that names it, and in the head or clause that the block belongs to.
    fn operators(&mut self) {
        let (ann, all) = (self.ann, 0..self.toks.len());
        let handed = ann.operators.iter().filter(|it| it.0.contains(HOLE));
        let mut named: Vec<_> =
            (handed.map(|(name, fixity)| (&**name, *fixity, all.clone()))).collect();
        // the open blocks, each with where its item in hand began
        let (mut blocks, mut word, mut fixity) = (vec![(all.clone(), 0)], None, None);
        for k in all {
            let around = blocks.len() - 1;
            match self.kind(k) {
                TokKind::VOpen => blocks.push((blocks[around].1..self.past[k], k)),
                TokKind::VSep => blocks[around].1 = k,
                TokKind::VClose => drop(blocks.pop()),
                TokKind::Rw(Rw::Open) => word = Some(Rw::Open),
                TokKind::Rw(Rw::Use) if word == Some(Rw::Open) => word = Some(Rw::Use),
                kind @ TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr) => {
                    fixity = crate::session::operators::fixity(kind, self.kind(k + 1));
                }
                TokKind::Name => {
                    let name = self.toks.toks[k].span.text(self.src);
                    let closed = !name.starts_with(HOLE) && !name.ends_with(HOLE);
                    if name.contains(HOLE) && (closed || fixity.is_some() || word == Some(Rw::Use))
                    {
                        named.push((name, fixity, blocks[around].0.clone()));
                    }
                }
                _ => {}
            }
            if self.kind(k).is_virtual() {
                (word, fixity) = (None, None);
            }
        }
        // (the outer scope first; in one scope, what has a fixity last, and of equals the first that was named last: each hides those before it)
        named.reverse();
        named
            .sort_by_key(|(_, fixity, at)| (at.start, std::cmp::Reverse(at.end), fixity.is_some()));
        let mut named = named.into_iter().peekable();
        // by their spelling: the parts in scope, each with the end of its scope
        let mut in_scope = crate::hash::TextMap::<&str, Vec<(usize, usize)>>::default();
        let nearest = |all: &mut Vec<(usize, usize)>, k: usize| {
            while all.pop_if(|(end, _)| *end <= k).is_some() {}
            all.last().map(|(_, part)| *part)
        };
        for k in 0..self.toks.len() {
            while let Some((name, fixity, at)) = named.next_if(|(.., at)| at.start <= k) {
                let mut before = "";
                for (atom, part) in parts(name, fixity) {
                    let all = in_scope.entry(atom).or_default();
                    let mut kinds = nearest(all, k).map_or([None; 3], |it| self.known[it]);
                    if part.closes {
                        let behind = self.behind.entry([before, atom]).or_default();
                        behind.push((at.clone(), part));
                    }
                    before = atom;
                    let kind = match (part.closes, part.led) {
                        (true, _) => 0,
                        (false, true) => 1,
                        (false, false) => 2,
                    };
                    kinds[kind] = Some(part);
                    self.known.push(kinds);
                    all.push((at.end, self.known.len() - 1));
                }
            }
            let dotted = (self.kind(k) == TokKind::QName && !self.ann.toks[k].as_it_stands)
                .then(|| self.toks.toks[k].span.text(self.src));
            let all = (self.name(k).or(dotted)).and_then(|name| in_scope.get_mut(name));
            self.nearest[k] = all.and_then(|all| nearest(all, k));
        }
    }

    fn run(
        &mut self,
        shape: Shape,
        from: usize,
        to: usize,
        piece: usize,
        ends: Option<usize>,
    ) -> usize {
        self.plan.runs.push(Run {
            shape,
            first: from,
            last: self.before[to],
            piece,
            hug: None,
            ends,
        });
        self.plan.runs.len() - 1
    }

    /// A joint of `run` before the piece `k..past`.
    fn joint(&mut self, run: usize, (k, past): (usize, usize), fills: bool) {
        let last = self.before[past];
        let begins = self.filled_item((k, past)).filter(|_| fills);
        self.plan.joints[k] = Some(Joint {
            run,
            last,
            fills,
            begins,
        });
    }

    /// The last piece of `run` can be opened at `hug`, and so can that of the runs that it ends.
    fn hugs(&mut self, run: Option<usize>, Hug { at, always }: Hug) {
        let (mut run, mut always, mut unless) = (run, always, None);
        while let Some(r) = run {
            let lambda = self.kind(at) == TokKind::Dot;
            let r = &mut self.plan.runs[r];
            // (the innermost piece that would rather have a line of its own decides for the runs around it)
            if !always || (r.shape == Shape::Chain && !lambda) {
                unless = unless.or(Some(r.piece));
            }
            r.hug = Some(Hugged { at, unless });
            (run, always) = (r.ends, false);
        }
    }

    fn term(&mut self, from: usize, to: usize, ends: Option<usize>) {
        if from < to {
            self.todo.push(Todo::Term(Stretch {
                from,
                to,
                ends,
                bound: false,
            }));
        }
    }

    /// `from..to`, in which a term follows the token `mark`.
    fn head(&mut self, shape: Shape, from: usize, mark: usize, to: usize) {
        if mark + 1 < to {
            // (behind a comment or a do block the mark begins the line)
            let piece = mark + usize::from(!self.plan.must_begin_a_line(TokIx(mark as u32)));
            let run = self.run(shape, from, to, piece, None);
            self.joint(run, (piece, to), false);
            self.term(mark + 1, to, Some(run));
        }
    }

    /// The items of `from..to`, as many on a line as fit; the first `together` of them stay on one.
    fn row(&mut self, from: usize, to: usize, together: usize) {
        let items = self.items(from, to);
        if items.len() > together {
            let run = self.run(Shape::Row, from, to, from, None);
            for &item in &items[together..] {
                self.joint(run, item, true);
            }
        }
        items.iter().for_each(|&item| self.inside(item));
    }

    fn block(&mut self, open: usize) {
        let (close, of_do) = (self.past[open] - 1, open > 0 && self.is(open - 1, Rw::Do));
        let ends = |&k: &usize| matches!(self.kind(k), TokKind::VSep | TokKind::Semi);
        let ends: Vec<usize> = self.level_with(open + 1, close).filter(ends).collect();
        let mut from = open + 1;
        for to in ends.into_iter().chain([close]) {
            match (from < to, of_do) {
                (true, true) => self.statement(from, to),
                (true, false) => self.declaration(from, to),
                (false, _) => {}
            }
            from = to + 1;
        }
    }

    fn statement(&mut self, from: usize, to: usize) {
        if self.is(from, Rw::Let)
            && let Some(&(Some(eq), None)) = self.lets.get(&from)
        {
            return self.binding(from, eq, to);
        }
        let arrow = (self.items(from, to).get(1)).map(|item| item.0);
        match arrow.filter(|&k| self.name(k) == Some("←")) {
            Some(arrow) => {
                self.head(Shape::Head, from, arrow, to);
                self.row(from, arrow, 1);
            }
            None => self.term(from, to, None),
        }
    }

    /// `let p : A = e`
    fn binding(&mut self, from: usize, eq: usize, to: usize) {
        self.head(Shape::Head, from, eq, to);
        let colon = self.find(Rw::Colon, from, eq);
        let together = 1 + usize::from(self.is_the_mark_instance(from + 1));
        self.row(from + 1, colon.unwrap_or(eq), together);
        self.term(colon.unwrap_or(eq) + 1, eq, None);
    }

    fn declaration(&mut self, from: usize, to: usize) {
        let marks = |&k: &usize| {
            matches!(
                self.kind(k),
                TokKind::Rw(Rw::Pub | Rw::Unfoldable | Rw::Abbreviation | Rw::Axiom)
            ) || self.is_the_mark_instance(k)
                || self.name(k) == Some("pattern")
                    && matches!(
                        self.kind(k + 1),
                        TokKind::Rw(Rw::Unfoldable | Rw::Abbreviation)
                    )
        };
        let word = from + (from..to).take_while(marks).count();
        let opens = |&k: &usize| self.is(k, Rw::Where) || self.is(k, Rw::Mutual);
        let keyword = self.level_with(word, to).find(opens);
        let end = keyword.unwrap_or(to);
        if end + 1 < to && self.kind(end + 1) == TokKind::VOpen {
            self.todo.push(Todo::Block(end + 1));
        }
        match self.kind(word) {
            TokKind::Rw(Rw::Use) => self.names_used(word, to),
            TokKind::Rw(Rw::Open | Rw::From) => self.listing(word, to),
            TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr) => self.row(word, to, 3),
            TokKind::Rw(Rw::Unfolding | Rw::Mod)
