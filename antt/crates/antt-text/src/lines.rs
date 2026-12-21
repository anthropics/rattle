// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where lines break.
//!
//! Whoever writes a text hands over its WORDS: for each, how wide it is, how many brackets stand open around it, whether a line may be broken
//! before it, and whether it opens a list whose items can each have a line. The breaker gives each word the number of its line, and each line
//! its margin. It writes nothing, and knows nothing of what the words are.

use antt_terms::StackBudget;

/// Whether a line may be broken before a word.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Break {
    No,
    /// it may. Of the places on one line the shallowest are taken first; of those, the ones whose [`Joint`] comes first in that type
    May(Joint),
}

/// What stands before a place at which a line may be broken.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Joint {
    /// the separator between two fields of a record or a tuple
    Separator,
    /// an arrow, a `×`, the `in` of a `let`
    Arrow,
    /// the dot that ends a binder's names: `λ x.`, `(i.`
    Binder,
    /// a part of an operator
    Part,
    /// a function or an argument
    Argument,
    /// a closing bracket, before another. Only [`Lines::fill`] breaks a line here, and only where nothing else on the line will do: a deep nest ends in more closing
    /// brackets than a line holds
    Closer,
    /// the closing bracket behind which a long chain of projections goes on, `(c.before.before).before`. Only [`Lines::fill`] breaks a line here, and only where
    /// nothing else on the line will do, not even the kind above
    Field,
}

/// How many pieces, each the first of the one before, [`Lines::fit`] looks into for a joint that stands before a list. Each is one kind of joint at one depth, so a
/// text that a person would read needs few. It bounds the cost of the look, and what a deep left nest can use up of [`Style::max_levels`].
const ROUNDS: usize = 8;

/// A word of a text, as far as the breaker needs to know it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Word {
    /// how many columns it takes, with the space after it, if one follows
    pub width: usize,
    pub before: Break,
    /// how many brackets stand open around it
    pub depth: u32,
    /// it opens a bracketed list whose items a separator sets apart: the number of the word that closes the list. (`None` for a list with nothing in it: there
    /// is nothing to open.)
    pub closes_at: Option<usize>,
    /// it begins an item of such a list
    pub item_start: bool,
}

/// How the lines are to be.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Style {
    /// how many columns a line may hold
    pub width: usize,
    /// past this margin nothing more is broken
    pub max_indent: usize,
    /// What has been broken so many times over is broken no more. That bounds how deep the breaker goes, and what it costs, by the text alone.
    pub max_levels: u32,
    /// how much further in an item of an opened list stands
    pub item: usize,
    /// how much further in stands what follows a break at a joint
    pub piece: usize,
}

/// The breaker at work on some words.
pub struct Lines<'a> {
    words: &'a [Word],
    style: Style,
    /// how many columns the words before each one take
    upto: Vec<usize>,
    /// the number of the line that is being filled
    line: u32,
    /// each word's line
    of: Vec<u32>,
    /// each line's margin
    margins: Vec<usize>,
    stack: StackBudget,
    out_of_stack: bool,
}

impl<'a> Lines<'a> {
    pub fn new(words: &'a [Word], style: Style, stack: StackBudget) -> Lines<'a> {
        let mut upto = Vec::with_capacity(words.len() + 1);
        upto.push(0usize);
        for (k, word) in words.iter().enumerate() {
            upto.push(upto[k] + word.width);
        }
        Lines {
            words,
            style,
            upto,
            line: 0,
            of: vec![0; words.len()],
            margins: Vec::new(),
            stack,
            out_of_stack: false,
        }
    }

    /// The line of the word `k`.
    pub fn of(&self, k: usize) -> u32 {
        self.of[k]
    }

    /// The margin of the line `line`. It means something only for a line on which a word was put.
    pub fn margin(&self, line: u32) -> Option<usize> {
        self.margins.get(line as usize).copied()
    }

    /// The stack ran out: the numbers are not to be used.
    pub fn failed(&self) -> bool {
        self.out_of_stack
    }

    fn width(&self, from: usize, to: usize) -> usize {
        self.upto[to] - self.upto[from]
    }

    /// Puts the words `from..to` on the line in hand, whose margin is `margin` if it has none yet.
    fn put(&mut self, from: usize, to: usize, margin: usize) {
        self.of[from..to].fill(self.line);
        if from < to && self.margins.len() <= self.line as usize {
            self.margins.resize(self.line as usize + 1, margin);
        }
    }

    /// Lays the words out by their shape. The first line is indented by `margin`. A line that would be too wide has its bracketed lists opened, from the left, each that
    /// does not fit where it begins: an item a line; what follows a list that was opened, from its closer on, is fitted by itself. If the line has no list to open, or
    /// what stands before the first of them is too wide by itself and breaking narrows it, the line is broken at some of its joints ([`Self::joints_to_take`]). What
    /// then stands on a line is treated likewise.
    pub fn fit(&mut self, margin: usize) {
        self.fit_within(0, self.words.len(), margin, 0);
    }

    /// Puts as many words on each line as fit, whatever they are. The first line is indented by `margin`, and every other stands `piece` further in. A line
    /// ends before the last word that a line may be broken before ([`Break::May`], or the start of a list's item) and that leaves it within the width (at a
    /// [`Joint::Closer`] or a [`Joint::Field`] only where nothing else on the line will do). Where there is no such word it ends at the next word that may begin
    /// a line, and is too wide. No line is broken inside a list that fits on a line.
    ///
    /// It is for sentences, and for a term that [`Self::fit`] leaves too wide, or lays out in more room than its caller has. A long list written as a nest,
    /// `cons a (cons b (cons c …))`, is such a term: each nest stands further in, and all its closing brackets stand on the last line, at the deepest margin.
    pub fn fill(&mut self, margin: usize) {
        let (to, rest) = (self.words.len(), margin + self.style.piece);
        // (a list that fits on a line stays shut, all on one line: no line begins inside it)
        let (mut shut, mut k) = (vec![false; to], 0);
        while k < to {
            let fits = |close: &usize| rest + self.width(k, close + 1) <= self.style.width;
            match self.words[k].closes_at.filter(fits) {
                Some(close) => {
                    shut[k + 1..=close].fill(true);
                    k = close + 1;
                }
                None => k += 1,
            }
        }
        let may_begin_a_line = |k: usize| {
            let word = &self.words[k];
            !shut[k] && (matches!(word.before, Break::May(_)) || word.item_start)
        };
        let (mut start, mut margin) = (0, margin);
        while start < to {
            // (the first word stays, however wide it is)
            let joints = (start + 1..to).filter(|k| may_begin_a_line(*k));
            let fits = |end: usize| margin + self.width(start, end) <= self.style.width;
            let end = match fits(to) {
                true => to,
                false => {
                    // (between two closing brackets only where nothing else on the line will do, as at the end of a deep nest; in a long chain of
                    // projections only where that will not do either)
                    let (mut last_that_fits, mut at_a_closer, mut at_a_field, mut first) =
                        (None, None, None, None);
                    for joint in joints {
                        first = first.or(Some(joint));
                        if !fits(joint) {
                            break;
                        }
                        match self.words[joint].before {
                            Break::May(Joint::Closer) => at_a_closer = Some(joint),
                            Break::May(Joint::Field) => at_a_field = Some(joint),
                            _ => last_that_fits = Some(joint),
                        }
                    }
                    last_that_fits
                        .or(at_a_closer)
                        .or(at_a_field)
                        .or(first)
                        .unwrap_or(to)
                }
            };
            self.put(start, end, margin);
            if end < to {
                self.line += 1;
            }
            (start, margin) = (end, rest);
        }
    }

    /// [`Self::fit`] for the words `from..to`, which begin on the line in hand and came of breaking `level` times over.
    fn fit_within(&mut self, mut from: usize, to: usize, margin: usize, level: u32) {
        // (Each turn fits what follows a list that the turn before opened, from its closer on. A loop, and no call: lists side by side go no deeper.)
        loop {
            self.out_of_stack |= self.stack.exhausted();
            let whole = margin + self.width(from, to) <= self.style.width;
            let deep = margin > self.style.max_indent || level > self.style.max_levels;
            if whole || self.out_of_stack || deep {
                return self.put(from, to, margin);
            }
            // (A list that is opened far to the right would leave all that stands before it on one line. So the joints come first there, if that narrows
            // what stands before the list.)
            if let Some(list) = self.list_that_stands_too_far_to_the_right(from, to, margin)
                && self.a_joint_comes_before(list, from, to)
            {
                let joints = self.joints_to_take(from, to);
                return self.break_at(from, to, margin, level, &joints);
            }
            let (mut column, mut k, mut opened) = (margin, from, None);
            while k < to {
                self.put(k, k + 1, margin);
                let Some(close) = self.words[k].closes_at else {
                    column += self.width(k, k + 1);
                    k += 1;
                    continue;
                };
                if column + self.width(k, close + 1) <= self.style.width {
                    self.put(k, close + 1, margin);
                    column += self.width(k, close + 1);
                    k = close + 1;
                    continue;
                }
                let inside = self.words[k].depth + 1;
                let starts =
                    |j: &usize| self.words[*j].item_start && self.words[*j].depth == inside;
                let mut items: Vec<usize> = (k + 1..close).filter(starts).collect();
                items.push(close);
                for item in items.windows(2) {
                    self.line += 1;
                    self.fit_within(item[0], item[1], margin + self.style.item, level + 1);
                }
                self.line += 1;
                opened = Some(close);
                break;
            }
            match opened {
                Some(close) if close < to => from = close,
                // (a run can end inside a list: then nothing of it follows the closer)
                Some(close) => return self.put(close, close + 1, margin),
                None => {
                    let mut joints = self.joints_to_take(from, to);
                    // (a row of short pieces fills its lines: `1 ∷ 2 ∷ 3 ∷ …`)
                    let short = |two: &[usize]| two[1] - two[0] <= 2;
                    if joints.len() > 3 && joints.windows(2).all(short) {
                        joints = self.as_few_as_fit(from, to, margin, &joints);
                    }
                    return self.break_at(from, to, margin, level, &joints);
                }
            }
        }
    }

    /// The first list of `from..to` that does not fit where it begins, if what stands before it is too wide by itself, with the list's opening bracket.
    fn list_that_stands_too_far_to_the_right(
        &self,
        from: usize,
        to: usize,
        margin: usize,
    ) -> Option<usize> {
        let (mut column, mut k) = (margin, from);
        while k < to {
            let Some(close) = self.words[k].closes_at else {
                column += self.width(k, k + 1);
                k += 1;
                continue;
            };
            if column + self.width(k, close + 1) > self.style.width {
                return (column + self.width(k, k + 1) > self.style.width).then_some(k);
            }
            column += self.width(k, close + 1);
            k = close + 1;
        }
        None
    }

    /// Whether breaking the run `from..to` at its joints to take, then its first piece at that piece's, and so on, comes to a joint that stands no later than
    /// `list`. Only then do the breaks narrow what stands before the list. A run's joints to take are what is outermost in it, and may all stand behind the list:
    /// an arrow after an application that holds it. No more than [`ROUNDS`] pieces are looked into.
    fn a_joint_comes_before(&self, list: usize, from: usize, to: usize) -> bool {
        let mut to = to;
        for _ in 0..ROUNDS {
            match self.joints_to_take(from, to).first() {
                Some(first) if *first <= list => return true,
                Some(first) => to = *first,
                None => return false,
            }
        }
        false
    }

    /// Where the run `from..to` may be broken, if it must be. At its SHALLOWEST joints: those with the fewest brackets open around them. Of those, at the ones
    /// that come first ([`Joint`]), all of them. (Of a row of short pieces only some are then taken: [`Self::as_few_as_fit`].)
    ///
    /// A joint inside a list of the run does not count: a list is opened, an item a line, and not cut. The run need not be balanced: the last piece of a
    /// split ends with the closers of brackets further out.
    fn joints_to_take(&self, from: usize, to: usize) -> Vec<usize> {
        let rank = |j: usize| match self.words[j].before {
            Break::No | Break::May(Joint::Closer | Joint::Field) => None,
            Break::May(joint) => Some(joint),
        };
        let (mut joints, mut j) = (Vec::new(), from);
        while j < to {
            if j > from && rank(j).is_some() {
                joints.push(j);
            }
            j = self.words[j]
                .closes_at
                .map_or(j + 1, |close| close.max(j + 1));
        }
        let Some(shallowest) = joints.iter().map(|j| self.words[*j].depth).min() else {
            return joints;
        };
        // (They stand in one bracket, or in none, if no word between the first and the last of them is shallower. If they stand in brackets side by side: the
        // joints as deep as the run's first word.)
        let so_deep = |depth: u32| {
            joints
                .iter()
                .copied()
                .filter(move |j| self.words[*j].depth == depth)
        };
        let (first, last) = (so_deep(shallowest).next(), so_deep(shallowest).next_back());
        let in_one_bracket = (first.unwrap_or(from)..=last.unwrap_or(from))
            .all(|j| self.words[j].depth >= shallowest);
        let depth = match in_one_bracket {
            true => shallowest,
            false => self.words[from].depth,
        };
        // (Keep this loop as it is written.)
        let mut first = None;
        for joint in so_deep(depth).filter_map(rank) {
            if first.is_none_or(|least| joint < least) {
                first = Some(joint);
            }
        }
        so_deep(depth).filter(|j| rank(*j) == first).collect()
    }

    /// Those of `joints` at which the run `from..to`, which begins at `margin`, is broken if each line is to hold as many pieces as fit.
    fn as_few_as_fit(&self, from: usize, to: usize, margin: usize, joints: &[usize]) -> Vec<usize> {
        let rest = margin + self.style.piece;
        let (mut taken, mut start, mut margin) = (Vec::new(), from, margin);
        for (n, joint) in joints.iter().copied().enumerate() {
            let end = joints.get(n + 1).copied().unwrap_or(to);
            if margin + self.width(start, end) > self.style.width {
                taken.push(joint);
                (start, margin) = (joint, rest);
            }
        }
        taken
    }

    /// Breaks the run `from..to` before each of `joints`, and fits each piece: the first at `margin`, the others `piece` further in. With no joint nothing is done.
    fn break_at(&mut self, from: usize, to: usize, margin: usize, level: u32, joints: &[usize]) {
        if joints.is_empty() {
            return;
        }
        let mut start = from;
        for (n, end) in joints.iter().copied().chain([to]).enumerate() {
            self.line += u32::from(n > 0);
            let margin = match n > 0 {
                false => margin,
                true => margin + self.style.piece,
            };
            self.fit_within(start, end, margin, level + 1);
            start = end;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The words of `text`: what stands between its spaces. `^` before a word: an argument's joint; `>`: an arrow's; `~`: one between two closing brackets; `°`: one in
    /// a long chain of projections. `[` and `]` by themselves are a list, whose items begin after `[` and at each `|`.
    fn words(text: &str) -> (Vec<Word>, Vec<String>) {
        let (mut words, mut texts, mut depth, mut open): (Vec<Word>, Vec<String>, u32, Vec<usize>) =
            Default::default();
        let chunks: Vec<&str> = text.split(' ').collect();
        for (k, chunk) in chunks.iter().enumerate() {
            let (before, plain) = match chunk.chars().next() {
                Some('^') => (Break::May(Joint::Argument), &chunk[1..]),
                Some('>') => (Break::May(Joint::Arrow), &chunk[1..]),
                Some('~') => (Break::May(Joint::Closer), &chunk[1..]),
                Some('°') => (Break::May(Joint::Field), &chunk['°'.len_utf8()..]),
                _ => (Break::No, *chunk),
            };
            if plain == "]" {
                depth -= 1;
                let opener = open.pop().expect("a list is open");
                words[opener].closes_at = Some(k);
            }
            // (a closing bracket that is a word of its own has the depth of its opener)
            let closers = !plain.is_empty() && plain.chars().all(|c| c == ')' || c == '}');
            if closers {
                depth -= plain.len() as u32;
