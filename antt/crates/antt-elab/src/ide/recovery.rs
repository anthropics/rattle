





















                (parses && tried != *text).then_some((tried, stretch, with))
                depth += 1;
                depth -= 1;
                end: begins + line.trim_end().len(),
                from = if depth == 0 { at + 2 } else { from };
                indent: indent + usize::from(closes(words)),
                let holds = depth == 0 && !text[from..at].trim().is_empty();
                let parses = error_in(&tried[..end.max(stretch.end)]).is_none();
                let tried = put_aside(text, &stretch, with);
                return holds.then_some(from..at);
                start: begins + indent,
            && earlier.span.start < error.span.start
            && left.get() > 0
            && let above = lines.0[lines.outermost(line)].start
            && let Some(earlier) = error_in(&text[..above])
            (!words.is_empty()).then(|| Line {
            .chain([(whole, NOTHING)])
            .chain(rest.map(|rest| (rest, HOLE)))
            .chain(right_sides(text, &short))
            .chain(right_sides(text, &whole))
            .filter(|(_, it, with)| !it.is_empty() && (*with != HOLE_APART || is_blank(it)))
            .find_map(|(end, stretch, with)| {
            .take_while(|_| left.get() > 0)
            [cut, Some(within.end)].map(|end| Some((place(first)..end?, HOLE)))
            [fits.then_some((there, HOLE_APART)), None]
            _ => {}
            b"!}" if depth > 0 && at >= from => {
            b"{!" => {
            break;
            declares: declares.filter(|_| is_an_item).map(str::to_owned),
            error = earlier;
            from += line.len();
            let begins = from;
            let blanks = &rest[..rest.len() - rest.trim_start().len()];
            let cut = cut.map(|cut| text[..cut].trim_end().len());
            let cut = words.find(|word| *word == "where").map(place);
            let end = item(line).end;
            let first = words.find(|it| *it != "pub");
            let fits = blanks.is_ascii() && room >= HOLE_APART.len();
            let indent = line.len() - words.len();
            let is_the_end = blanks.len() == rest.len();
            let mut words = text[self.0[*line].start..].split_whitespace();
            let rest = &text[after..];
            let room = (blanks.rfind('\n').filter(|_| !is_the_end)).unwrap_or(blanks.len());
            let there = after..after + HOLE_APART.len();
            let words = line.trim_start();
            matches!(first, Some("module" | "mod" | "mutual"))
            next = Some(error);
            return None;
            so_far.errors.push(error);
            span,
            tries(&plain, &lines, line).map(move |(stretch, with)| (end, stretch, with))
            |it: &Range<usize>| text.get(it.clone()).is_some_and(|it| it.trim().is_empty());
            }
            }
            })
            });
        (None, _) => [None, None],
        (probes(text, &whole).take(4).map(|inside| (inside, NOTHING)))
        (so_far.aside).retain(|it| it.span.start < span.start);
        (Some(_), Some(first)) => {
        (Some(after), None) => {
        // (a `use … syntax` line can't be put aside: the text below would parse differently)
        // (a last line that begins with a closing bracket may close what was opened above)
        // (a tab, say)
        // (in a `do` block a hole can stand for all the lines that are left)
        // (the last line break before what follows stays)
        // (the lexer's errors come before the parser's, wherever they stand, so look for an earlier one above)
        [before.or(here), before.and(here)]
        aside: Vec::new(),
        bytes.filter(|it| **it != b'\n').for_each(|it| *it = b' ');
        depth += word.matches(['(', '[', '{', '⦃']).count() as i32;
        depth -= word.matches([')', ']', '}', '⦄']).count() as i32;
        errors: Vec::new(),
        found
        if !so_far.errors.contains(&error) {
        if with == NOTHING && words.any(|it| it == "use") && words.any(|it| it == "syntax") {
        left.set(left.get().saturating_sub(1));
        let (before, here) = (begun.checked_sub(1), here.then_some(begun));
        let (text, plain) = (&so_far.text, without_comments(&so_far.text));
        let all = text.split_inclusive('\n').filter_map(|line| {
        let at_fault = |line: &usize| error_in(&text[..item(*line).end]).is_some();
        let begun = self.0.partition_point(|line| line.start < at);
        let begun = self.0.partition_point(|line| line.start <= at);
        let blamed = lines.blamed(error.span.start as usize);
        let by_lines = (blamed.into_iter().flatten().filter(at_fault)).flat_map(|line| {
        let bytes = plain[at.start as usize..at.end as usize].iter_mut();
        let declares = (plain[stretch.clone()].split_whitespace()).find(|word| !is_a_mark(word));
        let found = (odd.into_iter().chain(by_lines))
        let found = depth == 0 && matches!(*word, "=" | "←" | "↦");
        let further = |next: &&Line| next.indent > self.0[line].indent;
        let here = self.0.get(begun).is_some_and(|line| line.start == at);
        let holds_items = |line: &usize| {
        let indent = Some(self.0[line].indent).filter(|it| *it > 0)?;
        let is_a_mark = |word: &&str| MARKS.contains(word);
        let is_an_item = with == NOTHING && lines.0.iter().any(|it| it.start == stretch.start);
        let is_blank =
        let item = |line: usize| lines.item_around(&plain, lines.0[line].start);
        let last = self.0[line + 1..].iter().take_while(further).last();
        let last = text[whole.clone()].rsplit_once('\n');
        let line = std::iter::successors(begun.checked_sub(1), up).last();
        let lines = Lines::of(&plain);
        let mut from = 0;
        let mut words = plain[stretch.clone()].split(|c: char| !c.is_alphabetic());
        let next = self.0.partition_point(|line| line.start < whole.end);
        let odd = odd.map(|it| (lines.item_around(&plain, it.start).end, it, NOTHING));
        let odd = Some(error.span.start as usize..error.span.end as usize).filter(is_blank);
        let rest = (lines.above(it)).map(|above| whole.start..lines.with_what_continues(above).end);
        let short = last.filter(|(_, last)| closes(last.trim_start()));
        let short = whole.start..whole.start + short.map_or(0, |(it, _)| it.trim_end().len());
        let Some((tried, stretch, with)) = found else {
        let span = Span::new(stretch.start, stretch.end);
        let up = std::iter::successors(Some(line), |it| self.above(*it));
        let up = |it: &usize| self.above(*it).filter(|above| !holds_items(above));
        let whole = line.map_or(0..0, |line| self.with_what_continues(line));
        let whole = lines.with_what_continues(it);
        Lines(all.collect())
        match &text.as_bytes()[at..at + 2] {
        next = error_in(&tried);
        None
        read(text).err()
        return Some(so_far);
        self.0[..line].iter().rposition(|it| it.indent < indent)
        self.0[line].start..last.unwrap_or(&self.0[line]).end
        so_far.aside.push(Aside {
        so_far.text = tried;
        text: written.to_owned(),
        up.last().unwrap_or(line)
        while let Some(line) = lines.blamed(error.span.start as usize)[0]
        whole.start..self.0.get(next).map_or(text.len(), |line| line.start)
        {
        }
        }
        }
        }
        }
        }
        });
        });
        });
        };
        };
    "abbrev",
    "axiom",
    "data",
    "instance",
    "pattern",
    "pub",
    "record",
    "unfoldable",
    (so_far.aside).retain(|it| it.span.start < span.start);
    (within.start..end).filter_map(move |at| {
    // (no try held: all from this top-level item on is put aside)
    /// as long as the text that was written
    /// in bytes; one more if it begins with a closing bracket, which may stand at its block's column and continues the line above
    /// its first character
    /// just past its last character
    /// of a stretch that begins a line and is all blanks: its first word after the [`MARKS`]; of a signature, the declared name
    /// The line with those below it that are indented further.
    /// The lines to blame for an error at `at`. An error at a line's first character mostly says that the line before it is unfinished.
    /// The nearest line above that is indented less.
    /// The signature, clause or other item of the file, or of a `module` or `mutual` block, in which `at` lies, with the blanks after it.
    /// why stretches were put aside
    [&text[..stretch.start], &blanks, &text[stretch.end..]].concat()
    blanks.replace_range(..with.len(), with);
    end: usize,
    fn above(&self, line: usize) -> Option<usize> {
    fn blamed(&self, at: usize) -> [Option<usize>; 2] {
    fn outermost(&self, line: usize) -> usize {
    fn with_what_continues(&self, line: usize) -> Range<usize> {
    for (at, _) in crate::token::comments(text, 0, text.len()).filter(ends) {
    indent: usize,
    let (mut depth, mut from) = (0usize, 0);
    let after = sign.map(|sign| place(sign) + sign.len());
    let blank = |byte: u8| if byte == b'\n' { '\n' } else { ' ' };
    let declares = None;
    let end = within.end.saturating_sub(1);
    let ends = |(_, it): &(_, _)| *it != crate::token::Comment::Block { closed: false };
    let error_in = |text: &str| {
    let first = read(written).err()?;
    let first = words.clone().next().filter(|word| *word != "where");
    let left = std::cell::Cell::new(READINGS);
    let line = lines.blamed(error.span.start as usize)[0]?;
    let lines = Lines::of(&plain);
    let mut blanks: String = text[stretch.clone()].bytes().map(blank).collect();
    let mut depth = 0i32;
    let mut next = Some(first.clone());
    let mut plain = text.as_bytes().to_vec();
    let mut so_far = Mended {
    let mut words = text[within.clone()].split_whitespace();
    let place = |word: &str| word.as_ptr() as usize - text.as_ptr() as usize;
    let plain = without_comments(&so_far.text);
    let rest = lines.0[lines.outermost(line)].start..written.len();
    let sides = match (after, first) {
    let sign = words.find(|word| {
    let Some(error) = next else {
    let span = Span::new(rest.start, rest.end);
    line: usize,
    lines: &'t Lines,
    pub(super) aside: Vec<Aside>,
    pub(super) declares: Option<String>,
    pub(super) errors: Vec<SyntaxError>,
    pub(super) fn item_around(&self, text: &str, at: usize) -> Range<usize> {
    pub(super) fn of(text: &str) -> Lines {
    pub(super) span: Span,
    pub(super) text: String,
    read(&so_far.text).ok()?;
    read: &dyn Fn(&str) -> Result<(), SyntaxError>,
    sides.into_iter().flatten()
    so_far.aside.push(Aside { span, declares });
    so_far.errors.push(error);
    so_far.text = put_aside(&so_far.text, &rest, NOTHING);
    Some(so_far)
    start: usize,
    std::iter::successors(Some(line), |it| lines.above(*it)).flat_map(move |it| {
    String::from_utf8(plain).expect("whole characters were replaced")
    text: &'t str,
    text: &'t str,
    text: &str,
    while let Some(mut error) = next.take_if(|it| it.kind != SyntaxErrorKind::ResourceLimit) {
    within: &Range<usize>,
    within: &Range<usize>,
    words.starts_with([')', ']', '}', '⦄']) || words.starts_with("!}")
    written: &str,
    }
    }
    }
    }
    }
    }
    }
    }
    })
    })
    });
    };
    };
    };
    };
) -> impl Iterator<Item = (Range<usize>, With)> + 't {
) -> impl Iterator<Item = (Range<usize>, With)> + use<> {
) -> impl Iterator<Item = Range<usize>> + use<'t> {
) -> Option<Mended> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A text that does not parse, made to parse for the editor. What cannot be read is put aside: blanks stand in its place, byte for
//! byte, so every other byte offset stays, and a hole stands there if a term can.
/// `None` if `written` parses, if it cannot be made to, or if a `use … syntax` line is at fault. `read` parses a text. The items are mended from the top: a try counts if
/// `text` with blanks for its comments, except an unclosed `{-`.
/// A line that is not blank.
/// A stretch that was put aside.
/// all down to the end of its item parses.
/// has room for a hole.
/// How many parses are tried before all from the first error on is put aside.
/// The lines of a text that has no comments ([`without_comments`]).
/// The stretches to try where `line` is blamed, from it outward.
/// What each outermost `{! … !}` in `within` holds, if anything.
/// What follows the first `=`, `←` or `↦` of `within` that stands in no bracket: up to a `where`, and up to the end. Where nothing follows, a blank that
/// What stands at the beginning of the blanks.
];
const HOLE: With = "?";
const HOLE_APART: With = " ?";
const MARKS: [&str; 8] = [
const NOTHING: With = "";
const READINGS: usize = 96;
fn closes(words: &str) -> bool {
fn probes<'t>(
fn put_aside(text: &str, stretch: &Range<usize>, with: With) -> String {
fn right_sides(
fn tries<'t>(
impl Lines {
pub(super) fn mended(
pub(super) fn without_comments(text: &str) -> String {
pub(super) struct Aside {
pub(super) struct Lines(Vec<Line>);
pub(super) struct Mended {
struct Line {
type With = &'static str;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::span::Span;
use std::ops::Range;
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
