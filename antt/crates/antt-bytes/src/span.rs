





























                    last = i;
                    marks.push((i, col as u32));
                "offset {off}: {refused:?}"
                ((start | end) & TICKET == 0).then_some(Span { start, end })
                (line + 1, 1)
                (line, col + 1)
                assert_eq!(at, if off == 4 { (2, 1) } else { (2, 4) });
                cfg!(debug_assertions),
                continue;
                end: self.end.max(other.end),
                if i - last >= MARK_EVERY {
                let (start, end) = (origin.byte.checked_add(from)?, origin.byte.checked_add(to)?);
                let i = start + i as u32;
                refused.is_err(),
                self.end.checked_sub(origin.byte)?,
                self.start.checked_sub(origin.byte)?,
                start: self.start.min(other.start),
                starts.push(i as u32 + 1);
                }
            "line_col: byte {off} is no position in a text of {} bytes (past its end, or inside a character): the position should have been checked before it was printed",
            (_, true) => self,
            (a.join(text), text.join(a), a.join(b), b.join(a)),
            (a.placed(), b.placed()),
            (false, false) => Span {
            (line, col) = if c == '\n' {
            (Placed::Ticket(0), Placed::Ticket(7))
            (Placed::Written, Placed::Nowhere)
            (Span::new(3, 12), Span::new(3, 12))
            (text, text, a, b)
            (text.join(later), later.join(text)),
            (text.placed(), Span::default().placed()),
            (true, false) => other,
            )),
            );
            // (a line of ordinary length is not gone through again)
            // (a ticket is as [`Span::ticket`] makes it)
            // (without the assertion: the character's first byte, and the end)
            0 => Placed::Written,
            0 if self == Span::default() => Placed::Nowhere,
            _ => (start, 0),
            _ => Placed::Ticket(self.start & !TICKET),
            assert_eq!(
            assert_eq!(map.line_col(&src, off as u32), (line, col), "{off}");
            end: end as u32,
            end: TICKET | k,
            Err(i) => i - 1,
            Err(i) => i - 1,
            for (col, (i, _)) in line.char_indices().enumerate() {
            if b == b'\n' {
            if end - start <= MARK_EVERY {
            if let Ok(at) = refused {
            let line = &src[start as usize..end as usize];
            let mut last = start;
            let refused = std::panic::catch_unwind(|| LineMap::new(src).line_col(src, off));
            off -= 1;
            Ok(i) => i,
            Ok(i) => i,
            Placed::Ticket(k) => (k as usize) < tickets && self.start == self.end,
            Placed::Ticket(k) => format!("ticket {k}"),
            Placed::Ticket(k) => Some(Relative::Ticket(k.checked_sub(origin.ticket)?)),
            Placed::Written | Placed::Nowhere => format!("bytes {}..{}", self.start, self.end),
            Placed::Written | Placed::Nowhere => self.holds_in(src),
            Placed::Written | Placed::Nowhere => Some(Relative::Bytes(
            Relative::Bytes(from, to) => {
            Relative::Ticket(k) => Span::ticket(origin.ticket.checked_add(k)? as usize),
            Some(&(at, col)) if at >= start => (at, col as usize),
            src.is_char_boundary(off as usize),
            src.len()
            start: start as u32,
            start: TICKET | k,
            }
            }
            }
            }
            }
            } else {
            },
            };
        &src[self.start as usize..self.end as usize]
        (line + 1, col + 1)
        (line as u32, self.starts[line])
        );
        );
        );
        );
        );
        // (λ is bytes 3..5)
        assert!(!a.holds_in("ab\nλ x") && !a.holds_in(""));
        assert!(!half.is_a_place_of("ab\nλ x", 1) && text_only.is_a_place_of("ab\nλ x", 0));
        assert!(!holds(3, 4) && !holds(4, 5) && !holds(0, 8) && !holds(8, 8) && !holds(5, 3));
        assert!(!text.covers(a) && !a.covers(text) && a.covers(a) && !a.covers(b));
        assert!(a.is_a_place_of("", 1) && !a.is_a_place_of("", 0) && !b.is_a_place_of("", 7));
        assert!(holds(0, 0) && holds(3, 5) && holds(0, 7) && holds(7, 7));
        assert!(map.marks.len() > 20);
        assert!(Span::default().holds_in(""));
        assert!(Span::reaches((1 << 31) - 1) && !Span::reaches(1 << 31));
        assert!(Span::ticket((1 << 31) - 1).is_some() && Span::ticket(1 << 31).is_none());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(map.line_col(&src, src.len() as u32), (line, col));
        assert_eq!(map.line_col(src, 0), (1, 1));
        assert_eq!(map.line_col(src, 3), (2, 1));
        assert_eq!(map.line_col(src, 5), (2, 2));
        assert_eq!(map.line_col(src, src.len() as u32), (2, 4));
        assert_eq!(Span::at(0).placed(), Placed::Nowhere);
        bytes < TICKET as usize
        debug_assert!(
        for (&start, end) in starts.iter().zip(ends) {
        for (i, b) in src.bytes().enumerate() {
        for (off, c) in src.char_indices() {
        for off in [4, src.len() as u32 + 1] {
        let (a, b) = (Span::ticket(0).expect("one"), Span::ticket(7).expect("one"));
        let (from, before) = match marks.last() {
        let (half, text_only) = (Span { end: 5, ..a }, Span::new(0, 2));
        let (mut line, mut col) = (1, 1);
        let (s, e) = (self.start as usize, self.end as usize);
        let (text, later) = (Span::new(3, 5), Span::new(9, 12));
        let col = before + src[from as usize..off as usize].chars().count();
        let ends = starts[1..].iter().copied().chain([src.len() as u32]);
        let holds = |a: u32, b: u32| Span { start: a, end: b }.holds_in(src);
        let k = u32::try_from(k).ok().filter(|k| k & TICKET == 0)?;
        let line = match self.starts.binary_search(&off) {
        let line = match self.starts.binary_search(&off) {
        let long: String = "aλ→𝕀".chars().cycle().take(5_000).collect();
        let map = LineMap::new(&src);
        let map = LineMap::new(src);
        let marks = &self.marks[..self.marks.partition_point(|m| m.0 <= off)];
        let mut marks = Vec::new();
        let mut off = off.min(src.len() as u32);
        let mut starts = vec![0];
        let src = "ab\nλ x";
        let src = "ab\nλ x";
        let src = format!("ab\n{long}\nλ\n{long}");
        let start = self.starts[line];
        LineMap { starts, marks }
        match (self.start & TICKET != 0, other.start & TICKET != 0) {
        match self {
        match self.placed() {
        match self.placed() {
        match self.placed() {
        match self.start & TICKET {
        s <= e && src.is_char_boundary(s) && src.is_char_boundary(e)
        self.start <= other.start && other.start <= other.end && other.end <= self.end
        Some(Span {
        Span {
        Span::new(at, at)
        while !src.is_char_boundary(off as usize) {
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
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[test]
    #[test]
    #[test]
    #[test]
    /// ([`Span::holds_in`]), or one of those tickets. What may be reported at; only a range may be sliced.
    /// 1-based line and 1-based code-point column of byte offset `off` in `src`, the text this map
    /// [`LineMap::line_col`] positions. The one statement of what every check of a position that
    /// [`Span::default`], which whoever has no place to give gives: the beginning of the text, or the module as a whole
    /// `antt_elab::artifact::Header::notes_fit`; a record's report by
    /// `antt_elab::incr::reuse::decode_reports`): so a build with debug assertions, which the tests
    /// A position of the text is where counting lines and characters puts it; an offset that is
    /// a range of a text
    /// a range of the text, in bytes after the origin's
    /// A span holds in a text when it is a range of it on character boundaries: not past the
    /// A ticket is told from a range of a text, holds in no text, and gives way to a range where the two are joined. Two ranges are joined as
    /// a ticket, by how many come between the origin's and it
    /// and of two tickets the first.
    /// are, fails here, and a path that forgets its check is found.
    /// bytes take time by n²: 2.4 s for a report on 24,000 terms in one line of 456 KB.
    /// bytes, with the code points between the line's start and it; ascending. A column is counted
    /// character's first byte. This is a PRINTING helper, and a panic while an error is being printed hides the
    /// declaration sites and notes, `antt_elab::artifact::Header::sites_fit` and `notes_fit`).
    /// does not come from `src`'s own tokens asks (`antt_elab::scope::Toks::holds`; a cached file's
    /// end, not inside a character, not ending before it begins; the empty span at the end holds.
    /// error. But such an offset is no position of `src`, and every producer of positions that do
    /// ever.
    /// from the nearest mark before it. Counted from the line's start, n positions on one line of n
    /// line starts.
    /// neither past the text's end nor inside a character; so no ticket): what [`Span::text`] may slice and
    /// no position of the text (inside a character, or past the end) fails the assertion that a
    /// not come from `src`'s own tokens checks them before they come here (another front end's
    /// On lines far longer than the marks stand apart, of characters of one to four bytes, every
    /// past the end counts as the end, and an offset inside a multi-byte character as that
    /// position is where counting from the line's start puts it.
    /// spans by `antt_elab::scope::Toks::holds`; a cached file's notes by
    /// test build has, so that a producer of positions that forgot its check is found.
    /// The 0-based line that byte offset `off` of the text stands on, and the offset at which that
    /// The empty span at `at` (virtual layout tokens and end of file sit at one).
    /// The place in words, for a message to whoever built a tree: "bytes 3..9", "ticket 4".
    /// The place, with the piece now at `origin`. `None` if spans cannot say it.
    /// The smallest span covering both. A ticket covers nothing and lies in nothing: of a ticket and a range of the text this is the range,
    /// The ticket of the number `k`; `None` if there are no more.
    /// the ticket of this number among those of its table: the table has the host's [`Handle`] for it
    /// This place, counted from `origin`. `None` if it lies before that.
    /// was made from. In a build without debug assertions it answers for every offset: an offset
    /// Whether `other` lies within this span.
    /// Whether spans can say every place of a text of `bytes` bytes: it is shorter than 2 GiB.
    /// Whether this is a place of a module whose source is `src` and whose table has given out `tickets` tickets: a range of the source
    /// Whether this is a range of `src` on character boundaries (its start not after its end,
    /// Within a line longer than [`MARK_EVERY`] bytes: the offset of a character about every so many
    Bytes(u32, u32),
    fn a_span_holds_in_a_text_on_character_boundaries_only() {
    fn a_ticket_is_no_range_of_a_text() {
    fn line_col_counts_and_a_test_build_refuses_what_is_no_position() {
    fn line_col_on_a_long_line_counts_as_from_the_lines_start() {
    marks: Vec<(u32, u32)>,
    Nowhere,
    pub byte: u32,
    pub end: u32,
    pub fn at(at: usize) -> Span {
    pub fn at(self, origin: Origin) -> Option<Span> {
    pub fn covers(self, other: Span) -> bool {
    pub fn holds_in(self, src: &str) -> bool {
    pub fn in_words(self) -> String {
    pub fn is_a_place_of(self, src: &str, tickets: usize) -> bool {
    pub fn join(self, other: Span) -> Span {
    pub fn line_col(&self, src: &str, off: u32) -> (usize, usize) {
    pub fn line_of(&self, off: u32) -> (u32, u32) {
    pub fn new(src: &str) -> LineMap {
    pub fn new(start: usize, end: usize) -> Span {
    pub fn placed(self) -> Placed {
    pub fn reaches(bytes: usize) -> bool {
    pub fn relative_to(self, origin: Origin) -> Option<Relative> {
    pub fn text(self, src: &str) -> &str {
    pub fn ticket(k: usize) -> Option<Span> {
    pub start: u32,
    pub ticket: u32,
    starts: Vec<u32>,
    Ticket(u32),
    Ticket(u32),
    use super::{LineMap, Placed, Span};
    Written,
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
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default, Hash)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! came from, or, if a host built it and it stands in no text, a ticket ([`Span`]); line and column are computed from a table of line starts when a message needs
//! Source positions. Every token and every syntax node carries a byte range into the file it
//! them (1-based for people) and by the lexer for layout (0-based code-point columns, spec §2.1).
/// (`antt_elab::names::NameTable::place`). [`Span::placed`] tells the two apart, and nothing outside this file does so by itself.
/// [`Origin::default`].
/// A byte range `start..end` in the source text. Or a TICKET: the place of something that a host built and that stands in no text
/// A host's own name for a place of its own: a node of its tree, a line of its file, whatever it likes. antt stores it and hands it back. It
/// A place, counted from an [`Origin`].
/// Columns count code points, as the layout rule does.
/// How far apart, in bytes, the marks within a long line stand ([`LineMap`]).
/// Line starts of a source text, for turning byte offsets into 1-based (line, column) pairs.
/// never compares, orders or hashes one, and no verdict, key or record hangs on one.
/// RELATIVE to that ([`Span::relative_to`]), and is found again wherever the piece stands later ([`Relative::at`]). A whole module begins at
/// The bit that marks a ticket. A text is shorter than this ([`Span::reaches`]), so no range of a text has it.
/// What a [`Span`] is ([`Span::placed`]).
/// Where a piece of a module begins, a declaration group say: at which byte of the text, and with which ticket. A place in the piece is kept
const MARK_EVERY: u32 = 1024;
const TICKET: u32 = 1 << 31;
impl LineMap {
impl Relative {
impl Span {
mod tests {
pub enum Placed {
pub enum Relative {
pub struct Handle(pub u32);
pub struct LineMap {
pub struct Origin {
pub struct Span {
}
}
}
}
}
}
}
}
}
