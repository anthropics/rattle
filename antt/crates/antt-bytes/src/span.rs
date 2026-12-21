// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Source positions. Every token and every syntax node carries a byte range into the file it
//! came from, or, if a host built it and it stands in no text, a ticket ([`Span`]); line and column are computed from a table of line starts when a message needs
//! them (1-based for people) and by the lexer for layout (0-based code-point columns, spec §2.1).

/// A byte range `start..end` in the source text. Or a TICKET: the place of something that a host built and that stands in no text
/// (`antt_elab::names::NameTable::place`). [`Span::placed`] tells the two apart, and nothing outside this file does so by itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default, Hash)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

/// A host's own name for a place of its own: a node of its tree, a line of its file, whatever it likes. antt stores it and hands it back. It
/// never compares, orders or hashes one, and no verdict, key or record hangs on one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handle(pub u32);

/// What a [`Span`] is ([`Span::placed`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placed {
    /// a range of a text
    Written,
    /// the ticket of this number among those of its table: the table has the host's [`Handle`] for it
    Ticket(u32),
    /// [`Span::default`], which whoever has no place to give gives: the beginning of the text, or the module as a whole
    Nowhere,
}

/// Where a piece of a module begins, a declaration group say: at which byte of the text, and with which ticket. A place in the piece is kept
/// RELATIVE to that ([`Span::relative_to`]), and is found again wherever the piece stands later ([`Relative::at`]). A whole module begins at
/// [`Origin::default`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Origin {
    pub byte: u32,
    pub ticket: u32,
}

/// A place, counted from an [`Origin`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relative {
    /// a range of the text, in bytes after the origin's
    Bytes(u32, u32),
    /// a ticket, by how many come between the origin's and it
    Ticket(u32),
}

impl Relative {
    /// The place, with the piece now at `origin`. `None` if spans cannot say it.
    pub fn at(self, origin: Origin) -> Option<Span> {
        match self {
            Relative::Bytes(from, to) => {
                let (start, end) = (origin.byte.checked_add(from)?, origin.byte.checked_add(to)?);
                ((start | end) & TICKET == 0).then_some(Span { start, end })
            }
            Relative::Ticket(k) => Span::ticket(origin.ticket.checked_add(k)? as usize),
        }
    }
}

/// The bit that marks a ticket. A text is shorter than this ([`Span::reaches`]), so no range of a text has it.
const TICKET: u32 = 1 << 31;

impl Span {
    pub fn new(start: usize, end: usize) -> Span {
        Span {
            start: start as u32,
            end: end as u32,
        }
    }

    /// The ticket of the number `k`; `None` if there are no more.
    pub fn ticket(k: usize) -> Option<Span> {
        let k = u32::try_from(k).ok().filter(|k| k & TICKET == 0)?;
        Some(Span {
            start: TICKET | k,
            end: TICKET | k,
        })
    }

    #[inline]
    pub fn placed(self) -> Placed {
        match self.start & TICKET {
            0 if self == Span::default() => Placed::Nowhere,
            0 => Placed::Written,
            _ => Placed::Ticket(self.start & !TICKET),
        }
    }

    /// The place in words, for a message to whoever built a tree: "bytes 3..9", "ticket 4".
    pub fn in_words(self) -> String {
        match self.placed() {
            Placed::Ticket(k) => format!("ticket {k}"),
            Placed::Written | Placed::Nowhere => format!("bytes {}..{}", self.start, self.end),
        }
    }

    /// Whether this is a place of a module whose source is `src` and whose table has given out `tickets` tickets: a range of the source
    /// ([`Span::holds_in`]), or one of those tickets. What may be reported at; only a range may be sliced.
    pub fn is_a_place_of(self, src: &str, tickets: usize) -> bool {
        match self.placed() {
            // (a ticket is as [`Span::ticket`] makes it)
            Placed::Ticket(k) => (k as usize) < tickets && self.start == self.end,
            Placed::Written | Placed::Nowhere => self.holds_in(src),
        }
    }

    /// This place, counted from `origin`. `None` if it lies before that.
    #[inline]
    pub fn relative_to(self, origin: Origin) -> Option<Relative> {
        match self.placed() {
            Placed::Ticket(k) => Some(Relative::Ticket(k.checked_sub(origin.ticket)?)),
            Placed::Written | Placed::Nowhere => Some(Relative::Bytes(
                self.start.checked_sub(origin.byte)?,
                self.end.checked_sub(origin.byte)?,
            )),
        }
    }

    /// Whether spans can say every place of a text of `bytes` bytes: it is shorter than 2 GiB.
    pub fn reaches(bytes: usize) -> bool {
        bytes < TICKET as usize
    }

    /// The empty span at `at` (virtual layout tokens and end of file sit at one).
    pub fn at(at: usize) -> Span {
        Span::new(at, at)
    }

    /// The smallest span covering both. A ticket covers nothing and lies in nothing: of a ticket and a range of the text this is the range,
    /// and of two tickets the first.
    #[inline]
    pub fn join(self, other: Span) -> Span {
        match (self.start & TICKET != 0, other.start & TICKET != 0) {
            (_, true) => self,
            (true, false) => other,
            (false, false) => Span {
                start: self.start.min(other.start),
                end: self.end.max(other.end),
            },
        }
    }

    /// Whether `other` lies within this span.
    #[inline]
    pub fn covers(self, other: Span) -> bool {
        self.start <= other.start && other.start <= other.end && other.end <= self.end
    }

    #[inline]
    pub fn text(self, src: &str) -> &str {
        &src[self.start as usize..self.end as usize]
    }

    /// Whether this is a range of `src` on character boundaries (its start not after its end,
    /// neither past the text's end nor inside a character; so no ticket): what [`Span::text`] may slice and
    /// [`LineMap::line_col`] positions. The one statement of what every check of a position that
    /// does not come from `src`'s own tokens asks (`antt_elab::scope::Toks::holds`; a cached file's
    /// declaration sites and notes, `antt_elab::artifact::Header::sites_fit` and `notes_fit`).
    #[inline]
    pub fn holds_in(self, src: &str) -> bool {
        let (s, e) = (self.start as usize, self.end as usize);
        s <= e && src.is_char_boundary(s) && src.is_char_boundary(e)
    }
}

/// Line starts of a source text, for turning byte offsets into 1-based (line, column) pairs.
/// Columns count code points, as the layout rule does.
#[derive(Debug)]
pub struct LineMap {
    starts: Vec<u32>,
    /// Within a line longer than [`MARK_EVERY`] bytes: the offset of a character about every so many
    /// bytes, with the code points between the line's start and it; ascending. A column is counted
