// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A name is a dotted run of SEGMENTS, and a segment is either a user's or one that antt made. The kernel keeps the name as the string that is printed here.
//!
//! Other code has this from `antt_text::names`. `antt-tree` compiles this file by its path, so it names nothing else of this crate.

use std::fmt::{Display, Formatter, Result};

/// What a segment that antt made begins with. No name of the surface language holds it, escaped or not, so a name reads back as the segments that it was printed from.
const MARK: char = '@';

/// One segment of a name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Segment<'n> {
    /// What a text or a host declared. (A core file may take any string for a name, so this is all that is not [`Segment::Made`].)
    User(&'n str),
    Made(Made<'n>),
}

/// A segment that antt made: one case for each source of names.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Made<'n> {
    /// `f.@3`: a motive, a case or a solution that is worth sharing
    Shared(u32),
    /// `f.@call-1`: the term that a tactic's call gave in a clause of `f`
    Call(u32),
    /// `x.@unfold-1`: the constant that an `unfold … in` of `x` stands for
    Form(u32),
    /// `@passing-0`: a definition that is admitted for one question and then withdrawn
    Passing(u32),
    /// `f.@clauses`: the equations of those clauses of `f` that call a function of its block
    Clauses,
    /// `f.@where.g`: what follows is a function of a `where` block of `f`
    Where,
    /// `f.@where.g.@again-2`: the second definition that would have the name before it
    Again(u32),
    /// `f.@unfolding`: the definition that holds the body of a sealed `f`
    Unfolding,
    /// `h.@abbrev`: the twin of an `abbrev` of a `module _` block
    Abbrev,
    /// `hint.@generated`: what stands before it is a hint, and no text's name
    Generated,
    /// `Y.@belows`: the record of the `Below`s of a `mutual` signature, whose first sort is `Y`
    Belows,
    /// `f.@elim`: the variable to which the compiler of matches binds the eliminator of `f`
    Eliminator,
    /// `M.@{even,odd}`: the proposition symbol under which these definitions of `M` unfold. It is the last segment, and holds what stands between the braces.
    Symbol(&'n str),
}

impl Made<'_> {
    /// The name that goes on from `of` with this segment.
    pub fn below(self, of: &str) -> String {
        format!("{of}.{self}")
    }

    /// [`Made::below`] read back: what `name` goes on from, if this is its last segment.
    pub fn above(self, name: &str) -> Option<&str> {
        let (of, last) = cut_before_its_last(name);
        of.filter(|_| Made::at_the_start_of(last) == Some((self, "")))
    }

    /// The segment with which `text` begins, if antt made it, and what follows it.
    pub fn at_the_start_of(text: &str) -> Option<(Made<'_>, &str)> {
        let text = text.strip_prefix(MARK)?;
        if let Some(members) = text.strip_prefix('{') {
            let (members, rest) = members.split_once('}')?;
            return Some((Made::Symbol(members), rest));
        }
        let (word, rest) = text.split_at(text.bytes().take_while(u8::is_ascii_lowercase).count());
        let (numbered, rest): (fn(u32) -> Made<'static>, _) = match word {
            "where" => return Some((Made::Where, rest)),
            "unfolding" => return Some((Made::Unfolding, rest)),
            "abbrev" => return Some((Made::Abbrev, rest)),
            "generated" => return Some((Made::Generated, rest)),
            "belows" => return Some((Made::Belows, rest)),
            "elim" => return Some((Made::Eliminator, rest)),
            "clauses" => return Some((Made::Clauses, rest)),
            "" => (Made::Shared, rest),
            "call" => (Made::Call, rest.strip_prefix('-')?),
            "unfold" => (Made::Form, rest.strip_prefix('-')?),
            "passing" => (Made::Passing, rest.strip_prefix('-')?),
            "again" => (Made::Again, rest.strip_prefix('-')?),
            _ => return None,
        };
        let (digits, rest) = rest.split_at(rest.bytes().take_while(u8::is_ascii_digit).count());
        let k = (digits.parse().ok()).filter(|_| digits == "0" || !digits.starts_with('0'))?;
        Some((numbered(k), rest))
    }
}

impl Display for Made<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Made::Shared(k) => write!(f, "{MARK}{k}"),
            Made::Call(k) => write!(f, "{MARK}call-{k}"),
            Made::Form(k) => write!(f, "{MARK}unfold-{k}"),
            Made::Passing(k) => write!(f, "{MARK}passing-{k}"),
            Made::Clauses => write!(f, "{MARK}clauses"),
            Made::Where => write!(f, "{MARK}where"),
            Made::Again(k) => write!(f, "{MARK}again-{k}"),
            Made::Unfolding => write!(f, "{MARK}unfolding"),
            Made::Abbrev => write!(f, "{MARK}abbrev"),
            Made::Generated => write!(f, "{MARK}generated"),
            Made::Belows => write!(f, "{MARK}belows"),
            Made::Eliminator => write!(f, "{MARK}elim"),
            Made::Symbol(members) => write!(f, "{MARK}{{{members}}}"),
        }
    }
}

impl Display for Segment<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Segment::User(text) => f.write_str(text),
