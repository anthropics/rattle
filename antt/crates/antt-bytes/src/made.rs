























            "" => (Made::Shared, rest),
            "abbrev" => return Some((Made::Abbrev, rest)),
            "again" => (Made::Again, rest.strip_prefix('-')?),
            "belows" => return Some((Made::Belows, rest)),
            "call" => (Made::Call, rest.strip_prefix('-')?),
            "clauses" => return Some((Made::Clauses, rest)),
            "elim" => return Some((Made::Eliminator, rest)),
            "generated" => return Some((Made::Generated, rest)),
            "passing" => (Made::Passing, rest.strip_prefix('-')?),
            "unfold" => (Made::Form, rest.strip_prefix('-')?),
            "unfolding" => return Some((Made::Unfolding, rest)),
            "where" => return Some((Made::Where, rest)),
            _ => return None,
            end += text.len() + 1;
            let (members, rest) = members.split_once('}')?;
            Made::Abbrev => write!(f, "{MARK}abbrev"),
            Made::Again(k) => write!(f, "{MARK}again-{k}"),
            Made::Belows => write!(f, "{MARK}belows"),
            Made::Call(k) => write!(f, "{MARK}call-{k}"),
            Made::Clauses => write!(f, "{MARK}clauses"),
            Made::Eliminator => write!(f, "{MARK}elim"),
            Made::Form(k) => write!(f, "{MARK}unfold-{k}"),
            Made::Generated => write!(f, "{MARK}generated"),
            Made::Passing(k) => write!(f, "{MARK}passing-{k}"),
            Made::Shared(k) => write!(f, "{MARK}{k}"),
            Made::Symbol(members) => write!(f, "{MARK}{{{members}}}"),
            Made::Unfolding => write!(f, "{MARK}unfolding"),
            Made::Where => write!(f, "{MARK}where"),
            None
            return Some((Made::Symbol(members), rest));
            Segment::Made(made) => made.fmt(f),
            Segment::User(text) => f.write_str(text),
        _ => Segment::User(text),
        false => members,
        format!("{of}.{self}")
        if let Some(members) = text.strip_prefix('{') {
        let (digits, rest) = rest.split_at(rest.bytes().take_while(u8::is_ascii_digit).count());
        let (numbered, rest): (fn(u32) -> Made<'static>, _) = match word {
        let (of, last) = cut_before_its_last(name);
        let (word, rest) = text.split_at(text.bytes().take_while(u8::is_ascii_lowercase).count());
        let k = (digits.parse().ok()).filter(|_| digits == "0" || !digits.starts_with('0'))?;
        let text = text.strip_prefix(MARK)?;
        made_last(name),
        match self {
        match self {
        None => (None, name),
        None | Some(Made::Symbol(_)) => name,
        of.filter(|_| Made::at_the_start_of(last) == Some((self, "")))
        return None;
        Segment::Made(made) => Some(made),
        Segment::Made(made) => Some(made),
        Segment::Made(made) => Some(made),
        Segment::User(_) => None,
        Segment::User(_) => None,
        Segment::User(text) => {
        Some((made, "")) => Segment::Made(made),
        Some((numbered(k), rest))
        Some(_) => &name[..end.saturating_sub(1)],
        Some(dot) => (Some(&name[..dot]), &name[dot + 1..]),
        Some(Shared(_) | Call(_) | Form(_) | Passing(_) | Again(_) | Belows | Clauses)
        true => vec![symbol.to_string()],
        |(home, own): (&str, Vec<&str>)| own.iter().map(|own| format!("{home}{own}")).collect();
        }
        }
        }
        }
        };
    &declared[made_for(declared).rfind('.').map_or(0, |dot| dot + 1)..]
    (texts.chain([last])).map(|text| match Made::at_the_start_of(text) {
    )
    /// [`Made::below`] read back: what `name` goes on from, if this is its last segment.
    /// `@passing-0`: a definition that is admitted for one question and then withdrawn
    /// `f.@3`: a motive, a case or a solution that is worth sharing
    /// `f.@call-1`: the term that a tactic's call gave in a clause of `f`
    /// `f.@clauses`: the equations of those clauses of `f` that call a function of its block
    /// `f.@elim`: the variable to which the compiler of matches binds the eliminator of `f`
    /// `f.@unfolding`: the definition that holds the body of a sealed `f`
    /// `f.@where.g.@again-2`: the second definition that would have the name before it
    /// `f.@where.g`: what follows is a function of a `where` block of `f`
    /// `h.@abbrev`: the twin of an `abbrev` of a `module _` block
    /// `hint.@generated`: what stands before it is a hint, and no text's name
    /// `M.@{even,odd}`: the proposition symbol under which these definitions of `M` unfold. It is the last segment, and holds what stands between the braces.
    /// `x.@unfold-1`: the constant that an `unfold … in` of `x` stands for
    /// `Y.@belows`: the record of the `Below`s of a `mutual` signature, whose first sort is `Y`
    /// The name that goes on from `of` with this segment.
    /// The segment with which `text` begins, if antt made it, and what follows it.
    /// What a text or a host declared. (A core file may take any string for a name, so this is all that is not [`Segment::Made`].)
    Abbrev,
    Again(u32),
    Belows,
    Call(u32),
    Clauses,
    Eliminator,
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
    Form(u32),
    format!("{}.{g}", Made::Where.below(f))
    Generated,
    let (before, last) = cut_before_its_last(name);
    let (mut end, mut all) = (0, segments(name));
    let brace = name.strip_suffix('}').and_then(|it| it.find('{'));
    let first = all.find_map(|it| match it {
    let home = made.above(symbol).map_or(0, |module| module.len() + 1);
    let made @ Made::Symbol(members) = made_last(symbol)? else {
    let members = symbol_members(symbol);
    let texts = before.into_iter().flat_map(|it| it.split('.'));
    let whole =
    Made(Made<'n>),
    match first {
    match members.is_empty() {
    match name[..brace.unwrap_or(name.len())].rfind('.') {
    match segments(name).next()? {
    match segments(name).next_back()? {
    matches!(
    matches!(made_last(name), Some(Made::Call(_)))
    matches!(made_last(name), Some(Made::Form(_)))
    Passing(u32),
    pub fn above(self, name: &str) -> Option<&str> {
    pub fn at_the_start_of(text: &str) -> Option<(Made<'_>, &str)> {
    pub fn below(self, of: &str) -> String {
    segments(name).any(|it| matches!(it, Segment::Made(Where | Unfolding | Abbrev)))
    Shared(u32),
    Some((&symbol[..home], members.split(',').collect()))
    Symbol(&'n str),
    symbol_parts(symbol).map_or_else(Vec::new, whole)
    Unfolding,
    use Made::{Abbrev, Unfolding, Where};
    use Made::{Again, Belows, Call, Clauses, Form, Passing, Shared};
    User(&'n str),
    Where,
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
    });
    };
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A name is a dotted run of SEGMENTS, and a segment is either a user's or one that antt made. The kernel keeps the name as the string that is printed here.
//! Other code has this from `antt_text::names`. `antt-tree` compiles this file by its path, so it names nothing else of this crate.
/// A name as a text declares it, without the named blocks around: `f` of `X.f`.
/// A segment that antt made: one case for each source of names.
/// One segment of a name.
/// The first segment of `name`, if antt made it.
/// The kernel name of a proposition symbol read back: what it begins with, its module's name with the dot, and the own names of the definitions that
/// The last segment of `name`, if antt made it.
/// The name of the declaration for which antt made the definition `name`, or `name` itself.
/// The name of the function `g` of a `where` block of `f`.
/// The segments of `name`, a kernel name or what is shown of one.
/// The whole names by which a line assumes the symbol: its members, or its own name if a text has declared it.
/// The whole names of those definitions ([`symbol_parts`]): `lib.M.even` and `lib.M.odd`. Empty if the name is not so made.
/// unfold under it. `lib.M.`, `even` and `odd` for `lib.M.@{even,odd}`. `None` if the name is not so made.
/// What a segment that antt made begins with. No name of the surface language holds it, escaped or not, so a name reads back as the segments that it was printed from.
/// What stands before the last segment of `name`, if anything does, and that segment's text. (A symbol's members may hold dots.)
/// Whether `name` is that of the constant of an `unfold … in`.
/// Whether antt made the definition of this name, and numbered it. ([`Made::Belows`] and [`Made::Clauses`] count too: of each signature or function there is one.)
/// Whether the definition of this name holds a part of a declaration's text that antt lifted out of it: a function of a `where` block, a sealed body, a twin.
/// Whether the definition of this name holds the term of a tactic's call.
const MARK: char = '@';
fn cut_before_its_last(name: &str) -> (Option<&str>, &str) {
impl Display for Made<'_> {
impl Display for Segment<'_> {
impl Made<'_> {
pub enum Made<'n> {
pub enum Segment<'n> {
pub fn bare(declared: &str) -> &str {
pub fn lifted_out(name: &str) -> bool {
pub fn made_first(name: &str) -> Option<Made<'_>> {
pub fn made_for(name: &str) -> &str {
pub fn made_last(name: &str) -> Option<Made<'_>> {
pub fn names_a_calls_term(name: &str) -> bool {
pub fn names_a_form(name: &str) -> bool {
pub fn names_for_a_symbol(symbol: &str) -> Vec<String> {
pub fn numbered_by_antt(name: &str) -> bool {
pub fn segments(name: &str) -> impl DoubleEndedIterator<Item = Segment<'_>> {
pub fn symbol_members(symbol: &str) -> Vec<String> {
pub fn symbol_parts(symbol: &str) -> Option<(&str, Vec<&str>)> {
pub fn where_bound(f: &str, g: &str) -> String {
use std::fmt::{Display, Formatter, Result};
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
