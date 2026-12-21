// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A name of the surface language is a sequence of ATOMS and HOLES.
//!
//! `◌+◌` is a hole, the atom `+`, a hole. `if◌then◌else◌` is three atoms, each with a hole after it. A name with no hole is one atom, as
//! `max_len` is. `« »` round an atom is a way of writing and nothing more: `«w»` and `w` are one atom, and `«in»` is how a text writes the atom `in`.
//!
//! A name is kept as one string, its CANONICAL SPELLING: its atoms bare, and each hole as [`HOLE`]. No atom holds that, `«` or `»`.

use std::borrow::Cow;

/// What opens an escaped atom.
pub const ESCAPE_OPEN: char = '«';
/// What closes an escaped atom.
pub const ESCAPE_CLOSE: char = '»';

/// An argument's place in a name.
pub const HOLE: char = '◌';

/// Whether `name` is digits alone. Bare it is a numeral, so a text writes the name `«0»`.
pub fn is_a_number(name: &str) -> bool {
    !name.is_empty() && name.bytes().all(|b| b.is_ascii_digit())
}

/// The place that `name` says, if it is spelled as the label of a place is: `0` or `12`, not `07` or `+1`. Such a label may stand bare.
pub fn as_a_place(name: &str) -> Option<u32> {
    (name.parse().ok()).filter(|k: &u32| k.to_string() == name)
}

/// One piece of a name.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Piece<'n> {
    /// an argument's place
    Hole,
    Atom(&'n str),
}

/// The pieces of `name`, an undotted name in its canonical spelling, in order.
pub fn pieces(name: &str) -> impl Iterator<Item = Piece<'_>> + Clone {
    let mut rest = name;
    std::iter::from_fn(move || {
        let first = rest.chars().next()?;
        let end = match first {
            HOLE => HOLE.len_utf8(),
            _ => rest.find(HOLE).unwrap_or(rest.len()),
        };
        let (piece, after) = rest.split_at(end);
        rest = after;
        Some(match first {
            HOLE => Piece::Hole,
            _ => Piece::Atom(piece),
        })
    })
}

/// The atoms of `name`, in order ([`pieces`]).
pub fn atoms(name: &str) -> impl Iterator<Item = &str> + Clone {
    pieces(name).filter_map(|piece| match piece {
        Piece::Atom(atom) => Some(atom),
        Piece::Hole => None,
    })
}

/// How many holes `name` has.
pub fn holes(name: &str) -> usize {
    pieces(name).filter(|piece| *piece == Piece::Hole).count()
}

/// Whether `name` has a hole.
pub fn has_a_hole(name: &str) -> bool {
    name.contains(HOLE)
}

/// Whether the first piece of `name` is a hole.
pub fn begins_with_a_hole(name: &str) -> bool {
    name.starts_with(HOLE)
}

/// Whether the last piece of `name` is a hole.
pub fn ends_with_a_hole(name: &str) -> bool {
    name.ends_with(HOLE)
}

/// Whether holes and atoms alternate in `name`, with at least one of each: the shape of an operator's name.
pub fn alternates(name: &str) -> bool {
    if !name.contains(HOLE) {
        return false;
    }
    let mut last = None;
    let (mut any_hole, mut any_atom) = (false, false);
    for piece in pieces(name) {
        let hole = piece == Piece::Hole;
        if last == Some(hole) {
            return false;
        }
        (any_hole, any_atom) = (any_hole || hole, any_atom || !hole);
        last = Some(hole);
    }
    any_hole && any_atom
}

/// The atoms of `name` one after another, its holes left out: what all sections of an operator share.
pub fn without_holes(name: &str) -> String {
    atoms(name).collect()
}

/// The canonical spelling of a name, dotted or not, that is `written` with any escapes: the marks are dropped.
pub fn canonical(written: &str) -> Cow<'_, str> {
    match written.contains(ESCAPE_OPEN) {
