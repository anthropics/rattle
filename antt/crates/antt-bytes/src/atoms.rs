




























            ("_+_", false),
            ("a◌◌b", false),
            ("M.«in».«a_b»", "M.in.a_b"),
            ("max_len", false),
            ("max◌len", true),
            ("x", "x"),
            ("x", false),
            ("x◌", true),
            ("«in»", "in"),
            ("«max_len»", "max_len"),
            ("«x»", "x"),
            ("◌", false),
            ("◌+◌", true),
            ("◌«+»◌", "◌+◌"),
            (path.first(), path.last()),
            (Unmarked::of("lib"), Unmarked::of("c"))
            [Atom("if"), Hole, Atom("then"), Hole, Atom("else"), Hole]
            _ => Piece::Atom(piece),
            _ => rest.find(HOLE).unwrap_or(rest.len()),
            assert_eq!(alternates(name), operator, "{name}");
            assert_eq!(canonical(written), name, "{written}");
            cut("if◌then◌else◌"),
            HOLE => HOLE.len_utf8(),
            HOLE => Piece::Hole,
            return false;
        !self.0.contains('.')
        &self.0
        (any_hole, any_atom) = (any_hole || hole, any_atom || !hole);
        );
        );
        ] {
        ] {
        assert!(!path.is_one_name() && path.first().is_one_name());
        assert_eq!(
        assert_eq!(
        assert_eq!((holes("◌_+_◌"), holes("_+_")), (2, 0));
        assert_eq!(cut(""), []);
        assert_eq!(cut("a◌◌b"), [Atom("a"), Hole, Hole, Atom("b")]);
        assert_eq!(cut("max_len"), [Atom("max_len")]);
        assert_eq!(cut("◌+◌"), [Hole, Atom("+"), Hole]);
        assert_eq!(cut("◌_+_◌"), [Hole, Atom("_+_"), Hole]);
        assert_eq!(path.kept(), path);
        assert_eq!(without_holes("◌_+_◌"), "_+_");
        f.write_str(&self.0)
        false => Cow::Borrowed(written),
        for (name, operator) in [
        for (written, name) in [
        if last == Some(hole) {
        last = Some(hole);
        let (piece, after) = rest.split_at(end);
        let end = match first {
        let first = rest.chars().next()?;
        let hole = piece == Piece::Hole;
        let path = Unmarked::of("lib.«a_b».c");
        Piece::Atom(atom) => Some(atom),
        Piece::Hole => None,
        pieces(name).collect()
        rest = after;
        return false;
        Some(match first {
        true => Cow::Owned(written.replace([ESCAPE_OPEN, ESCAPE_CLOSE], "")),
        Unmarked(canonical(name))
        Unmarked(Cow::Borrowed(self.0.rsplit('.').next().unwrap_or("")))
        Unmarked(Cow::Borrowed(self.0.split('.').next().unwrap_or("")))
        Unmarked(Cow::Owned(self.0.to_string()))
        }
        }
        }
        })
        };
    !name.is_empty() && name.bytes().all(|b| b.is_ascii_digit())
    #[test]
    #[test]
    (name.parse().ok()).filter(|k: &u32| k.to_string() == name)
    /// an argument's place
    /// The characters of `name`, with or without marks.
    /// The same name, owned.
    /// What stands before its first dot: all of it, if it has none.
    /// What stands behind its last dot: all of it, if it has none.
    /// Whether it has no dot.
    any_hole && any_atom
    Atom(&'n str),
    atoms(name).collect()
    canonical(name)
    fn a_name_splits_into_atoms_and_holes_in_one_way() {
    fn cut(name: &str) -> Vec<Piece<'_>> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn one_atom_has_one_spelling() {
    for piece in pieces(name) {
    Hole,
    if !name.contains(HOLE) {
    let (mut any_hole, mut any_atom) = (false, false);
    let mut last = None;
    let mut rest = name;
    match written.contains(ESCAPE_OPEN) {
    name.contains(HOLE)
    name.ends_with(HOLE)
    name.starts_with(HOLE)
    pieces(name).filter(|piece| *piece == Piece::Hole).count()
    pieces(name).filter_map(|piece| match piece {
    pub fn characters(&self) -> &str {
    pub fn first(&self) -> Unmarked<'_> {
    pub fn is_one_name(&self) -> bool {
    pub fn kept(&self) -> Unmarked<'static> {
    pub fn last(&self) -> Unmarked<'_> {
    pub fn of(name: &'n str) -> Unmarked<'n> {
    std::iter::from_fn(move || {
    use super::*;
    use super::Piece::{Atom, Hole};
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
    })
#[cfg(test)]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// TODO: remove it once they call `canonical`
//!
//!
//! `max_len` is. `« »` round an atom is a way of writing and nothing more: `«w»` and `w` are one atom, and `«in»` is how a text writes the atom `in`.
//! `◌+◌` is a hole, the atom `+`, a hole. `if◌then◌else◌` is three atoms, each with a hole after it. A name with no hole is one atom, as
//! A name is kept as one string, its CANONICAL SPELLING: its atoms bare, and each hole as [`HOLE`]. No atom holds that, `«` or `»`.
//! A name of the surface language is a sequence of ATOMS and HOLES.
/// [`canonical`], under the name that Rattle's crates call.
/// A name, dotted or not, in its canonical spelling, whatever spelling it was made from. Tables of modules are looked up by this type, because a path may still hold the marks that it was written with.
/// An argument's place in a name.
/// How many holes `name` has.
/// One piece of a name.
/// The atoms of `name` one after another, its holes left out: what all sections of an operator share.
/// The atoms of `name`, in order ([`pieces`]).
/// The canonical spelling of a name, dotted or not, that is `written` with any escapes: the marks are dropped.
/// The pieces of `name`, an undotted name in its canonical spelling, in order.
/// The place that `name` says, if it is spelled as the label of a place is: `0` or `12`, not `07` or `+1`. Such a label may stand bare.
/// What closes an escaped atom.
/// What opens an escaped atom.
/// Whether `name` has a hole.
/// Whether `name` is digits alone. Bare it is a numeral, so a text writes the name `«0»`.
/// Whether holes and atoms alternate in `name`, with at least one of each: the shape of an operator's name.
/// Whether the first piece of `name` is a hole.
/// Whether the last piece of `name` is a hole.
impl std::fmt::Display for Unmarked<'_> {
impl<'n> Unmarked<'n> {
mod tests {
pub const ESCAPE_CLOSE: char = '»';
pub const ESCAPE_OPEN: char = '«';
pub const HOLE: char = '◌';
pub enum Piece<'n> {
pub fn alternates(name: &str) -> bool {
pub fn as_a_place(name: &str) -> Option<u32> {
pub fn atoms(name: &str) -> impl Iterator<Item = &str> + Clone {
pub fn begins_with_a_hole(name: &str) -> bool {
pub fn canonical(written: &str) -> Cow<'_, str> {
pub fn ends_with_a_hole(name: &str) -> bool {
pub fn has_a_hole(name: &str) -> bool {
pub fn holes(name: &str) -> usize {
pub fn is_a_number(name: &str) -> bool {
pub fn pieces(name: &str) -> impl Iterator<Item = Piece<'_>> + Clone {
pub fn plain(name: &str) -> Cow<'_, str> {
pub fn without_holes(name: &str) -> String {
pub struct Unmarked<'n>(Cow<'n, str>);
use std::borrow::Cow;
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
