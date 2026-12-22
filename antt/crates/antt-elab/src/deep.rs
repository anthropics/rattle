







                listed(&mut todo, trees.into_iter().map(|tree| [Tree(tree)]));
                todo.push(Text("["));
                todo.push(Text("]"));
            out.push(Text(", "));
            Piece::Field(field) => write!(f, "{field:?}")?,
            Piece::Trees(trees) => {
            return false;
            Text(text) => f.write_str(text)?,
            Tree(tree) => pieces(tree, &mut todo),
            }
        // (the list's last piece is the next to be written)
        fields.map(|(label, field)| [Text(label), Text(": "), field]),
        if !alike(pair, &mut todo) {
        if k > 0 {
        let added = todo.len();
        match piece {
        out,
        out.extend(item);
        todo[added..].reverse();
        }
        }
        }
    );
    /// a field that holds no tree: written by its own `Debug`
    /// a list of such trees: `[a, b]`
    /// a tree that stands directly under the one being written
    /// written as it stands
    f: &mut fmt::Formatter<'_>,
    Field(&'a dyn fmt::Debug),
    fields: [(&'static str, Piece<'a, T>); N],
    fields: [Piece<'a, T>; N],
    for (k, item) in items.into_iter().enumerate() {
    items: impl IntoIterator<Item = [Piece<'a, T>; N]>,
    let mut todo = vec![first];
    let mut todo = vec![Tree(root)];
    listed(
    listed(out, fields.map(|field| [field]));
    name: &'static str,
    name: &'static str,
    Ok(())
    out.extend([Text(name), Text(" { ")]);
    out.extend([Text(name), Text("(")]);
    out.push(Text(" }"));
    out.push(Text(")"));
    out: &mut Vec<Piece<'a, T>>,
    out: &mut Vec<Piece<'a, T>>,
    out: &mut Vec<Piece<'a, T>>,
    pieces: impl Fn(T, &mut Vec<Piece<'a, T>>),
    root: T,
    Text(&'static str),
    Tree(T),
    Trees(Vec<T>),
    true
    while let Some(pair) = todo.pop() {
    while let Some(piece) = todo.pop() {
    }
    }
    }
) -> fmt::Result {
) {
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `==` and `Debug` by loops, for trees that nest deep.
//! printed, and [`equal`] and [`write`] go down it by a work list.
//! stack of whatever thread compares or prints, and neither can refuse. A front end can nest a pattern far deeper
//! than that thread has stack for ([`crate::ast::Pat`]). So such a tree says how one level of it is compared and
//! The `==` and the `Debug` that the compiler derives for a tree call themselves at each level of nesting, on the
/// Adds `name { x: a, y: b }`.
/// Adds `name(a, b)`.
/// Adds each item's pieces, with `, ` between items.
/// and a width, a precision or `{:x?}` does not reach the fields.
/// arm that compares two trees of one variant, and lists every variant in its last arm, so that a new field or
/// One piece of a tree's text.
/// so that it is what the derived `Debug` writes for `{:?}`. For `{:#?}` the text is the same, all on one line,
/// variant is compared or `alike` does not compile.
/// Whether `alike` holds of `first` and of every pair that it adds to the list. `alike` compares one pair of trees
/// without the trees directly under them, and adds those in pairs. Each caller's `alike` names every field in the
/// Writes `root`. `pieces` adds the text of one tree to the list, in reading order: by [`tuple`] or [`record`],
fn listed<'a, T, const N: usize>(
pub(crate) enum Piece<'a, T> {
pub(crate) fn equal<P>(first: P, alike: impl Fn(P, &mut Vec<P>) -> bool) -> bool {
pub(crate) fn record<'a, T, const N: usize>(
pub(crate) fn tuple<'a, T, const N: usize>(
pub(crate) fn write<'a, T>(
use Piece::{Text, Tree};
use std::fmt;
}
}
}
}
}
}
