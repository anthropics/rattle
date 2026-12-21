// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The grammar of a `use` line's tree (docs/packaging.md §1.1). The parser reads a tree by it, and so does the lexer, which has to know
//! what syntax a file's header brings before it can read on (`token::header`).

use super::{PResult, Parser};
use crate::cst::{UseIx, UseTree};
use crate::matter::parse::{Finding, Wanted};
use crate::token::{Rw, TokIx, TokKind};

/// What the next token may be, for a lexer that has yet to read it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Next {
    Name,
    /// a name, dotted or not
    Path,
    /// a name, or a word and a pair, `quote {◌}`, which is one token
    NameOfASyntax,
    /// `as` or a sign of the tree's
    Sign,
    /// that, or the first token behind the tree, which is read with the imported syntax in force
    Anything,
    /// [`Next::Sign`] if the line goes on, else [`Next::Anything`]
    BehindThePath,
}

/// What ends the arguments of a module.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Until {
    /// the bracket that closes this one
    Closer(TokIx),
    /// the `use` of a `from` line
    Use,
    /// `as`, or the end of the line
    NoneFollows,
}

/// What [`read`] gives: the fields of [`crate::cst::UseDecl`] by these names.
pub(crate) struct Read {
    pub(crate) tree: UseTree,
    pub(crate) below: Vec<UseTree>,
    pub(crate) from: Option<TokIx>,
}

/// Where the tokens of a tree come from.
pub(crate) trait Source {
    type Stop;
    /// The kind of the next token.
    fn next(&mut self, may_be: Next) -> TokKind;
    /// Takes the token that [`Source::next`] has shown.
    fn take(&mut self) -> TokIx;
    fn written(&self, t: TokIx) -> &str;
    /// The place of the next token.
    fn ahead(&self) -> TokIx;
    /// Whether the line has a further token, which is not read for the answer.
    fn goes_on(&mut self) -> bool;
    /// Whether an argument follows a path that has no parenthesis before it. A host's tree has none.
    fn at_an_argument(&mut self) -> bool;
    /// The refusal of the token `at`, the last that was taken or the next.
    fn misplaced(&mut self, at: TokIx, finding: fn() -> Finding) -> Self::Stop;
    fn name(&mut self, what: Wanted, form: Next) -> Result<TokIx, Self::Stop>;
    /// The dot and the brace behind `path`, if a group opens there.
    fn group(&mut self, path: TokIx, next: Next) -> Result<Option<(TokIx, TokIx)>, Self::Stop>;
    fn close(&mut self, open: TokIx) -> Result<TokIx, Self::Stop>;
    /// The arguments behind the path, and the bracket that closes them, if one does. Gives the last token that it took.
    fn arguments(&mut self, until: Until) -> Result<TokIx, Self::Stop>;
    /// A leaf that brings syntax has ended. `groups`: the paths of the groups around it, outermost first.
    fn syntax(
        &mut self,
        groups: impl Iterator<Item = TokIx>,
        name: TokIx,
        alias: Option<TokIx>,
    ) -> Result<(), Self::Stop>;
}

/// A group whose closing brace is still to come.
struct Open {
    path: TokIx,
    dot: TokIx,
    open: TokIx,
    items: Vec<UseIx>,
}

/// `a.b.c [as d]`, `a.b.{tree, …}` or, in a group, `syntax ⟦◌⟧ [as ⟪◌⟫]`; and the trees inside its groups ([`crate::cst::UseDecl::below`]). The first path may be applied, `(a.b {ℓ} t)` or `(a.b ..)`,
/// with no parentheses if no group follows. `from`: that word has been taken, and the rest of its line is read ([`behind_from`]).
/// (A loop: groups nest as deep as the text likes, and a host calls `use_tree_end` with no stack budget.)
// TODO: delete groups, `a.b.*` and the parentheses, once texts and hosts write `from … use`
pub(crate) fn read<S: Source>(s: &mut S, from: bool) -> Result<Read, S::Stop> {
    if from {
        return behind_from(s);
    }
    let (mut around, mut below): (Vec<Open>, _) = (Vec::new(), Vec::new());
    loop {
        let mut whole = None;
        if around.is_empty() || s.next(Next::Path) != TokKind::RBrace {
            let applied = around.is_empty() && s.next(Next::Path) == TokKind::LParen;
            let open = applied.then(|| s.take());
            let first = s.name(Wanted::APath, Next::Path)?;
            let close = (open.map(|open| s.arguments(Until::Closer(open)))).transpose()?;
            let (syntax, path, form) = perhaps_marked(s, first, !around.is_empty());
            let marked = syntax.is_some();
            let next = match around.is_empty() {
                true => Next::BehindThePath,
                false => Next::Sign,
            };
            if !marked && let Some((dot, open)) = s.group(close.unwrap_or(path), next)? {
                let items = Vec::new();
                around.push(Open {
                    path,
                    dot,
                    open,
                    items,
                });
                continue;
            }
            if around.is_empty() && !applied && s.at_an_argument() {
                s.arguments(Until::NoneFollows)?;
            }
            let alias = match s.next(next) {
                TokKind::Rw(Rw::As) => Some((s.take(), s.name(Wanted::NameToBringItInAs, form)?)),
                _ => None,
            };
            if marked && matches!(s.next(next), TokKind::Comma | TokKind::RBrace) {
                let groups = around.iter().map(|group| group.path);
                s.syntax(groups, path, alias.map(|(_, name)| name))?;
            }
            whole = Some(UseTree::Leaf {
                syntax,
                path,
                alias,
            });
        }
        // the group around the tree goes on behind a comma, or closes and is whole in its turn
        while let Some(mut group) = around.pop() {
            if let Some(tree) = whole {
                group.items.push(UseIx(below.len() as u32));
                below.push(tree);
                if s.next(Next::Sign) == TokKind::Comma {
                    s.take();
                    around.push(group);
                    whole = None;
                    break;
                }
            }
            whole = Some(UseTree::Group {
                close: s.close(group.open)?,
                path: group.path,
                dot: group.dot,
                open: group.open,
                items: group.items,
            });
        }
        if let Some(tree) = whole {
            let from = None;
            return Ok(Read { tree, below, from });
        }
    }
}

/// The marker, if `first` is it; the item's name; and what its `as` name may be. (It is a word only `in_a_list` and before a name: alone, `syntax` is a name like any other.)
fn perhaps_marked<S: Source>(
    s: &mut S,
    first: TokIx,
    in_a_list: bool,
) -> (Option<TokIx>, TokIx, Next) {
    match in_a_list
        && s.written(first) == crate::plugin::MARKER
        && s.next(Next::NameOfASyntax) == TokKind::Name
    {
