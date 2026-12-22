






















                    around.push(group);
                    break;
                    dot,
                    items,
                    open,
                    path,
                    s.take();
                    whole = None;
                _ => None,
                alias,
                around.push(Open {
                below.push(tree);
                close: s.close(group.open)?,
                continue;
                dot: group.dot,
                false => Next::Sign,
                group.items.push(UseIx(below.len() as u32));
                if s.next(Next::Sign) == TokKind::Comma {
                items: group.items,
                let (tree, from) = (leaf, Some(word));
                let groups = around.iter().map(|group| group.path);
                let items = Vec::new();
                open: group.open,
                path,
                path: group.path,
                return Err(self.expected(Wanted::Word { word: Rw::Use }));
                return Err(self.finds(self.pos, |_| Finding::ModuleAppliedInAnotherForm));
                return Err(self.finds(self.pos, |_| Finding::ModuleAppliedInAnotherForm));
                return Ok(Read { tree, below, from });
                s.arguments(Until::NoneFollows)?;
                s.syntax(groups, path, alias.map(|(_, name)| name))?;
                syntax,
                TokKind::Rw(Rw::As) => Some((s.take(), s.name(Wanted::NameToBringItInAs, form)?)),
                true => Next::BehindThePath,
                }
                });
            && s.group(path, Next::BehindThePath)?.is_some()
            && s.next(Next::Sign) == TokKind::Dot
            && self.at_a_tight_dot(path)?;
            && self.kind(self.pos + 1) == TokKind::LBrace
            (false, _) => below.push(leaf),
            (true, false) => {
            (true, true) => return Err(s.misplaced(first, || Finding::StarBesideMore)),
            [] => Some(Vec::new()),
            [Item::Levels { levels, .. }] => Some(levels.clone()),
            _ => (path, TokIx(self.ix().0 - 1)),
            _ => Item::Name(path),
            _ => None,
            _ => {}
            _ if self.at_rw(Rw::Rest) => {
            alias,
            break;
            close,
            false => None,
            if !marked && let Some((dot, open)) = s.group(close.unwrap_or(path), next)? {
            if around.is_empty() && !applied && s.at_an_argument() {
            if let Some(tree) = whole {
            if marked && matches!(s.next(next), TokKind::Comma | TokKind::RBrace) {
            let (syntax, path, form) = perhaps_marked(s, first, !around.is_empty());
            let alias = match s.next(next) {
            let applied = around.is_empty() && s.next(Next::Path) == TokKind::LParen;
            let brace = TokIx(s.ahead().0 - 1);
            let close = (open.map(|open| s.arguments(Until::Closer(open)))).transpose()?;
            let first = s.name(Wanted::APath, Next::Path)?;
            let from = None;
            let marked = syntax.is_some();
            let next = match around.is_empty() {
            let open = applied.then(|| s.take());
            levels,
            open,
            path,
            rest,
            return Err(s.misplaced(brace, || Finding::BraceOnAFromLine));
            return Err(s.misplaced(first, || Finding::StarBesideMore));
            return Err(s.misplaced(s.ahead(), || Finding::BraceOnAFromLine));
            return Err(self.finds(hole, |_| Finding::HoleGivenToAModule));
            return Ok(Read { tree, below, from });
            s.syntax([module].into_iter(), path, alias.map(|(_, name)| name))?;
            syntax,
            TokKind::QName => Item::QName(path),
            true => Some((s.take(), s.name(Wanted::NameToBringItInAs, form)?)),
            Until::Closer(_) if none || !self.at(TokKind::RParen) => {
            Until::Closer(open) => (open, self.bump()),
            Until::Use if !self.at_rw(Rw::Use) => {
            whole = Some(UseTree::Group {
            whole = Some(UseTree::Leaf {
            whole: self.cst.push_expr(Expr::Seq(items)),
            }
            }
            }
            }
            }
            }
            }
            }
            });
            });
            };
            };
        !a_tree && (self.item_start() || self.at_rw(Rw::Rest))
        !self.at_the_end_of_an_item()
        && s.next(Next::NameOfASyntax) == TokKind::Name
        && s.written(first) == crate::plugin::MARKER
        &mut self,
        &mut self,
        // (a file begins with a block, a host's line with its word, and a host's tree with a path)
        // the group around the tree goes on behind a comma, or closes and is whole in its turn
        _: impl Iterator<Item = TokIx>,
        _: Option<TokIx>,
        _: TokIx,
        alias: Option<TokIx>,
        close: TokIx(s.ahead().0 - 1),
        dot: word,
        false => (None, first, Next::Name),
        groups: impl Iterator<Item = TokIx>,
        if !comma {
        if around.is_empty() || s.next(Next::Path) != TokKind::RBrace {
        if glob && (applied || !below.is_empty()) {
        if let Some(hole) = self.a_hole_since(start) {
        if let Some(tree) = whole {
        if s.goes_on()
        if s.next(Next::Path) == TokKind::LBrace {
        if syntax.is_some() && (comma || !s.goes_on()) {
        items: (0..below.len() as u32).map(UseIx).collect(),
        let (open, close) = match until {
        let (path, start) = (TokIx(self.ix().0 - 1), self.pos);
        let (syntax, path, form) = perhaps_marked(s, first, more);
        let a_tree = matches!(self.kind(0), TokKind::Name | TokKind::QName);
        let alias = match s.goes_on() && s.next(Next::Sign) == TokKind::Rw(Rw::As) {
        let comma = s.goes_on() && s.next(Next::Sign) == TokKind::Comma;
        let first = s.name(Wanted::APath, Next::Path)?;
        let glob = s.written(first) == "*";
        let head = match self.kind(start - 1) {
        let items = self.items(vec![head])?;
        let leaf = UseTree::Leaf {
        let levels = match &items[1..] {
        let more = s.goes_on();
        let mut whole = None;
        let none = items.len() == 1 && rest.is_none();
        let opens = self.at(TokKind::Dot)
        let path = if glob { module } else { path };
        let rest = (items.len() == 1 && self.at_rw(Rw::Rest)).then(|| self.bump());
        match (glob, comma) {
        match until {
        name: TokIx,
        Ok(())
        Ok(close)
        Ok(opens.then(|| (self.bump(), self.bump())))
        open: word,
        Parser::close(self, open)
        path: module,
        return behind_from(s);
        s.arguments(Until::Use)?;
        s.take();
        self.applied = Some(crate::cst::Applied {
        self.bump()
        self.finds(self.pos_of(at), |_| finding())
        self.ix()
        self.name_in_the_header(what, form == Next::Path)
        self.peek()
        self.text(self.pos_of(t))
        true => (Some(first), s.take(), Next::NameOfASyntax),
        use crate::cst::{Expr, Item};
        while let Some(mut group) = around.pop() {
        {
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
        });
        };
        };
        };
        };
        };
    ) -> PResult<()> {
    ) -> Result<(), Self::Stop>;
    /// [`Next::Sign`] if the line goes on, else [`Next::Anything`]
    /// `as` or a sign of the tree's
    /// `as`, or the end of the line
    /// A leaf that brings syntax has ended. `groups`: the paths of the groups around it, outermost first.
    /// a name, dotted or not
    /// a name, or a word and a pair, `quote {◌}`, which is one token
    /// Takes the token that [`Source::next`] has shown.
    /// that, or the first token behind the tree, which is read with the imported syntax in force
    /// the `use` of a `from` line
    /// The arguments behind the path, and the bracket that closes them, if one does. Gives the last token that it took.
    /// the bracket that closes this one
    /// The dot and the brace behind `path`, if a group opens there.
    /// The kind of the next token.
    /// The place of the next token.
    /// The refusal of the token `at`, the last that was taken or the next.
    /// Whether an argument follows a path that has no parenthesis before it. A host's tree has none.
    /// Whether the line has a further token, which is not read for the answer.
    Anything,
    BehindThePath,
    Closer(TokIx),
    dot: TokIx,
    first: TokIx,
    fn ahead(&self) -> TokIx {
    fn ahead(&self) -> TokIx;
    fn arguments(&mut self, until: Until) -> PResult<TokIx> {
    fn arguments(&mut self, until: Until) -> Result<TokIx, Self::Stop>;
    fn at_an_argument(&mut self) -> bool {
    fn at_an_argument(&mut self) -> bool;
    fn close(&mut self, open: TokIx) -> PResult<TokIx> {
    fn close(&mut self, open: TokIx) -> Result<TokIx, Self::Stop>;
    fn goes_on(&mut self) -> bool {
    fn goes_on(&mut self) -> bool;
    fn group(&mut self, path: TokIx, _: Next) -> PResult<Option<(TokIx, TokIx)>> {
    fn group(&mut self, path: TokIx, next: Next) -> Result<Option<(TokIx, TokIx)>, Self::Stop>;
    fn misplaced(&mut self, at: TokIx, finding: fn() -> Finding) -> Self::Stop {
    fn misplaced(&mut self, at: TokIx, finding: fn() -> Finding) -> Self::Stop;
    fn name(&mut self, what: Wanted, form: Next) -> PResult<TokIx> {
    fn name(&mut self, what: Wanted, form: Next) -> Result<TokIx, Self::Stop>;
    fn next(&mut self, _: Next) -> TokKind {
    fn next(&mut self, may_be: Next) -> TokKind;
    fn syntax(
    fn syntax(
    fn take(&mut self) -> TokIx {
    fn take(&mut self) -> TokIx;
    fn written(&self, t: TokIx) -> &str {
    fn written(&self, t: TokIx) -> &str;
    if applied {
    if from {
    in_a_list: bool,
    items: Vec<UseIx>,
    let (mut around, mut below): (Vec<Open>, _) = (Vec::new(), Vec::new());
    let (word, mut below) = (s.take(), Vec::new());
    let applied = s.next(Next::Sign) != TokKind::Rw(Rw::Use);
    let from = Some(word);
    let module = s.name(Wanted::APath, Next::Path)?;
    let tree = UseTree::Group {
    loop {
    match in_a_list
    Name,
    NameOfASyntax,
    NoneFollows,
    Ok(Read { tree, below, from })
    open: TokIx,
    Path,
    path: TokIx,
    pub(crate) below: Vec<UseTree>,
    pub(crate) from: Option<TokIx>,
    pub(crate) tree: UseTree,
    s: &mut S,
    Sign,
    type Stop = crate::error::SyntaxError;
    type Stop;
    Use,
    while s.goes_on() {
    {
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
    };
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
) -> (Option<TokIx>, TokIx, Next) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// TODO: delete groups, `a.b.*` and the parentheses, once texts and hosts write `from … use`
//! The grammar of a `use` line's tree (docs/packaging.md §1.1). The parser reads a tree by it, and so does the lexer, which has to know
//! what syntax a file's header brings before it can read on (`token::header`).
/// (A loop: groups nest as deep as the text likes, and a host calls `use_tree_end` with no stack budget.)
/// `a.b t̄ use c, d.e as f, syntax ⟦◌⟧`, as the tree of `(a.b t̄).{…}`; or `a.b use *`, as that of `a.b.*`.
/// `a.b.c [as d]`, `a.b.{tree, …}` or, in a group, `syntax ⟦◌⟧ [as ⟪◌⟫]`; and the trees inside its groups ([`crate::cst::UseDecl::below`]). The first path may be applied, `(a.b {ℓ} t)` or `(a.b ..)`,
/// A group whose closing brace is still to come.
/// The marker, if `first` is it; the item's name; and what its `as` name may be. (It is a word only `in_a_list` and before a name: alone, `syntax` is a name like any other.)
/// What [`read`] gives: the fields of [`crate::cst::UseDecl`] by these names.
/// What ends the arguments of a module.
/// What the next token may be, for a lexer that has yet to read it.
/// Where the tokens of a tree come from.
/// with no parentheses if no group follows. `from`: that word has been taken, and the rest of its line is read ([`behind_from`]).
fn behind_from<S: Source>(s: &mut S) -> Result<Read, S::Stop> {
fn perhaps_marked<S: Source>(
impl Source for Parser<'_> {
pub(crate) enum Next {
pub(crate) enum Until {
pub(crate) fn read<S: Source>(s: &mut S, from: bool) -> Result<Read, S::Stop> {
pub(crate) struct Read {
pub(crate) trait Source {
struct Open {
use crate::cst::{UseIx, UseTree};
use crate::matter::parse::{Finding, Wanted};
use crate::token::{Rw, TokIx, TokKind};
use super::{PResult, Parser};
}
}
}
}
}
}
}
}
}
