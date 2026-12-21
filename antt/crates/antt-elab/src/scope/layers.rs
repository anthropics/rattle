// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The scope's other name-binding layers — block frames, the pending members of the group being
//! scoped, the imports — each read as a slice or by name and changed only through methods that
//! take the operator index, so that no binding can enter or leave the scope without the index
//! hearing of it. The hidden names live here too; they bind nothing, so the index does not hear
//! of them. A module of its own, as `locals` is, so that this holds by construction.

use super::late_lines::UsedHere;
use super::optable::{Layer, OpIndex};
use super::{Fixity, Frame, GlobalId, Hidden, Import, Passes, Pending, TextMap, TextSet};
use super::{ModuleExports, ModuleId, ModuleRow, NamedTables, Span, TokIx, Visible};
use crate::cst::UseDecl;
use crate::fixity::is_operator_name;
use antt_text::atoms::{self, Unmarked};
use std::borrow::Cow;
use std::sync::Arc;

/// Up to this many entries, comparing a name with each entry is faster than hashing it, so such a
/// list keeps no index.
const SHORT: usize = 8;

/// An index from each name to the positions in a vector where it occurs, in increasing order. It is
/// kept only while the vector is longer than [`SHORT`], so the short vectors of ordinary text pay
/// nothing for it. A name's entry stays, empty, after its last position goes.
#[derive(Default)]
struct Places {
    of: TextMap<String, Vec<u32>>,
    kept: bool,
}

impl Places {
    fn enter(&mut self, name: &str, at: usize) {
        match self.of.get_mut(name) {
            Some(of_name) => of_name.push(at as u32),
            None => {
                self.of.insert(name.to_string(), vec![at as u32]);
            }
        }
    }

    /// Take out the last place of `name`, which must be `at`.
    fn leave(&mut self, name: &str, at: usize) {
        let last = self.of.get_mut(name).and_then(Vec::pop);
        assert!(
            last == Some(at as u32),
            "antt's index of a list's names does not hold `{name}` at the position being removed: a bug in antt, not in your text"
        );
    }

    /// Call after the vector has grown to `len` entries, whose names `name_at` gives. While an index is
    /// kept, only the last entry may be new to it; otherwise the index is built from all of them once
    /// there are more than [`SHORT`].
    fn grown<'n>(&mut self, len: usize, name_at: impl Fn(usize) -> &'n str) {
        if len > SHORT {
            for at in if self.kept { len - 1 } else { 0 }..len {
                self.enter(name_at(at), at);
            }
            self.kept = true;
        }
    }

    /// The vector's last thing, `name`, has gone; `len` are left, whose names `name_at` gives.
    fn shrunk<'n>(&mut self, name: &str, len: usize, name_at: impl Fn(usize) -> &'n str) {
        if self.kept {
            self.leave(name, len);
            if len <= SHORT {
                self.dropped(len, name_at);
            }
        }
    }

    /// Keep no index of the vector's `len` things any more.
    fn dropped<'n>(&mut self, len: usize, name_at: impl Fn(usize) -> &'n str) {
        for at in (0..if self.kept { len } else { 0 }).rev() {
            self.leave(name_at(at), at);
        }
        self.kept = false;
    }

    /// The places of `name`; `None` while no index is kept.
    fn places(&self, name: &str) -> Option<&[u32]> {
        (self.kept).then(|| self.of.get(name).map_or(&[][..], Vec::as_slice))
    }
}

/// The frame of what the prelude, the session and the header's lines bring.
pub(super) const HEADER: usize = 0;
/// The frame of the file's own names. With the header's it makes the file's table.
pub(super) const FILE: usize = 1;

/// What the `use` lines of one block have brought.
#[derive(Default)]
pub(super) struct Lines<'a> {
    pub(super) imports: Imports,
    /// the names for modules, each one name: `X` after `use lib.X`, `Y` after `use lib.X as Y`, a named block that has ended, and `Prim` in the header's
    pub(super) qualifiers: NamedTables,
    /// the rows that they made, as the modules below and, if `pub`, all others are to see them
    pub(super) used: Vec<Import>,
    /// the rows among them that denote modules
    pub(super) used_modules: Vec<ModuleRow>,
    /// The spellings of items that have members under which a module stands too, each with its item and the place of the word that made it so.
    pub(super) shared: TextMap<String, (GlobalId, Span)>,
    /// The qualifiers whose line comes to its module through a row of another module, `use lib.A.B as Q` where `lib.A` says
    /// `pub use lib.Far as B`. The loader, which goes by the `mod` lines alone, cannot follow a path that goes down from such a one as it is written
    /// (`crate::session::tree::Tree::find_mentioned`), and is told what the path stands for ([`super::Asked::goes_through_a_row`]). With each, the whole path that its line writes, `lib.A.B`
    pub(super) through_rows: Vec<(Unmarked<'static>, String)>,
    /// in a text with named blocks, the names of types, each with the tables from which it came and its spelling there
    pub(super) types: TextMap<String, Vec<(Arc<ModuleExports>, String)>>,
    /// the names of definitions marked `pattern`
    pub(super) marked: Vec<(String, GlobalId)>,
    pub(super) told: Vec<UsedHere>,
    /// the lines that [`super::Scoper::late_line`] has read, each with the table of the module that it takes from
    pub(super) read: Vec<(&'a UseDecl, Arc<ModuleExports>)>,
    /// the names of the lines that apply a module: these hide the prelude's too, and outside named blocks instances
    pub(super) hide: Vec<String>,
    /// in named blocks, what came under the name through which it came, `use T.{T}`: the module stays in sight
    pub(super) itself: TextSet<String>,
}

impl Lines<'_> {
    pub(super) fn bring(&self, name: &str) -> bool {
        self.imports.denotes(name).is_some() || self.qualifiers.has(&Unmarked::of(name))
    }
}

/// What takes a name further down in a block.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Takes {
    Declaration,
    Constructor,
    Open,
    /// a `use` line that applies nothing: whether it is `pub`, and whether its path is this name
    Line(bool, bool),
    /// the same of one that applies a module
    Applied(bool, bool),
    /// a `use` line, for a module
    Alias,
}

impl Takes {
    pub(super) fn declares(self) -> bool {
        matches!(self, Takes::Declaration | Takes::Constructor)
    }
}

/// The names that a block takes, each with its places.
pub(super) type Below<'a> = TextMap<&'a str, Vec<(TokIx, Takes)>>;

/// What a name means as an item: in which block, and whether the text has bound it there and no line.
#[derive(Clone)]
pub(super) struct Meant<'s> {
    pub(super) at: usize,
    pub(super) it: Cow<'s, Visible>,
    pub(super) own: bool,
    /// so, or one of the constructors from further out that share the name
    pub(super) bound: bool,
}

/// What a name means before a dot.
pub(super) enum Module {
    /// what a line brings
    Table,
    /// by its number among the named blocks
    Block(usize),
}

/// The block frames, innermost last. A lookup asks only the blocks that bind something, so that
/// blocks opened around a term and still empty cost it nothing.
#[derive(Default)]
pub(super) struct Frames<'a> {
    open: Vec<Frame<'a>>,
    /// the blocks that have something, outermost first
    binding: Vec<u32>,
    /// per block: the nearest block, itself or one around it, that is not the body of a `module _`: what is declared there is bound in it
    joins: Vec<u32>,
    /// the data type of each constructor that is declared here or that a line brings
    pub(super) sorts: crate::hash::Map<GlobalId, GlobalId>,
}

impl<'a> std::ops::Deref for Frames<'a> {
    type Target = [Frame<'a>];
    fn deref(&self) -> &[Frame<'a>] {
        &self.open
    }
}

/// Whether a fixity of `name` is ever read.
pub(super) fn takes_a_fixity(name: &str) -> bool {
    atoms::begins_with_a_hole(name) || atoms::ends_with_a_hole(name)
}

impl<'a> Frames<'a> {
    pub(super) fn push(&mut self, frame: Frame<'a>, ops: &mut OpIndex) {
        frame.operators().for_each(|it| ops.bind(it, Layer::Frame));
        let at = self.open.len() as u32;
        self.binding.extend(frame.block.map(|_| at));
        self.joins.push(match (frame.module, self.joins.last()) {
            (Some(_), Some(&around)) if frame.block.is_none() => around,
            _ => at,
        });
        assert!(
            (self.open.last()).is_none_or(|around| around.locals_base <= frame.locals_base),
            "antt's scope checker opened a block under fewer local names than the block around it: a bug in antt, not in your text"
        );
        // defensively: a frame's opening is a change to what `local_fixity` reads (no frame
        // opens at or below a live operator-named local today — a module's opens before its
        // parameters — but the index's cache should not rest on that)
        ops.touch();
        self.open.push(frame);
    }

    /// Pop the innermost block: its names leave scope and its fixities stop applying.
    pub(super) fn pop(&mut self, ops: &mut OpIndex) -> Option<Frame<'a>> {
        let frame = self.open.pop()?;
        self.joins.pop();
        (frame.operators()).for_each(|it| ops.unbind(it, Layer::Frame));
        (self.binding).pop_if(|at| *at as usize == self.open.len());
        ops.touch();
        Some(frame)
    }

    pub(super) fn truncate(&mut self, n: usize, ops: &mut OpIndex) {
        while self.open.len() > n {
            self.pop(ops);
        }
    }

    /// The block `at`, which is about to get something.
    fn binding_in(&mut self, at: usize) -> &mut Frame<'a> {
        if let Err(place) = self.binding.binary_search(&(at as u32)) {
            self.binding.insert(place, at as u32);
        }
        &mut self.open[at]
    }

    pub(super) fn lines_mut(&mut self, at: usize) -> &mut Lines<'a> {
        &mut self.binding_in(at).lines
    }

    pub(super) fn top(&self) -> usize {
        self.open.len() - 1
    }

    /// The blocks that have something, from the innermost.
    pub(super) fn outward(&self) -> impl Iterator<Item = (usize, &Frame<'a>)> + Clone {
        (self.binding.iter().rev()).map(|&at| (at as usize, &self.open[at as usize]))
    }

    /// Whether what is declared in the innermost block is bound in the file's own: it is that block, or a module's body
    /// in it at any depth.
    pub(super) fn join_the_file(&self) -> bool {
        self.scope() == FILE
    }

    /// The block in which the declarations of the block `frame` are bound.
    pub(super) fn scope_of(&self, frame: usize) -> usize {
        self.joins[frame] as usize
    }

    /// [`Self::scope_of`] the innermost block.
    pub(super) fn scope(&self) -> usize {
        self.scope_of(self.top())
    }

    /// Whether the innermost block's names are rows of a table: the file's, or a named block's.
    pub(super) fn join_a_table(&self) -> bool {
        self.join_the_file() || self.open[self.scope()].block.is_some()
    }

    /// The blocks from the innermost to its scope: what they have stands beside what is declared here.
    pub(super) fn beside(&self) -> impl Iterator<Item = &Frame<'a>> {
        let from = self.scope();
        (self.outward().take_while(move |it| it.0 >= from)).map(|it| it.1)
    }

    /// What those bind `name` to.
    pub(super) fn joining<'s>(&'s self, name: &str) -> impl Iterator<Item = &'s Visible> {
        self.beside().filter_map(move |it| it.names.get(name))
    }

    /// Every spelling that a block binds, block by block from the outermost, each block's in their order; one that two blocks bind comes twice.
    pub(super) fn spellings(&self) -> impl Iterator<Item = &str> {
        (self.binding.iter())
            .flat_map(|&at| self.open[at as usize].names.sorted())
            .map(|(spelling, _)| spelling.as_str())
    }

    /// What the lines of each block have brought, from the header's on.
    pub(super) fn lines(&self) -> impl DoubleEndedIterator<Item = &Lines<'a>> + Clone {
        (self.binding.iter()).map(|&at| &self.open[at as usize].lines)
    }

    /// A name under which a line has brought `g`, if it means that here.
    pub(super) fn spelling_of(&self, g: GlobalId) -> Option<&str> {
        let holds =
            |(at, it): &(usize, &str)| self.means(it).is_some_and(|it| it.own || it.at == *at);
        let all =
            (self.outward()).filter_map(|(at, f)| Some((at, f.lines.imports.spelling_of(g)?)));
        all.filter(holds).map(|it| it.1).min()
    }

    /// [`Self::spellings`], and those that lines and the prelude bring.
    pub(super) fn all_spellings(&self) -> impl Iterator<Item = &str> {
        (self.spellings()).chain(self.lines().flat_map(|it| it.imports.spellings()))
    }

    /// What `name` means as an item: what the nearest block has that has one. A name further down does not count here ([`Self::below`]).
    pub(super) fn means(&self, name: &str) -> Option<Meant<'_>> {
        self.means_past(name, false)
    }

    /// A module or a block of that name hides all but what the prelude alone has, unless `modules` are passed.
    pub(super) fn means_past(&self, name: &str, modules: bool) -> Option<Meant<'_>> {
        self.means_around(self.open.len(), name, modules)
    }

    /// The same by the blocks around the block `from`.
    fn means_around(&self, from: usize, name: &str, modules: bool) -> Option<Meant<'_>> {
        let mut hidden = false;
        for (at, f) in self.outward().skip_while(|it| it.0 >= from) {
            let (own, brought) = (f.names.get(name), f.lines.imports.denotes(name));
            let Some(it) = own.or(brought) else {
                if !modules && f.has_a_module(at, name) {
                    (!f.lines.hide.iter().any(|it| it == name)).then_some(())?;
                    hidden = true;
                }
                continue;
            };
            (!hidden || !f.lines.imports.is_asked_for(name, at > HEADER)).then_some(())?;
            let (mut it, shared) = (Cow::Borrowed(it), f.shared.get(name));
            let beside = match (own, brought) {
                (Some(_), Some(Visible::Cons(all))) => &all[..],
                _ => &[],
            };
            let around = shared.map_or(&[][..], |it| &it.0);
            if let (Visible::Cons(all), 1..) = (&*it, around.len() + beside.len()) {
                let beside = beside.iter().filter(|it| !all.contains(it));
                let all = around.iter().chain(beside).chain(all);
                it = Cow::Owned(Visible::Cons(all.copied().collect()));
            }
            let (own, bound) = (own.is_some(), shared.is_some_and(|it| it.1));
            let bound = own || bound;
            return Some(Meant { at, it, own, bound });
        }
        None
    }

    /// The constructors that have `name` around the block `at`, unless they are the prelude's, or a named block between declares the name further down.
    pub(super) fn constructors_around(&self, at: usize, name: &str) -> Option<Meant<'_>> {
        let it = self.means_around(at, name, false)?;
        let declares = |f: &Frame<'_>| {
            let all = f.below.get(name).filter(|_| f.block.is_some());
            all.is_some_and(|it| it.iter().any(|it| it.1 == Takes::Declaration))
        };
        (matches!(*it.it, Visible::Cons(_))
            && (self.open[HEADER].lines.imports).is_asked_for(name, it.at > HEADER)
            && !self.open[it.at + 1..at].iter().any(declares))
        .then_some(it)
    }

    /// Constructors come under `name` in the block `at`, with `fixity`: the text's `own`, or a line's. From now on those around share the name, if they are of other types and have that fixity, or
    /// none beside the text's own; else they stay hidden. A fixity that is never read counts only for a line that `applies` a module.
    pub(super) fn share(
        &mut self,
        (at, name): (usize, &str),
        (fixity, [own, applies]): (Option<Fixity>, [bool; 2]),
        ops: &mut OpIndex,
    ) {
        let Some(around) = self.constructors_around(at, name) else {
            return;
        };
        let Visible::Cons(all) = &*around.it else {
            unreachable!("they are constructors")
        };
        let (theirs, read) = (self.fixity_of(&around, name), takes_a_fixity(name));
        let brought = |g| {
            let mut all = self.lines().flat_map(|it| it.imports.members(name));
            all.find(|it| it.global == g).map_or(theirs, |it| it.fixity)
        };
        let alike = |g: &GlobalId| match read {
            true => fixity == theirs || own && theirs.is_none(),
            false => !applies || fixity == brought(*g),
        };
        let here = (self.means_around(at + 1, name, false)).filter(|it| it.at == at);
        let hidden = (self.open[at].shared.get(name)).map_or(&[][..], |it| &it.2);
        let new = |it: &GlobalId| {
            !hidden.contains(it)
                && (here.as_ref()).is_none_or(|here| !self.has_one_of_its_type(&here.it, *it))
        };
        let (new, hidden): (Vec<_>, Vec<_>) = all.iter().copied().filter(new).partition(alike);
        let bound = around.bound && !new.is_empty();
        if here.is_none() && !new.is_empty() {
            ops.bind(name, Layer::Frame);
            (self.binding_in(at).names).insert(name.into(), Visible::Cons(Vec::new()));
        }
        let shared = self.open[at].shared.entry(name.into()).or_default();
        shared.0.extend(new);
        shared.1 |= bound;
        shared.2.extend(hidden);
        ops.touch();
    }

    /// A line of the block `at` has brought constructors under `name`: they count once.
    pub(super) fn constructors_came(&mut self, at: usize, name: &str) {
        let f = &mut self.open[at];
        if let Some(Visible::Cons(brought)) = f.lines.imports.denotes(name) {
            let shared = f.shared.entry(name.into()).or_default();
            shared.0.retain(|it| !brought.contains(it));
        }
    }

    /// The innermost block is opened again: its constructors share their names with those that have come since.
    pub(super) fn share_again(&mut self, ops: &mut OpIndex) {
        let (at, f) = (self.top(), &self.open[self.top()]);
        let all = (f.names.sorted().map(|it| &**it.0)).chain(f.lines.imports.spellings());
        let all = (all.filter(|name| !f.has_a_module(at, name)))
            .filter_map(|name| Some((name.to_string(), self.constructors(name)?)));
        let all = all.map(|(name, it)| (self.fixity_of(&it, &name), it.own, name));
        for (fixity, own, name) in Vec::from_iter(all) {
            let hidden = self.open[at].shared.get(&name).map_or(0, |it| it.2.len());
            self.share((at, &name), (fixity, [own, false]), ops);
            (self.open[at].shared.get_mut(&name).into_iter()).for_each(|it| it.2.truncate(hidden));
        }
    }

    /// Whether `these` have the constructor `it`, or another of its data type, which could not tell the two apart.
    fn has_one_of_its_type(&self, these: &Visible, it: GlobalId) -> bool {
        let sort = self.sorts.get(&it);
        let alike = |a: &GlobalId| *a == it || sort.is_some() && self.sorts.get(a) == sort;
        matches!(these, Visible::Cons(all) if all.iter().any(alike))
    }

    /// [`Self::means`], past what the text binds but for the file's declarations, if a line has brought it.
    pub(super) fn brought(&self, name: &str) -> Option<Meant<'_>> {
        let mut it = self.means(name)?;
        while it.own && (it.at > FILE || matches!(*it.it, Visible::Opened(_))) {
            it = self.means_around(it.at, name, false)?;
        }
        (!it.own).then_some(it)
    }

    /// [`Self::means`], if the text has bound it.
    pub(super) fn innermost(&self, name: &str) -> Option<Meant<'_>> {
        self.means(name).filter(|it| it.own)
    }

    /// [`Self::means`], if these are constructors that have the name in the scope of the innermost block.
    pub(super) fn constructors(&self, name: &str) -> Option<Meant<'_>> {
        (self.means(name)).filter(|it| matches!(*it.it, Visible::Cons(_)) && it.at >= self.scope())
    }

    /// What `name` passes where it means `g`. (What a host lends is bound as the text's own.)
    pub(super) fn passes(&self, name: &str, g: GlobalId) -> Passes {
        let at = self.means(name).filter(|it| !it.own).map(|it| it.at);
        self.open[at.unwrap_or(HEADER)]
            .lines
            .imports
            .passes(name, g)
    }

    /// The module or block that `name` means, and in which block. An item hides what is further out, but for [`Lines::itself`]; and a line that stands in no
    /// named block hides no block.
    pub(super) fn module(&self, name: &str) -> Option<(usize, Module)> {
        self.module_past(name, false)
    }

    /// With `own`, what the text binds is passed.
    pub(super) fn module_past(&self, name: &str, own: bool) -> Option<(usize, Module)> {
        let (plain, mut tables, mut passed) = (Unmarked::of(name), true, false);
        for (at, f) in self.outward() {
            let alias = |it: &Vec<(_, Takes)>| it.iter().any(|it| it.1 == Takes::Alias);
            match (f.blocks.get(name), f.lines.qualifiers.has(&plain)) {
                (Some(k), _) => return Some((at, Module::Block(*k))),
                (None, true) => return tables.then_some((at, Module::Table)),
                _ if !own && f.names.contains_key(name) => return None,
                _ if passed && f.below.get(name).is_some_and(alias) => return None,
                _ if f.lines.itself.contains(name) => passed = true,
                _ if f.lines.imports.denotes(name).is_none() => {}
                _ if f.block.is_some() => return None,
                _ => tables = false,
            }
        }
        None
    }

    /// Whether a named block around has `name`, now or further down, but for [`Lines::itself`]: then it hides a child.
    pub(super) fn a_table_has(&self, name: &str) -> bool {
        let mut named = self.outward().filter(|it| it.1.block.is_some());
        named.any(|(at, f)| {
            f.names.contains_key(name)
                || f.below.get(name).is_some_and(|it| !it.is_empty())
                || f.lines.imports.denotes(name).is_some() && !f.lines.itself.contains(name)
                || f.has_a_module(at, name)
        })
    }

    /// The names that lines give to modules here, and those of the blocks that have ended, in their order; also those that the text's own names hide.
    pub(super) fn qualifiers(&self) -> Vec<(&str, &Arc<ModuleExports>)> {
        let all = self.outward().flat_map(|(at, f)| {
            let holds =
                move |it: &(&str, _)| self.module_past(it.0, true).map(|it| it.0) == Some(at);
            f.lines.qualifiers.in_words().filter(holds)
        });
        let mut all = Vec::from_iter(all);
        all.sort_by_key(|it| it.0);
        all
    }

    /// The least of them for `module`.
    pub(super) fn qualifier_of(&self, module: &str) -> Option<(&str, &Arc<ModuleExports>)> {
        (self.qualifiers().into_iter()).find(|it| it.1.module == module)
    }

    /// The table for which `name` is one of them.
    pub(super) fn qualifier(&self, name: &str) -> Option<&Arc<ModuleExports>> {
        let at = self.module_past(name, true)?.0;
        self.open[at].lines.qualifiers.get(&Unmarked::of(name))
    }

    /// What takes `name` further down, nearer than any block that has it, so that it is refused here, and in which block. A constructor
    /// that will share it does not count. What the file declares counts inside named blocks, and where the prelude has the name.
    pub(super) fn below(&self, name: &str) -> Option<(TokIx, Takes, usize)> {
        let (mut waits, mut named) = (None, false);
        // (outside named blocks a line that applies nothing hides the prelude's names alone)
        let yields = |at: usize, it| matches!(it, Takes::Line(..)) && self.open[at].block.is_none();
        let header = &self.open[HEADER].lines.imports;
        // (under a `module` line, a name that the file is still to share yields to the lines below)
        let line =
            (self.open.get(FILE + 1)).is_some_and(|it| it.module == Some(ModuleId::OF_THE_LINE));
        for (at, f) in self.outward() {
            let own = f.names.get(name);
            let to_share =
                line && at == FILE && matches!(own, Some(Visible::Cons(it)) if it.is_empty());
            let own = own.filter(|_| !to_share);
            match own.or(f.lines.imports.denotes(name)) {
                Some(Visible::Cons(_)) if f.lines.imports.is_asked_for(name, at > HEADER) => {
                    return None;
                }
                Some(_) if f.lines.imports.is_asked_for(name, at > HEADER) => {
                    return waits.filter(|&(_, takes, at)| !yields(at, takes));
                }
                Some(_) => return waits,
                None => {}
            }
            let counts = |it: &&(TokIx, Takes)| match it.1.declares() {
                true if at == FILE => {
                    !header.is_asked_for(name, false) && (named || header.denotes(name).is_some())
                }
                // (a second line gives the name to the same module, or is refused)
                _ if it.1 == Takes::Alias => !f.lines.qualifiers.has(&Unmarked::of(name)),
                // (outside named blocks such a line hides no constructor)
                _ => {
                    !matches!(it.1, Takes::Line(..))
                        || waits.is_none() && !to_share
                        || f.block.is_some()
                }
            };
            let all = f.below.get(name).into_iter().flatten().filter(counts);
            if let Some(&(tok, takes)) = all.min_by_key(|it| yields(at, it.1)) {
                waits = waits.or(Some((tok, takes, at)));
                if takes != Takes::Constructor && !yields(at, takes) {
                    return waits;
                }
            }
            // (a named block's first line is read before it takes a name)
            named |= f.block.is_some() && !(f.below.is_empty() && f.blocks.is_empty());
        }
        waits
    }

    /// From now on the block `at` takes these names further down.
    pub(super) fn cover(&mut self, at: usize, names: Below<'a>) {
        for (name, mut all) in names.into_sorted() {
            let below = self.binding_in(at).below.entry(name).or_default();
            all.append(below);
            *below = all;
        }
    }

    /// Takes `which` out of what takes `name` further down, each with its block.
    pub(super) fn uncover(
        &mut self,
        name: &'a str,
        which: impl Fn(&(TokIx, Takes)) -> bool,
    ) -> Vec<(usize, Below<'a>)> {
        let mut out = Vec::new();
        for &at in &self.binding {
            if let Some(all) = self.open[at as usize].below.get_mut(name) {
                let taken = Vec::from_iter(all.extract_if(.., |it| which(it)));
                out.push((at as usize, Below::from_iter([(name, taken)])));
            }
        }
        out
    }

    pub(super) fn name_the_blocks(&mut self, blocks: TextMap<&'a str, usize>) {
        self.binding_in(self.top()).blocks = blocks;
    }

    /// Whether the innermost binding of `name` in a block is a declaration of the module itself ([`Self::of_the_module`]): no nearer block binds it, a `where` block or a record's body, and no
    /// `open` line brought it.
    pub(super) fn nearest_is_of_the_module(&self, name: &str) -> bool {
        (self.innermost(name)).is_some_and(|it| it.at == FILE) && self.of_the_module(name).is_some()
    }

    /// What the module itself has declared under `name` so far, at its top or in a `module _` block. A name that an `open` line brought does not count.
    /// With it: whether such a block that is still open declares it.
    pub(super) fn of_the_module(&self, name: &str) -> Option<(bool, &Visible)> {
        let section = (self.open.get(FILE + 1)).filter(|_| self.scope_of(FILE + 1) == FILE);
        let since = |g: &GlobalId| section.is_some_and(|it| it.declared.contains(g));
        match self.open[FILE].names.get(name)? {
            it @ Visible::Global(g) => Some((since(g), it)),
            it @ Visible::Cons(all) if !all.is_empty() => Some((all.iter().any(since), it)),
            _ => None,
        }
    }

    /// The innermost block has declared a name that means `first` already, and that declaration was refused. Of a use written
    /// after the refusal, in that block, nobody can tell which of the two is meant ([`super::Scoper::recovering`]).
    pub(super) fn note_declared_twice(&mut self, first: GlobalId) {
        self.binding_in(self.top()).twice.push(first);
    }

    /// The first declaration of each definition that an open block declares twice.
    pub(super) fn declared_twice(&self) -> impl Iterator<Item = GlobalId> {
        (self.binding.iter()).flat_map(|at| self.open[*at as usize].twice.iter().copied())
    }

    /// Bind `name` to `v`: an item in the scope of the innermost block, anything else in that block. Constructors overload.
    /// Anything else is refused if the block binds the name already, and the name comes back.
    pub(super) fn bind_top(
        &mut self,
        name: String,
        v: Visible,
        ops: &mut OpIndex,
    ) -> Result<(), String> {
        let (at, items) = match &v {
            Visible::Global(g) => (self.scope(), std::slice::from_ref(g)),
            Visible::Cons(all) => (self.scope(), &all[..]),
            _ => (self.top(), &[][..]),
        };
        if let Some(section) = self.open.get_mut(FILE + 1).filter(|_| at == FILE) {
            section.declared.extend(items.iter().copied());
        }
        // (a line of a `mod _` block around that takes the name is refused, or this declaration was: then it hides what that brought)
        for &k in (self.binding.iter().rev()).take_while(|k| **k as usize > at) {
            let f = &mut self.open[k as usize];
            f.below.remove(&*name);
            match (&v, f.lines.imports.denotes(&name)) {
                (Visible::Cons(new), Some(Visible::Cons(_))) => {
                    let shared = f.shared.entry(name.clone()).or_default();
                    shared.0.extend(new);
                    shared.1 = true;
                }
                _ if f.lines.bring(&name) && !f.names.contains_key(&name) => {
                    ops.bind(&name, Layer::Frame);
                    f.names.insert(name.clone(), v.clone());
                }
                _ => {}
            }
        }
        let f = self.binding_in(at);
        if let (Visible::Cons(_), Some(Visible::Cons(_))) = (&v, f.lines.imports.denotes(&name)) {
            f.shared.entry(name.clone()).or_default();
        }
        let names = &mut f.names;
        match (names.get_mut(&name), v) {
            (Some(Visible::Cons(cs)), Visible::Cons(more)) => {
                cs.extend(more);
                ops.touch();
                Ok(())
            }
            (Some(_), _) => Err(name),
            (None, v) => {
                ops.bind(&name, Layer::Frame);
                names.insert(name, v);
                Ok(())
            }
        }
    }

    /// Bind `name` in the innermost block, which must not bind it yet, without telling the operator
    /// index.
    #[cfg(test)]
