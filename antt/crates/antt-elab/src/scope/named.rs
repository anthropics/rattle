// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks, `mod X Γ where`: sections whose `pub` names are a table, and whose name is a row of the scope around.

mod words;

use super::*;
use crate::matter::scope::{Finding, MadeARow, WantedFor};
use layers::{Below, Module, Takes};

mod parts;

/// The blocks around a declaration, outermost first, each with how many levels and terms it binds.
type Chain = Arc<[(ModuleId, u32, u32)]>;

#[derive(Default)]
struct Block<'a, 't> {
    module: String,
    public: bool,
    /// each opening: its name, its declaration and its body
    parts: Vec<(TokIx, &'a cst::Decl, &'a [DeclId])>,
    /// how many of them have begun
    begun: usize,
    /// its first line was refused, or that of a block around
    refused: bool,
    /// the `module _` block in which it stands
    within: Option<DeclId>,
    /// what all its openings declare and bring
    names: Below<'a>,
    blocks: TextMap<&'a str, usize>,
    /// something in it is marked `pub`
    shows: bool,
    /// the type that is declared beside it under its name
    beside: Option<DeclId>,
    /// the place of its frame, while it is open
    open: Option<usize>,
    /// its frame, while it is not
    shut: Frame<'a>,
    header: Option<parts::Header<'t>>,
    chain: Chain,
    /// its row [`PARAMETERS`]
    parameters: Option<GlobalId>,
    /// its `pub` rows at its last end, as a place of this file sees them, which shares parameters with it in silence
    here: Option<Arc<ModuleExports>>,
    /// a `pub` line stands in it, or in a block to which it leads
    passes_on: bool,
}

#[derive(Default)]
pub(super) struct Blocks<'a, 't> {
    /// each after the one around it; the first stands for the file
    all: Vec<Block<'a, 't>>,
    open: Vec<usize>,
    by_module: TextMap<String, usize>,
    /// by the name on an opening: the block, and which opening it is
    parts: crate::hash::Map<TokIx, (usize, usize)>,
    /// the last step of the last walk down a path was a row
    pub(super) came_by_a_row: std::cell::Cell<bool>,
    /// the last walk down a path came to a block by the whole path of the file's own module
    pub(super) by_the_own_path: std::cell::Cell<bool>,
}

fn counts(chain: &[(ModuleId, u32, u32)]) -> (u32, u32) {
    (chain.iter()).fold((0, 0), |sum, it| (sum.0 + it.1, sum.1 + it.2))
}

fn in_common(a: &Chain, b: &Chain) -> (u32, u32) {
    let shared = a.iter().zip(&**b).take_while(|(a, b)| a.0 == b.0).count();
    counts(&a[..shared])
}

impl<'a, 't> Scoper<'a, 't> {
    pub(super) fn in_a_named_block(&self) -> bool {
        !self.named.open.is_empty()
    }

    pub(super) fn in_a_private_block(&self) -> bool {
        (self.named.open.iter()).any(|k| !self.named.all[*k].public)
    }

    fn innermost_block(&self) -> Option<&Block<'a, 't>> {
        Some(&self.named.all[*self.named.open.last()?])
    }

    /// `X.Y.`
    pub(super) fn path_of_the_block(&self) -> String {
        let path = |it: &Block<'_, '_>| format!("{}.", &it.module[self.home().len() + 1..]);
        self.innermost_block().map_or(String::new(), path)
    }

    fn home(&self) -> &str {
        self.module_name.as_deref().unwrap_or("_")
    }

    /// Finds what the file, whose declarations are `decls`, and each of its named blocks take. The file's frame is the innermost.
    pub(super) fn scan(&mut self, decls: &'a [DeclId]) {
        let mut all = vec![Block::default()];
        let mut types = TextMap::default();
        let mut todo = Vec::from_iter(decls.iter().rev().map(|d| (*d, 0, None)));
        while let Some((d, of, within)) = todo.pop() {
            let (marks, it) = self.marks(d);
            let (it, public) = (self.whole.decl(it), marks.public.is_some());
            all[of].shows |= public;
            let mut below = |body: &[DeclId], of, within| {
                todo.extend(body.iter().rev().map(|d| (*d, of, within)));
            };
            match it {
                cst::Decl::Module {
                    name: Some(name),
                    again,
                    body,
                    ..
                } => {
                    let (new, text) = (all.len(), self.text(*name));
                    let k = match all[of].blocks.get(text) {
                        None if again.is_empty() => new,
                        Some(k) if all[*k].within == within => *k,
                        _ => continue,
                    };
                    if k == new {
                        let module = format!("{}.{}", self.home(), self.toks_view().text(*name));
                        self.named.by_module.insert(module.clone(), k);
                        all[of].blocks.insert(text, k);
                        all.push(Block {
                            module,
                            public,
                            within,
                            ..Block::default()
                        });
                    }
                    (self.named.parts).insert(*name, (k, all[k].parts.len()));
                    all[k].parts.push((*name, it, &body.items));
                    below(&body.items, k, None);
                }
                cst::Decl::Module { body, .. } => below(&body.items, of, Some(d)),
                cst::Decl::Mutual(body) => below(&body.items, of, within),
                _ => {
                    let lines = self.opened_by(&[d]).into_sorted();
                    let lines = lines.filter(|_| within.is_none() && of > 0);
                    lines.for_each(|it| all[of].names.entry(it.0).or_default().extend(it.1));
                    for (tok, kind, _) in self.group_names(d).into_iter().flatten() {
                        let takes = match kind {
                            GlobalKind::Con { .. } => Takes::Constructor,
                            _ => Takes::Declaration,
                        };
                        if matches!(kind, GlobalKind::Sort | GlobalKind::Record) {
                            types.entry((of, self.text(tok))).or_insert(d);
                        }
                        let name = all[of].names.entry(self.text(tok));
                        name.or_default().push((tok, takes));
                    }
                }
            }
        }
        for ((of, name), d) in types.into_sorted() {
            if let Some(k) = all[of].blocks.get(name).copied() {
                all[k].beside = Some(d);
            }
        }
        self.frames.cover(FILE, std::mem::take(&mut all[0].names));
        self.frames
            .name_the_blocks(std::mem::take(&mut all[0].blocks));
        self.named.all = all;
    }

    /// Refuses the name of a block. Then its body is not read.
    pub(super) fn check_the_name_of_a_block(&self, tok: TokIx) -> SResult<()> {
        let (name, at) = (self.text(tok), self.span(tok));
        if self.is_a_plugins() {
            return self.finds(at, Finding::NamedBlockInAPluginsLibrary);
        }
        if let Err(why) = crate::project::check_module_segment(Unmarked::of(name).characters()) {
            return self.err(at, why);
        }
        let hidden = (self.frames.means_past(name, true)).filter(|it| {
            let asked = self.header().imports.is_asked_for(name, it.at > HEADER);
            asked && self.may_head_a_pattern(&it.it)
        });
        let hidden =
            hidden.filter(|it| matches!(*it.it, Visible::Cons(_)) || it.at < self.frames.scope());
        if !self.named.parts.contains_key(&tok)
            && self.frames[self.frames.scope()].blocks.contains_key(name)
        {
            return self.err(
                at,
                "a block is opened again only where it was first opened, inside the same `mod _` or outside both: move this opening there",
            );
        }
        if !self.named.parts.contains_key(&tok)
            || (self.frames.joining(name)).any(|it| !matches!(it, Visible::Global(_)))
            || (hidden.as_ref()).is_some_and(|it| it.own || !self.is_of_the_table(it.at))
        {
            let name = self.named_at(tok);
            return self.finds(at, Finding::DeclaredAlreadyInThisBlock { name });
        }
        if self.lookup_local(name).is_some() {
            let name = self.named_at(tok);
            return self.finds(at, Finding::RedeclaresAParameterOfTheModule { name });
        }
        if name == crate::session::PRIM_MODULE_NAME {
            return self.err(
                at,
                "`Prim` is the built-in module: give this block another name",
            );
        }
        let row = self.row_spelled_for(RowFor::ModuleBrought(&Unmarked::of(name)), None);
        if let Some(made_by) = row.or(hidden.map(|_| MadeARow::AUseLineBringsIt)) {
            let name = Self::name_spelling(name);
            let wanted_for = WantedFor::ANamedBlock;
            let finding = Finding::AlreadyANameOfThisModule {
                name,
                made_by,
                wanted_for,
            };
            return self.finds(at, finding);
        }
        self.covers_no_library_of_a_line(tok)?;
        self.is_no_member_beside(name, at, &[])
    }

    /// Whether the lines of the block `at` make rows of the table in hand.
    pub(super) fn is_of_the_table(&self, at: usize) -> bool {
        at == self.frames.scope() || at == HEADER && self.frames.join_the_file()
    }

    /// Refuses a name of a block that is spelled like a member of the type which is declared beside it, and has that name in the kernel; or of a type
    /// that a line below the header brings beside it, unless `rows`, which a line brings, are that member.
    pub(super) fn is_no_member_beside(
        &self,
        name: &str,
        at: Span,
        rows: &[&Import],
    ) -> SResult<()> {
        let scope = self.frames.scope();
        let Some(open) = (self.innermost_block()).filter(|it| it.open == Some(scope)) else {
            return Ok(());
        };
        let declared = |d| {
            let names = self.group_names(d).unwrap_or_default();
            let word = crate::names::before_it_gave_way(name);
            let of = members::derived_for_one(&word).map(|it| it.0);
            (names[1..].iter().chain(&self.fields_written(d))).any(|it| self.text(it.0) == name)
                || names[0].1 == GlobalKind::Sort
                    && (members::derived_for_all(&word).is_some()
                        || names[1..].iter().any(|it| Some(self.text(it.0)) == of))
        };
        let around = &self.frames[self.frames.scope_of(scope - 1)].lines.imports;
        let covers =
            |it, row: &&Import| self.covers(it, &Import::lent_as(name.into(), row.global, None));
        match match (open.beside, around.denotes(self.text(open.parts[0].0))) {
            (Some(d), _) => declared(d),
            (_, Some(Visible::Global(it))) if rows.is_empty() => self.has_member(*it, name),
            (_, Some(Visible::Global(it))) => rows.iter().any(|row| covers(*it, row)),
            _ => false,
        } {
            true => self.finds_cold(at, |s| Finding::NameInABlockIsAMembers {
                name: Self::name_spelling(name),
                of: Box::new(s.named_at(open.parts[0].0)),
            }),
            false => Ok(()),
        }
    }

    /// The frame in which the block, or its part, that is named at `name` binds its names.
    pub(super) fn frame_of_a_named_block(&mut self, name: TokIx) -> Frame<'a> {
        let k = self.named.parts[&name].0;
        Frame {
            block: Some(k),
            locals_base: self.locals.len(),
            ..std::mem::take(&mut self.named.all[k].shut)
        }
    }

    /// The innermost frame is the body of a named block, which begins.
    pub(super) fn named_block_begins(&mut self) {
        self.a_block_or_a_line_is_read();
        let (at, chain) = (self.frames.top(), self.chain_now());
        let k = self.frames[at].block.expect("a named block's");
        let it = &mut self.named.all[k];
        (it.open, it.begun) = (Some(at), it.begun + 1);
        self.named.open.push(k);
        if it.begun == 1 {
            it.chain = chain;
            self.frames.cover(at, it.names.clone());
            self.frames.name_the_blocks(it.blocks.clone());
        } else {
            self.frames.share_again(&mut self.ops);
        }
    }

    /// The definition [`PARAMETERS`] of the block that has just begun, if it binds more than the scope around. It is a row if something of the block is seen outside.
    pub(super) fn parameters_of_the_block(
        &mut self,
        body: &[DeclId],
        admit: &mut dyn Admit,
    ) -> SResult<Option<Scoped>> {
        let (k, outer) = self.named.open.split_last().expect("begun");
        let (k, it) = (*k, &self.named.all[*k]);
        let line = |it: &&(ModuleId, u32, u32)| it.0 == ModuleId::OF_THE_LINE;
        let (around, theirs) = match outer.last().map(|k| &self.named.all[*k]) {
            Some(it) => (counts(&it.chain), it.parameters),
            None => (
                (it.chain.first().filter(line)).map_or((0, 0), |it| (it.1, it.2)),
                (self.made_rows.iter().find(|it| it.spelling == PARAMETERS)).map(|it| it.global),
            ),
        };
        let (own, name) = (counts(&it.chain), it.parts[0].0);
        let (mut back, mut made) = (None, theirs);
        if own != around && own.1 > 0 {
            let (path, seen) = (self.path_of_the_block(), it.shows);
            // (it also checks the parameters that no declaration takes)
            if seen || !body.iter().any(|d| self.takes_the_parameters(*d)) {
                let hint = format!("{path}module");
                let at = self.span(name);
                let (group, row) = self.make_the_parameters(admit, (&hint, seen), at)?;
                (back, made) = (group, seen.then_some(row.global));
            }
        }
        self.named.all[k].parameters = made;
        Ok(back)
    }

    /// The table of the open block `it`, with all that it has so far. If it has the name `next`, the other rows are left out.
    #[expect(clippy::disallowed_fields, reason = "the table is the text's own")]
    fn so_far(&self, it: &Block<'_, '_>, next: Option<&str>, taken_at: Passes) -> ModuleExports {
        let at = it.open.expect("an open block");
        let (names, lines) = (&self.frames[at].names, &self.frames[at].lines);
        let next = next.filter(|it| names.contains_key(*it) || lines.bring(it));
        let asked = |spelling: &str| next.is_none_or(|it| it == spelling);
        let mut rows = self.rows_declared_in(at, next);
        let brought = (lines.used.iter()).filter(|it| it.public && asked(&it.spelling));
        rows.extend(brought.cloned());
        rows.extend((it.parameters).map(|it| Import::lent_as(PARAMETERS.to_string(), it, None)));
        let modules = (lines.used_modules.iter()).filter(|it| asked(it.spelling.characters()));
        let mut table = self.table_of(it.module.clone(), rows, modules.cloned().collect());
        (table.takes, table.block_in) = (counts(&it.chain).0, self.home().len());
        table.taken_at = taken_at;
        table
    }

    /// `rows`, for a table: those for blocks of this file hold the view from outside.
    fn rows_for_modules<'r>(&self, rows: impl Iterator<Item = &'r ModuleRow>) -> Vec<ModuleRow> {
        let row = |row: &ModuleRow| ModuleRow {
            table: (self.view_of_a_block(&row.table))
                .map_or_else(|| Arc::clone(&row.table), |it| it.outside().into()),
            ..row.clone()
        };
        rows.map(row).collect()
    }

    /// At the end of a scope: a `pub` definition has no private block beside it, or a path behind the name would mean its field outside.
    pub(super) fn refuse_unlike_marks(&mut self) {
        let at = self.frames.scope();
        for (name, k) in self.frames[at].blocks.sorted() {
            let own = match self.frames[at].names.get(*name) {
                Some(Visible::Global(g)) if !self.private_globals.contains(g) => Some(*g),
                _ => (self.rows().find(|it| it.public && it.spelling == *name)).map(|it| it.global),
            };
            let it = &self.named.all[*k];
            if !it.public
