// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What refusals tell of named blocks.

use super::*;
use crate::matter::scope::{Hint, InABlock, Unbound};

impl<'a> Scoper<'a, '_> {
    /// The path from here to a block that has ended, and whether it is `pub` all the way.
    fn way_to<'c>(&self, whole: &'c str) -> Option<(&'c str, bool)> {
        let below = |it_is: &str| whole.strip_prefix(it_is)?.strip_prefix('.');
        let mut open = (self.named.open.iter().rev()).map(|k| &*self.named.all[*k].module);
        let path = (open.find_map(below)).or_else(|| below(self.home()))?;
        let mut names = path.split('.');
        let first = names.next()?;
        self.covered_before_a_dot(path).is_none().then_some(())?;
        let begins = &self.named.all[self.block_named(first)?.0];
        (begins.module == whole[..whole.len() - path.len() + first.len()]).then_some(())?;
        let step = |at: Arc<ModuleExports>, name| {
            let row = self.asked.module_named(&at, &Unmarked::of(name))?;
            Some(Arc::clone(&row.table))
        };
        Some((path, names.try_fold(begins.here.clone()?, step).is_some()))
    }

    /// The block that has `text`, or one operator with that part: one of this text that has ended, rather one that shows it here and the nearest; or one that a line brings or leads to.
    /// `constructor`: it is to be one.
    #[cold]
    pub(in crate::scope) fn a_block_that_has(
        &self,
        text: &str,
        constructor: bool,
    ) -> Option<Box<InABlock>> {
        use crate::message::Import as Line;
        // (not in a term that a front end hands over, whose modules its author does not see)
        self.mod_lines.as_ref()?;
        let here = self.chain_now();
        let has = |table: &ModuleExports, path: &str, open: bool| {
            let (first, own) = (path.split('.').next()?, self.holds_the_block(table));
            let a_part = |it: &&Import| {
                atoms::has_a_hole(&it.spelling) && atoms::atoms(&it.spelling).any(|it| it == text)
            };
            // (of a row that has not been looked up enough is known: it is another file's, and no constructor)
            let late = table.waits_for(text);
            let row = (!late).then(|| self.asked.named_for_a_warning(table, text).first().copied());
            let row = row.and_then(|it| {
                let all = || self.asked.all_of(table).some_names().not_on_a_shelf();
                it.or_else(|| all().iter().find(a_part))
            });
            let inner = self.asked.module_named(table, &Unmarked::of(text));
            let name = row.map_or(text, |it| &it.spelling);
            let is_one = row.is_some_and(|it| self.is_a_constructor(it.global));
            // (a member of a type beside the block comes first)
            let beside = self.type_named(first);
            let next = path.split('.').nth(1).unwrap_or(name);
            let shown = late || row.is_some() || inner.is_some();
            ((shown || own && self.asked.hides(table, text))
                && (is_one || !constructor)
                && self.lookup_local(first).is_none()
                && beside.is_none_or(|it| !self.has_member(it, next)))
            .then_some(())?;
            let path = Self::name_spelling(path);
            let line = match (row, inner) {
                (None, Some(it)) => Line::module(&it.table.module).by_the_path_as_written(
                    &format!("{}.{}", path.spelled(), crate::names::written(text)),
                ),
                _ => Line::of(&table.module, name).by_the_path_as_written(path.spelled()),
            };
            // (a module has the name here, so the line has to give another)
            let taken = self.frames.module(name).is_some() || self.own_child_named(name).is_some();
            let renamed = (taken && row.is_some()).then(|| "…".to_string());
            let line = Line { renamed, ..line };
            let takes = match self.block_of(table) {
                Some(it) => {
                    in_common(&it.chain, &here).1 < counts(&it.chain).1 && self.may_want_a_term(it)
                }
                None => !table.taken_at.gives_terms() && self.asked.has_a_row(table, PARAMETERS),
            };
            let begins = self.block_named(first).filter(|_| own);
            let begins = begins.map(|it| &self.named.all[it.0]);
            let line_of = |it| self.lines().line_col(self.src, self.span(it).start).0 as u64;
            let its = |it: &Import| self.globals.file_of(it.global) == table.file;
            Some(InABlock {
                add: (shown && open).then_some(line),
                block: path,
                begins_at: own.then(|| Self::name_spelling(first)),
                part_at: (begins.filter(|it| it.begun > 1))
                    .map(|it| line_of(it.parts[it.begun - 1].0)),
                goes_on: begins.is_some_and(|it| it.begun < it.parts.len()),
                name: Self::name_spelling(name),
                by_a_part: name != text,
                takes_parameters: row.is_some_and(its) && !is_one && takes,
            })
        };
        let ended = self.named.all.iter().rev().filter_map(|it| {
            let (path, open) = self.way_to(&it.module).filter(|_| it.open.is_none())?;
            has(it.here.as_ref()?, path, open)
        });
        let nearest = |it: &InABlock| (it.add.is_none(), it.by_a_part, it.block.spelled().len());
        let found = ended.min_by_key(nearest).or_else(|| {
            let brought = (self.frames.qualifiers().into_iter()).filter(|it| !it.0.contains('.'));
            let behind = self.named_on_lines().flat_map(|(q, e)| {
                let (q, rows) = (self.mounts.written(q), self.asked.all_of(e).modules());
                let free = self
                    .lookup_frames(antt_text::show::first_name(&q))
                    .is_none();
                let path = move |row: &ModuleRow| format!("{q}.{}", row.spelling);
                (rows.iter().filter(move |_| free)).map(move |row| (path(row), &row.table))
            });
            (brought.map(|(q, e)| (q.to_string(), e)).chain(behind))
                .filter(|(_, e)| e.block_in > 0 && !self.holds_the_block(e))
                .filter_map(|(q, e)| has(e, &q, true))
                .min_by_key(nearest)
        });
        found.map(Box::new)
    }
