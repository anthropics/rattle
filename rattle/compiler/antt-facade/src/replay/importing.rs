// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds an author's imports to a snippet's scope.
//!
//! An import only gives a meaning to a name that has none, or adds an instance, of which antt never prefers
//! one to another. So text that is valid without it means the same with it, or is an error.

use std::mem;
use std::sync::Arc;

use antt_elab::ast::GlobalId;
use antt_elab::ast::Passes;
use antt_elab::build::Group;
use antt_elab::build::Node;
use antt_elab::build::Var;
use antt_elab::names::Name;
use antt_elab::plugin::Refusal;
use antt_elab::scope::GlobalKind;
use antt_elab::scope::Import;
use antt_elab::scope::ModuleExports;
use antt_elab::session::entry::GuestBrings;
use antt_elab::session::entry::GuestUse;
use antt_elab::session::entry::Lent;
use antt_elab::span::Handle;
use antt_elab::span::Span;
use antt_terms::level::Level;
use antt_terms::level::LevelParam;

use super::INSTANCE;
use super::PROVERS;
use super::Replay;
use super::citing::fixed_levels;
use super::name;
use crate::HOST;
use crate::check::BUILT_IN;
use crate::import_line;
use crate::import_line::APPLIED;
use crate::import_line::Brings;
use crate::import_line::HOLE;
use crate::import_line::Line;
use crate::import_line::parts;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::term::Snippet;

/// A variable that has to be bound around a snippet, to the arguments of an import.
pub(super) struct Given<'t> {
    pub(super) variable: Var<'t>,
    pub(super) value: Node,
    pub(super) at: Span,
}

/// A snippet's imports, each with its place and with what it gives to its module.
type Applied<'m> = Vec<(&'m Line, Passes, Span)>;

impl<'m, 't> Replay<'m, '_, '_, 't> {
    /// Reads the arguments of a snippet's imports. It leaves out each that gives terms and isn't used.
    pub(super) fn apply_imports(
        &mut self,
        group: &mut Group<'t>,
        snippet: &Snippet,
    ) -> Result<(Applied<'m>, Vec<Given<'t>>), Refusal> {
        let (imports, id) = (&self.module.authors_imports, snippet.location_id);
        let mut lines = Vec::from_iter(imports.serving(id));
        let has_terms = |(_, line): &(&u32, &Line)| line.terms.is_some();
        if lines.iter().any(has_terms) {
            let used = imports.used_by(snippet, |word| self.is_of_the_source(id, word));
            lines.retain(|it| !has_terms(it) || used.contains_key(it.0));
        }

        let (mut applied, mut all_given) = (Vec::new(), Vec::new());
        for (&location_id, line) in lines {
            let (from, at) = (&line.from, self.names.place(Handle(location_id)));
            let import = self.import(from)?;
            if import == BUILT_IN || self.filling.takes(import).is_none() {
                return Err(Refusal::new(at, format!("can't import `{from}`")));
            } else if matches!(line.brings, Brings::Nothing) {
                let message = format!("can't import `{from}`, which isn't a direct dependency's");
                return Err(Refusal::new(at, message));
            }

            let Some(terms) = &line.terms else {
                let levels = line.levels.iter().map(|it| self.level_given(it));
                applied.push((line, Passes::new(levels.collect()), at));
                continue;
            };
            let Some(parameters) = self.filling.parameters_of(import) else {
                return Err(Refusal::new(at, format!("`{from}` takes no terms")));
            };

            let around = self.scope.clone();
            let entered = self.enter_scope_of(line, &applied, parameters, id);
            let value = entered.and_then(|()| self.read(group, terms));
            self.scope = around;

            let variable = Var::generated(&mut self.names, &name(APPLIED, at)?, HOST, at)?;
            let value = value?;
            all_given.push(Given { variable, value, at });
            applied.push((line, variable.gives(parameters), at));
        }
        Ok((applied, all_given))
    }

    /// Leaves the scope where an import stands, which has its generics and the earlier imports. Nothing that is
    /// declared around the snippet is in it, or hides anything.
    fn enter_scope_of(
        &mut self,
        line: &Line,
        earlier: &Applied<'m>,
        parameters: GlobalId,
        snippet: u32,
    ) -> Result<(), Refusal> {
        let at = self.names.place(Handle(snippet));
        let (locals, levels) = (mem::take(&mut self.scope.locals), mem::take(&mut self.scope.levels));
        self.bring_in(NO_LOCATION, earlier)?;

        // antt would bind each by a `let` around the application, where it allows none.
        self.scope.instances.clear();

        for generic in &line.generics {
            let (word, identity) = generic.split_once('.').unwrap_or((generic, ""));
            let is_it = |it: &&(Name, Var<'t>)| self.generics.contains(&(it.1, identity.to_string()));
            let level = levels.iter().find(|it| it.0.canonical() == generic);

            if let Some(level) = level {
                self.scope.levels.push(level.clone());
            } else if let Some((_, variable)) = locals.iter().rfind(is_it) {
                self.scope.locals.push((name(word, at)?, *variable));
            } else {
                let message = format!("this uses an import whose `{word}` isn't in scope here");
                return Err(Refusal::new(at, message));
            }
        }

        // They would see every hypothesis around the snippet.
        for tactic in PROVERS {
            self.scope.tactics_refused.push(name(tactic, at)?);
        }

        let module = Import::lent(&name(APPLIED, at)?, parameters, None);
        self.scope.globals.push(module);
        Ok(())
    }

    pub(super) fn bring_in(&mut self, snippet: u32, lines: &Applied<'m>) -> Result<(), Refusal> {
        for (line, passes, at) in lines {
            let (from, at) = ((&line.from, passes), *at);
            match &line.brings {
                Brings::Module(alias) => self.bring_module(snippet, from, name(alias, at)?, at)?,
                Brings::Items(items) => {
                    for (item, alias) in items {
                        self.bring_item(snippet, from, (&name(item, at)?, &name(alias, at)?), at)?;
                    }
                }
                Brings::Nothing => {}
            }
        }
        Ok(())
    }

    /// It is none if the snippet lacks one of its names. antt then refuses a term that uses the import.
    fn level_given(&self, written: &import_line::Level) -> Option<Level> {
        let mut above = Vec::new();
        for (name, steps) in &written.above {
            let mut levels = self.scope.levels.iter();
            let (_, index) = levels.find(|(it, _)| it.canonical() == name)?;
            above.push((LevelParam(*index), u64::from(*steps)));
        }
        Level::from_summands(written.constant.into(), &above)
    }

    fn bring_module(
        &mut self,
        snippet: u32,
        (from, passes): (&Path, &Passes),
        alias: Name,
        at: Span,
    ) -> Result<(), Refusal> {
        let rename = Some(alias.clone());
        let leaf = leaf_at(from, passes, GuestBrings::Module { rename }, at)?;
        check_spelling(&alias, at)?;
        let earlier = self.module_named(alias.canonical());
        if self.is_hidden(snippet, &alias) || earlier.is_some_and(|it| leads_alike(it, &leaf)) {
            return Ok(());
        }
        if leaf.path[..] != [alias.clone()] {
            self.check_begins_no_path(&alias, at)?;
        }
        if !self.meanings(alias.canonical()).is_empty() {
            return Err(names_an_item(&alias, at));
        }
        self.check_unreserved(&alias, at)?;

        self.scope.uses.push(leaf);
        Ok(())
    }

    fn bring_item(
        &mut self,
        snippet: u32,
        (from, passes): (&Path, &Passes),
        (item, alias): (&Name, &Name),
        at: Span,
    ) -> Result<(), Refusal> {
        let import = self.import(from)?;
        let rows = self.filling.named(import, item).into_iter();
        let mut rows = Vec::from_iter(rows.filter(|row| row.public).cloned());

        // A tactic under another name would pass for a function.
        for own in self.built_in().iter().flat_map(|it| &it.names) {
            rows.retain(|row| row.global != own.global);
        }
        if rows.is_empty() {
            let message = format!("`{from}` doesn't export an item `{item}`");
            return Err(Refusal::new(at, message));
        }

        // Only a leaf can give an item arguments, so it takes the place of the rows.
        let rename = Some(alias.clone());
        let mut leaf = leaf_at(from, passes, GuestBrings::Item { rename }, at)?;
        leaf.path.push(item.clone());
        leaf.places.push(at);
        let mut leaves = self.scope.uses.iter();
        if leaves.any(|it| it.brings == leaf.brings && leads_alike(it, &leaf)) {
            return Ok(());
        }

