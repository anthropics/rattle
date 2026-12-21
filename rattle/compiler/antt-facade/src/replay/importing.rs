


















































                        self.bring_item(snippet, from, (&name(item, at)?, &name(alias, at)?), at)?;
                    for (item, alias) in items {
                    }
                "" => alone.push(first),
                _ => {}
                applied.push((line, Passes::new(levels.collect()), at));
                Brings::Items(items) => {
                Brings::Module(alias) => self.bring_module(snippet, from, name(alias, at)?, at)?,
                Brings::Nothing => {}
                continue;
                continue;
                continue;
                continue;
                Err(already_in_scope(alias, "as a module", at))
                Err(already_in_scope(alias, "as one of antt's own names", at))
                Err(names_an_item(alias, at))
                let instance = (Lent::Global(row.global), Vec::new());
                let levels = line.levels.iter().map(|it| self.level_given(it));
                let message = "a constructor can be imported only under its declared name";
                let message = format!("can't import `{from}`, which isn't a direct dependency's");
                let message = format!("this uses an import whose `{word}` isn't in scope here");
                Ok(())
                rename.as_ref().or(it.path.last()).map(Name::canonical) == Some(wanted)
                return Err(names_an_item(alias, at));
                return Err(Refusal::new(at, format!("`{from}` takes no terms")));
                return Err(Refusal::new(at, format!("can't import `{from}`")));
                return Err(Refusal::new(at, message));
                return Err(Refusal::new(at, message));
                return Err(Refusal::new(at, message));
                second if below.contains(second) || first == BUILT_IN => in_paths.push(first),
                self.scope.globals.push(row);
                self.scope.instances.push(instance);
                self.scope.levels.push(level.clone());
                self.scope.locals.push((name(word, at)?, *variable));
                }
            && self.filling.level_names(id).unwrap_or_default().is_empty()
            // antt tells constructors apart by their types, unless a leaf brings one.
            _ => false,
            _ => None,
            above.push((LevelParam(*index), u64::from(*steps)));
            all_given.push(Given { variable, value, at });
            applied.push((line, variable.gives(parameters), at));
            check_spelling(alias, at)?;
            GuestBrings::Item { rename } => rename.as_ref().map(Name::canonical),
            GuestBrings::Module { rename } => {
            if !all.all(overloads) {
            if import == BUILT_IN || self.filling.takes(import).is_none() {
            if is_lent && earlier.contains(&(row.global, row.passes.clone())) {
            if is_lent && self.is_plain_instance(&row) {
            if is_lent {
            if let Some(level) = level {
            if self.is_hidden(snippet, alias) {
            if self.is_renamed_constructor(row.global, alias) {
            let (_, index) = levels.find(|(it, _)| it.canonical() == name)?;
            let (from, at) = (&line.from, self.names.place(Handle(location_id)));
            let (from, at) = ((&line.from, passes), *at);
            let (word, identity) = generic.split_once('.').unwrap_or((generic, ""));
            let around = self.scope.clone();
            let entered = self.enter_scope_of(line, &applied, parameters, id);
            let first = names.next().unwrap_or_default();
            let import = self.import(from)?;
            let is_it = |it: &&(Name, Var<'t>)| self.generics.contains(&(it.1, identity.to_string()));
            let is_stray = |it| !is_in_word(it) && it != HOLE;
            let level = levels.iter().find(|it| it.0.canonical() == generic);
            let may_share = is_lent && self.is_constructor(row.global);
            let message = format!("`{from}` doesn't export an item `{item}`");
            let message = format!("`{name}` mixes words and symbols, so import it `as {word}`");
            let mut all = earlier.iter().map(|(other, _)| *other);
            let mut levels = self.scope.levels.iter();
            let mut names = word.split('.');
            let overloads = |other| may_share && self.is_constructor(other);
            let Some(below) = self.roots.get(first) else {
            let Some(parameters) = self.filling.parameters_of(import) else {
            let Some(terms) = &line.terms else {
            let used = imports.used_by(snippet, |word| self.is_of_the_source(id, word));
            let value = entered.and_then(|()| self.read(group, terms));
            let value = value?;
            let variable = Var::generated(&mut self.names, &name(APPLIED, at)?, HOST, at)?;
            let word = name.canonical().replace(is_stray, "_");
            lines.retain(|it| !has_terms(it) || used.contains_key(it.0));
            match &line.brings {
            match names.next().unwrap_or_default() {
            return Err(already_in_scope(alias, "as a library", at));
            return Err(already_in_scope(alias, "by its parts", at));
            return Err(already_in_scope(name, "as a name that clauses bind", at));
            return Err(names_an_item(&alias, at));
            return Err(Refusal::new(at, message));
            return Err(Refusal::new(at, message));
            return false;
            return if self.module_named(alias.canonical()).is_some() {
            return Ok(());
            return Ok(());
            row.passes = fixed_levels(&row.passes).at(takes, &Passes::default());
            row.spelling = alias.canonical().to_string();
            rows.retain(|row| row.global != own.global);
            self.check_begins_no_path(&alias, at)?;
            self.check_begins_no_path(alias, at)?;
            self.check_unreserved(alias, at)?;
            self.scope = around;
            self.scope.tactics_refused.push(name(tactic, at)?);
            self.scope.uses.push(leaf);
            || self.module.withheld.contains(&(snippet, word.to_string()))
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
            } else if at_levels.any(|it| it == alias.canonical()) {
            } else if let Some((_, variable)) = locals.iter().rfind(is_it) {
            } else if matches!(line.brings, Brings::Nothing) {
            } else if own.any(|it| it.spelling == alias.canonical()) {
            } else {
            } else {
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (from, passes): (&Path, &Passes),
        (from, passes): (&Path, &Passes),
        (item, alias): (&Name, &Name),
        (self.filling.takes(import).unwrap_or(0), has_terms.into())
        // A tactic under another name would pass for a function.
        // antt says why a name lacks its module's arguments only if a leaf brings it.
        // antt would bind each by a `let` around the application, where it allows none.
        // As in `get_elem?`.
        // Only a leaf can give an item arguments, so it takes the place of the rows.
        // They would see every hypothesis around the snippet.
        alias: Name,
        at: Span,
        at: Span,
        binders.all(|it| has_target && it.instance && it.name == INSTANCE)
        check_spelling(&alias, at)?;
        earlier: &Applied<'m>,
        entry.is_some_and(|entry| matches!(entry.kind, GlobalKind::Con { .. }))
        for (&location_id, line) in lines {
        for (line, passes, at) in lines {
        for (name, steps) in &written.above {
        for generic in &line.generics {
        for mut row in rows {
        for own in self.built_in().iter().flat_map(|it| &it.names) {
        for row in &mut rows {
        for tactic in PROVERS {
        for word in text.split(is_break) {
        format!("`{name}` already has a meaning here, {meaning}, so import it under another name");
        group: &mut Group<'t>,
        if !alias.canonical().contains(HOLE) {
        if !is_lent && !self.is_hidden(snippet, alias) {
        if !self.filling.is_an_instance(id) || !row.passes.is_empty() {
        if !self.meanings(alias.canonical()).is_empty() {
        if ["Self", "io", "result", "self"].contains(&part) {
        if leaf.path[..] != [alias.clone()] {
        if leaves.any(|it| it.brings == leaf.brings && leads_alike(it, &leaf)) {
        if lines.iter().any(has_terms) {
        if parts(alias.canonical()).any(is_name) || parts(alias.canonical()).all(is_taken) {
        if rows.is_empty() {
        if self.is_hidden(snippet, &alias) || earlier.is_some_and(|it| leads_alike(it, &leaf)) {
        if self.roots.contains_key(alias.canonical()) {
        in_paths.find(|name| alone.contains(name) || is_local(*name))
        leaf.path.push(item.clone());
        leaf.places.push(at);
        let (imports, id) = (&self.module.authors_imports, snippet.location_id);
        let (locals, levels) = (mem::take(&mut self.scope.locals), mem::take(&mut self.scope.levels));
        let (mut alone, mut in_paths) = (Vec::new(), Vec::new());
        let (mut applied, mut all_given) = (Vec::new(), Vec::new());
        let all = Vec::from_iter(rows.map(|it| it.spelling.as_str()).chain(at_levels));
        let at = self.names.place(Handle(snippet));
        let binders = self.filling.implicit_arguments(id).unwrap_or_default();
        let built_in = self.built_in();
        let declared = declared.and_then(|it| it.rsplit('.').next());
        let declared = self.filling.global(id).map(|it| it.name.as_str());
        let earlier = self.meanings(alias.canonical());
        let earlier = self.module_named(alias.canonical());
        let entry = self.filling.global(id);
        let has_target = self.block.is_some() && !self.signature.has_no_instance;
        let has_terms = self.filling.parameters_of(import).is_some();
        let has_terms = |(_, line): &(&u32, &Line)| line.terms.is_some();
        let id = row.global;
        let import = self.import(from)?;
        let is_break = |it: char| !it.is_alphanumeric() && !matches!(it, '_' | '.');
        let is_lent = passes.is_empty() && rows.iter().all(is_whole);
        let is_local = |name| self.scope.locals.iter().any(|it| it.0.canonical() == name);
        let is_name = |part| all.contains(&part) || self.module_named(part).is_some();
        let is_taken = |part| all.iter().any(|it| parts(it).any(|other| other == part));
        let is_whole = |row: &Import| row.passes.all_given() || self.is_constructor(row.global);
        let leaf = leaf_at(from, passes, GuestBrings::Module { rename }, at)?;
        let module = Import::lent(&name(APPLIED, at)?, parameters, None);
        let mut above = Vec::new();
        let mut at_levels = self.scope.uses.iter().filter_map(|it| match &it.brings {
        let mut binders = binders.iter().flatten();
        let mut in_paths = in_paths.into_iter();
        let mut leaf = leaf_at(from, passes, GuestBrings::Item { rename }, at)?;
        let mut leaves = self.scope.uses.iter();
        let mut lines = Vec::from_iter(imports.serving(id));
        let mut locals = self.scope.locals.iter();
        let mut own = built_in.iter().flat_map(|it| &it.names);
        let mut rows = Vec::from_iter(rows.filter(|row| row.public).cloned());
        let named = named.filter(|item| item.spelling == spelling);
        let named = self.scope.globals.iter();
        let part = part.strip_suffix('?').unwrap_or(part);
        let rename = Some(alias.clone());
        let rename = Some(alias.clone());
        let rows = own.chain(&self.scope.globals);
        let rows = self.filling.named(import, item).into_iter();
        let takes = self.parameters_taken(import);
        Level::from_summands(written.constant.into(), &above)
        line: &Line,
        locals.any(|(local, _)| local.canonical() == word)
        message += "; or import its module `as m`, and write `m.` before the operator";
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((applied, all_given))
        parameters: GlobalId,
        parts(alias.canonical()).any(|part| self.is_of_the_source(snippet, part))
        self.bring_in(NO_LOCATION, earlier)?;
        self.check_unreserved(&alias, at)?;
        self.filling.import(BUILT_IN)?.clone().ok()
        self.is_constructor(id) && declared != Some(alias.canonical())
        self.scope.globals.push(module);
        self.scope.instances.clear();
        self.scope.uses.iter().find(|it| match &it.brings {
        self.scope.uses.push(leaf);
        snippet: &Snippet,
        snippet: u32,
        snippet: u32,
        snippet: u32,
        Vec::from_iter(named.map(|item| (item.global, item.passes.clone())))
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
        }
        }
        } else if !is_plain(part) {
        })
        });
    ) -> Result<(), Refusal> {
    ) -> Result<(), Refusal> {
    ) -> Result<(), Refusal> {
    ) -> Result<(Applied<'m>, Vec<Given<'t>>), Refusal> {
    /// A name of the source hides an import, as it does the prelude's item. It also hides an
    /// a part that no other has, and no part that is a name, or it could take over text that already parses.
    /// A path from a library's first name would read as one into that library.
    /// A variable from which the text projects in a way that reads as a library's path.
    /// antt binds each instance's bare name by a `let` around the snippet. That fails if it takes a level or an
    /// declared around the snippet is in it, or hides anything.
    /// How many levels a module takes, and 1 if it takes terms too.
    /// implicit argument, even where nothing uses it, and loses any argument that its module was given.
    /// It can't be a module's name, one of antt's own, or that of an item at given arguments. An operator needs
    /// It is none if the snippet lacks one of its names. antt then refuses a term that uses the import.
    /// Leaves the scope where an import stands, which has its generics and the earlier imports. Nothing that is
    /// operator that has it for a part.
    /// Reads the arguments of a snippet's imports. It leaves out each that gives terms and isn't used.
    /// The items in scope that have this name.
    /// Where it isn't in scope, a pattern would read it as a variable, and antt wouldn't warn.
    already_in_scope(name, "from the prelude or another import", at)
    at: Span,
    brings: GuestBrings,
    fn bring_item(
    fn bring_module(
    fn built_in(&mut self) -> Option<Arc<ModuleExports>> {
    fn check_begins_no_path(&self, alias: &Name, at: Span) -> Result<(), Refusal> {
    fn check_unreserved(&mut self, alias: &Name, at: Span) -> Result<(), Refusal> {
    fn enter_scope_of(
    fn is_constructor(&self, id: GlobalId) -> bool {
    fn is_hidden(&self, snippet: u32, alias: &Name) -> bool {
    fn is_of_the_source(&self, snippet: u32, word: &str) -> bool {
    fn is_plain_instance(&self, row: &Import) -> bool {
    fn is_renamed_constructor(&self, id: GlobalId, alias: &Name) -> bool {
    fn level_given(&self, written: &import_line::Level) -> Option<Level> {
    fn meanings(&self, spelling: &str) -> Vec<(GlobalId, Passes)> {
    fn module_named(&self, wanted: &str) -> Option<&GuestUse> {
    fn parameters_taken(&mut self, import: &str) -> (u32, u32) {
    for part in parts(name.canonical()) {
    from: &Path,
    if name.canonical().contains(HOLE) {
    leaf.applied = (!passes.is_empty()).then(|| (leaf.path.len(), passes.clone()));
    leaf.places = vec![at; leaf.path.len()];
    let is_in_word = |it: char| it.is_alphanumeric() || it == '_' || it == '\'';
    let is_plain = |part: &str| part.chars().all(is_in_word) || part.chars().all(is_symbol);
    let is_symbol = |it: char| !it.is_ascii_alphanumeric() && it != '_';
    let mut leaf = GuestUse::new(path.collect::<Result<_, _>>()?, false, brings);
    let mut message =
    let path = from.names().iter().map(|part| name(part, at));
    Ok(())
    Ok(leaf)
    one.path == other.path && one.applied == other.applied
    passes: &Passes,
    pub(super) at: Span,
    pub(super) fn apply_imports(
    pub(super) fn bring_in(&mut self, snippet: u32, lines: &Applied<'m>) -> Result<(), Refusal> {
    pub(super) fn variable_like_a_library<'a>(&self, text: &'a str) -> Option<&'a str> {
    pub(super) value: Node,
    pub(super) variable: Var<'t>,
    Refusal::new(at, message)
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
    }
) -> Result<GuestUse, Refusal> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Adds an author's imports to a snippet's scope.
//! An import only gives a meaning to a name that has none, or adds an instance, of which antt never prefers
//! one to another. So text that is valid without it means the same with it, or is an error.
/// `result`, or a generated name such as `T-Shape`, and an import would pass for it in the others.
/// A leaf for the module itself.
/// A snippet's imports, each with its place and with what it gives to its module.
/// A variable that has to be bound around a snippet, to the arguments of an import.
/// An antt name may be `n-1` or `x≤3`, which would pass for an expression. Only some clauses bind
fn already_in_scope(name: &Name, meaning: &str, at: Span) -> Refusal {
fn check_spelling(name: &Name, at: Span) -> Result<(), Refusal> {
fn leads_alike(one: &GuestUse, other: &GuestUse) -> bool {
fn leaf_at(
fn names_an_item(name: &Name, at: Span) -> Refusal {
impl<'m, 't> Replay<'m, '_, '_, 't> {
pub(super) struct Given<'t> {
type Applied<'m> = Vec<(&'m Line, Passes, Span)>;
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
use crate::check::BUILT_IN;
use crate::HOST;
use crate::import_line::APPLIED;
use crate::import_line::Brings;
use crate::import_line::HOLE;
use crate::import_line::Line;
use crate::import_line::parts;
use crate::import_line;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::term::Snippet;
use std::mem;
use std::sync::Arc;
use super::citing::fixed_levels;
use super::INSTANCE;
use super::name;
use super::PROVERS;
use super::Replay;
}
}
}
}
}
}
}
