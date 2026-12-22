






































                    continue;
                .collect(),
                .filling
                .iter()
                .map(|row| row.global)
                .named(import, &name)
                apply_to_both(group, plus, number, steps, at)
                group.level_at_least(index as u32, least, at);
                kind: BinderKind::Implicit,
                let given = further.get(*index as usize);
                let given = given.and_then(|index| further.get(index)).cloned();
                let given = given.unwrap_or_else(|| self.signature.level_named(level));
                let given = own.iter().position(|it| it == level);
                let least = self.level(&mut group, least, at)?;
                let plus = self.global(group, &numbers_module(), "◌+◌", at)?;
                let Some(level) = binder.name.strip_suffix("-number") else {
                let steps = group.numeral_of(steps, at);
                LEVEL => levels::Level::logic(),
                name => self.signature.level_named(name),
                name: self.bind_number(*index, spelling, at)?,
                number
                return refuse("a compiler bug left a level without its number");
                return refuse("nothing says how to number the greater of two levels");
                taken.extend(given.map(|it| (spelling.clone(), it.clone())));
                taken.push((binder.name.clone(), given));
                ty: self.global(group, &numbers_module(), "ℕ", at)?,
                };
            && found.is_in_folder
            && self.needs_level(id)
            && self.own_levels(id) == 0
            .above_further
            .iter()
            .map(|(&index, &steps)| (index, steps));
            .map(|row| fixed_levels(&row.passes))
            .unwrap_or_default()
            all,
            binders.push(Bind::Named {
            cited = group.app(cited, Argument::Named(field, number), at);
            fixed: self.exported_at(module, &name(item, at)?),
            floor: own.cited_floors.get(&(module.clone(), item.to_string())),
            for (index, spelling) in &floor.numbers {
            for binder in binders.iter().flatten().filter(|it| !it.instance) {
            greatest = apply_to_both(group, greater, greatest, part, at);
            group.global(id, at)
            group.global_at(id, fixed.at((1, 0), &self.own_level()), at)
            group.global_at(id, self.own_level(), at)
            id,
            if *least != levels::Level::default() {
            is_authors: own.authors.contains(module),
            is_constructor,
            is_imported: self.import_of(module, item).is_some(),
            is_in_folder: own.folders.contains(module),
            joined = group.level_max(joined, above, at);
            let (head, level) = (group.global(id, at), self.level(group, only, at)?);
            let (number, steps) = (group.local(*var, at), u128::from(steps));
            let above = group.level_plus(Level::param(index), steps.into(), at);
            let around = Vec::from_iter([line].into_iter().chain(block));
            let binders = self.filling.implicit_arguments(id).unwrap_or_default();
            let field = self.names.given(&name(spelling, at)?, HOST, at)?;
            let field = self.names.given(&name(spelling, at)?, HOST, at)?;
            let greater = self.global(group, module, item, at)?;
            let levels = Vec::from_iter([*logic].into_iter().chain(own));
            let message = "a compiler bug named a level that this definition doesn't take";
            let message = format!("`{module}` doesn't export `{name}`");
            let named = |name: &String| match name.as_str() {
            let names = self.filling.level_names(id).unwrap_or_default();
            let names = self.filling.level_names(id).unwrap_or_default();
            let number = self.level_number(group, level, at)?;
            let own = &names[names.len() - self.own_levels(id)..];
            let own = names.iter().skip(self.filling.levels_taken(id) as usize);
            let passes = || self.signature.passes_for(&floor.keys);
            let Some((module, item)) = &self.module.greater_number else {
            let Some(var) = self.numbers.get(index) else {
            let variable = self.bind_number(*index, spelling, at)?;
            levels.push(self.names.given(&name(&parameter.name, at)?, HOST, at)?);
            None => self.defined.get(item).cloned().unwrap_or_default(),
            None => {}
            own.map(named).collect()
            parts.push(group.numeral_of(u128::from(level.constant) + 1, at));
            parts.push(if steps == 0 {
            passed.push(Level::param(self.logic()));
            patterns.push(ArgPat::named(field, Pat::var(variable)));
            return Err(Refusal::new(at, message).with(UNDEFINED));
            return Err(Refusal::new(at, message.to_string()));
            return Ok(group.app(head, Argument::Levels(vec![level]), at));
            return Ok(group.constructor_ref(found.all.clone(), at));
            return Ok(group.sibling(sibling, at));
            return Ok(group.sibling(sibling, at));
            return Ok(Level::blank());
            return Ok(self.filling.builder().group(&[], &[]));
            return Ok(self.filling.builder().group(&levels, &around));
            return Passes::default();
            return self.cite(group, &found, written, at);
            return self.pass_numbers(group, head, found, &further, at);
            self.found.insert(ptr::from_ref(node), found.clone());
            self.module.below.get(item)
            self.module.imports.get(module)
            Some(0) => return Ok(group.numeral_of(0, at)),
            Some(_) => return refuse("no type is above the logic's level"),
            Some(import) => self
            Vec::new()
            Vec::new()
            written.clone()
            written.cloned().unwrap_or_else(passes)
            }
            }
            }
            } else {
            });
            });
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        (*module == self.module.path).then_some(*sibling)
        (module, item): (&Path, &str),
        // A later constructor of this module may share an earlier one's name.
        // An item that takes only its line's level may be given another than the logic's.
        all.saturating_sub(self.filling.levels_taken(id) as usize)
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        definition: &Definition,
        definition: &Definition,
        for (index, &steps) in &level.above_further {
        for (index, least) in bounds.chain([&self.signature.least]).enumerate() {
        for (index, spelling) in &definition.numbers {
        for (index, spelling) in &definition.numbers {
        for (index, steps) in further.chain(logic) {
        for (spelling, level) in taken.iter().filter(|(_, level)| !level.is_blank) {
        for parameter in &self.signature.further {
        for part in parts {
        found: &Found<'m>,
        found: &Found<'m>,
        found: &Found<'m>,
        further: &[levels::Level],
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        if !self.module.has_level || self.signature.has_no_level {
        if !self.needs_level(id) && !is_complete {
        if *module == self.module.path {
        if found.is_authors {
        if found.is_constructor {
        if found.is_imported || !found.is_constructor {
        if further.is_empty() {
        if is_authors && self.own_levels(id) == 0 {
        if let Some([only]) = written.map(Vec::as_slice)
        if let Some(found) = self.found.get(&ptr::from_ref(node)).cloned() {
        if let Some(sibling) = self.sibling(module, item) {
        if let Some(sibling) = self.sibling(module, item) {
        if level.above_further.keys().any(|&index| index >= self.logic()) {
        if level.above_further.values().all(|&it| it < level.constant) {
        if level.is_blank {
        item: &str,
        item: &str,
        let (id, all) = self.find(module, item, at)?;
        let (id, fixed) = (found.id, &found.fixed);
        let (id, is_authors) = (found.id, found.is_authors);
        let (id, mut taken) = (found.id, Vec::new());
        let all = self.filling.level_names(id).map_or(0, |names| names.len());
        let applied = group.app(head, Argument::Levels(passed), at);
        let block = block.filter(|_| !self.signature.has_no_instance);
        let block = self.block.as_ref();
        let bounds = self.signature.further.iter().map(|it| &it.least);
        let found = Rc::new(self.look_up(module, item, at)?);
        let found = self.look_up(module, item, at)?;
        let further = level
        let further = self.further_levels(found, written);
        let head = if !fixed.is_empty() && self.filling.levels_taken(id) > 0 {
        let ids: Vec<GlobalId> = match self.import_of(module, item) {
        let is_beside = !found.is_imported && self.signature.further.is_empty();
        let is_complete = self.own_levels(id) == passed.len();
        let is_constructor = matches!(kind, Some(GlobalKind::Con { .. }));
        let kind = self.filling.global(id).map(|it| &it.kind);
        let logic = level.above_logic.map(|steps| (self.logic(), steps));
        let logic = level::LevelParam(self.logic());
        let mut binders = Vec::new();
        let mut greatest = parts.next().expect("a level has a part");
        let mut group = self.filling.builder().group(&levels, block.as_slice());
        let mut joined = Level::num(level.constant);
        let mut levels = Vec::new();
        let mut parts = parts.into_iter();
        let mut parts = Vec::new();
        let mut passed = passed.collect::<Result<Vec<_>, _>>()?;
        let mut patterns = Vec::new();
        let name = name(item, at)?;
        let own = self.module;
        let passed = further.iter().map(|it| self.level(group, it, at));
        let refuse = |message: &str| Err(Refusal::new(at, message.to_string()));
        let rows = self.filling.named(import, item);
        let sibling = self.cycle.get(item)?;
        let Some(&first) = ids.first() else {
        let Some(import) = self.module.imports.get(module) else {
        let var = Var::given(&mut self.names, &name(spelling, at)?, HOST, at)?;
        level: &levels::Level,
        level: &levels::Level,
        levels.extend(own);
        levels.push(self.names.given(&name(LEVEL, at)?, HOST, at)?);
        match level.above_logic {
        module: &Path,
        module: &Path,
        mut cited: Node,
        node: &Term,
        Ok((first, ids))
        Ok(binders)
        Ok(cited)
        Ok(Found {
        Ok(greatest)
        Ok(group)
        Ok(joined)
        Ok(patterns)
        Ok(var)
        own: Option<NameRef<'t>>,
        passed.extend((passed.len()..self.own_levels(id)).map(|_| Level::blank()));
        passes.clone()
        Passes::default()
        Passes::new(vec![Some(level::Level::param(logic, 0))])
        rows.first()
        self.cite(group, &found, None, at)
        self.cite(group, &found, written, at)
        self.generics.clear();
        self.module.has_level && self.filling.levels_taken(item) == 1
        self.numbers.clear();
        self.numbers.insert(index, var);
        self.pass_numbers(group, applied, found, &further, at)
        self.scope.locals.clear();
        self.signature.further.len() as u32
        written: Option<&Vec<levels::Level>>,
        written: Option<&Vec<levels::Level>>,
        written: Option<&Vec<levels::Level>>,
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
        }
        }
        }
        }
        }
        }
        }
        } else if !is_beside && self.needs_level(id) {
        } else if is_authors {
        } else if let Some((logic, line)) = &self.line {
        } else if let Some(floor) = found.floor {
        } else if let Some(floor) = found.floor {
        } else if let Some(written) = written.filter(|_| is_authors || found.is_in_folder) {
        } else {
        } else {
        } else {
        })
        };
        };
        };
        };
    ) -> Result<(GlobalId, Vec<GlobalId>), Refusal> {
    ) -> Result<Group<'t>, Refusal> {
    ) -> Result<Level, Refusal> {
    ) -> Result<Node, Refusal> {
    ) -> Result<Node, Refusal> {
    ) -> Result<Node, Refusal> {
    ) -> Result<Node, Refusal> {
    ) -> Result<Node, Refusal> {
    ) -> Result<Vec<ArgPat<'t>>, Refusal> {
    ) -> Result<Vec<Bind<'t>>, Refusal> {
    ) -> Vec<levels::Level> {
    /// A definition with further levels takes them first, so that the bound on the logic's can name them.
    /// An author's item takes the number of its level `m` if it has an implicit argument `m-number`.
    /// An author's item that isn't given its levels gets those of the same names.
    /// antt's name for the module that has the item, unless it is this one.
    /// Constructors may share a name.
    /// How many levels it takes besides those of its module's line.
    /// picks one by its type.
    /// Returns the first item of this name, and all of them. Constructors may share a name, and antt
    /// See [`Replay::exported_at`].
    /// The `{3}` of an item that its module exports by `pub from M {3} use item`.
    /// The number of the logic's level among the definition's.
    /// The same for a node of this module, whose item is looked up only once.
    all: Vec<GlobalId>,
    fixed: Passes,
    floor: Option<&'m Floor>,
    fn bind_number(&mut self, index: u32, spelling: &str, at: Span) -> Result<Var<'t>, Refusal> {
    fn cite(
    fn further_levels(
    fn look_up(&mut self, module: &Path, item: &str, at: Span) -> Result<Found<'m>, Refusal> {
    fn pass_numbers(
    fn sibling(&self, module: &Path, item: &str) -> Option<NameRef<'t>> {
    group.app(partial, Argument::Explicit(b), at)
    id: GlobalId,
    if passes.is_same() {
    is_authors: bool,
    is_constructor: bool,
    is_imported: bool,
    is_in_folder: bool,
    let partial = group.app(function, Argument::Explicit(a), at);
    pub(super) fn bind_numbers(
    pub(super) fn exported_at(&mut self, module: &Path, item: &Name) -> Passes {
    pub(super) fn find(
    pub(super) fn global(
    pub(super) fn global_at(
    pub(super) fn import_of(&self, module: &Path, item: &str) -> Option<&'m String> {
    pub(super) fn level(
    pub(super) fn level_number(
    pub(super) fn logic(&self) -> u32 {
    pub(super) fn needs_level(&self, item: GlobalId) -> bool {
    pub(super) fn new_group(
    pub(super) fn number_patterns(
    pub(super) fn own_level(&self) -> Passes {
    pub(super) fn own_levels(&self, id: GlobalId) -> usize {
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
    } else {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A definition's levels, and the items that it cites at them.
/// A module that passes an item on with its level parameter fixes none.
/// What a cited name stands for, wherever in the module it is.
fn apply_to_both(group: &mut Group<'_>, function: Node, a: Node, b: Node, at: Span) -> Node {
impl<'m, 't> Replay<'m, '_, '_, 't> {
pub(super) fn fixed_levels(passes: &Passes) -> Passes {
pub(super) struct Found<'m> {
use antt_elab::ast::BinderKind;
use antt_elab::ast::GlobalId;
use antt_elab::ast::Passes;
use antt_elab::build::ArgPat;
use antt_elab::build::Argument;
use antt_elab::build::Bind;
use antt_elab::build::Group;
use antt_elab::build::Level;
use antt_elab::build::Node;
use antt_elab::build::Pat;
use antt_elab::build::Var;
use antt_elab::names::Name;
use antt_elab::names::NameRef;
use antt_elab::plugin::Refusal;
use antt_elab::scope::GlobalKind;
use antt_elab::span::Span;
use antt_terms::level;
use crate::floors::Floor;
use crate::HOST;
use crate::levels;
use crate::module::Definition;
use crate::module::numbers_module;
use crate::project::Path;
use crate::report::UNDEFINED;
use crate::term::Term;
use std::ptr;
use std::rc::Rc;
use super::LEVEL;
use super::name;
use super::Replay;
}
}
}
}
