// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition's levels, and the items that it cites at them.

use std::ptr;
use std::rc::Rc;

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

use super::LEVEL;
use super::Replay;
use super::name;
use crate::HOST;
use crate::floors::Floor;
use crate::levels;
use crate::module::Definition;
use crate::module::numbers_module;
use crate::project::Path;
use crate::report::UNDEFINED;
use crate::term::Term;

/// What a cited name stands for, wherever in the module it is.
pub(super) struct Found<'m> {
    id: GlobalId,
    /// Constructors may share a name.
    all: Vec<GlobalId>,
    is_constructor: bool,
    is_imported: bool,
    is_in_folder: bool,
    is_authors: bool,
    /// See [`Replay::exported_at`].
    fixed: Passes,
    floor: Option<&'m Floor>,
}

impl<'m, 't> Replay<'m, '_, '_, 't> {
    /// A definition with further levels takes them first, so that the bound on the logic's can name them.
    pub(super) fn new_group(
        &mut self,
        own: Option<NameRef<'t>>,
        at: Span,
    ) -> Result<Group<'t>, Refusal> {
        self.scope.locals.clear();
        self.generics.clear();
        self.numbers.clear();
        let block = self.block.as_ref();
        let block = block.filter(|_| !self.signature.has_no_instance);
        if !self.module.has_level || self.signature.has_no_level {
            return Ok(self.filling.builder().group(&[], &[]));
        } else if let Some((logic, line)) = &self.line {
            let levels = Vec::from_iter([*logic].into_iter().chain(own));
            let around = Vec::from_iter([line].into_iter().chain(block));
            return Ok(self.filling.builder().group(&levels, &around));
        }

        let mut levels = Vec::new();
        for parameter in &self.signature.further {
            levels.push(self.names.given(&name(&parameter.name, at)?, HOST, at)?);
        }
        levels.push(self.names.given(&name(LEVEL, at)?, HOST, at)?);
        levels.extend(own);

        let mut group = self.filling.builder().group(&levels, block.as_slice());
        let bounds = self.signature.further.iter().map(|it| &it.least);
        for (index, least) in bounds.chain([&self.signature.least]).enumerate() {
            if *least != levels::Level::default() {
                let least = self.level(&mut group, least, at)?;
                group.level_at_least(index as u32, least, at);
            }
        }
        Ok(group)
    }

    /// The number of the logic's level among the definition's.
    pub(super) fn logic(&self) -> u32 {
        self.signature.further.len() as u32
    }

    pub(super) fn level(
        &self,
        group: &mut Group<'t>,
        level: &levels::Level,
        at: Span,
    ) -> Result<Level, Refusal> {
        if level.is_blank {
            return Ok(Level::blank());
        }
        if level.above_further.keys().any(|&index| index >= self.logic()) {
            let message = "a compiler bug named a level that this definition doesn't take";
            return Err(Refusal::new(at, message.to_string()));
        }

        let logic = level.above_logic.map(|steps| (self.logic(), steps));
        let further = level
            .above_further
            .iter()
            .map(|(&index, &steps)| (index, steps));

        let mut joined = Level::num(level.constant);
        for (index, steps) in further.chain(logic) {
            let above = group.level_plus(Level::param(index), steps.into(), at);
            joined = group.level_max(joined, above, at);
        }
        Ok(joined)
    }

    pub(super) fn own_level(&self) -> Passes {
        let logic = level::LevelParam(self.logic());
        Passes::new(vec![Some(level::Level::param(logic, 0))])
    }

    pub(super) fn needs_level(&self, item: GlobalId) -> bool {
        self.module.has_level && self.filling.levels_taken(item) == 1
    }

    pub(super) fn bind_numbers(
        &mut self,
        group: &mut Group<'t>,
        definition: &Definition,
        at: Span,
    ) -> Result<Vec<Bind<'t>>, Refusal> {
        let mut binders = Vec::new();
        for (index, spelling) in &definition.numbers {
            binders.push(Bind::Named {
                ty: self.global(group, &numbers_module(), "ℕ", at)?,
                name: self.bind_number(*index, spelling, at)?,
                kind: BinderKind::Implicit,
            });
        }
        Ok(binders)
    }

    pub(super) fn number_patterns(
        &mut self,
        definition: &Definition,
        at: Span,
    ) -> Result<Vec<ArgPat<'t>>, Refusal> {
        let mut patterns = Vec::new();
        for (index, spelling) in &definition.numbers {
            let field = self.names.given(&name(spelling, at)?, HOST, at)?;
            let variable = self.bind_number(*index, spelling, at)?;
            patterns.push(ArgPat::named(field, Pat::var(variable)));
        }
        Ok(patterns)
    }

    fn bind_number(&mut self, index: u32, spelling: &str, at: Span) -> Result<Var<'t>, Refusal> {
        let var = Var::given(&mut self.names, &name(spelling, at)?, HOST, at)?;
        self.numbers.insert(index, var);
        Ok(var)
    }

    pub(super) fn level_number(
        &mut self,
        group: &mut Group<'t>,
        level: &levels::Level,
        at: Span,
    ) -> Result<Node, Refusal> {
        let refuse = |message: &str| Err(Refusal::new(at, message.to_string()));
        match level.above_logic {
            Some(0) => return Ok(group.numeral_of(0, at)),
            Some(_) => return refuse("no type is above the logic's level"),
            None => {}
        }

        let mut parts = Vec::new();
        for (index, &steps) in &level.above_further {
            let Some(var) = self.numbers.get(index) else {
                return refuse("a compiler bug left a level without its number");
            };
            let (number, steps) = (group.local(*var, at), u128::from(steps));
            parts.push(if steps == 0 {
                number
            } else {
                let plus = self.global(group, &numbers_module(), "◌+◌", at)?;
                let steps = group.numeral_of(steps, at);
                apply_to_both(group, plus, number, steps, at)
            });
        }
        if level.above_further.values().all(|&it| it < level.constant) {
            parts.push(group.numeral_of(u128::from(level.constant) + 1, at));
        }

        let mut parts = parts.into_iter();
        let mut greatest = parts.next().expect("a level has a part");
        for part in parts {
            let Some((module, item)) = &self.module.greater_number else {
                return refuse("nothing says how to number the greater of two levels");
            };
            let greater = self.global(group, module, item, at)?;
            greatest = apply_to_both(group, greater, greatest, part, at);
        }
        Ok(greatest)
    }

    pub(super) fn global(
        &mut self,
        group: &mut Group<'t>,
        module: &Path,
        item: &str,
        at: Span,
    ) -> Result<Node, Refusal> {
        if let Some(sibling) = self.sibling(module, item) {
            return Ok(group.sibling(sibling, at));
        }
        let found = self.look_up(module, item, at)?;
        self.cite(group, &found, None, at)
    }
