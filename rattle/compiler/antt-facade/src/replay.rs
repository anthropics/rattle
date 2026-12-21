// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Replays a generated module into antt's builder.

mod citing;
mod importing;
mod terms;

use std::collections::BTreeMap;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::LazyLock;

use antt_elab::ast::BinderKind;
use antt_elab::ast::GlobalId;
use antt_elab::ast::Passes;
use antt_elab::build::ArgPat;
use antt_elab::build::Bind;
use antt_elab::build::Group;
use antt_elab::build::Level;
use antt_elab::build::Lhs;
use antt_elab::build::Node;
use antt_elab::build::Pat;
use antt_elab::build::PatHead;
use antt_elab::build::Var;
use antt_elab::build::mutual;
use antt_elab::names::Name;
use antt_elab::names::NameRef;
use antt_elab::names::NameTable;
use antt_elab::plugin::Filling;
use antt_elab::plugin::Refusal;
use antt_elab::session::entry::Built;
use antt_elab::session::entry::Declared;
use antt_elab::session::entry::DeclaredKind;
use antt_elab::session::entry::GuestBrings;
use antt_elab::session::entry::GuestScope;
use antt_elab::session::entry::GuestUse;
use antt_elab::span::Handle;
use antt_elab::span::Span;
use antt_terms::store::FixedState;

use self::citing::Found;
use self::citing::fixed_levels;
use crate::HOST;
use crate::levels::Signature;
use crate::library::Roots;
use crate::module::Definition;
use crate::module::Module;
use crate::packed::Subterm;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::term::Snippet;
use crate::term::Term;

/// What messages call a module's level parameter.
const LEVEL: &str = "𝓁";

/// What messages call a module's instance.
const INSTANCE: &str = "this_target";

/// What messages call a variable that is bound by `_`.
const UNNAMED: &str = "unnamed-variable";

/// The tactics that a snippet can call.
const PROVERS: [&str; 2] = ["cc", "omega"];

static NO_LEVELS: LazyLock<Signature> = LazyLock::new(Signature::default);

pub(crate) fn replay<'t>(
    module: &Module,
    roots: &Roots,
    filling: Filling<'_, 't>,
    names: NameTable<'_, 't>,
) -> Result<(), Refusal> {
    let mut replay = Replay {
        module,
        roots,
        snippets: module.snippets(),
        filling,
        names,
        scope: GuestScope {
            tactics_refused: choosing_tactics(),
            ..GuestScope::default()
        },
        generics: Vec::new(),
        large_uses: Vec::new(),
        defined: BTreeMap::new(),
        found: HashMap::default(),
        cycle: BTreeMap::new(),
        line: None,
        block: None,
        signature: &NO_LEVELS,
        numbers: BTreeMap::new(),
    };

    if module.has_level && !module.has_no_line {
        replay.take_level()?;
    }
    if let Some((from, item)) = &module.instance {
        replay.take_instance(from, item)?;
    }
    for opened in &module.opened {
        replay.open(opened)?;
    }
    for named in &module.used {
        replay.use_module(named)?;
    }

    // antt can't go back under the module's line or into its block, and what is outside cites nothing inside.
    let mut cycles = module.groups(1);
    cycles.sort_by_key(|cycle| {
        let first = cycle.first().map(|it| &it.signature);
        first.map(|it| (!it.has_no_level, !it.has_no_instance))
    });
    for cycle in cycles {
        replay.submit(&cycle)?;
    }
    Ok(())
}

/// A definition's name and its constructors', each with its spelling.
struct Declaring<'m, 't> {
    own: (&'m str, Declared<'t>),
    constructors: Vec<(&'m str, Declared<'t>)>,
}

impl<'m, 't> Declaring<'m, 't> {
    fn name(&self) -> NameRef<'t> {
        self.own.1.name
    }

    fn all(&self) -> impl Iterator<Item = &(&'m str, Declared<'t>)> {
        [&self.own].into_iter().chain(&self.constructors)
    }
}

struct Replay<'m, 'e, 's, 't> {
    module: &'m Module,
    roots: &'m Roots,
    snippets: Vec<&'m Snippet>,
    filling: Filling<'e, 't>,
    names: NameTable<'s, 't>,
    /// The opened modules' names and the enclosing binders.
    scope: GuestScope<'t>,
    /// The group's variables that are generics, each with its identity.
    generics: Vec<(Var<'t>, String)>,
    /// The generated modules among those in scope, but for the small ones.
    large_uses: Vec<GuestUse>,
    /// This module's items so far. Constructors may share a name.
    defined: BTreeMap<&'m str, Vec<GlobalId>>,
    /// What the module's nodes cite, by their addresses.
    found: HashMap<*const Term, Rc<Found<'m>>, FixedState>,
    /// The definitions that are being built.
    cycle: BTreeMap<&'m str, NameRef<'t>>,
    /// The module's level, and its `mod NAME {𝓁} where` header.
    line: Option<(NameRef<'t>, antt_elab::build::Module<'t>)>,
    /// The `mod _ ⦃..⦄` block that binds the module's instance.
    block: Option<antt_elab::build::Module<'t>>,
    /// Of the definition that is being built.
    signature: &'m Signature,
    /// The variables for its levels' numbers, which no index counts.
    numbers: BTreeMap<u32, Var<'t>>,
}

impl<'m, 't> Replay<'m, '_, '_, 't> {
    /// antt's name for another module.
    fn import(&mut self, module: &Path) -> Result<&'m str, Refusal> {
        let at = self.names.place(Handle(NO_LOCATION));
        let found = self.module.imports.get(module).map(String::as_str);
        found.ok_or_else(|| Refusal::new(at, format!("`{module}` can't import itself")))
    }

    fn open(&mut self, module: &Path) -> Result<(), Refusal> {
        let import = self.import(module)?;
        let Some(Ok(exports)) = self.filling.import(import).cloned() else {
            let at = self.names.place(Handle(NO_LOCATION));
            return Err(Refusal::new(at, format!("can't import `{module}`")));
        };

        for mut item in exports.names.iter().cloned() {
            item.passes = fixed_levels(&item.passes).at((1, 0), &Passes::default());
            self.scope.globals.push(item);
        }
        Ok(())
    }

    fn use_module(&mut self, module: &Path) -> Result<(), Refusal> {
        let at = self.names.place(Handle(NO_LOCATION));
        let path = module
            .names()
            .iter()
            .map(|part| name(part, at))
            .collect::<Result<_, _>>()?;

        let brings = GuestBrings::Module { rename: None };
        let line = GuestUse::new(path, false, brings);

        self.import(module)?;
        if self.module.is_generated(module) && !self.module.small.contains(module) {
            self.large_uses.push(line.clone());
        }
        self.scope.uses.push(line);
        Ok(())
    }

    fn submit(&mut self, cycle: &[&'m Definition]) -> Result<(), Refusal> {
        let mut declared = Vec::new();
        for definition in cycle {
            declared.push(self.declare(definition)?);
        }
        self.cycle = declared
            .iter()
            .map(|names| (names.own.0, names.name()))
            .collect();

        let minted = match self.block(cycle, &declared) {
            Ok(built) => self.filling.submit_ahead(&self.names, &built).minted,
            Err(refusal) => {
                let names = declared.iter().flat_map(Declaring::all);
                let names = Vec::from_iter(names.map(|(_, it)| it.clone()));
                self.filling
                    .submit_refused(&self.names, &names, refusal.into())
                    .minted
            }
        };

        for (spelling, it) in declared.iter().flat_map(Declaring::all) {
            let ids = minted
                .iter()
                .filter(|(name, _)| *name == it.name)
                .map(|(_, id)| id);
            self.defined.entry(spelling).or_default().extend(ids);
        }
        Ok(())
    }

    fn declare(&mut self, definition: &'m Definition) -> Result<Declaring<'m, 't>, Refusal> {
        let at = self.names.place(Handle(definition.location_id));
        let kind = match definition.body.after_lambdas() {
            Some(Term::Data(_)) => DeclaredKind::Sort,
            Some(Term::Declared(_)) => DeclaredKind::Record,
            _ => DeclaredKind::Def,
        };

        let mut declare = |spelling: &'m String, kind| -> Result<_, Refusal> {
            let declared = Declared {
                name: self.names.given(&name(spelling, at)?, HOST, at)?,
                kind,
                private: false,
