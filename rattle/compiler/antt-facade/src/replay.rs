



















































                    .minted
                    .submit_refused(&self.names, &names, refusal.into())
                    let numbers = self.number_patterns(definition, at)?;
                    self.clause(&mut group, numbers, &binders, module, case, at)?;
                .collect::<Result<_, _>>()?,
                .constructors()
                .filter(|(name, _)| *name == it.name)
                .iter()
                .map(|(_, id)| id);
                .map(|name| declare(name, DeclaredKind::Con))
                fixity: None,
                for case in body.fields(cases) {
                group.clause(Lhs::Alias, body, Vec::new(), at);
                group.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
                group.constructor_decl(&[constructor.name], ty);
                kind,
                kind: BinderKind::Explicit,
                kind: BinderKind::Instance,
                let (pats, head_parts) = (self.number_patterns(definition, at)?, vec![at]);
                let body = self.term(&mut group, whole_body, at)?;
                let body = self.term(&mut group, whole_body, at)?;
                let message = format!("a declaration's type lacks `{binder}`");
                let names = declared.iter().flat_map(Declaring::all);
                let names = Vec::from_iter(names.map(|(_, it)| it.clone()));
                let ty = self.term(&mut group, ty, at)?;
                name: self.bind(&format!("instance-{}", parameters.len()), at)?,
                name: self.bind(binder, at)?,
                name: self.names.given(&name(spelling, at)?, HOST, at)?,
                private: false,
                return Err(Refusal::new(at, message));
                self.field(&mut group, field, ty, at)?;
                self.filling
                self.parameters(&mut group, definition, written_type, &binders, at)?;
                self.parameters(&mut group, definition, written_type, &binders, at)?;
                Some(self.names.given(&name("κ", at)?, HOST, at)?)
                ty: self.term(group, ty.first_child(), at)?,
                ty: self.term(group, ty.first_child(), at)?,
                }
            && binder.is_empty()
            (Term::UniverseAboveBothLevels, _) | (_, Term::OwnUniverse) => {
            ..GuestScope::default()
            .collect();
            .collect::<Result<_, _>>()?;
            .iter()
            .iter()
            .map(|names| (names.own.0, names.name()))
            .map(|part| name(part, at))
            .names()
            // antt finds a recursion's measure only in a clause's patterns.
            _ => (ty, false),
            _ => DeclaredKind::Def,
            _ => None,
            _ => {
            _ if !definition.numbers.is_empty() => {
            constructors: definition
            declared.push(self.declare(definition)?);
            Err(members) => Ok(mutual(&[], members, false)?),
            Err(refusal) => {
            for ((_, ty), (_, constructor)) in body.fields(constructors).zip(&names.constructors) {
            for (field, ty) in body.fields(fields) {
            group.last_field_is_opened(true);
            group.no_unfolding_help();
            group.set_abstract();
            group.unfold(id, at);
            header.level_at_least(0, Level::num(self.module.floor), at);
            if !matches!(ty.node(), Term::Pi(name, ..) if name == binder) {
            item.passes = fixed_levels(&item.passes).at((1, 0), &Passes::default());
            kind: BinderKind::Instance,
            let (id, _) = self.find(module, item, at)?;
            let (parameters, sort) =
            let (parameters, sort) =
            let at = self.names.place(Handle(NO_LOCATION));
            let declared = Declared {
            let ids = minted
            members.push(self.definition(definition, names)?);
            name: Var::given(&mut self.names, &name(INSTANCE, at)?, HOST, at)?,
            Ok((spelling.as_str(), declared))
            Ok([only]) => Ok(only),
            Ok(built) => self.filling.submit_ahead(&self.names, &built).minted,
            own: declare(&definition.name, kind)?,
            parameters.push(Bind::Named {
            parameters.push(Bind::Named {
            return Err(Refusal::new(at, format!("can't import `{module}`")));
            return Ok(group.data(names.name(), parameters, sort)?);
            return Ok(group.record(names.name(), parameters, sort)?);
            self.defined.entry(spelling).or_default().extend(ids);
            self.generics.push((var, identity.to_string()));
            self.large_uses.push(line.clone());
            self.scope.globals.push(item);
            self.scope.locals.pop();
            Some(Term::Data(_)) => DeclaredKind::Sort,
            Some(Term::Declared(_)) => DeclaredKind::Record,
            tactics_refused: choosing_tactics(),
            Term::Cases(module, cases) if cited.any(|it| self.cycle.contains_key(&**it)) => {
            Term::Opened(_) => (ty.first_child(), true),
            ty = group.pi(numbers, ty, at);
            ty = ty.second_child();
            ty = ty.second_child();
            ty: header.global(class, at),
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (constructor, term): (&str, Subterm<'_>),
        .collect()
        .filter(|(name, _)| !forms.contains(name) && !PROVERS.contains(name))
        .filter_map(|(name, _)| Name::atom(name).ok())
        // antt refuses this in a `mutual` block.
        [&self.own].into_iter().chain(&self.constructors)
        at: Span,
        at: Span,
        at: Span,
        binders.iter().map(each).collect()
        binders: &[&str],
        block: None,
        cycle: &[&'m Definition],
        cycle: BTreeMap::new(),
        declared: &[Declaring<'m, 't>],
        defined: BTreeMap::new(),
        definition: &'m Definition,
        definition: &Definition,
        field: &str,
        filling,
        first.map(|it| (!it.has_no_level, !it.has_no_instance))
        for (definition, names) in cycle.iter().zip(declared) {
        for (module, item) in &self.module.unfolded {
        for (spelling, it) in declared.iter().flat_map(Declaring::all) {
        for binder in binders {
        for definition in cycle {
        for mut item in exports.names.iter().cloned() {
        found.ok_or_else(|| Refusal::new(at, format!("`{module}` can't import itself")))
        found: HashMap::default(),
        generics: Vec::new(),
        group.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
        group.field_decl(self.bind(field, at)?, ty, None);
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        group: &mut Group<'t>,
        if !identity.is_empty() {
        if !numbers.is_empty() {
        if definition.opaque {
        if is_opened {
        if let Term::Data(constructors) = body.node() {
        if let Term::Declared(fields) = body.node() {
        if self.cycle.len() == 1 {
        if self.module.floor > 0 {
        if self.module.is_generated(module) && !self.module.small.contains(module) {
        large_uses: Vec::new(),
        let (binder, identity) = binder.split_once('.').unwrap_or((binder, ""));
        let (binders, body) = whole_body.without_lambdas();
        let (body, head_parts) = (self.term(group, body, at)?, vec![at]);
        let (class, _) = self.find(module, item, at)?;
        let (outer, (binders, body)) = (self.scope.locals.len(), term.without_lambdas());
        let (ty, body) = (definition.ty.tree(), definition.body.tree());
        let (ty, is_opened) = match ty.node() {
        let (written_type, whole_body) = (ty.root(), body.root());
        let at = self.names.place(Handle(definition.location_id));
        let at = self.names.place(Handle(definition.location_id));
        let at = self.names.place(Handle(NO_LOCATION));
        let at = self.names.place(Handle(NO_LOCATION));
        let at = self.names.place(Handle(NO_LOCATION));
        let at = self.names.place(Handle(NO_LOCATION));
        let brings = GuestBrings::Module { rename: None };
        let con = PatHead::Con(self.find(module, constructor, at)?.1);
        let each = |binder: &&str| Ok(ArgPat::explicit(Pat::var(self.bind(binder, at)?)));
        let fields = self.patterns(&binders, at)?;
        let first = cycle.first().map(|it| &it.signature);
        let found = self.module.imports.get(module).map(String::as_str);
        let import = self.import(module)?;
        let kind = match definition.body.after_lambdas() {
        let level = self.names.given(&spelling, HOST, at)?;
        let line = GuestUse::new(path, false, brings);
        let line = header.module_header(Vec::new(), at)?;
        let minted = match self.block(cycle, &declared) {
        let mut cited = definition.cited_in(&self.module.path);
        let mut declare = |spelling: &'m String, kind| -> Result<_, Refusal> {
        let mut declared = Vec::new();
        let mut group = self.new_group(own, at)?;
        let mut header = self.filling.builder().module_group(&[]);
        let mut header = self.filling.builder().module_line(&[level]);
        let mut members = Vec::new();
        let mut parameters = self.bind_numbers(group, definition, at)?;
        let mut ty = self.term(&mut group, written_type, at)?;
        let name = name(spelling, at)?;
        let numbers = self.bind_numbers(&mut group, definition, at)?;
        let own = match (written_type.codomain().node(), body.codomain().node()) {
        let parameter = Bind::Named {
        let path = module
        let Some(Ok(exports)) = self.filling.import(import).cloned() else {
        let spelling = if binder == "_" { UNNAMED } else { binder };
        let spelling = name(LEVEL, at)?;
        let ty = self.term(group, ty, at)?;
        let var = Var::given(&mut self.names, &name, HOST, at)?;
        line: None,
        match <[_; 1]>::try_from(members) {
        match body.node() {
        module,
        module: &Path,
        mut pats: Vec<ArgPat<'t>>,
        mut ty: Subterm<'_>,
        names,
        names: &Declaring<'m, 't>,
        numbers: BTreeMap::new(),
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((parameters, self.term(group, ty, at)?))
        Ok(Declaring {
        Ok(group.function(names.name(), ty)?)
        Ok(var)
        parameters: &[&str],
        pats.extend(self.patterns(parameters, at)?);
        pats.push(ArgPat::explicit(group.pat_con(con, fields, at)));
        replay.open(opened)?;
        replay.submit(&cycle)?;
        replay.take_instance(from, item)?;
        replay.take_level()?;
        replay.use_module(named)?;
        roots,
        scope: GuestScope {
        self.block = Some(header.module_header(vec![parameter], at)?);
        self.cycle = declared
        self.import(module)?;
        self.line = Some((level, line));
        self.own.1.name
        self.scope.locals.push((name, var));
        self.scope.locals.truncate(outer);
        self.scope.uses.push(line);
        self.signature = &definition.signature;
        signature: &NO_LEVELS,
        snippets: module.snippets(),
        ty: Subterm<'_>,
        while let Term::InstancePi(binder, ..) = ty.node()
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
        })
        },
        };
        };
        };
        };
        };
        };
        };
    ) -> Result<(), Refusal> {
    ) -> Result<(), Refusal> {
    ) -> Result<(Vec<Bind<'t>>, Node), Refusal> {
    ) -> Result<Built<'t>, Refusal> {
    ) -> Result<Built<'t>, Refusal> {
    // antt can't go back under the module's line or into its block, and what is outside cites nothing inside.
    /// Adds a field to a declared record, and leaves it in scope.
    /// antt's name for another module.
    /// Of the definition that is being built.
    /// Puts a new variable in scope. A generic's identity follows its name after a dot, which no name has.
    /// Starts the module with `mod NAME {𝓁} where`.
    /// Takes a Π off a declaration's type for each of its λs, and leaves their variables in scope.
    /// The `mod _ ⦃..⦄` block that binds the module's instance.
    /// The definitions that are being built.
    /// The generated modules among those in scope, but for the small ones.
    /// The group's variables that are generics, each with its identity.
    /// The module's level, and its `mod NAME {𝓁} where` header.
    /// The opened modules' names and the enclosing binders.
    /// The variables for its levels' numbers, which no index counts.
    /// This module's items so far. Constructors may share a name.
    /// Unnamed instances may come before those.
    /// What the module's nodes cite, by their addresses.
    antt_elab::session::prim_tactics()
    block: Option<antt_elab::build::Module<'t>>,
    constructors: Vec<(&'m str, Declared<'t>)>,
    cycle: BTreeMap<&'m str, NameRef<'t>>,
    cycles.sort_by_key(|cycle| {
    defined: BTreeMap<&'m str, Vec<GlobalId>>,
    filling: Filling<'_, 't>,
    filling: Filling<'e, 't>,
    fn all(&self) -> impl Iterator<Item = &(&'m str, Declared<'t>)> {
    fn bind(&mut self, binder: &str, at: Span) -> Result<Var<'t>, Refusal> {
    fn block(
    fn clause(
    fn declare(&mut self, definition: &'m Definition) -> Result<Declaring<'m, 't>, Refusal> {
    fn definition(
    fn field(
    fn import(&mut self, module: &Path) -> Result<&'m str, Refusal> {
    fn name(&self) -> NameRef<'t> {
    fn open(&mut self, module: &Path) -> Result<(), Refusal> {
    fn parameters(
    fn patterns(&mut self, binders: &[&str], at: Span) -> Result<Vec<ArgPat<'t>>, Refusal> {
    fn submit(&mut self, cycle: &[&'m Definition]) -> Result<(), Refusal> {
    fn take_instance(&mut self, module: &Path, item: &str) -> Result<(), Refusal> {
    fn take_level(&mut self) -> Result<(), Refusal> {
    fn use_module(&mut self, module: &Path) -> Result<(), Refusal> {
    for cycle in cycles {
    for named in &module.used {
    for opened in &module.opened {
    found: HashMap<*const Term, Rc<Found<'m>>, FixedState>,
    generics: Vec<(Var<'t>, String)>,
    if let Some((from, item)) = &module.instance {
    if module.has_level && !module.has_no_line {
    large_uses: Vec<GuestUse>,
    let forms = ["cap", "first_of", "V", "vin", "vproj", "in_s", "out_s"];
    let mut cycles = module.groups(1);
    let mut replay = Replay {
    line: Option<(NameRef<'t>, antt_elab::build::Module<'t>)>,
    module: &'m Module,
    module: &Module,
    Name::of_canonical(spelling).map_err(|error| error.at(at).into())
    names: NameTable<'_, 't>,
    names: NameTable<'s, 't>,
    numbers: BTreeMap<u32, Var<'t>>,
    Ok(())
    own: (&'m str, Declared<'t>),
    roots: &'m Roots,
    roots: &Roots,
    scope: GuestScope<'t>,
    signature: &'m Signature,
    snippets: Vec<&'m Snippet>,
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
    });
    };
) -> Result<(), Refusal> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Replays a generated module into antt's builder.
/// A definition's name and its constructors', each with its spelling.
/// A snippet can't call these by any name or path, since `search i` would pass for a call and mean
/// The tactics that a snippet can call.
/// What messages call a module's instance.
/// What messages call a module's level parameter.
/// What messages call a variable that is bound by `_`.
/// whatever it found. A tactic that antt gains is among them until it is listed here.
const INSTANCE: &str = "this_target";
const LEVEL: &str = "𝓁";
const PROVERS: [&str; 2] = ["cc", "omega"];
const UNNAMED: &str = "unnamed-variable";
fn choosing_tactics() -> Vec<Name> {
fn name(spelling: &str, at: Span) -> Result<Name, Refusal> {
impl<'m, 't> Declaring<'m, 't> {
impl<'m, 't> Replay<'m, '_, '_, 't> {
mod citing;
mod importing;
mod terms;
pub(crate) fn replay<'t>(
static NO_LEVELS: LazyLock<Signature> = LazyLock::new(Signature::default);
struct Declaring<'m, 't> {
struct Replay<'m, 'e, 's, 't> {
use antt_elab::ast::BinderKind;
use antt_elab::ast::GlobalId;
use antt_elab::ast::Passes;
use antt_elab::build::ArgPat;
use antt_elab::build::Bind;
use antt_elab::build::Group;
use antt_elab::build::Level;
use antt_elab::build::Lhs;
use antt_elab::build::mutual;
use antt_elab::build::Node;
use antt_elab::build::Pat;
use antt_elab::build::PatHead;
use antt_elab::build::Var;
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
use self::citing::fixed_levels;
use self::citing::Found;
use std::collections::BTreeMap;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::LazyLock;
}
}
}
}
}
}
}
