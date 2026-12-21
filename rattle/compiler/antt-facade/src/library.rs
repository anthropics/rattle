





































                Err(Refusal::new(Span::default(), message))
                files.first().unwrap_or(&EMPTY),
                format!("{}{suffix}", self.name),
                let message = format!("`{name}` isn't a generated module");
                None => Err("there is no such module".to_string()),
                Ok(PluginModule::new(None, Vec::new(), ""))
                Some((built, identity)) => Ok(PluginModule::new(Some(built), Vec::new(), identity)),
            (
            (None, _) => {
            (None, Source::Pieces(_)) => Ok(()),
            (Some(module), _) => replay(module, &self.roots, filling, names),
            (Source::Files(files), Some(suffix)) if files.0.contains_key(suffix) => {
            )
            .entry(suffix.to_string())
            .or_default()
            .push(File { text, location_id });
            _ => match self.header(name).zip(self.identity(name)) {
            _ => self.generated_module(name)?.identity(&self.sum_of_roots),
            _ => Some(self.generated_module(name)?.header(Vec::new())),
            identities: Mutex::default(),
            name: name.to_string(),
            return None;
            return Some(identity.clone());
            roots: Arc::default(),
            sees: BTreeSet::new(),
            source,
            Source::Files(_) | Source::Interface => BTreeMap::new(),
            Source::Files(_) | Source::Interface => false,
            Source::Files(_) | Source::Interface => None,
            Source::Files(files) => Some(&files.0),
            Source::Module(_) | Source::Pieces(_) | Source::Interface => None,
            Source::Module(it) => it.definitions.is_empty() && !it.has_level,
            Source::Module(module) => (self.name == name).then_some(module),
            Source::Module(module) => BTreeMap::from([(self.name.as_str(), module)]),
            Source::Pieces(it) => it.all.is_empty(),
            Source::Pieces(Pieces { all, .. }) => all.get(name),
            Source::Pieces(Pieces { all, .. }) => all.iter().map(|(name, it)| (&**name, it)).collect(),
            Source::Pieces(pieces) if name == self.name => pieces.identity(name, &self.sum_of_roots),
            Source::Pieces(pieces) if name == self.name => Some(pieces.header(name)),
            sum_of_roots: Sum::default(),
            }
            }
            },
        !matches!(self.source, Source::Files(_)) && self.generated().into_values().all(has_none)
        !matches!(self.source, Source::Interface)
        &self,
        &self.name
        (library.roots, library.sum_of_roots) = (self.roots.clone(), self.sum_of_roots);
        Err(no_syntax(bracket))
        Err(no_syntax(bracket))
        Files(BTreeMap::from([(String::new(), Vec::new())]))
        files.map(|(suffix, files)| {
        filling: Filling<'_, 't>,
        HOST.to_string()
        if let Some(identity) = known().get(name) {
        imports.chain(uses).filter_map(first).collect()
        known().insert(name.to_string(), identity.clone());
        let children = Child::among(pieces.map(String::as_str), name).into_iter();
        let files = files.into_iter().flatten();
        let files = match &self.source {
        let first = |path: String| path.split('.').next().map(String::from);
        let has_none = |it: &Module| it.snippets().is_empty();
        let headers = Vec::from_iter(names.filter_map(|it| self.header(it)));
        let homes = BTreeSet::from_iter(homes.filter(|it| is_set_apart(it)));
        let homes = pieces.passed_on.iter().filter_map(|it| it.0.split('.').next());
        let identity = match &self.source {
        let imports = headers.iter().flat_map(|it| &it.imports).map(|it| it.module.to_string());
        let known = || self.identities.lock().unwrap_or_else(PoisonError::into_inner);
        let mut library = Library::new(&name, Source::Interface);
        let names = self.generated().into_keys().chain([self.name.as_str()]);
        let path = path.strip_suffix(".antt").unwrap_or(path);
        let pieces = all.keys().filter(|it| **it != self.name);
        let repeated = self.0.iter().filter(|(_, files)| files.len() > 1);
        let Source::Pieces(Pieces { all, .. }) = &self.source else {
        let suffix = format!(".{}", path.replace('/', "."));
        let suffix = suffix.strip_suffix(".Lib").unwrap_or(&suffix);
        let text = text.to_string();
        let uses = headers.iter().flat_map(|it| &it.uses).map(|it| it.path.to_string());
        library
        Library {
        library.divide(pieces);
        library.sees = self.sees.clone();
        match &self.source {
        match &self.source {
        match &self.source {
        match &self.source {
        match (&self.source, name.strip_prefix(&self.name)) {
        match (self.generated_module(name), &self.source) {
        name: &str,
        names: NameTable<'_, 't>,
        repeated.map(|(suffix, _)| suffix)
        self.0
        self.identities = Mutex::default();
        self.identity(name)
        self.sees.extend(homes.into_iter().map(String::from));
        self.source = Source::Pieces(pieces);
        self.source = source;
        Some(children.map(|it| Child::new(it.name, is_set_apart(&self.name))).collect())
        Some(identity)
        }
        }
        }
        }
        }
        }
        }
        }
        })
        };
        };
        };
    ) -> Result<(), Refusal> {
    /// A library of pieces in the same project.
    /// Adds the file at `path` within the library, like `Lib.antt` or `Lists/Sorted.antt`.
    /// An earlier check made the library, and an interface holds what is needed of it.
    /// antt hasn't asked for the new modules.
    /// By module, those that antt has asked for. The library no longer changes by then.
    /// Of a generated module.
    /// Returns the libraries that its modules import.
    /// Returns the library's files, by module.
    /// Returns the library's modules that have generated definitions, each with antt's name for it.
    /// Returns the modules that have two files, like `A.antt` and `A/Lib.antt`.
    /// Such a library has no text, and no term that a message could show. A layered one's terms are elsewhere.
    /// The identity covers the header too, so antt needn't ask for that while this stays the same.
    /// The libraries that are set apart, and which it may name.
    /// Those of all the project's libraries.
    Files(Files),
    fn at_hand(&self) -> bool {
    fn build(&self, bracket: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn default() -> Files {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, bracket: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn generated_module(&self, name: &str) -> Option<&Module> {
    fn header(&self, name: &str) -> Option<BuiltModule> {
    fn identity(&self, name: &str) -> Option<String> {
    fn mark(&self, name: &str) -> Option<String> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    identities: Mutex<BTreeMap<String, String>>,
    Interface,
    let message = format!("`{}` exports no syntax", bracket.module);
    location_id: NO_LOCATION,
    Module(Module),
    Pieces(Pieces),
    pub fn add(&mut self, path: &str, text: &str, location_id: u32) {
    pub(crate) fn beside(&self, name: String, pieces: Pieces) -> Library {
    pub(crate) fn divide(&mut self, pieces: Pieces) {
    pub(crate) fn duplicates(&self) -> impl Iterator<Item = &String> {
    pub(crate) fn files(&self) -> impl Iterator<Item = (String, &File)> {
    pub(crate) fn generated(&self) -> BTreeMap<&str, &Module> {
    pub(crate) fn has_no_text(&self) -> bool {
    pub(crate) fn imported(&self) -> BTreeSet<String> {
    pub(crate) fn new(name: &str, source: Source) -> Library {
    pub(crate) fn only_passes_on(&self) -> bool {
    pub(crate) fn replace(&mut self, source: Source) {
    pub(crate) location_id: u32,
    pub(crate) name: String,
    pub(crate) roots: Arc<Roots>,
    pub(crate) sees: BTreeSet<String>,
    pub(crate) source: Source,
    pub(crate) sum_of_roots: Sum,
    pub(crate) text: String,
    Refusal::new(bracket.whole, message)
    text: String::new(),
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The libraries that antt gets from memory, each as a plug-in.
/// Stands in for a missing `Lib.antt`.
/// The files of a library, by what follows the library's name in their modules' names.
/// The first names of libraries' paths, each with the names that come second.
fn no_syntax(bracket: &Bracket<'_>) -> Refusal {
impl Default for Files {
impl Files {
impl Library {
impl Plugin for Library {
pub struct Files(BTreeMap<String, Vec<File>>);
pub(crate) enum Source {
pub(crate) struct File {
pub(crate) struct Library {
pub(crate) type Roots = BTreeMap<String, BTreeSet<String>>;
static EMPTY: File = File {
use antt_elab::build::Node;
use antt_elab::fmt::FmtScope;
use antt_elab::names::NameTable;
use antt_elab::plugin::Bracket;
use antt_elab::plugin::BuiltModule;
use antt_elab::plugin::Filling;
use antt_elab::plugin::Plugin;
use antt_elab::plugin::PluginModule;
use antt_elab::plugin::Refusal;
use antt_elab::plugin::Scope;
use antt_elab::session::Child;
use antt_elab::span::Span;
use crate::HOST;
use crate::module::Module;
use crate::module::Sum;
use crate::pieces::layers::is_set_apart;
use crate::pieces::Pieces;
use crate::replay::replay;
use crate::report::NO_LOCATION;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;
}
}
}
}
}
}
}
}
};
