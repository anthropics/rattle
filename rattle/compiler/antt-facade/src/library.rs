// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The libraries that antt gets from memory, each as a plug-in.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::PoisonError;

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
use crate::pieces::Pieces;
use crate::pieces::layers::is_set_apart;
use crate::replay::replay;
use crate::report::NO_LOCATION;

/// The first names of libraries' paths, each with the names that come second.
pub(crate) type Roots = BTreeMap<String, BTreeSet<String>>;

pub(crate) struct Library {
    pub(crate) name: String,
    pub(crate) source: Source,
    /// Those of all the project's libraries.
    pub(crate) roots: Arc<Roots>,
    pub(crate) sum_of_roots: Sum,
    /// The libraries that are set apart, and which it may name.
    pub(crate) sees: BTreeSet<String>,
    /// By module, those that antt has asked for. The library no longer changes by then.
    identities: Mutex<BTreeMap<String, String>>,
}

pub(crate) enum Source {
    Files(Files),
    Module(Module),
    Pieces(Pieces),
    /// An earlier check made the library, and an interface holds what is needed of it.
    Interface,
}

impl Library {
    pub(crate) fn new(name: &str, source: Source) -> Library {
        Library {
            name: name.to_string(),
            source,
            roots: Arc::default(),
            sum_of_roots: Sum::default(),
            sees: BTreeSet::new(),
            identities: Mutex::default(),
        }
    }

    /// A library of pieces in the same project.
    pub(crate) fn beside(&self, name: String, pieces: Pieces) -> Library {
        let mut library = Library::new(&name, Source::Interface);
        (library.roots, library.sum_of_roots) = (self.roots.clone(), self.sum_of_roots);
        library.sees = self.sees.clone();
        library.divide(pieces);
        library
    }

    pub(crate) fn divide(&mut self, pieces: Pieces) {
        let homes = pieces.passed_on.iter().filter_map(|it| it.0.split('.').next());
        let homes = BTreeSet::from_iter(homes.filter(|it| is_set_apart(it)));
        self.sees.extend(homes.into_iter().map(String::from));
        self.source = Source::Pieces(pieces);
    }

    /// antt hasn't asked for the new modules.
    pub(crate) fn replace(&mut self, source: Source) {
        self.source = source;
        self.identities = Mutex::default();
    }

    fn generated_module(&self, name: &str) -> Option<&Module> {
        match &self.source {
            Source::Module(module) => (self.name == name).then_some(module),
            Source::Pieces(Pieces { all, .. }) => all.get(name),
            Source::Files(_) | Source::Interface => None,
        }
    }

    /// Of a generated module.
    fn identity(&self, name: &str) -> Option<String> {
        let known = || self.identities.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(identity) = known().get(name) {
            return Some(identity.clone());
        }

        let identity = match &self.source {
            Source::Pieces(pieces) if name == self.name => pieces.identity(name, &self.sum_of_roots),
            _ => self.generated_module(name)?.identity(&self.sum_of_roots),
        };
        known().insert(name.to_string(), identity.clone());
        Some(identity)
    }

    fn header(&self, name: &str) -> Option<BuiltModule> {
        match &self.source {
            Source::Pieces(pieces) if name == self.name => Some(pieces.header(name)),
            _ => Some(self.generated_module(name)?.header(Vec::new())),
        }
    }

    pub(crate) fn has_no_text(&self) -> bool {
        let has_none = |it: &Module| it.snippets().is_empty();
        !matches!(self.source, Source::Files(_)) && self.generated().into_values().all(has_none)
    }

    /// Returns the libraries that its modules import.
    pub(crate) fn imported(&self) -> BTreeSet<String> {
        let names = self.generated().into_keys().chain([self.name.as_str()]);
        let headers = Vec::from_iter(names.filter_map(|it| self.header(it)));
        let imports = headers.iter().flat_map(|it| &it.imports).map(|it| it.module.to_string());
        let uses = headers.iter().flat_map(|it| &it.uses).map(|it| it.path.to_string());
        let first = |path: String| path.split('.').next().map(String::from);
        imports.chain(uses).filter_map(first).collect()
    }

    /// Returns the library's modules that have generated definitions, each with antt's name for it.
    pub(crate) fn generated(&self) -> BTreeMap<&str, &Module> {
        match &self.source {
            Source::Module(module) => BTreeMap::from([(self.name.as_str(), module)]),
            Source::Pieces(Pieces { all, .. }) => all.iter().map(|(name, it)| (&**name, it)).collect(),
