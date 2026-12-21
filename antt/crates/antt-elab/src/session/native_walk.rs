// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk that a session makes when it has bound a native extension's operations, and what it warns of
//! (docs/native-extensions.md, "The warning").
//!
//! At literals the kernel takes the extension's answer for a bound operation, and does not compare it with the operation's checked
//! definition. Whether the two agree cannot be checked here. Whether the definition reaches something that could leave it stuck
//! can, from the kernel's table, and so can whether a text outside the module can unfold the operation.

#![expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the build's own: it reads what a native extension's built-in module left, at the session's start, before any module and with the recorder off; and nothing that is saved goes by a warning"
)]

use crate::elab::Table;
use crate::scope::ModuleExports;
use antt_terms::Globals;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::native::ExtensionRef;
use antt_terms::syntax::{DefId, Tm};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

/// Something about a bound operation of a native extension that may cost a law of equality. It refuses nothing: no verdict, exit
/// status or hash moves by it. Every name is the kernel's whole name for the item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeWarning {
    /// the extension's name, as the flag spells it
    pub extension: &'static str,
    pub operation: Arc<str>,
    pub met: Met,
    /// The items between the operation and what was met, in order: each is mentioned by the one before it, the first by the
    /// operation, and the last mentions what was met. It is a shortest such chain. Empty for [`Met::OpenedOutside`] and
    /// [`Met::NotAbstract`].
    pub through: Vec<Arc<str>>,
}

/// What a [`NativeWarning`] is about.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Met {
    /// The operation's definition reaches a definition with no body: an axiom, or a declaration with holes.
    Assumed { name: Arc<str> },
    /// It reaches an abstract definition that the operation does not unfold: a sealed constant whose face the operation's own
    /// face does not entail, and which is no bound operation.
    Abstract { name: Arc<str> },
    /// It reaches a proposition symbol that the operation's own face does not entail.
    Symbol { name: Arc<str> },
    /// A text outside the module can unfold the operation, by an `unfolding` line that names these definitions, which are marked
    /// `unfoldable`. The operation may be one of them.
    OpenedOutside { by: Vec<Arc<str>> },
    /// The operation is not abstract: it equals its definition in every file.
    NotAbstract,
}

impl Met {
    /// Its kind, as a report names it.
    pub fn kind(&self) -> &'static str {
        match self {
            Met::Assumed { .. } => "Assumed",
            Met::Abstract { .. } => "Abstract",
            Met::Symbol { .. } => "Symbol",
            Met::OpenedOutside { .. } => "OpenedOutside",
            Met::NotAbstract => "NotAbstract",
        }
    }
}

/// The symbols of the face of a sealed constant, as they are written. Any other definition has none: it is open everywhere.
fn face(globals: &Globals, definition: DefId) -> Vec<DefId> {
    if let Some(DefBody::Symbol(_)) = globals.def(definition).map(|it| it.body) {
        return vec![definition];
    }
    let sealed = globals
        .def(definition)
        .filter(|d| d.body == DefBody::Sealed);
    let Some(Tm::SubTy(_, face, _)) = sealed.map(|d| globals.terms().get(d.ty)) else {
        return Vec::new();
    };
    let symbols = globals.terms().symbols_alone(face);
    symbols.expect("the kernel admits a sealed constant under a conjunction of symbols alone")
}

/// The symbols that hold where all of `symbols` do: they, and what their declared bounds name, and so on
/// (docs/kernel/sealed.md, "The order").
fn entailed_by(globals: &Globals, symbols: Vec<DefId>) -> BTreeSet<DefId> {
    let (mut all, mut todo) = (BTreeSet::new(), symbols);
    while let Some(symbol) = todo.pop() {
        if !all.insert(symbol) {
            continue;
        }
        if let Some(DefBody::Symbol(bound)) = globals.def(symbol).map(|d| d.body) {
            todo.extend(globals.terms().symbols_alone(bound).unwrap_or_default());
        }
    }
    all
}

fn name_of(globals: &Globals, item: ItemRef) -> Arc<str> {
    let name = match item {
        ItemRef::Def(d) => globals.def(d).map(|d| d.name.clone()),
        ItemRef::Data(x) => globals
            .data(x)
            .and_then(|x| Some(x.sorts.first()?.name.clone())),
        ItemRef::Record(r) => globals.record(r).map(|r| r.name.clone()),
    };
    name.expect("an item that an admitted item mentions is admitted")
}

/// The operations of `extension` that the session holds, by the names that the extension lists.
fn operations(globals: &Globals, extension: ExtensionRef) -> impl Iterator<Item = DefId> + '_ {
    let listed = extension
        .scalar()
        .map_or(&[][..], |literals| literals.ops());
    listed.iter().filter_map(|name| globals.lookup(name))
}

/// The walk from one operation ([`may_get_stuck`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Walked {
    pub operation: Arc<str>,
    /// how many items it looked at beyond the operation's own entry
    pub items: usize,
