












                            if !face(globals, d).iter().all(|s| holds.contains(s)) =>
                            Some(Met::Abstract { name: name() })
                            Some(Met::Symbol { name: name() })
                        _ => None,
                        continue;
                        Some(DefBody::Assumed) => Some(Met::Assumed { name: name() }),
                        Some(DefBody::Sealed)
                        Some(DefBody::Symbol(_)) if !holds.contains(&d) => {
                        {
                        }
                        }
                    at = found_in[&at];
                    extension: extension.name(),
                    found_in.insert(next, item);
                    if bound.contains(&d) {
                    match globals.def(d).map(|d| d.body) {
                    met,
                    operation: name_of(globals, root),
                    through,
                    through.push(name_of(globals, at));
                    todo.push_back(next);
                    }
                    }
                .find(|(_, holds)| holds.contains(symbol));
                .iter()
                _ => None,
                by: by.into_iter().map(named).collect(),
                continue;
                if next != root && !found_in.contains_key(&next) {
                ItemRef::Def(d) if item != root => {
                let mut at = found_in[&item];
                let mut through = Vec::new();
                through.reverse();
                warnings.push(NativeWarning {
                while at != root {
                }
                }
                }
                });
            .and_then(|x| Some(x.sorts.first()?.name.clone())),
            .collect::<Option<BTreeSet<DefId>>>()
            .data(x)
            .iter()
            .map(opens)
            by.map(|(d, _)| *d)
            continue;
            continue;
            extension: extension.name(),
            false => Met::OpenedOutside {
            for &next in globals.mentions_of(item) {
            if let Some(met) = met {
            items: found_in.len(),
            let by = may_be_named
            let met = match item {
            let name = || name_of(globals, item);
            met,
            Met::Abstract { .. } => "Abstract",
            Met::Assumed { .. } => "Assumed",
            Met::NotAbstract => "NotAbstract",
            Met::OpenedOutside { .. } => "OpenedOutside",
            Met::Symbol { .. } => "Symbol",
            operation: name_of(globals, root),
            operation: named(operation),
            through: Vec::new(),
            todo.extend(globals.terms().symbols_alone(bound).unwrap_or_default());
            true => Met::NotAbstract,
            warnings,
            }
            }
            },
            };
        .chain(of_the_children)
        .collect();
        .def(definition)
        .filter(|d| d.body == DefBody::Sealed);
        .filter(|row| row.unfold)
        .filter_map(|row| table.get(row.global).opens_by())
        .map(|d| (d, entailed_by(globals, face(globals, d))))
        .map_or(&[][..], |literals| literals.ops());
        .scalar()
        // who mentioned each item first
        else {
        if !all.insert(symbol) {
        if let Some(DefBody::Symbol(bound)) = globals.def(symbol).map(|d| d.body) {
        ItemRef::Data(x) => globals
        ItemRef::Def(d) => globals.def(d).map(|d| d.name.clone()),
        ItemRef::Record(r) => globals.record(r).map(|r| r.name.clone()),
        let holds = entailed_by(globals, face(globals, operation));
        let met = match symbols.is_empty() {
        let mut found_in: BTreeMap<ItemRef, ItemRef> = BTreeMap::new();
        let mut todo = VecDeque::from([root]);
        let mut warnings = Vec::new();
        let named = |d: DefId| name_of(globals, ItemRef::Def(d));
        let opens = |symbol: &DefId| {
        let root = ItemRef::Def(operation);
        let Some(by) = symbols
        let symbols = face(globals, operation);
        match self {
        return vec![definition];
        return Vec::new();
        walks.push(Walked {
        warnings.push(NativeWarning {
        while let Some(item) = todo.pop_front() {
        }
        }
        }
        }
        });
        });
        };
        };
        };
    /// [`Met::NotAbstract`].
    /// `unfoldable`. The operation may be one of them.
    /// A text outside the module can unfold the operation, by an `unfolding` line that names these definitions, which are marked
    /// face does not entail, and which is no bound operation.
    /// how many items it looked at beyond the operation's own entry
    /// It reaches a proposition symbol that the operation's own face does not entail.
    /// It reaches an abstract definition that the operation does not unfold: a sealed constant whose face the operation's own
    /// Its kind, as a report names it.
    /// one for each item that may leave the operation's definition stuck
    /// operation, and the last mentions what was met. It is a shortest such chain. Empty for [`Met::OpenedOutside`] and
    /// the extension's name, as the flag spells it
    /// The items between the operation and what was met, in order: each is mentioned by the one before it, the first by the
    /// The operation is not abstract: it equals its definition in every file.
    /// The operation's definition reaches a definition with no body: an axiom, or a declaration with holes.
    Abstract { name: Arc<str> },
    all
    Assumed { name: Arc<str> },
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    exports: &ModuleExports,
    extension: ExtensionRef,
    for operation in operations(globals, extension) {
    for operation in operations(globals, extension) {
    globals: &Globals,
    if let Some(DefBody::Symbol(_)) = globals.def(definition).map(|it| it.body) {
    let (mut all, mut todo) = (BTreeSet::new(), symbols);
    let bound: BTreeSet<DefId> = crate::elab::seen::native_ops(globals).into_iter().collect();
    let listed = extension
    let may_be_named: Vec<(DefId, BTreeSet<DefId>)> = (exports.names.iter())
    let mut walks = Vec::new();
    let mut warnings = Vec::new();
    let name = match item {
    let of_the_children = exports.modules.iter().flat_map(|row| &row.table.names);
    let sealed = globals
    let Some(Tm::SubTy(_, face, _)) = sealed.map(|d| globals.terms().get(d.ty)) else {
    let symbols = globals.terms().symbols_alone(face);
    listed.iter().filter_map(|name| globals.lookup(name))
    name.expect("an item that an admitted item mentions is admitted")
    NotAbstract,
    OpenedOutside { by: Vec<Arc<str>> },
    pub extension: &'static str,
    pub fn kind(&self) -> &'static str {
    pub items: usize,
    pub met: Met,
    pub operation: Arc<str>,
    pub operation: Arc<str>,
    pub through: Vec<Arc<str>>,
    pub warnings: Vec<NativeWarning>,
    reason = "the build's own: it reads what a native extension's built-in module left, at the session's start, before any module and with the recorder off; and nothing that is saved goes by a warning"
    Symbol { name: Arc<str> },
    symbols.expect("the kernel admits a sealed constant under a conjunction of symbols alone")
    table: &Table,
    walks
    warnings
    while let Some(symbol) = todo.pop() {
    }
    }
    }
    }
    }
    };
    };
#![expect(
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
) -> Vec<NativeWarning> {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (docs/native-extensions.md, "The warning").
//! At literals the kernel takes the extension's answer for a bound operation, and does not compare it with the operation's checked
//! can, from the kernel's table, and so can whether a text outside the module can unfold the operation.
//! definition. Whether the two agree cannot be checked here. Whether the definition reaches something that could leave it stuck
//! The walk that a session makes when it has bound a native extension's operations, and what it warns of
///
///
/// (docs/kernel/sealed.md, "The order").
/// An `unfolding` line assumes the faces of the definitions that it names, and one line may name several. So an operation is opened if
/// each symbol of its face holds under the face of some definition that may be named.
/// enter another bound operation, of whatever extension: at literals that one answers, and it is walked for itself.
/// From an operation's own entry it goes on through all that each item mentions ([`Globals::mentions_of`]): definitions, their
/// holder may unfold what it denotes.
/// Something about a bound operation of a native extension that may cost a law of equality. It refuses nothing: no verdict, exit
/// status or hash moves by it. Every name is the kernel's whole name for the item.
/// text there can unfold. `exports` is the module's table as every other module sees it: a row there, or in the table of a child, says whether its
/// The operations of `extension` that equal their definitions somewhere outside its module: those that are not abstract, and those that a
/// The operations of `extension` that the session holds, by the names that the extension lists.
/// The symbols of the face of a sealed constant, as they are written. Any other definition has none: it is open everywhere.
/// The symbols that hold where all of `symbols` do: they, and what their declared bounds name, and so on
/// The walk from one operation ([`may_get_stuck`]).
/// types too, and data and record declarations. It enters a sealed constant whose face the operation's face entails. It does not
/// What a [`NativeWarning`] is about.
/// What the definition of each of `extension`'s operations reaches that may leave it stuck. Call it when the extension has been bound.
fn entailed_by(globals: &Globals, symbols: Vec<DefId>) -> BTreeSet<DefId> {
fn face(globals: &Globals, definition: DefId) -> Vec<DefId> {
fn name_of(globals: &Globals, item: ItemRef) -> Arc<str> {
fn operations(globals: &Globals, extension: ExtensionRef) -> impl Iterator<Item = DefId> + '_ {
impl Met {
pub enum Met {
pub fn may_get_stuck(globals: &Globals, extension: ExtensionRef) -> Vec<Walked> {
pub struct NativeWarning {
pub struct Walked {
pub(crate) fn opened_outside(
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::Globals;
use antt_terms::native::ExtensionRef;
use antt_terms::syntax::{DefId, Tm};
use crate::elab::Table;
use crate::scope::ModuleExports;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;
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
