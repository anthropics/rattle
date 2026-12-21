// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The session's makers of a datum of a message (`crate::matter`): each makes it of the THING, and no other file of the session calls the raw makers
//! (`matter::tests::the_makers_of_a_datum_are_called_in_six_files`). (Those that give a `NotYet` make a clause that is not data yet, of its words.)

use super::*;
use crate::matter::{FilePath, NamedItem, NamedModule, NotYet, Outstanding};

/// A definition that a refusal asked for: its whole name, its module, and how the refused declaration's own `unfolding` line can write it; where antt knows no such spelling, the whole
/// name.
pub(in crate::session) fn asked_for(asked: &crate::report::Asked) -> NamedItem {
    let spelled = match &asked.written_as {
        Some(written) => written.clone(),
        None => crate::names::shown(&asked.definition).into_owned(),
    };
    NamedItem::made(Some(&asked.definition), asked.module(), spelled, false)
}

/// A definition that was declared as `name`, and that the file writes as `here`.
pub(in crate::session) fn declared(whole: &str, name: &str, here: &str) -> NamedItem {
    let module = (whole.strip_suffix(name)).and_then(|it| it.strip_suffix('.'));
    NamedItem::made(Some(whole), module, written(here), false)
}

/// `name` as a text writes it, escaped where it must be: how a finding states a name of the language.
fn written(name: &str) -> String {
    crate::names::shown(name).into_owned()
}

/// A name that antt knows by its spelling alone.
pub(in crate::session) fn spelled(name: String) -> NamedItem {
    NamedItem::made(None, None, name, false)
}

/// An item of the module whose items' names begin with `prefix` (`lib.M.`), by its whole name.
fn of_the_module(prefix: &str, whole: &str, spelled: String) -> NamedItem {
    let module = prefix.strip_suffix('.');
    NamedItem::made(
        Some(whole),
        module.filter(|m| !m.is_empty()),
        spelled,
        false,
    )
}

impl Elaborating {
    /// What stops the module, if its check may have gone on without a name that the whole of another module has. Where something was refused, that is told already; a skip tells nothing of it.
    pub(in crate::session) fn asked_in_vain(
        &self,
        asked: &std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
    ) -> Option<crate::elab::error::ElabError> {
        use crate::matter::{internal, scope::Finding};
        let in_vain = |it: &crate::scope::AskedOfView| it.in_vain || it.not_had.is_some();
        let (module, views) = (asked.iter().find(|(_, views)| views.iter().any(in_vain)))
            .filter(|_| self.decls.iter().all(|d| d.status != Status::Rejected))?;
        let module = module_spelled(module, &self.table.home.mounts.written(module));
        let stop = |finding| crate::elab::error::ElabError::of(crate::span::Span::at(0), finding);
        let Some(not_had) = &views[0].not_had else {
            return Some(stop(Finding::AskedOfAPartThatLacksNames { module }));
        };
        let why = said_by_the_loader(&not_had.by(&self.table.home.mounts).words());
        let e = stop(Finding::WentOnWithoutAModule { module, why });
        let bottom = match &**not_had {
            WhyNot::Stopped { bottom, .. } => bottom,
            WhyNot::AtALimit { limit, .. } => return Some(e.limited_by(Some(*limit))),
            _ => return Some(e),
        };
        // (this stop counts as the limit or fault that stopped that module, as at a `use` line)
        let below = bottom.error();
        let e = e.limited_by(below.limit);
        Some(match below.limit.is_none() && below.blames_antt() {
            true => e.told_anew(
                |refusal| internal::Finding::ImportedModuleStoppedOnAFaultOfAntt { refusal },
            ),
            false => e,
        })
    }

    /// What the module that is being checked declares under `name`, admitted or not. Its whole name is the one that the kernel is given for it ([`TaskCx::kernel_name`]).
    pub(in crate::session) fn declared_as(&self, name: &str) -> NamedItem {
        of_the_module(
            &self.kernel_prefix,
            &self.cx().kernel_name(name),
            written(name),
        )
    }
}

/// What a row of the table names, by its bare name, as the elaborator's makers give a row ([`crate::elab::shows::Elab::named_bare`]): with no whole name so far.
pub(in crate::session) fn row(row: &crate::elab::Global) -> NamedItem {
    spelled(written(&row.name))
}

/// The data types of the constructors `sharing`, which share a name, in their order.
pub(in crate::session) fn data_types_of(table: &Table, sharing: &[GlobalId]) -> Vec<NamedItem> {
    (sharing.iter())
        // (nothing of the kernel's items is needed: no miss is noted)
        .filter_map(
            |constructor| match table.whether_it_waits_or_not(*constructor).kind {
                GlobalKind::Con { sort } => Some(row(table.whether_it_waits_or_not(sort))),
                _ => None,
            },
        )
        .collect()
}

/// An item by the name `whole` under which the kernel has it, or was handed it, spelled `short`, as it is written inside the module in hand ([`antt_text::show::Home::short`]).
/// `prefix`: what the names of that module's own items begin with. Of one of its own items, which `short` writes without the prefix, the module is given too; of another module's it is not known here.
pub(in crate::session) fn known_to_the_kernel_as(
    prefix: &str,
    whole: &str,
    short: &str,
) -> Box<NamedItem> {
    // (`short` knows the modules beneath this one, whose items' names begin with `prefix` too: it leaves those whole)
    Box::new(match whole.strip_prefix(prefix) == Some(short) {
        true => of_the_module(prefix, whole, written(short)),
        false => NamedItem::made(Some(whole), None, written(short), false),
    })
}

/// A module, by the name that the sentences on what stops a module write as it is: the session's name for a module of its graph; a root as a host asked for it, where it did not load; the name that
/// a native extension's Rust code gives its module. (Known as `crate::session::module_as_it_is_named`: `Plugin::fill`'s provided body names the module that it was asked to fill.)
pub(crate) fn module(name: &str) -> Box<NamedModule> {
    Box::new(NamedModule(NamedItem::made(
        Some(name),
        None,
        name.to_string(),
        false,
    )))
}

/// The module whose whole name is `whole`, which the sentence spells `as_it_says`, as it is: its name inside its library.
pub(in crate::session) fn module_spelled(whole: &str, as_it_says: &str) -> Box<NamedModule> {
    Box::new(NamedModule(NamedItem::made(
        Some(whole),
        None,
        as_it_says.to_string(),
        false,
    )))
}

/// A library, by the name that the project file gives it. It is no item of the language: it has no whole name, and is written as it is.
pub(in crate::session) fn library(name: &str) -> Box<NamedItem> {
    Box::new(spelled(name.to_string()))
}

/// Why what governs a file could not be found out, in the words of [`crate::project::Project::locate`].
pub(in crate::session) fn said_of_the_project_file(why: &str) -> Box<NotYet> {
    let tag = Outstanding::WhyAProjectFileCannotBeUsed;
    Box::new(NotYet::of(tag, why.to_string().into()))
}

/// Why a module's name is not usable, in the words of [`crate::project::Project::usable_module`], less the advice, which the finding gives.
pub(in crate::session) fn said_of_the_name_of_a_module(why: &str) -> Box<NotYet> {
    let why = (why.strip_suffix(crate::project::RENAME_OR_MOVE)).unwrap_or(why);
    let tag = Outstanding::WhyAModuleNameIsNotUsable;
    Box::new(NotYet::of(tag, why.to_string().into()))
}
