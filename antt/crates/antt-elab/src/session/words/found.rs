

































                [crate::message::Part::Unsorted(said)] => said.clone(),
                _ => None,
                GlobalKind::Con { sort } => Some(row(table.whether_it_waits_or_not(sort))),
                other => panic!("{other:?}"),
                Phase::Clauses => data::Phase::Clauses,
                Phase::Confirmation => data::Phase::Confirmation,
                Phase::Signature => data::Phase::Signature,
                Phase::Terms => data::Phase::Terms,
                Phase::Unification => data::Phase::Unification,
                Phase::Zonking => data::Phase::Zonking,
                |refusal| internal::Finding::ImportedModuleStoppedOnAFaultOfAntt { refusal },
            &self.cx().kernel_name(name),
            &self.kernel_prefix,
            ),
            .filter(|_| self.decls.iter().all(|d| d.status != Status::Rejected))?;
            _ => return Some(e),
            _ => Some(Place::new(src, lines, end)),
            assert_eq!(on.what(), crate::matter::Outstanding::WhatTheSystemSaid);
            crate::span::Placed::Ticket(_) => None,
            false => e,
            match on.parts() {
            panic!("it stays below")
            panic!("stuck")
            phase: match phase {
            return Some(stop(Finding::AskedOfAPartThatLacksNames { module }));
            steps: by_phase.0[phase as usize],
            true => e.told_anew(
            WhyNot::AtALimit { limit, .. } => return Some(e.limited_by(Some(*limit))),
            WhyNot::Stopped { bottom, .. } => bottom,
            written(name),
            |constructor| match table.whether_it_waits_or_not(*constructor).kind {
            }
            },
            },
        &self,
        )
        )
        .collect()
        .collect()
        .filter_map(
        .map(|phase| data::SpentOn {
        // (nothing of the kernel's items is needed: no miss is noted)
        // (this stop counts as the limit or fault that stopped that module, as at a `use` line)
        as_it_says.to_string(),
        asked: &std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
        assert_eq!(said(&on), "no room");
        assert_eq!(said(&on), "no room");
        assert_eq!(super::retired(&Retired::Marked), Became::Marked);
        assert_eq!(super::retired(&Retired::Removed), Became::Removed);
        Box::new(NotYet::of(tag, e.to_string().into()))
        end: at.end,
        false => NamedItem::made(Some(whole), None, written(short), false),
        false,
        false,
        false,
        from: Place::new(src, lines, at),
        let (module, views) = (asked.iter().find(|(_, views)| views.iter().any(in_vain)))
        let Became::StaysBelow { on } = super::retired(&Retired::StaysBelow(system())) else {
        let Became::Stuck { on } = super::retired(&Retired::Stuck(system())) else {
        let below = bottom.error();
        let bottom = match &**not_had {
        let e = e.limited_by(below.limit);
        let e = stop(Finding::WentOnWithoutAModule { module, why });
        let in_vain = |it: &crate::scope::AskedOfView| it.in_vain || it.not_had.is_some();
        let module = module_spelled(module, &self.table.home.mounts.written(module));
        let said = |on: &crate::matter::NotYet| {
        let Some(not_had) = &views[0].not_had else {
        let stop = |finding| crate::elab::error::ElabError::of(crate::span::Span::at(0), finding);
        let system = || std::io::Error::other("no room");
        let tag = Outstanding::WhatTheSystemSaid;
        let why = said_by_the_loader(&not_had.by(&self.table.home.mounts).words());
        module.filter(|m| !m.is_empty()),
        name.to_string(),
        None => crate::names::shown(&asked.definition).into_owned(),
        None,
        None,
        of_the_module(
        Retired::Marked => Became::Marked,
        Retired::Removed => Became::Removed,
        Retired::StaysBelow(e) => Became::StaysBelow { on: said(e) },
        Retired::Stuck(e) => Became::Stuck { on: said(e) },
        return Vec::new();
        Some(match below.limit.is_none() && below.blames_antt() {
        Some(name),
        Some(whole),
        Some(whole),
        Some(written) => written.clone(),
        spelled,
        start: at.end,
        to: match at.placed() {
        true => of_the_module(prefix, whole, written(short)),
        use crate::matter::{internal, scope::Finding};
        use super::Retired;
        })
        })
        },
        };
        };
        };
        };
        };
    #[test]
    (!said.is_empty()).then(|| NotYet::of(what, said))
    (Phase::ALL.into_iter())
    (sharing.iter())
    )
    ) -> Option<crate::elab::error::ElabError> {
    )))
    )))
    // (`short` knows the modules beneath this one, whose items' names begin with `prefix` too: it leaves those whole)
    /// Each of the four things that become of an artifact is told as itself, with the system's words where there are any. (Tests draw `Marked` and `StaysBelow`: `tests/modules.rs`, `tests/below.rs`.)
    /// What stops the module, if its check may have gone on without a name that the whole of another module has. Where something was refused, that is told already; a skip tells nothing of it.
    /// What the module that is being checked declares under `name`, admitted or not. Its whole name is the one that the kernel is given for it ([`TaskCx::kernel_name`]).
    at: crate::span::Span,
    Box::new(FilePath::of(path))
    Box::new(match whole.strip_prefix(prefix) == Some(short) {
    Box::new(NamedModule(NamedItem::made(
    Box::new(NamedModule(NamedItem::made(
    Box::new(NotYet::of(tag, sentence.to_string().into()))
    Box::new(NotYet::of(tag, what.to_string().into()))
    Box::new(NotYet::of(tag, why.to_string().into()))
    Box::new(NotYet::of(tag, why.to_string().into()))
    Box::new(NotYet::of(tag, why.to_string().into()))
    Box::new(NotYet::of(tag, why.to_string().into()))
    Box::new(NotYet::of(tag, why.to_string().into()))
    Box::new(NotYet::of(tag, why.to_string().into()))
    Box::new(spelled(name.to_string()))
    Box::new(spelled(name.to_string()))
    by_phase: crate::elab::PhaseSteps,
    crate::matter::at_a_limit::Stretch {
    crate::names::shown(name).into_owned()
    fn what_became_of_an_artifact_is_told_as_itself() {
    if steps == 0 || by_phase.0.iter().sum::<u64>() != steps {
    let end = crate::span::Span {
    let module = (whole.strip_suffix(name)).and_then(|it| it.strip_suffix('.'));
    let module = prefix.strip_suffix('.');
    let said = |e: &std::io::Error| {
    let spelled = match &asked.written_as {
    let tag = Outstanding::SentenceOfTheKernel;
    let tag = Outstanding::WhatAnInternalCheckSaid;
    let tag = Outstanding::WhatIsWrongWithTheNativeExtensionsNamed;
    let tag = Outstanding::WhyAHostSaysThatATextIsNoModule;
    let tag = Outstanding::WhyAModuleNameIsNotUsable;
    let tag = Outstanding::WhyAProjectFileCannotBeUsed;
    let tag = Outstanding::WhyOfTheLoader;
    let tag = Outstanding::WhyThePreludeFailed;
    let why = (why.strip_suffix(crate::project::RENAME_OR_MOVE)).unwrap_or(why);
    lines: &crate::span::LineMap,
    match retired {
    NamedItem::made(
    NamedItem::made(None, None, name, false)
    NamedItem::made(Some(&asked.definition), asked.module(), spelled, false)
    NamedItem::made(Some(whole), module, written(here), false)
    NotYet::of(Outstanding::WhatATaskWasDeciding, said.into())
    prefix: &str,
    pub(in crate::session) fn asked_in_vain(
    pub(in crate::session) fn declared_as(&self, name: &str) -> NamedItem {
    said: crate::message::Parts,
    short: &str,
    spelled(written(&row.name))
    spelled(written(name))
    spelled(written(name))
    src: &str,
    steps: u64,
    use crate::elab::Phase;
    use crate::matter::at_a_limit as data;
    use crate::matter::internal::Retired as Became;
    use crate::matter::internal::Retired as Became;
    use crate::message::Place;
    what: Outstanding,
    whole: &str,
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
#[cfg(test)]
) -> Box<NamedItem> {
) -> crate::matter::at_a_limit::Stretch {
) -> Option<NotYet> {
) -> Vec<crate::matter::at_a_limit::SpentOn> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`matter::tests::the_makers_of_a_datum_are_called_in_six_files`). (Those that give a `NotYet` make a clause that is not data yet, of its words.)
//! The session's makers of a datum of a message (`crate::matter`): each makes it of the THING, and no other file of the session calls the raw makers
/// `name` as a text writes it, escaped where it must be: how a finding states a name of the language.
/// `prefix`: what the names of that module's own items begin with. Of one of its own items, which `short` writes without the prefix, the module is given too; of another module's it is not known here.
/// A clause of a refusal at a limit that is still made as words; none where it says nothing.
/// A constructor, by the name that a text writes: antt has not looked it up.
/// A definition that a refusal asked for: its whole name, its module, and how the refused declaration's own `unfolding` line can write it; where antt knows no such spelling, the whole
/// A definition that was declared as `name`, and that the file writes as `here`.
/// A file, by its path as this run has it.
/// A level parameter, by the name that its declaration writes.
/// A library, by the name that the project file gives it. It is no item of the language: it has no whole name, and is written as it is.
/// A module, by the name that the sentences on what stops a module write as it is: the session's name for a module of its graph; a root as a host asked for it, where it did not load; the name that
/// A name that antt knows by its spelling alone.
/// a native extension's Rust code gives its module. (Known as `crate::session::module_as_it_is_named`: `Plugin::fill`'s provided body names the module that it was asked to fill.)
/// A plug-in, as it describes itself ([`crate::plugin::Plugin::describe`]), or a native extension, by the name that it gives itself. Neither is an item of the language: it has no whole
/// A sentence of the kernel's, quoted in an error that blames antt.
/// A task's steps by what they were spent on. Empty where the task kept none, or where they do not add up to its `steps`.
/// An item by the name `whole` under which the kernel has it, or was handed it, spelled `short`, as it is written inside the module in hand ([`antt_text::show::Home::short`]).
/// An item of the module whose items' names begin with `prefix` (`lib.M.`), by its whole name.
/// name, and is written as it is. (Known as `crate::session::as_it_calls_itself`: the reader blames a plug-in too.)
/// name.
/// The data types of the constructors `sharing`, which share a name, in their order.
/// The module whose whole name is `whole`, which the sentence spells `as_it_says`, as it is: its name inside its library.
/// The range `at` of `src`, as [`crate::message::Place::range`] writes it.
/// What a row of the table names, by its bare name, as the elaborator's makers give a row ([`crate::elab::shows::Elab::named_bare`]): with no whole name so far.
/// What a task was deciding when a limit stopped it, or what is told about that question, in the words of the note that it left.
/// What an internal check of antt's said when it stopped a task.
/// What became of an artifact that failed to load, with what the system said where it could not be got out of the way.
/// What is wrong with the native extensions that the project file names, in [`natives_of`]'s words.
/// Why a module's name is not usable, in the words of [`crate::project::Project::usable_module`], less the advice, which the finding gives.
/// Why a module, or what was written of it, cannot be had or used, in the loader's words.
/// Why a text is no module, in the words of a host's own resolver.
/// Why the prelude did not elaborate, in the words of whatever stopped it.
/// Why what governs a file could not be found out, in the words of [`crate::project::Project::locate`].
fn of_the_module(prefix: &str, whole: &str, spelled: String) -> NamedItem {
fn written(name: &str) -> String {
impl Elaborating {
mod tests {
pub(crate) fn as_it_calls_itself(name: &str) -> Box<NamedItem> {
pub(crate) fn module(name: &str) -> Box<NamedModule> {
pub(in crate::session) fn asked_for(asked: &crate::report::Asked) -> NamedItem {
pub(in crate::session) fn constructor(name: &str) -> NamedItem {
pub(in crate::session) fn data_types_of(table: &Table, sharing: &[GlobalId]) -> Vec<NamedItem> {
pub(in crate::session) fn declared(whole: &str, name: &str, here: &str) -> NamedItem {
pub(in crate::session) fn file(path: &std::path::Path) -> Box<FilePath> {
pub(in crate::session) fn known_to_the_kernel_as(
pub(in crate::session) fn level(name: &str) -> NamedItem {
pub(in crate::session) fn library(name: &str) -> Box<NamedItem> {
pub(in crate::session) fn module_spelled(whole: &str, as_it_says: &str) -> Box<NamedModule> {
pub(in crate::session) fn of_what_a_task_was_deciding(said: String) -> NotYet {
pub(in crate::session) fn retired(retired: &Retired) -> crate::matter::internal::Retired {
pub(in crate::session) fn row(row: &crate::elab::Global) -> NamedItem {
pub(in crate::session) fn said_at_a_limit(
pub(in crate::session) fn said_by_an_internal_check(what: &str) -> Box<NotYet> {
pub(in crate::session) fn said_by_the_loader(why: &str) -> Box<NotYet> {
pub(in crate::session) fn said_by_the_resolver_of_a_host(why: &str) -> Box<NotYet> {
pub(in crate::session) fn said_of_the_name_of_a_module(why: &str) -> Box<NotYet> {
pub(in crate::session) fn said_of_the_native_extensions(why: &str) -> Box<NotYet> {
pub(in crate::session) fn said_of_the_prelude(why: &str) -> Box<NotYet> {
pub(in crate::session) fn said_of_the_project_file(why: &str) -> Box<NotYet> {
pub(in crate::session) fn sentence_of_the_kernel(sentence: &str) -> Box<NotYet> {
pub(in crate::session) fn spelled(name: String) -> NamedItem {
pub(in crate::session) fn spent_on(
pub(in crate::session) fn stretch(
use crate::matter::{FilePath, NamedItem, NamedModule, NotYet, Outstanding};
use super::*;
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
}
}
}
}
}
}
