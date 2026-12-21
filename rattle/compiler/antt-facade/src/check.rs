// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs antt on a project.

mod filed;
pub(crate) mod hashed;
mod in_place;
mod renames;

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::Once;

use antt_elab::artifact::sha256;
use antt_elab::elab::Table;
use antt_elab::interface::Taken;
use antt_elab::interface::record;
use antt_elab::items::KernelItems;
use antt_elab::panic_hook::quiet_resource_limit_unwinds;
use antt_elab::passes;
use antt_elab::plugin::Plugin;
use antt_elab::plugin::Plugins;
use antt_elab::plugin::WithPlugins;
use antt_elab::project as antt;
use antt_elab::session::Below;
use antt_elab::session::Cache;
use antt_elab::session::CheckOptions;
use antt_elab::session::HeldTexts;
use antt_elab::session::LibraryChecked;
use antt_elab::session::Own;
use antt_elab::session::ProjectModules;
use antt_elab::session::RestedOn;
use antt_elab::session::Threads;
use antt_elab::session::Verdict;
use antt_elab::session::axioms_rested_on;
use antt_elab::session::check_modules;
use antt_terms::StackBudget;
use antt_terms::native::NativeRegistry;
use antt_terms::native::NativeSet;

use crate::check::filed::Filed;
use crate::check::renames::renamed_constructors;
use crate::compute::bytes_of;
use crate::handles::Handles;
use crate::interface::Interface;
use crate::interface::Part;
use crate::interface::Parts;
use crate::interface::encode_interface;
use crate::library::Library;
use crate::library::Source;
use crate::pieces::Pieces;
use crate::pieces::is_piece;
use crate::pieces::layers::LAYERS;
use crate::pieces::layers::is_set_apart;
use crate::pieces::stand_ins::add_stand_ins;
use crate::pieces::stand_ins::stands_in_for;
use crate::project::DAMAGED;
use crate::project::JOINER;
use crate::project::Project;
use crate::records::IN_CACHE;
use crate::report::Accepted;
use crate::report::Error;
use crate::report::NO_LOCATION;
use crate::report::Paths;
use crate::report::Report;
use crate::report::errors_in;

/// The root of antt's own modules. It checks them again unless a cache may hold this one.
pub(crate) const BUILT_IN: &str = "Prim";

/// What a check leaves for later ones.
enum Leaves {
    /// Of its exports. Its record is named after this library.
    Interface(String),
    /// Of whole folders.
    Cache,
    Nothing,
}

impl Leaves {
    fn of(project: &Project) -> Leaves {
        let own = project.libraries.iter().rev().filter(|it| it.at_hand());
        let mut names = own.map(|it| &it.name).chain(&project.exports);

        match names.find(|name| project.exports.contains(*name)) {
            Some(name) => Leaves::Interface(name.replace(JOINER, ".")),
            None if project.whole.is_empty() => Leaves::Nothing,
            None => Leaves::Cache,
        }
    }
}

/// Checks the project's files and modules, and whatever they import from its folders.
///
/// A check that exports a library, or checks a folder whole, assumes that its interfaces are from one
/// build. Any other makes sure of that, so only its result stands alone.
pub fn check(project: Project, cache: &str, threads: usize) -> Report {
    let cache = PathBuf::from(cache);
    report_of(move |stack| run(project, cache, threads, stack))
}

pub(crate) fn report_of(
    work: impl FnOnce(StackBudget) -> Result<Accepted, Vec<Error>> + Send + 'static,
) -> Report {
    // antt unwinds when it reaches a limit, which the usual hook would report as a panic.
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        std::panic::set_hook(quiet_resource_limit_unwinds(std::panic::take_hook(), false));

        // antt touches its large tables sparsely, and with huge pages each touch would take 2 MiB.
        antt_process_sys::no_huge_pages();
    });

    crate::stacks::end_parsers();
    antt_terms::with_large_stack(move |stack| Report(work(stack)))
}

/// Has antt's kernel hold some of the folders' modules, which it finds as a check would.
pub(crate) fn load(
    mut project: Project,
    modules: &[String],
    cache: PathBuf,
    threads: usize,
    stack: StackBudget,
) -> Result<LibraryChecked, String> {
    let (below, filed) = (std::iter::empty(), Filed::needed_by(&project, &cache));
    let options = CheckOptions {
        session_wanted: true,
        ..options(&project, below, &Leaves::Nothing, cache, threads, stack)
    };
    let (libraries, mut resolver) = resolver(&mut project)?;
    let loaded = check_modules(modules, &mut resolver, options);
    drop((resolver, libraries));
    project.hashed.intact()?;
    let mut loaded = loaded.map_err(|refused| refused.to_string())?;

    for report in &mut loaded.modules {
        // Nothing is proved here, so they may have any axioms.
        report.not_accepted.clear();
        if let Some(error) = errors_in(report, None, &Paths::of(std::iter::empty()), &Handles::default()).first() {
            return Err(error.message().to_string());
        }
    }
    filed?.were_taken(&loaded.modules)?;
    Ok(loaded)
}

fn run(
    mut project: Project,
    cache: PathBuf,
    threads: usize,
    stack: StackBudget,
) -> Result<Accepted, Vec<Error>> {
    let fail = |message: String| vec![Error::without_location(message)];

    if let Some(problem) = project.problems.first() {
        return Err(fail(problem.clone()));
    }
    if cache.join(FAULT).exists() {
        let cache = cache.display();
        return Err(fail(format!("antt had a fault of its own in an earlier check; remove {cache}")));
    }
    if let Some(name) = project.find_shadowing_folder() {
        return Err(fail(format!("a library can't be named `{name}`")));
    }
    project.share_roots();
    if let Some((file, name)) = project.find_shadowing_file() {
        let message = format!("`{name}` begins a library's path, so a module can't have that name");
        return Err(vec![Error::in_file(file, 0..0, &message)]);
    }
    let mut refused = in_place::modules_in_place(&project.libraries);
    refused.extend(renamed_constructors(&project.libraries, stack));
    if !refused.is_empty() {
        return Err(refused);
    }

    let filed = Filed::needed_by(&project, &cache);
    project.stand_in_tables = add_stand_ins(&mut project.libraries, &project.homes);

    // antt wouldn't miss a lost definition that nothing cites, such as a description's check.
    let undivided = definition_count(&project.libraries);
    let floors = project.divide_by_floor(threads);
    project.divide_large_modules(threads);
    let interfaces = std::mem::take(&mut project.interfaces);
    let looking_for_damage = std::mem::take(&mut project.looking_for_damage);

    let leaves_nothing = matches!(Leaves::of(&project), Leaves::Nothing);
    project.has_few_mounts = leaves_nothing && project.libraries.iter().all(Library::has_no_text);
    let (attempts, folder) = (std::cell::Cell::new(0), std::cell::RefCell::new(cache.clone()));
    let begin = |project: &mut Project| {
        attempts.set(attempts.get() + 1);
        if definition_count(&project.libraries) != undivided {
            return Err(fail("a definition was lost in dividing its module".to_string()));
        }
        let below = interfaces.iter().map(|(it, _)| it.clone());
        let options = options(project, below, &Leaves::of(project), folder.borrow().clone(), threads, stack);
        let attempt = Attempt::new(project, options).map_err(fail)?;
        if attempt.has_fault() {
            let cannot = |error| fail(format!("can't use {}: {error}", cache.display()));
            std::fs::write(cache.join(FAULT), []).map_err(cannot)?;
        }
        Ok(attempt)
    };
    let attempt = begin(&mut project).and_then(|first| {
        if first.has_fault() || !first.errors_show_layers(&project.handles) {
            return Ok(first);
        }
        project.libraries = first.into_libraries().map_err(fail)?;
        project.rejoin_layers(threads);
        begin(&mut project)
    });

    let hashed = project.hashed.clone();
    let has_looked = looking_for_damage.into_iter().all(|it| it.join().is_ok());
    let intact = || match !has_looked || interfaces.iter().any(|(it, _)| it.was_found_damaged()) {
        true => Err(fail(DAMAGED.to_string())),
        false => hashed.intact().map_err(fail),
    };
    intact()?;
    let mut attempt = attempt?;

    if project.has_few_mounts && attempt.has_failed() && !attempt.has_fault() {
        project.libraries = attempt.into_libraries().map_err(fail)?;
        project.has_few_mounts = false;
        let again = begin(&mut project);
        intact()?;
        attempt = again?;
    }

    // An author can force another attempt, in which a definition comes out differently. So one that could take
    // an earlier attempt's files may give errors, but what it accepts is checked once more, in a new folder.
    if attempts.get() > 1 && !attempt.has_failed() && !attempt.has_fault() {
        project.libraries = attempt.into_libraries().map_err(fail)?;
        let cannot = |error| fail(format!("can't use {}: {error}", cache.display()));
        folder.replace(new_folder_in(&cache).map_err(cannot)?);
        let again = begin(&mut project);
        intact()?;
        attempt = again?;
    }

    let (leaves, homes) = (attempt.leaves, project.exported_homes());
    let (modules, names, mut held) = (attempt.modules, attempt.names, attempt.checked);
    drop(attempt.libraries);
    let roots = Vec::from_iter(modules.keys().chain(&project.whole));
    let Some(checked) = &mut held.0 else {
        return Err(fail("antt didn't check the project".to_string()));
    };
    let Project {
        records,
        reported_alone,
        computed: wanted,
        handles,
        axioms,
        ..
    } = project;

    let (mut errors, mut alone) = (Vec::new(), Vec::new());
    for report in &checked.modules {
        let file = modules.get(&report.name).copied();
        let found = errors_in(report, file, &names, &handles);
        let library = report.name.split('.').next();
        if library.is_some_and(|it| reported_alone.contains(it)) {
            alone.extend(found.iter().filter(|it| it.has_location()).cloned());
        }
        errors.extend(found);
    }
    if !alone.is_empty() {
        return Err(alone);
    }

    // An import is refused once for each snippet that it serves.
    let mut seen = HashSet::new();
    errors.retain(|it| seen.insert(it.clone()));

    // An error with no location mostly repeats an earlier one, from a module that it imports.
    if errors.iter().any(Error::has_location) {
        errors.retain(Error::has_location);
    } else {
        errors.truncate(1);
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // After a fault, antt may accept a definition and lose its warning about a pattern's variable.
    if let Some((module, fault)) = checked.all_caught().first() {
        let (name, what) = (&fault.declaration, &fault.what);
        let message = format!("antt had a fault of its own at `{name}` in `{module}`: {what}");
        return Err(fail(message));
    }

    filed.and_then(|it| it.were_taken(&checked.modules)).map_err(fail)?;

    // Only antt's verdict counts, so a failure that has no error above is still a failure.
    let used = axioms_rested_on(roots.iter().filter_map(|root| checked.module(root)));
    let are_accepted = used.iter().all(|it| axioms.contains_key(it));
    let passes = |verdict| match verdict {
        Verdict::Accepted => true,
        Verdict::AcceptedWithAxioms => are_accepted && !axioms.is_empty(),
        _ => false,
    };
    for root in roots {
        if !checked.module(root).is_some_and(|it| passes(it.verdict())) {
            return Err(fail(format!("antt didn't accept {root}")));
        }
    }
    if !checked.unusable.is_empty() || !passes(Verdict::of_file(&[], None, &checked.modules)) {
        return Err(fail("antt didn't accept the project".to_string()));
    }

    if let Some(Err(message)) = &checked.carried {
        return Err(fail(message.clone()));
    }

    let items = KernelItems::of(&checked.globals);
    let computed = wanted
        .iter()
        .map(|(module, item)| bytes_of(items, &format!("{module}.{item}")));
    let computed = computed.map(Option::unwrap_or_default).collect();

    let names = matches!(leaves, Leaves::Cache).then(|| checked.modules.iter().map(|it| it.name.clone()));
