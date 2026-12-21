// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The record of what was judged (`crate::judged`, `crate::session::standing`; docs/packaging.md §4.3a): which roots of a check stand as judged, and that a check says the same with
//! the record as without it.
//!
//! A root stands as judged when an earlier run found it good, and left or wrote its checked file, and nothing that bears on its check has changed since. Such a root is not visited:
//! its report is made from the record. A wrong "it stands" is a wrong yes, so most tests here change one thing that bears on a module's check and ask that the module is visited.
//! (A root in which something was plainly skipped stands too, refused as it was judged: the child module [`in_part`].)
//!
//! # How the tests are built
//! A [`World`] holds some modules and three kinds of cache directory. Every [`World::run`] checks the same roots three times and compares the answers:
//! - WITH the record, which is what the test is about;
//! - WITHOUT it: over a second directory that has seen the same runs, and from which the record is deleted before each run. That is the road every check took before there was a record;
//! - FRESH: over an empty directory.
//!
//! The first two must agree in everything that a caller reads, in the same order, and must leave the same files. The only difference allowed is that a root which stands
//! was left unopened or loaded on the other road. Every module that the third reports must have the same verdict in the first, and the same row for each declaration that is not simply
//! admitted, with its words, places and steps. So each test needs to state only which modules stand.
//!
//! # Under `--allow-holes`
//! A run under the flag goes by a record too (the child module [`with_holes`]). It keeps one of its own, beside the other, and it also goes by the lines of the runs
//! without the flag. So "without the record" means without BOTH, wherever the run could read one. Under the flag the three checks are held together in more ([`told_of_holes`],
//! [`told_of_all`]): each row that has a hole or rests on one, goals and all; the counts of holes; what is assumed; and the verdict over all the modules.
//! A [`World`] has one of two layouts for such runs ([`Layout`]): they go over the directory of the runs without the flag, or over one of their own with that one below it.
//!
//! Two things are held less tightly there, each for a reason that is stated where it is done. A module that is visited and kept on both roads may be left unopened with the records and be loaded
//! without them ([`World::run_under`]). And the axioms beneath a row are held only of a module that states a hole or rests on one ([`told_of_rows`]).

use crate::artifact::Validity;
use crate::plugin::{Plugin, Plugins, WithPlugins};
use crate::session::{
    Cache, CheckOptions, CheckedFile, Child, LibraryChecked, MemoryModules, ModuleOrigin,
    ModuleReport, ProjectModules, Status, Verdict, check_modules,
};
use How::{Loaded, LoadedInPart, Made, Refused, Stands, StandsInPart, Unopened, UnopenedInPart};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

mod above;
mod in_part;
mod stopped;
mod with_holes;

// ------------------------------------------------------------------------------------------------ the helpers

/// How a module came into a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum How {
    /// it was not visited: its report was made from the record
    Stands,
    /// it was visited, its checked file was found valid, and the file was left unopened
    Unopened,
    /// the same, and the file was loaded, in whole or in part
    Loaded,
    /// it was elaborated from its source, and it builds
    Made,
    /// it does not build, for a reason other than an axiom that is not accepted (these checks accept none), and was not taken from a checked file, or its refusals were kept
    /// ([`refusals_kept`])
    Refused,
    /// It does not build either: something in it was skipped, for resting on what was not admitted. But its checked file, which is in part, keeps the skips, and it came
    /// as [`How::Stands`] says, with a row for each of them.
    StandsInPart,
    /// the same, and it came as [`How::Unopened`] says
    UnopenedInPart,
    /// the same, and it came as [`How::Loaded`] says
    LoadedInPart,
}

fn how(m: &ModuleReport) -> How {
    if refusals_kept(m) {
        return Refused;
    }
    match (&m.origin, &m.checked_file) {
        (ModuleOrigin::ArtifactInPart { .. }, CheckedFile::Held(Validity::StandsAsJudged)) => {
            StandsInPart
        }
        (ModuleOrigin::ArtifactInPart { .. }, CheckedFile::Held(Validity::Unopened { .. })) => {
            UnopenedInPart
        }
        (ModuleOrigin::ArtifactInPart { .. }, _) => LoadedInPart,
        _ if !m.verdict_were_its_axioms_accepted().builds() => Refused,
        (ModuleOrigin::Artifact { .. }, CheckedFile::Held(Validity::StandsAsJudged)) => Stands,
        (ModuleOrigin::Artifact { .. }, CheckedFile::Held(Validity::Unopened { .. })) => Unopened,
        (ModuleOrigin::Artifact { .. }, _) => Loaded,
        _ => Made,
    }
}

/// What a run told: each module that it reports, in the order of the reports, with how it came.
type Told = Vec<(String, How)>;

fn told(c: &LibraryChecked) -> Told {
    c.modules.iter().map(|m| (m.name.clone(), how(m))).collect()
}

/// A [`Told`] written out, to compare a run's with.
fn these(list: &[(&str, How)]) -> Told {
    list.iter()
        .map(|(name, how)| (name.to_string(), *how))
        .collect()
}

/// The modules `names`, in that order, all of which came in the same way.
fn all(names: &[&str], how: How) -> Told {
    names.iter().map(|name| (name.to_string(), how)).collect()
}

/// How the module `name` came, by `told`.
fn of(told: &Told, name: &str) -> How {
    let found = told.iter().find(|(n, _)| n == name);
    found
        .unwrap_or_else(|| panic!("{name} is not reported: {told:?}"))
        .1
}

/// Whether a module was visited and then taken from its checked file.
fn kept(how: How) -> bool {
    matches!(how, Unopened | Loaded | UnopenedInPart | LoadedInPart)
}

/// Whether a module was not visited.
fn stands(how: How) -> bool {
    matches!(how, Stands | StandsInPart)
}

/// Whether a module was taken from a checked file in part.
fn taken_in_part(how: How) -> bool {
    matches!(how, StandsInPart | UnopenedInPart | LoadedInPart)
}

/// Where a check finds its modules.
#[derive(Clone)]
enum Texts {
    /// held in memory, by name
    Memory(BTreeMap<String, String>),
    /// the same, and beside them the module that the plug-in makes
    Plugged(BTreeMap<String, String>, Given),
    /// files on disk: the project file, and the name of the library that is the session's own
    Disk(PathBuf, &'static str),
    /// the same, and the check is asked for the whole library ([`crate::session::check_library`]), whatever roots are named
    Library(PathBuf, &'static str),
    /// files on disk, and the check is asked for every library of the project in one session ([`crate::session::check_project`]), whatever roots are named
    Project(PathBuf),
}

type Under = fn(CheckOptions) -> CheckOptions;

fn plainly(opts: CheckOptions) -> CheckOptions {
    opts
}

/// For a caller that wants the session, as an editor does. Such a check does not go by the record.
fn session_wanted(opts: CheckOptions) -> CheckOptions {
    CheckOptions {
        session_wanted: true,
        ..opts
    }
}

/// For a check that allows holes. It goes by the record of such checks, and by the lines of the others.
fn allow_holes(opts: CheckOptions) -> CheckOptions {
    CheckOptions {
        allow_holes: true,
        ..opts
    }
}

/// Under a step limit that is one step higher.
fn more_steps(opts: CheckOptions) -> CheckOptions {
    let limits = antt_terms::store::Limits {
        max_steps: opts.limits.max_steps + 1,
        ..opts.limits
    };
    CheckOptions { limits, ..opts }
}

/// One check of `roots` over the cache directory `dir`, for a caller that does not want the session. `under` changes the options.
fn check(texts: &Texts, dir: PathBuf, roots: &[&str], under: Under) -> LibraryChecked {
    check_and_hear(texts, dir, roots, under).checked
}

/// The cache directories of one check: its own, and those that it reads below that one ([`CheckOptions::cache_below`]), each of which may hold every module.
#[derive(Clone)]
struct Dirs {
    own: PathBuf,
    below: Vec<PathBuf>,
}

impl Dirs {
    fn all(&self) -> impl Iterator<Item = &PathBuf> {
        std::iter::once(&self.own).chain(&self.below)
    }
}

/// The options of a check over `dirs`, on a thread with the stack `stack`, before anything is said of who listens.
fn options(dirs: &Dirs, stack: antt_terms::StackBudget, under: Under) -> CheckOptions {
    under(CheckOptions {
        cache: Some(Cache {
            dir: dirs.own.clone(),
            threads: 0,
        }),
        cache_below: (dirs.below.iter().cloned().map(super::below::all_of)).collect(),
        session_wanted: false,
        ..CheckOptions::on(stack)
    })
}

/// The records that a check under `opts` could go by, wherever they would lie: both in its own directory; and under `--allow-holes` that of the runs without the flag in each
/// directory below.
fn records_read(opts: &CheckOptions) -> Vec<PathBuf> {
    let own = &opts.cache.as_ref().expect("a cache").dir;
    let [plain, with_holes] = super::records_in(own);
    match opts.allow_holes {
        false => vec![plain, with_holes],
        true => [with_holes, plain]
            .into_iter()
            .chain((opts.cache_below.iter()).map(|b| super::records_in(&b.dir)[0].clone()))
            .collect(),
    }
}

/// What [`check_and_hear`] gives.
struct Answer {
    checked: LibraryChecked,
    /// the modules of which the check told whoever listens ([`crate::session::Event::Done`]), in the order of the telling
    heard: Vec<String>,
    /// of a check of a whole project: for each library, the modules that are listed as its part of the session ([`crate::session::LibraryPart::modules`])
    parts: Vec<Vec<String>>,
}

thread_local! {
    /// For a test of what happens when a file changes under a run. The next check that this thread starts takes it: once that check has told that the turn of this module is over, these
    /// bytes are written to this file.
    static MEDDLE: std::cell::RefCell<Option<(&'static str, PathBuf, Vec<u8>)>> =
        const { std::cell::RefCell::new(None) };
    /// While it is set, every check that this thread starts promises every body that may be promised, with so many helpers ([`crate::session::ahead::HELPERS`]).
    static HELPED: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// For a test of what a run keeps where a check of antt's own fails. While it is set, every check that this thread starts has this fault planted ([`crate::session::with_planted_fault`]).
    static FAULT: std::cell::RefCell<Option<crate::session::Fault>> =
        const { std::cell::RefCell::new(None) };
}

/// [`check`], and what else there is to hear of it. Every check here is held to what [`crate::session::Event::Done`] promises: each module that the check reports is told once, after those
/// that it imports; the roots that stand as judged are told after all that the check visits, in the order of their reports; a check that finds no record tells of all in the
/// order of the reports; and a module that is taken from its file, or stands, has not begun. And to what [`ModuleReport::file_written`] says.
fn check_and_hear(texts: &Texts, dir: PathBuf, roots: &[&str], under: Under) -> Answer {
    let alone = Dirs {
        own: dir,
        below: Vec::new(),
    };
    check_over(texts, alone, roots, under)
}

/// [`check_and_hear`] over `dirs`.
fn check_over(texts: &Texts, dirs: Dirs, roots: &[&str], under: Under) -> Answer {
    let texts = texts.clone();
    let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
    let heard: Arc<Mutex<Vec<String>>> = Default::default();
    let hears = Arc::clone(&heard);
    let asked = options(&dirs, antt_terms::StackBudget::UNLIMITED, under);
    let no_record = !records_read(&asked).iter().any(|record| record.exists());
    let allows_holes = asked.allow_holes;
    let dir = dirs.own.clone();
    let (own, lay_there) = (
        Cache {
            dir: dir.clone(),
            threads: 0,
        },
        files(&dir),
    );
    let meddle = MEDDLE.take();
    let meddled = meddle.is_some();
    let meddle = Mutex::new(meddle);
    let progress = crate::session::Progress::to(move |event| {
        let mut heard = hears.lock().expect("not poisoned");
        match event {
            crate::session::Event::Done { module, .. } => {
                heard.push(module.to_string());
                let mut meddle = meddle.lock().expect("not poisoned");
                if let Some((_, path, bytes)) = meddle.take_if(|(after, ..)| *after == module) {
                    std::fs::write(path, bytes).expect("written");
                }
            }
            crate::session::Event::StartsOver => heard.clear(),
            // (marked, so that it is told apart from a module's `Done`)
            crate::session::Event::Begun { module } => heard.push(format!("begun {module}")),
        }
    });
    let fault = FAULT.with_borrow(Clone::clone);
    let helped = HELPED.get();
    let the_check = move |stack| {
        crate::session::ahead::HELPERS.set(helped);
        let opts = CheckOptions {
            progress: Some(progress),
            ..options(&dirs, stack, under)
        };
        let in_memory =
            |texts: BTreeMap<String, String>| MemoryModules(texts.into_iter().collect());
        let checked = match texts {
            Texts::Memory(texts) => check_modules(&roots, &mut in_memory(texts), opts),
            Texts::Plugged(texts, plugin) => {
                let plugin = std::sync::Arc::new(plugin) as std::sync::Arc<dyn Plugin>;
                let plugins = Plugins::new(vec![plugin]).expect("one plug-in");
                let mut resolve = WithPlugins::new(Box::new(in_memory(texts)), plugins)
                    .expect("its root is a library");
                check_modules(&roots, &mut resolve, opts)
            }
            Texts::Disk(project, library) => {
                let project = crate::project::Project::read(&project).expect("a project file");
                let own = project.library(library).expect("the library");
                check_modules(&roots, &mut ProjectModules::new(project, own), opts)
            }
            Texts::Library(project, library) => {
                let project = crate::project::Project::read(&project).expect("a project file");
                let own = project.library(library).expect("the library");
                let checked = crate::session::check_library(&project, own, opts);
                let Ok(checked) = checked else {
                    panic!("the library can be listed, and the session opens")
                };
                return (checked, Vec::new());
            }
            Texts::Project(project) => {
                let project = crate::project::Project::read(&project).expect("a project file");
                let order = project.check_order();
                let answer = crate::session::check_project(&project, &order, opts)
                    .expect("the session opens");
                assert!(answer.unlisted.is_none(), "{:?}", answer.unlisted);
                let name = |at: &usize| answer.session.modules[*at].name.clone();
                let parts = (answer.libraries.iter())
                    .map(|part| part.modules.iter().map(name).collect())
                    .collect();
                return (answer.session, parts);
            }
        };
        (checked.expect("the session opens"), Vec::new())
    };
    // (the fault is planted on the thread that checks)
    let (checked, parts) = antt_terms::with_large_stack(move |stack| match fault {
        None => the_check(stack),
        Some(fault) => crate::session::with_planted_fault(fault, || the_check(stack)),
    });
    let (begun, heard): (Vec<String>, Vec<String>) =
        (heard.lock().expect("not poisoned").iter().cloned())
            .partition(|line| line.starts_with("begun "));
    for m in &checked.modules {
        let from_its_file = m.origin.taken_from_its_file().is_some();
        let has_begun = begun.contains(&format!("begun {}", m.name));
        assert!(
            !(from_its_file && has_begun),
            "{} is taken from its file, and has begun",
            m.name
        );
        // A host goes by the rows: a report that has lost them reads as that of an admitted module. So whatever the road, a module whose checked file is in part has a row that is not
        // admitted, and does not build; and one that is taken from such a file has nothing but skips, beside what stands in or rests on a hole under the flag, and only waits, unless the check does not accept its axioms.
        let not_whole = matches!(
            m.origin,
            ModuleOrigin::SourceCachedInPart | ModuleOrigin::ArtifactInPart { .. }
        );
        if not_whole {
            assert!(
                !m.verdict_were_its_axioms_accepted().builds() && !m.accepted(),
                "{} was not admitted whole, and its report reads as if it were",
                m.name
            );
        }
        if let ModuleOrigin::ArtifactInPart { .. } = m.origin {
            let of_a_hole = |d: &crate::session::DeclReport| {
                let rests = d.status == Status::Admitted && !d.depends_on_holes.is_empty();
                allows_holes && (rests || crate::incr::reuse::stands_by_its_signature(d))
            };
            let amiss = || (m.decls.iter()).filter(|d| d.status != Status::Axiom && !of_a_hole(d));
            assert!(
                refusals_kept(m)
                    || (amiss().all(crate::incr::reuse::is_plainly_skipped)
                        && m.only_waiting() == m.not_accepted.is_empty()),
                "{} is taken from a file in part, and has more than skips and kept refusals to tell",
                m.name
            );
        }
    }
    // [`ModuleReport::file_written`]: whatever has come, gone or changed at a module's place, the report says that the call wrote there; and where it says so, a file lies there. (But for
    // a file that failed to load and could only be taken away, for want of room for a mark: no test here comes to that.)
    for m in (checked.modules.iter().chain(&checked.opened_for_nothing)).filter(|_| !meddled) {
        let place = own.path_of(&m.name);
        let name = place.strip_prefix(&own.dir).expect("under it");
        let (before, now) = (
            lay_there.get(&name.display().to_string()),
            std::fs::read(&place).ok(),
        );
        assert!(
            m.file_written || before == now.as_ref(),
            "another file lies at the place of {}, and its report says that none was put there",
            m.name
        );
        assert!(
            !m.file_written || now.is_some(),
            "the report of {} says that a file was put at its place, and none lies there",
            m.name
        );
    }
    // A host gathers the whole files that rest on no file in part, by the modules' names. So none of those lies at a second place.
    for m in (checked.modules.iter()).filter(|m| !m.over_a_file_in_part) {
        let second = Some(own.second_place_of(&m.name));
        let gathered = match m.origin {
            ModuleOrigin::Artifact { .. } => m.checked_file_at != second,
            ModuleOrigin::SourceCached => m.file_written,
            _ => true,
        };
        assert!(gathered, "the file of {} lies at its second place", m.name);
    }
    let sorted = |mut names: Vec<String>| {
        names.sort();
        names
    };
    let reported = checked.modules.iter().chain(&checked.opened_for_nothing);
    let reported: Vec<String> = reported.map(|m| m.name.clone()).collect();
    assert_eq!(
        sorted(heard.clone()),
        sorted(reported.clone()),
        "told, and reported"
    );
    let standing = (checked.modules.iter()).filter(|m| checked.stood.contains(&m.name));
    let standing: Vec<String> = standing.map(|m| m.name.clone()).collect();
    assert_eq!(
        heard[heard.len() - standing.len()..],
        standing,
        "those that stand are told last"
    );
    if no_record
        && checked.opened_for_nothing.is_empty()
        && std::env::var_os("ANTT_TEST_DRAWS").is_none()
    {
        assert_eq!(
            heard, reported,
            "no record: told in the order of the reports"
        );
    }
    for (at, name) in heard.iter().enumerate() {
        for import in checked.imports.get(name).into_iter().flatten() {
            let told_before = heard[..at].contains(import) || !heard.contains(import);
            assert!(
                told_before,
                "{name} is told before {import}, which it imports: {heard:?}"
            );
        }
    }
    Answer {
        checked,
        heard,
        parts,
    }
}

/// What a caller reads of a module's report, but for how its checked file was found valid. Left out: `handles` and `group_records`, which a report that is made from the
/// record need not have; the file's number in the session; and of what a plug-in said all but which plug-in it was.
fn shown(m: &ModuleReport) -> String {
    let words = |e: &crate::elab::error::ElabError| e.words().into_owned();
    let rows: Vec<_> = (m.decls.iter())
        .map(|d| {
            let errors: Vec<String> = d.errors.iter().map(words).collect();
            let rests_on = &d.depends_on_axioms;
            (&d.name, d.status, d.assumed, &d.notes, errors, rests_on)
        })
        .collect();
    format!(
        "{:?}",
        (
            (&m.name, &m.library, m.plugin.as_ref().map(|p| &p.by)),
            (&m.origin, m.verdict(), m.stopped.as_ref().map(words)),
            rows,
            (&m.unused, &m.header_warnings, m.caught.len()),
            &m.walked,
            (&m.rests_on, m.asked_for, &m.not_accepted),
            (amiss(m), m.only_waiting(), m.over_a_file_in_part),
        )
    )
}

/// Whether `m` came with refusals that were kept. Without the record such a module is made from its text.
fn refusals_kept(m: &ModuleReport) -> bool {
    let kept = |d: &crate::session::DeclReport| {
        !matches!(d.status, Status::Admitted | Status::Axiom)
            && !crate::incr::reuse::is_plainly_skipped(d)
    };
    m.origin.taken_from_its_file().is_some()
        && (m.decls.iter()).any(|d| kept(d) && !d.stands_in_with_holes())
}

/// Where refusals were kept in `with`, the road without the record makes their modules, and opens what those need. That road's rows are held to the kept ones here; then its answer
/// is made to say of those modules how they came on the other road, and their record packs are put as they lie there.
fn as_if_kept(
    mut without: LibraryChecked,
    with: &LibraryChecked,
    [from, to]: [Cache; 2],
) -> LibraryChecked {
    let kept_here = |(a, b): (&ModuleReport, &ModuleReport)| {
        // (or with no file at all, where a run of the other kind has taken the place of one beneath)
        let made = match &b.origin {
            ModuleOrigin::SourceOnly(why) if why.starts_with("Unadmitted(") => refusals_kept(a),
            // (A run under lower limits leaves a file in part that was made with more room, and has no file of that module. What stands above it by the record is made without the record.)
            ModuleOrigin::SourceOnly(why) => {
                let left = |m: &ModuleReport| matches!(&m.origin, ModuleOrigin::SourceOnly(why) if why.starts_with("Unadmitted("));
                why.starts_with("ImportFromSource(")
                    && with.stood.contains(&a.name)
                    && a.over_a_file_in_part
                    && with.modules.iter().any(left)
            }
            origin => *origin == ModuleOrigin::SourceCachedInPart,
        };
        a.origin.taken_from_its_file().is_some() && made
    };
    let stop_kept = |a: &ModuleReport| a.stopped.is_some() && with.stood.contains(&a.name);
    let mut both = with.modules.iter().zip(&without.modules);
    if !both.any(|(a, b)| kept_here((a, b)) || stop_kept(a)) {
        return without;
    }
    for (a, b) in with.modules.iter().zip(&mut without.modules) {
        if stop_kept(a) {
            let told = |m: &ModuleReport| format!("{:?}", (&m.stopped, &m.handles, &m.src));
            assert_eq!(told(a), told(b), "kept, and made without the record");
            b.checked_file_at = None;
        } else if kept_here((a, b)) {
            assert_eq!(amiss(a), amiss(b), "kept, and made without the record");
            b.checked_file = match stands(how(a)) {
                true => CheckedFile::Held(Validity::Unopened { reads: 0 }),
                false => a.checked_file.clone(),
            };
            let on_this_road = |at: &PathBuf| Some(to.dir.join(at.strip_prefix(&from.dir).ok()?));
            if let Some(at) = a.checked_file_at.as_ref().and_then(on_this_road) {
                b.checked_file_at = Some(at);
            }
            b.group_records.clear();
            let no_file = matches!(b.origin, ModuleOrigin::SourceOnly(_));
            b.over_a_file_in_part |= no_file && a.over_a_file_in_part;
            // (A run of the other kind may have written the checked file, with the same head and other reads. It fails them when it is next judged.)
            let [left, right] =
                [&from, &to].map(|cache| std::fs::read(cache.path_of(&a.name)).ok());
            let [left, right] = [&left, &right].map(|file| file.as_deref().map(head_lines));
            let file_too = no_file || left == right;
            for place in [
                Cache::records_path_of,
                Cache::second_place_of,
                Cache::path_of,
            ]
            .into_iter()
            .take(2 + usize::from(file_too))
            {
                match std::fs::read(place(&from, &a.name)) {
                    Ok(bytes) => std::fs::write(place(&to, &a.name), bytes).expect("written"),
                    Err(_) => drop(std::fs::remove_file(place(&to, &a.name))),
                }
            }
            (b.origin, b.decls) = (a.origin.clone(), a.decls.clone());
        } else if kept(how(a)) && kept(how(b)) {
            b.checked_file = a.checked_file.clone();
        }
    }
    let idle = |name: &str| with.opened_for_nothing.iter().any(|m| m.name == name);
    for m in (without.opened_for_nothing.iter()).filter(|m| !idle(&m.name)) {
        without.imports.remove(&m.name);
        for place in [
            Cache::records_path_of,
            Cache::second_place_of,
            Cache::path_of,
        ] {
            match std::fs::read(place(&from, &m.name)) {
                Ok(bytes) => std::fs::write(place(&to, &m.name), bytes).expect("written"),
                Err(_) => drop(std::fs::remove_file(place(&to, &m.name))),
            }
        }
    }
    without.opened_for_nothing.retain(|m| idle(&m.name));
    without
}

/// What a caller reads of each declaration of a module that is not simply admitted: what it is and where, how far it got, whom that is laid to, what it waits
/// for, what it cost, and each error's place, kind and words; of one that was refused, all but how it came and how long it took. A run has these rows of every module that it reports, however the module came.
fn amiss(m: &ModuleReport) -> Vec<String> {
    (m.decls.iter().filter(|d| d.status != Status::Admitted))
        .map(|d| {
            if d.blame() != crate::session::Blame::Nobody {
                let mut d = d.clone();
                (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
                (d.reused, d.record) = (false, crate::session::RecordUse::NotAsked);
                // (nor the note that says how it came)
                d.notes
                    .retain(|(_, words)| words != crate::session::MET_EARLIER);
                d.noted
                    .retain(|note| note.words() != crate::session::MET_EARLIER);
                return format!("{d:?}");
            }
            let errors: Vec<_> = (d.errors.iter())
                .map(|e| (e.span, &e.kind, e.words().into_owned()))
                .collect();
            format!(
                "{:?}",
                (
                    (&d.name, d.kind, d.span),
                    (d.status, d.signature, d.assumed, d.blame()),
                    &d.depends_on_unadmitted,
                    (d.steps.elaboration, d.steps.kernel),
                    errors,
                )
            )
        })
        .collect()
}

/// Whether a module states a hole or rests on one, by its report: a row of it stands in with holes, or has a hole under it.
fn rests_on_a_hole(m: &ModuleReport) -> bool {
    (m.decls.iter()).any(|d| d.stands_in() || !d.depends_on_holes.is_empty())
}

/// What a run under `--allow-holes` tells of a module's holes: the counts, and of each of `rows` what it is and where, how far it got, its goals whole, what was left undetermined, its
/// notes, and the holes that stand under it. And the axioms that stand under it, if the module states a hole or rests on one. (Of any other module those are settled only by a run that
/// elaborates it or loads it at its turn, [`crate::session::DeclReport::depends_on_axioms`]: a run that leaves it unopened has empty lists, and so has one in which it stands.)
fn told_of_rows<'m>(
    m: &'m ModuleReport,
    rows: impl Iterator<Item = &'m crate::session::DeclReport>,
) -> (crate::session::HoleCounts, Vec<String>) {
    let rests = rests_on_a_hole(m);
    let rows = rows.map(|d| {
        format!(
            "{:?}",
            (
                (&d.name, d.kind, d.span),
                (d.status, d.assumed, d.signature),
                &d.goals,
                &d.obligations,
                &d.notes,
                (&d.depends_on_holes, &d.depends_on_refused),
                rests.then_some(&d.depends_on_axioms),
            )
        )
    });
    (m.hole_counts(), rows.collect())
}

/// [`told_of_rows`] of each row that is not simply admitted, or under which a hole stands. A run under the flag has these rows of every module that it reports, however the module came:
/// no row of a declaration means that it is admitted and that no hole stands under it.
fn told_of_holes(m: &ModuleReport) -> (crate::session::HoleCounts, Vec<String>) {
    let told = |d: &&crate::session::DeclReport| {
        d.status != Status::Admitted || !d.depends_on_holes.is_empty()
    };
    told_of_rows(m, m.decls.iter().filter(told))
}

/// What a run tells over `modules` together: the verdict, what stands with no body ([`crate::session::assumed_of`]), and the axioms ([`crate::session::axioms_of`]), each with its
/// module and its place.
fn told_of_all(modules: &[ModuleReport]) -> (Verdict, Vec<String>, Vec<String>) {
    let listed = |list: Vec<crate::session::ListedAxiom>| -> Vec<String> {
        list.iter().map(|listed| format!("{listed:?}")).collect()
    };
    (
        Verdict::of_file(&[], None, modules),
        listed(crate::session::assumed_of(modules)),
        listed(crate::session::axioms_of(modules)),
    )
}

/// The lines of a checked file between its seal and its `head` line.
fn head_lines(file: &[u8]) -> Vec<&[u8]> {
    let lines = file.split(|byte| *byte == b'\n').skip(2);
    Vec::from_iter(lines.take_while(|line| !line.starts_with(b"--@ head ")))
}

fn imports(c: &LibraryChecked) -> BTreeMap<String, Vec<String>> {
    (c.imports.sorted_where(|_| true))
        .map(|(name, imports)| (name.clone(), imports.cloned().collect()))
        .collect()
}

fn axioms(c: &LibraryChecked) -> Vec<String> {
    c.axioms().iter().map(|a| a.whole_name()).collect()
}

/// Every file under `dir` but the two records ([`super::records_in`]), by its path from there.
fn files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let (mut found, mut folders) = (BTreeMap::new(), vec![dir.to_path_buf()]);
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                folders.push(path);
            } else if !super::records_in(dir).contains(&path) {
                let name = path
                    .strip_prefix(dir)
                    .expect("under it")
                    .display()
                    .to_string();
                found.insert(name, std::fs::read(&path).expect("a file"));
            }
        }
    }
    found
}

/// The cache directory that keeps its records.
const WITH: &str = "with";
/// The cache directory whose records are deleted before each run.
const WITHOUT: &str = "without";

/// Where the runs under `--allow-holes` keep what they check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Layout {
    /// In the directory of the runs without the flag, as antt's own command does.
    OneDirectory,
    /// In a directory of their own, of the same name with `-holes` after it. That of the runs without the flag is a directory below it, which they read and never write. A run without
    /// the flag never looks into theirs. (A host's layout: Rattle's.)
    TwoFolders,
}

/// Some modules, and a folder of its own for cache directories and files, which is removed at the end.
struct World {
    room: PathBuf,
    texts: Texts,
    layout: Layout,
    /// whether names may come to cover paths anywhere: then the order of the reports, and which kept modules were opened, are not compared
    covers_paths: bool,
    /// how many empty cache directories have been used
    fresh: std::cell::Cell<usize>,
}

impl Drop for World {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.room);
    }
}

impl World {
    fn new(test: &str, texts: impl FnOnce(&Path) -> Texts) -> World {
        let room =
            std::env::temp_dir().join(format!("antt-standing-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&room);
        World {
            texts: texts(&room),
            room,
            layout: Layout::OneDirectory,
            covers_paths: false,
            fresh: Default::default(),
        }
    }

    /// The same, laid out so.
    fn laid_out(mut self, layout: Layout) -> World {
        self.layout = layout;
        self
    }

    fn by_name(texts: &[(&str, &str)]) -> BTreeMap<String, String> {
        (texts
            .iter()
            .map(|(name, text)| (name.to_string(), text.to_string())))
        .collect()
    }

    /// Modules held in memory.
    fn memory(test: &str, texts: &[(&str, &str)]) -> World {
        World::new(test, |_| Texts::Memory(World::by_name(texts)))
    }

    /// Modules held in memory, and the plug-in's beside them.
    fn plugged(test: &str, texts: &[(&str, &str)], plugin: Given) -> World {
        World::new(test, |_| Texts::Plugged(World::by_name(texts), plugin))
    }

    /// Files on disk, each given by its path from the folder `tree` of the room. The session is for the library `library` of the project file `project`.
    fn disk(test: &str, project: &str, library: &'static str, laid: &[(&str, &str)]) -> World {
        let mut w = World::new(test, |room| {
            Texts::Disk(room.join("tree").join(project), library)
        });
        for (path, text) in laid {
            w.set(path, text);
        }
        w
    }

    /// From here on the session is for the same library of the project file `project`.
    fn go_by(&mut self, project: &str) {
        let Texts::Disk(file, _) = &mut self.texts else {
            panic!("there is no project file")
        };
        *file = self.room.join("tree").join(project);
    }

    /// Where the file `path` of the tree lies.
    fn at(&self, path: &str) -> PathBuf {
        self.room.join("tree").join(path)
    }

    /// The module `name` has the text `text` from here on. For files on disk `name` is the file's path in the tree.
    fn set(&mut self, name: &str, text: &str) {
        let path = self.at(name);
        match &mut self.texts {
            Texts::Memory(texts) | Texts::Plugged(texts, _) => {
                texts.insert(name.to_string(), text.to_string());
            }
            Texts::Disk(..) | Texts::Library(..) | Texts::Project(..) => {
                std::fs::create_dir_all(path.parent().expect("a folder")).expect("made");
                std::fs::write(path, text).expect("written");
            }
        }
    }

    /// Whether the module `name`, of those held in memory, has a text.
    fn has(&self, name: &str) -> bool {
        match &self.texts {
            Texts::Memory(texts) | Texts::Plugged(texts, _) => texts.contains_key(name),
            _ => panic!("the modules are files"),
        }
    }

    /// The text of the module `name` goes.
    fn remove(&mut self, name: &str) {
        let path = self.at(name);
        match &mut self.texts {
            Texts::Memory(texts) | Texts::Plugged(texts, _) => {
                texts.remove(name).expect("it was there");
            }
            Texts::Disk(..) | Texts::Library(..) | Texts::Project(..) => {
                std::fs::remove_file(path).expect("it was there")
            }
        }
    }

    fn cache(&self, which: &str) -> Cache {
        Cache {
            dir: self.room.join(which),
            threads: 0,
        }
    }

    /// The cache directory of the runs under `--allow-holes` that goes with `which` ([`Layout`]).
    fn cache_of_the_flag(&self, which: &str) -> Cache {
        match self.layout {
            Layout::OneDirectory => self.cache(which),
            Layout::TwoFolders => self.cache(&format!("{which}-holes")),
        }
    }

    /// Where the record of the runs without `--allow-holes` lies.
    fn record(&self) -> PathBuf {
        self.cache(WITH).judged_path()
    }

    /// Where the record of the runs under `--allow-holes` lies.
    fn record_of_the_flag(&self) -> PathBuf {
        self.cache_of_the_flag(WITH).judged_with_holes_path()
    }

    /// Whether a check under `under` allows holes.
    fn allows_holes(&self, under: Under) -> bool {
        let anywhere = Dirs {
            own: self.cache(WITH).dir,
            below: Vec::new(),
        };
        options(&anywhere, antt_terms::StackBudget::UNLIMITED, under).allow_holes
    }

    /// The directories of a check under `under` on the road `which`.
    fn dirs(&self, which: &str, under: Under) -> Dirs {
        match (self.layout, self.allows_holes(under)) {
            (Layout::TwoFolders, true) => {
                let below = self.cache(which).dir;
                std::fs::create_dir_all(&below).expect("made");
                Dirs {
                    own: self.cache_of_the_flag(which).dir,
                    below: vec![below],
                }
            }
            _ => Dirs {
                own: self.cache(which).dir,
                below: Vec::new(),
            },
        }
    }

    /// One check with the record, and nothing compared.
    fn with_the_record(&self, roots: &[&str], under: Under) -> Answer {
        check_over(&self.texts, self.dirs(WITH, under), roots, under)
    }

    /// One check on the road that every check took before there was a record, and nothing compared. No record is left that the check could go by: neither of the two, in no directory that
    /// it reads.
    fn without_the_record(&self, roots: &[&str], under: Under) -> Answer {
        let dirs = self.dirs(WITHOUT, under);
        for dir in dirs.all() {
            super::without_the_record(dir);
        }
        check_over(&self.texts, dirs, roots, under)
    }

    /// One check over an empty cache directory.
    fn fresh(&self, roots: &[&str], under: Under) -> LibraryChecked {
        let dir = self
            .cache(&format!(
                "fresh-{}",
                self.fresh.replace(self.fresh.get() + 1)
            ))
            .dir;
        // (on one thread: a promise is held to what is said with none)
        let helped = HELPED.take();
        let checked = check(&self.texts, dir.clone(), roots, under);
        HELPED.set(helped);
        let _ = std::fs::remove_dir_all(dir);
        checked
    }

    /// The three checks of `roots`, compared as the head of this file says. It gives the answer of the check with the record.
    fn run_under(&self, roots: &[&str], under: Under) -> LibraryChecked {
        // (a directory below is read and never written: not a byte, a name or a date of it moves, its record's neither)
        let lower = self.dirs(WITH, under).below;
        let lay_below: Vec<_> = lower.iter().map(|dir| super::below::holds(dir)).collect();
        let (with, without) = (
            self.with_the_record(roots, under),
            self.without_the_record(roots, under),
        );
        for (dir, lay_there) in lower.iter().zip(lay_below) {
            assert!(
                super::below::holds(dir) == lay_there,
                "the run has changed something in {}, a directory below",
                dir.display()
            );
        }
        assert_eq!(
            with.parts, without.parts,
            "each library's part of the session"
        );
        let (with, mut without) = (with.checked, without.checked);
        // (A known fault. In the walk, a file's path from `l.Covers` to `l.Base` is dropped once a name covers it. Without the record the reports come as they were told, with `l.Base`
        // where that path put it; with the record they come by the edges that are left.)
        let place = |c: &LibraryChecked, of: &str| c.modules.iter().position(|m| m.name == of);
        if let (Some(to), Some(from)) = (place(&with, "l.Base"), place(&without, "l.Base"))
            && place(&with, "l.Covers").is_some_and(|covers| covers < to)
            && place(&without, "l.Covers") == Some(from + 1)
            && to < without.modules.len()
        {
            let base = without.modules.remove(from);
            without.modules.insert(to, base);
        }
        if self.covers_paths {
            without.modules.sort_by_key(|m| place(&with, &m.name));
            let idle = |of: &str| with.opened_for_nothing.iter().position(|m| m.name == of);
            without.opened_for_nothing.sort_by_key(|m| idle(&m.name));
        }
        let own = [WITH, WITHOUT].map(|road| Cache {
            dir: self.dirs(road, under).own,
            threads: 0,
        });
        // (A known fault. A module can have a file of one text and content at both places. The record may go by the second, where a visit takes the first.)
        let at_both_places = |m: &ModuleReport| {
            let places = [own[0].path_of(&m.name), own[0].second_place_of(&m.name)];
            let said = |at| {
                let header = crate::artifact::Header::parse(&std::fs::read(at).ok()?).ok()?;
                Some([header.head().source(), header.head().content()].map(str::to_string))
            };
            let [first, second] = places.each_ref().map(said);
            m.checked_file_at.as_ref() == Some(&places[1]) && first.is_some() && first == second
        };
        let without = as_if_kept(without, &with, own.clone());
        let names = |c: &LibraryChecked| -> Vec<String> {
            c.modules.iter().map(|m| m.name.clone()).collect()
        };
        assert_eq!(
            names(&with),
            names(&without),
            "the modules reported, in order"
        );
        for (a, b) in with.modules.iter().zip(&without.modules) {
            assert_eq!(
                shown(a),
                shown(b),
                "with the record ({:?}), and without it ({:?})",
                how(a),
                how(b)
            );
            assert_eq!(
                told_of_rows(a, a.decls.iter()),
                told_of_rows(b, b.decls.iter()),
                "{}: every row, with the record, and without it",
                a.name
            );
            match how(a) {
                standing if stands(standing) => assert!(
                    kept(how(b)) && taken_in_part(how(b)) == taken_in_part(standing),
                    "{} stands, and without the record: {b:?}",
                    a.name
                ),
                // (Under the flag a module that is loaded for its holes opens what its items need. Where such a module stands, nothing asks for that. So a module beneath it that is visited on
                // both roads, and kept, may be left unopened with the records and be loaded without them.)
                visited if kept(visited) && (self.allows_holes(under) || self.covers_paths) => {
                    assert!(
                        kept(how(b)) && taken_in_part(how(b)) == taken_in_part(visited),
                        "{} is kept, and without the records: {b:?}",
                        a.name
                    )
                }
                visited => assert_eq!(visited, how(b), "{}", a.name),
            }
            // (where its checked file lies: at the same place on either road, in the cache's own directory or below)
            let place = |m: &ModuleReport, road: &str| {
                m.checked_file_at.as_ref().map(|at| {
                    let at = at
                        .strip_prefix(&self.room)
                        .unwrap_or(at)
                        .display()
                        .to_string();
                    at.strip_prefix(road).unwrap_or(&at).to_string()
                })
            };
            assert!(
                place(a, WITH) == place(b, WITHOUT) || at_both_places(a),
                "{}: where its checked file lies: {:?}, and without the record {:?}",
                a.name,
                a.checked_file_at,
                b.checked_file_at
            );
            // (of a module that a plug-in makes and that stands, the text is not asked for)
            if a.plugin.is_none() {
                assert_eq!((&a.src, &a.path), (&b.src, &b.path), "{}", a.name);
            }
        }
        assert_eq!(imports(&with), imports(&without), "the imports");
        assert_eq!(axioms(&with), axioms(&without), "the axioms");
        assert_eq!(
            told_of_all(&with.modules),
            told_of_all(&without.modules),
            "the verdict, what is assumed and the axioms, with the record, and without it"
        );
        assert_eq!(
            told_of_all(&with.opened_for_nothing),
            told_of_all(&without.opened_for_nothing),
            "the same of what was opened for nothing"
        );
        assert_eq!(with.cached_with_natives, without.cached_with_natives);
        assert_eq!(
            with.plugins(),
            without.plugins(),
            "the plug-ins behind the run"
        );
        let from_the_cache = |c: &LibraryChecked| -> Vec<String> {
            (c.elaboration_from_cache().into_iter())
                .map(str::to_string)
                .collect()
        };
        assert_eq!(
            from_the_cache(&with),
            from_the_cache(&without),
            "taken from the cache"
        );
        let idle = |c: &LibraryChecked| -> Vec<String> {
            c.opened_for_nothing
                .iter()
                .map(|m| m.name.clone())
                .collect()
        };
        assert_eq!(idle(&with), idle(&without), "opened for nothing");
        let (kept, cleared) = (self.dirs(WITH, under), self.dirs(WITHOUT, under));
        for (kept, cleared) in kept.all().zip(cleared.all()) {
            // (a check that started over has written its packs in both attempts)
            for (name, bytes) in files(kept).iter().filter(|_| with.first_attempt.is_some()) {
                if name.starts_with("records/") {
                    std::fs::write(cleared.join(name), bytes).expect("the folder is there");
                }
            }
            let (left, right) = (files(kept), files(cleared));
            let differ: Vec<&String> = (left.keys().chain(right.keys()))
                .filter(|name| left.get(*name) != right.get(*name))
                .collect();
            assert!(
                differ.is_empty(),
                "the two roads leave other files in {}: {differ:?}",
                kept.display()
            );
        }
        self.held_to_a_fresh_run(&with, roots, under);
        with
    }

    /// Holds `with`, the answer of a check of `roots` under `under` over some cache, to a check of the same over an empty directory.
    fn held_to_a_fresh_run(&self, with: &LibraryChecked, roots: &[&str], under: Under) {
        // Every module that a fresh run reports has its verdict here, and the two runs build or do not build alike. (By name. In the walk below, where a refused module has a seeming path
        // that is never read, a run over a cache reports in another order than a fresh one, and reports the module that the path seems to name, which the fresh one does not. It is so with
        // the record and without it. Such a module is no root, and it is held to building, so that it moves no run's verdict.)
        // So has every declaration that the fresh run does not simply admit: its row is here, with the same words, wherever the module came from. And the verdicts that are read over the
        // modules together are the same ([`crate::session::verdicts_among`]), and what is said of the files that each module's file rests on.
        let freshly_checked = self.fresh(roots, under);
        let by_name = |c: &LibraryChecked| -> BTreeMap<String, Verdict> {
            c.modules
                .iter()
                .map(|m| (m.name.clone(), m.verdict()))
                .collect()
        };
        let told_of_each = |c: &LibraryChecked| -> BTreeMap<String, _> {
            let among = crate::session::verdicts_among(&c.modules);
            (c.modules.iter().zip(among))
                .map(|(m, among)| {
                    // (that is said of a module which has a checked file in the run)
                    let has_a_file =
                        m.origin.taken_from_its_file().is_some() || m.origin.wrote_its_file();
                    let rests = has_a_file.then_some(m.over_a_file_in_part);
                    let told = (amiss(m), m.only_waiting(), among);
                    (m.name.clone(), (told, rests))
                })
                .collect()
        };
        let (warmly, freshly) = (told_of_each(with), told_of_each(&freshly_checked));
        for (name, (told, rests)) in &freshly {
            let warm = warmly.get(name);
            assert_eq!(
                warm.map(|(told, _)| told),
                Some(told),
                "{name}: with the record, and from nothing"
            );
            if let (Some(warm), Some(fresh)) = (warm.and_then(|(_, rests)| *rests), rests) {
                assert_eq!(
                    warm, *fresh,
                    "{name}: whether its file rests on a file in part, with the record, and from nothing"
                );
            }
        }
        let (warm, fresh) = (by_name(with), by_name(&freshly_checked));
        for (name, verdict) in &fresh {
            assert_eq!(
                warm.get(name),
                Some(verdict),
                "{name}: with the record, and from nothing"
            );
        }
        for (name, verdict) in warm.iter().filter(|(name, _)| !fresh.contains_key(*name)) {
            assert!(
                !roots.contains(&name.as_str()) && verdict.builds(),
                "{name}, {verdict:?}: a fresh run has no report of it"
            );
        }
        // Under `--allow-holes`: what is told of holes. Of each module that the fresh run reports, the counts and every row that has a hole or rests on one, goals and all. And over the
        // modules together, where the two runs report the same ones: the verdict, what is assumed and the axioms, whatever the order of the reports.
        if self.allows_holes(under) {
            for m in &freshly_checked.modules {
                assert_eq!(
                    with.module(&m.name).map(told_of_holes),
                    Some(told_of_holes(m)),
                    "{}: what is told of holes, with the record, and from nothing",
                    m.name
                );
            }
            if warm.len() == fresh.len() {
                let sorted = |(verdict, mut assumed, mut axioms): (Verdict, Vec<_>, Vec<_>)| {
                    assumed.sort();
                    axioms.sort();
                    (verdict, assumed, axioms)
                };
                assert_eq!(
                    sorted(told_of_all(&with.modules)),
                    sorted(told_of_all(&freshly_checked.modules)),
                    "the verdict, what is assumed and the axioms, with the record, and from nothing"
                );
            }
        }
    }

    /// [`World::run_under`] with the options as they are, told shortly.
    fn run(&self, roots: &[&str]) -> Told {
        told(&self.run_under(roots, plainly))
    }

    /// Runs until every one of `roots` stands. With nothing edited that takes two runs at most: what the first has visited and found good stands in the second.
    fn settle(&self, roots: &[&str]) {
        self.settle_under(roots, plainly)
    }

    /// [`World::settle`] by runs under `under`.
    fn settle_under(&self, roots: &[&str], under: Under) {
        let mut last = Told::new();
        for _ in 0..2 {
            last = told(&self.run_under(roots, under));
            if roots.iter().all(|root| of(&last, root) == Stands) {
                return;
            }
        }
        panic!("after two runs with nothing edited some root does not stand: {last:?}");
    }
}

/// A plug-in with three modules. It fills `G.Given` with the definition `given : Type 1`, `given = Type 0`, under the identity [`IDENTITY`]. `G.Text` and its child `G.Text.In` are texts, which it
/// does not make: a test that names them holds them in memory ([`ITS_TEXTS`]).
#[derive(Clone)]
struct Given {
    /// [`Plugin::describe`]
    describe: &'static str,
    /// what [`Plugin::mark`] answers for `G.Given`
    mark: Option<&'static str>,
    /// what it answers for `G.Text`
    mark_of_the_text: Option<&'static str>,
    /// whether it gives the children of `G.Text`, or leaves them to the `mod` lines of the text, which declare the same ([`Plugin::children`])
    gives_children: bool,
    /// [`Plugin::at_hand`]
    at_hand: bool,
    /// the names for which [`Plugin::module`] was called, in order; and among them `fill NAME` for each call of [`Plugin::fill`]
    asked: Arc<Mutex<Vec<String>>>,
    /// whether `given` is `Ax.a`, of a text, and not `Type 0`
    cites_an_axiom: bool,
    /// It fills `G.Given` with two definitions more, each at a ticket of its own, which cite the module `A` of the texts: `tie-good = A.good` and `tie-bad = A.bad`
    /// ([`in_part`]).
    cites: bool,
    /// [`Digs`]
    digs: Digs,
    /// the names under which it gives `G.Given` a tactic; `G.Text.In` gets the first
    tactics: &'static [&'static str],
    /// of those two children, the ones that it does not state, and the ones that it states as not `pub`: no mark says either
    leaves_out: &'static [&'static str],
    not_pub: &'static [&'static str],
    /// whether it also has the text `G.Text.Beside`
    beside: bool,
    /// whether it refuses to fill ([`crate::plugin::Refusal::for_this_run`])
    not_now: bool,
}

/// What more [`Given`] fills `G.Given` with, for [`with_holes`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Digs {
    Nothing,
    /// `dug = ?`, whose name and whose hole stand at tickets of their own
    AHole,
    /// that, and `on-dug = dug`, which is declared at the very ticket of `dug`
    AHoleAndWhatRestsOnIt,
    /// first `first = A.bad`, which rests on another module's hole, and then `dug = ?`, declared at the very ticket of `first`
    WhatRestsOnAHoleAndThenAHole,
}

const IDENTITY: &str = "one identity";
const ITS_TEXTS: [(&str, &str); 2] = [("G.Text", "pub mod In\n"), ("G.Text.In", D)];

impl Given {
    /// `marks`: it states the mark of `G.Given`, as it should.
    fn new(describe: &'static str, marks: bool) -> Given {
        Given {
            describe,
            mark: marks.then_some(IDENTITY),
            mark_of_the_text: None,
            gives_children: true,
            at_hand: true,
            asked: Default::default(),
            cites_an_axiom: false,
            cites: false,
            digs: Digs::Nothing,
            tactics: &[],
            leaves_out: &[],
            not_pub: &[],
            beside: false,
            not_now: false,
        }
    }
}

impl Plugin for Given {
    fn root(&self) -> &str {
        "G"
    }
    fn describe(&self) -> String {
        self.describe.into()
    }
    fn at_hand(&self) -> bool {
        self.at_hand
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        (name != "G.Text" || self.gives_children).then(|| {
            let stated = |module: &&str| !self.leaves_out.contains(module);
            let mut all = Child::among(
                (["G.Given", "G.Text.In"].iter().copied().filter(stated))
                    .chain(self.beside.then_some("G.Text.Beside")),
                name,
            );
            for child in &mut all {
                child.public = !self
                    .not_pub
                    .contains(&format!("{name}.{}", child.name).as_str());
            }
            all
        })
    }
    fn module(&self, name: &str) -> Result<crate::plugin::PluginModule, String> {
        self.asked
            .lock()
            .expect("not poisoned")
            .push(name.to_string());
        let written = crate::plugin::Stretch::at_the_margin("given", crate::span::Handle(0));
        let built = match name {
            "G.Given" => Some(crate::plugin::BuiltModule {
                stretches: vec![written],
                imports: (self.cites_an_axiom.then(|| crate::plugin::BuiltImport {
                    module: "Ax".to_string(),
                    at: crate::span::Handle(0).into(),
                }))
                .into_iter()
                .chain(self.cites.then(|| {
                    let nobody_wrote_it = crate::plugin::StatedAt::Host(crate::span::Handle(1));
                    crate::plugin::BuiltImport::new("A", nobody_wrote_it)
                }))
                .collect(),
                ..Default::default()
            }),
            "G.Text" | "G.Text.In" => None,
            "G.Text.Beside" if self.beside => None,
            _ => return Err(format!("no module {name}")),
        };
        Ok(crate::plugin::PluginModule {
            identity: if built.is_some() {
                IDENTITY.to_string()
            } else {
                String::new()
            },
            built,
            syntax: Vec::new(),
            keeps_its_imports: false,
        })
    }
    fn mark(&self, name: &str) -> Option<String> {
        let mark = match name {
            "G.Given" => self.mark,
            "G.Text" => self.mark_of_the_text,
            _ => None,
        };
        mark.map(str::to_string)
    }
    fn tactics(&self, name: &str) -> Vec<crate::plugin::NamedTactic> {
        let named = |it: &&str| crate::plugin::NamedTactic {
            name: it.to_string(),
            code: Arc::new(super::tactics::of_a_plugin::The),
        };
        let how_many = match name {
            "G.Given" => self.tactics.len(),
            "G.Text.In" => 1,
            _ => 0,
        };
        self.tactics.iter().take(how_many).map(named).collect()
    }
    fn build(
        &self,
        _: &crate::plugin::Bracket<'_>,
        _: &mut crate::plugin::Scope<'_, '_, '_>,
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
        unreachable!("no module has syntax")
    }
    fn format(
        &self,
        _: &crate::plugin::Bracket<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
    ) -> Result<String, crate::plugin::Refusal> {
        unreachable!("no module has syntax")
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: crate::plugin::Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), crate::plugin::Refusal> {
        self.asked
            .lock()
            .expect("not poisoned")
            .push(format!("fill {name}"));
        let at = crate::span::Span::new(0, 5);
        if self.not_now {
            return Err(crate::plugin::Refusal::new(at, "not now").for_this_run());
        }
        let mut g = m.builder().group(&[], &[]);
        let body = match self.cites_an_axiom {
            true => g.global(m.named("Ax", &super::nm("a"))[0].global, at),
            false => g.universe(crate::build::Level::num(0), at),
        };
        let ty = g.universe(crate::build::Level::num(1), at);
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
        let given = names.name(&super::nm(m.written(0)), at)?;
        let out = m.submit(&names, &g.function(given, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        for (nth, cited) in ["good", "bad"]
            .into_iter()
            .enumerate()
            .filter(|_| self.cites)
        {
            let cited_row = m.named("A", &super::nm(cited))[0].global;
            let at = names.place(crate::span::Handle(10 + nth as u32));
            let mut g = m.builder().group(&[], &[]);
            let ty = g.universe(crate::build::Level::num(1), at);
            let body = g.global(cited_row, at);
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&super::nm(&format!("tie-{cited}")), "this test", at)?;
            // (what becomes of it is the report's to say)
            m.submit(&names, &g.function(name, ty)?);
        }
        if self.digs != Digs::Nothing {
            let (at, at_the_hole) = (
                names.place(crate::span::Handle(20)),
                names.place(crate::span::Handle(21)),
            );
            if self.digs == Digs::WhatRestsOnAHoleAndThenAHole {
                let cited = m.named("A", &super::nm("bad"))[0].global;
                let mut g = m.builder().group(&[], &[]);
                let ty = g.universe(crate::build::Level::num(1), at);
                let body = g.global(cited, at);
                g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
                let name = names.given(&super::nm("first"), "this test", at)?;
                m.submit(&names, &g.function(name, ty)?);
            }
            let mut g = m.builder().group(&[], &[]);
            let ty = g.universe(crate::build::Level::num(1), at);
            let body = g.hole(None, None, at_the_hole);
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&super::nm("dug"), "this test", at)?;
            let dug = m.submit(&names, &g.function(name, ty)?).minted[0].1;
            if self.digs == Digs::AHoleAndWhatRestsOnIt {
                let mut g = m.builder().group(&[], &[]);
                let ty = g.universe(crate::build::Level::num(1), at);
                let body = g.global(dug, at);
                g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
                let name = names.given(&super::nm("on-dug"), "this test", at)?;
                m.submit(&names, &g.function(name, ty)?);
            }
        }
        Ok(())
    }
}

/// A text that names the plug-in's definition by its whole path.
const USES_GIVEN: &str = "pub u : Type 1\nu = G.Given.given\n";

// ------------------------------------------------------------------------------------------------ four modules

const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = s z\n";
/// [`A`] with another `x`: what is proved of the old one is false of this one.
const A_OTHER: &str =
    "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n";
const B: &str = "from A use N, x\n\nabbrev pub y : N\ny = x\n";
/// It is true while `A.x` is `s z`.
const C: &str = "from A use N, z, s\nfrom B use y\n\npub p : Id N y (s z)\np = refl\n";
const D: &str = "pub data U : Type 0 where\n  u : U\n";
const FOUR: [&str; 4] = ["A", "B", "C", "D"];

fn four(test: &str) -> World {
    World::memory(test, &[("A", A), ("B", B), ("C", C), ("D", D)])
}

/// antt looks up by its name what a header brings as `Path`. Its statement needs a text three imports down, which is opened for it: the check does not start over.
#[test]
fn a_path_that_the_header_brings_opens_what_its_statement_needs() {
    let top = "from P3 use Path\n\npub t : Type 1\nt = Type 0\n";
    let path = "from P1 use Mid\n\nabbrev pub Path : Mid → Type 1\nPath _ = Type 0\n";
    let texts = [
        ("P0", "pub data Q : Type 0 where\n  q : Q\n"),
        ("P1", "from P0 use Q\n\nabbrev pub Mid : Type 0\nMid = Q\n"),
        ("P2", path),
        ("P3", "pub from P2 use Path\n"),
        ("Top", top),
    ];
    let mut w = World::memory("brought-path", &texts);
    let roots = texts.map(|(name, _)| name);
    w.settle(&roots);
    w.set("Top", &format!("{top}-- a comment\n"));
    assert!(w.run_under(&roots, plainly).first_attempt.is_none());
}

/// A text that passes another on waits like any other: `Face` is opened only when an item of it is needed, and then with the text that its row denotes.
#[test]
fn a_text_with_a_row_for_another_text_is_opened_late() {
    let texts = [
        ("Low", D),
        (
            "Face",
            "pub use Low as R\n\npub data F : Type 0 where\n  f : F\n",
        ),
        (
            "Mid",
            "from Face use F, f\n\npub m : F\nm = f\n\npub n : Type 1\nn = Type 0\n",
        ),
        ("Top", "from Mid use n\n"),
    ];
    let mut w = World::memory("late-rows", &texts);
    let roots = texts.map(|(name, _)| name);
    w.settle(&roots);
    for (top, opened) in [
        ("t : Type 1\nt = Mid.n\n", false),
        ("t : Type 1\nt = let it = Mid.m in Type 0\n", true),
    ] {
        w.set("Top", top);
        let c = w.run_under(&roots, plainly);
        assert!(c.accepted() && c.first_attempt.is_none());
        let came = ["Low", "Face"].map(|name| of(&told(&c), name) == Loaded);
        assert_eq!(came, [opened; 2]);
    }
}

/// One that passes a plug-in's module on is opened at once: that table wants what only the graph knows.
#[test]
fn a_text_with_a_row_for_a_plugins_module_does_not_wait() {
    let texts = [
        (
            "Face",
            "pub use G.Given as R\n\npub data F : Type 0 where\n",
        ),
        ("Mid", "from Face use F\n\npub n : Type 0\nn = F\n"),
        ("Top", "from Mid use n\n"),
    ];
    let mut w = World::plugged("late-rows-plugged", &texts, Given::new("version 1", true));
    let roots = ["G.Given", "Face", "Mid", "Top"];
    w.settle(&roots);
    w.set("Top", "from Mid use n\n-- a comment\n");
    assert_eq!(of(&w.run(&roots), "Face"), Loaded);
}

/// The road from an empty cache directory. The first run makes every module from its source, and makes each a line from the head of the file that it has just written. From the
/// second run on every root stands. A standing root's report has the counts of its checked file and says where the file lies, and the answer lists its imports. ([`World::run`] holds the order, the counts and the imports to the road without the record. They are written out here once.)
#[test]
fn from_the_second_run_on_every_root_stands() {
    let w = four("road");
    assert_eq!(w.run(&FOUR), all(&FOUR, Made));
    for _ in 0..3 {
        let later = w.run_under(&FOUR, plainly);
        assert_eq!(told(&later), all(&FOUR, Stands));
        for (m, declared) in later.modules.iter().zip([2, 1, 1, 1]) {
            assert!(
                matches!(m.origin, ModuleOrigin::Artifact { declarations, items, .. }
                    if declarations == declared && items >= declared),
                "{}: {:?}",
                m.name,
                m.origin
            );
            assert_eq!(m.checked_file, CheckedFile::Held(Validity::StandsAsJudged));
            assert_eq!(m.checked_file_at, Some(w.cache(WITH).path_of(&m.name)));
            assert!(
                m.decls.is_empty() && m.stopped.is_none() && m.accepted(),
                "{m:?}"
            );
        }
        let listed = [
            ("A", vec![]),
            ("B", vec!["A"]),
            ("C", vec!["A", "B"]),
            ("D", vec![]),
        ];
        let listed = listed.map(|(name, its)| {
            (
                name.to_string(),
                its.into_iter().map(String::from).collect(),
            )
        });
        assert_eq!(imports(&later), BTreeMap::from(listed));
        assert_eq!(later.sources_parsed, 0);
        assert!(later.accepted());
    }
}

/// After an edit, the roots that are visited are those that read something which has moved, and those that a visited module reaches. The rest stand. A module that the edit makes false is
/// refused in the first run after the edit, and is accepted again in the first run after the edit is undone.
#[test]
fn an_edit_unseats_what_read_it_and_nothing_else() {
    let mut w = four("edits");
    w.settle(&FOUR);
    // a leaf: nothing imports C. C's check reaches A and B, so they are visited too
    w.set("C", &format!("{C}-- a comment\n"));
    let said = w.run(&FOUR);
    assert!(kept(of(&said, "A")) && kept(of(&said, "B")), "{said:?}");
    assert_eq!((of(&said, "C"), of(&said, "D")), (Made, Stands), "{said:?}");
    w.settle(&FOUR);
    // the bottom, and C stays true
    w.set("A", &format!("{A}\nabbrev pub more : N\nmore = z\n"));
    let said = w.run(&FOUR);
    assert_eq!((of(&said, "A"), of(&said, "D")), (Made, Stands), "{said:?}");
    assert_eq!((of(&said, "B"), of(&said, "C")), (Stands, Stands));
    w.settle(&FOUR);
    // the bottom, and C becomes false
    w.set("A", A_OTHER);
    let said = w.run(&FOUR);
    assert_eq!(
        (of(&said, "C"), of(&said, "D")),
        (Refused, Stands),
        "{said:?}"
    );
    // (a refused module has no checked file, so it has no line, and it is visited in every run)
    for _ in 0..3 {
        assert_eq!(of(&w.run(&FOUR), "C"), Refused);
    }
    w.set("A", A);
    assert_eq!(of(&w.run(&FOUR), "C"), Made);
    w.settle(&FOUR);
}

/// `f` gets its kept clauses, and its type and body stay. `rw` then reads the call otherwise, in a module beside `f`'s and in its parent.
#[test]
fn kept_clauses_that_come_unseat_who_asked_for_them() {
    let f = |last: &str| {
        format!(
            "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev idle : N\nidle = z\n\nabbrev pub f : N → N → N\nf z m = m\nf (s n) z = n\nf (s n) (s k) = s ({last})\n"
        )
    };
    let h = "from R.A use N, s, f\n\nh : (Q : N → N → Type 0) (a m b : N) (e : Prim.Path N (s a) b) (t : Q b (f (s (s a)) (s m))) → Q (s a) (f (s (s a)) (s m))\nh Q a m b e t = rw e t\n";
    let (parent, before) = (format!("pub mod A\n{h}"), f("unfold idle in f n k"));
    let texts = [("R", &*parent), ("R.A", &*before), ("B", h)];
    let mut w = World::memory("kept-clauses", &texts);
    w.settle(&["R", "B"]);
    w.set("R.A", &f("f n k"));
    let said = w.run(&["R", "B"]);
    assert_eq!((of(&said, "R"), of(&said, "B")), (Refused, Refused));
}

// ------------------------------------------------------------------------------------------------ each line stands by itself

/// The story of the three tests below. `m` uses a module that `edit` gives a text under which `m` checks (true) or does not (false). Between the edit and the run over `every` root there are
/// other runs over the same cache directory, `aside`, which judge the edited module and not `m`.
///
/// EACH LINE STANDS BY ITSELF: it holds a hash of all that its module reaches, as its own judge saw that. So it does not matter who has written the other lines since. The runs
/// aside renew the edited module's line, so that every module's own mark is that of its line, and `m` still does not stand: nobody has judged it over the new text.
///
/// The story is told twice: plainly, and with the edit undone and made again in between, each time with the runs aside. After the edit is undone `m` is accepted.
fn judged_aside(
    w: &mut World,
    every: &[&str],
    m: &str,
    edit: &dyn Fn(&mut World, bool),
    aside: &dyn Fn(&mut World),
) {
    w.settle(every);
    edit(w, false);
    aside(w);
    assert_eq!(of(&w.run(every), m), Refused, "plainly");
    edit(w, true);
    w.settle(every);
    edit(w, false);
    aside(w);
    edit(w, true);
    aside(w);
    assert_ne!(of(&w.run(every), m), Refused, "the edit is undone");
    edit(w, false);
    aside(w);
    assert_eq!(of(&w.run(every), m), Refused, "the edit is made again");
}

/// It is true while `A.x` is `s z`.
const M: &str = "from A use N, z, s, x\n\npub holds : Id N x (s z)\nholds = refl\n";

fn edit_a(w: &mut World, good: bool) {
    w.set("A", if good { A } else { A_OTHER });
}

/// [`judged_aside`], where the run aside is asked for the edited module alone: a file checked by itself.
#[test]
fn a_run_for_the_edited_module_alone_does_not_let_its_user_stand() {
    let mut w = World::memory("alone", &[("A", A), ("M", M), ("D", D)]);
    judged_aside(&mut w, &["A", "M", "D"], "M", &edit_a, &|w| {
        w.run(&["A"]);
    });
}

/// [`judged_aside`], where two sets of roots that overlap are checked in turn. The first set has the edited module and not its user. The second has the user and not the edited
/// module, so the user must be refused there already: [`World::run`] holds each run to a fresh one.
#[test]
fn two_overlapping_sets_of_roots_do_not_let_a_user_stand() {
    let mut w = World::memory("sets", &[("A", A), ("B", B), ("M", M), ("D", D)]);
    judged_aside(&mut w, &["A", "B", "M", "D"], "M", &edit_a, &|w| {
        w.run(&["A", "B"]);
        w.run(&["B", "M"]);
    });
    // the same, and the second set does not have the user either
    let mut w = World::memory("sets-2", &[("A", A), ("B", B), ("M", M), ("D", D)]);
    judged_aside(&mut w, &["A", "B", "M", "D"], "M", &edit_a, &|w| {
        w.run(&["A", "B"]);
        w.run(&["B", "D"]);
    });
}

/// [`judged_aside`], where the run aside is another project's, over the same cache directory. Both projects have a library `p` with a module `p.A` of the same text.
#[test]
fn another_project_over_the_same_directory_does_not_let_a_user_stand() {
    let project = r#"{"name":"p"}"#;
    let mut w = World::disk(
        "projects",
        "one/antt-project.json",
        "p",
        &[
            ("one/antt-project.json", project),
            ("one/src/Lib.antt", "pub mod A\npub mod M\n"),
            ("one/src/A.antt", A),
            ("one/src/M.antt", &M.replace("from A ", "from p.A ")),
            ("two/antt-project.json", project),
            ("two/src/Lib.antt", "pub mod A\n"),
            ("two/src/A.antt", A),
        ],
    );
    let edit = |w: &mut World, good: bool| {
        for path in ["one/src/A.antt", "two/src/A.antt"] {
            w.set(path, if good { A } else { A_OTHER });
        }
    };
    judged_aside(&mut w, &["p", "p.A", "p.M"], "p.M", &edit, &|w| {
        w.go_by("two/antt-project.json");
        w.run(&["p.A"]);
        w.go_by("one/antt-project.json");
    });
}

// ------------------------------------------------------------------------------------------------ whether a module can be had

/// A module is refused if a child that one of its `mod` lines declares cannot be had. Whether it can be had stands in no text: here the child's text goes, and neither the parent's
/// text, nor any import's, nor any `mod` line moves. So a line keeps the declared children, and its module stands only if each of them can still be had. The same one level down:
/// the module that imports the parent does not stand either.
#[test]
fn a_declared_child_whose_text_goes_unseats_its_parent() {
    let child = "pub c : Type 1\nc = Type 0\n";
    let parent = "mod C\n\npub two : Type 1\ntwo = Type 0\n";
    let mut w = World::memory("child", &[("M", parent), ("M.C", child), ("D", D)]);
    w.settle(&["M", "M.C", "D"]);
    w.remove("M.C");
    assert_eq!(w.run(&["M", "D"]), these(&[("M", Refused), ("D", Stands)]));
    // (and where the caller still names the child)
    let said = w.run(&["M", "M.C", "D"]);
    assert_eq!(
        (of(&said, "M"), of(&said, "M.C"), of(&said, "D")),
        (Refused, Refused, Stands)
    );
    w.set("M.C", child);
    w.settle(&["M", "M.C", "D"]);

    let user = "from M use two\n\npub three : Type 1\nthree = two\n";
    let texts = [("M", parent), ("M.C", child), ("User", user), ("D", D)];
    let mut w = World::memory("child-below", &texts);
    w.settle(&["M", "M.C", "User", "D"]);
    w.remove("M.C");
    let said = w.run(&["M", "User", "D"]);
    assert_eq!(
        said,
        these(&[("M", Refused), ("User", Refused), ("D", Stands)])
    );
}

/// No folder of modules may be a symbolic link. Here the folder `src/M` becomes a link to the same folder elsewhere, so every text reads the same as before, and yet `p.M.C` can no longer be
/// had, and `p.N`, which uses it, is refused. So a module has a mark only where the resolver says that the module can be had, which is more than that its file can be read.
#[cfg(unix)]
#[test]
fn a_folder_of_modules_that_becomes_a_link_unseats_what_reaches_into_it() {
    let w = World::disk(
        "link",
        "antt-project.json",
        "p",
        &[
            ("antt-project.json", r#"{"name":"p"}"#),
            ("src/Lib.antt", "pub mod M\npub mod N\n"),
            ("src/M.antt", "pub mod C\n"),
            ("src/M/C.antt", "pub c : Type 1\nc = Type 0\n"),
            ("src/N.antt", "from p.M.C use c\n\npub n : Type 1\nn = c\n"),
        ],
    );
    w.settle(&["p.N"]);
    std::fs::create_dir_all(w.at("out")).expect("made");
    std::fs::rename(w.at("src/M"), w.at("out/M")).expect("moved");
    std::os::unix::fs::symlink("../out/M", w.at("src/M")).expect("linked");
    let through_the_link = std::fs::read_to_string(w.at("src/M/C.antt")).expect("it reads");
    assert!(through_the_link.starts_with("pub c"));
    assert_eq!(w.run(&["p.N"]), these(&[("p.N", Refused)]));
}

// ------------------------------------------------------------------------------------------------ plug-ins

/// Which code made a module is part of what the module is: its checked file and its report name [`Plugin::describe`]. Here a plug-in comes back with another description under
/// the same identity and the same mark. Its module does not stand, and the report names the new description. So too for a plug-in that states no mark.
#[test]
fn a_plugin_that_describes_itself_otherwise_unseats_its_module() {
    for marks in [true, false] {
        let test = if marks { "describe-marked" } else { "describe" };
        let roots = ["G.Given", "User"];
        let mut w = World::plugged(
            test,
            &[("User", USES_GIVEN)],
            Given::new("version 1", marks),
        );
        w.settle(&roots);
        let Texts::Plugged(_, plugin) = &mut w.texts else {
            unreachable!()
        };
        plugin.describe = "version 2";
        let c = w.run_under(&roots, plainly);
        assert_eq!(of(&told(&c), "G.Given"), Made, "{marks}");
        let by = |c: &LibraryChecked| {
            let said = c.module("G.Given").expect("reported").plugin.clone();
            said.and_then(|it| it.by).expect("a plug-in's")
        };
        assert_eq!(by(&c), "version 2");
        w.settle(&roots);
        assert_eq!(by(&w.run_under(&roots, plainly)), "version 2");
    }
}

/// What the mark is for: a plug-in that states one is not asked for a module that stands. The report still says which plug-in is behind the module. A plug-in that states none is
/// asked for the module, which is hashed, and the module stands all the same.
#[test]
fn a_plugin_that_states_a_mark_is_not_asked_for_a_module_that_stands() {
    for marks in [true, false] {
        let test = if marks { "marked" } else { "unmarked" };
        let (roots, plugin) = (["G.Given", "User"], Given::new("this test", marks));
        let asked = Arc::clone(&plugin.asked);
        let w = World::plugged(test, &[("User", USES_GIVEN)], plugin);
        w.settle(&roots);
        asked.lock().expect("not poisoned").clear();
        let c = w.with_the_record(&roots, plainly).checked;
        assert_eq!(told(&c), all(&roots, Stands), "{marks}");
        let asked = asked.lock().expect("not poisoned").clone();
        match marks {
            true => assert!(asked.is_empty(), "{asked:?}"),
            false => assert!(asked.contains(&"G.Given".to_string()), "{asked:?}"),
        }
        let said = c.module("G.Given").expect("reported").plugin.as_ref();
        let by = said.and_then(|it| it.by.as_deref());
        assert_eq!(by, Some("this test"), "{marks}");
        assert_eq!(c.plugins().len(), 1, "{marks}");
    }
}

/// Nor is it asked for one that rests on an axiom: the module's line has the list, which needs no text.
#[test]
fn a_plugin_is_not_asked_for_a_module_that_stands_and_rests_on_an_axiom() {
    let plugin = Given {
        cites_an_axiom: true,
        ..Given::new("this test", true)
    };
    let (roots, asked) = (["Ax", "G.Given"], Arc::clone(&plugin.asked));
    let w = World::plugged("cites", &[("Ax", "axiom pub a : Type 1\n")], plugin);
    w.settle(&roots);
    asked.lock().expect("not poisoned").clear();
    let c = w.with_the_record(&roots, plainly).checked;
    assert_eq!(told(&c), all(&roots, Stands));
    assert_eq!(*asked.lock().expect("not poisoned"), [""; 0]);
    let rests_on = &c.module("G.Given").expect("reported").rests_on;
    assert_eq!(
        rests_on.iter().map(|a| a.whole_name()).collect::<Vec<_>>(),
        ["Ax.a"]
    );
}

/// A mark is the very string that the plug-in states as the module's identity, and is stated only for a module that the plug-in makes ([`Plugin::mark`]). antt can hold a plug-in to that
/// whenever it has the module in hand. A module whose mark is another string, or a text with a mark, gets no line, so it never stands, and neither does what imports it.
#[test]
fn a_mark_that_is_not_what_a_mark_is_to_be_lets_nothing_stand() {
    let wrong = Given {
        mark: Some("another string"),
        ..Given::new("this test", true)
    };
    let w = World::plugged("mark-other", &[("User", USES_GIVEN)], wrong);
    for run in 1..=3 {
        let said = w.run(&["G.Given", "User"]);
        assert!(
            said.iter().all(|(_, how)| *how != Stands),
            "run {run}: {said:?}"
        );
    }
    for mark_of_the_text in [None, Some("a mark")] {
        let plugin = Given {
            mark_of_the_text,
            ..Given::new("this test", true)
        };
        let test = if mark_of_the_text.is_some() {
            "mark-of-a-text"
