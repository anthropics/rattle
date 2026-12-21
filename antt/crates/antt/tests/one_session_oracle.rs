// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one-session oracle.
//!
//! `antt check DIR` checks all the libraries of a project in ONE session (`antt_elab::session::check_project`).
//! THE CONTRACT: what it says of each module, and what it leaves in the cache directory, byte for byte,
//! is what a check of each library by itself says and leaves, dependencies first, each in a session of its own
//! (`check_library`), which is how `antt check DIR` worked before.
//!
//! Each tree goes through [`LEGS`], both ways, each way over a cache directory of its own. The one session is run on one
//! thread and again on four.
//!
//! These checks may leave modules unopened, and then read of a cached file its head alone. So the
//! check in one process is also held to two more: one that opens everything and reads every file whole (the same reports
//! and cache bytes), and one with no cache at all (the same verdicts and errors).
//!
//! UNDER A NATIVE EXTENSION two of the made-up trees go through the same again with `nat` enabled, and
//! two more that are made for it ([`project_with_natives`]). There a module may be left unopened as without an extension.
//! One leg changes a native value that other modules read. And once that is put back the
//! extension is taken away over the cache that was filled with it, put back, and enabled over a cache that was filled without it.
//!
//! `ANTT_BOTH_WAYS`, a list of folders with a colon between them, adds trees to those of the repository. It is for the large
//! ones, with `cargo test --release`. Such a tree is edited where it lies, and put back: its project file may list
//! libraries beside it. One that is written `nat=FOLDER` is checked with that extension enabled.
//!
//! A program of its own, not a libtest harness: its cases run one after another, each on many threads.

mod common;

#[path = "common/seen.rs"]
mod seen;

use antt_elab::session::{ModuleReport, Threads};
use antt_terms::native::{NativeRegistry, NativeSet};
use seen::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

type Stack = antt_terms::StackBudget;

/// [`seen::files_of`] without the records of what was judged. Such a file goes by the session's shape: which library is the session's own stands in its key, and in what a
/// line says of a module's library; and a check that opens everything makes none. So the roads of this oracle are not to leave it alike. (`schedule_oracle.rs` holds it to the same bytes
/// at every number of jobs, and antt-elab's `tests/standing.rs` in two directories.)
fn files_of(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut all = seen::files_of(dir);
    all.remove("judged");
    all.remove("judged-with-holes");
    all
}

/// By module: its verdict, its axioms and its header's warnings ([`stands`]); and, if this run elaborated it, how it stopped and every field of every
/// declaration's report but the two wall-clock counters and what says where a declaration came from.
type Said = BTreeMap<String, (String, Option<String>)>;

/// A module's verdict, the axioms that it declares as the run's list has them ([`antt_elab::session::axioms_of`]), those that it rests on, and what its header is
/// warned of beside unused leaves. A run says all four of every module, also of one that it loaded or left unopened.
fn stands(m: &ModuleReport) -> String {
    let axioms = antt_elab::session::axioms_of(std::slice::from_ref(m));
    let axioms: Vec<String> = axioms.iter().map(|a| a.whole_name()).collect();
    format!(
        "{}, axioms {axioms:?}, rests on {:?}, warned of {:?},",
        m.verdict().name(),
        m.rests_on,
        m.header_warnings
    )
}

fn said_of(m: &ModuleReport) -> (String, Option<String>) {
    let decls = m.decls.iter().map(|d| {
        let mut d = d.clone();
        (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
        (d.reused, d.record) = (false, antt_elab::session::RecordUse::NotAsked);
        format!("{d:?}")
    });
    let elaborated = m.origin.taken_from_its_file().is_none();
    let report = || {
        format!(
            "stopped {:?}\n{}",
            m.stopped,
            decls.collect::<Vec<_>>().join("\n")
        )
    };
    (stands(m) + &refusals(m), elaborated.then(report))
}

/// What a run says of a module's own refusals, also where the record of what was judged kept them.
fn refusals(m: &ModuleReport) -> String {
    (m.decls.iter())
        .filter(|d| d.blame() != antt_elab::session::Blame::Nobody && !d.assumed)
        .map(|d| format!("{REFUSED} {} {:?} {:?}", d.name, d.status, d.errors))
        .collect()
}

const REFUSED: &str = "\nrefused:";

/// Of a library: its name, the files under its source root that are no modules, each with why, and the names of the
/// modules reported for it.
type OfALibrary = (String, Vec<(PathBuf, String)>, Vec<String>);

/// What a way of checking showed: of each library, in the order checked, and of each module.
struct Shown {
    libraries: Vec<OfALibrary>,
    said: Said,
    /// by module: its verdict, its axioms and its header's warnings; and, if this run elaborated it, how it stopped and each declaration's name,
    /// status and errors. What a check over a cache has in common with one that has none ([`differs_from_fresh`])
    verdicts: Said,
}

fn verdicts_of(m: &ModuleReport) -> (String, Option<String>) {
    let decls = (m.decls.iter()).map(|d| format!("{} {:?} {:?}", d.name, d.status, d.errors));
    let elaborated = m.origin.taken_from_its_file().is_none();
    let report = || {
        format!(
            "stopped {:?}\n{}",
            m.stopped,
            decls.collect::<Vec<_>>().join("\n")
        )
    };
    (stands(m) + &refusals(m), elaborated.then(report))
}

/// How a tree is checked: on which stack, whether holes are allowed, which native extensions are enabled.
#[derive(Clone, Copy)]
struct How {
    stack: Stack,
    holes: bool,
    natives: NativeSet,
}

impl How {
    fn options(self, cache: Option<&Path>) -> antt_elab::session::CheckOptions {
        antt_elab::session::CheckOptions {
            // (as `antt check DIR` asks)
            session_wanted: false,
            natives: self.natives,
            ..options(self.stack, cache.map(|dir| (dir, 1)), self.holes)
        }
    }
}

/// Each library by itself, dependencies first. Of a module, what its OWN library's session says.
fn apart(project: &antt_elab::project::Project, how: How, cache: &Path) -> Shown {
    let (mut libraries, mut said) = (Vec::new(), Said::new());
    for lib in project.check_order() {
        let checked = antt_elab::session::check_library(project, lib, how.options(Some(cache)))
            .expect("a session");
        internal::none(internal::in_library(&checked));
        said.extend(checked.own_modules().map(|m| (m.name.clone(), said_of(m))));
        let mut names: Vec<String> = checked.modules.iter().map(|m| m.name.clone()).collect();
        names.sort();
        libraries.push((project.libraries[lib].name.clone(), checked.unusable, names));
    }
    Shown {
        libraries,
        said,
        verdicts: Said::new(),
    }
}

/// All in one session, under `opts`.
fn together(
    project: &antt_elab::project::Project,
    opts: antt_elab::session::CheckOptions,
    jobs: Option<usize>,
) -> Shown {
    let opts = antt_elab::session::CheckOptions {
        places: jobs.map(|jobs| std::sync::Arc::new(Threads::new(jobs, || None).lending()) as _),
        ..opts
    };
    let checked = antt_elab::session::check_project(project, &project.check_order(), opts)
        .expect("a session");
    assert!(checked.unlisted.is_none(), "{:?}", checked.unlisted);
    internal::none(internal::in_library(&checked.session));
    let modules = &checked.session.modules;
    let libraries = (checked.libraries.into_iter())
        .map(|part| {
            let mut names: Vec<String> =
                (part.modules.iter().map(|&at| modules[at].name.clone())).collect();
            names.sort();
            let name = project.libraries[part.library].name.clone();
            (name, part.unusable, names)
        })
        .collect();
    Shown {
        libraries,
        said: modules
            .iter()
            .map(|m| (m.name.clone(), said_of(m)))
            .collect(),
        verdicts: modules
            .iter()
            .map(|m| (m.name.clone(), verdicts_of(m)))
            .collect(),
    }
}

/// The first difference between two ways of checking, which `ways` names.
fn differ(a: &Shown, b: &Shown, ways: (&str, &str)) -> Option<String> {
    let (first, second) = ways;
    if let Some((x, y)) = (a.libraries.iter().zip(&b.libraries)).find(|(x, y)| x != y) {
        return Some(format!("of a library, {first}: {x:?}\n{second}: {y:?}"));
    }
    if !a.said.keys().eq(b.said.keys()) {
        let (x, y): (Vec<_>, Vec<_>) = (a.said.keys().collect(), b.said.keys().collect());
        return Some(format!("other modules: {x:?}\nagainst {y:?}"));
    }
    (a.said.iter().zip(b.said.values())).find_map(|((name, x), y)| {
        if x.0 != y.0 {
            return Some(format!("{name}: {} {first}; {} {second}", x.0, y.0));
        }
        // (Which modules a run elaborates is compared too: both ways go over caches that hold the same. But whether refusals are kept goes by the record.)
        let kept = x.0.contains(REFUSED) && x.1.is_none() != y.1.is_none();
        if x.1 != y.1 && !kept {
            let spell = |s: &Option<String>| s.clone().unwrap_or_else(|| "(not elaborated)".into());
            let (x, y) = (spell(&x.1), spell(&y.1));
            let (x, y) = from_the_difference(&x, &y);
            return Some(format!("{name}: {first} …{x}\n{second} …{y}"));
        }
        None
    })
}

/// The first difference between a check with no cache and one over a cache: in a module's verdict, its axioms and its header's warnings, and, of a module
/// that both elaborated, in how it stopped and in each declaration's name, status and errors. (Steps are not held: a
/// group that is installed from its record states the steps of the run that recorded it.)
fn differs_from_fresh(fresh: &Shown, cached: &Shown) -> Option<String> {
    let (fresh, cached) = (&fresh.verdicts, &cached.verdicts);
    if !fresh.keys().eq(cached.keys()) {
        return Some("other modules with no cache than over one".into());
    }
    (fresh.iter().zip(cached.values())).find_map(|((name, x), y)| match (&x.1, &y.1) {
        _ if x.0 != y.0 => Some(format!("{name}: {} with no cache; {} over one", x.0, y.0)),
        (Some(x), Some(y)) if x != y => {
            let (x, y) = from_the_difference(x, y);
            Some(format!("{name}: with no cache …{x}\nover one …{y}"))
        }
        _ => None,
    })
}

/// A project of three libraries for a run under `nat`, written under the temporary directory afresh. `base.Sums` has a
/// native sum that nothing in its own module holds to a value ([`TELLING`]); `base.Pins` and `mid.Over` do, by native
/// answers. `base.Plain` imports no extension. `mid.Over` imports the extension and `base.Sums`; `mid.Beside` reaches a
/// module that imports the extension and imports none itself. `top.All` reaches both of `mid`'s. With `wrong`, `top.Wrong` states a
/// sum that is false but in the leg "a value changed". So no run finds a cached file that holds for it: each elaborates it, and
/// first opens what it reaches. Without it a run with nothing changed opens nothing: only there does a fault show that lets
/// a file be LEFT which should not be taken.
fn project_with_natives(tag: &str, wrong: bool) -> PathBuf {
    let root =
        std::env::temp_dir().join(format!("antt-{tag}-natives-{wrong}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let nat = "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌, ◌*◌ as ◌*ᴺ◌\n";
    for (file, text) in [
        (
            "antt-project.json",
            r#"{"name": "top", "src": "top", "mounts": {"mid": "mid", "base": "base"}}"#
                .to_string(),
        ),
        (
            "mid/antt-project.json",
            r#"{"name": "mid", "src": ".", "mounts": {"base": "../base"}}"#.to_string(),
        ),
        (
            "base/antt-project.json",
            r#"{"name": "base", "src": "."}"#.to_string(),
        ),
        (
            "base/Sums.antt",
            format!("{nat}\nabbrev pub five : ℕᴺ\nfive = 2 +ᴺ 3\n"),
        ),
        (
            "base/Pins.antt",
            format!("{nat}from base.Sums use five\n\nabbrev pub sum : Id ℕᴺ five 5\nsum = refl\n"),
        ),
        (
            "base/Plain.antt",
            "abbrev pub p : Type 1\np = Type 0\n".to_string(),
        ),
        (
            "mid/Over.antt",
            format!(
                "{nat}from base.Sums use five\n\nabbrev pub ten : Id ℕᴺ (five +ᴺ five) 10\nten = refl\n\nabbrev pub big : Id ℕᴺ (100000 *ᴺ 100000) 10000000000\nbig = refl\n"
            ),
        ),
        (
            "mid/Beside.antt",
            "use base.Sums\nfrom base.Plain use p\n\nabbrev pub q : Type 1\nq = p\n".to_string(),
        ),
        (
            "top/All.antt",
            "use mid.Over\nfrom mid.Beside use q\n\nabbrev pub r : Type 1\nr = q\n".to_string(),
        ),
        (
            "top/Wrong.antt",
            format!("{nat}from base.Sums use five\n\nabbrev wrong : Id ℕᴺ five 6\nwrong = refl\n"),
        ),
    ] {
        if file == "top/Wrong.antt" && !wrong {
            continue;
        }
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        common::write(path, text).expect("written");
    }
    root
}

/// A project of five libraries, written under the temporary directory afresh, with the shapes that one session first
/// puts into one kernel. `one` and `two` both rest on `base` and not on each other, and each has a `Util` of its own. `top`
/// rests on all three. `solo` rests on nothing, and has a `Util` too. `two.Peek` imports `one.Util`, which `two` does not
/// declare: it is refused, though the session holds that module. In `one.Uses`, which of `a` and `b` conversion unfolds first
/// decides how many steps an implicit argument takes to solve. It is `a`, since `one` stands over `base`, though `b`'s module stands
/// higher over what it imports than `a`'s does: so a module's rank must go by its library in the one session too.
fn project_of_five(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("antt-{tag}-five-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for (file, text) in [
        (
            "antt-project.json",
            r#"{"name": "all", "mounts": {"top": "top", "base": "base", "one": "one", "two": "two", "solo": "solo"}}"#,
        ),
        ("src/Lib.antt", ""),
