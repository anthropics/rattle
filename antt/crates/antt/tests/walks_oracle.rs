// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walks oracle.
//!
//! With two places or more (`antt_elab::session::CheckOptions::places`; `-j N`) a library's modules are walked side by side on threads
//! (docs/parallelism.md, "Modules side by side"). THE CONTRACT is the schedule oracle's (tests/schedule_oracle.rs): what is said of a library is what
//! `check_library` says of it on one thread, whatever the schedule.
//!
//! This test goes through the library interface with places that draw from a seed ([`Drawn`]). Under an odd seed the modules' jobs are done on one thread in a drawn order, the same in
//! every run, and a walk's functions share no nodes. Under an even one they run on threads, which sleep a little as they begin, and find room or none by a draw. Under both, bodies are promised at once, and helpers come and
//! go by a draw. Each tree is checked as [`legs`] says, and everything tests/common/seen.rs sees, and the cache directory's files, are compared with one thread's. All but
//! [`Seen::ids`], which go by who did what when.
//!
//! A program of its own, not a libtest harness: its cases run one after another, each on many threads.

mod common;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

#[path = "common/seen.rs"]
mod seen;

use antt_elab::session::{CheckOptions, Places};
use seen::*;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};

/// So many places, and the seed of their draws. `None`: one thread.
type Schedule = Option<(usize, u64)>;

/// `opts` under that schedule. The cases are gone through several times, each time with other draws ([`ROUND`]).
fn under(schedule: Schedule, opts: CheckOptions) -> CheckOptions {
    let drawn = |(jobs, seed): (usize, u64)| -> Arc<dyn Places> {
        let seed = seed + ROUND.get();
        Arc::new(Drawn(seed.into(), jobs.into(), (jobs, seed)))
    };
    CheckOptions {
        places: schedule.map(drawn),
        ..opts
    }
}

/// Places by a draw: the state of the draws, how many are free, and how many there are with the seed.
struct Drawn(AtomicU64, AtomicUsize, (usize, u64));

/// How often there was room for a module beside another that was under way.
static SIDE_BY_SIDE: AtomicUsize = AtomicUsize::new(0);

/// How often a place was taken while a walk had one.
static HELPERS_CAME: AtomicUsize = AtomicUsize::new(0);

impl Drawn {
    fn one_in(&self, so_many: u64) -> bool {
        let next = |x: u64| {
            Some(
                x.wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407),
            )
        };
        let drawn = self.0.try_update(SeqCst, SeqCst, next).expect("always");
        (drawn >> 33).is_multiple_of(so_many)
    }
}

impl Places for Drawn {
    fn jobs(&self) -> usize {
        self.2.0
    }

    fn draws(&self) -> Option<u64> {
        Some(self.2.1).filter(|seed| seed % 2 == 1)
    }

    fn have_room_beside(&self, _: usize) -> bool {
        let room = !self.one_in(4);
        SIDE_BY_SIDE.fetch_add(usize::from(room), SeqCst);
        room
    }

    fn one_is_idle(&self) -> bool {
        !self.one_in(8) && self.1.load(SeqCst) > 0
    }

    fn one_is_wanted(&self) -> bool {
        if self.one_in(16) {
            std::thread::sleep(std::time::Duration::from_micros(300));
        }
        self.one_in(12)
    }

    fn take(&self) -> Option<usize> {
        if self.one_in(3) {
            std::thread::sleep(std::time::Duration::from_micros(self.0.load(SeqCst) >> 54));
        }
        let one_less = |free: usize| free.checked_sub(1);
        let taken = self.1.try_update(SeqCst, SeqCst, one_less).ok();
        let beside_a_walk = taken.is_some_and(|free| free < self.jobs());
        HELPERS_CAME.fetch_add(usize::from(beside_a_walk), SeqCst);
        taken
    }

    fn give_back(&self, _: usize) {
        self.1.fetch_add(1, SeqCst);
    }

    fn alone_for(&self) -> std::time::Duration {
        std::time::Duration::ZERO
    }
}

type Stack = antt_terms::StackBudget;

/// A leg's name, what it showed, and the cache directory's files after it.
type Leg = (&'static str, Vec<Seen>, BTreeMap<String, Vec<u8>>);

/// What a check told while it ran (`antt_elab::session::Event`): of a module that has begun its name, and of one that is done its name, its library, its
/// origin and its verdict.
type Heard = Vec<(String, Option<Said>)>;
type Said = (
    Option<String>,
    antt_elab::session::ModuleOrigin,
    antt_elab::session::Verdict,
);

thread_local! {
    /// While this is set the checks of this program want nothing of the session, as `antt check` does, so cached modules can be left unopened.
    static NO_SESSION: Cell<bool> = const { Cell::new(false) };
    /// While this is set the checks of this program have no listener. [`main`] sets it for the runs under seed 4, which every tree has: so
    /// what a check says and writes with a listener is held to what it says and writes without, over every tree.
    static NOBODY_LISTENS: Cell<bool> = const { Cell::new(false) };
    /// What is added to the seeds of the cases.
    static ROUND: Cell<u64> = const { Cell::new(0) };
    /// The step limit of the checks of this program, where it is not the default.
    static STEP_LIMIT: Cell<Option<u64>> = const { Cell::new(None) };
}

/// A listener that writes down what it hears.
fn listener() -> (
    antt_elab::session::Progress,
    std::sync::Arc<std::sync::Mutex<Heard>>,
) {
    use antt_elab::session::Event;
    let heard = std::sync::Arc::new(std::sync::Mutex::new(Heard::new()));
    let theirs = std::sync::Arc::clone(&heard);
    let progress = antt_elab::session::Progress::to(move |event| {
        theirs.lock().expect("no call panicked").push(match event {
            Event::Begun { module } => (module.to_string(), None),
            Event::Done {
                module,
                library,
                origin,
                verdict,
                ..
            } => {
                let said = (library.map(str::to_string), origin.clone(), verdict);
                (module.to_string(), Some(said))
            }
            Event::StartsOver => panic!("a check whose caller wants the session starts over"),
        })
    });
    (progress, heard)
}

/// A check of this program has a listener ([`NOBODY_LISTENS`] has the exception), and is held to what it told: that each
/// module is done is told once, with what its report says (in the order of the reports, unless `side_by_side`); and that it has begun is told at most once, before that.
fn held_to_what_was_told(
    heard: &Heard,
    checked: &antt_elab::session::LibraryChecked,
    side_by_side: bool,
) {
    let mut done: Vec<(String, Said)> = (heard.iter())
        .filter_map(|(module, said)| Some((module.clone(), said.clone()?)))
        .collect();
    if side_by_side {
        let reports = || checked.modules.iter().chain(&checked.opened_for_nothing);
        done.sort_by_key(|(module, _)| reports().position(|m| m.name == *module));
    }
    let listed = |of: &[antt_elab::session::ModuleReport]| -> Vec<(String, Said)> {
        let said = |m: &antt_elab::session::ModuleReport| {
            let said = (m.library.clone(), m.origin.clone(), m.verdict());
            (m.name.clone(), said)
        };
        of.iter().map(said).collect()
    };
    let (reported, apart) = (
        listed(&checked.modules),
        listed(&checked.opened_for_nothing),
    );
    let among = |list: &[(String, Said)]| -> Vec<(String, Said)> {
        let of_the_list = |told: &&(String, Said)| list.iter().any(|(module, _)| *module == told.0);
        done.iter().filter(of_the_list).cloned().collect()
    };
    assert_eq!(among(&reported), reported, "what was told, and the reports");
    assert_eq!(among(&apart), apart, "what was told, and the reports apart");
    assert_eq!(done.len(), reported.len() + apart.len());
    for (at, (module, said)) in heard.iter().enumerate() {
        if said.is_none() {
            let later = |(other, said): &(String, Option<Said>)| {
                (other == module).then_some(said.is_some())
            };
            let then: Vec<bool> = heard[at + 1..].iter().filter_map(later).collect();
            assert_eq!(then, [true], "after {module} had begun");
        }
    }
}

/// One check of the libraries of the project at `root`.
fn check(
    root: &Path,
    stack: Stack,
    cache: Option<&Path>,
    schedule: Schedule,
    allow_holes: bool,
) -> Vec<Seen> {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
        .expect("a project file");
    (own_libraries(root, &project).into_iter())
        .map(|lib| {
            let (progress, heard) = listener();
            let mut opts = antt_elab::session::CheckOptions {
                progress: (!NOBODY_LISTENS.get()).then_some(progress),
                ..options(stack, cache.map(|dir| (dir, 1)), allow_holes)
            };
            opts.session_wanted = !NO_SESSION.get();
            opts.limits.max_steps = STEP_LIMIT.get().unwrap_or(opts.limits.max_steps);
            let checked = antt_elab::session::check_library(&project, lib, under(schedule, opts));
            let checked = checked.expect("a session");
            if !NOBODY_LISTENS.get() {
                let heard = heard.lock().expect("no call panicked");
                held_to_what_was_told(&heard, &checked, schedule.is_some());
            }
            internal::none(internal::in_library(&checked));
            seen(&project.libraries[lib].name, &checked)
        })
        .collect()
}

/// Every `.antt` file under `dir`, sorted.
fn sources(dir: &Path) -> Vec<PathBuf> {
    let mut all = Vec::new();
    for e in std::fs::read_dir(dir).expect("a directory").flatten() {
        match e.path() {
            p if p.is_dir() => all.extend(sources(&p)),
            p if p.extension().is_some_and(|x| x == "antt") => all.push(p),
            _ => {}
        }
    }
    all.sort();
    all
}

/// A copy of the tree at `from` under the temporary directory, for [`legs`] to edit.
fn copy_of(from: &Path, n: usize) -> PathBuf {
    fn copy(from: &Path, to: &Path) {
        std::fs::create_dir_all(to).expect("a directory");
        for e in std::fs::read_dir(from).expect("a directory").flatten() {
            let (p, to) = (e.path(), to.join(e.file_name()));
            if p.is_dir() {
                copy(&p, &to);
            } else {
                std::fs::copy(&p, &to).expect("copied");
            }
        }
    }
    let to = std::env::temp_dir().join(format!("antt-walks-tree-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&to);
    copy(from, &to);
    to
}

/// Without a cache; cold; warm; over the same cache directory after every third file has got one more
/// declaration (so that cached modules and modules to elaborate stand mixed; the files are put back
/// afterward); and cold with holes allowed. What each showed, and the cache directory's files after it.
fn legs(root: &Path, stack: Stack, schedule: Schedule) -> Vec<Leg> {
    let dir = std::env::temp_dir().join(format!("antt-walks-oracle-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let plain = check(root, stack, None, schedule, false);
    let mut all = vec![("without a cache", plain, BTreeMap::new())];
    let edited: Vec<(PathBuf, String)> = (sources(root).into_iter().step_by(3))
        .map(|p| (p.clone(), std::fs::read_to_string(&p).expect("text")))
        .collect();
    for leg in ["cold", "warm", "after an edit", "cold, holes allowed"] {
        for (p, text) in &edited {
            let more = "\n\nabbrev oneMoreForTheOracle : Type 1\noneMoreForTheOracle = Type 0\n";
            let more = if leg == "after an edit" { more } else { "" };
            common::write(p, format!("{text}{more}")).expect("written");
        }
        if leg == "cold, holes allowed" {
            let _ = std::fs::remove_dir_all(&dir);
        }
        let seen = check(
            root,
            stack,
            Some(&dir),
            schedule,
            leg == "cold, holes allowed",
        );
        all.push((leg, seen, files_of(&dir)));
    }
    let _ = std::fs::remove_dir_all(&dir);
    all
}

/// The first difference between how the items of two checks came in, their items being the same.
fn ledgers_differ(a: &Seen, b: &Seen) -> Option<String> {
    let other = (by_name(&a.ledger).iter().zip(&by_name(&b.ledger)))
        .find(|((_, x), (_, y))| x != y)
        .map(|((name, x), (_, y))| format!("definition {name} came in as {x}, and here as {y}"));
    let only = |x: &[String], y: &[String]| x.iter().find(|n| !y.contains(n)).cloned();
    let on_trust = || only(&b.on_trust, &a.on_trust).or(only(&a.on_trust, &b.on_trust));
    other.or_else(|| {
        Some(format!(
            "only one of the runs took {} on trust",
            on_trust()?
        ))
    })
}

/// (Modules come in in another order than on one thread.)
fn by_name(list: &Named) -> Named {
    let mut sorted = list.clone();
    sorted.sort();
    sorted
}

/// `modules` without their numbers: one that enters late is numbered when it is fetched.
fn unnumbered(modules: &Named) -> Named {
    let of = |it: &str| match it.split_once(" FileId(") {
        Some((origin, rest)) => origin.to_string() + rest.trim_start_matches(char::is_numeric),
        None => it.to_string(),
    };
    (modules.iter().map(|(name, it)| (name.clone(), of(it)))).collect()
}

/// The first difference between two checks, in words.
fn differ(a: &[Seen], b: &[Seen]) -> Option<String> {
    (a.iter().zip(b)).find_map(|(a, b)| {
        let session = |s: &Seen| vec![("as a whole".to_string(), s.session.clone())];
        let rests_on = |s: &Seen| vec![("as a whole".to_string(), s.rests_on.clone())];
        first_difference("module", &unnumbered(&a.modules), &unnumbered(&b.modules))
            .or_else(|| first_difference("kernel item", &by_name(&a.items), &by_name(&b.items)))
            .or_else(|| ledgers_differ(a, b))
            .or_else(|| first_difference("the session", &session(a), &session(b)))
            .or_else(|| first_difference("what the run rests on", &rests_on(a), &rests_on(b)))
    })
}

/// Over the fixtures that are refused, cold and warm, walks say what one thread says and leave the same files.
fn refusals_are_told_alike(stack: Stack) -> Option<String> {
    let root = antt_root().join("fixtures/surface");
    let dir = std::env::temp_dir().join(format!("antt-walks-refused-{}", std::process::id()));
    let (mine, theirs) = (dir.join("alone"), dir.join("walked"));
    let failure = ["cold", "warm"].into_iter().find_map(|leg| {
        let libraries = [("reject", false), ("report", false), ("report", true)];
        libraries.into_iter().find_map(|(name, holes)| {
            let file = root.join(name).join(antt_elab::project::PROJECT_FILE);
            let project = antt_elab::project::Project::read(&file).expect("a project file");
            let lib = 0;
            let (mine, theirs) = (mine.join(holes.to_string()), theirs.join(holes.to_string()));
            let opts = |cache: &Path| options(stack, Some((cache, 1)), holes);
            let alone = antt_elab::session::check_library(&project, lib, opts(&mine));
            let theirs_under = under(Some((8, 1)), opts(&theirs));
            let said = antt_elab::session::check_library(&project, lib, theirs_under);
            let (alone, said) = (alone.expect("a session"), said.expect("a session"));
            differ(&[seen(name, &alone)], &[seen(name, &said)])
                .or_else(|| compare_files(&files_of(&mine), &files_of(&theirs)))
                .map(|d| format!("refusals, {leg}, library {name}: {d}"))
        })
    });
    let _ = std::fs::remove_dir_all(dir);
    failure
}

/// A new project of the library `t`, with the root that names its modules, in a folder of its own.
fn a_project(tag: &str, modules: &[(&str, String)]) -> PathBuf {
    let root = std::env::temp_dir().join(format!("antt-walks-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let project = r#"{ "name": "t" }"#;
    common::write(root.join(antt_elab::project::PROJECT_FILE), project).expect("written");
    let lines: String = (modules.iter())
        .map(|(name, _)| format!("pub mod {name}\n"))
        .collect();
    common::write(root.join("src/Lib.antt"), lines).expect("written");
    for (name, text) in modules {
        common::write(root.join(format!("src/{name}.antt")), text).expect("written");
    }
    root
}

/// Gives the module `name` of the project at `root` this text.
fn rewrite(root: &Path, name: &str, text: String) {
    common::write(root.join(format!("src/{name}.antt")), text).expect("written");
}

const NUMBERS: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";

/// `v = s a`, where `a` is the `v` of the module `of`.
fn one_above(of: &str) -> String {
    format!("from t.Base use N, s\nfrom t.{of} use v as a\n\nabbrev pub v : N\nv = s a\n")
}

/// `C` and `D` have files that state more steps than the run has, and `U` has a file in part above them. Walks write these files anew as one thread does.
fn files_of_other_limits_are_written_alike(stack: Stack) -> Option<String> {
    let u = "from t.Base use N, z, s\nfrom t.C use v as c\nfrom t.D use v as d\n\nabbrev pub w : N\nw = s c\n\npub r : Id N z (s z)\nr = refl\n";
    let a = "from t.Base use N, z\n\nabbrev pub v : N\nv = z\n";
    let root = a_project(
        "other-limits",
        &[
            ("Base", NUMBERS.to_string()),
            ("A", a.to_string()),
            ("C", one_above("A")),
            ("D", one_above("A")),
            ("U", u.to_string()),
        ],
    );
    let (cache, theirs) = (root.join("cache"), root.join("cache-walked"));
    let both = |limit| {
        STEP_LIMIT.set(limit);
        let alone = check(&root, stack, Some(&cache), None, false);
        let said = check(&root, stack, Some(&theirs), Some((4, 7)), false);
        STEP_LIMIT.set(None);
        (alone, said)
    };
    both(Some(100_000));
    // (C's and D's files now state the default limit, and U's file in part does too)
    rewrite(&root, "C", format!("{}-- edited\n", one_above("A")));
    rewrite(&root, "D", format!("{}-- edited\n", one_above("A")));
    rewrite(&root, "U", format!("{u}-- edited\n"));
    both(None);
    // (A's new item moves nothing that C and D read)
    rewrite(&root, "A", format!("{a}\nabbrev pub more : N\nmore = z\n"));
    let (alone, said) = both(Some(100_000));
    let files = compare_files(&files_of(&cache), &files_of(&theirs));
    let _ = std::fs::remove_dir_all(root);
    (differ(&alone, &said).or(files)).map(|d| format!("files of other limits: {d}"))
}

/// Runs with holes allowed and without go by turns over one directory, between edits beneath the holes and above them. Walks take, make and keep the files at the modules' second places as one
/// thread does.
fn second_places_are_filled_alike(stack: Stack) -> Option<String> {
    let holed = "from t.Base use N, z\n\npub v : N\nv = ?\n\nabbrev pub g : N\ng = z\n";
    let reads = |of: &str| format!("from t.Base use N\nfrom t.{of} use v, g\n\npub w : N\nw = g\n");
    let top = "from t.Base use N\nfrom t.C use v\nfrom t.E use w\n\npub t : N\nt = v\n\npub u : N\nu = w\n";
    let root = a_project(
        "second-places",
        &[
            ("Base", NUMBERS.to_string()),
            ("A", holed.to_string()),
            ("B", holed.to_string()),
            ("C", one_above("A")),
            ("D", one_above("B")),
            ("E", reads("A")),
            ("F", reads("B")),
            ("T", top.to_string()),
        ],
    );
    let (cache, theirs) = (root.join("cache"), root.join("cache-of-walks"));
    let edits = [
        ("T", top.to_string()),
        (
            "Base",
            format!("{NUMBERS}\nabbrev pub more : N\nmore = z\n"),
        ),
        ("T", format!("{top}-- edited\n")),
        ("A", format!("{holed}-- edited\n")),
        ("A", holed.replace('?', "z")),
        ("A", holed.to_string()),
    ];
    let turns = edits.into_iter().zip([true, false].into_iter().cycle());
    let failure = turns.enumerate().find_map(|(at, ((module, text), first))| {
        rewrite(&root, module, text);
        [first, !first, first].into_iter().find_map(|holes| {
            let alone = check(&root, stack, Some(&cache), None, holes);
            let said = check(&root, stack, Some(&theirs), Some((4, 7)), holes);
            let files = compare_files(&files_of(&cache), &files_of(&theirs));
            let differs = differ(&alone, &said).or(files);
            differs.map(|d| format!("second places, edit {at}, holes allowed: {holes}: {d}"))
        })
    });
    let kept = cache.join("without-holes").join("t.C.oantt").is_file();
    let _ = std::fs::remove_dir_all(root);
    failure.or((!kept).then(|| "second places: PREMISE: C has a file there".to_string()))
}

/// `K` read a module through `R`, which no longer goes there: `K`'s file has a `saw` line for a module that `K` does not reach. Such a file is judged by what one
/// thread holds at that place of the order, so `K` waits for its turn. With that module after `K`, where one thread has no file of it yet, it is in already: it is long and edited,
/// so that it is begun first. It is kept from sight.
fn a_file_that_looked_beyond_its_reach_is_judged_in_its_turn(stack: Stack) -> Option<String> {
    let looked_at = "from t.Base use N, z\n\nabbrev pub v : N\nv = z\n";
    let k = "from t.Base use N\nfrom t.R use e\n\nabbrev pub w : N\nw = e\n";
    let passes_on = |seen: &str| format!("pub from t.{seen} use v as e\n");
    let own = "from t.Base use N, z\n\nabbrev pub e : N\ne = z\n".to_string();
    let run = |seen: &str, order: [&str; 4], edit_seen: bool| {
        let text = |name: &str| match name {
            "Base" => NUMBERS.to_string(),
            "R" => passes_on(seen),
            "K" => k.to_string(),
            _ => looked_at.to_string(),
        };
        let modules = order.map(|name| (name, text(name)));
        let root = a_project(&format!("looked-beyond-{seen}"), &modules);
        let (cache, theirs) = (root.join("cache"), root.join("cache-walked"));
        check(&root, stack, Some(&cache), None, false);
        check(&root, stack, Some(&theirs), None, false);
        rewrite(&root, "R", own.clone());
        if edit_seen {
            let long = "-- a long text\n".repeat(1000);
            rewrite(&root, seen, format!("{looked_at}{long}"));
        }
        let alone = check(&root, stack, Some(&cache), None, false);
        let said = check(&root, stack, Some(&theirs), Some((2, 7)), false);
        let files = compare_files(&files_of(&cache), &files_of(&theirs));
        let _ = std::fs::remove_dir_all(root);
        (differ(&alone, &said).or(files)).map(|d| format!("a file that looked at {seen}: {d}"))
    };
    (run("Early", ["Base", "Early", "R", "K"], false))
        .or_else(|| run("Late", ["Base", "R", "K", "Late"], true))
}

/// `H` is edited in a comment, so that what it is made into is what its file showed, and `J` stands on it, with a file that is damaged.
fn a_file_that_holds_after_all_moves_no_order(stack: Stack) -> Option<String> {
    let h = "from t.Base use N, z\n\nabbrev pub v : N\nv = z\n";
    let root = a_project(
        "holds-after-all",
        &[
            ("Base", NUMBERS.to_string()),
            ("H", h.to_string()),
            ("W", h.to_string()),
            ("J", one_above("H")),
            ("T", one_above("J")),
            ("Beside", h.to_string()),
        ],
    );
    let (one, other) = (root.join("cache-one"), root.join("cache-other"));
    check(&root, stack, Some(&one), None, false);
    check(&root, stack, Some(&other), None, false);
    rewrite(&root, "H", format!("{h}-- edited\n"));
    rewrite(&root, "Beside", format!("{h}-- edited\n"));
    for dir in [&one, &other] {
        let path = dir.join("t.J.oantt");
        let mut bytes = std::fs::read(&path).expect("J's cached file");
        let at = bytes.len() - 40;
        bytes[at] ^= 1;
        std::fs::write(&path, &bytes).expect("written");
    }
    let alone = check(&root, stack, Some(&one), None, false);
    let said = check(&root, stack, Some(&other), Some((4, 7)), false);
    let files = compare_files(&files_of(&one), &files_of(&other));
    let _ = std::fs::remove_dir_all(root);
    (differ(&alone, &said).or(files)).map(|d| format!("a file that holds after all: {d}"))
}

/// What every text of [`what_goes_past_a_promise`] stands on.
const PROMISED_OVER: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub rfl : {a : ℕ} → a ≡ a\nrfl {a = a} = λ _. a\n\nunfoldable pub up : ℕ → ℕ\nup zero = zero\nup (suc n) = suc (up n)\n";

/// Texts in which something goes by a declaration that is promised and then refused, or by one further down.
fn what_goes_past_a_promise(stack: Stack) -> Option<String> {
    let refused = "l : (q : ℕ) → up q ≡ q\nl q = rfl\n\n";
    let binds = |mark: &str, x: &str| {
        format!(
            "{mark}w : ℕ → ℕ\nw q = go q\n  where\n    go : ({x} : ℕ) → ℕ\n    go zero = zero\n    go (suc {x}) = {x}\n    same : ({x} : ℕ) → {x} ≡ {x}\n    same {x} = rfl {{a = {x}}}\n\n"
        )
    };
    let hole = "h : ℕ\nh = ?\n\n";
    let shows = |n: &str| {
        format!(
            "f{n} : (q : ℕ) → t.A.G q\nf{n} q = rfl\n\ng{n} : ℕ\ng{n} = zero\n\nk{n} : (q : ℕ) → t.A.H q\nk{n} q = rfl\n\n"
        )
    };
    let texts = [
        ("a body's binder is spelled like a refused lemma", format!("{refused}{}", binds("", "l"))),
        ("so is an open definition's", format!("{refused}{}", binds("abbrev ", "l"))),
        ("an idle pattern is spelled like a skipped lemma", format!("{refused}more : (q : ℕ) → up q ≡ q\nmore q = l q\n\nabbrev k : ℕ → ℕ\nk more = zero\n")),
        ("a binder is spelled like a promise further down", format!("{hole}{}u : ℕ\nu = zero\n", binds("", "u"))),
        ("or like what rests on a hole further down", format!("{hole}{}abbrev u : ℕ\nu = h\n", binds("", "u"))),
        ("instances stand among promises: one is refused, one cites a refused lemma", format!("record T : Type 0 where\n  tag : ℕ\n\nrecord U : Type 0 where\n  same : up zero ≡ zero\n\nabbrev of : ⦃t : T⦄ → ℕ\nof ⦃t⦄ = t.tag\n\nby : ⦃u : U⦄ → ℕ\nby ⦃u⦄ = zero\n\nearly : ℕ\nearly = of\n\n{refused}instance bad : T\nbad = zero\n\na : ℕ\na = of\n\ninstance good : T\ngood = record {{ tag = zero }}\n\nb : ℕ\nb = of\n\ninstance over : U\nover = record {{ same = l zero }}\n\nc : ℕ\nc = by\n")),
        ("each refusal supposes its own use lines", format!("{0}{1}abbrev o : (q : ℕ) → t.A.H q\no q = rfl\n\nabbrev p : (q : ℕ) → t.A.G q\np q = let u = g1 in rfl\n\nlast : (q : ℕ) → t.A.H q\nlast q = rfl\n", shows("1"), shows("2"))),
        ("a promised body rests on an axiom, and another cites it", "from Prim.Axiom use lem\n\nl : ℕ\nl = let u = lem {0} in zero\n\nm : ℕ\nm = l\n\nabbrev o : ℕ\no = m\n".to_string()),
        ("the help loads what a later group has loaded", "l : (q : ℕ) → twice q ≡ q\nl q = rfl\n\nv : ℕ\nv = up zero\n".to_string()),
        ("bodies, a signature, a set and a line cite a refused lemma", format!("{refused}a : (q : ℕ) → up q ≡ q\na q = l q\n\nb : (q : ℕ) → up q ≡ q\nb q = go\n  where\n    go : up q ≡ q\n    go = a q\n\nfine : ℕ\nfine = suc zero\n\nc : l zero i0 ≡ fine\nc = rfl\n\nruleset S = (l, a)\n\nd : (q : ℕ) → up q ≡ q\nd q = simp S rfl\n\ne : fine ≡ suc zero\nunfolding fine l\ne = rfl\n\nf : fine ≡ suc zero\nunfolding fine\nf = rfl\n").replace(" i0", " 0")),
    ];
    let told = |c: &antt_elab::session::LibraryChecked| -> Vec<String> {
        let each = |d: &antt_elab::session::DeclReport| {
            let errors: Vec<_> = d.errors.iter().map(|e| e.words().into_owned()).collect();
            let steps = (d.steps.elaboration, d.steps.kernel);
            let rests = (&d.depends_on_holes, &d.depends_on_unadmitted, &d.record);
            format!(
                "{} {:?} {steps:?} {errors:?} {:?} {:?} {rests:?}",
                d.name, d.status, d.notes, d.auxiliary
            )
        };
        c.modules.iter().flat_map(|m| &m.decls).map(each).collect()
    };
    HELPERS_CAME.store(0, SeqCst);
    let all: Vec<String> = texts.iter().map(|(_, text)| text.clone()).collect();
    for (n, (what, text)) in texts.into_iter().enumerate() {
        let twice = "from t.Base use ℕ, up, ◌≡◌\nfrom t.Low use ◌⊕◌\n\nunfoldable pub twice : ℕ → ℕ\ntwice q = up (up q)\n\nabbrev pub G : ℕ → Type 0\nG a = (a ⊕ a) ⊕ t.Low.dbl a ≡ a\n\nabbrev pub H : ℕ → Type 0\nH a = t.Other.dbl a ≡ a\n";
        let dbl = "from t.Base use ℕ\n\npub dbl : ℕ → ℕ\ndbl n = n\n";
        let low = format!("{dbl}\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = a\n");
        let root = a_project(
            "promise",
            &[
                ("Base", PROMISED_OVER.into()),
                ("Low", low),
                ("Other", dbl.into()),
                ("A", twice.into()),
                ("M", String::new()),
            ],
        );
        let project =
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
                .expect("a project file");
        // (without a cache; cold; and with the modules below in the cache, from which items then come by need)
        let legs = |seed: Option<u64>, allow_holes: bool| {
            let dir = root.join("cache");
            let _ = std::fs::remove_dir_all(&dir);
            let header = "from t.Base use ℕ, zero, suc, ◌≡◌, rfl, up\nfrom t.A use twice\n\n";
            // (the last leg goes on to the next text over this one's records: what one run promised, an edit breaks or keeps)
            let next = &all[(n + 1) % all.len()];
            let legs = [
                (false, &text, ""),
                (true, &text, ""),
                (true, &text, "-- edited\n"),
                (true, next, ""),
            ];
            legs.map(|(cached, text, more)| {
                rewrite(&root, "M", format!("{header}{text}{more}"));
                if !more.is_empty() {
                    let _ = std::fs::remove_dir_all(dir.join("records"));
                }
                let opts = antt_elab::session::CheckOptions {
                    session_wanted: false,
                    ..options(stack, cached.then_some((&*dir, 1)), allow_holes)
                };
                let opts = under(seed.map(|seed| (4, seed)), opts);
                let checked = antt_elab::session::check_library(&project, 0, opts);
                let files = if cached {
                    files_of(&dir)
                } else {
                    BTreeMap::new()
                };
                (told(&checked.expect("a session")), files)
            })
        };
        for allow_holes in [false, true] {
            let alone = legs(None, allow_holes);
            for seed in 1..7 {
                for (leg, (a, b)) in alone.iter().zip(legs(Some(seed), allow_holes)).enumerate() {
                    let said =
                        (a.0.iter().zip(&b.0).find(|(a, b)| a != b)).map(|it| format!("{it:?}"));
                    if let Some(d) = said.or_else(|| compare_files(&a.1, &b.1)) {
                        return Some(format!(
                            "{what}: leg {leg}, seed {seed}, holes allowed {allow_holes}: {d}"
                        ));
                    }
                }
            }
        }
        let _ = std::fs::remove_dir_all(root);
    }
    (HELPERS_CAME.load(SeqCst) < 20).then(|| "past a promise: hardly a helper came".to_string())
}

/// `a` runs ahead of the refusal of `l`, shows `P`, to whose module no path leads, and is then skipped. What that run asked leaves no line in the checked file.
fn a_dropped_run_leaves_no_line(stack: Stack) -> Option<String> {
    let root = a_project("dropped", &[]);
    let main = "from face.S use T, Q, z\n\npub data E : Type 0 where\n  e : E\n\nabbrev both : E → E → E\nboth x _ = x\n\nl : E\nl = z\n\na : (x : T) → Q x → E\na x q = both l q\n\nb : E\nb = e\n";
    let files = [
        (
            "antt-project.json",
            r#"{"name": "t", "src": "src", "mounts": {"face": "face"}}"#,
        ),
        (
            "face/antt-project.json",
            r#"{"name": "face", "src": ".", "mounts": {"home": "../home", "mid": "../mid"}}"#,
        ),
        (
            "mid/antt-project.json",
            r#"{"name": "mid", "src": ".", "mounts": {"home": "../home"}}"#,
        ),
        ("home/antt-project.json", r#"{"name": "home", "src": "."}"#),
        ("home/Lib.antt", "pub mod A\n"),
        (
            "home/A.antt",
            "pub data T : Type 0 where\n  t0 : T\n\nunfoldable pub P : T → Type 0\nP x = T\n",
        ),
        ("mid/Lib.antt", "pub mod M\n"),
        ("mid/M.antt", "pub from home.A use P\n"),
        ("face/Lib.antt", "pub mod S\n"),
        (
            "face/S.antt",
            "pub from home.A use T\nuse home.A\n\nabbrev pub Q : T → Type 0\nQ x = A.P x\n\nabbrev pub z : T\nz = A.t0\n",
        ),
        ("src/Lib.antt", "pub mod Main\n"),
        ("src/Main.antt", main),
    ];
    for (path, text) in files {
        std::fs::create_dir_all(root.join(path).parent().expect("a folder")).expect("a folder");
        std::fs::write(root.join(path), text).expect("written");
    }
    let run = |schedule| {
        let cache = root.join("cache");
        let _ = std::fs::remove_dir_all(&cache);
        (
            check(&root, stack, Some(&cache), schedule, false),
            files_of(&cache),
        )
    };
    let alone = run(None);
    let found = (1..7).find_map(|seed| {
        let said = run(Some((4, seed)));
        differ(&alone.0, &said.0).or_else(|| compare_files(&alone.1, &said.1))
    });
    let _ = std::fs::remove_dir_all(root);
    found.map(|d| format!("a dropped run: {d}"))
}

/// A refusal names the definition with holes that it is stuck on, also where modules are walked side by side.
fn a_walk_knows_of_the_holes_before_it(stack: Stack) -> Option<String> {
    let refused = "from t.A use N, z, Is, is, h\n\nbad : Is h\nbad = is z\n";
    let a = "pub data N : Type 0 where\n  z : N\n\npub data Is : N → Type 0 where\n  is : (n : N) → Is n\n\nabbrev pub h : N\nh = ?\n";
    let modules = [("A", a), ("B", refused), ("C", refused)];
    let root = a_project(
        "holes-before",
        &modules.map(|(name, text)| (name, text.to_string())),
    );
    let alone = check(&root, stack, None, None, true);
    let said = check(&root, stack, None, Some((4, 2)), true);
    let _ = std::fs::remove_dir_all(root);
    differ(&alone, &said).map(|d| format!("holes before a walk: {d}"))
}

/// A single file: the modules that its imports reach are walked side by side, and what is said of
/// them and of the file is what one thread says.
fn a_files_imports_are_walked(stack: Stack) -> Option<String> {
    let file = antt_root().join("lib/src/Sip.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    let said = |c: antt_elab::session::Checked| -> Named {
        let spell = |decls: &[antt_elab::session::DeclReport]| -> String {
            let zeroed = decls.iter().cloned().map(|mut d| {
                (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
                format!("{d:?}")
            });
            zeroed.collect::<Vec<_>>().join("\n")
        };
        (c.modules.iter())
            .map(|m| {
                (
                    m.name.clone(),
                    format!("{:?} {:?}\n{}", m.origin, m.stopped, spell(&m.decls)),
                )
            })
            .chain([("the file".to_string(), spell(&c.decls))])
            .collect()
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((4, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    first_difference("module", &alone, &theirs).map(|d| format!("a file's imports: {d}"))
}

/// A dotted name that looks like a module's path and is none. The library is spelled like a type of the prelude, `Id`, so
/// the `Id.refl` of `B` and of `C` is that type's constructor and not the module `Id.refl`. The file uses both. Such a name loads nothing,
/// and nothing is said of `Id.refl`.
fn a_seeming_path_loads_nothing(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-idle-mention-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let seems = "abbrev pub it : (A : Type 0) → (a : A) → Id A a a\nit A a = Id.refl\n";
    let src = "use Id.B\nuse Id.C\n\nabbrev pub b : (A : Type 0) → (a : A) → Id A a a\nb = B.it\n\nabbrev pub c : (A : Type 0) → (a : A) → Id A a a\nc = C.it\n";
    for (rel, text) in [
        (antt_elab::project::PROJECT_FILE, r#"{ "name": "Id" }"#),
        ("src/refl.antt", "abbrev pub a : Type 1\na = Type 0\n"),
        ("src/B.antt", seems),
        ("src/C.antt", seems),
        ("src/D.antt", src),
    ] {
        common::write(root.join(rel), text).expect("written");
    }
    let file = root.join("src/D.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    let said = |c: antt_elab::session::Checked| -> Vec<String> {
        (c.modules
            .iter()
            .map(|m| format!("{} {}", m.name, m.accepted())))
        .chain([format!("the file {}", c.accepted())])
        .collect()
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((4, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let _ = std::fs::remove_dir_all(root);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    let expected = ["Id.B true", "Id.C true", "the file true"];
    (alone != expected || theirs != expected).then(|| {
        format!("a seeming path: one thread says {alone:?}, walks say {theirs:?}, and {expected:?} was to be said")
    })
}

/// Modules that only paths name enter the graph while walks are under way. `Mid` names `Far` by a path, `Far` names
/// `Further` so, and the file itself names `Also`. No `use` line reaches any of the three. What
/// is said is what one thread says, of the modules and of the file's own
/// declarations. Two more modules, `A` and `Z`, name each other by paths: the same path is refused, in the same words.
fn modules_enter_late(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-late-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let plain = |name: &str| format!("abbrev pub {name} : Type 1\n{name} = Type 0\n");
    let src = "from lib.Mid use m\nfrom lib.Side use s\nfrom lib.A use a\n\nabbrev pub t : Type 1\nt = lib.Also.also\n\nabbrev pub u : Type 1\nu = m\n";
    for (rel, text) in [
        (
            antt_elab::project::PROJECT_FILE,
            r#"{ "name": "lib" }"#.to_string(),
        ),
        (
            "src/Mid.antt",
            "abbrev pub m : Type 1\nm = lib.Far.far\n".to_string(),
        ),
        ("src/Side.antt", plain("s")),
        (
            "src/Far.antt",
            "abbrev pub far : Type 1\nfar = lib.Further.f\n".to_string(),
        ),
        ("src/Further.antt", plain("f")),
        ("src/Also.antt", plain("also")),
        (
            "src/A.antt",
            format!("{}\nabbrev pub a2 : Type 1\na2 = lib.Z.z\n", plain("a")),
        ),
        (
            "src/Z.antt",
            format!("{}\nabbrev pub z2 : Type 1\nz2 = lib.A.a\n", plain("z")),
        ),
        ("src/App.antt", src.to_string()),
    ] {
        common::write(root.join(rel), text).expect("written");
    }
    let file = root.join("src/App.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    // (each module with whether it is accepted, and the words of each refusal)
    let said = |c: antt_elab::session::Checked| -> Vec<(String, String)> {
        let mut said: Vec<(String, String)> = (c.modules.iter())
            .map(|m| {
                let refusals: Vec<String> = (m.decls.iter().flat_map(|d| &d.errors))
                    .map(|e| e.message.to_string())
                    .collect();
                (m.name.clone(), format!("{} {refusals:?}", m.accepted()))
            })
            .collect();
        said.sort();
        let own: Vec<String> = (c.decls.iter())
            .map(|d| {
                let refusals: Vec<String> =
                    d.errors.iter().map(|e| e.message.to_string()).collect();
                format!("{} {:?} {refusals:?}", d.name, d.status)
            })
            .collect();
        said.push(("the file".to_string(), own.join("\n")));
        said
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((4, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let _ = std::fs::remove_dir_all(root);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    let named = |module: &str| {
        alone
            .iter()
            .any(|(name, _)| *name == format!("lib.{module}"))
    };
    if let Some(missing) = ["Mid", "Far", "Further", "Also", "A", "Z"]
        .iter()
        .find(|m| !named(m))
    {
        return Some(format!(
            "modules that enter late: {missing} is not reported: {alone:?}"
        ));
    }
    // (by names it is `Z`'s path to `A` that closes the cycle)
    let refused: Vec<&str> = (alone.iter().filter(|(_, said)| said.starts_with("false")))
        .map(|(name, _)| name.as_str())
        .collect();
    if refused != ["lib.Z"] {
        return Some(format!(
            "modules that enter late: {refused:?} are refused, and lib.Z alone was to be: {alone:?}"
        ));
    }
    first_difference("module", &alone, &theirs).map(|d| format!("modules that enter late: {d}"))
}

/// A child of a module that is passed on enters the graph while walks are under way. `m` passes `p` on as `PP`, and `p` has the child `B`, which no `use` line and
/// no whole path reaches. `Mid` names it through a qualifier for the row, `Side` by a whole path through the row, and the file itself through a row behind a row.
fn a_child_behind_a_row_enters_late(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-row-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let x = "abbrev pub x : Type 1\nx = Type 0\n";
    for (rel, text) in [
        (antt_elab::project::PROJECT_FILE, r#"{ "name": "lib" }"#),
        ("src/m.antt", "pub use lib.p as PP\n"),
        ("src/p.antt", "pub mod B\npub mod C\n"),
        ("src/p/B.antt", x),
        ("src/p/C.antt", "pub use lib.q as RR\n"),
        ("src/q.antt", "pub mod D\n"),
        ("src/q/D.antt", x),
        (
            "src/Mid.antt",
            "use lib.m.PP as Q2\n\nabbrev pub mid : Type 1\nmid = Q2.B.x\n",
        ),
        ("src/Side.antt", "abbrev pub s : Type 1\ns = lib.m.PP.B.x\n"),
        (
            "src/App.antt",
            "from lib.Mid use mid\nfrom lib.Side use s\nuse lib.m\n\nabbrev pub t : Type 1\nt = m.PP.C.RR.D.x\n",
        ),
    ] {
        let path = root.join(rel);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a directory");
        common::write(path, text).expect("written");
    }
    let file = root.join("src/App.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    // (each module, and the file, with whether it is accepted)
    let said = |c: antt_elab::session::Checked| -> Vec<(String, String)> {
        let mut said: Vec<(String, String)> = (c.modules.iter())
            .map(|m| (m.name.clone(), m.accepted().to_string()))
            .collect();
        said.sort();
        said.push(("the file".to_string(), c.accepted().to_string()));
        said
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((8, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let _ = std::fs::remove_dir_all(root);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    let expected: Vec<(String, String)> = [
        "lib.Mid", "lib.Side", "lib.m", "lib.p", "lib.p.B", "lib.p.C", "lib.q", "lib.q.D",
        "the file",
    ]
    .map(|name| (name.to_string(), "true".to_string()))
    .to_vec();
    if alone != expected {
        return Some(format!(
            "a child behind a row: one thread says {alone:?}, and {expected:?} was to be said"
        ));
    }
    first_difference("module", &alone, &theirs).map(|d| format!("a child behind a row: {d}"))
}

struct Draws(Cell<u64>);

impl Draws {
    fn draw(&self, below: u64) -> u64 {
        let mut x = self.0.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0.set(x);
        x % below
    }
}

/// `P`'s path goes through `R`, which passes `P` on: a cycle. `P` is made again in each run, for its refusal, and `R`'s file lies above it. `P` must wait for its turn, behind `A`.
fn a_path_through_a_cached_module_that_leads_back_is_left(stack: Stack) -> Option<String> {
    let d = "abbrev pub d : Type 1\nd = Type 0\n";
    let root = a_project("back", &[("R", "pub use t.P as Q\n".into())]);
    std::fs::create_dir_all(root.join("src/P")).expect("a directory");
    rewrite(&root, "P/D", String::new());
    rewrite(
        &root,
        "P",
        "pub mod D\n\nabbrev pub p : Type 1\np = t.R.Q.D.d\n".into(),
    );
    let cache = root.join("cache");
    NO_SESSION.set(true);
    check(&root, stack, Some(&cache), None, true);
    rewrite(&root, "P/D", d.into());
    rewrite(&root, "A", format!("{d}-- {}\n", "-".repeat(99)));
    let over = |schedule: Schedule| {
        let cache = copy_of(&cache, 7000);
        let said = check(&root, stack, Some(&cache), schedule, true);
        (said, files_of(&cache))
    };
    let (alone, theirs) = (over(None), over(Some((3, 1))));
    NO_SESSION.set(false);
    let _ = [copy_of(&cache, 7000), root].map(std::fs::remove_dir_all);
    let other = differ(&alone.0, &theirs.0).or_else(|| compare_files(&alone.1, &theirs.1));
    other.map(|d| format!("a path that leads back: {d}"))
}

/// The text of module `k` of a tree that is drawn from a seed. `rank` says which modules may stand on which, and is no order of names. Most texts name a lower module, by a `use` line, by a path,
/// or by several in a probe, which is read once for each. Some name a higher one, which may close a cycle. Some refuse a declaration, with a path behind the refusal.
fn drawn_text(draw: &Draws, k: usize, rank: &[usize], base: usize) -> String {
    let lower: Vec<usize> = (0..rank.len()).filter(|&j| rank[j] < rank[k]).collect();
    let path = || match (draw.draw(20), lower.len() as u64) {
        (0, _) => format!("app.M{0}.v{0}", draw.draw(rank.len() as u64)),
        (1..8, _) | (_, 0) => format!("base.B{0}.w{0}", draw.draw(base as u64)),
        (_, some) => format!("app.M{0}.v{0}", lower[draw.draw(some) as usize]),
    };
    let used: Vec<usize> = (lower.iter().copied().filter(|_| draw.draw(5) == 0)).collect();
    let mut text: String = (used.iter().map(|j| format!("from app.M{j} use v{j}\n"))).collect();
    if draw.draw(12) == 0 {
        return format!("{text}pub from base.B0 use w0 as v{k}\n");
    }
    let own = used.first().map_or("Type 0".into(), |j| format!("v{j}"));
    text += &format!("\nabbrev pub v{k} : Type 1\nv{k} = {own}\n");
    for n in 0..draw.draw(4) {
        let body = match draw.draw(16) {
            0 => format!("{{! ({} , {} , {}) !}}", path(), path(), path()),
            1 => format!("nowhere {}", path()),
            2 => format!("{} {}", path(), path()),
            _ => path(),
        };
        text += &format!("\nabbrev pub u{n} : Type 1\nu{n} = {body}\n");
    }
    text
}

/// The files of the tree of this seed: the library `app` over `base`. Then other texts for a third of `app`'s modules.
fn drawn_tree(seed: u64) -> [Vec<(String, String)>; 2] {
    let draw = Draws(Cell::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1));
    let (base, modules) = (2 + draw.draw(5) as usize, 4 + draw.draw(14) as usize);
    let mut rank: Vec<usize> = (0..modules).collect();
    (1..modules).for_each(|k| rank.swap(k, draw.draw(k as u64 + 1) as usize));
    let text = |k| {
        (
            format!("app/src/M{k}.antt"),
            drawn_text(&draw, k, &rank, base),
        )
    };
    let mut first: Vec<_> = (0..modules).map(text).collect();
    let then = (0..modules).map(text).skip(seed as usize % 3).step_by(3);
    let then = then.collect();
    first.extend((0..base).map(|k| {
        let (uses, body) = match (k.checked_sub(1), draw.draw(3)) {
            (None, _) | (_, 0) => (String::new(), "Type 0".to_string()),
            (Some(j), 1) => (String::new(), format!("base.B{j}.w{j}")),
            (Some(j), _) => (format!("from base.B{j} use w{j}\n"), format!("w{j}")),
        };
        let text = format!("{uses}\nabbrev pub w{k} : Type 1\nw{k} = {body}\n");
        (format!("base/src/B{k}.antt"), text)
    }));
    let mounts = r#"{ "name": "app", "mounts": { "base": "../base" } }"#;
    for (library, project) in [("app", mounts), ("base", r#"{ "name": "base" }"#)] {
        first.push((format!("{library}/antt-project.json"), project.into()));
    }
    [first, then]
}

/// Over drawn trees, what is said, in which order, and what is written is one thread's: with no cache, over an empty one, over one that has the lower library alone, and after an edit.
fn paths_in_drawn_trees_are_followed_as_on_one_thread(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-paths-{}", std::process::id()));
    let run = |library: &str, cache: Option<&str>, schedule: Schedule| {
        let file = root.join("app").join(antt_elab::project::PROJECT_FILE);
        let project = antt_elab::project::Project::read(&file).expect("a project file");
        let library = project.library(library).expect("one of the two");
        let cache = cache.map(|name| root.join(name));
        let mut opts = options(stack, cache.as_deref().map(|dir| (dir, 1)), false);
        opts.session_wanted = !NO_SESSION.get();
        let checked = antt_elab::session::check_library(&project, library, under(schedule, opts));
        let checked = checked.expect("a session");
        let mut said = seen("app", &checked);
        // (A module that enters late is numbered when it is fetched. And with no session what is said of a cached file can differ.)
        for (_, it) in &mut said.modules {
            let (origin, rest) = it.split_once(" FileId(").expect("its number");
            let kinds = [" Held(", " PassedOver("].map(|kind| origin.find(kind));
            let cut = kinds
                .into_iter()
                .flatten()
                .min()
                .filter(|_| NO_SESSION.get());
            let origin = &origin[..cut.unwrap_or(origin.len())];
            *it = origin.to_string() + rest.trim_start_matches(char::is_numeric);
        }
        if NO_SESSION.get() {
            said = but_for_the_session(said);
        }
        let apart = checked.opened_for_nothing.iter().map(|m| &*m.name);
        said.session += &apart.collect::<Vec<_>>().join(" ");
        (
            [said],
            cache.map_or_else(BTreeMap::new, |dir| files_of(&dir)),
        )
    };
    let first = 37 + 4 * ROUND.get();
    let found = (first..first + 4).find_map(|seed| {
        let [first, then] = drawn_tree(seed);
        NO_SESSION.set(seed % 2 == 0);
        let write = |files: &[(String, String)]| {
            for (rel, text) in files {
                std::fs::create_dir_all(root.join(rel).parent().expect("a folder")).expect("made");
                common::write(root.join(rel), text).expect("written");
            }
        };
        let legs = |schedule: Schedule| {
            let _ = std::fs::remove_dir_all(&root);
            write(&first);
            let mut all = vec![
                run("app", None, schedule),
                run("app", Some("empty"), schedule),
            ];
            run("base", Some("lower"), None);
            all.push(run("app", Some("lower"), schedule));
            write(&then);
            all.push(run("app", Some("lower"), schedule));
            all
        };
        let alone = legs(None);
        [(2, 2), (8, 1), (3, 3), (4, 4)].into_iter().find_map(|it| {
            let other = (alone.iter().zip(&legs(Some(it))))
                .find_map(|(a, b)| differ(&a.0, &b.0).or_else(|| compare_files(&a.1, &b.1)));
            other.map(|d| format!("paths, tree {seed}, schedule {it:?}: {d}"))
        })
    });
    NO_SESSION.set(false);
    let _ = std::fs::remove_dir_all(root);
    found
}

/// `A` and `B` name, by paths, the two sides of a cycle of `use` lines. The same line fails, whichever is read first.
fn a_cycle_of_use_lines_is_cut_alike_from_either_side(stack: Stack) -> Option<String> {
    let is = |uses: &str, x: &str, body: &str| {
        format!("{uses}\nabbrev pub {x} : Type 1\n{x} = {body}\n")
    };
    let texts = [
        ("E", is("from t.A use a\nfrom t.B use b\n", "e", "a")),
        ("P", is("", "p", "Type 0")),
        ("A", is("from t.P use p\n", "a", "t.X.x")),
        ("B", is("", "b", "t.Y.y")),
        ("X", is("from t.Y use y\n", "x", "y")),
        ("Y", is("from t.X use x\n", "y", "x")),
    ];
    let (root, src) = (a_project("use-cycle", &texts), &texts[0].1);
    let said = |schedule: Schedule| -> Named {
        let opts = under(schedule, options(stack, None, false));
        let c = antt_elab::session::try_check_path(&root.join("src/E.antt"), src, opts);
        let errors = |m: &antt_elab::session::ModuleReport| {
            let errors = Vec::from_iter(m.decls.iter().map(|d| &d.errors));
            (m.name.clone(), format!("{:?} {errors:?}", m.stopped))
        };
        c.expect("a session").modules.iter().map(errors).collect()
    };
    let alone = said(None);
    let mut schedules = [3, 8]
        .into_iter()
        .flat_map(|jobs| (1..9).map(move |seed| (jobs, seed)));
    let found = schedules.find_map(|it| first_difference("module", &alone, &said(Some(it))));
    let _ = std::fs::remove_dir_all(&root);
    found.map(|d| format!("a cycle of use lines: {d}"))
}

/// A module that stops has no file, and what stands on it goes by the second places beneath it all the same. `C12` reaches a hole and, once `C13` is a module, `M1` through it: its own file then goes to its second place, and the file at its first place stays, as on one thread. (`C13` has no file to judge, so it begins before `M1`'s file is in.)
fn a_module_that_stops_tells_of_the_second_places_beneath_it(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-stops-{}", std::process::id()));
    let (first, then) = (
        [
            ("app/src/Lib.antt", "pub mod M11\n"),
            ("app/src/M11.antt", "pub mod C12\n"),
            ("base/src/Lib.antt", "pub mod M0\npub mod M1\n"),
            (
                "base/src/M0.antt",
                "abbrev pub u3 : Type 1\nu3 = {! (base.M4.v4 , package.M1.C2.v2 , base.M1.C3.v3) !}\n",
            ),
            ("base/src/M1/C2.antt", "pub mod F2\n"),
            ("app/src/M11/C13.antt", ""),
        ],
        [
            ("app/src/Lib.antt", "pub mod M11\n"),
            ("app/src/M11.antt", "pub mod C12\npub mod C13\n"),
            ("base/src/Lib.antt", "pub mod M1\n"),
            ("base/src/M0.antt", ""),
            ("base/src/M1/C2.antt", ""),
            (
                "app/src/M11/C13.antt",
                "from base.M1 use v1\nfrom base.M4.C6 use v6\n",
            ),
        ],
    );
    let lay = |files: &[(&str, &str)]| {
        for (rel, text) in files {
            let path = root.join(rel);
            std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a directory");
            common::write(path, text).expect("written");
        }
    };
    let over = |cache: &str, schedule: Schedule| {
