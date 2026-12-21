// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checked files that a check reads where they lie and never writes ([`crate::session::CheckOptions::cache_below`]):
//! what is taken from below and what is not, which of two files is a module's, that a stale, a
//! foreign or a bad file below is not believed, and that no run changes a byte, a name or a date below.

use crate::hash::Map;
use crate::session::{
    Below, Cache, CheckOptions, CheckedFile, LibraryChecked, MemoryModules, ModuleOrigin,
    ModuleReport, SessionRefused, Status, check_modules,
};
use std::path::{Path, PathBuf};

pub(super) mod archive;
mod both;
mod lent;

const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n";
const B: &str = "from A use N, x\n\nabbrev pub y : N\ny = x\n";

/// A folder for one test's directories, removed at the end.
struct Room(PathBuf);

impl Room {
    fn new(tag: &str) -> Room {
        let root = std::env::temp_dir().join(format!(
            "antt-below-{tag}{}-{}",
            archive::tag(),
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).expect("a folder");
        Room(root)
    }
    fn dir(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Room {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `dir`, holding every module.
pub(super) fn all_of(dir: PathBuf) -> Below {
    holding(dir, &[""])
}

/// `dir`, holding what `entries` say: one that is empty or ends in a dot is the beginning of names, any other a module's name.
fn holding(dir: PathBuf, entries: &[&str]) -> Below {
    let (under, modules): (Vec<&str>, Vec<&str>) =
        (entries.iter()).partition(|e| e.is_empty() || e.ends_with('.'));
    archive::as_this_test_has_it(Below {
        dir,
        modules: modules.into_iter().map(str::to_string).collect(),
        under: under.into_iter().map(str::to_string).collect(),
        archive: None,
    })
}

/// Check the module `B` of `texts` over the cache directory `own` and the directories `below`.
fn check(texts: &[(&str, &str)], own: Option<PathBuf>, below: Vec<Below>) -> LibraryChecked {
    check_under(texts, own, below, |o| o)
}

fn check_under(
    texts: &[(&str, &str)],
    own: Option<PathBuf>,
    below: Vec<Below>,
    under: impl FnOnce(CheckOptions) -> CheckOptions + Send + 'static,
) -> LibraryChecked {
    try_check(texts, own, below, under).expect("the session opens")
}

fn try_check(
    texts: &[(&str, &str)],
    own: Option<PathBuf>,
    below: Vec<Below>,
    under: impl FnOnce(CheckOptions) -> CheckOptions + Send + 'static,
) -> Result<LibraryChecked, SessionRefused> {
    let map: Map<String, String> = (texts.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let root = texts.last().expect("a module").0.to_string();
    antt_terms::with_large_stack(move |stack| {
        let opts = under(CheckOptions {
            cache: own.map(|dir| Cache { dir, threads: 0 }),
            cache_below: below,
            ..CheckOptions::on(stack)
        });
        check_modules(&[root], &mut MemoryModules(map), opts)
    })
}

fn of<'a>(c: &'a LibraryChecked, m: &str) -> &'a ModuleReport {
    (c.modules.iter().find(|r| r.name == m)).unwrap_or_else(|| panic!("{m} is not reported"))
}

fn loaded(r: &ModuleReport) -> bool {
    matches!(r.origin, ModuleOrigin::Artifact { .. })
}

/// Whether `r`'s checked file was read in `dir`.
fn read_in(r: &ModuleReport, dir: &Path) -> bool {
    r.checked_file_at
        .as_ref()
        .is_some_and(|at| at.starts_with(dir))
}

fn all_admitted(c: &LibraryChecked) -> bool {
    (c.modules.iter())
        .all(|r| r.stopped.is_none() && r.decls.iter().all(|d| d.status == Status::Admitted))
}

/// All that lies in `dir`: each file's and folder's path, bytes and date of last change; of a link, where it points. (A
/// directory that is not there holds nothing.)
pub(super) fn holds(dir: &Path) -> Vec<(PathBuf, Vec<u8>, std::time::SystemTime)> {
    let (mut all, mut folders) = (Vec::new(), vec![dir.to_path_buf()]);
    while let Some(folder) = folders.pop() {
        for e in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
            let (path, meta) = (e.path(), e.metadata().expect("metadata"));
            let bytes = if meta.is_dir() {
                folders.push(path.clone());
                Vec::new()
            } else if meta.is_symlink() {
                let to = std::fs::read_link(&path).expect("a link");
                to.as_os_str().as_encoded_bytes().to_vec()
            } else {
                std::fs::read(&path).expect("read")
            };
            all.push((path, bytes, meta.modified().expect("a date")));
        }
    }
    all.sort();
    all
}

/// A directory filled by a check of `texts` of its own.
fn filled(room: &Room, name: &str, texts: &[(&str, &str)]) -> PathBuf {
    let dir = room.dir(name);
    assert!(all_admitted(&check(texts, Some(dir.clone()), Vec::new())));
    assert!(!holds(&dir).is_empty());
    dir
}

/// Files below are taken where they lie: the modules are loaded from them, the report says where each was read,
/// nothing is written into the cache's own directory (there is nothing to save), and nothing below changes. So too where
/// the caller wants no session, and the modules are left unopened on the word of their files' heads.
#[test]
fn a_file_below_is_taken_where_it_lies_and_nothing_is_written() {
    let room = Room::new("taken");
    let texts = [("A", A), ("B", B)];
    let x = filled(&room, "x", &texts);
    let before = holds(&x);
    for session_wanted in [true, false] {
        let own = room.dir(&format!("own-{session_wanted}"));
        let c = check_under(
            &texts,
            Some(own.clone()),
            vec![all_of(x.clone())],
            move |o| CheckOptions {
                session_wanted,
                ..o
            },
        );
        for m in ["A", "B"] {
            let r = of(&c, m);
            assert!(
                loaded(r) && read_in(r, &x),
                "{m}: {:?} {:?}",
                r.origin,
                r.checked_file_at
            );
            assert!(
                matches!(r.checked_file, CheckedFile::Held(_)),
                "{m}: {:?}",
                r.checked_file
            );
        }
        assert_eq!(holds(&own), Vec::new());
        assert_eq!(holds(&x), before);
    }
}

/// A directory is looked into only for the modules whose names it holds. What it does not hold is elaborated from
/// source, as if the file were not there, and saved in the cache's own directory.
#[test]
fn a_module_is_taken_only_from_a_directory_that_holds_its_name() {
    let room = Room::new("scope");
    let texts = [("A", A), ("B", B)];
    let x = filled(&room, "x", &texts);
    let before = holds(&x);
    for (tag, scope, from_below) in [
        ("b", &["B"][..], &["B"][..]),
        ("none", &[], &[]),
        ("other", &["C", "AA", "a"], &[]),
        ("both", &["C", "B", "A"], &["A", "B"]),
    ] {
        let own = room.dir(tag);
        let c = check(&texts, Some(own.clone()), vec![holding(x.clone(), scope)]);
        assert!(all_admitted(&c), "{tag}");
        for m in ["A", "B"] {
            let r = of(&c, m);
            match from_below.contains(&m) {
                true => assert!(loaded(r) && read_in(r, &x), "{tag}, {m}: {:?}", r.origin),
                false => {
                    assert_eq!(r.origin, ModuleOrigin::SourceCached, "{tag}, {m}");
                    assert_eq!(r.checked_file_at, None, "{tag}, {m}");
                    assert!(
                        Cache {
                            dir: own.clone(),
                            threads: 0
                        }
                        .path_of(m)
                        .is_file(),
                        "{tag}, {m}"
                    );
                }
            }
        }
        assert_eq!(holds(&x), before, "{tag}");
    }
}

/// The built-in modules are loaded from the first directory that may hold `Prim` and has their file. A damaged file costs only its time, and none is written.
#[test]
fn a_directory_that_may_hold_prim_lends_the_built_in_modules() {
    let room = Room::new("built-in");
    let texts = [("A", A), ("B", B)];
    let (x, bare) = (filled(&room, "x", &texts), room.dir("bare"));
    let run = |tag: &str, scope: &[&str]| {
        let (own, before) = (room.dir(tag), holds(&x));
        let below = vec![all_of(bare.clone()), holding(x.clone(), scope)];
        let c = check(&texts, Some(own.clone()), below);
        assert!(all_admitted(&c) && holds(&own).is_empty() && holds(&x) == before);
        c.elaboration_from_cache().join(" ")
    };
    assert_eq!(run("not-named", &["A", "B"]), "A B");
    assert_eq!(run("named", &["A", "B", "Prim"]), "Prim.Derive A B");
    let file = x.join(crate::artifact::BuiltIn::FILE);
    let whole = std::fs::read(&file).expect("written");
    std::fs::write(&file, &whole[..whole.len() / 2]).expect("damaged");
    assert_eq!(run("damaged", &["A", "B", "Prim"]), "A B");
}

/// Where a module's file lies in two places, the first is the module's: the cache's own directory before any below,
/// and those below in the list's order. Whatever is met first counts, usable or not: no later place is looked at.
#[test]
fn of_two_files_the_first_that_is_met_is_the_modules() {
    let room = Room::new("order");
    let texts = [("A", A), ("B", B)];
    let (x1, x2) = (filled(&room, "x1", &texts), filled(&room, "x2", &texts));
    let own = filled(&room, "own", &texts);
    let (before1, before2) = (holds(&x1), holds(&x2));
    let both =
        |first: &PathBuf, second: &PathBuf| vec![all_of(first.clone()), all_of(second.clone())];
    // the cache's own
    let c = check(&texts, Some(own.clone()), both(&x1, &x2));
    assert!(loaded(of(&c, "A")) && read_in(of(&c, "A"), &own));
    // the list's order
    for (first, second) in [(&x1, &x2), (&x2, &x1)] {
        let c = check(&texts, Some(room.dir("empty")), both(first, second));
        assert!(loaded(of(&c, "A")) && read_in(of(&c, "A"), first));
    }
    // a file that is no checked file, met first, hides a good one
    let junk = room.dir("junk");
    std::fs::create_dir_all(&junk).expect("a folder");
    std::fs::write(junk.join("A.oantt"), b"no checked file").expect("written");
    let over = room.dir("over-junk");
    let c = check(&texts, Some(over.clone()), both(&junk, &x1));
    let a = of(&c, "A");
    assert!(
        !loaded(a) && read_in(a, &junk) && all_admitted(&c),
        "{:?}",
        a.origin
    );
    assert!(
        matches!(a.checked_file, CheckedFile::PassedOver(_)),
        "{:?}",
        a.checked_file
    );
    assert_eq!(
        std::fs::read(junk.join("A.oantt")).expect("read"),
        b"no checked file"
    );
    // (and what that run saved in the cache's own directory is met first from now on)
    let c = check(&texts, Some(over.clone()), both(&junk, &x1));
    assert!(loaded(of(&c, "A")) && read_in(of(&c, "A"), &over));
    assert_eq!((holds(&x1), holds(&x2)), (before1, before2));
}

/// A file below that was made for another text of its module is not believed, nor is the file of a module above it that
/// read what has changed: the check answers as one without any cache.
#[test]
fn a_stale_file_below_is_not_believed() {
    let room = Room::new("stale");
    let x = filled(&room, "x", &[("A", A), ("B", B)]);
    let before = holds(&x);
    // `x` is now of another type, at which `B`'s `y = x` is ill typed
    let edited = A.replace("abbrev pub x : N\nx = z", "abbrev pub x : N → N\nx = s");
    assert_ne!(edited, A);
    let texts = [("A", &edited[..]), ("B", B)];
    let own = room.dir("own");
    let c = check(&texts, Some(own), vec![all_of(x.clone())]);
    let fresh = check(&texts, None, Vec::new());
    for m in ["A", "B"] {
        assert!(!loaded(of(&c, m)) && read_in(of(&c, m), &x), "{m}");
        let verdicts = |c: &LibraryChecked| -> Vec<(String, Status)> {
            (of(c, m).decls.iter().map(|d| (d.name.clone(), d.status))).collect()
        };
        assert_eq!(verdicts(&c), verdicts(&fresh), "{m}");
    }
    assert!(
        of(&c, "B")
            .decls
            .iter()
            .any(|d| d.status != Status::Admitted)
    );
    assert_eq!(holds(&x), before);
}

/// `C` reads `A` through `B` alone, so what `A` shows has been let go by `C`'s turn. It is read again: `C`'s file is left unopened where it was
/// written over this `A`, and is not believed where it was written over another.
#[test]
fn what_a_file_below_shows_is_read_again_for_a_later_reader() {
    let room = Room::new("read-again");
    let (b, c) = ("pub from A use N, x\n", B.replace("from A ", "from B "));
    let other = A.replace("abbrev pub x : N\nx = z", "abbrev pub x : N → N\nx = s");
    let x = filled(&room, "x", &[("A", A), ("B", b), ("C", &c)]);
    let y = filled(&room, "y", &[("A", &other), ("B", b)]);
    for (a, lower, holds) in [(A, &x, true), (&other[..], &y, false)] {
        let below = vec![holding(lower.clone(), &["A", "B"]), all_of(x.clone())];
        let own = room.dir(&format!("own-{holds}"));
        let texts = [("A", a), ("B", b), ("C", &c)];
        let checked = check_under(&texts, Some(own), below, |o| CheckOptions {
            session_wanted: false,
            ..o
        });
        assert!(loaded(of(&checked, "A")) && loaded(of(&checked, "B")));
        assert_eq!(loaded(of(&checked, "C")), holds);
        assert_eq!(all_admitted(&checked), holds);
    }
}

/// A file below that still holds after an edit to a module that it looked at is taken where it lies, in every run. No copy
/// of it is made: it states nothing of that module but what it read.
#[test]
fn a_file_below_that_still_holds_is_taken_where_it_lies() {
    let room = Room::new("still-holds");
    let x = filled(&room, "x", &[("A", A), ("B", B)]);
    let before = holds(&x);
    // (a private definition more: `A`'s file is another, and nothing that `B` read has changed)
    let edited = format!("{A}\nhelper : N\nhelper = z\n");
    let texts = [("A", &edited[..]), ("B", B)];
    let own = room.dir("own");
    for run in 0..2 {
        let c = check(&texts, Some(own.clone()), vec![all_of(x.clone())]);
        assert!(all_admitted(&c) && loaded(of(&c, "A")) == (run == 1));
        assert!(
            loaded(of(&c, "B")) && read_in(of(&c, "B"), &x),
            "{:?}",
            of(&c, "B").checked_file
        );
        assert!(!own.join("B.oantt").exists());
        assert_eq!(holds(&x), before);
    }
}

/// A file below that holds, and says that its module reaches other libraries than it does, is taken where it lies. Its
/// copy with that line brought up to date goes into the cache's own directory, and is met first from then on.
#[test]
fn the_refreshed_copy_of_a_file_below_goes_into_the_caches_own_directory() {
    let room = Room::new("refreshed");
    let x = filled(&room, "x", &[("A", A), ("B", B)]);
    let file = std::fs::read(x.join("B.oantt")).expect("read");
    let line = b"--@ reaches ";
    let at = (file.windows(line.len()).position(|w| w == line)).expect("the line");
    let forged = [
        &file[..at + line.len()],
        b"Elsewhere ",
        &file[at + line.len()..],
    ]
    .concat();
    let forged = crate::artifact::resealed(&forged).expect("a body line");
    std::fs::write(x.join("B.oantt"), forged).expect("written");
    let before = holds(&x);
    let texts = [("A", A), ("B", B)];
    let own = room.dir("own");
    let c = check(&texts, Some(own.clone()), vec![all_of(x.clone())]);
    assert!(all_admitted(&c));
    assert!(
        loaded(of(&c, "B")) && read_in(of(&c, "B"), &x),
        "{:?}",
        of(&c, "B").checked_file
    );
    assert!(own.join("B.oantt").is_file());
    assert_ne!(
        std::fs::read(own.join("B.oantt")).expect("read"),
        std::fs::read(x.join("B.oantt")).expect("read")
    );
    // (the report tells of the copy, and of nothing for the module that was only read below)
    assert!(of(&c, "B").file_written && !of(&c, "A").file_written);
    assert_eq!(holds(&x), before);
    let c = check(&texts, Some(own.clone()), vec![all_of(x.clone())]);
    assert!(loaded(of(&c, "B")) && read_in(of(&c, "B"), &own));
    assert!(!of(&c, "B").file_written);
    assert_eq!(holds(&x), before);
}

/// A file that lies below under one module's name and is another module's is not believed: whose file it is goes by
/// what it says inside.
#[test]
fn a_foreign_file_below_is_not_believed() {
    let room = Room::new("foreign");
    // (`A2` has `A`'s text, so that nothing but the name tells the two files apart)
    let x = filled(&room, "x", &[("A", A), ("A2", A)]);
    let z = room.dir("z");
    std::fs::create_dir_all(&z).expect("a folder");
    std::fs::copy(x.join("A2.oantt"), z.join("A.oantt")).expect("copied");
    let before = holds(&z);
    let c = check(
        &[("A", A), ("B", B)],
        Some(room.dir("own")),
        vec![all_of(z.clone())],
    );
    let a = of(&c, "A");
    assert!(
        !loaded(a) && read_in(a, &z) && all_admitted(&c),
        "{:?}",
        a.origin
    );
    assert!(
        matches!(a.checked_file, CheckedFile::PassedOver(_)),
        "{:?}",
        a.checked_file
    );
    assert_eq!(holds(&z), before);
}

/// A file below is held to the options of the run that made it as a file of the cache's own directory is: one made
/// under a larger step limit is passed over by a run with a smaller.
#[test]
fn a_file_below_that_was_made_under_a_larger_step_limit_is_passed_over() {
    use antt_terms::store::Limits;
    let room = Room::new("limits");
    let texts = [("A", A), ("B", B)];
    let x = room.dir("x");
    let more = |o: CheckOptions| CheckOptions {
        limits: o.limits.with_max_steps(2 * Limits::DEFAULT_MAX_STEPS),
        ..o
    };
    assert!(all_admitted(&check_under(
        &texts,
