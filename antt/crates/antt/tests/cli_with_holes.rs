// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The record of what was judged UNDER `--allow-holes` (docs/packaging.md §4.3a), under the command itself: `antt check DIR --allow-holes` and `antt report DIR --allow-holes`
//! over one cache directory, run after run and edit after edit. A module that states a hole or rests on one stands as judged there, unopened, its rows kept on its line. So the kernel of such a run
//! holds nothing of it, and all that the command says of holes, of axioms and of what is assumed has to come from the rows.
//!
//! What is held: over a project with holes, axioms and a native extension above, in and below one another, the command says of them what a run with `--no-cache` says: with every module
//! standing, with some standing, and after each kind of edit. Of `antt report`: the verdict, the exit status, `"axioms"`, `"trust"."assumed"`, the extensions, the sums, and of each module, in order,
//! its verdict, its counts and every row. Of `antt check`: the exit status, and every printed line that speaks of a hole, an axiom, an assumption or an extension.
//! (`antt report DIR` shows no `depends_on_holes`, only what rests on a refused body: what rests on which hole is held at the API, in antt-elab's `tests/standing/with_holes.rs`.)

mod common;

use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::process::Command;

/// A project in a folder of its own, with its cache directories in it, removed on drop.
struct Project(std::path::PathBuf);

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Project {
    fn new(tag: &str, files: &[(&str, &str)]) -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-with-holes-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        // (not the axiom that the last edit adds)
        let project = r#"{"native-extensions": ["nat"], "axioms": ["l.Ax.given", "l.UH.axUH", "l.NT.axNT", "Prim.Axiom.lem"], "name": "l"}"#;
        std::fs::write(dir.join("antt-project.json"), project).expect("a file");
        let p = Project(dir);
        for (module, text) in files {
            p.write(module, text);
        }
        p
    }

    fn write(&self, module: &str, text: &str) {
        std::fs::write(self.0.join("src").join(format!("{module}.antt")), text).expect("a file");
    }

    /// `antt <sub> . -j 1 --allow-holes`, over the cache directory `cache` of the project, or with `--no-cache`: the exit status, stdout, stderr.
    fn antt(&self, sub: &str, cache: Option<&str>) -> (Option<i32>, String, String) {
        let mut command = Command::new(common::antt_program());
        command
            .args([sub, ".", "-j", "1", "--allow-holes"])
            .current_dir(&self.0)
            .env_remove("ANTT_CACHE_DEBUG");
        match cache {
            Some(cache) => command.env("ANTT_CACHE_DIR", self.0.join(cache)),
            None => command.arg("--no-cache"),
        };
        let out = command.output().expect("antt runs");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (out.status.code(), text(&out.stdout), text(&out.stderr))
    }

    /// What the two commands say ([`Said`]). Each has a cache directory of its own, so that each meets every state of the record: the one that ran first would else leave the other nothing to visit.
    fn says(&self, cached: bool) -> Said {
        let (status, stdout, stderr) = self.antt("report", cached.then_some("cache-of-report"));
        let doc: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("no JSON ({e}), status {status:?}:\n{stdout}\n{stderr}"));
        let (checked, stdout, stderr) = self.antt("check", cached.then_some("cache-of-check"));
        Said {
            statuses: (status, checked),
            report: told_by(&doc),
            lines: (stdout.lines().chain(stderr.lines()))
                .map(however_it_came)
                .filter(|line| speaks_of_trust(line))
                .collect(),
            found: (doc["modules"].as_array().expect("modules").iter())
                .map(|m| (word(&m["name"]), word(&m["checked_file"]["found"])))
                .collect(),
        }
    }
}

fn word(v: &Value) -> String {
    v.as_str().unwrap_or_default().to_string()
}

/// What `antt report` and `antt check` say of a project under the flag.
struct Said {
    /// the exit statuses of the two commands
    statuses: (Option<i32>, Option<i32>),
    /// [`told_by`]
    report: Value,
    /// the lines of `antt check`, of both streams, that speak of a hole, an axiom, an assumption or an extension, each without what says how its module came
    lines: Vec<String>,
    /// by module: what `antt report` made of its checked file. It is not compared: a test reads off it which modules stood.
    found: BTreeMap<String, String>,
}

/// Of a project's report: all that it says of verdicts, holes, axioms, what is assumed and extensions, and nothing of how a module came into the run or how long that took.
fn told_by(doc: &Value) -> Value {
    let modules: Vec<Value> = (doc["modules"].as_array().expect("modules").iter())
        .map(|m| {
            json!({
                "name": m["name"],
                "verdict": m["verdict"],
                "axioms_not_accepted": m["axioms_not_accepted"],
                "holes": m["holes"],
                "counts": m["counts"],
                "stopped": m["stopped"],
                "unused_use": m["unused_use"],
                "declaration_reports": m["declaration_reports"],
                "over_refused_bodies": m["over_refused_bodies"],
            })
        })
        .collect();
    json!({
        "verdict": doc["verdict"],
        "exit_status": doc["exit_status"],
        "axioms": doc["axioms"],
        "axioms_not_accepted": doc["axioms_not_accepted"],
        "assumed": doc["trust"]["assumed"],
        "native_extensions": doc["trust"]["native_extensions"],
        "native_extensions_by_the_project_file": doc["trust"]["native_extensions_by_the_project_file"],
        "admitted": doc["sums"]["admitted"],
        "not_admitted": doc["sums"]["not_admitted"],
        "modules_with_errors": doc["sums"]["modules_with_errors"],
        "libraries": (doc["libraries"].as_array().expect("libraries").iter())
            .map(|l| [&l["sums"]["modules_with_holes"], &l["sums"]["admitted_by_signature"]])
            .collect::<Vec<_>>(),
        "modules": modules,
    })
}

fn speaks_of_trust(line: &str) -> bool {
    let line = line.to_lowercase();
    [
        "hole",
        "axiom",
        "assum",
        "native",
        "extension",
        "refused definition",
    ]
    .iter()
    .any(|word| line.contains(word))
}

/// A line of `antt check DIR` without what says how a module came into the run, and how long that took.
///
/// A module's own line: of one that was elaborated it counts what was rejected and what has holes also where that is none, and ends in the seconds; of one that was taken from the cache it says
/// so at its end. The library's line is a row of clauses. Of the modules it says in brackets how many were taken from the cache; some clauses speak of the cache alone; and the clause on native
/// code goes on to say in how many of this run's own checks it answered.
fn however_it_came(line: &str) -> String {
    let mut line = line
        .replace(", 0 rejected", "")
        .replace(", 0 with holes", "");
    for from in [" (unchanged since it was last checked", ", in "] {
        if let Some(at) = line.find(from) {
            line.truncate(at);
        }
    }
    // "(3 with holes; 7 unchanged, loaded from the cache (elaboration taken from it))" is "(3 with holes)"; with no hole there is no bracket
    if let Some(at) = line.find(" unchanged, loaded from the cache") {
        let begins = line[..at].rfind([';', '(']).expect("it stands in brackets");
        let ends = at + line[at..].find("))").expect("the brackets close") + 2;
        let (closes, begins) = match line.as_bytes()[begins] {
            b';' => (")", begins),
            _ => ("", begins - 1),
        };
        line.replace_range(begins..ends, closes);
    }
    let of_the_cache_alone = |clause: &&str| {
        [
            "(--no-cache checks everything)",
            " installed from their records",
            " taken from the cache import an extension's module themselves",
        ]
        .iter()
        .any(|words| clause.contains(words))
    };
    (line
        .split("; ")
        .filter(|clause| !of_the_cache_alone(clause)))
    .map(|clause| match clause.split_once("): it answered in ") {
        Some((who_enabled_it, _)) => format!("{who_enabled_it})"),
        None => clause.to_string(),
    })
    .collect::<Vec<_>>()
    .join("; ")
}

#[track_caller]
fn hold(at: &str, cached: &Said, from_nothing: &Said) {
    assert_eq!(
        cached.statuses, from_nothing.statuses,
        "{at}: the exit statuses"
    );
    for key in from_nothing.report.as_object().expect("an object").keys() {
        assert_eq!(
            cached.report[key], from_nothing.report[key],
            "{at}: `antt report`'s {key}, over the cache, and with no cache"
        );
    }
    assert_eq!(
        cached.lines, from_nothing.lines,
        "{at}: the lines of `antt check`, over the cache, and with no cache"
    );
}

const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const AX: &str = "from l.N use N\n\naxiom pub given : N\n";
/// A hole, over an axiom.
const H: &str =
    "from l.N use N, z\nfrom l.Ax use given\n\npub h : N\nh = ?\n\npub g : N\ng = given\n";
/// An axiom, in a module that rests on the hole; and what rests on an axiom that is built in, of which no module has a row.
const UH: &str = "from Prim.Axiom use Lem, lem\nfrom l.N use N\nfrom l.H use h\n\naxiom pub axUH : N\n\npub uh : N\nuh = h\n\npub em : Lem {0}\nem = lem\n";
/// A hole whose type rests on the hole two modules down, over that axiom.
const TOP: &str = "from l.N use N\nfrom l.UH use uh, axUH\n\npub t : N\nt = uh\n\npub t2 : N\nt2 = axUH\n\npub th : Id N uh uh\nth = ?\n";
/// What a native extension answers.
const NB: &str = "from Prim.Native.Nat use ℕ, ◌^◌\n\npub b : Id ℕ (2 ^ 10) 1024\nb = refl\n";
/// The same, and a hole.
const NH: &str = "from Prim.Native.Nat use ℕ, ◌^◌\nfrom l.NB use b\n\npub p : Id ℕ (2 ^ 11) 2048\np = refl\n\npub nh : ℕ\nnh = ?\n";
/// The same, an axiom, and what rests on that hole.
const NT: &str = "from Prim.Native.Nat use ℕ, ◌^◌\nfrom l.NH use nh\n\naxiom pub axNT : ℕ\n\npub q : ℕ\nq = nh\n\npub r : Id ℕ (2 ^ 5) 32\nr = refl\n";
/// It reaches no hole, no axiom and no extension.
const CLEAN: &str = "from l.N use N, z\n\npub c : N\nc = z\n";

const FILES: [(&str, &str); 10] = [
    (
        "Lib",
        "pub mod N\npub mod Ax\npub mod H\npub mod UH\npub mod Top\npub mod NB\npub mod NH\npub mod NT\npub mod Clean\n",
    ),
    ("N", N),
    ("Ax", AX),
    ("H", H),
    ("UH", UH),
    ("Top", TOP),
    ("NB", NB),
    ("NH", NH),
