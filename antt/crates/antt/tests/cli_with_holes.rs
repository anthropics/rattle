

































                "axioms_not_accepted": m["axioms_not_accepted"],
                "Clean",
                "counts": m["counts"],
                "declaration_reports": m["declaration_reports"],
                "holes": m["holes"],
                "name": m["name"],
                "over_refused_bodies": m["over_refused_bodies"],
                "stopped": m["stopped"],
                "unused_use": m["unused_use"],
                "verdict": m["verdict"],
                .collect(),
                .collect(),
                .filter(|line| speaks_of_trust(line))
                .map(however_it_came)
                .map(|m| (word(&m["name"]), word(&m["checked_file"]["found"])))
                format!("{}\naxiom pub axC : N\n", CLEAN.replace("c = z", "c = ?")),
            !what.starts_with("a comment"),
            " installed from their records",
            " taken from the cache import an extension's module themselves",
            "(--no-cache checks everything)",
            "a comment at the top",
            "a comment in the middle",
            "a comment low",
            "an axiom added",
            "Both",
            "from l.N use N, z\nfrom l.H use h\n\npub x : N\nx = h\n\npub y : N\ny = z\n",
            "from l.N use N\nfrom l.Bad use bad\n\npub x : N\nx = bad\n\npub h : N\nh = ?\n",
            "H",
            "l.Ax.given",
            "l.H.h",
            "l.NH.nh",
            "l.NT.axNT",
            "l.Top.th",
            "l.UH.axUH"
            "PREMISE, {what}: some stand and some are visited: {:?}",
            "PREMISE, {what}: what a run says moves"
            "Prim.Axiom.lem",
            "U",
            "{at}: `antt report`'s {key}, over the cache, and with no cache"
            &[(
            &[("Ax", commented(AX)), ("NB", commented(NB))],
            &[("Top", commented(TOP)), ("NT", commented(NT))],
            &[("UH", commented(UH)), ("NH", commented(NH))],
            &first,
            &format!("from l.N use N, z\n\npub h : N\nh = {body}\n\npub k : N\nk = z\n"),
            &format!("{what}, with everything standing"),
            &format!("{what}, with some standing"),
            &from_nothing,
            &from_nothing,
            &second,
            (1..FILES.len()).contains(&standing(&first)),
            (modules.iter().find(|m| m["name"] == name)).expect("an entry")
            )],
            .args([sub, ".", "-j", "1", "--allow-holes"])
            .collect();
            .collect::<Vec<_>>(),
            .count()
            .current_dir(&self.0)
            .env_remove("ANTT_CACHE_DEBUG");
            .filter(|found| *found == "stands-as-judged")
            .flat_map(|rows| rows.iter())
            .join(format!("antt-with-holes-{tag}-{}", std::process::id()));
            .map(|d| json!([d["name"], d["depends_on_refused"]]))
            .map(|l| [&l["sums"]["modules_with_holes"], &l["sums"]["admitted_by_signature"]])
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .unwrap_or_else(|e| panic!("no JSON ({e}), status {status:?}:\n{stdout}\n{stderr}"));
            _ => ("", begins - 1),
            b';' => (")", begins),
            cached.report[key], from_nothing.report[key],
            first.found
            found: (doc["modules"].as_array().expect("modules").iter())
            hold(&format!("{body}, {run}"), &p.says(true), &from_nothing);
            json!({
            let modules = from_nothing.report["modules"].as_array().expect("modules");
            line.truncate(at);
            lines: (stdout.lines().chain(stderr.lines()))
            moved,
            None => command.arg("--no-cache"),
            p.write(module, text);
            p.write(module, text);
            report: told_by(&doc),
            Some(cache) => command.env("ANTT_CACHE_DIR", self.0.join(cache)),
            statuses: (status, checked),
            })
        !from_nothing.lines.is_empty(),
        "admitted": doc["sums"]["admitted"],
        "assum",
        "assumed": doc["trust"]["assumed"],
        "axiom",
        "axioms": doc["axioms"],
        "axioms_not_accepted": doc["axioms_not_accepted"],
        "exit_status": doc["exit_status"],
        "extension",
        "forms",
        "hole",
        "Lib",
        "libraries": (doc["libraries"].as_array().expect("libraries").iter())
        "modules": modules,
        "modules_with_errors": doc["sums"]["modules_with_errors"],
        "native",
        "native_extensions": doc["trust"]["native_extensions"],
        "native_extensions_by_the_project_file": doc["trust"]["native_extensions_by_the_project_file"],
        "not_admitted": doc["sums"]["not_admitted"],
        "PREMISE"
        "PREMISE"
        "PREMISE"
        "PREMISE: `antt check` speaks of them"
        "pub mod N\npub mod Ax\npub mod H\npub mod UH\npub mod Top\npub mod NB\npub mod NH\npub mod NT\npub mod Clean\n",
        "refused definition",
        "verdict": doc["verdict"],
        "{at}: the exit statuses"
        "{at}: the lines of `antt check`, over the cache, and with no cache"
        &[("Lib", "pub mod A\npub mod B\n"), ("A", A), ("B", B)],
        (
        (
        (
        (
        (
        (
        ("?", "accepted:with-holes", json!([])),
        ("_", "accepted:with-holes", json!([["x", ["l.H.h"]]])),
        ("a hole dug", &[("Clean", CLEAN.replace("c = z", "c = ?"))]),
        ("a hole filled", &[("H", H.replace("h = ?", "h = z"))]),
        ("Bad", "from l.N use N\n\npub bad : N N\nbad = N\n"),
        ("H", ""),
        ("Lib", "pub mod N\npub mod Bad\npub mod Both\n"),
        ("Lib", "pub mod N\npub mod H\npub mod U\npub mod W\n"),
        ("N", "accepted:with-holes", json!([["x", ["l.H.h"]]])),
        ("N", N),
        ("N", N),
        ("W", "from l.N use N\nfrom l.U use y\n\npub w : N\nw = y\n"),
        ("z", "accepted", json!([])),
        (out.status.code(), text(&out.stdout), text(&out.stderr))
        (said.found.values())
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        .any(|words| clause.contains(words))
        .collect();
        .filter(|clause| !of_the_cache_alone(clause)))
        .iter()
        .map(|m| {
        .replace(", 0 rejected", "")
        .replace(", 0 with holes", "");
        .split("; ")
        // (not the axiom that the last edit adds)
        [
        ]
        ]),
        assert!(
        assert_eq!(
        assert_eq!(
        assert_eq!(entry("l.U")["verdict"], of_the_user, "{body}");
        assert_eq!(entry("l.W")["verdict"], "accepted", "{body}");
        assert_eq!(json!(told), over, "{body}");
        assert_eq!(said(&despite), body == "_", "{body}");
        assert_eq!(said(&named), over != json!([]), "{body}");
        assert_eq!(standing(&second), FILES.len(), "{what}: {:?}", second.found);
        before = from_nothing;
        cached.lines, from_nothing.lines,
        cached.statuses, from_nothing.statuses,
        command
        for (module, text) in files {
        for (module, text) in files {
        for run in ["after the edit", "standing"] {
        from_nothing.report["assumed"],
        from_nothing.report["axioms"],
        from_nothing.report["native_extensions"],
        hold(
        hold(
        if let Some(at) = line.find(from) {
        json!([
        json!(["nat"]),
        json!(["Prim.Axiom.lem", "l.Ax.given", "l.NT.axNT", "l.UH.axUH"]),
        let (checked, stdout, stderr) = self.antt("check", cached.then_some("cache-of-check"));
        let (closes, begins) = match line.as_bytes()[begins] {
        let (status, stdout, stderr) = self.antt("report", cached.then_some("cache-of-report"));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let begins = line[..at].rfind([';', '(']).expect("it stands in brackets");
        let despite = |line: &String| line.contains("1 usable by signature despite undetermined");
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let doc: Value = serde_json::from_str(&stdout)
        let ends = at + line[at..].find("))").expect("the brackets close") + 2;
        let entry = |name: &str| {
        let first = p.says(true);
        let from_nothing = p.says(false);
        let from_nothing = p.says(false);
        let moved = from_nothing.report != before.report;
        let mut command = Command::new(common::antt_program());
        let named = |line: &String| line.ends_with("not proved yet: x (on l.H.h)");
        let out = command.output().expect("antt runs");
        let p = Project(dir);
        let project = r#"{"native-extensions": ["nat"], "axioms": ["l.Ax.given", "l.UH.axUH", "l.NT.axNT", "Prim.Axiom.lem"], "name": "l"}"#;
        let said = |what: &dyn Fn(&String) -> bool| from_nothing.lines.iter().any(what);
        let second = p.says(true);
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        let told: Vec<Value> = (entry("l.U")["over_refused_bodies"].as_array().iter())
        line.replace_range(begins..ends, closes);
        match cache {
        None => clause.to_string(),
        p
        p.write(
        Said {
        Some((who_enabled_it, _)) => format!("{who_enabled_it})"),
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        std::fs::write(dir.join("antt-project.json"), project).expect("a file");
        std::fs::write(self.0.join("src").join(format!("{module}.antt")), text).expect("a file");
        }
        }
        }
        }
        }
        })
        };
        };
        };
    "from l.N use N, z\nfrom l.Ax use given\n\npub h : N\nh = ?\n\npub g : N\ng = given\n";
    (
    ("Ax", AX),
    ("Clean", CLEAN),
    ("H", H),
    ("N", N),
    ("NB", NB),
    ("NH", NH),
    ("NT", NT),
    ("Top", TOP),
    ("UH", UH),
    (line
    ),
    );
    );
    );
    );
    );
    );
    );
    .any(|word| line.contains(word))
    .collect::<Vec<_>>()
    .iter()
    .join("; ")
    .map(|clause| match clause.split_once("): it answered in ") {
    // "(3 with holes; 7 unchanged, loaded from the cache (elaboration taken from it))" is "(3 with holes)"; with no hole there is no bracket
    // (at the end, so that no place moves)
    /// [`told_by`]
    /// `antt <sub> . -j 1 --allow-holes`, over the cache directory `cache` of the project, or with `--no-cache`: the exit status, stdout, stderr.
    /// by module: what `antt report` made of its checked file. It is not compared: a test reads off it which modules stood.
    /// the exit statuses of the two commands
    /// the lines of `antt check`, of both streams, that speak of a hole, an axiom, an assumption or an extension, each without what says how its module came
    /// What the two commands say ([`Said`]). Each has a cache directory of its own, so that each meets every state of the record: the one that ran first would else leave the other nothing to visit.
    [
    ]
    ] {
    ];
    ];
    ];
    assert!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(before.statuses, (Some(0), Some(0)));
    assert_eq!(from_nothing.report["verdict"], "accepted:with-holes");
    assert_eq!(from_nothing.statuses, (Some(1), Some(1)));
    assert_eq!(second.found["l.Both"], "stands-as-judged");
    assert_eq!(standing(&second), FILES.len(), "{:?}", second.found);
    const A: &str = "\
    const B: &str = "\
    fn antt(&self, sub: &str, cache: Option<&str>) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str, files: &[(&str, &str)]) -> Project {
    fn says(&self, cached: bool) -> Said {
    fn write(&self, module: &str, text: &str) {
    for (body, of_the_user, over) in [
    for (what, files) in edits {
    for from in [" (unchanged since it was last checked", ", in "] {
    for key in from_nothing.report.as_object().expect("an object").keys() {
    found: BTreeMap<String, String>,
    g : N → N
    g m = let e : Path N x (s (s z)) = unfold x in λ _. s (s z) in m
    hold("after the edit", &p.says(true), &from_nothing);
    hold("into an empty cache", &p.says(true), &from_nothing);
    hold("into an empty cache", &p.says(true), &from_nothing);
    hold("standing", &second, &from_nothing);
    hold("with everything standing", &second, &from_nothing);
    if let Some(at) = line.find(" unchanged, loaded from the cache") {
    json!({
    let before = p.says(true);
    let commented = |text: &str| format!("{text}-- a comment\n");
    let edits: [(&str, &[(&str, String)]); 6] = [
    let files = [
    let files = [
    let from_nothing = p.says(false);
    let from_nothing = p.says(false);
    let from_nothing = p.says(false);
    let line = line.to_lowercase();
    let modules: Vec<Value> = (doc["modules"].as_array().expect("modules").iter())
    let mut before = from_nothing;
    let mut line = line
    let of_the_cache_alone = |clause: &&str| {
    let p = Project::new(
    let p = Project::new("both", &files);
    let p = Project::new("refused", &files);
    let p = Project::new("said", &FILES);
    let second = p.says(true);
    let second = p.says(true);
    let standing = |said: &Said| {
    lines: Vec<String>,
    p.write("A", &A.replace("w = z", "w = s z"));
    report: Value,
    statuses: (Option<i32>, Option<i32>),
    v.as_str().unwrap_or_default().to_string()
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
    })
    })
    };
    };
  s : N → N
  where
  z : N
";
";
#[test]
#[test]
#[test]
#[test]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`antt report DIR` shows no `depends_on_holes`, only what rests on a refused body: what rests on which hole is held at the API, in antt-elab's `tests/standing/with_holes.rs`.)
//! holds nothing of it, and all that the command says of holes, of axioms and of what is assumed has to come from the rows.
//! its verdict, its counts and every row. Of `antt check`: the exit status, and every printed line that speaks of a hole, an axiom, an assumption or an extension.
//! over one cache directory, run after run and edit after edit. A module that states a hole or rests on one stands as judged there, unopened, its rows kept on its line. So the kernel of such a run
//! standing, with some standing, and after each kind of edit. Of `antt report`: the verdict, the exit status, `"axioms"`, `"trust"."assumed"`, the extensions, the sums, and of each module, in order,
//! The record of what was judged UNDER `--allow-holes` (docs/packaging.md §4.3a), under the command itself: `antt check DIR --allow-holes` and `antt report DIR --allow-holes`
//! What is held: over a project with holes, axioms and a native extension above, in and below one another, the command says of them what a run with `--no-cache` says: with every module
///
/// A hole whose type rests on the hole two modules down, over that axiom.
/// A hole, over an axiom.
/// A line of `antt check DIR` without what says how a module came into the run, and how long that took.
/// A module that rests on a hole or on a refused body is not simply accepted, and its entry and a line of `antt check` name what rests on the refused body, with or without the cache.
/// A MODULE WITH A HOLE AND A SKIP stands on its file in part, and is counted as a run with no cache counts it: among the modules with errors alone.
/// A module's own line: of one that was elaborated it counts what was rejected and what has holes also where that is none, and ends in the seconds; of one that was taken from the cache it says
/// A project in a folder of its own, with its cache directories in it, removed on drop.
/// added.
/// An axiom, in a module that rests on the hole; and what rests on an axiom that is built in, of which no module has a row.
/// code goes on to say in how many of this run's own checks it answered.
/// It reaches no hole, no axiom and no extension.
/// modules stand and some are visited, and in the second, in which all stand again. The edits: a comment in the low modules, in the middle ones, in the top ones; a hole dug; a hole filled; an axiom
/// Of a project's report: all that it says of verdicts, holes, axioms, what is assumed and extensions, and nothing of how a module came into the run or how long that took.
/// so at its end. The library's line is a row of clauses. Of the modules it says in brackets how many were taken from the cache; some clauses speak of the cache alone; and the clause on native
/// THE COMMAND SAYS OF HOLES, AXIOMS AND WHAT IS ASSUMED WHAT A RUN WITH NO CACHE SAYS: from nothing; with everything standing; and after each kind of edit, in the first run, in which some
/// The same, an axiom, and what rests on that hole.
/// The same, and a hole.
/// unfolds, each of these is refused over the cache as it is from nothing.
/// What `antt report` and `antt check` say of a project under the flag.
/// What a native extension answers.
/// What the kernel read for an `unfold … in` counts where the form's constant does not stay: in a sketch, and in a try that was dropped. After an edit two definitions below what the form
];
abbrev pub w : N
abbrev pub w2 : N
c (s n) = g n
c z = ?
const AX: &str = "from l.N use N\n\naxiom pub given : N\n";
const CLEAN: &str = "from l.N use N, z\n\npub c : N\nc = z\n";
const FILES: [(&str, &str); 10] = [
const H: &str =
const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const NB: &str = "from Prim.Native.Nat use ℕ, ◌^◌\n\npub b : Id ℕ (2 ^ 10) 1024\nb = refl\n";
const NH: &str = "from Prim.Native.Nat use ℕ, ◌^◌\nfrom l.NB use b\n\npub p : Id ℕ (2 ^ 11) 2048\np = refl\n\npub nh : ℕ\nnh = ?\n";
const NT: &str = "from Prim.Native.Nat use ℕ, ◌^◌\nfrom l.NH use nh\n\naxiom pub axNT : ℕ\n\npub q : ℕ\nq = nh\n\npub r : Id ℕ (2 ^ 5) 32\nr = refl\n";
const TOP: &str = "from l.N use N\nfrom l.UH use uh, axUH\n\npub t : N\nt = uh\n\npub t2 : N\nt2 = axUH\n\npub th : Id N uh uh\nth = ?\n";
const UH: &str = "from Prim.Axiom use Lem, lem\nfrom l.N use N\nfrom l.H use h\n\naxiom pub axUH : N\n\npub uh : N\nuh = h\n\npub em : Lem {0}\nem = lem\n";
data No : Type 0 where
fn a_module_with_a_hole_beside_a_skip_is_counted_as_a_run_with_no_cache_counts_it() {
fn an_entry_tells_what_rests_on_a_refused_body() {
fn hold(at: &str, cached: &Said, from_nothing: &Said) {
fn however_it_came(line: &str) -> String {
fn speaks_of_trust(line: &str) -> bool {
fn the_command_says_of_holes_axioms_and_what_is_assumed_what_a_run_with_no_cache_says() {
fn told_by(doc: &Value) -> Value {
fn what_was_read_for_a_form_that_did_not_stay_holds_the_record() {
fn word(v: &Value) -> String {
from l.A use N, z, s, x
id : N → N
id n = n
impl Drop for Project {
impl Project {
k : Path N x (s (s z)) → No → (n : N) → Path N (id n) n
k e b n = same n
mod common;
pub c : N → N
pub data N : Type 0 where
pub r : (n : N) → Path N n n → Path N n n
pub u : Path N x (s (s z)) × N
pub u0 : Path N x (s (s z)) × N
pub v : N → N
r n p = first_of (rw (let e : Path N x (s (s z)) = unfold x in λ _. s (s z) in e), assumption)
row : (n : N) → Path N (id n) n
row n = first_of (rw (k (unfold x in λ _. s (s z)) search), simp same)
same : (n : N) → Path N (id n) n
same n = λ i. n
struct Project(std::path::PathBuf);
struct Said {
u = (unfold x in λ _. s (s z), ?)
u0 = (unfold x in λ _. s (s z), ?)
unfoldable pub x : N
unfolding id
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::process::Command;
v n = let e : Path N x (s (s z)) = unfold x in λ _. s (s z) in ?
w = z
w2 = s w
x = s w2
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
