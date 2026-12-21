// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library with HOLES is served from the cache under `--allow-holes`: a module
//! all of whose declarations are admitted or stand in by their signatures gets a checked artifact
//! that states its holes, a holed declaration gets a record, and the modules above cache too.
//! What a warm run prints and reports is what a run from source does. A run WITHOUT the flag
//! uses nothing of it and leaves the files alone. No assumption comes in unreported.
//!
//! A check of a DIRECTORY under the flag goes by the records of what was judged: from the second run on a module that reaches nothing that has changed stands, unopened, and its
//! file is not looked at. So the tests here that check the directory more than once run on both roads ([`Rig::on`]): with the records; and behind them, where every module is visited and its
//! file is judged and loaded, which is what those tests were written for. (`cli_with_holes.rs` holds what the command says where modules stand.)

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// `Base` has a hole; `Mid`, without one, rests on it; `Top` has two holes and an admitted lemma.
const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\nabbrev pub plus-zero : (n : ℕ) → Id ℕ (plus n zero) n\nplus-zero n = ?\n";
const MID: &str = "from t.Base use ℕ, zero, plus, plus-zero\n\nabbrev pub twice : (n : ℕ) → Id ℕ (plus (plus n zero) zero) (plus n zero)\ntwice n = plus-zero (plus n zero)\n";
const TOP: &str = "from t.Base use ℕ, zero, suc, plus\nfrom t.Mid use twice\n\nabbrev pub one : ℕ\none = suc zero\n\nabbrev pub first : (n : ℕ) → Id ℕ (plus zero n) n\nfirst n = ?\n\nabbrev pub second : (n : ℕ) → Id ℕ (plus one n) (suc n)\nsecond n = ?here\n";

fn fresh(tag: &str) -> PathBuf {
    option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-holes-cached-{tag}-{}", common::unique()))
}

struct Rig {
    project: PathBuf,
    cache: PathBuf,
    /// the records of what was judged are removed before each run
    behind_the_records: bool,
}

impl Rig {
    fn new(tag: &str) -> Rig {
        Rig::on(tag, false)
    }

    /// `behind_the_records`: both records of what was judged are removed from the cache directory before each run, so that every module is visited.
    fn on(tag: &str, behind_the_records: bool) -> Rig {
        let rig = Rig {
            project: fresh(&format!("{tag}-project")),
            cache: fresh(&format!("{tag}-cache")),
            behind_the_records,
        };
        std::fs::create_dir_all(rig.project.join("src")).expect("mkdir");
        common::write(rig.project.join("antt-project.json"), r#"{"name":"t"}"#).expect("written");
        for (name, text) in [("Base", BASE), ("Mid", MID), ("Top", TOP)] {
            rig.write(name, text);
        }
        rig
    }

    fn write(&self, module: &str, text: &str) {
        common::write(self.project.join(format!("src/{module}.antt")), text).expect("written");
    }

    fn forget_the_records(&self) {
        for record in ["judged", "judged-with-holes"] {
            let _ = std::fs::remove_file(self.cache.join(record));
        }
    }

    fn antt(&self, args: &[&str]) -> Output {
        if self.behind_the_records {
            self.forget_the_records();
        }
        Command::new(common::antt_program())
            .current_dir(&self.project)
            .env("ANTT_CACHE_DIR", &self.cache)
            .env_remove("ANTT_CACHE_DEBUG")
            .args(args)
            .output()
            .expect("antt runs")
    }

    /// Every file of the cache directory with its bytes; `artifacts`: the checked artifacts at the modules' first places only.
    fn files(&self, artifacts: bool) -> Vec<(PathBuf, Vec<u8>)> {
        let mut todo = vec![self.cache.clone()];
        let mut out = Vec::new();
        while let Some(d) = todo.pop() {
            for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
                let p = e.path();
                if p.is_dir() {
                    todo.push(p);
                } else if !artifacts
                    // (not a record pack, nor a record of what was judged, which a check of a directory makes)
                    || (d == self.cache && p.to_string_lossy().ends_with(".oantt"))
                {
                    out.push((p.clone(), std::fs::read(&p).expect("read")));
                }
            }
        }
        out.sort();
        out
    }

    fn artifact_of(&self, module: &str) -> PathBuf {
        (self.files(true).into_iter().map(|(p, _)| p))
            .find(|p| {
                p.file_name()
                    .is_some_and(|n| n.to_string_lossy() == format!("t.{module}.oantt"))
            })
            .unwrap_or_else(|| panic!("no artifact of {module}"))
    }
}

impl Drop for Rig {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.project);
        let _ = std::fs::remove_dir_all(&self.cache);
    }
}

fn text(out: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// stderr without the summary lines, which say how each module came in.
fn sans_summaries(err: &str) -> String {
    (err.lines()
        .filter(|l| !l.contains("declaration(s) admitted")))
    .collect::<Vec<_>>()
    .join("\n")
}

/// A report as data, without what says how things came in or how long they took.
fn report(out: &Output) -> serde_json::Value {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(o) => {
                for k in [
                    "origin",
                    "elaborated_this_run",
                    "reused",
                    "reused_declarations",
                    "kernel_checked",
                    "counters",
                    "elaboration_from_cache",
                    "on_trust",
                    "on_trust_elsewhere",
                    "clean",
                    // (no record holds it)
                    "block_parameters",
                ] {
                    o.remove(k);
                }
                o.values_mut().for_each(strip);
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut v = serde_json::from_slice(&out.stdout).expect("one JSON document");
    strip(&mut v);
    v
}

/// Where two reports differ: the paths, each with both values.
fn differences(a: &serde_json::Value, b: &serde_json::Value) -> Vec<String> {
    fn walk(a: &serde_json::Value, b: &serde_json::Value, at: &str, out: &mut Vec<String>) {
        use serde_json::Value::{Array, Object};
        match (a, b) {
            (Object(x), Object(y)) => {
                for k in x.keys().chain(y.keys().filter(|k| !x.contains_key(*k))) {
                    let null = serde_json::Value::Null;
                    let (p, q) = (x.get(k).unwrap_or(&null), y.get(k).unwrap_or(&null));
                    walk(p, q, &format!("{at}.{k}"), out);
                }
            }
            (Array(x), Array(y)) if x.len() == y.len() => {
                for (i, (p, q)) in x.iter().zip(y).enumerate() {
                    walk(p, q, &format!("{at}[{i}]"), out);
                }
            }
            _ if a == b => {}
            _ => out.push(format!("{at}: {a} / {b}")),
        }
    }
    let mut out = Vec::new();
    walk(a, b, "", &mut out);
    out
}

/// The artifact at `path` with each header line put through `change` and its head and digest lines made again,
/// as whoever can write the cache directory can.
fn with_header_lines(path: &Path, change: &dyn Fn(&str) -> String) {
    let bytes = std::fs::read(path).expect("the artifact");
    let (mut out, mut pos) = (Vec::new(), 0);
    while bytes[pos..].starts_with(b"--@ ") {
        let end = pos
            + bytes[pos..]
                .iter()
                .position(|&b| b == b'\n')
                .expect("a line")
            + 1;
        let line = std::str::from_utf8(&bytes[pos..end]).expect("text");
        if line.starts_with("--@ body ") {
            break;
        }
        pos = end;
        out.extend(change(line).into_bytes());
    }
    out.extend_from_slice(&bytes[pos..]);
    let out = antt_elab::artifact::resealed(&out).expect("a body line");
    common::write(path, out).expect("written");
}

#[test]
fn a_tree_of_holes_is_served_from_the_cache_and_says_what_a_run_from_source_says() {
    for behind_the_records in [false, true] {
        served(Rig::on("served", behind_the_records));
    }
}

/// The test above, on one of the two roads.
fn served(rig: Rig) {
    let flags = |cmd: &'static str, rest: &[&'static str]| -> Vec<&'static str> {
        [&[cmd, "--allow-holes"][..], rest].concat()
    };
    // the directory: cold, then every module loaded, the same counts
    let cold = text(&rig.antt(&flags("check", &["."]))).1;
    let out = rig.antt(&flags("check", &["."]));
    let warm = text(&out).1;
    assert_eq!(out.status.code(), Some(0), "{warm}");
    // (four modules: the three and the root)
    let counts = "4 module(s) (2 with holes";
    let totals = "4 declaration(s) admitted, 3 with holes admitted by their signatures (--allow-holes), 0 not";
    assert!(cold.contains(counts) && cold.contains(totals), "{cold}");
    assert!(
        warm.contains("4 module(s) (2 with holes; 4 unchanged, loaded from the cache")
            && warm.contains(totals),
        "{warm}"
    );
    // (loaded or elaborated, the goals are counted and not shown, and the library's line says how to see them)
    let pointer = "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file";
    assert!(
        cold.contains(pointer) && warm.contains(pointer),
        "{cold}{warm}"
    );
    // the file: its imports loaded, and its own groups installed, holes and all, once their goals have been worked out
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let first = text(&rig.antt(&flags("check", &["src/Top.antt"]))).1;
    assert!(first.contains(", 1 of 3 declaration group(s)"), "{first}");
    let out = rig.antt(&flags("check", &["src/Top.antt"]));
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), from_source.status.code(), "{stderr}");
    assert_eq!(stdout, text(&from_source).0);
    assert!(
        stdout.contains("?here") || stdout.contains("second/?0"),
        "{stdout}"
    );
    assert_eq!(
        sans_summaries(&stderr),
        sans_summaries(&text(&from_source).1)
    );
    assert!(
        stderr.contains(": 2 of 2 imported module(s)")
            && !stderr.contains("not cacheable")
            && stderr.contains(", 3 of 3 declaration group(s) of this file"),
        "{stderr}"
    );
    // the report: the same data, the same assumptions by name
    let from_source = rig.antt(&["report", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let out = rig.antt(&flags("report", &["src/Top.antt"]));
    assert_eq!(differences(&report(&out), &report(&from_source)), [""; 0]);
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["verdict"], "accepted:with-holes");
    assert_eq!(
        v["trust"]["assumed"],
        serde_json::json!(["t.Base.plus-zero", "t.Top.first", "t.Top.second"])
    );
    assert_eq!(v["trust"]["clean"], false);
}

/// A hole two modules down is named by what rests on it, from source and from the cache alike, and
/// not by what does not.
#[test]
fn a_hole_two_modules_down_is_named_from_the_cache_too() {
    let rig = Rig::new("removes");
    rig.write(
        "Top",
        "from t.Base use ℕ, zero, plus\nfrom t.Mid use twice\n\nabbrev pub at-zero : Id ℕ (plus (plus zero zero) zero) (plus zero zero)\nat-zero = twice zero\n\nabbrev pub clean : ℕ\nclean = plus zero zero\n",
    );
    // from source; into an empty cache; out of it
    for (cache, reused) in [(&["--no-cache"][..], false), (&[], false), (&[], true)] {
        let out = rig.antt(&[&["report", "--allow-holes"], cache, &["src/Top.antt"]].concat());
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let rests_on = |k: usize| v["declarations"][k]["depends_on_holes"].clone();
        assert_eq!(v["declarations"][0]["status"], "admitted", "{cache:?}");
        assert_eq!(v["declarations"][0]["reused"], reused, "{cache:?}");
        assert_eq!(
            rests_on(0),
            serde_json::json!(["t.Base.plus-zero"]),
            "{cache:?}"
        );
        assert_eq!(rests_on(1), serde_json::json!([]), "{cache:?}");
    }
}

/// What the record lists as resting on a hole in `P` is of `P`'s items alone. `A` brings `P` before its child. So one process begins `P`, finds the path, and meanwhile checks the
/// child, whose names begin with `P`'s.
#[test]
fn the_record_does_not_list_a_childs_hole_for_its_parent() {
    let rig = Rig::new("child");
    std::fs::create_dir_all(rig.project.join("src/P")).expect("mkdir");
    let v = "abbrev pub v : Type 1\nv = ";
    rig.write("P/C", &format!("{v}Type 0\n\npub h : Type 1\nh = ?\n"));
    rig.write("P", &format!("pub mod C\n\n{v}t.P.C.v\n"));
    rig.write("A", &format!("from t.P use v as p\n\n{v}p\n"));
    rig.antt(&["check", "--allow-holes", "-j", "1", "."]);
    let record = std::fs::read(rig.cache.join("judged-with-holes")).expect("written");
    let listed = record.windows(9).filter(|it| it == b"t.P.C.h\":").count();
    assert_eq!(listed, 1);
}

/// A cached module that rests on a hole is loaded, so that it can be told so; one that cannot rest on it is left unopened. A module may have TWO TURNS: `K` is
/// edited, and now names by a path a module that has not had its turn, so it waits for that one. What of `K` rests on the hole is asked after each of its turns, and not after the
/// first alone, when nothing of it was in the kernel: else `T`, whose file stands, would be left, and a host would read "no holes" of `up`. So would `U`, which rests on the hole
/// through a data type of `K`.
#[test]
fn what_stands_above_a_module_that_waited_for_another_is_still_loaded_for_the_hole_beneath() {
    // (It is of the road behind the records: where nothing is edited the modules would else stand, and none would be loaded or left.)
    let rig = Rig::on("waits", true);
    for gone in ["Base", "Mid", "Top"] {
        std::fs::remove_file(rig.project.join(format!("src/{gone}.antt"))).expect("removed");
    }
    let k = "from t.A use N\nfrom t.H use h\n\npub k : N\nk = h\n\npub data D : Type 0 where\n  mk : Id N h h → D\n";
    for (name, text) in [
        (
            "Lib",
            "pub mod A\npub mod H\npub mod K\npub mod T\npub mod U\npub mod C\npub mod Z\n",
        ),
        ("A", "pub data N : Type 0 where\n  z : N\n  s : N → N\n"),
        (
            "H",
            "from t.A use N, z\n\npub h : N\nh = ?\n\npub idle : N\nidle = z\n",
        ),
        ("K", k),
        (
            "T",
            "from t.A use N\nfrom t.K use k\n\npub up : N\nup = k\n",
        ),
        ("U", "from t.K use D\n\npub u : D → D\nu d = d\n"),
        (
            "C",
            "from t.A use N\nfrom t.H use idle\n\npub c : N\nc = idle\n",
        ),
        ("Z", "from t.A use N, z\n\npub q : N\nq = z\n"),
    ] {
        rig.write(name, text);
    }
    let said_of_the_cache = || {
        rig.forget_the_records();
        let out = Command::new(common::antt_program())
            .current_dir(&rig.project)
            .env("ANTT_CACHE_DIR", &rig.cache)
            .env("ANTT_CACHE_DEBUG", "1")
            .args(["check", "--allow-holes", "-j", "1", "."])
            .output()
            .expect("antt runs");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let of = |said: &str, module: &str| -> Vec<String> {
        let begins = format!("antt: cache: t.{module}: ");
        (said.lines().filter(|line| line.starts_with(&begins)))
            .map(|line| line[begins.len()..].to_string())
            .collect()
    };
    let loaded = |said: &str, module: &str| {
        (of(said, module).iter()).any(|line| line.starts_with("loaded ("))
    };
    said_of_the_cache();
    // (nothing edited: what rests on the hole is loaded, what cannot is left)
    let warm = said_of_the_cache();
    assert!(
        loaded(&warm, "K") && loaded(&warm, "T") && loaded(&warm, "U"),
        "{warm}"
    );
    assert!(!loaded(&warm, "C") && !loaded(&warm, "Z"), "{warm}");
    rig.write("K", &format!("{k}\npub k2 : N\nk2 = t.Z.q\n"));
    let edited = said_of_the_cache();
    let elaborated = (of(&edited, "K").iter()).any(|line| line.starts_with("elaborating"));
    assert!(elaborated, "PREMISE: {edited}");
    assert!(loaded(&edited, "T") && loaded(&edited, "U"), "{edited}");
    assert!(!loaded(&edited, "C"), "{edited}");
}

/// `ANTT_CACHE_DEBUG` says at the end of a check how the session's terms came in (docs/packaging.md): how many modules were loaded whole and how many opened by need, and HOW MANY
/// ITEMS entered on each road, with the nodes that they took. The line's counts are held to the lines that the same run prints of each module.
/// - Under `--allow-holes`, nothing edited, the records of what was judged removed: `Base` states a hole, and `Mid` and `Top` rest on one or state one: all three are loaded whole.
/// - With no hole, and `Top` edited: the two others are opened by need, and not all of `Base` enters.
/// - With a chain of modules edited and `-j 2`: it is printed once.
#[test]
fn the_cache_says_how_the_sessions_terms_came_in() {
    let rig = Rig::new("roads");
    common::write(
        rig.project.join("src/Lib.antt"),
        "pub mod Base\npub mod Mid\npub mod Side\npub mod Top\n",
    )
    .expect("written");
    rig.write(
        "Side",
        "from t.Base use ℕ, zero\n\npub side : ℕ\nside = zero\n",
    );
    let numbers = |line: &str| -> Vec<usize> {
        (line.split(|c: char| !c.is_ascii_digit()))
            .filter(|word| !word.is_empty())
            .map(|word| word.parse().expect("a number"))
            .collect()
    };
    // the line's twelve numbers and what follows them; and the same counts made of the run's lines on each module: loaded whole (modules, items), opened by need (modules,
    // items at the openings, items that the files hold)
    let all_told = |flags: &[&str]| -> (Vec<usize>, String, [usize; 5]) {
        let out = Command::new(common::antt_program())
            .current_dir(&rig.project)
            .env("ANTT_CACHE_DIR", &rig.cache)
            .env("ANTT_CACHE_DEBUG", "1")
            .args([&["check"], flags, &["."]].concat())
            .output()
            .expect("antt runs");
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        let lines: Vec<&str> = (said.lines())
            .filter_map(|line| line.strip_prefix("antt: cache: all told: "))
            .collect();
        assert_eq!(lines.len(), 1, "{said}");
        let at = lines[0].find("; arena: ").expect("the arena") + "; arena: ".len();
        let end = lines[0][at..].find(" nodes").expect("its nodes") + at + " nodes".len();
        let (counts, rest) = lines[0].split_at(end);
        let mut by_module = [0; 5];
        for line in said.lines().filter(|line| line.contains(": loaded (")) {
            let of = numbers(&line[line.find(": loaded (").expect("found")..]);
            match line.ends_with("kernel items, admitted on trust)") {
                true => (by_module[0], by_module[1]) = (by_module[0] + 1, by_module[1] + of[0]),
                false => {
                    by_module[2] += 1;
                    by_module[3] += of[0];
                    by_module[4] += of[1];
                }
            }
        }
        (numbers(counts), rest.to_string(), by_module)
    };
    all_told(&["--allow-holes", "-j", "1"]);
    rig.forget_the_records();
    let (told, rest, by_module) = all_told(&["--allow-holes", "-j", "1"]);
    assert_eq!(told.len(), 12, "{told:?}");
    assert_eq!((told[0], told[1]), (by_module[0], by_module[1]), "{told:?}");
    assert_eq!(told[0], 3, "{told:?}");
    assert!(
        told[1] > 0 && told[2] > 0 && told[2] <= told[11],
        "{told:?}"
    );
    assert_eq!(rest, "");
    // no hole any more
    rig.write(
        "Base",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\npub idle : ℕ\nidle = plus zero zero\n",
    );
    rig.write(
        "Mid",
        "from t.Base use ℕ, zero\n\npub mid : ℕ\nmid = zero\n",
    );
    let top = "from t.Base use ℕ, zero, suc\nfrom t.Mid use mid\n\npub one : ℕ\none = suc mid\n";
    rig.write("Top", top);
    all_told(&["-j", "1"]);
    rig.write("Top", &format!("{top}\npub two : ℕ\ntwo = suc one\n"));
    let (told, rest, by_module) = all_told(&["-j", "1"]);
    let [
        whole,
        _,
        _,
        by_need,
        held,
        entered,
        at_openings,
        nodes,
        nodes_at_openings,
        _bodies_left,
        _bodies_given,
        arena,
    ] = told[..]
    else {
        panic!("ten numbers: {told:?}")
    };
    assert_eq!((whole, by_need), (0, 2), "{told:?}");
    assert_eq!(
        (by_need, at_openings),
        (by_module[2], by_module[3]),
        "{told:?}"
    );
    assert!(
        held > 0 && at_openings > 0 && entered >= at_openings,
        "{told:?}"
    );
    // (`plus` and `idle` stay out)
    assert!(entered < by_module[4], "{told:?} {by_module:?}");
    assert!(
        nodes_at_openings > 0 && nodes >= nodes_at_openings && nodes < arena,
        "{told:?}"
    );
    assert_eq!(rest, "");
    // `Mid` is made first, for which `Base` is opened by need; then `Side` and `Top`, neither above the other, with two jobs: so a copy is made after something was opened
    rig.write(
        "Side",
        "from t.Base use ℕ, suc\nfrom t.Mid use mid\n\npub side : ℕ\nside = suc mid\n",
    );
    all_told(&["-j", "1"]);
    rig.write(
        "Mid",
        "from t.Base use ℕ, zero, suc\n\npub mid : ℕ\nmid = suc zero\n",
    );
    rig.write(
        "Side",
        "from t.Base use ℕ, suc\nfrom t.Mid use mid\n\npub side : ℕ\nside = suc (suc mid)\n",
    );
    rig.write(
        "Top",
        &format!("{top}\npub three : ℕ\nthree = suc (suc one)\n"),
    );
    // (without their files: so small an edit would get no copies)
    for module in ["Side", "Top"] {
        std::fs::remove_file(rig.cache.join(format!("t.{module}.oantt"))).expect("removed");
    }
    let (told, rest, by_module) = all_told(&["-j", "2"]);
    assert_eq!(rest, "");
    // (it goes on by need: `idle` still stays out)
    assert_eq!(told[3], 1, "{told:?}");
    assert!(told[5] >= told[6] && told[6] > 0, "{told:?}");
    assert!(by_module[4] > told[5], "{told:?} {by_module:?}");
}

/// One hole filled: that declaration is elaborated, the file's other hole is installed with its goal.
#[test]
fn filling_one_hole_elaborates_that_declaration_alone() {
    let rig = Rig::new("filled");
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    assert_eq!(rig.antt(&flags).status.code(), Some(0));
    rig.write("Top", &TOP.replace("first n = ?", "first n = refl"));
    let out = rig.antt(&flags);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(
        stderr.contains("2 declaration(s) admitted, 0 rejected, 1 with holes")
            && stderr.contains(", 2 of 3 declaration group(s) of this file"),
        "{stderr}"
    );
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(stdout, text(&from_source).0);
}

/// A check of the folder only counts goals, and leaves nothing that a check of the file shows in their place.
#[test]
fn a_files_goals_are_whole_after_a_check_of_the_folder() {
    let rig = Rig::new("counted");
    assert_eq!(
        rig.antt(&["check", "--allow-holes", "."]).status.code(),
        Some(0)
    );
    let file = std::fs::read(rig.artifact_of("Top")).expect("written");
    assert!(String::from_utf8_lossy(&file).contains("\"counted\":true"));
    let after = rig.antt(&["check", "--allow-holes", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(text(&after).0, text(&from_source).0);
}

/// The constant of the `unfold … in` is read by `cc`, and is not admitted beside a hole or a refusal.
#[test]
fn a_sketch_that_reads_the_constant_of_an_unfold_in_is_cached() {
    let rig = Rig::new("unfold-in");
    let with = |shut: &str| {
        format!(
            "from t.Base use ℕ, zero, suc\n\nshut : Type 0\nshut = {shut}\n\np : ℕ × ℕ\n\
             p = let x : ℕ = unfold shut in (let y : shut = zero in y) in let q : Path ℕ x x = cc in (zero, ?)\n"
        )
    };
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    rig.write("Top", &with("ℕ"));
    assert_eq!(rig.antt(&flags).status.code(), Some(0));
    let (_, again) = text(&rig.antt(&flags));
    assert!(again.contains(", 2 of 2 declaration group(s)"), "{again}");
    rig.write("Top", &with("ℕ × ℕ"));
    assert_eq!(rig.antt(&flags).status.code(), Some(1));
    let refused = "(let u : Path ℕ zero (suc zero) = cc in zero)";
    rig.write("Top", &with("ℕ").replace('?', refused));
    let [first, again] = [(); 2].map(|()| text(&rig.antt(&["check", "src/Top.antt"])));
    assert_eq!(first.0, again.0);
    let kept = again.1.contains(", 2 of 2 declaration group(s)");
    assert!(kept && again.1.contains("1 rejected"), "{}", again.1);
}

/// A goal shows its type's normal form, which goes through bodies the declaration's elaboration never
/// opened. They are reads of its record all the same: when such a body changes, the goal is
/// computed again.
#[test]
fn a_goals_normal_form_follows_a_body_it_went_through() {
    let rig = Rig::new("normal");
    let base = |two: &str| format!("{BASE}\nabbrev pub two : ℕ\ntwo = {two}\n");
    rig.write("Base", &base("suc (suc zero)"));
    rig.write(
        "Top",
        "from t.Base use ℕ, two\n\nabbrev pub same : Id ℕ two two\nsame = ?h\n",
    );
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let first = text(&rig.antt(&flags)).0;
    let two = "ℕ 2 2";
    assert!(first.contains(two), "{first}");
    assert_eq!(text(&rig.antt(&flags)).0, first);
    rig.write("Base", &base("suc zero"));
    let after = text(&rig.antt(&flags)).0;
    assert!(!after.contains(two), "{after}");
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(after, text(&from_source).0);
}

/// How a goal spells a constructor depends on which other data types have one of that name. That
/// is a read of its record too: a second `suc` declared in the import changes the goal's text.
#[test]
fn a_goals_text_follows_how_a_constructor_is_spelled() {
    let rig = Rig::new("spelled");
    let base = |more: &str| {
        format!("{BASE}\nabbrev pub T : Type 0\nT = (n : ℕ) → Id ℕ n (suc n) → Id ℕ n n\n{more}")
    };
    rig.write("Base", &base(""));
    rig.write(
        "Top",
        "from t.Base use T\n\nabbrev pub lem : T\nlem = λ n p. ?\n",
    );
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let first = text(&rig.antt(&flags)).0;
    assert_eq!(text(&rig.antt(&flags)).0, first);
    rig.write("Base", &base("\npub data M : Type 0 where\n  suc : M\n"));
    let after = text(&rig.antt(&flags)).0;
    assert_ne!(after, first);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(after, text(&from_source).0);
}

/// A goal writes a type of paths as `Path`, and as `Prim.Path` where the bare word means something else. The header brings a library's own `Path`, which
/// reads as the prelude's. A declaration of that name comes above the goal: it is refused, since the header has the name, and to a reader it hides the
/// word all the same, so the goal has the longer word. Then the declaration goes. While it stands the header gives no way to write the word for one item.
