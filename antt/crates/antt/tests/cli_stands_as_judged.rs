


















                    m["counts"],
                    m["declaration_reports"]
                    m["name"],
                    m["opened"],
                    m["origin"],
                    m["verdict"],
                    word(&m["checked_file"]["found"]),
                    word(&m["name"]),
                    word(&m["verdict"]),
                (
                )
                ])
                serde_json::json!([
             axiom {axiom} : Two\n\npub w : Two\nw = {axiom}\n"
             pub data Box : String → Type 0 where\n  box : (s : String) → Box s\n\npub so : Box \"{text}\"\nso = Box.box \"{text}\"\n\nabbrev pub text : {{s : String}} → Box s → String\ntext {{s}} _ = s\n\n\
             pub data Tag : Two → Type 0 where\n  tag : (t : Two) → Tag t\n\npub it : Tag Two.{two}\nit = Tag.tag Two.{two}\n\nabbrev pub two : {{t : Two}} → Tag t → Two\ntwo {{t}} _ = t\n\n\
            "Ax.antt",
            "from l.A use ℕ\n\naxiom pub given : ℕ\n\nabbrev pub plain : Type 1\nplain = Type 0\n\naxiom pub other : ℕ → ℕ\n",
            "from l.A use ℕ\nfrom l.Ax use given, other\n\nabbrev pub u : ℕ\nu = other given\n",
            "from Prim.Native.String use String\n\npub data Two : Type 0 where\n  aa bb : Two\n\npub data Eq (x : Two) : Two → Type 0 where\n  rf : Eq x x\n\n\
            "Lib.antt",
            "Lib.antt",
            "pub mod A\npub mod Ax\npub mod User\npub mod C\n",
            "pub mod A\npub mod B\npub mod C\npub mod D\npub mod X\n",
            "User.antt",
            .all(|(_, _, found)| found == "stands-as-judged"),
            .args([sub, ".", "-j", "1"])
            .collect()
            .collect()
            .collect();
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("antt runs");
            .expect("reported");
            .find(|(name, ..)| name == "q.B")
            .into_iter()
            .into_iter()
            .iter()
            .join(format!("antt-stands-{tag}-{}", std::process::id()));
            .map(|(name, _, found)| (name, found))
            .map(|m| {
            .map(|m| {
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
            .unwrap_or_else(|e| panic!("no JSON ({e}):\n{stdout}\n{stderr}"));
            .unwrap_or_else(|e| panic!("no JSON ({e}):\n{stdout}\n{stderr}"));
            m["checked_file"] = Value::Null;
            p.write(file, text);
            })
            })
        "PREMISE: a row for each axiom: {ax}"
        "PREMISE: all stand, the axioms' module too: {found:?}"
        "PREMISE: the command names the axioms: {}",
        "{all:?}"
        (
        (
        (
        (
        ("A.antt", &a("aa", &long, ".")),
        ("A.antt", &a(alone, "tt", "h")),
        ("A.antt", NAT),
        ("A.antt", NAT),
        ("A.antt", small),
        ("accepted".to_string(), "stands-as-judged".to_string())
        ("B.antt", &b),
        ("B.antt", b),
        ("B.antt", USES_A),
        ("C.antt", ALONE),
        ("C.antt", ALONE),
        ("C.antt", c),
        ("C.antt", c),
        ("D.antt", ""),
        ("Lib.antt", "pub mod A\npub mod B\n"),
        ("Lib.antt", "pub mod A\npub mod B\npub mod C\n"),
        ("Lib.antt", "pub mod A\npub mod C\npub mod U\npub mod X\n"),
        ("U.antt", u),
        ("X.antt", "from l.B use k\n"),
        ("X.antt", "from l.U use p\n"),
        (b.1, b.2)
        (doc["exit_status"].as_i64().expect("a status"), modules)
        (doc["modules"].as_array().expect("modules").iter())
        (out.status.code(), text(&out.stdout), text(&out.stderr))
        (with.0, &with.1, timeless(&with.2)),
        (with.0, &with.1, timeless(&with.2)),
        (without.0, &without.1, timeless(&without.2))
        (without.0, &without.1, timeless(&without.2))
        )
        ),
        ),
        ),
        ),
        .collect::<Vec<_>>()
        .join("\n")
        .map(|l| l.rsplit_once(", in ").map_or(l, |(before, _)| before))
        all.iter().all(|(_, found)| found == "stands-as-judged"),
        assert!(out.expect("antt runs").status.success());
        assert_eq!(status, 0);
        assert_eq!(told_with[key], told_without[key], "{key}");
        ax["declaration_reports"].as_array().map(Vec::len),
        check.args(["check", "src/X.antt"]).current_dir(&p.0);
        doc
        for (file, text) in files {
        for m in doc["modules"].as_array_mut().expect("modules") {
        format!(
        format!("{top}{types}\npub x : Top\nx = {x}\n\npub y : Top\ny = {y}\n")
        found
        let (_, modules) = p.report();
        let (_, stdout, stderr) = p.antt("report");
        let (_, stdout, stderr) = self.antt("report");
        let (status, modules) = p.report();
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let at = place(&first, key).expect("a line") + 1;
        let b = modules
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let doc: Value = serde_json::from_str(&stdout)
        let line = first[at..].split_inclusive(|it| *it == b'\n').next();
        let line = line.expect("a line");
        let modules = (doc["modules"].as_array().expect("modules").iter())
        let more = first.len() as isize - second(&text).len() as isize;
        let mut check = Command::new(common::antt_program());
        let mut doc: Value = serde_json::from_str(&stdout)
        let mut run = Command::new(common::antt_program());
        let out = check.env("ANTT_CACHE_DIR", p.0.join("cache")).output();
        let out = Command::new(common::antt_program())
        let out = run.env("ANTT_CACHE_DIR", p.0.join("cache")).output();
        let p = Project(dir);
        let text = String::from_utf8_lossy(text).replace('\n', "\\n");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        let word = |v: &Value| v.as_str().unwrap_or_default().to_string();
        modules
        of_b(&p),
        of_b()
        out.expect("antt runs").stdout
        p
        p.write("A.antt", &a("bb", "y", &text));
        r#"{{"name": "l", "native-extensions": ["nat", "char", "string"], "axioms": ["l.A.{long}", "l.A.y"]}}"#
        run.args([sub, what, "--allow-holes"]).current_dir(&p.0);
        Some(2),
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        std::fs::remove_file(self.0.join("cache").join("judged")).expect("a record lay there");
        std::fs::write(dir.join("antt-project.json"), project).expect("a file");
        std::fs::write(self.0.join("src").join(file), text).expect("a file");
        text.resize(text.len().strict_add_signed(more), b'#');
        text[at - from..][..line.len()].copy_from_slice(line);
        with.2
        with.2.contains("given") && with.2.contains("other"),
        }
        }
    (text.lines())
    );
    );
    );
    );
    );
    );
    );
    );
    // from nothing
    // without the record, over the same checked files
    /// `antt <sub> . -j 1` over the project's cache: the exit status, stdout, stderr.
    /// Of `antt report .`: the exit status that it states, and each module's name, verdict and what was made of its checked file.
    ];
    ];
    ];
    ];
    ];
    antt("check", ".");
    antt("check", "src/X.antt");
    assert!(
    assert!(
    assert!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(after["l.A"], "held", "{after:?}");
    assert_eq!(after["l.B"], "passed-over", "{after:?}");
    assert_eq!(after["l.C"], "stands-as-judged", "{after:?}");
    assert_eq!(all.len(), 4);
    assert_eq!(c["verdict"], "accepted:with-holes");
    assert_eq!(first.0, Some(0), "{}", first.2);
    assert_eq!(of_b(&fresh).0, "accepted");
    assert_eq!(of_b(&p), ("accepted".to_string(), "held".to_string()));
    assert_eq!(of_b(&p).0, "accepted");
    assert_eq!(p.antt("check").0, Some(0));
    assert_eq!(p.antt("check").0, Some(0));
    assert_eq!(p.antt("check").0, Some(1));
    assert_eq!(second(&text).len(), first.len(), "PREMISE");
    assert_eq!(status, Some(1), "{out}{said}");
    assert_eq!(timeless_rows(&told_with), timeless_rows(&told_without));
    assert_eq!(with.0, cold.0);
    fn antt(&self, sub: &str) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn forget_the_record(&self) {
    fn new(tag: &str, project: &str, files: &[(&str, &str)]) -> Project {
    fn report(&self) -> (i64, Vec<(String, String, String)>) {
    fn write(&self, file: &str, text: &str) {
    for _ in 0..4 {
    for key in ["exit_status", "trust", "axioms", "libraries"] {
    for key in [&b"\n--@ head "[..], b"\n--@ digest "] {
    fresh.write("A.antt", fills);
    let (status, out, said) = p.antt("check");
    let (with, told_with) = (p.antt("check"), doc(&p));
    let _ = p.report();
    let a = |two: &str, axiom: &str, text: &str| {
    let a = |types: &str, x: &str, y: &str| {
    let after: std::collections::BTreeMap<String, String> = found(&p).into_iter().collect();
    let all = found(&p);
    let alone = "pub data z : Type 0 where\n  zz : z\n";
    let antt = |sub: &str, what: &str| {
    let ax = (rows.iter().find(|m| m["name"] == "l.Ax")).expect("the axioms' module");
    let b = "from Prim.Native.String use String\nfrom l.A use Two, it, so, text, two\npub from l.A use w\n\nabbrev pub u : String\nu = text so\n\nabbrev pub k : Two\nk = two it\n";
    let b = format!("from Prim.Native.Nat use ℕ\n\nabbrev ok : Id ℕ {n} {n}\nok = refl\n");
    let c = "from l.A use Top\nfrom l.U use p\n\npub r : Top\nr = p\n";
    let c = "from l.A use Two, Eq\nfrom l.B use k\n\npub r : Eq k Two.aa\nr = Eq.rf\n";
    let c = modules.find(|m| m["name"] == "l.C").expect("told");
    let cold = p.antt("check");
    let doc = |p: &Project| -> Value {
    let doc: Value = serde_json::from_slice(&antt("report", ".")).expect("JSON");
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let fills = "from Prim.Native.Nat use ℕ, zero, suc, ◌^◌\n\ndata L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nabbrev up : ℕ → ℕ → ℕ → L\nup zero n x = nil\nup (suc k) n x = cons (suc n) (up k (suc n) x)\n\nabbrev g : {l : L} → ((x : ℕ) → Id L l (up 14000 (3 ^ 100000) x)) → ℕ\ng p = 0\n\nabbrev h : ℕ\nh = g (λ x. refl)\n";
    let first = of_b();
    let first = p.antt("check");
    let found = p.report().1;
    let found = |p: &Project| -> Vec<(String, String)> {
    let fresh = Project::new("limit-fresh", project, &files);
    let from = place(&second(&text), &text).expect("B's file has the text");
    let hash = antt_elab::artifact::sha256(ALONE.as_bytes());
    let long = "x".repeat(3000);
    let mounted = r#"{"name": "l", "mounts": {"m": "."}}"#;
    let mut modules = doc["modules"].as_array().expect("modules").iter();
    let mut text = vec![b'#'; 2000];
    let n = "7".repeat(30000);
    let of_b = |p: &Project| {
    let of_b = || std::fs::read(p.0.join("cache/l.B.oantt")).expect("written");
    let p = Project::new("axioms", project, &files);
    let p = Project::new("carried", &project, &files);
    let p = Project::new("limit", project, &files);
    let p = Project::new("moved", ONE_LIBRARY, &files);
    let p = Project::new("road", ONE_LIBRARY, &files);
    let p = Project::new("spelled", mounted, &[("Lib.antt", ALONE)]);
    let place = |of: &[u8], what: &[u8]| of.windows(what.len()).position(|it| it == what);
    let project = format!(
    let project = r#"{"name": "l", "axioms": ["l.Ax.given", "l.Ax.other"]}"#;
    let project = r#"{"native-extensions": ["nat"], "name": "q"}"#;
    let rows = &told_with["modules"].as_array().expect("modules")[..];
    let second = "mutual\n  pub data a : Type 0 where\n    aa : a\n\n  pub data z : Type 0 where\n    zz : z\n";
    let second = |text: &[u8]| {
    let small = "from Prim.Native.Nat use ℕ\n\nabbrev h : ℕ\nh = 0\n";
    let timeless_rows = |doc: &Value| -> Vec<Value> {
    let told_without = doc(&p);
    let top = "pub data Top : Type 0 where\n  tt : Top\n\nh : Top\nh = ?\n\n";
    let u = "from l.A use Top, x, y, z\n\npub p : Top\np = x\n\npub q : Top\nq = y\n\npub k : Type 0\nk = z\n";
    let with = p.antt("check");
    let without = p.antt("check");
    let without = p.antt("check");
    let wrong = "from l.A use Two, Eq\nfrom l.C use r\n\npub s : Eq Two.bb Two.aa\ns = r\n";
    p.forget_the_record();
    p.forget_the_record();
    p.forget_the_record();
    p.forget_the_record();
    p.write("A.antt", &a("aa", &long, "."));
    p.write("A.antt", &a(second, "h", "tt"));
    p.write("A.antt", fills);
    p.write("A.antt", fills);
    p.write("A.antt", small);
    p.write("B.antt", &format!("{USES_A}\nabbrev pub z2 : ℕ\nz2 = z\n"));
    p.write("D.antt", wrong);
    p.write("Lib.antt", &format!("{hash} {{\"m\"}}"));
    std::fs::write(p.0.join("antt-project.json"), ONE_LIBRARY).expect("a file");
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
    };
    };
    };
    };
#[ignore = "a quarter of a minute; run it after a change to crates/antt-elab/src/judged.rs or crates/antt-elab/src/session/standing.rs"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! prints nothing else otherwise; and the limit that the design states, on a text which wants a native extension and so cannot stand among antt-elab's tests.
//! The planted cases are in antt-elab's own `tests/standing.rs`, and every kind of edit in `incremental_oracle.rs`, leg (vi). Here: that the command goes by the record at all and says so where it is to; that it
//! The record of what was judged (docs/packaging.md §4.3a) under the command itself: `antt check DIR` and `antt report DIR` over one cache directory, run after run.
/// `antt report` has the same verdicts, the same list of axioms, the same rows for them and the same trust report, but for what says how each module's file was found. The run from nothing, which
/// `B` has two honest files of one length. The second holds the `head` and `digest` lines of the first, in a text that it takes from `A`, at the places where the first has them. It is not taken for the first, when `D` needs it through `C`, which stands.
/// `q.B` reaches nothing of `q.A`, whose check computes with very many large numbers. These stay in that check's task, so `q.B` is accepted beside it: over the record, without it, and from nothing.
/// A line without the seconds that it ends in.
/// A project in a folder of its own, with a cache directory in it, removed on drop.
/// From the second run on every module stands as judged, and `antt report` says so. After an edit to a leaf: the leaf is made again, what it reaches is judged as ever, and the module that
/// reaches nothing of the edit stands. `antt check` prints the same, but for the seconds, with the record and without.
/// tells other things of the cache, has the same exit status.
/// The hole moves from under `y` to under `x`, and `x` moves to `y`'s place among what `U` needs. What `U`'s line says of its items holds no more.
/// the record all stand, the axioms' module too. `antt check` prints the same to the byte, but for the seconds, with the record and without it, where every module is visited; and
/// Under a mount a text's hash is hashed again, with the mounts' names. A text that consists of those words does not get that hash.
/// What came in on trust is as easy to see where a module stands as where it is visited. A module that declares axioms, one that uses them, and one beside them: with
const ALONE: &str = "abbrev pub t : Type 1\nt = Type 0\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const ONE_LIBRARY: &str = r#"{"name": "l"}"#;
const USES_A: &str = "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
fn a_file_that_holds_anothers_lines_is_not_taken_for_it() {
fn a_hole_that_moves_to_another_name_is_seen() {
fn a_module_that_stands_does_not_feel_a_table_that_another_has_filled() {
fn a_text_that_spells_a_hash_is_not_taken_for_another() {
fn the_command_goes_by_the_record_and_says_so() {
fn timeless(text: &str) -> String {
fn what_a_run_says_of_axioms_is_the_same_where_their_module_stands() {
impl Drop for Project {
impl Project {
mod common;
struct Project(std::path::PathBuf);
use serde_json::Value;
use std::process::Command;
}
}
}
}
}
}
}
}
}
