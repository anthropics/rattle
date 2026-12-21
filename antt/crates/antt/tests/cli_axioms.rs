// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `axiom f : T` at the command line: the exit status, the lines after the summary, the report's fields; cold, warm and under
//! `-j`, across two libraries; that the list follows what a check rests on; which axioms a check accepts; that `antt fmt` keeps an axiom; and a core file's
//! lines and print.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

const PROJECT: &str = r#"{"name":"top","src":"top/src","mounts":{"low":"low"},"axioms":["low.Base.given","top.Use.own"]}"#;
const TEXTS: &[(&str, &str)] = &[
    (
        "low/antt-project.json",
        r#"{"name":"low","axioms":["low.Base.given"]}"#,
    ),
    ("low/src/Lib.antt", "pub mod Base\npub mod Over\n"),
    (
        "low/src/Base.antt",
        "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\naxiom pub given : Two\n\npub proved : Two\nproved = a\n",
    ),
    (
        "low/src/Over.antt",
        "from low.Base use Two, given\n\npub over : Two\nover = given\n",
    ),
    ("top/src/Lib.antt", "pub mod Use\npub mod Free\n"),
    (
        "top/src/Use.antt",
        "from low.Base use Two\nfrom low.Over use over\n\npub uses : Two\nuses = over\n\naxiom own {ℓ} : (A : Type ℓ) → A → A\n",
    ),
    (
        "top/src/Free.antt",
        "from low.Base use Two, proved\n\npub free : Two\nfree = proved\n",
    ),
];

struct Work(PathBuf);

impl Work {
    fn new(tag: &str) -> Work {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-cli-axioms-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let work = Work(dir);
        work.write(&[("antt-project.json", PROJECT)]);
        work.write(TEXTS);
        work
    }

    fn write(&self, texts: &[(&str, &str)]) {
        for (path, text) in texts {
            let path = self.0.join("project").join(path);
            std::fs::create_dir_all(path.parent().expect("it is in a folder")).expect("a folder");
            std::fs::write(path, text).expect("a file");
        }
    }

    fn antt(&self, args: &[&str]) -> Output {
        Command::new(common::antt_program())
            .current_dir(self.0.join("project"))
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .env_remove("ANTT_CACHE_DEBUG")
            .args(args)
            .output()
            .expect("antt runs")
    }
}

impl Drop for Work {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The exit status, and the lines that tell of axioms.
fn told(out: &Output) -> (Option<i32>, Vec<String>) {
    let printed = String::from_utf8_lossy(&out.stderr);
    let lines = (printed.lines())
        .filter(|l| {
            l.contains(": axiom: ") || l.contains(" axiom, which") || l.contains(" axioms, which")
        })
        .map(|l| l.split_once(": ").map_or(l, |(_, rest)| rest).to_string());
    (out.status.code(), lines.collect())
}

/// A check of the project says the same cold, warm, with no cache and under `-j`: exit 0, a count, and a line for each axiom by its whole name.
#[test]
fn a_check_lists_every_axiom_whatever_it_opens() {
    let work = Work::new("dir");
    let wanted = (
        Some(0),
        vec![
            "what was checked declares or rests on 2 axioms, which nothing proves:".to_string(),
            "axiom: low.Base.given".to_string(),
            "axiom: top.Use.own".to_string(),
        ],
    );
    for (run, args) in [
        ("cold", &["check", "-j", "1", "."][..]),
        ("warm", &["check", "-j", "1", "."]),
        ("no cache", &["check", "--no-cache", "-j", "1", "."]),
        ("warm, on threads", &["check", "-j", "4", "."]),
        (
            "no cache, on threads",
            &["check", "--no-cache", "-j", "4", "."],
        ),
    ] {
        let out = work.antt(args);
        assert_eq!(
            told(&out),
            wanted,
            "{run}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    // cold, on threads
    std::fs::remove_dir_all(work.0.join("cache")).expect("the cache goes");
    let out = work.antt(&["check", "-j", "4", "."]);
    assert_eq!(
        told(&out),
        wanted,
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

/// The summary line of `file`, after the file's name.
fn summary_of(out: &Output, file: &str) -> String {
    let printed = String::from_utf8_lossy(&out.stderr).into_owned();
    let own = format!("{file}: ");
    (printed.lines())
        .filter(|l| l.contains(" declaration(s) admitted"))
        .find_map(|l| l.split_once(&own).map(|(_, rest)| rest.to_string()))
        .unwrap_or_else(|| panic!("no summary line of {file}: {printed}"))
}

/// A module's summary line counts the axioms that the module declares itself, beside what is admitted: where it is elaborated, where its cached file is
/// left unopened, and where that file is loaded. So does the line of a file that is checked by itself. A module that declares none has the line that it had.
#[test]
fn a_summary_line_counts_the_axioms_that_the_module_declares() {
    let work = Work::new("line");
    const ELABORATED: &str = " declaration(s) admitted, 0 rejected, 0 with holes";
    let (base, uses, over) = ("low/src/Base.antt", "top/src/Use.antt", "low/src/Over.antt");
    work.write(&[(
        uses,
        "from low.Base use Two\n\naxiom one : Two\n\naxiom other : Two\n\npub uses : Two\nuses = one\n",
    )]);
    for args in [
        &["check", "-j", "1", "."][..],
        &["check", "--no-cache", "-j", "4", "."],
    ] {
        let cold = work.antt(args);
        assert!(
            summary_of(&cold, base).starts_with(&format!("2{ELABORATED}, 1 axiom")),
            "{}",
            summary_of(&cold, base)
        );
        assert!(
            summary_of(&cold, uses).starts_with(&format!("1{ELABORATED}, 2 axioms")),
            "{}",
            summary_of(&cold, uses)
        );
        assert!(!summary_of(&cold, over).contains("axiom"));
    }
    let unopened = work.antt(&["check", "-j", "1", "."]);
    let said = summary_of(&unopened, base);
    assert!(
        said.starts_with("2 declaration(s) admitted, 1 axiom (unchanged since")
            && said.contains("was not opened"),
        "{said}"
    );
    let said = summary_of(&unopened, uses);
    assert!(
        said.starts_with("1 declaration(s) admitted, 2 axioms (unchanged since"),
        "{said}"
    );
    assert!(!summary_of(&unopened, over).contains("axiom"));
    // an edit above `Base`, for which its file is opened
    work.write(&[(
        over,
        "from low.Base use Two, given\n\npub over : Two\nover = given\n\npub again : Two\nagain = over\n",
    )]);
    let said = summary_of(&work.antt(&["check", "-j", "1", "."]), base);
    assert!(
        said.starts_with("2 declaration(s) admitted, 1 axiom (unchanged since")
            && said.contains("loaded from the cache"),
        "{said}"
    );
    // a file by itself, cold and warm
    for _ in 0..2 {
        let said = summary_of(&work.antt(&["check", uses]), uses);
        assert!(
            said.starts_with(&format!("1{ELABORATED}, 2 axioms")),
            "{said}"
        );
    }
}

/// A file's check lists what the file declares and what it rests on. `Free` imports `low.Base` and does not use its axiom: it is accepted, and
/// the report has the axiom among those that the imports reach.
#[test]
fn a_files_check_and_its_report() {
    let work = Work::new("file");
    let out = work.antt(&["check", "top/src/Use.antt"]);
    let (status, lines) = told(&out);
    assert_eq!(status, Some(0));
    assert_eq!(lines[1..], ["axiom: low.Base.given", "axiom: top.Use.own"]);
    for warm in [false, true] {
        let out = work.antt(&["report", "top/src/Use.antt"]);
        assert_eq!(out.status.code(), Some(0), "warm: {warm}");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("JSON");
        assert_eq!(doc["verdict"], "accepted:with-axioms");
        assert_eq!(
            doc["axioms"],
            serde_json::json!(["low.Base.given", "top.Use.own"])
        );
        assert_eq!(doc["trust"]["clean"], false);
        assert_eq!(doc["holes"]["declarations"], 0);
        let decl = |name: &str| {
            let all = doc["declarations"].as_array().expect("a list");
            (all.iter().find(|d| d["name"] == name))
                .unwrap_or_else(|| panic!("no {name}"))
                .clone()
        };
        assert_eq!(decl("own")["status"], "axiom");
        assert_eq!(decl("own")["assumed"], true);
        assert_eq!(decl("uses")["status"], "admitted");
        assert_eq!(
            decl("uses")["depends_on_axioms"],
            serde_json::json!(["low.Base.given"])
        );
        assert_eq!(decl("uses")["depends_on_holes"], serde_json::json!([]));
        let base = (doc["modules"].as_array().expect("a list").iter())
            .find(|m| m["name"] == "low.Base")
            .expect("low.Base");
        assert_eq!(base["verdict"], "accepted:with-axioms");
    }
    for cache in [&["--no-cache"][..], &[], &[]] {
        let free = |command| work.antt(&[&[command], cache, &["top/src/Free.antt"]].concat());
        assert_eq!(told(&free("check")), (Some(0), Vec::new()));
        let doc: serde_json::Value = serde_json::from_slice(&free("report").stdout).expect("JSON");
        assert_eq!(doc["verdict"], "accepted");
        assert!(doc.get("axioms").is_none());
        assert_eq!(doc["axioms_reached"], serde_json::json!(["low.Base.given"]));
        assert_eq!(doc["trust"]["assumed"], serde_json::json!([]));
        assert_eq!(doc["trust"]["clean"], !cache.is_empty());
        assert!(doc["declarations"][0].get("depends_on_axioms").is_none());
    }
}

/// What a library rests on follows the bodies below it. `top` cites an abstract lemma of `mid`, and reads nothing of it but its type. The lemma's proof
/// takes up an axiom, moves to another, and drops it; so does the proof of a private lemma behind it, and the type of a field. After each edit a check of
/// `top` alone says over the cache what it says with none: in the run after the edit, and in the next two, in which modules are left unopened and
/// stand as judged.
#[test]
fn what_a_library_rests_on_follows_the_bodies_below_it() {
    let work = Work::new("follows");
    work.write(&[
        ("antt-project.json", r#"{"name": "top", "src": "top/src", "mounts": {"low": "low", "mid": "mid"}, "axioms": ["low.Base.one", "low.Base.other"]}"#),
        ("low/antt-project.json", r#"{"name": "low", "axioms": ["low.Base.one", "low.Base.other"]}"#),
        ("mid/antt-project.json", r#"{"name": "mid", "mounts": {"low": "../low"}, "axioms": ["low.Base.one", "low.Base.other"]}"#),
        ("low/src/Lib.antt", "pub mod Base\n"),
        (
            "low/src/Base.antt",
            "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\naxiom pub one : Two\n\naxiom pub other : Two\n",
        ),
        ("mid/src/Lib.antt", "pub mod Lemma\npub mod Passes\n"),
        (
            "mid/src/Passes.antt",
            "from low.Base use Two\nfrom mid.Lemma use lemma\n\npub passed : Two\npassed = lemma\n",
        ),
        ("top/src/Lib.antt", "pub mod Use\npub mod Free\n"),
        (
            "top/src/Use.antt",
            "from low.Base use Two\nfrom mid.Passes use passed\nfrom mid.Lemma use Box\n\npub uses : Two\nuses = passed\n\npub boxed : Box → Box\nboxed x = x\n",
        ),
        (
            "top/src/Free.antt",
            "from low.Base use Two\nfrom mid.Lemma use beside\n\npub free : Two\nfree = beside\n",
        ),
    ]);
    let lemma = |lemma: &str, behind: &str, index: &str| {
        format!(
            "from low.Base use Two\n\nbehind : Two\nbehind = {behind}\n\npub lemma : Two\nlemma = {lemma}\n\n\
             pub beside : Two\nbeside = low.Base.Two.a\n\npub unused : Two\nunused = low.Base.other\n\n\
             pub index : Two\nindex = {index}\n\npub record Box : Type 0 where\n  at : Path Two index index\n"
        )
    };
    let (a, one, other) = ("low.Base.Two.a", "low.Base.one", "low.Base.other");
    let edits: [(String, &[&str]); 7] = [
        (lemma(a, a, a), &[]),
        (lemma(one, a, a), &[one]),
        (lemma(other, a, a), &[other]),
        (lemma("behind", a, a), &[]),
        (lemma("behind", one, a), &[one]),
        (lemma("behind", one, other), &[one, other]),
        (lemma(a, one, a), &[]),
    ];
    for (k, (text, rests_on)) in edits.iter().enumerate() {
        work.write(&[("mid/src/Lemma.antt", text)]);
        let threads = if k % 2 == 0 { "1" } else { "4" };
        for cache in [&[][..], &[], &[], &["--no-cache"]] {
            let run =
                |command| work.antt(&[&[command, "-j", threads], cache, &["top/src"]].concat());
            let (status, lines) = told(&run("check"));
            let listed: Vec<&str> = (lines.iter())
                .filter_map(|l| l.strip_prefix("axiom: "))
                .collect();
            assert_eq!((status, &listed[..]), (Some(0), *rests_on), "edit {k}");
            let doc: serde_json::Value =
                serde_json::from_slice(&run("report").stdout).expect("JSON");
            let of = |name: &str| {
                let all = doc["modules"].as_array().expect("a list");
                let module = all.iter().find(|m| m["name"] == name).expect("a module");
                (module["verdict"].clone(), module["rests_on"].clone())
            };
            let (verdict, list) = match rests_on {
                [] => ("accepted", serde_json::Value::Null),
                _ => ("accepted:with-axioms", serde_json::json!(rests_on)),
            };
            assert_eq!(
                (&doc["verdict"], &doc["axioms"]),
                (&verdict.into(), &list),
                "edit {k}"
            );
            assert_eq!(doc["trust"]["assumed"], serde_json::json!(rests_on));
            assert_eq!(of("top.Use"), (verdict.into(), list), "edit {k}");
            assert_eq!(
                of("top.Free"),
                ("accepted".into(), serde_json::Value::Null),
                "edit {k}"
            );
            assert_eq!(doc["axioms_reached"], serde_json::json!([one, other]));
        }
    }
}

/// A hole beside an axiom is refused as ever, exit 1, and the axioms are listed all the same. `antt nf` says that its answer rests on axioms.
#[test]
fn a_hole_is_still_refused_and_nf_says_what_it_rests_on() {
    let work = Work::new("hole");
    let out = work.antt(&["nf", "top/src/Use.antt", "uses"]);
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(said.contains("this answer rests on 1 axiom(s)"), "{said}");
    assert!(!said.contains("--allow-holes"), "{said}");
    work.write(&[(
        "top/src/Free.antt",
        "from low.Base use Two, proved\n\npub free : Two\nfree = ?\n",
    )]);
    let (status, lines) = told(&work.antt(&["check", "-j", "1", "."]));
    assert_eq!(status, Some(1));
    assert_eq!(lines[1..], ["axiom: low.Base.given", "axiom: top.Use.own"]);
}

/// An answer about a name counts that name's axioms and no other; a name of the file comes before a mount's key; and no listed axiom is called idle while a body has a hole.
#[test]
fn answers_are_of_the_declaration_that_was_named() {
    let work = Work::new("named");
    let project = r#"{"name":"app","mounts":{"base":"../low"},"axioms":["low.Base.given"]}"#;
    let free = "from package.base.Base use Two, a, given\nuse package.base.Over\n\nabbrev base : Two\nbase = a\n\nlow : Type 1\nlow = Type 0\n";
    work.write(&[
        ("app/antt-project.json", project),
        ("app/src/Lib.antt", "pub mod Free\n"),
        ("app/src/Free.antt", free),
    ]);
    let said = |args: &[&str]| {
        let out = work.antt(args);
        [out.stdout, out.stderr].map(|it| String::from_utf8_lossy(&it).into_owned())
    };
    let asked = |cmd, name| said(&[cmd, "--no-cache", "app/src/Free.antt", name]);
    assert_eq!(asked("type", "base"), ["Two\n", ""]);
    let [_, note] = asked("nf", "low.Over.over");
    assert!(note.contains("this answer rests on 1 axiom(s)"), "{note}");
    let holed = format!("{free}\nboth : Two × Two\nboth = (given, ?)\n");
    let idle = || said(&["check", "--allow-holes", "app"])[1].contains("take it off the list");
    assert!(idle());
    work.write(&[("app/src/Free.antt", &holed)]);
    assert!(!idle());
    // (an axiom of the file counts for itself and its users alone)
    let uses = format!("{free}\nuses : Two\nuses = given\n");
    work.write(&[("app/src/Free.antt", &uses)]);
    for cmd in ["type", "nf", "print"] {
        assert_eq!(asked(cmd, "base")[1], "", "{cmd}");
        for name in ["uses", "low.Base.given", "given"] {
            let [_, note] = asked(cmd, name);
            assert!(note.contains("rests on 1 axiom(s)"), "{cmd} {name}: {note}");
        }
    }
    let [_, no] = asked("type", "low.Base.Two");
    assert!(no.contains("it is a type or a constructor"), "{no}");
    // (a definition of a mount that is spelled like a constructor of a child)
    work.write(&[
        ("app/src/Lib.antt", "pub mod Free\nmod base\n"),
        ("app/src/base.antt", "pub mod Over\n"),
        (
            "app/src/base/Over.antt",
            "pub data D : Type 0 where\n  over : D\n",
        ),
    ]);
    let lib = "pub mod Free\nmod base\nuse base.Over\nuse package.base.Over as O\n";
    work.write(&[("app/src/Lib.antt", lib)]);
    let [_, note] = said(&["nf", "--no-cache", "app/src/Lib.antt", "base.Over.over"]);
