





















                        .as_str()
                        .expect("a word")
                        .to_string()
                    module(&doc, name)["checked_file"][key]
                "PREMISE: there are rows to hold"
                "{name}, run {run}"
                "{name}, run {run}"
                "{row}"
                .collect()
                .map(|name| {
                e.file_name().to_string_lossy().into_owned(),
                name != "l.S1" || amiss(&now).len() == 2,
                now["checked_file"]["file_written"],
                now["checked_file"]["over_a_file_in_part"], rests,
                row["report"].is_object() && row["span"]["bytes"].is_array(),
                run == 1,
                std::fs::read(e.path()).expect("read"),
                })
            "1 declaration that depends on `bad`, which was not admitted, was not checked: y"
            "admitted",
            "B",
            "C",
            "from l.A use a\n\npub b : Type 0 → Type 0\nb t = a a\n",
            "from l.B use b\n\npub c : Type 0 → Type 0\nc t = b b\n",
            "modules_only_waiting",
            "modules_with_errors",
            "not_admitted",
            "run {run}"
            "run {run}: {differ:?}"
            "run {run}: {}",
            && line.contains("unchanged since it was last checked"),
            (
            (&doc["verdict"], &doc["exit_status"]),
            (&fresh["verdict"], &fresh["exit_status"]),
            (fresh.0, &fresh.1),
            (names.iter())
            (said.0, &said.1),
            (word(&row["name"]), waits_for.iter().map(word).collect())
            )
            );
            );
            );
            );
            .as_array()
            .clone()
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .current_dir(&self.0)
            .env_remove("ANTT_CACHE_DEBUG");
            .expect("a directory")
            .expect("a list")
            .filter(|(a, b)| a != b)
            .filter(|l| !l.contains("admitted on trust, from the cache"))
            .find(|m| m["name"] == name)
            .flatten())
            .iter())
            .join("\n");
            .join(format!("antt-in-part-{tag}-{}", std::process::id()));
            .map(|(a, _)| &a.0)
            .map(|(name, _)| format!("pub mod {name}\n"))
            .map(|l| l.rsplit_once(", in ").map_or(l, |(before, _)| before))
            .map(|l| l.split_once("; ").map_or(l, |(before, _)| before))
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .next_back()
            .to_string()
            .unwrap_or_else(|e| panic!("no JSON ({e}):\n{stdout}\n{stderr}"))
            .unwrap_or_else(|| panic!("no line of {file} in:\n{stderr}"))
            .unwrap_or_else(|| panic!("{name} is not reported"))
            // (what a run comes to where the very bytes lie already is not written again)
            assert!(
            assert!(
            assert!(of(&fresh).is_u64(), "PREMISE: {sum}");
            assert_eq!(
            assert_eq!(
            assert_eq!(amiss(&now), amiss(&first), "{name}, run {run}");
            assert_eq!(now["checked_file"]["in_part"], in_part, "{name}, run {run}");
            assert_eq!(now["counts"], first["counts"], "{name}, run {run}");
            assert_eq!(now["verdict"], first["verdict"], "{name}, run {run}");
            assert_eq!(of(&doc), of(&fresh), "{sum}, run {run}");
            assert_eq!(of_the_text(cached), of_the_text(fresh), "{command} {file}");
            assert_eq!(row["kind"], "definition", "{row}");
            format!("from l.W{k} use fine{k}\n\nabbrev pub v{k} : Type 1\nv{k} = fine{k}\n"),
            format!("V{k}"),
            let (cached, fresh) = (p.antt(Some("cache"), &args), p.antt(None, &args));
            let (now, first) = (module(&doc, name), module(&fresh, name));
            let args = [command, file, "-j", "1"];
            let in_part = ["l.A", "l.S", "l.S1", "l.K2"].contains(&name);
            let of = |doc: &Value| doc["libraries"][0]["sums"][sum].clone();
            let rests = !["l.A", "l.D"].contains(&name);
            let waits_for = row["depends_on_unadmitted"].as_array().expect("a list");
            let word = |v: &Value| v.as_str().expect("a name").to_string();
            None => c.arg("--no-cache"),
            one.len() == four.len() && differ.is_empty(),
            p.write(name, text);
            said.2
            Some(dir) => c.env("ANTT_CACHE_DIR", self.0.join(dir)),
         abbrev spin : N → N\nspin z = z\nspin (s n) = spin n\n\naxiom pub ax : N\n\npub dear : Id N (spin ({many})) z\ndear = refl\n"
        "from l.A use good, bad\n\nabbrev pub fine : Type 1\nfine = good\n\nabbrev pub waits : Type 1\nwaits = bad\n",
        "from l.A use good, bad\n\nabbrev pub x : Type 1\nx = good\n\nabbrev pub y : Type 1\ny = bad\n\nabbrev pub z : Type 1\nz = y\n",
        "from l.A use good\n\nabbrev pub q : Type 1\nq = good\n",
        "from l.S use fine\n\nabbrev pub k : Type 1\nk = fine\n",
        "from l.S use waits\n\nabbrev pub further : Type 1\nfurther = waits\n",
        "K",
        "K2",
        "PREMISE: it is loaded: {opened}"
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\n\
        "Q",
        "S",
        "S1",
        "src/A.antt",
        "src/K.antt",
        "src/K2.antt",
        "src/Q.antt",
        "src/S.antt",
        "{line}"
        "{}",
        (
        (
        ("A", "pub a : Type 0 → Type 0\na t = Type 0\n"),
        (&a["kind"], &a["refused_declarations"]),
        (&k["refused_declarations"], &k["skipped_declarations"]),
        (&serde_json::json!("module"), &serde_json::json!(["bad"]))
        (&serde_json::json!([]), &serde_json::json!([]))
        (doc["modules"].as_array().expect("modules").iter())
        (doc["skipped_declarations"]
        (out.status.code(), text(&out.stdout), timeless)
        (said.0, said.1, lines.join("\n"))
        ));
        ),
        ),
        ),
        );
        );
        );
        .collect()
        .collect();
        .collect();
        .collect();
        .filter(|e| e.path().is_file())
        .iter()
        .iter()
        .map(|(name, text)| (&name[..], &text[..]))
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .map(|e| {
        .map(|row| {
        ] {
        all
        all.sort();
        assert!(
        assert!(said.contains("A.antt: verdict step-limit"), "{said}");
        assert_eq!(
        assert_eq!(
        assert_eq!((code, stderr.as_str()), (Some(0), ""), "{module}: {stdout}");
        assert_eq!((said.0, &said.1), (fresh.0, &fresh.1), "{what}: {}", said.2);
        assert_eq!(code, Some(1), "{out}{err}");
        assert_eq!(counts(&said.2), counts(&fresh.2), "{what}: {}", said.2);
        assert_eq!(four, one, "run {run}");
        assert_eq!(later.0, ["stands-as-judged"; 7]);
        assert_eq!(later.1, ["nothing"; 7]);
        assert_eq!(one.0, Some(1), "run {run}");
        assert_eq!(skipped(cache, &["--allow-holes", "-j", jobs]), 0);
        c.args(args)
        common::summary_num(stderr, " with errors"),
        common::summary_num(stderr, " with no error of their own"),
        files.push((
        files.push((format!("W{k}"), format!("from l.A use good, bad\n\nabbrev pub fine{k} : Type 1\nfine{k} = good\n\nabbrev pub waits{k} : Type 1\nwaits{k} = bad\n")));
        for (name, text) in files {
        for command in ["check", "print"] {
        for name in names {
        for sum in [
        format!("{out}{err}").matches("DependsOnUnadmitted").count()
        found.push((of("found"), of("wrote")));
        fresh.1
        fresh.1.contains(
        let (_, stdout, stderr) = self.antt(cache, &["report", ".", "-j", "1"]);
        let (code, out, err) = p.antt(cache, &[&["check", "."], args].concat());
        let (code, stdout, stderr) = p.antt(Some("cache"), &["print", "--json", &file]);
        let (one, four) = (left("one"), left("four"));
        let (one, four) = (with("one", "1"), with("four", "4"));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let args = [&[verb, ".", "--step-limit", "100000"][..], more].concat();
        let differ: Vec<&String> = (one.iter().zip(&four))
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let doc = p.report(Some("cache"));
        let file = format!("cache/l.{module}.oantt");
        let lines: Vec<&str> = (said.2.lines())
        let mods: String = (files.iter())
        let mut all: Vec<_> = (std::fs::read_dir(p.0.join(cache))
        let mut c = Command::new(common::antt_program());
        let mut lines = stderr.lines().filter(|l| l.contains(file));
        let of = |key: &str| -> Vec<String> {
        let out = c.output().expect("antt runs");
        let p = Project(dir);
        let project = r#"{"name": "l"}"#;
        let said = p.antt(Some("cache"), &CHECK);
        let said = p.antt(Some("cache"), &CHECK);
        let said = run("check", &[]).2;
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        let timeless = (text(&out.stderr).lines())
        line.contains("1 declaration(s) admitted, 2 rejected")
        lines
        match cache {
        own_line(&opened, "src/S.antt").contains("loaded from the cache"),
        p
        p.antt(Some("cache"), &args)
        p.write("Lib", &mods);
        p.write(name, &format!("{text}-- a comment\n"));
        p.write(name, &format!("{text}-- a comment\n"));
        said.2
        serde_json::from_str(&stdout)
        serde_json::from_str(stdout.trim()).unwrap_or_else(|e| panic!("no JSON ({e}): {stdout}"))
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        std::fs::write(dir.join("antt-project.json"), project).expect("a file");
        std::fs::write(self.0.join(format!("src/{module}.antt")), text).expect("a file");
        sums.admitted,
        sums.modules,
        sums.rejected,
        |m: &Value| -> Vec<Value> { m["declaration_reports"].as_array().expect("a list").clone() };
        }
        }
        }
        }
        })
        })
        };
        };
    (
    (
    (
    (
    (
    (
    ("A", FAILS),
    ("D", "pub data U : Type 0 where\n  u : U\n"),
    )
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
    // (a module's "declaration_reports" are of its declarations that are not simply admitted)
    // (the failing module's file in part is there)
    // (what is said of the cache itself is a note of its own, or stands behind the first semicolon of a line of stderr)
    // a module that waits says in its own line what was admitted of it and what was not
    // an edit to every module that waits, so that there is work above the refusal
    // and each over what the other has left
    /// `antt ARGS` in the project's folder, over its cache directory `cache`; with none, `--no-cache`.
    /// The document of `antt report . -j 1`.
    ] {
    ];
    as_fresh("a comment in the failing module");
    as_fresh("from nothing");
    as_fresh("without the record");
    assert!(
    assert!(
    assert!(
    assert!(!text.contains("rejected:user"), "{text}");
    assert!(text.contains("an earlier check met this limit"), "{text}");
    assert_eq!(
    assert_eq!(
    assert_eq!(as_fresh("the third run"), second);
    assert_eq!(counts(&fresh.2), (8, 6, 6, 4, 3), "PREMISE: {}", fresh.2);
    assert_eq!(counts(&mended.2), (8, 12, 0, 0, 0), "{}", mended.2);
    assert_eq!(found[0].1, [part, whole, part, part, whole, part, whole]);
    assert_eq!(four, one);
    assert_eq!(fresh.0, Some(1), "{}", fresh.2);
    assert_eq!(head.refused, ["bad"]);
    assert_eq!(listed(&a), [row("worse", "bad")]);
    assert_eq!(listed(&s1), [row("y", "bad"), row("z", "y")]);
    assert_eq!(mended.0, Some(0), "{}{}", mended.1, mended.2);
    assert_eq!(s1["declarations"], 1);
    assert_eq!(s1["refused_declarations"], serde_json::json!([]));
    assert_eq!(skipped(None, &[]), 2);
    assert_eq!(skipped(Some("c"), &[]), 2);
    assert_eq!(with("one", "4"), with("four", "1"));
    fn antt(&self, cache: Option<&str>, args: &[&str]) -> Said {
    fn drop(&mut self) {
    fn new(tag: &str, files: &[(&str, &str)]) -> Project {
    fn report(&self, cache: Option<&str>) -> Value {
    fn write(&self, module: &str, text: &str) {
    for (cache, jobs) in [(None, "4"), (Some("c"), "4"), (Some("c"), "1")] {
    for (name, text) in files.iter().filter(|(name, _)| name.starts_with('W')) {
    for (name, text) in LOOP.iter().filter(|(name, _)| ["K", "K2"].contains(name)) {
    for _ in 0..2 {
    for file in [
    for k in 0..12 {
    for later in &found[1..] {
    for run in 1..=3 {
    for run in 1..=3 {
    for run in 1..=3 {
    let (one, four) = (with("one", "1"), with("four", "4"));
    let (whole, part) = ("a-checked-file", "a-checked-file-in-part");
    let a = format!(
    let a = of("A");
    let amiss =
    let as_fresh = |what: &str| {
    let bytes = std::fs::read(p.0.join("four/l.A.oantt")).expect("a file");
    let clash = "abbrev pub bad : Type 1\nbad = Type 0\n\nabbrev pub y : Type 1\ny = l.A.bad\n";
    let files = [
    let files: Vec<(&str, &str)> = files
    let fresh = p.antt(None, &CHECK);
    let fresh = p.antt(None, &CHECK);
    let fresh = p.report(None);
    let head = antt_elab::artifact::Header::parse(&bytes).expect("a head");
    let k = of("K");
    let left = |cache: &str| -> Vec<(String, Vec<u8>)> {
    let line = own_line(&second, "src/S1.antt");
    let listed = |doc: &Value| -> Vec<(String, Vec<String>)> {
    let many = format!("{}s z{}", "dbl (".repeat(20), ")".repeat(20));
    let mended = p.antt(Some("cache"), &CHECK);
    let module = |doc: &Value, name: &str| -> Value {
    let mut files: Vec<(String, String)> = LOOP
    let mut found = Vec::new();
    let names = ["l.A", "l.Q", "l.S", "l.S1", "l.K", "l.K2", "l.D"];
    let of = |module: &str| -> Value {
    let of_the_text = |said: Said| -> Said {
    let opened = as_fresh("what stands above a module that waits is made again");
    let own_line = |stderr: &str, file: &str| -> String {
    let p = Project::new("chain", &files);
    let p = Project::new("clash", &[("A", FAILS), ("C", clash)]);
    let p = Project::new("copies", &files);
    let p = Project::new("json", &LOOP);
    let p = Project::new("loop", &LOOP);
    let p = Project::new("one-file", &LOOP);
    let p = Project::new("report", &LOOP);
    let p = Project::new("step-limit", &[("A", &a), ("W", w)]);
    let report = run("report", &["--allow-axioms", "l.A.ax"]).1;
    let report: Value = serde_json::from_str(&report).expect("JSON");
    let row = |name: &str, waits_for: &str| (name.to_string(), vec![waits_for.to_string()]);
    let run = |verb, more: &[&str]| {
    let s1 = of("S1");
    let second = as_fresh("the second run");
    let skipped = |cache, args: &[&str]| {
    let sums = common::lib_summary(stderr, "l");
    let text = report.to_string();
    let w = "from l.A use dear\n\nabbrev same : {A : Type 0} → A → Type 1\nsame _ = Type 0\n\npub w : Type 1\nw = same dear\n";
    let with = |cache: &str, jobs: &str| p.antt(Some(cache), &["check", ".", "-j", jobs]);
    p.antt(Some("cache"), &CHECK);
    p.antt(Some("cache"), &CHECK);
    p.antt(Some("cache"), &CHECK);
    p.write("A", &format!("{FAILS}-- a comment\n"));
    p.write("A", MENDED);
    std::fs::remove_file(p.0.join("cache/judged")).expect("a record lay there");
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
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A checked file in part (docs/packaging.md §4.3a) under the command itself: a project with one failing proof, checked run after run over one cache directory. The
//! elaborates the module; that `antt report` tells such a file apart; that threads change nothing; and that the check of one file, and a print, go over such files as over no cache.
//! planted cases are in antt-elab's own `tests/standing/in_part.rs`. Here: that what the command PRINTS and COUNTS of a module which it takes from such a file is what it prints and counts where it
/// `antt print --json` of files in part: the two lines are given under the keys `skipped_declarations` and `refused_declarations` (docs/tooling.md, "A checked file as JSON"; the key `refused` is that of a file which could not be read). Of a skipped declaration: its name, kind and place, what
/// `antt report DIR`: of every module the same verdict, the same counts and the same rows for what was not admitted, over no cache and over files in part, on each road. And it tells such a file
/// A kept refusal at the step limit is told with its verdict's line. What waits on it has its class, also where an axiom that was not accepted gave the class in the run before.
/// A project of one library `l` in a folder of its own, with cache directories in it, removed on drop.
/// apart: where it is written, and of every module whether its own file rests on one.
/// edited, where only the failing module is made again and what waits for it stands as judged; without the record, where those modules are visited and left unopened; with a comment in
/// held to one another too.
/// in the failing module. (Until a module could be taken from a file in part, "taken from its file" meant "nothing to count but what was admitted".) The mend is taken up at once.
/// it waits for, and its report as the file has it. A whole file has two empty lists.
/// on `l.A.bad`, which is refused. A run that takes `C` from its file has no row of the admitted one, and a run that elaborates it has: both print the same.
/// One module with a failing proof; modules that use what is admitted of it, that wait for the proof, that wait for one that waits, and that stand whole above one that waits; and one by itself.
/// The check of ONE FILE, and a print, over a directory that a check of the whole project has filled: they say what they say over no cache. `K2` waits for a name that was itself skipped; `K` is admitted
/// the modules above one that waits, which are then made from their texts, so that it is loaded; after a comment
/// THREADS change nothing: `-j 4` prints what `-j 1` prints, on both streams, from nothing and over the files that either has left. The directories are
/// Under `--allow-holes` one check tells the errors of a chain of proofs, from nothing, on threads and over the cache.
/// What `antt check DIR` prints of the declarations that were not admitted, its exit status and the sums of its last line are the same in every run: over no cache; from nothing; with nothing
/// What a run of the command gave: the exit status, stdout, and stderr without the seconds.
/// What the command says of a skip's cause goes by the declaration that was not admitted, not by whichever declaration has its name. `C` declares a `bad` of its own, which is admitted, and its `y` rests
/// What the library's summary line counts: its modules, the declarations admitted and not, the modules with errors, and of these those that only wait for other modules.
/// whole over a module that is not; `S` has a skip of its own.
];
const CHECK: [&str; 4] = ["check", ".", "-j", "1"];
const FAILS: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 0\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";
const LOOP: [(&str, &str); 7] = [
const MENDED: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 1\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";
fn a_file_in_part_as_json_lists_what_was_skipped_and_what_was_refused() {
fn a_kept_refusal_at_the_step_limit_has_its_class() {
fn a_skips_cause_is_not_taken_for_a_declaration_of_the_same_name() {
fn counts(stderr: &str) -> (usize, usize, usize, usize, usize) {
fn one_check_tells_the_errors_of_a_chain() {
fn the_check_of_one_file_and_a_print_go_over_files_in_part_as_over_no_cache() {
fn the_command_prints_and_counts_the_same_in_every_run() {
fn the_report_has_the_same_rows_and_tells_a_file_in_part_apart() {
fn with_threads_the_command_says_the_same() {
impl Drop for Project {
impl Project {
mod common;
struct Project(std::path::PathBuf);
type Said = (Option<i32>, String, String);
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
}
}
