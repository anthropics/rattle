// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `--allow-native-ext` through the built
//! binary:
//! `--help` lists the compiled-in extensions under the flag; a well-formed list is accepted by
//! check (surface file, core file, project), print, type, nf and report and, for a file that
//! imports no extension's module, changes neither verdict nor output (but for `antt report`'s
//! `trust` and a surface file's or a library's summary line, which name the extensions enabled, and
//! the note of `nf` and `type`, which counts them); an unknown name, a missing
//! requirement, a missing list and a repeated flag are usage errors that say why; `nat`'s module
//! is importable under the flag and refused, naming the flag, without it. The registry's
//! own rules are unit-tested in `antt_terms::native`; this pins the command line's wiring.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

fn antt(args: &[&str]) -> Output {
    Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        )
        .args(args)
        .output()
        .expect("antt runs")
}

fn fixtures() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures")
}

fn text(o: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

/// stdout without the report's wall-clock counters (`elab_micros`, `kernel_micros`), the one
/// thing in it that differs between two runs of one file
fn deterministic(o: &Output) -> String {
    text(o)
        .0
        .lines()
        .filter(|l| !l.contains("_micros\""))
        .collect::<Vec<_>>()
        .join("\n")
}

/// `antt report`'s document without its wall-clock counters and without its `trust` object (which
/// names the native extensions a run enabled: the one thing the flag is MEANT to change there).
fn report_without_trust(o: &Output) -> serde_json::Value {
    fn scrub(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(m) => {
                m.retain(|k, _| !k.ends_with("_micros"));
                m.values_mut().for_each(scrub);
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(scrub),
            _ => {}
        }
    }
    let mut doc: serde_json::Value = serde_json::from_slice(&o.stdout).expect("one JSON document");
    doc.as_object_mut().expect("an object").remove("trust");
    scrub(&mut doc);
    doc
}

/// The `trust` object of `antt report`'s document.
fn trust_of(o: &Output) -> serde_json::Value {
    let doc: serde_json::Value = serde_json::from_slice(&o.stdout).expect("one JSON document");
    doc["trust"].clone()
}

#[test]
fn help_lists_every_extension_under_the_flag() {
    let out = antt(&["--help"]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(stdout.contains("--allow-native-ext EXT,…"), "{stdout}");
    assert!(
        stdout.contains("native extensions, for --allow-native-ext"),
        "{stdout}"
    );
    // one line per extension antt-native ships, in its order, requirements stated
    assert!(stdout.contains("\n  nat "), "{stdout}");
    assert!(
        stdout.contains("\n  list ") && stdout.contains("(requires nat)"),
        "{stdout}"
    );
    // called with nothing, antt prints the same text on stderr with exit 2
    let out = antt(&[]);
    let (_, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr.contains("\n  nat "), "{stderr}");
    // a command's own help names them all on the flag's line
    for cmd in ["check", "print", "nf", "type", "info", "tokens", "report"] {
        let out = antt(&[cmd, "--help"]);
        let (stdout, _) = text(&out);
        let line = (stdout.lines())
            .find(|l| l.starts_with("  --allow-native-ext EXT,…: "))
            .unwrap_or_else(|| panic!("{cmd}: {stdout}"));
        let names = line.rsplit_once("This build has: ").expect("the names").1;
        let names: Vec<&str> = names.split(", ").collect();
        assert!(
            names.contains(&"nat") && names.contains(&"list"),
            "{cmd}: {line}"
        );
    }
}

/// What lets one cached file serve runs with the flag and without:
/// a file that imports no extension's
/// module gets the same report, step counts included, whatever is enabled. Two library modules
/// whose counts once moved, and the nest of two-argument calls that was once quadratic under the flag.
#[test]
fn enabling_an_extension_moves_no_step_of_a_file_that_imports_nothing() {
    let lib = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib/src");
    let dir = std::env::temp_dir().join(format!("antt-native-steps-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let nest = dir.join("Nest.antt");
    let calls = (0..256).fold("true".to_string(), |t, _| format!("(not2 {t} true)"));
    common::write(
        &nest,
        format!(
            "data Bool : Type 0 where\n  true false : Bool\n\nabbrev not2 : Bool → Bool → Bool\nnot2 true _ = false\nnot2 false _ = true\n\nabbrev p : Id Bool {calls} true\np = refl\n"
        ),
    )
    .unwrap();
    for file in [lib.join("Path.antt"), lib.join("Circle/Winding.antt"), nest] {
        let f = file.to_str().unwrap();
        let plain = antt(&["report", "--no-cache", f]);
        let flagged = antt(&["report", "--no-cache", "--allow-native-ext", "nat", f]);
        assert_eq!(plain.status.code(), Some(0), "{f}: {}", text(&plain).1);
        assert_eq!(
            report_without_trust(&plain),
            report_without_trust(&flagged),
            "{f}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A call of `omega`, `grind` or `grind_qf` imports the extension, so one cache serves runs with the flag and without.
#[test]
fn a_call_of_a_tactic_of_arithmetic_imports_the_extension() {
    for (name, call) in [
        ("Omega", "first_of (omega, assumption)"),
        ("Grind", "grind"),
        ("GrindQf", "first_of (grind_qf, assumption)"),
    ] {
        let dir = std::env::temp_dir().join(format!("antt-call-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        common::scratch_project(&dir);
        let below = format!("pub t : (A : Type 0) → A → A\nt A x = {call}\n");
        common::write(dir.join("Below.antt"), below).unwrap();
        common::write(dir.join("Lib.antt"), "pub mod Below\n").unwrap();
        let run = |on: bool| {
            let flag = on.then_some(["--allow-native-ext", "nat"]);
            let out = Command::new(env!("CARGO_BIN_EXE_antt"))
                .env("ANTT_CACHE_DIR", dir.join("cache"))
                .arg("check")
                .args(flag.iter().flatten())
                .arg(&dir)
                .output();
            out.expect("antt runs").status.code()
        };
        let seen = [false, true, false, true].map(run);
        assert_eq!(seen, [1, 0, 1, 0].map(Some), "{name}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[test]
fn a_well_formed_list_is_accepted_everywhere_and_changes_no_verdict() {
    let surface = fixtures().join("surface/accept/core/Naturals.antt");
    let core = fixtures().join("accept/core/Church.core.antt");
    // (a library whose fixtures include must-reject modules: exit 1 with or without the flag)
    let project = fixtures().join("surface/libraries/basic");
    for (args, status) in [
        (vec!["check", surface.to_str().unwrap()], 0),
        (vec!["check", core.to_str().unwrap()], 0),
        (vec!["print", core.to_str().unwrap()], 0),
        (vec!["type", surface.to_str().unwrap(), "two"], 0),
        (vec!["check", project.to_str().unwrap()], 1),
        (vec!["report", surface.to_str().unwrap()], 0),
    ] {
        let plain = antt(&args);
        let mut flagged_args = args.clone();
        // after FILE, as scripts write it; names in any order, blanks allowed
        flagged_args.extend(["--allow-native-ext", "list, nat"]);
        let flagged = antt(&flagged_args);
        assert_eq!(
            plain.status.code(),
            Some(status),
            "{args:?}: {}",
            text(&plain).1
        );
        assert_eq!(
            flagged.status.code(),
            Some(status),
            "{flagged_args:?}: {}",
            text(&flagged).1
        );
        // what is printed is a function of the file and of nothing the flag changes yet (stdout;
        // the project summary's wall-clock tail is on stderr) — but for one thing: `antt report`
        // says in its `trust` object which extensions the run enabled, in registration order
        if args[0] == "report" {
            assert_eq!(trust_of(&plain)["native_extensions"], serde_json::json!([]));
            assert_eq!(trust_of(&plain)["clean"], true);
            assert_eq!(
                trust_of(&flagged)["native_extensions"],
                serde_json::json!(["nat", "list"])
            );
            assert_eq!(trust_of(&flagged)["clean"], false);
            assert!(trust_of(&plain).get("native_operations").is_none());
            assert_eq!(
                report_without_trust(&plain),
                report_without_trust(&flagged),
                "{args:?}"
            );
        } else {
            assert_eq!(deterministic(&plain), deterministic(&flagged), "{args:?}");
        }
    }
    // before FILE too, and for nf
    let out = antt(&[
        "nf",
        "--allow-native-ext",
        "nat",
        surface.to_str().unwrap(),
        "two",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out).1);
}

#[test]
fn the_nat_module_is_imported_under_the_flag_and_refused_without_it() {
    let file = fixtures().join("native/accept/Arithmetic.antt");
    let f = file.to_str().unwrap();
    let plain = antt(&["check", f]);
    assert_eq!(plain.status.code(), Some(1), "{}", text(&plain).1);
    let said = format!("{}{}", text(&plain).0, text(&plain).1);
    assert!(
        said.contains("module `Prim.Native.Nat`: it belongs to the native extension `nat`, which this run has not enabled; ")
            && said.contains("pass `--allow-native-ext nat`"),
        "{said}"
    );
    let flagged = antt(&["check", "--allow-native-ext", "nat", f]);
    assert_eq!(flagged.status.code(), Some(0), "{}", text(&flagged).1);
    // the extensions that ship draw no warning (docs/native-extensions.md, "The warning")
    for enabled in ["nat", "nat,char,string"] {
        let checked = antt(&["check", "--allow-native-ext", enabled, f]);
        let said = format!("{}{}", text(&checked).0, text(&checked).1);
        assert!(!said.contains("warning"), "{enabled}: {said}");
        let report = antt(&["report", "--allow-native-ext", enabled, f]);
        assert_eq!(
            trust_of(&report)["native_warnings"],
            serde_json::json!([]),
            "{enabled}"
        );
    }
    // (the key is said only of a run that enabled an extension)
    let trust = trust_of(&antt(&["report", f]));
    assert!(trust.get("native_warnings").is_none(), "{trust}");
    let nf = antt(&["nf", "--allow-native-ext", "nat", f, "answer"]);
    assert_eq!(text(&nf).0.trim(), "774706380", "{}", text(&nf).1);
    // the report says which definitions take the extension's word
    let report = antt(&["report", "--allow-native-ext", "nat", f]);
    assert_eq!(
        trust_of(&report)["native_operations"],
        serde_json::json!(antt_native::nat::OPS)
    );
    // and in which kernel items' own checks it answered: operations for `sum` and `both`, only
    // literals for `suc-folds`
    let answers = trust_of(&report)["native_answers"].clone();
    // (an item is named as the kernel names it: under the fixture's module)
    let asked = |decl: &str| {
        (answers.as_array().expect("a list").iter())
            .find(|a| a["item"] == format!("accept.Arithmetic.{decl}"))
            .map(|a| (a["operations"].clone(), a["literals"].clone()))
    };
    let nat = serde_json::json!([antt_native::nat::SORT]);
    let op = |name: &str| format!("{}.{name}", antt_native::nat::MODULE_NAME);
    for (decl, ops) in [
        ("sum", vec![op("◌+◌")]),
        ("both", vec![op("◌%◌"), op("◌/◌")]),
        ("suc-folds", vec![]),
    ] {
        let want = Some((serde_json::json!(ops), nat.clone()));
        assert_eq!(asked(decl), want, "{decl}: {answers}");
    }
    // under the flag, a name of the module used without the import is told which import brings it
    let dir = std::env::temp_dir().join(format!("antt-native-flag-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let bare = dir.join("Bare.antt");
    common::write(&bare, "abbrev x : ℕ\nx = 5\n").unwrap();
    let out = antt(&["check", "--allow-native-ext", "nat", bare.to_str().unwrap()]);
    let said = format!("{}{}", text(&out).0, text(&out).1);
    assert!(
        said.contains("add `from Prim.Native.Nat use ℕ` at the top of the file"),
        "{said}"
    );
    // a normal form that no limit serves says so
    let wide = "from Prim.Native.Nat use ℕ, ◌^◌\n\nx : ℕ\nx = 2 ^ (2 ^ 31)\n";
    common::write(&bare, wide).unwrap();
    let out = antt(&[
        "nf",
        "--allow-native-ext",
        "nat",
        bare.to_str().unwrap(),
        "x",
    ]);
    let said = text(&out).1;
    assert!(said.contains("one operation alone was charged"), "{said}");
    std::fs::remove_dir_all(&dir).unwrap();
    // the module is no file, so it is not among the modules that the report lists
    let doc: serde_json::Value = serde_json::from_slice(&report.stdout).expect("one JSON document");
    let modules = doc["modules"].as_array().expect("a list");
    assert!(
        (modules.iter()).all(|m| m["name"] != antt_native::nat::MODULE_NAME),
        "{doc}"
    );
}

/// `antt check`'s summary line for a surface file or a library shows a sign whenever `antt report`
/// would say `trust.clean: false` for an extension: which were enabled, and in how many admitted
/// kernel items' checks native code answered (the report's own count). Without the flag it says
/// nothing of them.
#[test]
fn the_summary_line_says_what_rests_on_native_code() {
    let summary = |status: i32, args: &[&str]| {
        let out = antt(args);
        assert_eq!(
            out.status.code(),
            Some(status),
            "{args:?}: {}",
            text(&out).1
        );
        text(&out).1
    };
    let file = |f: &str| fixtures().join(f).to_str().unwrap().to_owned();
    let none = "it answered in none of the checks by which this session admitted an item";

    let uses = file("native/accept/Arithmetic.antt");
    let report = antt(&["report", "--allow-native-ext", "nat", &uses]);
    let answers = trust_of(&report)["native_answers"].clone();
    let answered = answers.as_array().expect("a list").len();
    assert!(answered > 0);
    let said = summary(0, &["check", "--allow-native-ext", "nat", &uses]);
    let want = format!(
        "; native code enabled (nat: --allow-native-ext): it answered in the checks of {answered} \
         of the kernel item(s) this session admitted\n"
    );
    assert!(said.contains(&want), "{said}");

    let plain = file("surface/accept/core/Naturals.antt");
    let said = summary(0, &["check", "--allow-native-ext", "list,nat", &plain]);
    let want = format!("; native code enabled (nat, list: --allow-native-ext): {none}\n");
    assert!(said.contains(&want), "{said}");
    assert!(!summary(0, &["check", &plain]).contains("native code"));

    // nothing is admitted here, whatever native code was asked on the way to the refusal
    let wrong = file("native/reject/WrongSum.antt");
    let said = summary(1, &["check", "--allow-native-ext", "nat", &wrong]);
    assert!(
        said.contains("0 declaration(s) admitted, 1 rejected"),
        "{said}"
    );
    assert!(said.contains(none), "{said}");

    // a project: one line per library, each of its own items and of what it reaches, though one session holds both
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib/native");
    let project = project.to_str().unwrap();
    let said = summary(0, &["check", "--allow-native-ext", "nat", project]);
    let line = |library: &str| {
        let name = format!("library `{library}`");
        (said.lines().find(|l| l.contains(&name))).unwrap_or_else(|| panic!("{name}: {said}"))
    };
    assert!(line("std").contains(none), "{said}");
    assert!(
        line("native").contains("it answered in the checks of "),
        "{said}"
    );
}

/// On a library's line the count is of the items of the modules that are reported for it. `app` imports `base`'s root
/// module and nothing else of `base`. The root goes by the library's name alone, which every name in `base` begins with:
/// the item of `base.Sums` in whose check native code answered is still none of `app`'s.
#[test]
fn a_librarys_line_counts_no_native_answer_in_a_module_that_it_does_not_reach() {
    let dir = std::env::temp_dir().join(format!("antt-native-reach-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (file, text) in [
        (
            "antt-project.json",
            r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
        ),
        ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
        (
            "base/Lib.antt",
            "pub mod Sums\n\nabbrev pub r : Type 1\nr = Type 0\n",
        ),
        (
            "base/Sums.antt",
            "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌\n\nabbrev sum : Id ℕᴺ (2 +ᴺ 3) 5\nsum = refl\n",
        ),
        (
            "app/Lib.antt",
            "from base use r\n\nabbrev pub a : Type 1\na = r\n",
        ),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::write(path, text).expect("written");
    }
    let out = antt(&["check", "--allow-native-ext", "nat", dir.to_str().unwrap()]);
    let said = text(&out).1;
    assert_eq!(out.status.code(), Some(0), "{said}");
    let line = |library: &str| {
        let name = format!("library `{library}`");
        (said.lines().find(|l| l.contains(&name))).unwrap_or_else(|| panic!("{name}: {said}"))
    };
    let of_these = "of this library or of what it reaches";
    assert!(
        line("base").contains(&format!(
            "it answered in the checks of 1 kernel item(s) {of_these}"
        )),
        "{said}"
    );
    // (app's line counts one module of its dependencies, the root)
    assert!(
        line("app").contains("with 1 module(s) of its dependencies"),
        "{said}"
    );
    assert!(
        line("app").contains(&format!(
            "it answered in none of the checks by which this session admitted an item {of_these}"
        )),
        "{said}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A project on disk: library `p`, whose one module beside its root takes an answer of `nat`'s; `key` stands at the top of its
/// project file.
fn project_with(tag: &str, key: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("antt-native-key-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (file, text) in [
        ("antt-project.json", project_file_with(key)),
        ("src/Lib.antt", "pub mod Sums\n".to_string()),
        (
            "src/Sums.antt",
            "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌\n\nabbrev pub sum : Id ℕᴺ (2 +ᴺ 3) 5\nsum = refl\n"
                .to_string(),
        ),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::write(path, text).expect("written");
    }
    dir
}

/// The text of [`project_with`]'s project file.
fn project_file_with(key: &str) -> String {
    format!(r#"{{"name":"p"{key}}}"#)
}

const NAT_KEY: &str = r#","native-extensions":["nat"]"#;

/// A program that embeds antt may have no flag `--allow-native-ext`, and its project may stand in no file. Under a resolver of the host's
/// own, the editor's note on native code names neither, for an extension of the host's set and for one that the project names; and
/// a host can have it say words of its own (`Surface::with_enablers`).
#[test]
fn a_hosts_user_is_told_who_enabled_native_code_in_words_that_fit_the_host() {
    use antt_elab::session::Enablers;
    use antt_ide::FrontEnd as _;
    let own = Enablers {
        project: "Host.toml".to_string(),
        host: "the host's build".to_string(),
    };
    for (tag, key, selected, by, said) in [
        (
            "host-set",
            "",
            "nat",
            None,
            "nat: by the program that runs antt",
        ),
        (
            "host-project",
            NAT_KEY,
            "",
            None,
            r#"nat: by the project's "native-extensions""#,
        ),
        (
            "host-set-own",
            "",
            "nat",
            Some(own.clone()),
            "nat: the host's build",
        ),
        ("host-project-own", NAT_KEY, "", Some(own), "nat: Host.toml"),
    ] {
        let dir = project_with(tag, key);
        let file = dir.join("src/Sums.antt");
        let source = std::fs::read_to_string(&file).unwrap();
        let messages = antt_terms::with_large_stack(move |stack| {
            let project = antt_elab::project::Project::read(&dir.join("antt-project.json"));
            let project = project.expect("a project");
            let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            let surface = antt_elab::ide::Surface::on_stack(stack)
                .with_natives(match selected {
                    "" => antt_terms::native::NativeSet::none_of(registry),
                    names => registry.select(names).expect("a set"),
                })
                .with_resolver(Box::new(move |_, _| {
                    let modules = antt_elab::session::ProjectModules::new(project.clone(), 0);
                    Ok(("p.Sums".to_string(), Box::new(modules)))
                }));
            let surface = match by {
                Some(by) => surface.with_enablers(by),
                None => surface,
            };
            let analysis = surface.analyze(file.to_str().unwrap(), &source);
            let of = |d: &antt_ide::Diagnostic| format!("{}: {}", d.kind, d.message);
            analysis.diagnostics().iter().map(of).collect::<Vec<_>>()
        });
        let want = format!(
            "NativeCode: native code enabled ({said}): what it computes is trusted, not checked"
        );
        assert_eq!(messages, [want], "{tag}");
    }
}

/// `"native-extensions": ["nat"]` in the project file enables the extension for every command on the project, with no
/// flag. What is printed says that native code answered, as under the flag, and what enabled it.
#[test]
fn the_project_files_key_enables_an_extension_and_the_run_says_so() {
    let dir = project_with("on", NAT_KEY);
    let (dir_arg, file) = (dir.to_str().unwrap(), dir.join("src/Sums.antt"));
    let file = file.to_str().unwrap();
    let by_file = r#"; native code enabled (nat: "native-extensions" in the project file): it answered in the checks of 1 "#;
    for args in [&["check", dir_arg][..], &["check", file][..]] {
        let out = antt(args);
        let said = text(&out).1;
        assert_eq!(out.status.code(), Some(0), "{args:?}: {said}");
        assert!(said.contains(by_file), "{args:?}: {said}");
    }
    // under the flag as well, the flag is named: it would have sufficed
    let said = text(&antt(&["check", "--allow-native-ext", "nat", file])).1;
    assert!(
        said.contains("; native code enabled (nat: --allow-native-ext): "),
        "{said}"
    );
    let said = text(&antt(&["check", "--allow-native-ext", "nat,list", file])).1;
    assert!(said.contains("(nat, list: --allow-native-ext)"), "{said}");
    // the report: not clean, and who enabled what
    let report = antt(&["report", file]);
    let trust = trust_of(&report);
    assert_eq!(trust["clean"], false, "{trust}");
    assert_eq!(
        trust["native_extensions"],
        serde_json::json!(["nat"]),
        "{trust}"
    );
    assert_eq!(
        trust["native_extensions_by_the_project_file"],
        serde_json::json!(["nat"]),
        "{trust}"
    );
    let trust = trust_of(&antt(&["report", "--allow-native-ext", "nat", file]));
    assert_eq!(
        trust["native_extensions_by_the_project_file"],
        serde_json::json!([]),
        "{trust}"
    );
    // nf's note; the commands of an editor
    let out = antt(&["type", file, "sum"]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    assert!(
        text(&out)
            .1
            .contains("1 native extension(s) enabled (--allow-native-ext, or the project file)"),
        "{:?}",
        text(&out)
    );
    // the commands of an editor print no summary: a note says what no flag shows, and under the flag nothing is added
    let note =
        r#"Sums.antt: note: native code enabled (nat: "native-extensions" in the project file)"#;
    let at = format!("{file}:3:12");
    for args in [
        &["tokens", file][..],
        &["info", file][..],
        &["info", &at][..],
    ] {
        let out = antt(args);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {stdout}{stderr}");
        assert_eq!(stderr.matches(note).count(), 1, "{args:?}: {stderr}");
        assert!(!stdout.contains("has not enabled"), "{args:?}: {stdout}");
        let flagged = [&[args[0], "--allow-native-ext", "nat"][..], &args[1..]].concat();
        assert!(
            !text(&antt(&flagged)).1.contains("native code enabled"),
            "{flagged:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    // each extension by what enabled it
    let dir = project_with("both", r#","native-extensions":["nat","list"]"#);
    let said = text(&antt(&[
        "check",
        "--allow-native-ext",
        "nat",
        dir.to_str().unwrap(),
    ]))
    .1;
    assert!(
        said.contains(
            r#"(list: "native-extensions" in the project file; nat: --allow-native-ext)"#
        ),
        "{said}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The printer computes a type's head as the kernel does, through a native literal too: `F 0` is the case of `zero`, and `F 2` that of `suc`, at `1`. So a record
/// literal that is held against such a type has its implicit binder in braces, and the print reads back. Of the two records one binds `A` implicitly and one explicitly, under
/// one field's name: a wrong case would show a brace that antt refuses. A literal is opened only where each field of its constructor is again a literal of the same extension:
/// the empty string is, and `"a"`, whose first field is a character, is not, so there the print stays plain, and is not pasted.
#[test]
fn a_type_that_is_computed_from_a_native_literal_tells_a_literals_record() {
    let dir = project_with(
        "a-types-head",
        r#","native-extensions":["nat","char","string"]"#,
    );
    let file = dir.join("src/Sums.antt");
    const ABOVE: &str = "from Prim.Native.Nat use ℕ, zero, suc\nfrom Prim.Native.String use String, [], ◌∷◌\n\n\
        record R1 : Type 1 where\n  k : {A : Type 0} → A → A\n\nrecord R2 : Type 1 where\n  k : (A : Type 0) → A → A\n\n\
        abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\n\
        abbrev F : ℕ → Type 1\nF zero = R1\nF (suc zero) = R2\nF (suc (suc n)) = R1\n\n\
        abbrev Fs : String → Type 1\nFs [] = R1\nFs (c ∷ s) = R1\n\n";
    for (at, record, written, shown) in [
        ("F 0", "R1", "λ a. a", "λ {A} a. a"),
        ("F 1", "R2", "λ A a. a", "λ A a. a"),
        ("F 2", "R1", "λ a. a", "λ {A} a. a"),
        ("Fs \"\"", "R1", "λ a. a", "λ {A} a. a"),
        ("Fs \"a\"", "R1", "λ a. a", "λ A a. a"),
    ] {
        let t = |name: &str, ty: &str| format!("abbrev {name} : {ty}\n{name} u = zero\n");
        let ty =
            format!("Same {{A = {record}}} (let x : {at} = record {{ k = {written} }} in x) → ℕ");
        std::fs::write(&file, format!("{ABOVE}{}", t("t", &ty))).expect("written");
        let out = antt(&["type", file.to_str().unwrap(), "t"]);
        let printed = text(&out).0;
        assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
        assert!(
            printed.contains(&format!("let x : {at} = record {{k = {shown}}} in x")),
            "{printed}"
        );
        // (pasted as a signature, the print is admitted)
        if at != "Fs \"a\"" {
            let pasted = format!("{ABOVE}{}", t("again", printed.trim()));
            std::fs::write(&file, pasted).expect("written");
            let out = antt(&["check", "--no-cache", file.to_str().unwrap()]);
            assert_eq!(out.status.code(), Some(0), "{printed}: {:?}", text(&out));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A native extension's module is named by its whole path, with no `use` line. antt prints its items so where the file has
/// no shorter name for them, and what it prints is read back. The run and the report say that native code is enabled, as with a
/// `use` line. Where the extension is not enabled the path is refused: with no cache, and over the cache that the run with the key left.
/// `Prim.Axiom` is not named so.
#[test]
fn a_native_module_is_named_by_its_path_with_no_use_line() {
    let dir = project_with("by-a-path", NAT_KEY);
    let file = dir.join("src/Sums.antt");
    // (a module above it, which names nothing of the extension)
    std::fs::write(dir.join("src/Lib.antt"), "pub mod Sums\npub mod Over\n").expect("written");
    std::fs::write(
        dir.join("src/Over.antt"),
        "from p.Sums use sum\n\nabbrev pub again : Id _ sum sum\nagain = refl\n",
    )
    .expect("written");
    let write = |body: &str| {
        let text = format!(
            "abbrev pub sum : Id Prim.Native.Nat.ℕ (Prim.Native.Nat.◌+◌ 2 3) 5\nsum = {body}\n"
        );
        std::fs::write(&file, text).expect("written");
    };
    let key = |key: &str| {
        std::fs::write(dir.join("antt-project.json"), project_file_with(key)).expect("written")
    };
    let cache = dir.join("cache");
    let check = |args: &[&str]| {
        Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", &cache)
            .args(args)
            .arg(&dir)
            .output()
            .expect("antt runs")
    };
    write("refl");
    for _ in 0..2 {
        let out = check(&["check"]);
        assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
        assert!(
            text(&out).1.contains("native code enabled (nat:"),
            "{:?}",
            text(&out)
        );
    }
    let trust = trust_of(&antt(&["report", file.to_str().unwrap()]));
    assert_eq!(trust["clean"], false, "{trust}");
    assert_eq!(
        trust["native_extensions"],
        serde_json::json!(["nat"]),
        "{trust}"
    );
    // not enabled: the kept file is not taken, and the text is refused, in the words that a `use` line gets
    key("");
    for args in [&["check"][..], &["check", "--no-cache"]] {
        let out = check(args);
        let said = format!("{}{}", text(&out).0, text(&out).1);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {said}");
        assert!(
            said.contains("--allow-native-ext") && said.contains("native-extensions"),
            "{args:?}: {said}"
        );
    }
    key(NAT_KEY);
    // the path that a goal's line shows, and the same written out
    write("?h");
    let out = antt(&["check", "--allow-holes", file.to_str().unwrap()]);
    let said = format!("{}{}", text(&out).0, text(&out).1);
    let shown = "Id Prim.Native.Nat.ℕ (Prim.Native.Nat.◌+◌ 2 3) 5";
    assert!(said.contains("from Prim.Native.Nat use ℕ, ◌+◌"), "{said}");
    write(&format!("let h : {shown} = refl in h"));
    assert_eq!(check(&["check"]).status.code(), Some(0));
    let _ = std::fs::remove_dir_all(&dir);
}

/// No run without the extension takes a checked file that leans on it, however the text names the module. The loader looks for such paths by
/// characters, before anything is parsed, and the reader of names goes down one only if the loader has told of its module. So where the
/// loader's look misses a path, the path is refused, with the key too. If the reader did not ask,
/// each of these texts that the look misses would leave a file with no `natives` line,
/// and a run without the key would take that file. (The look reads a path with an
/// escape in it too.)
#[test]
fn no_run_without_the_extension_takes_a_file_that_leans_on_it() {
    const K: &str = "pub k : Prim.Native.Nat.ℕ\nk = Prim.Native.Nat.◌+◌ 2 3\n";
    let item = [("A", "abbrev pub x : Type 0\nx = Unit\n")];
    let data = [("A", "pub data Prim : Type 0 where\n  c : Prim\n")];
    let keyword = [("A", "abbrev pub «data» : Type 0 → Type 0\n«data» x = x\n")];
    let deep = [
        ("A", "pub mod Prim\n"),
        ("A/Prim", "pub mod Native\n"),
        ("A/Prim/Native", "pub mod Nat\n"),
        (
            "A/Prim/Native/Nat",
            "abbrev pub zero : Type 0\nzero = Unit\n",
        ),
    ];
    // (what it is, the other modules, the text, and whether it is read where the extension is enabled)
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], String, bool);
    let cases: [Case<'_>; 11] = [
        ("a plain path", &[], K.to_string(), true),
        ("beside use Prim", &[], format!("use Prim\n\n{K}"), true),
        ("beside a group line for the module", &[], format!("from Prim.Native.Nat use zero\n\n{K}"), true),
        ("an item brought as Prim", &item, format!("from p.A use x as Prim\n\n{K}"), false),
        ("a data type Prim brought", &data, format!("from p.A use Prim\n\n{K}"), false),
        ("an item of Prim brought as Prim", &[], format!("from Prim use Unit as Prim\n\n{K}"), false),
        ("the last segment escaped", &[], K.replace("Native.Nat", "Native.«Nat»"), true),
        ("the middle segment escaped", &[], K.replace("Native.Nat", "«Native».Nat"), true),
        ("the first segment escaped", &[], K.replace("Prim.Native", "«Prim».Native"), true),
        (
            "after a name that ends in the word data",
            &keyword,
            "use p.A\n\npub k : Type 0\nk = A.data Prim.Native.Nat.ℕ\n".to_string(),
            true,
        ),
        (
            "a spelling that stands in the header too",
            &deep,
            "from p.A use Prim.Native.Nat.zero as z\n\nabbrev pub k : Id _ Prim.Native.Nat.zero Prim.Native.Nat.zero\nk = refl\n".to_string(),
            true,
        ),
    ];
    for (n, (what, others, text_of_d, read)) in cases.iter().enumerate() {
        let dir =
            std::env::temp_dir().join(format!("antt-native-leans-{n}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let write = |file: &str, text: &str| {
            let path = dir.join(file);
            std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
            std::fs::write(path, text).expect("written");
        };
        let tops = others.iter().filter(|(name, _)| !name.contains('/'));
        let lib: String = (tops.map(|(name, _)| format!("pub mod {name}\n"))).collect();
        write("src/Lib.antt", &format!("{lib}pub mod D\npub mod E\n"));
        for (name, text) in others.iter() {
            write(&format!("src/{name}.antt"), text);
        }
        write("src/D.antt", text_of_d);
        write(
            "src/E.antt",
            "from p.D use k\n\nabbrev pub e : Id _ k k\ne = refl\n",
        );
        let cache = dir.join("cache");
        let check = |args: &[&str]| {
            let out = Command::new(common::antt_program())
                .env("ANTT_CACHE_DIR", &cache)
                .args(args)
                .current_dir(&dir)
                .output()
                .expect("antt runs");
            (
                out.status.code(),
                format!("{}{}", text(&out).0, text(&out).1),
            )
        };
        write("antt-project.json", &project_file_with(NAT_KEY));
        let wanted = if *read { Some(0) } else { Some(1) };
        let (cold, said) = check(&["check", "."]);
        assert_eq!(cold, wanted, "{what}, with the key: {said}");
        let (warm, said) = check(&["check", "."]);
        assert_eq!(warm, wanted, "{what}, with the key, over the cache: {said}");
        // (the closing line tells of a file that was taken from the cache and leans on an extension)
        assert_eq!(
            said.contains("taken from the cache import an extension's module"),
            *read,
            "{what}: {said}"
        );
        write("antt-project.json", &project_file_with(""));
        for args in [
            &["check", "."][..],
            &["check", "-j", "2", "."],
            &["check", "src/E.antt"],
            &["report", "src/E.antt"],
            &["check", "--no-cache", "."],
        ] {
            let (code, said) = check(args);
            assert_eq!(code, Some(1), "{what}, without the key, {args:?}: {said}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Without key or flag the extension's module is refused, and the refusal names both remedies.
#[test]
fn without_key_or_flag_the_refusal_names_both() {
    let dir = project_with("off", "");
    let out = antt(&["check", dir.to_str().unwrap()]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    let flag = "pass `--allow-native-ext nat` to an `antt` command";
    let key = r#""native-extensions": ["nat"]"#;
    assert!(
        stdout.contains(&format!(
            "which this run has not enabled; to enable it, add {key} at the top level of "
        )) && stdout.contains(&format!("antt-project.json, or {flag}")),
        "{stdout}{stderr}"
    );
    // (an editor's command is told the same among the file's diagnostics, and no note says that native code is enabled)
    let at = format!("{}:1:1", dir.join("src/Sums.antt").display());
    let (stdout, stderr) = text(&antt(&["info", "--json", &at]));
    assert!(
        stdout.contains("which this run has not enabled"),
        "{stdout}{stderr}"
    );
    assert!(!stderr.contains("native code enabled"), "{stderr}");
    let _ = std::fs::remove_dir_all(&dir);
    // (and in a session over no project)
    let said = |src: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            let opts = antt_elab::session::CheckOptions {
                natives: antt_terms::native::NativeSet::none_of(registry),
                ..antt_elab::session::CheckOptions::on(stack)
            };
            let checked = antt_elab::session::check_file_with(src, opts);
            let errors =
                (checked.stopped.iter()).chain(checked.decls.iter().flat_map(|d| &d.errors));
            errors.map(|e| e.render(src)).collect::<Vec<_>>().join("\n")
        })
    };
    let nat = said("from Prim.Native.Nat use ℕ\n");
    assert!(
        nat.contains(&format!(
            "which this run has not enabled; to enable it, {flag}, or check this file inside a project whose antt-project.json has {key} at its top level"
        )),
        "{nat}"
    );
    // (with the extensions that it requires)
    let string = said("from Prim.Native.String use String\n");
    assert!(
        string.contains("`--allow-native-ext nat,char,string`")
            && string.contains(r#"["nat", "char", "string"]"#),
        "{string}"
    );
}

/// A list that cannot be had is a usage error, said once, and nothing is checked.
#[test]
fn a_key_that_cannot_be_had_is_a_usage_error() {
    for (key, why) in [
        (
            r#","native-extensions":["int"]"#,
            r#""native-extensions" names "int", and there is no native extension of that name; the available ones are nat, list"#,
        ),
        (
            r#","native-extensions":["list"]"#,
            r#""native-extensions" names "list", which requires "nat"; name it too"#,
        ),
        (
            r#","native-extensions":["nat","nat"]"#,
            r#""native-extensions" names "nat" twice"#,
        ),
    ] {
        let dir = project_with("bad", key);
        let file = dir.join("src/Sums.antt");
        for args in [
            &["check", dir.to_str().unwrap()][..],
            &["check", file.to_str().unwrap()][..],
            &["report", file.to_str().unwrap()][..],
            &["type", file.to_str().unwrap(), "sum"][..],
            &["tokens", file.to_str().unwrap()][..],
            &["info", file.to_str().unwrap()][..],
        ] {
            let out = antt(args);
            let (stdout, stderr) = text(&out);
            assert_eq!(
                out.status.code(),
                Some(2),
                "{key} {args:?}: {stdout}{stderr}"
            );
            assert_eq!(
                stderr.matches(why).count(),
                1,
                "{key} {args:?}: {stdout}{stderr}"
            );
            assert!(
                !stderr.contains("declaration(s) admitted"),
                "{key} {args:?}: {stderr}"
            );
        }
        // (a core file is no module of the project: the list is not asked for it)
        let core = dir.join("src/Plain.core.antt");
        std::fs::write(&core, "").expect("written");
        let out = antt(&["check", core.to_str().unwrap()]);
        assert_eq!(out.status.code(), Some(0), "{key}: {:?}", text(&out));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// A key of another form than a list of names makes the project file unreadable, which every command reports in its own
/// way, with exit 2.
#[test]
fn a_key_of_another_form_makes_the_project_file_unreadable() {
    let dir = project_with("form", r#","native-extensions":"nat""#);
    let file = dir.join("src/Sums.antt");
    for args in [
        &["check", dir.to_str().unwrap()][..],
        &["check", file.to_str().unwrap()][..],
    ] {
        let out = antt(args);
        let (stdout, stderr) = text(&out);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {stdout}{stderr}");
        assert!(
            format!("{stdout}{stderr}")
                .contains(r#"expected "native-extensions": [ extension names … ]"#),
            "{args:?}: {stdout}{stderr}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The key is the checked project's own. `app` lists the library `p`, whose own project file names `nat`, and names nothing
/// itself: `p`'s module is refused in `app`'s check, and accepted once `app`'s file names the extension too.
#[test]
fn a_dependencys_key_is_not_inherited() {
    let dep = project_with("dep", NAT_KEY);
    let app = dep.join("app");
    let write = |key: &str| {
        std::fs::create_dir_all(app.join("src")).expect("folders");
        let file = format!(r#"{{"name":"app","mounts":{{"p":".."}}{key}}}"#);
        std::fs::write(app.join("antt-project.json"), file).expect("written");
        let text = "use p.Sums\n\nabbrev pub a : Type 1\na = Type 0\n";
        std::fs::write(app.join("src/Lib.antt"), text).expect("written");
    };
    write("");
    let out = antt(&["check", app.to_str().unwrap()]);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    assert!(
        stdout.contains("which this run has not enabled"),
        "{stdout}{stderr}"
    );
    write(NAT_KEY);
    let out = antt(&["check", app.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    let _ = std::fs::remove_dir_all(&dep);
}

/// The language server takes no flag. A document of a project whose file names the extension is analyzed with it; one
/// of a project that does not is told both remedies.
#[test]
fn the_language_server_goes_by_the_project_file() {
    use std::io::Write;
    // (what the one document's diagnostics hold: that native code is enabled and by what, and nothing else; the refusal of the
    // import; the list that cannot be had)
    for (key, said_of_it) in [
        (
            NAT_KEY,
            r#""message":"native code enabled (nat: \"native-extensions\" in the project file): what it computes is trusted, not checked""#,
        ),
        ("", "--allow-native-ext nat"),
        (
            r#","native-extensions":["int"]"#,
            "there is no native extension of that name",
        ),
    ] {
        let dir = project_with("lsp", key);
        let file = dir.join("src/Sums.antt");
        let uri = format!("file://{}", file.display());
        let source = serde_json::to_string(&std::fs::read_to_string(&file).unwrap()).unwrap();
        let messages = [
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#
                .to_string(),
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_string(),
            format!(
                r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"antt","version":1,"text":{source}}}}}}}"#
            ),
            r#"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#.to_string(),
            r#"{"jsonrpc":"2.0","method":"exit"}"#.to_string(),
        ];
        let input: String = (messages.iter())
            .map(|m| format!("Content-Length: {}\r\n\r\n{m}", m.len()))
            .collect();
        let mut server = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .arg("lsp")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("antt lsp starts");
        (server.stdin.take().expect("stdin"))
            .write_all(input.as_bytes())
            .expect("written");
        let out = server.wait_with_output().expect("antt lsp ends");
        let (said, err) = text(&out);
        assert_eq!(out.status.code(), Some(0), "{said}{err}");
        assert!(
            said.contains("textDocument/publishDiagnostics"),
            "{said}{err}"
        );
        assert!(said.contains(said_of_it), "{key}: {said}{err}");
        // (it is information, severity 3, and the only diagnostic of a document that is accepted; where no extension is
        // enabled it is not said)
        let enabled = said.matches("native code enabled").count();
        assert_eq!(enabled, usize::from(key == NAT_KEY), "{key}: {said}{err}");
        if key == NAT_KEY {
            assert!(said.contains(r#""severity":3"#), "{said}");
            assert_eq!(said.matches(r#""severity""#).count(), 1, "{said}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// An open document is told when its project file has changed since it was analyzed, and its next save goes by the
/// new words. Run in this process, on the server and the front end that `antt lsp` puts together, so that the file
/// is rewritten between two answers.
#[test]
fn an_open_document_is_told_that_its_project_file_has_changed() {
    use serde_json::{Value, json};
    let dir = project_with("lsp-open", "");
    let (project, file) = (dir.join("antt-project.json"), dir.join("src/Sums.antt"));
    let uri = format!("file://{}", file.display());
    let source = std::fs::read_to_string(&file).unwrap();
    let hover = json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {
        "textDocument": {"uri": uri}, "position": {"line": 0, "character": 0}}});
    let save = json!({"jsonrpc": "2.0", "method": "textDocument/didSave", "params": {
        "textDocument": {"uri": uri}}});
    // the messages of the diagnostics that `out` publishes, each behind its code
    let published = |out: &[Value]| -> Vec<String> {
        (out.iter()
            .filter_map(|m| m["params"]["diagnostics"].as_array())
            .flatten())
        .map(|d| {
            format!(
                "{}: {}",
                d["code"].as_str().unwrap(),
                d["message"].as_str().unwrap()
            )
        })
        .collect()
    };
    antt_terms::with_large_stack(move |stack| {
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let surface = antt_elab::ide::Surface::on_stack(stack)
            .with_natives(antt_terms::native::NativeSet::none_of(registry));
        let front_ends: [&dyn antt_ide::FrontEnd; 1] = [&surface];
        let mut server =
            antt_lsp::Server::new(&front_ends).looking_every(std::time::Duration::ZERO);
        server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
        let opened = published(&server.handle(
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri, "languageId": "antt", "version": 1, "text": source}}}),
        ));
        let says = |said: &[String], what: &str| said.iter().any(|d| d.contains(what));
        assert!(says(&opened, "--allow-native-ext nat"), "{opened:?}");
        assert_eq!(server.handle(hover.clone()).len(), 1, "nothing has changed");
        // each text of the project file in turn, with how the note names the file, and what the document's
        // diagnostics say once it is saved
        let at = format!("the project file (now {}), or one", project.display());
        for (text, named, then) in [
            (
                project_file_with(NAT_KEY),
                &*at,
                "NativeCode: native code enabled (nat: ",
            ),
            (
                project_file_with(r#","native-extensions":["int"]"#),
                &*at,
                "there is no native extension of that name",
            ),
            (
                project_file_with(NAT_KEY),
                &*at,
                "NativeCode: native code enabled (nat: ",
            ),
            ("{".to_string(), &*at, "not valid JSON"),
            (
                "{}".to_string(),
                "the project file has changed",
                "expected one library",
            ),
        ] {
            let before = published(&server.handle(save.clone()));
            std::fs::write(&project, &text).unwrap();
            let told = published(&server.handle(hover.clone()));
            let (note, kept) = told.split_last().expect("diagnostics are published");
            assert!(
                note.starts_with(&format!("ProjectChanged: {named}")),
                "{text}: {told:?}"
            );
            assert_eq!(kept, before, "{text}: what was shown is still shown");
            let saved = published(&server.handle(save.clone()));
            assert!(says(&saved, then), "{text}: {saved:?}");
            assert!(!says(&saved, "ProjectChanged"), "{text}: {saved:?}");
        }
        // an edit is analyzed when it arrives. The save that follows it analyzes the text again only if a file has
        // changed since, and the project file is such a file
        let mut edit_then_save = |version: u32, key: &str| {
            let text = format!("{source}-- {version}\n");
            server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": text}]}}));
            std::fs::write(&project, project_file_with(key)).unwrap();
            published(&server.handle(save.clone()))
        };
        std::fs::write(&project, project_file_with(NAT_KEY)).unwrap();
        assert_eq!(
            edit_then_save(2, NAT_KEY),
            Vec::<String>::new(),
            "the same key"
        );
        let without = edit_then_save(3, "");
        assert!(says(&without, "--allow-native-ext nat"), "{without:?}");
    });
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn malformed_lists_are_usage_errors_that_say_why() {
    let surface = fixtures().join("surface/accept/core/Naturals.antt");
    let f = surface.to_str().unwrap();
    for (args, expect) in [
