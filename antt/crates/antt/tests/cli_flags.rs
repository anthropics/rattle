// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a flag may stand and which command takes it, through the built binary. The flags' own
//! effects are tested elsewhere; this pins the reading of the command line.

mod common;

use std::process::{Command, Output};

/// Runs antt with a cache directory that does not exist, so that the caller's own is not touched.
fn antt(args: &[&str]) -> Output {
    Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-flags")
        .args(args)
        .output()
        .expect("antt runs")
}

/// The whole usage text; or the reason and one line of usage, which is what a command that was called wrongly, and a word that is no command, get.
fn is_usage_error(o: &Output) -> bool {
    let err = String::from_utf8_lossy(&o.stderr);
    let lines: Vec<&str> = err.lines().collect();
    let short = matches!(lines[..], [why, usage] if why.starts_with("antt: `") && usage.starts_with("usage: antt "));
    o.status.code() == Some(2) && (o.stderr.starts_with(b"usage: antt check") || short)
}

fn church() -> String {
    let here = env!("CARGO_MANIFEST_DIR");
    format!("{here}/../../fixtures/accept/core/Church.core.antt")
}

/// `--step-limit`, `-j` and `--timings` are taken after FILE as before it: `--timings` prints its
/// table, and a step limit of 1 refuses the file.
#[test]
fn a_flag_is_taken_before_file_and_after_it() {
    let core = church();
    for args in [
        ["check", "-j", "1", "--timings", core.as_str()],
        ["check", core.as_str(), "-j", "1", "--timings"],
        ["check", "--timings", core.as_str(), "-j", "1"],
    ] {
        let o = antt(&args);
        assert_eq!(o.status.code(), Some(0), "{args:?}");
        let out = String::from_utf8_lossy(&o.stdout);
        assert!(out.starts_with("name\tkind\tmicros"), "{args:?}: {out}");
    }
    for args in [
        ["check", "--step-limit", "1", core.as_str()],
        ["check", core.as_str(), "--step-limit", "1"],
    ] {
        let o = antt(&args);
        let err = String::from_utf8_lossy(&o.stderr);
        assert_eq!(o.status.code(), Some(3), "{args:?}: {err}");
        assert!(err.contains("[ResourceLimit]"), "{args:?}: {err}");
    }
}

/// A flag given twice and a spelling that antt does not know are usage errors: two lines, of which the first names the flag, and not the whole
/// usage text.
#[test]
fn a_flag_twice_or_unknown_is_a_usage_error() {
    let core = church();
    let cases: [&[&str]; 4] = [
        &["check", "-j", "1", "-j", "2", &core],
        &["check", "--step-limit", "9", &core, "--step-limit", "8"],
        &["check", "--timings", "--timings", &core],
        &["check", "--jobs", "1", &core],
    ];
    for args in cases {
        let o = antt(args);
        let err = String::from_utf8_lossy(&o.stderr);
        assert!(is_usage_error(&o), "{args:?}: {err}");
        assert_eq!(err.lines().count(), 2, "{args:?}: {err}");
        let flag = args.iter().rfind(|a| a.starts_with('-')).expect("a flag");
        let named = format!("antt: `{flag}` is not a flag that `antt check` takes");
        let first = err.lines().next().unwrap_or_default();
        assert!(first.starts_with(&named), "{args:?}: {first}");
    }
}

/// `antt --version` prints one line on standard output, with the build's stamp, and exits 0. The help names whom a bug is reported to.
#[test]
fn the_version_is_one_line_and_the_help_has_an_address() {
    let o = antt(&["--version"]);
    let out = String::from_utf8_lossy(&o.stdout);
    assert_eq!(o.status.code(), Some(0), "{out}");
    let begins = format!("antt {} (build ", env!("CARGO_PKG_VERSION"));
    assert!(
        out.starts_with(&begins) && out.lines().count() == 1,
        "{out}"
    );
    let help = antt(&["help"]);
    let help = String::from_utf8_lossy(&help.stdout);
    let address = format!("report it to {}", antt_elab::report::REPORT_BUGS_TO);
    assert!(help.contains(&address), "{help}");
}

/// `--help` or `-h`, before the command or anywhere after it, and `antt help CMD` print that command's own help on standard output, exit 0: its
/// synopsis, what it does, and a line for each of its flags. FILE need not exist. (That its lines are short and keep step with the usage text:
/// `help_tests` in `src/lib.rs`.)
#[test]
fn a_command_has_a_help_of_its_own() {
    for cmd in [
        "check", "print", "nf", "type", "fmt", "lsp", "info", "tokens", "report",
    ] {
        let asked: [&[&str]; 7] = [
            &[cmd, "--help"],
            &[cmd, "-h"],
            &["help", cmd],
            &["--help", cmd],
            &["-h", cmd],
            &[cmd, "/nonexistent/A.antt", "--help"],
            &["--help", cmd, "/nonexistent/A.antt"],
        ];
        let first = antt(asked[0]);
        for args in asked {
            let o = antt(args);
            let out = String::from_utf8_lossy(&o.stdout);
            assert_eq!(o.status.code(), Some(0), "{args:?}: {out}");
            assert!(o.stderr.is_empty(), "{args:?}");
            assert!(
                out.starts_with(&format!("usage: antt {cmd}")),
                "{args:?}: {out}"
            );
            assert_eq!(o.stdout, first.stdout, "{args:?}");
        }
    }
    let check = antt(&["check", "--help"]);
    let out = String::from_utf8_lossy(&check.stdout);
    for line in [
        "  --no-cache: reads and writes nothing in the cache, and checks everything in this run; ",
        "  --step-limit N: the most kernel steps that one task may take; ",
        "  --process-memory SIZE: ",
        "exit status: 0 accepted; 1 refused; 2 called incorrectly; 3 could not tell: ",
    ] {
        assert!(out.lines().any(|l| l.starts_with(line)), "{line}: {out}");
    }
    let nf = antt(&["nf", "--help"]);
    assert!(String::from_utf8_lossy(&nf.stdout).contains("here 0 says only that"));
    // (a flag of another command is not told)
    assert!(
        !out.contains("--shared") && !out.contains("--type-limit"),
        "{out}"
    );
    // (the whole text is still there, and a word that is no command has no help)
    assert!(antt(&["help"]).stdout.len() > 4 * check.stdout.len());
    assert!(is_usage_error(&antt(&["frobnicate", "--help"])));
}

/// A command that is given too few arguments or too many says what it takes and what it was given, in two lines, and not the whole
/// usage text.
#[test]
fn a_wrong_number_of_arguments_gets_a_reason() {
    for (args, says, usage) in [
        (
            &["check", "A.antt", "B.antt"][..],
            "antt: `antt check` takes one FILE or DIR, and 2 arguments were given: A.antt B.antt",
            "usage: antt check [flags] FILE|DIR (`antt check --help` says what each flag does)",
        ),
        (
            &["check"][..],
            "antt: `antt check` takes one FILE or DIR, and none was given",
            "usage: antt check [flags] FILE|DIR (`antt check --help` says what each flag does)",
        ),
