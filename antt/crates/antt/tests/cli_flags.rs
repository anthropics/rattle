












                "usage: antt COMMAND …, with COMMAND one of check, print, nf, type, fmt, lsp, info, tokens, report, interface (`antt help` has every command and flag)"
                "{args:?}: {out}"
                &*format!("antt: `{}` is not a command", args[0]),
                args.push("x");
                out.starts_with(&format!("usage: antt {cmd}")),
            !err.contains(&format!("antt {}", args[0])),
            "antt: `--bogus` is not a flag that `antt nf` takes (or it was given twice)",
            "antt: `--declared` goes with `antt report DIR` alone, because the report of a FILE already lists its declarations",
            "antt: `--standalone` has no meaning with `--json`",
            "antt: `-j` goes with `antt report DIR` alone: a FILE and the modules that it imports are elaborated one after the other",
            "antt: `-j` is not a flag that `antt check` takes (or it was given twice)",
            "antt: `-j` is not a flag that `antt fmt` takes (or it was given twice)",
            "antt: `A.antt:3` is none of FILE, FILE:LINE:COL and FILE:LINE:COL-LINE:COL, with each LINE and COL a whole number",
            "antt: `A.antt:x:y` is none of FILE, FILE:LINE:COL and FILE:LINE:COL-LINE:COL, with each LINE and COL a whole number",
            "antt: `antt check` takes one FILE or DIR, and 2 arguments were given: A.antt B.antt",
            "antt: `antt check` takes one FILE or DIR, and 5 arguments were given: A.antt B.antt C.antt …",
            "antt: `antt check` takes one FILE or DIR, and none was given",
            "antt: `antt fmt` takes one or more FILEs, or exactly one with --stdout, and 2 arguments were given: A.antt B.antt",
            "antt: `antt print --json` takes checked files (FILE.oantt), interfaces (FILE.iantt) and folders, and none was given",
            "antt: `antt print --json` takes checked files (FILE.oantt), interfaces (FILE.iantt) and folders: `A.antt` is none of these",
            "antt: `antt report` takes one FILE or DIR, and 2 arguments were given: A.antt B.antt",
            "antt: `antt type` takes a FILE and a NAME, and `A.antt` alone was given",
            "usage: antt check [flags] FILE|DIR (`antt check --help` says what each flag does)",
            "usage: antt check [flags] FILE|DIR (`antt check --help` says what each flag does)",
            "usage: antt check [flags] FILE|DIR (`antt check --help` says what each flag does)",
            "usage: antt check [flags] FILE|DIR (`antt check --help` says what each flag does)",
            "usage: antt fmt [--check | --stdout] FILE… (`antt fmt --help` says what each flag does)",
            "usage: antt fmt [--check | --stdout] FILE… (`antt fmt --help` says what each flag does)",
            "usage: antt info [flags] FILE[:LINE:COL[-LINE:COL]] (`antt info --help` says what each flag does)",
            "usage: antt info [flags] FILE[:LINE:COL[-LINE:COL]] (`antt info --help` says what each flag does)",
            "usage: antt nf [flags] FILE NAME (`antt nf --help` says what each flag does)",
            "usage: antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… (`antt print --help` says what each flag does)",
            "usage: antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… (`antt print --help` says what each flag does)",
            "usage: antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… (`antt print --help` says what each flag does)",
            "usage: antt report [flags] FILE.antt|DIR (`antt report --help` says what each flag does)",
            "usage: antt report [flags] FILE.antt|DIR (`antt report --help` says what each flag does)",
            "usage: antt report [flags] FILE.antt|DIR (`antt report --help` says what each flag does)",
            "usage: antt type [flags] FILE NAME (`antt type --help` says what each flag does)",
            "{args:?}"
            "{args:?}: {err}"
            &["--allow-holes"],
            &["--arena-nodes", "100000"],
            &["--goals"],
            &["--help", cmd, "/nonexistent/A.antt"],
            &["--help", cmd],
            &["--json"],
            &["--memory-limit", "1GiB"],
            &["--no-advice"],
            &["--shared"],
            &["--timings"],
            &["-h", cmd],
            &["check", "-j", "1", "-j", "2", "A.antt"][..],
            &["check", "A.antt", "B.antt", "C.antt", "D.antt", "E.antt"][..],
            &["check", "A.antt", "B.antt"][..],
            &["check"][..],
            &["fmt", "--check", "-j", "2", "A.antt"][..],
            &["fmt", "--stdout", "A.antt", "B.antt"][..],
            &["help", cmd],
            &["info", "A.antt:3"][..],
            &["info", "A.antt:x:y"][..],
            &["nf", "A.antt", "-x", "--bogus"][..],
            &["print", "--json", "--standalone", "A.oantt"][..],
            &["print", "--json", "A.antt"][..],
            &["print", "--json"][..],
            &["report", "--declared", "A.antt"][..],
            &["report", "-j", "4", "A.antt"][..],
            &["report", "A.antt", "B.antt"][..],
            &["type", "A.antt"][..],
            &[cmd, "--help"],
            &[cmd, "-h"],
            &[cmd, "/nonexistent/A.antt", "--help"],
            );
            [
            [false, false, false, false, false, true, false],
            [false, false, true, false, false, false, false],
            [true, false, false, false, false, false, false],
            [true, false, false, false, false, false, false],
            [true, false, false, false, true, false, false],
            [true, false, false, false, true, false, false],
            [true, true, true, true, true, false, false],
            [true, true, true, true, true, false, false],
            ],
            args.extend(flag);
            assert!(
            assert!(o.stderr.is_empty(), "{args:?}");
            assert_eq!(!is_usage_error(&o), taken, "{args:?}: {err}");
            assert_eq!(o.status.code(), Some(0), "{args:?}: {out}");
            assert_eq!(o.stdout, first.stdout, "{args:?}");
            err.lines().collect::<Vec<_>>(),
            if matches!(cmd, "nf" | "type") {
            let err = String::from_utf8_lossy(&o.stderr);
            let mut args = vec![cmd, "/nonexistent/X.antt"];
            let o = antt(&args);
            let o = antt(args);
            let out = String::from_utf8_lossy(&o.stdout);
            }
        !out.contains("--shared") && !out.contains("--type-limit"),
        "  --no-cache: reads and writes nothing in the cache, and checks everything in this run; ",
        "  --process-memory SIZE: ",
        "  --step-limit N: the most kernel steps that one task may take; ",
        "check", "print", "nf", "type", "fmt", "lsp", "info", "tokens", "report",
        "exit status: 0 accepted; 1 refused; 2 called incorrectly; 3 could not tell: ",
        "{out}"
        "{out}"
        &["check", "--jobs", "1", &core],
        &["check", "--step-limit", "9", &core, "--step-limit", "8"],
        &["check", "--timings", "--timings", &core],
        &["check", "-j", "1", "-j", "2", &core],
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (&["--allow-native-ext", "nat"], [true; 7]),
        (&["--no-cache"], [true; 7]),
        (&["--step-limit", "9"], [true; 7]),
        (&["-j", "1"], [true, true, true, true, false, false, false]),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        .args(args)
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-flags")
        .expect("antt runs")
        .output()
        // (`--json` is for checked files: a source file, no file at all, and `--standalone` beside it are miscalls)
        // (a flag that the command does not take, or that was given twice, is what is wrong)
        // (a position that is no position)
        // (of a long list the first three)
        // (of two that begin with a dash the one with two is named: a NAME may begin with one)
        ["check", "--step-limit", "1", core.as_str()],
        ["check", "--timings", core.as_str(), "-j", "1"],
        ["check", "-j", "1", "--timings", core.as_str()],
        ["check", core.as_str(), "--step-limit", "1"],
        ["check", core.as_str(), "-j", "1", "--timings"],
        ];
        assert!(
        assert!(err.contains("[ResourceLimit]"), "{args:?}: {err}");
        assert!(first.starts_with(&named), "{args:?}: {first}");
        assert!(is_usage_error(&o), "{args:?}: {err}");
        assert!(is_usage_error(&o), "{args:?}: {err}");
        assert!(out.lines().any(|l| l.starts_with(line)), "{line}: {out}");
        assert!(out.starts_with("name\tkind\tmicros"), "{args:?}: {out}");
        assert_eq!(
        assert_eq!(err.lines().collect::<Vec<_>>(), [says, usage], "{args:?}");
        assert_eq!(err.lines().count(), 2, "{args:?}: {err}");
        assert_eq!(o.status.code(), Some(0), "{args:?}");
        assert_eq!(o.status.code(), Some(2), "{args:?}: {err}");
        assert_eq!(o.status.code(), Some(3), "{args:?}: {err}");
        for (cmd, taken) in COMMANDS.into_iter().zip(takes) {
        for args in asked {
        let asked: [&[&str]; 7] = [
        let err = String::from_utf8_lossy(&o.stderr);
        let err = String::from_utf8_lossy(&o.stderr);
        let err = String::from_utf8_lossy(&o.stderr);
        let err = String::from_utf8_lossy(&o.stderr);
        let first = antt(asked[0]);
        let first = err.lines().next().unwrap_or_default();
        let flag = args.iter().rfind(|a| a.starts_with('-')).expect("a flag");
        let named = format!("antt: `{flag}` is not a flag that `antt check` takes");
        let o = antt(&args);
        let o = antt(&args);
        let o = antt(args);
        let o = antt(args);
        let o = antt(args);
        let out = String::from_utf8_lossy(&o.stdout);
        out.starts_with(&begins) && out.lines().count() == 1,
        }
        }
    );
    );
    // (a flag of another command is not told)
    // (the whole text is still there, and a word that is no command has no help)
    // (what the second line names is there)
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    assert!(
    assert!(
    assert!(antt(&["help"]).stdout.len() > 4 * check.stdout.len());
    assert!(help.contains(&address), "{help}");
    assert!(is_usage_error(&antt(&["frobnicate", "--help"])));
    assert!(String::from_utf8_lossy(&help.stdout).starts_with("usage: antt check"));
    assert!(String::from_utf8_lossy(&nf.stdout).contains("here 0 says only that"));
    assert_eq!(o.status.code(), Some(0), "{out}");
    Command::new(common::antt_program())
    const COMMANDS: [&str; 7] = ["check", "print", "nf", "type", "report", "info", "tokens"];
    for (args, says, usage) in [
    for (flag, takes) in flags {
    for args in [
    for args in [
    for args in [&["frobnicate", "."][..], &["frobnicate"][..]] {
    for args in cases {
    for cmd in [
    for line in [
    format!("{here}/../../fixtures/accept/core/Church.core.antt")
    let address = format!("report it to {}", antt_elab::report::REPORT_BUGS_TO);
    let begins = format!("antt {} (build ", env!("CARGO_PKG_VERSION"));
    let cases: [&[&str]; 4] = [
    let check = antt(&["check", "--help"]);
    let core = church();
    let core = church();
    let err = String::from_utf8_lossy(&o.stderr);
    let flags: [(&[&str], [bool; 7]); 12] = [
    let help = antt(&["help"]);
    let help = antt(&["help"]);
    let help = String::from_utf8_lossy(&help.stdout);
    let here = env!("CARGO_MANIFEST_DIR");
    let lines: Vec<&str> = err.lines().collect();
    let nf = antt(&["nf", "--help"]);
    let o = antt(&["--version"]);
    let out = String::from_utf8_lossy(&check.stdout);
    let out = String::from_utf8_lossy(&o.stdout);
    let short = matches!(lines[..], [why, usage] if why.starts_with("antt: `") && usage.starts_with("usage: antt "));
    o.status.code() == Some(2) && (o.stderr.starts_with(b"usage: antt check") || short)
    }
    }
    }
    }
    }
    }
    }
    }
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! effects are tested elsewhere; this pins the reading of the command line.
//! Where a flag may stand and which command takes it, through the built binary. The flags' own
/// `--help` or `-h`, before the command or anywhere after it, and `antt help CMD` print that command's own help on standard output, exit 0: its
/// `--step-limit`, `-j` and `--timings` are taken after FILE as before it: `--timings` prints its
/// `antt --version` prints one line on standard output, with the build's stamp, and exits 0. The help names whom a bug is reported to.
/// `help_tests` in `src/lib.rs`.)
/// A command that is given too few arguments or too many says what it takes and what it was given, in two lines, and not the whole
/// A flag given twice and a spelling that antt does not know are usage errors: two lines, of which the first names the flag, and not the whole
/// A word that is no command is a usage error. It is named, with the commands that there are, in two lines.
/// flag that it takes leaves it to complain of the file, and any other is a usage error.
/// Runs antt with a cache directory that does not exist, so that the caller's own is not touched.
/// synopsis, what it does, and a line for each of its flags. FILE need not exist. (That its lines are short and keep step with the usage text:
/// table, and a step limit of 1 refuses the file.
/// The whole usage text; or the reason and one line of usage, which is what a command that was called wrongly, and a word that is no command, get.
/// usage text.
/// usage text.
/// Which command takes which flag. Each command is given one flag and a file that does not exist: a
fn a_command_has_a_help_of_its_own() {
fn a_flag_is_taken_before_file_and_after_it() {
fn a_flag_twice_or_unknown_is_a_usage_error() {
fn a_word_that_is_no_command_is_named() {
fn a_wrong_number_of_arguments_gets_a_reason() {
fn antt(args: &[&str]) -> Output {
fn church() -> String {
fn each_command_takes_its_own_flags_and_no_others() {
fn is_usage_error(o: &Output) -> bool {
fn the_version_is_one_line_and_the_help_has_an_address() {
mod common;
use std::process::{Command, Output};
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
