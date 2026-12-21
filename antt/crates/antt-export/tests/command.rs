// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The command itself, started as a program (`docs/export-format.md`, section 7): what it writes, what
//! it leaves alone, and its exit statuses.

mod common;
#[path = "../../antt/tests/common/tree.rs"]
mod tree;

use antt_elab::session::BUILT_IN_AXIOMS;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The program under test. Its path is made whole, since Bazel gives it from the folder in which it starts the test.
fn export_program() -> std::path::PathBuf {
    std::path::absolute(env!("CARGO_BIN_EXE_antt-export")).expect("the program's path")
}

const GOOD: &str = "a : Type 1\na = Type 0\n";
const REFUSED: &str = "a : Type 0\na = Type 0\n";

/// A fresh directory for one test, with a file `good`, a file `refused` and a file `third`.
fn directory(test: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("antt-export-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a temporary directory");
    for (name, text) in [
        ("good", GOOD),
        ("refused", REFUSED),
        ("third", "not to be touched"),
    ] {
        std::fs::write(dir.join(name), text).expect("writable");
    }
    dir
}

/// Run the command in `dir`; its exit status and what it said on the error stream.
fn run(dir: &Path, args: &[&str]) -> (i32, String) {
    let out = (Command::new(export_program()).current_dir(dir).args(args))
        .output()
        .expect("the command starts");
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    (out.status.code().expect("it was not killed"), said)
}

/// The files that were there before are as they were.
fn untouched(dir: &Path, what: &str) {
    for (name, text) in [
        ("good", GOOD),
        ("refused", REFUSED),
        ("third", "not to be touched"),
    ] {
        let now = std::fs::read_to_string(dir.join(name)).expect("still there");
        assert_eq!(now, text, "{what}: {name} was written over");
    }
}

/// `out` is a plain file of its own that a reader takes, and nothing is left beside it.
fn written(dir: &Path, what: &str) {
    let out = dir.join("out");
    let meta = std::fs::symlink_metadata(&out).unwrap_or_else(|e| panic!("{what}: out: {e}"));
    assert!(meta.file_type().is_file(), "{what}: out is no plain file");
    let bytes = std::fs::read(&out).expect("readable");
    let (build, made_by) = common::reader::header(&bytes);
    let read = common::reader::read(&bytes, &build, &made_by);
    assert!(
        read.clean && read.names.last().is_some_and(|n| n == "a"),
        "{what}"
    );
    assert!(
        build.starts_with("src-") && !build.contains(".bid-"),
        "{what}: {build}"
    );
    assert!(
        made_by.contains("files: good; no cache;"),
        "{what}: {made_by}"
    );
    assert!(
        std::fs::symlink_metadata(dir.join("out.partial")).is_err(),
        "{what}: out.partial is left"
    );
}

/// THE COMMAND REPLACES NOTHING BUT ITS OWN OUTPUT. Whatever stands at OUT or at OUT.partial and is no
/// regular file that begins as an export does is refused, before anything is read, and stays as it
/// was: a file that is read, however it is spelled; any other file, an empty one too, and one that
/// begins as an export does for a while; a symbolic link, wherever it leads, be it to an export; a
/// hard link to an input; a directory; a socket.
///
/// This fails if the command writes to, removes or replaces something of the user's.
#[test]
fn nothing_is_replaced_that_the_command_did_not_write() {
    use std::os::unix::fs::symlink;
    let dir = directory("in-the-way");
    type Make = fn(&Path, &Path) -> std::io::Result<()>;
    let (soft, hard): (Make, Make) = (
        |to, at| symlink(to, at),
        |to, at| std::fs::hard_link(to, at),
    );
    let folder: Make = |_, at| std::fs::create_dir(at);
    let empty: Make = |_, at| std::fs::write(at, "");
    // (an export's first 8 bytes and other words; its first 25 bytes, one short of what is looked at)
    let alike: Make =
        |_, at| std::fs::write(at, b"\x13\0\0\0\0\0\0\0other words, and more of them");
    let short: Make = |_, at| std::fs::write(at, b"\x13\0\0\0\0\0\0\0antt stored items");
    let socket: Make = |_, at| std::os::unix::net::UnixListener::bind(at).map(|_| ());
    let (status, said) = run(&dir, &["-o", "older", "good"]);
    assert_eq!(status, 0, "{said}");
    let older = std::fs::read(dir.join("older")).expect("written");
    for (what, make, to, at) in [
        ("a symbolic link to the input", soft, "good", "out.partial"),
        ("a hard link to the input", hard, "good", "out.partial"),
        (
            "a symbolic link to a third file",
            soft,
            "third",
            "out.partial",
        ),
        ("a link to nothing", soft, "nothing", "out.partial"),
        ("a directory", folder, "", "out.partial"),
        ("a symbolic link to the input", soft, "good", "out"),
        ("a hard link to the input", hard, "good", "out"),
        ("a symbolic link to a third file", soft, "third", "out"),
        ("a link to nothing", soft, "nothing", "out"),
        ("a directory", folder, "", "out"),
        ("a symbolic link to an export", soft, "older", "out.partial"),
        ("a symbolic link to an export", soft, "older", "out"),
        ("an empty file", empty, "", "out.partial"),
        ("an empty file", empty, "", "out"),
        (
            "a file that begins as an export for 8 bytes",
            alike,
            "",
            "out.partial",
        ),
        (
            "a file that begins as an export for 8 bytes",
            alike,
            "",
            "out",
        ),
        ("an export cut short at 25 bytes", short, "", "out.partial"),
        ("an export cut short at 25 bytes", short, "", "out"),
        ("a socket", socket, "", "out.partial"),
        ("a socket", socket, "", "out"),
    ] {
        let what = format!("{at}, {what}");
        make(&dir.join(to), &dir.join(at)).expect("made");
        let before = std::fs::symlink_metadata(dir.join(at))
            .expect("there")
            .file_type();
        let (status, said) = run(&dir, &["-o", "out", "good"]);
        assert_eq!(status, 2, "{what}: {said}");
        assert!(
            said.contains(&format!("{at} is there already")),
            "{what}: {said}"
        );
        let explained = said.contains("(the export is written there, then moved onto out)");
        assert_eq!(explained, at == "out.partial", "{what}: {said}");
        untouched(&dir, &what);
        assert!(
            std::fs::read(dir.join("older")).expect("there") == older,
            "{what}: the export"
        );
        let after = std::fs::symlink_metadata(dir.join(at))
            .expect("still there")
            .file_type();
        assert_eq!(before, after, "{what}: it was replaced");
        assert!(
            !dir.join("nothing").exists(),
            "{what}: the link's target was made"
        );
        match after.is_dir() {
            true => std::fs::remove_dir(dir.join(at)).expect("removable"),
            false => std::fs::remove_file(dir.join(at)).expect("removable"),
        }
        let other = if at == "out" { "out.partial" } else { "out" };
        assert!(
            std::fs::symlink_metadata(dir.join(other)).is_err(),
            "{what}: {other} was made"
        );
    }
    // a file that is read, as OUT and as OUT.partial, by several spellings; and any other file
    std::fs::write(dir.join("in.partial"), GOOD).expect("writable");
    std::fs::create_dir(dir.join("sub")).expect("a directory");
    symlink(&dir, dir.join("here")).expect("a link to the directory");
    let absolute = dir.join("good");
    for args in [
        ["-o", "good", "good"],
        ["-o", "./good", "good"],
        ["-o", "good", "./good"],
        ["-o", absolute.to_str().expect("UTF-8"), "good"],
        ["-o", "sub/../good", "good"],
        ["-o", "here/good", "good"],
        ["-o", "in", "in.partial"],
        ["-o", "third", "good"],
        // (the look comes before anything is read: the input would be refused, or is not there)
        ["-o", "third", "refused"],
        ["-o", "third", "missing"],
    ] {
        let (status, said) = run(&dir, &args);
        assert_eq!(status, 2, "{args:?}: {said}");
        assert!(said.contains("is there already"), "{args:?}: {said}");
        untouched(&dir, &format!("{args:?}"));
        assert_eq!(
            std::fs::read_to_string(dir.join("in.partial")).expect("there"),
            GOOD
        );
        assert!(!dir.join("in").exists(), "{args:?}");
    }
    std::fs::remove_dir_all(dir).expect("removable");
}

/// What the command did write it replaces: an older OUT; an OUT.partial that an interrupted run left,
/// cut short after its first 26 bytes or later.
///
/// This fails if a second run into the same OUT is refused.
#[test]
fn its_own_output_is_replaced() {
    let dir = directory("its-own");
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    assert_eq!(status, 0, "{said}");
    written(&dir, "the first run");
    let whole = std::fs::read(dir.join("out")).expect("written");
    for left in [&whole[..26], &whole[..40], &whole[..]] {
        std::fs::write(dir.join("out.partial"), left).expect("writable");
        let (status, said) = run(&dir, &["-o", "out", "good"]);
        assert_eq!(status, 0, "{} bytes were left: {said}", left.len());
        written(&dir, "a later run");
        assert!(std::fs::read(dir.join("out")).expect("written") == whole);
    }
    untouched(&dir, "its own");
    std::fs::remove_dir_all(dir).expect("removable");
}

/// A refused file: status 1, nothing written, and an OUT that was there before stays as it was. A command
/// that is called incorrectly: status 2, and the message says what. (Status 3: the next test, and the last.)
#[test]
fn the_exit_statuses_are_as_the_page_says() {
    let dir = directory("statuses");
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    assert_eq!(status, 0, "{said}");
    let older = std::fs::read(dir.join("out")).expect("written");
    let (status, said) = run(&dir, &["-o", "out", "good", "refused"]);
    assert_eq!(status, 1, "{said}");
    assert!(
        said.contains("out is not written: refused: refused:"),
        "{said}"
    );
    for (args, word) in [
        (&["good"][..], "no -o OUT"),
        (&["-o", "out"][..], "nothing to check"),
        (&["-o", "out", "missing"][..], "missing"),
        (&["-o", "-x", "good"][..], "looks like a flag"),
        (
            &["-o", "antt-project.json", "good"][..],
            "a project file's name",
        ),
        (
            &["-o", "out", "--step-limit", "x", "good"][..],
            "whole number",
        ),
    ] {
        let (status, said) = run(&dir, args);
        assert_eq!(status, 2, "{args:?}: {said}");
        assert!(said.contains(word), "{args:?}: {said}");
    }
    assert!(
        std::fs::read(dir.join("out")).expect("there") == older,
        "the older OUT"
    );
    assert!(!dir.join("out.partial").exists());
    untouched(&dir, "statuses");
    std::fs::remove_dir_all(dir).expect("removable");
}

/// Files that fill the session's arena of terms: nothing is written, an OUT that was there stays, the
/// status is 3, and the kernel's words are said, with no panic line. (Under a small limit on the
/// address space the arena is small, so that a small text fills it.)
///
/// This fails if the command stops sizing its arena as the `antt` command does, or stops catching what
/// the kernel raises when the arena is full.
#[test]
fn a_full_arena_is_said_in_words() {
    let dir = directory("arena");
    let text: String = (0..100_000)
        .map(|k| format!("d{k} : (x{k} : Type 0) → Type 1\nd{k} = λ x{k}. Type 0\n"))
        .collect();
    std::fs::write(dir.join("many"), text).expect("writable");
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    assert_eq!(status, 0, "{said}");
    let older = std::fs::read(dir.join("out")).expect("written");
    let out = (Command::new("sh").current_dir(&dir))
        .args(["-c", "ulimit -v 3000000; exec \"$0\" -o out many"])
        .arg(export_program())
        .output()
        .expect("a shell");
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(3), "{said}");
    assert!(
        said.contains("nothing is written") && said.contains("arena is full"),
        "{said}"
    );
    assert!(!said.contains("panicked"), "{said}");
    assert!(
        std::fs::read(dir.join("out")).expect("there") == older,
        "the older OUT"
    );
    assert!(!dir.join("out.partial").exists());
    std::fs::remove_dir_all(dir).expect("removable");
}

/// Under an address-space limit with no room for the working thread's 1 GiB stack, the command says so and ends with
/// status 3, and an older OUT stays. (The input is named otherwise under the limit, so that a new OUT would have other bytes.)
#[test]
fn no_room_for_the_working_thread_is_said_in_words() {
    let dir = directory("stack");
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    assert_eq!(status, 0, "{said}");
    let older = std::fs::read(dir.join("out")).expect("written");
    let out = (Command::new("sh").current_dir(&dir))
        .args(["-c", "ulimit -v 1000000; exec \"$0\" -o out ./good"])
        .arg(export_program())
        .output()
        .expect("a shell");
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(3), "{said}");
    assert!(
        said.contains("nothing is written: raise the address-space limit")
            && said.contains("cannot be started"),
        "{said}"
    );
    assert!(!said.contains("panicked"), "{said}");
    assert!(
        std::fs::read(dir.join("out")).expect("there") == older,
        "the older OUT"
    );
    assert!(!dir.join("out.partial").exists());
    std::fs::remove_dir_all(dir).expect("removable");
}

/// A project in `dir/p`. Its libraries: `holed` (a definition whose body is a hole), `one` (two modules,
/// the second importing the first), `base` (a module with a good declaration and a holed one), `app`
/// (which depends on `base` and uses the good one), `empty` (no module), `odd` (a module, and a file
/// that is none), `onlyodd` (such a file alone), `many` (eleven holed modules), `linked` (its module is
/// a link that leads out of the project), `far` (in another tree, under a project file of its own),
/// `uses-far` (which depends on it) and `given` (an axiom, and a definition over it).
fn project(dir: &Path) {
    for (file, text) in [
        (
            "p/antt-project.json",
            r#"{"name": "all", "src": "all", "mounts": {"holed": "holed", "one": "src", "base": "base", "app": "app", "empty": "empty", "odd": "odd", "onlyodd": "onlyodd", "many": "many", "linked": "linked", "far": "../far", "uses-far": "uses-far", "given": "given"}, "axioms": ["given.G.given"]}"#,
        ),
        ("p/all/Lib.antt", ""),
        (
            "p/holed/antt-project.json",
            r#"{"name": "holed", "src": "."}"#,
        ),
        ("p/src/antt-project.json", r#"{"name": "one", "src": "."}"#),
        (
            "p/base/antt-project.json",
            r#"{"name": "base", "src": "."}"#,
        ),
        (
            "p/app/antt-project.json",
            r#"{"name": "app", "src": ".", "mounts": {"base": "../base"}}"#,
        ),
        (
            "p/empty/antt-project.json",
            r#"{"name": "empty", "src": "."}"#,
        ),
        ("p/odd/antt-project.json", r#"{"name": "odd", "src": "."}"#),
        (
            "p/onlyodd/antt-project.json",
            r#"{"name": "onlyodd", "src": "."}"#,
        ),
        (
            "p/many/antt-project.json",
            r#"{"name": "many", "src": "."}"#,
        ),
        (
            "p/linked/antt-project.json",
            r#"{"name": "linked", "src": "."}"#,
        ),
        (
            "p/uses-far/antt-project.json",
            r#"{"name": "uses-far", "src": ".", "mounts": {"far": "../../far"}}"#,
        ),
        (
            "p/given/antt-project.json",
            r#"{"name": "given", "src": ".", "axioms": ["given.G.given"]}"#,
        ),
        // (an axiom, and a definition over it)
        (
            "p/given/G.antt",
            "axiom pub given : Type 1\n\npub over : Type 1\nover = given\n",
        ),
        // (a good module, and a file whose name no import could write)
        ("p/odd/Good.antt", "good : Type 1\ngood = Type 0\n"),
        ("p/odd/a.b.antt", "good : Type 1\ngood = Type 0\n"),
        ("p/onlyodd/a.b.antt", "good : Type 1\ngood = Type 0\n"),
        // (a library in another tree, which a project file of its own governs)
        ("far/antt-project.json", r#"{ "name": "far" }"#),
        ("far/src/F.antt", "pub good : Type 1\ngood = Type 0\n"),
        (
            "p/uses-far/W.antt",
            "from far.F use good\n\nabbrev pub mine : Type 1\nmine = good\n",
        ),
        // (what the one module of `linked` leads to)
        ("outside/Real.antt", "good : Type 1\ngood = Type 0\n"),
        ("p/holed/Later.antt", "later : Type 1\nlater = ?\n"),
        (
