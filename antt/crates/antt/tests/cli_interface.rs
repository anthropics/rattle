// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt interface`, and the commands that check a file over what it wrote.

mod common;

use serde_json::json;
use std::path::Path;
use std::process::Command;

fn antt(root: &Path, args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(common::antt_program())
        .args(args)
        .current_dir(root)
        .env("ANTT_CACHE_DIR", root.join("cache"))
        .output()
        .expect("run antt");
    let said = [out.stdout, out.stderr].concat();
    (out.status.code(), String::from_utf8_lossy(&said).into())
}

/// A folder that goes when this is dropped.
struct Room(std::path::PathBuf);

impl Room {
    fn new(test: &str) -> Room {
        let root = std::env::temp_dir().join(format!("antt-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        Room(root)
    }

    fn write(&self, file: &str, text: impl AsRef<[u8]>) {
        let at = self.0.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }

    #[track_caller]
    fn is(&self, args: &[&str], code: i32, words: &str) {
        let (ended, said) = antt(&self.0, args);
        assert!(
            ended == Some(code) && said.contains(words),
            "{args:?}: {said}"
        );
    }

    /// The library `name` in the folder `at`, over the interfaces of the folders `over`, each mounted at its first letter.
    fn library(&self, at: &str, name: &str, over: &[&str], text: &str) {
        let mounts = over
            .iter()
            .map(|it| format!(r#""{}": "../{it}.iantt""#, &it[..1]));
        let mounts = Vec::from_iter(mounts).join(", ");
        let project = format!(r#"{{"name": "{name}", "mounts": {{{mounts}}}}}"#);
        self.write(&format!("{at}/antt-project.json"), project);
        self.write(&format!("{at}/src/Lib.antt"), text);
    }

    fn step(&self, at: &str, name: &str, over: &[&str], text: &str) {
        self.library(at, name, over, text);
        self.is(&["interface", at, &format!("{at}.iantt")], 0, "");
    }

    /// `top` is accepted on trust, and fares so under the records of `steps`.
    #[track_caller]
    fn links(&self, steps: &[&str], code: i32, words: &str) {
        self.is(&["check", "--interfaces", "top"], 0, "not rechecked");
        let _ = std::fs::remove_dir_all(self.0.join("records"));
        for it in steps {
            let record = std::fs::read(self.0.join(format!("{it}.iantt.record")));
            self.write(&format!("records/{it}"), record.expect("written"));
        }
        self.is(&["check", "--recheck-links", "records", "top"], code, words);
    }
}

const UNIT: &str = "pub T : Type 0\nT = Unit {0}\n\npub mk : T\nunfolding T\nmk = tt\n";
const EMPTY: &str = "pub T : Type 0\nT = ⊥\n\npub out : T → ⊥\nunfolding T\nout x = x\n";

/// A file is copied over another in place, and has its old end yet. No linked check goes by what was judged over it.
#[test]
fn a_linked_check_goes_by_nothing_that_was_judged_on_trust() {
    let room = Room::new("half-copied");
    let state = |t: &str, g: &str| {
        room.library("t", "t", &[], "pub mod A\npub mod N\npub mod Z\n");
        let types = "abbrev pub E : Type 0\nE = ⊥\n\nabbrev pub U : Type 0\nU = Unit {0}\n";
        let n = format!("{types}\nunfoldable pub T : Type 0\nT = {t}\n");
        let uses = format!("from t.N use T, {t}\n\n");
        room.write("t/src/N.antt", n);
        let a = format!("{uses}pub f : T → {t}\nunfolding T\nf x = x\n");
        room.write("t/src/A.antt", a);
        let z = format!("{uses}pub g : {g}\nunfolding T\ng = tt\n");
        room.write("t/src/Z.antt", z);
        room.is(&["interface", "t", "t.iantt"], 0, "");
        std::fs::read(room.0.join("t.iantt")).expect("written")
    };
    let (other, whole) = (state("E", "Unit {0}"), state("U", "T"));
    let part_of_n = |it: &[u8]| {
        let head = it.windows(15).position(|it| it == b"--@ module t.N\n")?;
        it[..head].windows(4).rposition(|it| it == b"\x03t.N")
    };
    let copied = part_of_n(&whole).expect("it is there");
    assert_eq!(part_of_n(&other), Some(copied));
    let boom = "pub boom : ⊥\nboom = t.A.f t.Z.g\n";
    room.library("top", "top", &["t"], boom);
    let torn = [&other[..copied], &whole[copied..]].concat();
    room.write("t.iantt", torn);
    room.is(&["check", "--interfaces", "top"], 0, "");
    room.write("t.iantt", whole);
    let record = std::fs::read(room.0.join("t.iantt.record"));
    room.write("records/t", record.expect("written"));
    room.is(&["check", "--recheck-links", "records", "top"], 1, "");
}

#[test]
fn no_interface_is_written_over_a_source() {
    let room = Room::new("over-a-source");
    room.library("a", "a", &[], UNIT);
    for file in ["a/src/Lib.antt", "a/antt-project.json"] {
        room.is(
            &["interface", "a", file],
            2,
            "no interface is written over it",
        );
    }
    room.is(&["check", "a"], 0, "");
    room.write("a/src/Lib.antt", "pub mod Prim\n");
    room.is(
        &["interface", "a", "a.iantt"],
        1,
        "no interface was written",
    );
}

/// `d.T` is a path into `d` if the text may name that library, also while its root file cannot be had. Else it is the opened field's.
#[test]
fn no_field_is_read_for_a_library_whose_root_cannot_be_had() {
    let room = Room::new("no-root");
    let records = "record In : Type 1 where\n  T : Type 0\n\nrecord Out : Type 1 where\n  d : In\n  no : d.T → ⊥\n\n";
    let star = "record X : Type 1 where\n  p : Out\n  open p use *\n  v : d.T\n\nout : X → ⊥\nout x = x.p.no x.v\n";
    let stop = "`d.T`: module `d`";
    room.library("d", "d", &[], UNIT);
    room.library("q", "q", &[], &format!("{records}{star}"));
    room.is(&["check", "q/src"], 0, "");
    let project = r#"{"name": "q", "mounts": {"d": "../d"}}"#;
    room.write("q/antt-project.json", project);
    room.is(&["check", "q/src"], 1, "TypeMismatch");
    room.write("top/src/Lib.antt", "use q\n");
    let project = r#"{"name": "top", "mounts": {"q": "../q"}}"#;
    room.write("top/antt-project.json", project);
    let root = room.0.join("d/src/Lib.antt");
    let stops = || {
        room.is(&["check", "q/src"], 1, stop);
        room.is(&["check", "--no-cache", "q/src/Lib.antt"], 1, "`(d).T`");
        room.is(&["interface", "q", "q.iantt"], 1, "no interface");
        for asks in [
            &["type"][..],
            &["nf"],
            &["print"],
            &["print", "--standalone"],
        ] {
            for of in [["q/src/Lib.antt", "out"], ["top/src/Lib.antt", "q.out"]] {
                assert_ne!(antt(&room.0, &[asks, &of].concat()).0, Some(0));
            }
        }
    };
    room.write("d/src/Lib.antt", b"-- caf\xe9\n");
    stops();
    std::fs::remove_file(&root).expect("removed");
    stops();
    std::os::unix::fs::symlink("nowhere", &root).expect("linked");
    stops();
    std::fs::remove_dir_all(room.0.join("d/src")).expect("removed");
    stops();
    room.write(
        "q/src/Lib.antt",
        format!("{records}{star}\nbad : ⊥\nbad = tt\n"),
    );
    stops();
    // (a nearer name hides the library, which is then not asked for)
    let local = "U : In → Type 0\nU d = d.T\n";
    room.write("q/src/Lib.antt", format!("{records}{local}"));
    room.is(&["check", "q/src"], 0, "");
    let probe = "record X : Type 1 where\n  p : Out\n  open p use *\n  v : {! d.T !}\n";
    room.write("q/src/Lib.antt", format!("{records}{probe}"));
    assert!(!antt(&room.0, &["check", "q/src"]).1.contains(stop));
    room.write("q/src/Lib.antt", format!("{records}{star}"));
    room.write("d/src/Lib.antt", UNIT);
    room.is(&["check", "q/src"], 1, "TypeMismatch");
    // (a limit cuts short the reading that finds the paths, so that `d` is not fetched)
    let [from, to] = ["(", ")"].map(|it| it.repeat(600_000));
    let deep = format!("{records}{star}\nZ : Type 1\nZ = {from}Type 0{to}\n");
    // (or an error that stops the file does)
    let stopped = format!("{records}{star}\naxiom zz : In\nunfolding out\n");
    let plain = "pub out : Type 1\nout = Type 0\n\naxiom zz : ⊥\nunfolding out\n";
    for text in [deep, stopped, plain.into()] {
        room.write("q/src/Lib.antt", text);
        for [file, name] in [["q/src/Lib.antt", "out"], ["top/src/Lib.antt", "q.out"]] {
            assert_ne!(antt(&room.0, &["type", file, name]).0, Some(0));
        }
        assert!(!antt(&room.0, &["check", "q/src"]).1.contains("(d).T"));
    }
    room.is(&["type", "q/src/Lib.antt", "out"], 1, "no answer for `out`");
}

/// ⊥ follows from steps over two libraries of one name, or from two steps that lean on each other. The link refuses both, and passes one build.
#[test]
fn the_link_refuses_what_is_not_one_build() {
    let room = Room::new("link");
    room.step("q1", "q", &[], UNIT);
    room.step("q2", "q", &[], EMPTY);
    room.step("a", "a", &["q1"], "pub mk : q.T\nmk = q.mk\n");
    room.step("b", "b", &["q2"], "pub out : q.T → ⊥\nout = q.out\n");
    room.library(
        "top",
        "top",
        &["a"],
        "y : Unit {0}\ny = let x = a.mk in tt\n",
    );
    room.is(&["check", "top"], 2, "is an interface");
    room.links(&["q1", "a"], 0, "of one build");
    room.is(&["check", "--interfaces", "a"], 0, "--no-cache is refused");
    room.is(
        &["report", "--recheck-links", "records", "top"],
        0,
        "\"linked\": true",
    );
    room.library("top", "top", &["a", "b"], "boom : ⊥\nboom = b.out a.mk\n");
    room.links(&["q1", "q2", "a", "b"], 2, "two records for q");
    room.links(
        &["q2", "a", "b"],
        2,
        "a read an interface that no step wrote",
    );
    room.links(&["q2", "b"], 2, "no step wrote");
    room.step("c", "c", &["q2", "a"], "pub mk : q.T\nmk = a.mk\n");
    room.step("a", "a", &["q2", "c"], "pub mk : q.T\nmk = c.mk\n");
    room.links(&["q2", "a", "b", "c"], 2, "lies below itself");
}

/// A named block becomes a module with a step of its own, and a step above is not run again. Both states name one sealed body.
#[test]
fn a_block_that_became_a_module_is_not_one_build() {
    let room = Room::new("block-to-module");
    room.step("r", "r", &[], "unfoldable pub g : Unit {0}\ng = tt\n");
    let block = "from r use g\n\npub mod X where\n  abbrev pub T : Type 0\n  unfolding g\n  T = Unit {0}\n\n  pub mk : T\n  unfolding g\n  mk = tt\n";
    room.step("q1", "q", &["r"], block);
    room.step("a", "a", &["q1", "r"], "pub mk : q.X.T\nmk = q.X.mk\n");
    let file = "from r use g\n\nabbrev pub T : Type 0\nunfolding g\nT = ⊥\n\npub out : T → ⊥\nunfolding g\nout x = x\n";
    room.library(
        "q2",
        "q",
        &["r"],
        "pub mod X\n\nkeep : Type 0\nkeep = X.T\n",
    );
    room.write("q2/src/X/Lib.antt", file);
    room.is(&["interface", "q2/src/X", "X.iantt"], 0, "");
    std::fs::remove_dir_all(room.0.join("q2/src/X")).expect("a folder");
    std::fs::copy(room.0.join("X.iantt"), room.0.join("q2/src/X.iantt")).expect("written");
    room.library("top", "top", &[], "boom : ⊥\nboom = q.X.out a.mk\n");
    let mounts = r#"{"a": "../a.iantt", "q": "../q2", "r": "../r.iantt"}"#;
    let project = format!(r#"{{"name": "top", "mounts": {mounts}}}"#);
    room.write("top/antt-project.json", project);
    room.is(&["check", "--interfaces", "top"], 1, "one state");
    for it in ["r", "q1", "a", "X"] {
        let record = std::fs::read(room.0.join(format!("{it}.iantt.record")));
        room.write(&format!("records/{it}"), record.expect("written"));
    }
    let linked = ["check", "--recheck-links", "records", "top"];
    room.is(&linked, 2, "two steps checked q.X");
}

/// A module becomes a record, and an older interface names the module: as a part, or as a file that was left lying.
#[test]
fn a_name_has_one_owner_in_a_check() {
    [false, true].into_iter().for_each(module_to_record);
}

fn module_to_record(left_lying: bool) {
    let room = Room::new(&format!("module-to-record-{left_lying}"));
    let s = "abbrev pub S : Type 0\nS = q.X.T (record { T = ⊥ })\n";
    let x = "abbrev pub T : record { T : Type 0 } → Type 0\nT r = Unit {0}\n";
    room.library("q1", "q", &[], "pub mod U\npub mod X\n");
    room.write("q1/src/X.antt", x);
    room.write("q1/src/U/Lib.antt", format!("{s}\npub mk : S\nmk = tt\n"));
    let record = "pub mod U\n\npub record X : Type 1 where\n  pub T : Type 0\n";
    room.library("q2", "q", &[], record);
    room.write("q2/src/U/Lib.antt", s);
    room.is(&["interface", "q1/src/U", "U1.iantt"], 0, "");
    room.is(&["interface", "q2/src/U", "U2.iantt"], 0, "");
    room.library("q", "q", &[], record);
    if left_lying {
        room.write("q/src/X.antt", x);
    }
    room.library("top", "top", &[], "mod M\n");
    let project = r#"{"name": "top", "mounts": {"q": "../q"}}"#;
    room.write("top/antt-project.json", project);
    let m = "pub v : q.U.S → ⊥\nv x = x\n\nw : Type 1\nw = q.X\n";
    room.write("top/src/M.antt", m);
    let lies = |it: &str| std::fs::copy(room.0.join(it), room.0.join("q/src/U.iantt"));
    lies("U2.iantt").expect("written");
    let check = ["check", "--interfaces", "top/src"];
    room.is(&check, 0, "");
    lies("U1.iantt").expect("written");
    room.write("top/src/Lib.antt", "mod M\n\nboom : ⊥\nboom = M.v q.U.mk\n");
    room.is(&check, 1, "`q` has no child module `X`");
}

/// An older interface carries the axiom of a block that has become a child module. Nothing leads to the child.
#[test]
fn a_part_has_no_items_under_its_child() {
    let room = Room::new("block-under-child");
    let allowed = |args: &[&'static str]| [args, &["--allow-axioms", "q.X.ax"]].concat();
    room.library("q1", "q", &[], "pub mod X where\n  axiom pub ax : ⊥\n");
    room.library("r", "r", &[], "pub bad : ⊥\nbad = q.X.ax\n");
    let project = r#"{"name": "r", "mounts": {"q": "../q1"}}"#;
    room.write("r/antt-project.json", project);
    room.is(&allowed(&["interface", "r", "r.iantt"]), 0, "");
    room.library("q", "q", &[], "pub mod X\n");
    room.write("q/src/X.antt", "axiom pub ax : Unit {0}\n");
    room.is(&allowed(&["interface", "q", "q.iantt"]), 0, "");
    room.library("top", "top", &["q", "r"], "boom : ⊥\nboom = r.bad\n");
    let check = allowed(&["check", "--interfaces", "top"]);
    room.is(&check, 1, "as a block or type in it");
}

/// `r` is made over the folder `q1`, and `m` has an axiom about a definition that `r` keeps abstract.
#[test]
fn an_axiom_rests_on_one_state_of_the_texts() {
    let room = Room::new("axiom-texts");
    let steps = |these: &[&str]| {
        for it in these {
            let file = format!("{it}.iantt");
            room.is(&["interface", "--allow-axioms", "m.ax", it, &file], 0, "");
            let record = std::fs::read(room.0.join(file + ".record"));
            room.write(&format!("records/{it}"), record.expect("written"));
        }
    };
    let links = |code, words| {
        let flags = ["--allow-axioms", "m.ax", "--recheck-links", "records"];
        room.is(&[&["check", "top"], &flags[..]].concat(), code, words);
    };
    let u = |is: &str| format!("abbrev pub U : Type 0\nU = {is}\n");
    room.library("q1", "q", &[], &u("⊥"));
    let r = "pub T : Type 0\nT = q.U\n\npub out : T → ⊥\nunfolding T\nout x = x\n";
    room.library("r", "r", &[], r);
    let project = r#"{"name": "r", "mounts": {"q": "../q1"}}"#;
    room.write("r/antt-project.json", project);
    room.library("m", "m", &["r"], "axiom pub ax : r.T\n");
    room.library("top", "top", &["m", "r"], "boom : ⊥\nboom = r.out m.ax\n");
    steps(&["r", "m"]);
    links(2, "a text of q that nothing here can confirm");
    room.library("q", "q", &[], &u("⊥"));
    steps(&["q"]);
    links(0, "of one build");
    room.library("q", "q", &[], &u("Unit {0}"));
    steps(&["q"]);
    links(2, "r and q did not read the same text");
    let project =
        r#"{"name": "top", "mounts": {"m": "../m.iantt", "r": "../r.iantt", "q": "../q"}}"#;
    room.write("top/antt-project.json", project);
    links(2, "r and this check did not read the same text");
}

/// The folder `K` has given way to its interface, and the text of `V`, which it read, is then another that can't be read.
#[test]
fn no_record_stands_for_a_text_that_is_there_and_cannot_be_read() {
    let room = Room::new("axiom-unread");
    room.library("q", "q", &[], "pub mod A\npub mod K\npub mod V\n");
    room.write("q/src/A.antt", "abbrev pub T : Type 0\nT = ⊥\n");
    room.write("q/src/V.antt", "pub use q.A.{T}\n");
    room.write("q/src/K/Lib.antt", "use q.V.{T}\n\naxiom pub ax : T\n");
    let allowed = |args: &[&'static str]| [args, &["--allow-axioms", "q.K.ax"]].concat();
    for (it, file) in [("q/src/K", "q/src/K.iantt"), ("q", "q.iantt")] {
        room.is(&allowed(&["interface", it, file]), 0, "");
        let record = std::fs::read(room.0.join(format!("{file}.record")));
        room.write(&format!("records/{}", it.len()), record.expect("written"));
        let _ = std::fs::remove_dir_all(room.0.join("q/src/K"));
    }
    room.library("top", "top", &[], "boom : ⊥\nboom = q.K.ax\n");
    let project = r#"{"name": "top", "mounts": {"q": "../q"}}"#;
    room.write("top/antt-project.json", project);
    let check = allowed(&["check", "--recheck-links", "records", "top/src"]);
    room.is(&check, 0, "of one build");
    room.write(
        "q/src/V.antt",
        b"abbrev pub T : Type 0\nT = Unit {0}\n-- \xff\n",
    );
    room.is(&check, 2, "did not read the same text");
    std::fs::remove_file(room.0.join("q/src/V.antt")).expect("a file");
    room.is(&check, 0, "of one build");
    room.write("q/src/V.antt/x", "");
    room.is(&check, 2, "did not read the same text");
}

#[test]
fn an_axiom_links_over_nested_steps_whose_folders_are_gone() {
    let room = Room::new("axiom-folders");
    room.library("q", "q", &[], "pub mod K\n\naxiom pub ax : q.K.U.T\n");
    room.write("q/src/K/Lib.antt", "pub mod U\n\npub k : U.T\nk = U.mk\n");
    room.write("q/src/K/U/Lib.antt", UNIT);
    for it in ["q/src/K/U", "q/src/K", "q"] {
