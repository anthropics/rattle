






















            ")".repeat(1000)
            "--no-cache",
            "--no-cache",
            "--no-cache",
            "--no-cache",
            "--process-memory",
            "--process-memory",
            "--process-memory",
            "--process-memory",
            "--process-memory",
            "--process-memory",
            "-j",
            "-j",
            "1",
            "1GiB",
            "1GiB",
            "256MiB",
            "256MiB",
            "256MiB",
            "4",
            "4GiB",
            "Block.antt",
            "Block.antt",
            "Block.antt",
            "check",
            "check",
            "check",
            "check",
            "report",
            "Small.antt",
            "Small.antt",
            "{args:?}: {err}"
            "{}nil{}",
            .args(args)
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("antt runs");
            .join(format!("antt-process-memory-{tag}-{}", std::process::id()));
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
            err.contains("antt: out of room: this process holds "),
            format!("(cons {x} ").repeat(1000),
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
         t : (A : Type 0) (a b : A) → Path A a b → Path (L A) {} {}\nt A a b e = cc\n",
         t : (A : Type 0) (T Q : A → Type 0) (b : B A T) (w : B A T → A) (f : A → A → A) (a : A) → Path A b.n a → Q a → let a0 : A = w b in {lets}Q a31\n\
         t A R T Q mk s a h e = rw e\n",
         t A T Q b w f a e h = rw e h\n"
        " ".repeat(head.len()),
        "--no-cache",
        "--no-cache",
        "--process-memory",
        "--process-memory",
        "-j",
        ".",
        "256MiB",
        "4",
        "768MiB",
        "A → ".repeat(30)
        "a;".repeat(300_000)
        "check",
        "check",
        "data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n\
        "Faces.antt",
        "record B (A : Type 0) (T : A → Type 0) : Type 0 where\n  n : A\n  t : T n\n\n\
        "t : (A R : Type 0) (T : {}Type 0) (Q : R → Type 0) (mk : ({xs} : A) → T{xs} → R) (s a : A) (h : ({ys} : A) → T{ys} s) → Path A s a → Q (mk{s} s (h{s}))\n\
        "{err}"
        "{head}a\n{}{}a",
        &[
        &[
        &[
        &[
        &[
        &["--process-memory", "4GiB", "fmt", "--stdout", "Small.antt"],
        &["check", "--no-cache", "Small.antt"][..],
        &["check", "--process-memory", "4", "Small.antt"],
        &["check", "--process-memory", "Small.antt"][..],
        &["check", "--process-memory=4GiB", "Small.antt"],
        &["fmt", "--process-memory", "128MiB", "Layout.antt"],
        (
        )
        )
        );
        .collect();
        .map(|i| format!("let a{i} : A = f a{0} a{0} in ", i - 1))
        ],
        ],
        ],
        ],
        ][..],
        abbrev up : {A : Type 0} → (ℕ → A) → ℕ → L A\nup g zero = nil\nup g (suc n) = cons (g n) (up g n)\n\n\
        assert!(
        assert!(err.contains("--process-memory"), "{args:?}: {err}");
        assert_eq!(code, Some(0), "{args:?}: {out}\n{err}");
        assert_eq!(code, Some(2), "{args:?}: {err}");
        assert_eq!(code, Some(3), "{args:?}: {out}\n{err}");
        assert_eq!(out, "", "{args:?}: nothing is reported");
        common::scratch_project(&dir);
        common::write(dir.0.join(format!("Block{k}.antt")), block(100_000, 300)).expect("a file");
        data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n\
        Dir(dir)
        err.contains("antt: out of room: this process holds "),
        format!(
        let (code, _, err) = dir.antt(args);
        let (code, out, err) = dir.antt(args);
        let (code, out, err) = dir.antt(args);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let out = Command::new(common::antt_program())
        list("a"),
        list("b")
        std::fs::create_dir_all(&dir).expect("a directory");
        t : (A : Type 0) (f : A → A) (g : ℕ → A) → ((x : A) → Path A (f x) x) → Path (L A) (up (λ k. f (g k)) 20000) (up g 20000)\n\
        t A f g e = simp e\n";
        text += &format!("  g{g} : Type 1\n  g{g} = Type 0\n");
        text += &format!("  let p{k} : (i{k} : 𝕀) → S [ i{k} = 0 ↦\n");
    );
    );
    );
    );
    );
    // (scoping: about 1.3 GB; the whole check several times that, over minutes)
    // (the formatter: 499 blocks round 300,000 statements on lines of their own give 300 MB of output)
    ] {
    ] {
    ] {
    ]);
    ];
    assert!(
    assert!((out + &err).contains("ran out of steps"));
    assert!(kept == layout, "the file is left as it was");
    assert_eq!(code, Some(0), "{out}\n{err}");
    assert_eq!(code, Some(0), "{out}\n{err}");
    assert_eq!(code, Some(0), "{out}\n{err}");
    assert_eq!(code, Some(1), "{out}\n{err}");
    assert_eq!(code, Some(1), "{out}\n{err}");
    assert_eq!(code, Some(3), "{out}\n{err}");
    assert_eq!(status, Some(0), "{out}{err}");
    common::lay_project(&dir.0, project);
    common::write(dir.0.join("Block.antt"), block(100_000, 500)).expect("a file");
    common::write(dir.0.join("Faces.antt"), faces(7_000)).expect("a file");
    common::write(dir.0.join("Layout.antt"), &layout).expect("a file");
    common::write(dir.0.join("Long.antt"), text).expect("a file");
    common::write(dir.0.join("Pairs.antt"), text).expect("a file");
    common::write(dir.0.join("Places.antt"), text).expect("a file");
    common::write(dir.0.join("Shared.antt"), text).expect("a file");
    common::write(dir.0.join("Small.antt"), block(10, 10)).expect("a file");
    common::write(dir.0.join("Ways.antt"), text).expect("a file");
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Dir {
    for args in [
    for args in [
    for args in [
    for g in 0..groups {
    for k in 0..4 {
    for k in 1..deep {
    let (code, out, err) = dir.antt(&[
    let (code, out, err) = dir.antt(&["check", "--process-memory", "1GiB", "Places.antt"]);
    let (code, out, err) = dir.antt(&["check", "--process-memory", "768MiB", "Long.antt"]);
    let (code, out, err) = dir.antt(&["check", "--process-memory", "768MiB", "Shared.antt"]);
    let (code, out, err) = dir.antt(&["check", "--process-memory", "768MiB", "Ways.antt"]);
    let (code, out, err) = dir.antt(&args);
    let (status, out, err) = dir.antt(&["check", "--process-memory", "640MiB", "Pairs.antt"]);
    let (xs, ys, s) = (names("x", 30), names("y", 29), " s".repeat(29));
    let args = [
    let dir = Dir::new("cc");
    let dir = Dir::new("over");
    let dir = Dir::new("pairs");
    let dir = Dir::new("rw");
    let dir = Dir::new("simp");
    let dir = Dir::new("together");
    let dir = Dir::new("under");
    let dir = Dir::new("ways");
    let head = "mod _ where ".repeat(499) + "x = do ";
    let kept = std::fs::read_to_string(dir.0.join("Layout.antt")).expect("the file");
    let layout = format!(
    let lets: String = (1..32)
    let list = |x: &str| {
    let mut text = "data S : Type 0 where\n  a : S\n\nf : Type 0\nf =\n".to_string();
    let mut text = format!("mod _ ({} : Type 0) where\n", names.join(" "));
    let names = |x: &str, n: usize| (1..=n).map(|i| format!(" {x}{i}")).collect::<String>();
    let names: Vec<String> = (0..params).map(|k| format!("a{k}")).collect();
    let project = r#"{"name": "scratch", "src": ".", "native-extensions": ["nat"]}"#;
    let text = "data N : Type 0 where
    let text = "from Prim.Native.Nat use ℕ, zero, suc\n\n\
    let text = format!(
    let text = format!(
    let text = format!(
    text
    text + "  a\n" + &"  ] = λ _. a in a\n".repeat(deep - 1) + "  ]\n"
    text += "  (i0 : 𝕀) → S [ i0 = 0 ↦\n";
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
  it : N
  it : N
  s : N → N
  z : N
";
#![cfg(target_os = "linux")]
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
//! `--process-memory SIZE` through the command line (crates/antt-meter): a text that makes the process
//! exit status 3, whichever part of antt holds the memory. No time is asserted, and nothing turns on
//! hold far more than SIZE, for far longer than the 10 ms between two looks, ends it with one line and
//! how soon the watching thread runs: each text needs several times SIZE, and would hold it for
//! seconds or minutes.
/// `deep` extension types, each in the face of the one before, well typed. No level keeps a copy of what the faces around it assume.
/// `simp` rewrites 20,000 places along a list within 1 GiB, which it does not if each place keeps its whole way.
/// A fresh directory, removed on drop.
/// A look-up holds a premise against each tail of a numeral: eight million pairs (s4 §4.11a, K5). At four words a pair they take more than this limit.
/// A thousand places along a list fit in 768 MiB, which they do not if each copies its way.
/// Fifty-nine occurrences can be joined in millions of ways, which `rw` does not list either.
/// One `mod _` block with `params` parameters round `groups` definitions:
/// The limit is on the run, with however many threads.
/// the scope checker alone holds some 27 bytes for each parameter of each group.
/// Thirty-one `let`s that double hold 2³¹ occurrences, which `rw` does not list.
abbrev want : (X : Type 0) ⦃c : X⦄ → X
fn a_congruence_along_a_long_list_fits() {
fn a_long_search_for_a_premise_has_room_for_its_pairs() {
fn a_process_that_holds_more_than_its_limit_ends_with_one_line_and_status_3() {
fn a_refused_motive_over_shared_parts_fits() {
fn block(params: usize, groups: usize) -> String {
fn faces(deep: usize) -> String {
fn many_places_along_a_list_fit() {
fn the_ways_to_join_many_occurrences_fit() {
fn threads_are_held_to_the_limit_together() {
fn under_its_limit_a_run_is_as_ever_and_a_size_that_cannot_be_read_is_a_usage_error() {
impl Dir {
impl Drop for Dir {
instance le : {n m : N} → Le n m
instance lt : {n m : N} ⦃q : Le (s n) m⦄ → Lt n m
le = record { it = z }
lt = record { it = z }
mod common;
record Le (n m : N) : Type 0 where
record Lt (n m : N) : Type 0 where
struct Dir(std::path::PathBuf);
t : Lt 4000 z
t = want _
use std::process::Command;
want X ⦃c⦄ = c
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
