







                    assert!(both, "{r:?}: {with}");
                    let both = with.contains("Mismatch") && with.contains("`Bare`");
                 pub data Of (n : N) : Type 0 where\n\npub record Bare : Type 0 where\n  pub r : R\n  pub open r use *\n  pub bare : Of x\n  pub dotted : Of s.x\n";
                ("src/B.antt", None) => {
                ("src/B.antt", Some(_)) => assert!(with.is_empty(), "{r:?}: {with}"),
                ("src/C.antt", Some(goal)) => assert_eq!(with.trim(), goal, "{r:?}"),
                _ => {}
                }
            "pub s : S\n  pub open s use x\n  pub t : T",
            "src",
            "src/A.antt",
            "src/B.antt",
            "src/C.antt",
            "src/C.antt",
            assert_eq!(with, without, "{r:?} {file}");
            let (with, without) = (said(&dir, file, true), said(&dir, file, false));
            match (file, goal) {
            Some("⊢ At c.x"),
            }
         pub record T : Type 0 where\n  pub x : M\n\npub record R : Type 0 where\n  {r}\n"
        "pub data N : Type 0 where\n  z : N\n\npub data M : Type 0 where\n  y : M\n\npub record S : Type 0 where\n  pub x : N\n\n\
        (
        ("pub s : S\n  open s use *\n  pub t : T", None),
        ("pub s : S\n  pub t : T", None),
        ("pub t : T\n  pub open t use *\n  pub s : S", None),
        (s, Some("⊢ At c.x")),
        (s, Some("⊢ At c.x")),
        ),
        // (`A` first, so that the others take it from the cache)
        ] {
        antt.arg("--no-cache");
        for file in [
        write("src/A.antt", &a(r));
        }
    )
    // (`s.x` might have been a path, and its module has a cached file all the same)
    ] {
    _ = std::fs::remove_dir_all(&dir);
    all.lines().filter(kept).collect::<Vec<_>>().join("\n")
    antt.args(["check", "--allow-holes"]);
    antt.env("ANTT_CACHE_DIR", dir.join("cache"));
    assert!(!all.contains("panicked"), "{all}");
    assert!(b.is_some_and(|b| b.contains("unchanged")), "{all}");
    for (r, goal) in [
    format!(
    if !with_the_cache {
    let all = all_that_is_said(&dir, "src", true);
    let all = all_that_is_said(dir, file, with_the_cache);
    let b = all.lines().find(|l| l.starts_with("src/B.antt"));
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("opened-field-cache");
    let kept = |l: &&str| l.contains('⊢') || l.contains("Mismatch") || l.contains("Scope");
    let mut antt = Command::new(common::antt_program());
    let out = antt.arg(file).current_dir(dir).output().expect("it runs");
    let s = "pub s : S\n  pub open s use *\n  pub t : T";
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("written");
    std::fs::create_dir_all(dir.join("src")).expect("a folder");
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    write("antt-project.json", r#"{"name":"p"}"#);
    write("src/B.antt", B);
    write("src/C.antt", C);
    write("src/Lib.antt", "pub mod A\npub mod B\npub mod C\n");
    }
    }
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A record's `open` line and the cache: it comes back with a module's cached file, and whoever looked through a parent is looked at again
//! when it comes, moves, turns private or goes. One cache goes through a row of such edits, and after each what is said with the cache is held to what is said without.
/// The goals and the refusals.
/// The module `A`: `R` has two fields, each of a record with a field `x`, and `r` is its body.
const B: &str = "from p.A use N, R\n\npub record Q : Type 0 where\n  pub r : R\n  pub open r use *\n\npub near : R → N\nnear c = c.x\n\n\
const C: &str = "from p.A use N\nfrom p.B use Q\n\ndata At (n : N) : Type 0 where\n\nfar : Q → N\nfar c = c.x\n\nshown : (c : Q) → At c.r.s.x\nshown c = ?\n";
fn a(r: &str) -> String {
fn a_parent_comes_moves_and_goes_under_one_cache() {
fn all_that_is_said(dir: &Path, file: &str, with_the_cache: bool) -> String {
fn said(dir: &Path, file: &str, with_the_cache: bool) -> String {
mod common;
use std::path::Path;
use std::process::Command;
}
}
}
}
