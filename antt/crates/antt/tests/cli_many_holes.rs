// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `antt check FILE` prints for a file with many holes stays readable: a file of erased proofs has a
//! hundred declarations that stand as `name = ?`, and the one being worked on is seldom among them.

mod common;

use std::path::PathBuf;
use std::process::Command;

fn check(tag: &str, text: &str) -> String {
    antt(
        tag,
        text,
        &["check", "--allow-holes", "--no-cache", "src/F.antt"],
    )
}

fn antt(tag: &str, text: &str, args: &[&str]) -> String {
    antt_with_its_status(tag, text, args).1
}

fn antt_with_its_status(tag: &str, text: &str, args: &[&str]) -> (Option<i32>, String) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-many-holes-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("mkdir");
    common::write(dir.join("antt-project.json"), r#"{"name":"t"}"#).expect("written");
    common::write(dir.join("src/F.antt"), text).expect("written");
    let out = Command::new(common::antt_program())
        .current_dir(&dir)
        .args(args)
        .output()
        .expect("antt runs");
    let _ = std::fs::remove_dir_all(&dir);
    // (the count line goes to stderr)
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.code(), said)
}

const DATA: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// `antt info` goes past a hole: a user of a holed definition has its own goal.
#[test]
fn info_shows_the_goal_of_what_uses_a_hole() {
    let text = format!("{DATA}a : ℕ\na = ?\n\nb : ℕ → ℕ\nb n = suc a\n\nc : ℕ\nc = b ?k\n");
    let said = antt("past", &text, &["info", "--no-cache", "src/F.antt:12:7"]);
    assert!(said.contains("src/F.antt:12:7: Goal: ⊢ ℕ"), "{said}");
}

/// The operator of a `do` block has the place of its statement.
#[test]
fn a_statement_of_a_do_block_is_told_as_itself() {
    let block = |first: &str| {
        format!(
            "from Prim use assumption\n{DATA}data M (A : Type 0) : Type 0 where\n  ret : A → M A\n\n\
             ◌>>◌ : {{A B : Type 0}} → M A → M B → M B\n◌>>◌ a b = b\n\n\
             ◌>>=◌ : {{A B : Type 0}} → M A → (A → M B) → M B\n◌>>=◌ (ret a) k = k a\n\n\
             r : ℕ → M ℕ\nr n = do\n  m ← ret n\n  {first}\n  ?last\n"
        )
    };
    let said = check("do-hole", &block("?first"));
    assert!(said.contains(": goal ?first in `r`"), "{said}");
    let said = check("do-call", &block("assumption"));
    assert!(said.contains("RewriteUndetermined"), "{said}");
    assert!(!said.contains("is an argument here"), "{said}");
}

/// Beside a hole the refusal of a call leads with its own reason, and the note on the call says that it is refused.
#[test]
fn a_refused_call_beside_a_hole_is_told_as_refused() {
    let text = |body: &str| {
        format!(
            "from Prim use assumption\n{DATA}data P : ℕ → Type 0 where\n\nr : (n : ℕ) → P n\nr n = {body}\n"
        )
    };
    let said = check("type-hole", &text("let k : ? = n in assumption"));
    assert!(said.contains("nothing at hand has the type"), "{said}");
    assert!(!said.contains("universe level"), "{said}");
    let said = check("call-let", &text("let k : P n = assumption in ?"));
    assert!(
        said.contains("stands for `assumption`, which is refused"),
        "{said}"
    );
    let text = text("?").replace("r n = ?", "r zero = ?\nr (suc n) = search (r ?)");
    let said = check("call-hole", &text.replace("use assumption", "use search"));
    assert!(said.contains("fill the hole in that term first"), "{said}");
}

#[test]
fn bare_holes_get_no_block() {
    let bare = |k: usize| format!("abbrev e{k} : ℕ → ℕ\ne{k} = ?\n\n");
    // one
    let one = check("one", &format!("{DATA}{}", bare(1)));
    assert_eq!(one.matches(": goal ? in `e").count(), 0, "{one}");
    assert!(
        one.contains("src/F.antt: 1 declaration is a bare `name = ?` (line 6): no goal block"),
        "{one}"
    );
    // five, and holes that are being worked on: with binders, named, inside a term, over a `where`
    // block, and a record literal's field spelled like its declaration
    let many = check(
        "many",
        &format!(
            "{DATA}{}{}{}{}{}abbrev w1 : ℕ → ℕ\nw1 n = ?\n\nabbrev w2 : ℕ\nw2 = ?later\n\nabbrev w3 : ℕ\nw3 = suc ?\n\n\
             abbrev w4 : ℕ\nw4 = ?\n  where\n    go : ℕ\n    go = zero\n\n\
             record R : Type 0 where\n  w5 : ℕ\n\nabbrev w5 : R\nw5 = record {{\n  w5 = ?\n}}\n",
            bare(1),
            bare(2),
            bare(3),
            bare(4),
            bare(5)
        ),
    );
    assert_eq!(many.matches(": goal ? in `e").count(), 0, "{many}");
    for shown in [
        ": goal ? in `w1`",
        ": goal ?later in `w2`",
        ": goal ? in `w3`",
        ": goal ? in `w4`",
        ": goal ? in `w5`",
    ] {
        assert!(many.contains(shown), "{shown}: {many}");
    }
    assert!(
        many.contains(
            "src/F.antt: 5 declarations are a bare `name = ?` (the first at lines 6, 9, 12): no goal block (it would hold the signature again, its unfolded form, the section's variables). To see one: name the hole, `name = ?h`, or write the binders, `name x y = ?`. `antt report` has them all\n"
        ),
        "{many}"
    );
    // the count of holes is what it was
    assert!(many.contains("10 with holes"), "{many}");
}

/// A probe that was not judged has no record, as a bare hole has none. It is no stub: somebody is working on it, and its block is shown.
#[test]
fn a_probe_that_was_not_judged_is_no_bare_hole() {
    let said = check(
        "unjudged",
        &format!("{DATA}bad : ℕ ℕ\nbad = zero\n\nr : ℕ\nr = {{! bad !}}\n"),
    );
    assert!(said.contains(": goal ? in `r`"), "{said}");
    assert!(said.contains("probe not judged:"), "{said}");
    assert!(!said.contains("a bare `name = ?`"), "{said}");
}

#[test]
fn info_at_a_hole_shows_that_hole() {
    let bare = |k: usize| format!("abbrev e{k} : ℕ → ℕ\ne{k} = ?\n\n");
    let text = format!(
        "{DATA}{}{}{}{}{}",
        bare(1),
        bare(2),
        bare(3),
        bare(4),
        bare(5)
    );
    let said = antt("info", &text, &["info", "--no-cache", "src/F.antt:12:6"]);
    assert_eq!(said.matches(": Goal: ").count(), 1, "{said}");
    assert!(said.contains("src/F.antt:12:6: Goal: ⊢ "), "{said}");
    assert!(
        said.contains("  (elsewhere in the file: 0 more errors or warnings, 4 goals or notes; antt check --allow-holes src/F.antt lists the errors, antt report everything)\n"),
        "{said}"
    );
}

#[test]
fn many_imported_modules_with_holes_get_one_line() {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-many-holes-imports-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
