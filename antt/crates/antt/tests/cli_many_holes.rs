

















                "{said}"
                .args(["check", "--no-cache", "--step-limit", "10000", what])
                .current_dir(&dir)
                .expect("antt runs")
                .output()
                abbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\nabbrev even : ℕ → Bool\neven zero = true\n\
                after : Bool → Id Bool (even big) true → Bool\nafter b p = b\n\nt : Bool\nt = after ?here refl\n";
                data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\n\
                even (suc zero) = false\neven (suc (suc n)) = even n\n\nabbrev big : ℕ\nbig = mul 200 200\n\n\
                with_it[0].starts_with("./src/M.antt: verdict step-limit:"),
               abbrev pub after : Bool → Id Bool (even big) true → Bool\nafter b p = b\n\n";
               abbrev pub mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\nabbrev pub even : ℕ → Bool\neven zero = true\n\
               even (suc zero) = false\neven (suc (suc n)) = even n\n\nabbrev pub big : ℕ\nbig = mul 200 200\n\n\
               pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\n\
             abbrev w4 : ℕ\nw4 = ?\n  where\n    go : ℕ\n    go = zero\n\n\
             r : ℕ → M ℕ\nr n = do\n  m ← ret n\n  {first}\n  ?last\n"
             record R : Type 0 where\n  w5 : ℕ\n\nabbrev w5 : R\nw5 = record {{\n  w5 = ?\n}}\n",
             ◌>>=◌ : {{A B : Type 0}} → M A → (A → M B) → M B\n◌>>=◌ (ret a) k = k a\n\n\
             ◌>>◌ : {{A B : Type 0}} → M A → M B → M B\n◌>>◌ a b = b\n\n\
            "abbrev x : Type 1\nx = ?\n\nabbrev k : {A : Type 1} → A → Type 1 → Type 1\nk a B = B\n\nabbrev z : Type 1\nz = k _ ?\n",
            "from Prim use assumption\n{DATA}data M (A : Type 0) : Type 0 where\n  ret : A → M A\n\n\
            "from Prim use assumption\n{DATA}data P : ℕ → Type 0 where\n\nr : (n : ℕ) → P n\nr n = {body}\n"
            "src/F.antt: 5 declarations are a bare `name = ?` (the first at lines 6, 9, 12): no goal block (it would hold the signature again, its unfolded form, the section's variables). To see one: name the hole, `name = ?h`, or write the binders, `name x y = ?`. `antt report` has them all\n"
            "src/Top.antt",
            "{DATA}{}{}{}{}{}abbrev w1 : ℕ → ℕ\nw1 n = ?\n\nabbrev w2 : ℕ\nw2 = ?later\n\nabbrev w3 : ℕ\nw3 = suc ?\n\n\
            "{flags:?}: {said}"
            "{flags:?}: {said}"
            "{flags:?}: {said}"
            "{tag}: {said}"
            &format!("src/{m}.antt"),
            &format!("{imports}\nabbrev y : Type 1\ny = Type 0\n"),
            );
            .args(["check", "--allow-holes", "--no-cache", "src/Top.antt"])
            .count(),
            .count(),
            .current_dir(&dir)
            .expect("antt runs");
            .join(format!("antt-many-holes-{tag}-{}", std::process::id()));
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .matches("(imported) has 1 hole in 1 declaration(s)")
            .matches("(imported) has 1 hole in 1 declaration(s);")
            .output()
            assert!(
            assert_eq!(whole.status.code(), Some(3), "{said}");
            assert_eq!(with_it.len(), 1, "{said}");
            bare(1),
            bare(2),
            bare(3),
            bare(4),
            bare(5)
            Command::new(common::antt_program())
            let said = String::from_utf8_lossy(&whole.stderr);
            let with_it: Vec<&str> = said.lines().filter(|line| says(line)).collect();
            said.contains("antt stopped checking this declaration early"),
            said.contains("nothing here was found wrong"),
            said.contains("src/F.antt: verdict step-limit: nothing here was found wrong"),
            said.contains("stopped at the step limit"),
            |line: &str| line.contains("accepts a text with a hole only under --allow-holes");
        !refused.contains("imported modules have holes"),
        ": goal ? in `w1`",
        ": goal ? in `w3`",
        ": goal ? in `w4`",
        ": goal ? in `w5`",
        ": goal ?later in `w2`",
        "from package.t.M use t, Bool\n\nu : Bool\nu = t\n",
        "from t.M use slow, ℕ, add\n\nb : ℕ\nb = add ?h slow\n",
        "many",
        "unjudged",
        "{DATA}{}{}{}{}{}",
        "{four}"
        "{many}"
        "{one}"
        "{refused}"
        "{refused}"
        "{refused}"
        "{said}"
        "{said}"
        "{said}"
        "{three}"
        "{}{}",
        &["check", "--allow-holes", "--no-cache", "src/F.antt"],
        &format!(
        &format!("{DATA}bad : ℕ ℕ\nbad = zero\n\nr : ℕ\nr = {{! bad !}}\n"),
        )
        )
        ),
        ),
        );
        );
        );
        );
        );
        );
        .args(["check", "--no-cache", "src/Top.antt"])
        .args(args)
        .current_dir(&dir)
        .current_dir(&dir)
        .expect("antt runs");
        .expect("antt runs");
        .join(format!("antt-many-holes-imports-{}", std::process::id()));
        .join(format!("antt-many-holes-{tag}-{}", std::process::id()));
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        .output()
        3,
        4,
        4,
        4,
        args.extend(flags);
        args.push("src/F.antt");
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(many.contains(shown), "{shown}: {many}");
        assert!(said.contains(": goal ?here in `t`"), "{flags:?}: {said}");
        assert_eq!(barred, flags.is_empty(), "{flags:?}: {said}");
        assert_eq!(code, Some(3), "{flags:?}: {said}");
        assert_eq!(out.status.code(), Some(3), "{tag}: {said}");
        assert_eq!(said.contains("goal ?k in `c`"), shown, "{said}");
        assert_eq!(says(&said), barred, "{tag}: {said}");
        bare(1),
        bare(2),
        bare(3),
        bare(4),
        bare(5)
        format!(
        format!(
        format!("{pre}pub slow : ℕ\nslow = let p : Id Bool (even big) true = refl in zero\n"),
        format!("{pre}pub t : Bool\nt = after ?here refl\n"),
        four.contains("src/Top.antt: 4 imported modules have holes, 4 holes in 4 declaration(s), admitted by their signatures (--allow-holes): t.A, t.B, t.C and 1 more; `antt check --allow-holes FILE` on a module's file shows its own\n"),
        if tag == "theirs" {
        let (code, said) = antt_with_its_status("limit", text, &args);
        let (out, whole) = (check("src/F.antt"), check("."));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let barred = said.contains("accepts a text with a hole only under --allow-holes");
        let check = |what: &str| {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let mut args = vec!["check", "--no-cache", "--step-limit", "10000"];
        let out = Command::new(common::antt_program())
        let said = antt("folder", &text, &["check", "--no-cache", flag, "src"]);
        let said = String::from_utf8_lossy(&out.stderr);
        let says =
        let write = |name: &str, text: &str| common::write(dir.join(name), text).expect("written");
        many.contains(
        one.contains("src/F.antt: 1 declaration is a bare `name = ?` (line 6): no goal block"),
        refused
        refused.matches("(imported) has errors").count(),
        said.contains("  (elsewhere in the file: 0 more errors or warnings, 4 goals or notes; antt check --allow-holes src/F.antt lists the errors, antt report everything)\n"),
        said.contains("stands for `assumption`, which is refused"),
        said.matches("(imported) has 2 holes in 2 declaration(s), 1 of them admitted by their signatures (--allow-holes);").count(),
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stderr).into_owned()
        String::from_utf8_lossy(&out.stdout),
        tag,
        text,
        three
        write(
        write(
        write("antt-project.json", r#"{"name":"t"}"#);
        write("src/F.antt", file);
        write("src/M.antt", &imported);
        write(&format!("src/{m}.antt"), "abbrev x : Type 1\nx = ?\n");
        }
        };
    (out.status.code(), said)
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (the count line goes to stderr)
    // block, and a record literal's field spelled like its declaration
    // five, and holes that are being worked on: with binders, named, inside a term, over a `where`
    // one
    // the count of holes is what it was
    // where only some of a module's holed declarations stand in, the counts are added up
    // without the flag each is refused, and keeps its reason above its refusal
    ] {
    antt(
    antt_with_its_status(tag, text, args).1
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!four.contains("(imported) has"), "{four}");
    assert!(!said.contains("a bare `name = ?`"), "{said}");
    assert!(!said.contains("is an argument here"), "{said}");
    assert!(!said.contains("universe level"), "{said}");
    assert!(many.contains("10 with holes"), "{many}");
    assert!(said.contains(": goal ? in `r`"), "{said}");
    assert!(said.contains(": goal ?first in `r`"), "{said}");
    assert!(said.contains("fill the hole in that term first"), "{said}");
    assert!(said.contains("nothing at hand has the type"), "{said}");
    assert!(said.contains("probe not judged:"), "{said}");
    assert!(said.contains("RewriteUndetermined"), "{said}");
    assert!(said.contains("src/F.antt:12:6: Goal: ⊢ "), "{said}");
    assert!(said.contains("src/F.antt:12:7: Goal: ⊢ ℕ"), "{said}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(many.matches(": goal ? in `e").count(), 0, "{many}");
    assert_eq!(one.matches(": goal ? in `e").count(), 0, "{one}");
    assert_eq!(said.matches(": Goal: ").count(), 1, "{said}");
    common::write(dir.join("antt-project.json"), r#"{"name":"t"}"#).expect("written");
    common::write(dir.join("src/F.antt"), text).expect("written");
    for (flag, shown) in [("--goals", true), ("--allow-holes", false)] {
    for (tag, (imported, file), barred) in [("theirs", theirs, false), ("own", its_own, true)] {
    for flags in [&["--allow-holes"][..], &[]] {
    for m in ["A", "B", "C", "D"] {
    for m in ["A", "B", "C", "D"] {
    for shown in [
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let bare = |k: usize| format!("abbrev e{k} : ℕ → ℕ\ne{k} = ?\n\n");
    let bare = |k: usize| format!("abbrev e{k} : ℕ → ℕ\ne{k} = ?\n\n");
    let block = |first: &str| {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let four = run("use t.A\nuse t.B\nuse t.C\nuse t.D\n");
    let its_own = (
    let many = check(
    let one = check("one", &format!("{DATA}{}", bare(1)));
    let out = Command::new(common::antt_program())
    let pre = "pub data Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\n\npub data Bool : Type 0 where\n  false true : Bool\n\n\
    let refused = Command::new(common::antt_program())
    let refused = String::from_utf8_lossy(&refused.stderr).into_owned();
    let run = |imports: &str| {
    let said = antt("info", &text, &["info", "--no-cache", "src/F.antt:12:6"]);
    let said = antt("past", &text, &["info", "--no-cache", "src/F.antt:12:7"]);
    let said = check(
    let said = check("call-hole", &text.replace("use assumption", "use search"));
    let said = check("call-let", &text("let k : P n = assumption in ?"));
    let said = check("do-call", &block("assumption"));
    let said = check("do-hole", &block("?first"));
    let said = check("type-hole", &text("let k : ? = n in assumption"));
    let said = format!(
    let some = run("use t.A\nuse t.B\nuse t.C\nuse t.D\n");
    let text = "data Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\n\ndata Bool : Type 0 where\n  false true : Bool\n\n\
    let text = format!(
    let text = format!("{DATA}a : ℕ\na = ?\n\nb : ℕ → ℕ\nb n = suc a\n\nc : ℕ\nc = b ?k\n");
    let text = format!("{DATA}c : ℕ → ℕ\nc n = suc ?k\n");
    let text = text("?").replace("r n = ?", "r zero = ?\nr (suc n) = search (r ?)");
    let text = |body: &str| {
    let theirs = (
    let three = run("use t.A\nuse t.B\nuse t.C\n");
    let write = |name: &str, text: &str| common::write(dir.join(name), text).expect("written");
    self::partly(&some);
    std::fs::create_dir_all(dir.join("src")).expect("mkdir");
    std::fs::create_dir_all(dir.join("src")).expect("mkdir");
    write("antt-project.json", r#"{"name":"t"}"#);
    }
    }
    }
    }
    }
    }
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
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! hundred declarations that stand as `name = ?`, and the one being worked on is seldom among them.
//! What `antt check FILE` prints for a file with many holes stays readable: a file of erased proofs has a
/// `antt info` goes past a hole: a user of a holed definition has its own goal.
/// A hole is met, and then the check of a later argument meets the step limit. The goal is printed beside the refusal. antt still
/// A probe that was not judged has no record, as a bare hole has none. It is no stub: somebody is working on it, and its block is shown.
/// Beside a hole the refusal of a call leads with its own reason, and the note on the call says that it is refused.
/// Each of the four modules has two holed declarations, of which one (its hole beside a `_` and an implicit that
/// hang on no hole, spec §5.7) does not stand in by its signature: such a module is refused, and keeps its own line.
/// In the second the limit stops the imported `slow`, and the file's own `b` is skipped for it after a hole: the sentence is there. In a check of the whole first project the
/// much room it has, and the closing line says so.
/// says that it could not tell, with the flag and without it: the goal does not make the limit the user's fault. Without the flag no run accepts a text with a hole, however
/// sentence stands in the line of the module that has the hole, and nowhere else.
/// That sentence speaks of the file that the line names. In the first pair the hole and the limit are the imported module's: the file has no hole, and the sentence is left out.
/// The operator of a `do` block has the place of its statement.
const DATA: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
fn a_check_of_a_folder_shows_goals_if_asked() {
fn a_goal_beside_a_refusal_at_a_limit_leaves_the_exit_status_at_3() {
fn a_probe_that_was_not_judged_is_no_bare_hole() {
fn a_refused_call_beside_a_hole_is_told_as_refused() {
fn a_statement_of_a_do_block_is_told_as_itself() {
fn antt(tag: &str, text: &str, args: &[&str]) -> String {
fn antt_with_its_status(tag: &str, text: &str, args: &[&str]) -> (Option<i32>, String) {
fn bare_holes_get_no_block() {
fn check(tag: &str, text: &str) -> String {
fn info_at_a_hole_shows_that_hole() {
fn info_shows_the_goal_of_what_uses_a_hole() {
fn many_imported_modules_with_holes_get_one_line() {
fn partly(said: &str) {
fn the_closing_line_speaks_of_a_hole_of_the_file_itself() {
mod common;
use std::path::PathBuf;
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
}
}
}
