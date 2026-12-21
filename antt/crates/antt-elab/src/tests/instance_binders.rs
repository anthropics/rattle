













                ..CheckOptions::on(stack)
                cache: Some(cache),
                g : (A : Type 0) ⦃o : Pointed A⦄ → ℕ\ng A = zero\n\nh : (A : Type 0) → In A → ℕ\nh A i = zero\n\n";
                Is : ℕ → Box → Type 0\nIs n b = ℕ\n\n\
                Same : ⦃A : Type 0⦄ → A → A → Type 0\nSame a b = ℕ\n\n\
                t : (n : ℕ) (h : Has) → Over ⦃o = at_zero⦄ → Is (f ⦃o = at_zero⦄ n) (box ⦃o = at_zero⦄ n)\nt n h x = ?\n\n\
                u : ℕ → ⦃o : Pointed ℕ⦄ → ℕ\nu = ?\n\n\
                v : (n : ℕ) → Same ⦃A = ℕ⦄ zero n\nv n = ?\n";
            "(put ⦃o = ▢⦄)",
            "`A` is no instance argument, and goes in the brackets of its binder; write `{A}` or `{A = …}`",
            "`box` has no implicit field called `p`; name one of its implicit fields: `⦃o⦄`",
            "`o` is an instance argument, and goes in the brackets of its binder; write `⦃o = …⦄`",
            "`⦃o = …⦄` is written too late",
            "`⦃o = …⦄`: a pattern before this one already names `t`'s implicit `⦃o⦄`, and `t` has no further `⦃o⦄` before its next explicit argument; remove this pattern, or write it in place of the earlier one",
            "`⦃p = …⦄`: no implicit argument `p` is expected here, only `{A}`, `⦃o⦄`",
            "`⦃p⦄` names no implicit argument of the signature at this position; the implicit(s) here: `⦃o⦄` (an instance binder stands where its `⦃…⦄` does in the signature, under the signature's name, or `⦃x = y⦄` to rename)",
            "`⦃p⦄`: the signature has no implicit `p` at this position; name one of the implicit arguments that the signature has at this position: `{A}`, `⦃o⦄`",
            "an instance argument is given by its binder's name: write `⦃x = e⦄`",
            "an instance binder `⦃x : A⦄` can only begin a function type, `⦃x : A⦄ → B`; inside an expression `⦃x = e⦄` gives an instance argument by name",
            "an instance binder `⦃x : A⦄` may stand only in the leading telescope of a declared type — the signature of a definition, a `where` function or a constructor, the type of a declared record's field — or among the parameters of `data`, `record` or `mod _`, or the indices of `data`; inside another type write `(x : A)` (implicitness is not part of a type)",
            "bind it on the left of the clause, `t ⦃o = o⦄ … = …`",
            "exactly where its `⦃…⦄` stands in the signature",
            "expected a name (an instance argument has one, used or not): `⦃x : A⦄` binds it, `⦃x = e⦄` gives it, and a pattern or a λ takes it by `⦃x⦄` or `⦃x = y⦄`, found `⦄`",
            "g … ⦃o = ▢⦄",
            "it has no implicit field at all; take the pattern for `p` out",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data At : ℕ → Type 0 where\n  at : At zero\n\npub g : {binder} → At n → ℕ\ng a = zero\n"
            "t : (⦃o : Pointed ℕ⦄ → ℕ) → ℕ\nt g = zero\n",
            "t : Box → ℕ\nt (box n ⦃o⦄) = n\n",
            "t : Box → ℕ\nt (box ⦃p⦄ n) = n\n",
            "t : Type 0\nt = Over ⦃o : Pointed ℕ⦄\n",
            "t : {A : Type 0} → A → A\nt ⦃A⦄ a = a\n",
            "t : {A : Type 0} ⦃o : Pointed A⦄ → A → A\nt ⦃p⦄ a = a\n",
            "t : ℕ → ℕ\nt (suc ⦃p⦄ n) = n\nt zero = zero\n",
            "t : ℕ\nt = f {o = at_zero} zero\n",
            "t : ℕ\nt = f ⦃at_zero⦄ zero\n",
            "t : ℕ\nt = f ⦃p = at_zero⦄ zero\n",
            "t : ℕ\nt = f ⦃⦄ zero\n",
            "t : ℕ\nt = g ?\n",
            "t : ℕ\nt = h ? put\n",
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt = λ n ⦃o⦄. n\n",
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt = λ ⦃p⦄ n. n\n",
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt ⦃o⦄ ⦃o = p⦄ a = a\n",
            "t : ⦃o : Pointed ℕ⦄ → ℕ\nt = o.point\n",
            "the implicit argument ⦃o⦄ of `g`",
            "the implicit field ⦃o⦄ of constructor `put`",
            (matches!(base, ModuleOrigin::Artifact { .. }), c.accepted())
            dir: dir.clone(),
            let base = &c.module("Base").expect("reported").origin;
            let c = check_modules(&["Top".to_string()], &mut modules, options).expect("opens");
            let mut modules = MemoryModules(files.into_iter().collect());
            let options = CheckOptions {
            panic!("{:?} {:?}", t.errors, t.obligations)
            r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-in-instance-brackets"},"found":{"form":"right-instance-bracket"}}"#,
            r#"{"before_the_next_explicit":true,"code":"implicit-named-again","implicit":"⦃o⦄","in_the_match":null,"of":"t"}"#,
            r#"{"binder":"A","binds":true,"code":"in-other-brackets"}"#,
            r#"{"binder":"⦃o⦄","binds":false,"code":"in-other-brackets"}"#,
            r#"{"binder":"⦃o⦄","code":"implicit-binder-inside-a-type"}"#,
            r#"{"code":"instance-argument-with-no-value"}"#,
            r#"{"code":"instance-binder-inside-an-expression"}"#,
            r#"{"code":"names-no-implicit-of-the-signature","here":["⦃o⦄"],"written":"⦃p⦄"}"#,
            r#"{"code":"no-implicit-argument-of-that-name","expected":["A","⦃o⦄"],"given":"⦃p⦄","names_a_field":false,"the_block_gives_it":false}"#,
            r#"{"code":"pattern-names-no-implicit","here":["A","⦃o⦄"],"nth":3,"of":"t","written":"⦃p⦄"}"#,
            threads: 0,
            wrong.push(format!("{text}{}\n{}\n", found.0, found.1));
            };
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
        ("f", "{A : Type 0} → ⦃o : Pointed A⦄ → A → A"),
        ("Has.get", "Has → {A : Type 0} → ⦃o : Pointed A⦄ → A → A"),
        ("t : ⦃n : ℕ⦄ → ℕ\nt ⦃n = zero⦄ = zero\n", "t ⦃n = suc"),
        )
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
        antt_terms::with_large_stack(move |stack| {
        assert!(said.contains(part), "{said}");
        assert_eq!(c.ty(name).as_deref(), Some(ty));
        assert_eq!(owed.decided_by[0].edit, edit);
        assert_eq!(owed.origin.describe, what);
        assert_eq!(t.status, Status::HasHoles);
        crate::report::implicit_arguments(&get.implicit).as_deref(),
        format!(
        if (&*found.0, &*found.1) != (matter, words) {
        let [owed] = &t.goals[0].decides[..] else {
        let c = check(format!("{PRE}{text}"));
        let c = check(format!("{PRE}{text}{t}"));
        let c = check(src.clone());
        let cache = Cache {
        let e = (c.stopped.clone().or_else(|| of_t(&c))).expect("a refusal");
        let files = [("Base", base.to_string()), ("Top", top)].map(|(m, text)| (m.into(), text));
        let found = (short(&e, &src).to_string(), e.message.to_string());
        let of_t = |c: &crate::session::Checked| c.decls.last()?.errors.first().cloned();
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        let src = format!("{PRE}{text}");
        let t = c.decls.last().expect("t");
        let top = format!("from Base use ℕ, zero, At, at, g\n\nt : ℕ\nt = {top}\n");
        Some("implicit: {A} ⦃o⦄")
        }
        })
        };
        };
    );
    // (also where the arguments beside it would tell an implicit one)
    // whether `Base` came from its file, and whether `Top` is admitted
    ] {
    ] {
    ] {
    ] {
    assert!(context.contains("x : Over ⦃o = at_zero⦄"), "{context}");
    assert!(goal.goal_text().starts_with(stated), "{}", goal.goal_text());
    assert!(noted.contains("or writes `⦃o⦄` at its place"), "{noted}");
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    assert_eq!(
    assert_eq!(of("v").goals[0].goal_text(), "Same ⦃A = ℕ⦄ 0 n");
    assert_eq!(run(&implicit, "g {n = zero} at"), (true, true));
    assert_eq!(run(&implicit, "g ⦃n = zero⦄ at"), (false, false));
    assert_eq!(run(&instance, "g {n = zero} at"), (true, false));
    assert_eq!(run(&instance, "g ⦃n = zero⦄ at"), (false, true));
    assert_eq!(run(&instance, "g ⦃n = zero⦄ at"), (true, true));
    for (name, ty) in [
    for (t, what, edit) in [
    for (text, matter, words) in [
    for (text, part) in [
    let (instance, implicit) = (base("⦃n : ℕ⦄"), base("{n : ℕ}"));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let base = |binder: &str| {
    let c = check(format!("{PRE}{text}"));
    let context = goal.context_text();
    let dir = std::env::temp_dir().join(format!("antt-instance-rows-{}", std::process::id()));
    let get = &goal.records[0].fields[0];
    let goal = &of("t").goals[0];
    let mut wrong = Vec::new();
    let noted = format!("{:?}", of("u").noted);
    let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
    let run = |base: &str, top: &str| {
    let stated = "Is (f ⦃o = at_zero⦄ n) (box ⦃o = at_zero⦄ n)  (unfolded";
    let text = "data In (A : Type 0) : Type 0 where\n  put : ⦃o : Pointed A⦄ → In A\n\n\
    let text = "record Has : Type 1 where\n  get : {A : Type 0} ⦃o : Pointed A⦄ → A → A\n\n\
    }
    }
    }
    }
    };
    };
  box : ⦃o : Pointed ℕ⦄ → ℕ → Box
  over : Over
  pub point : A
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (What is admitted: `fixtures/surface/accept/core/InstanceArgumentsAreGivenInTheirBrackets.antt`.)
//! The binder `⦃x : A⦄` and what is written for it (spec §4.11): what is refused and in which words, what is printed, and what a checked file keeps.
/// A checked file keeps the kind of each position, and a user of a binder whose brackets have changed is checked again.
/// A declared type, a goal and its context are printed with the brackets, and an instance argument is written.
/// A sentence that tells how to bind or where to move an instance argument writes its brackets.
/// Each row: a text after [`PRE`], which ends in `t`; the matter of `t`'s first error, or of the error that stops the file; its words, whole.
/// One that is left out at a type with a hole waits for the hole, and the edit has its brackets.
abbrev pub at_zero : Pointed ℕ
at_zero = record { point = zero }
const PRE: &str = "\
f a = a
fn a_checked_file_keeps_the_kind() {
fn a_print_has_the_brackets() {
fn advice_writes_the_brackets_of_the_binder() {
fn an_omitted_instance_argument_waits_with_its_edit() {
fn what_is_refused_has_its_fields_and_its_words() {
pub data Box : Type 0 where
pub data Over ⦃o : Pointed ℕ⦄ : Type 0 where
pub data ℕ : Type 0 where
pub f : {A : Type 0} ⦃o : Pointed A⦄ → A → A
pub record Pointed (A : Type 0) : Type 0 where
use crate::session::{Cache, CheckOptions, MemoryModules, ModuleOrigin, Status, check_modules};
use super::matter_term::{check, short};
}
}
}
}
}
