// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The binder `⦃x : A⦄` and what is written for it (spec §4.11): what is refused and in which words, what is printed, and what a checked file keeps.
//! (What is admitted: `fixtures/surface/accept/core/InstanceArgumentsAreGivenInTheirBrackets.antt`.)

use super::matter_term::{check, short};
use crate::session::{Cache, CheckOptions, MemoryModules, ModuleOrigin, Status, check_modules};

const PRE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub record Pointed (A : Type 0) : Type 0 where
  pub point : A

abbrev pub at_zero : Pointed ℕ
at_zero = record { point = zero }

pub f : {A : Type 0} ⦃o : Pointed A⦄ → A → A
f a = a

pub data Over ⦃o : Pointed ℕ⦄ : Type 0 where
  over : Over

pub data Box : Type 0 where
  box : ⦃o : Pointed ℕ⦄ → ℕ → Box

";

/// Each row: a text after [`PRE`], which ends in `t`; the matter of `t`'s first error, or of the error that stops the file; its words, whole.
#[test]
fn what_is_refused_has_its_fields_and_its_words() {
    let mut wrong = Vec::new();
    for (text, matter, words) in [
        (
            "t : ℕ\nt = f {o = at_zero} zero\n",
            r#"{"binder":"⦃o⦄","binds":false,"code":"in-other-brackets"}"#,
            "`o` is an instance argument, and goes in the brackets of its binder; write `⦃o = …⦄`",
        ),
        (
            "t : {A : Type 0} → A → A\nt ⦃A⦄ a = a\n",
            r#"{"binder":"A","binds":true,"code":"in-other-brackets"}"#,
            "`A` is no instance argument, and goes in the brackets of its binder; write `{A}` or `{A = …}`",
        ),
        (
            "t : ℕ\nt = f ⦃p = at_zero⦄ zero\n",
            r#"{"code":"no-implicit-argument-of-that-name","expected":["A","⦃o⦄"],"given":"⦃p⦄","names_a_field":false,"the_block_gives_it":false}"#,
            "`⦃p = …⦄`: no implicit argument `p` is expected here, only `{A}`, `⦃o⦄`",
        ),
        (
            "t : {A : Type 0} ⦃o : Pointed A⦄ → A → A\nt ⦃p⦄ a = a\n",
            r#"{"code":"pattern-names-no-implicit","here":["A","⦃o⦄"],"nth":3,"of":"t","written":"⦃p⦄"}"#,
            "`⦃p⦄`: the signature has no implicit `p` at this position; name one of the implicit arguments that the signature has at this position: `{A}`, `⦃o⦄`",
        ),
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt ⦃o⦄ ⦃o = p⦄ a = a\n",
            r#"{"before_the_next_explicit":true,"code":"implicit-named-again","implicit":"⦃o⦄","in_the_match":null,"of":"t"}"#,
            "`⦃o = …⦄`: a pattern before this one already names `t`'s implicit `⦃o⦄`, and `t` has no further `⦃o⦄` before its next explicit argument; remove this pattern, or write it in place of the earlier one",
        ),
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt = λ ⦃p⦄ n. n\n",
            r#"{"code":"names-no-implicit-of-the-signature","here":["⦃o⦄"],"written":"⦃p⦄"}"#,
            "`⦃p⦄` names no implicit argument of the signature at this position; the implicit(s) here: `⦃o⦄` (an instance binder stands where its `⦃…⦄` does in the signature, under the signature's name, or `⦃x = y⦄` to rename)",
        ),
        (
            "t : (⦃o : Pointed ℕ⦄ → ℕ) → ℕ\nt g = zero\n",
            r#"{"binder":"⦃o⦄","code":"implicit-binder-inside-a-type"}"#,
            "an instance binder `⦃x : A⦄` may stand only in the leading telescope of a declared type — the signature of a definition, a `where` function or a constructor, the type of a declared record's field — or among the parameters of `data`, `record` or `mod _`, or the indices of `data`; inside another type write `(x : A)` (implicitness is not part of a type)",
        ),
        (
            "t : ℕ\nt = f ⦃at_zero⦄ zero\n",
            r#"{"code":"instance-argument-with-no-value"}"#,
            "an instance argument is given by its binder's name: write `⦃x = e⦄`",
        ),
        (
            "t : Type 0\nt = Over ⦃o : Pointed ℕ⦄\n",
            r#"{"code":"instance-binder-inside-an-expression"}"#,
            "an instance binder `⦃x : A⦄` can only begin a function type, `⦃x : A⦄ → B`; inside an expression `⦃x = e⦄` gives an instance argument by name",
        ),
        (
            "t : ℕ\nt = f ⦃⦄ zero\n",
            r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-in-instance-brackets"},"found":{"form":"right-instance-bracket"}}"#,
            "expected a name (an instance argument has one, used or not): `⦃x : A⦄` binds it, `⦃x = e⦄` gives it, and a pattern or a λ takes it by `⦃x⦄` or `⦃x = y⦄`, found `⦄`",
        ),
    ] {
        let src = format!("{PRE}{text}");
        let c = check(src.clone());
        let of_t = |c: &crate::session::Checked| c.decls.last()?.errors.first().cloned();
        let e = (c.stopped.clone().or_else(|| of_t(&c))).expect("a refusal");
        let found = (short(&e, &src).to_string(), e.message.to_string());
        if (&*found.0, &*found.1) != (matter, words) {
            wrong.push(format!("{text}{}\n{}\n", found.0, found.1));
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// A sentence that tells how to bind or where to move an instance argument writes its brackets.
#[test]
fn advice_writes_the_brackets_of_the_binder() {
    for (text, part) in [
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ\nt = o.point\n",
            "bind it on the left of the clause, `t ⦃o = o⦄ … = …`",
        ),
        (
            "t : ⦃o : Pointed ℕ⦄ → ℕ → ℕ\nt = λ n ⦃o⦄. n\n",
            "exactly where its `⦃…⦄` stands in the signature",
        ),
        (
            "t : Box → ℕ\nt (box ⦃p⦄ n) = n\n",
            "`box` has no implicit field called `p`; name one of its implicit fields: `⦃o⦄`",
        ),
