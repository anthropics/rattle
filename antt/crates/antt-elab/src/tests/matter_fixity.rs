// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the operator parser finds (`crate::fixity`), each finding on a real text: what a Rust caller gets, field by field. EVERY FIELD OF EACH VARIANT IS ASSERTED: nothing else reads those that
//! no word prints. (Two findings that only a table of operators given by hand draws: `super::fixity`. One that nothing is known to draw: `crate::matter::tests`.)

use super::matter_term::{NUMBERS, check, short};
use crate::elab::error::ElabError;
use crate::message::Since;

/// The operators of the rows' texts.
const OPERATORS: &str = "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\n◌+◌ a b = a\n\ninfixl 7 ◌*◌\n◌*◌ : ℕ → ℕ → ℕ\n◌*◌ a b = a\n\ninfixr 6 ◌∸◌\n◌∸◌ : ℕ → ℕ → ℕ\n◌∸◌ a b = a\n\ninfix 4 ◌≟◌\n◌≟◌ : ℕ → ℕ → ℕ\n◌≟◌ a b = a\n\ninfix 0 if◌then◌else◌\nif◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ a b c = b\n\n⟨◌⟩ : ℕ → ℕ\n⟨◌⟩ a = a\n\ninfix 1 ~◌\n~◌ : ℕ → ℕ\n~◌ a = a\n\ninfixl 9 ◌!\n◌! : ℕ → ℕ\n◌! a = a\n\n◌∘◌ : ℕ → ℕ → ℕ\n◌∘◌ a b = a\n\n";

/// Each row: a text, which stands after the natural numbers and [`OPERATORS`] (after the numbers alone, if its first line says so); the matter of the first error that has the row's code,
/// every field, with what was added to the message since, as the report writes it ([`short`]).
const ROWS: &[(&str, &str)] = &[
    // (the first part of an infix operator)
    (
        "t : ℕ\nt = zero * + zero\n",
        r#"{"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
    ),
    // (the part that the `if` awaits next)
    (
        "t : ℕ\nt = if zero then zero + else zero\n",
        r#"{"awaited":true,"code":"operand-missing-before-a-name-part","part":"else"}"#,
    ),
    // (it fills a parenthesis: perhaps a section)
    (
        "t : ℕ\nt = (+ zero)\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"section"}}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
    ),
    // (a definition of the part's spelling, declared before the operator: the item)
    (
        "-- no operators\n+ : ℕ\n+ = zero\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\n◌+◌ a b = a\n\nt : ℕ\nt = +\n",
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"+ = scratch.T.+"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
    ),
    // (one constructor: the item too)
    (
        "-- no operators\ndata A : Type 0 where\n  ⊕ : A\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ a b = a\n\nt : A\nt = ⊕\n",
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"⊕ = scratch.T.⊕"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"⊕"}"#,
    ),
    // (two constructors that share the spelling: the spelling alone)
    (
        "-- no operators\ndata A : Type 0 where\n  ⊕ : A\n\ndata B : Type 0 where\n  ⊕ : B\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ a b = a\n\nt : A\nt = ⊕\n",
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"⊕"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"⊕"}"#,
    ),
    // (a name that an `open` line gave: its spelling alone)
    (
        "record R : Type 0 where\n  one : ℕ\n\nmod _ (r : R) where\n  open r use one as +\n\n  t : ℕ\n  t = +\n",
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"+"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
    ),
    (
        "t : Type 0\nt = ℕ × × ℕ\n",
        r#"{"code":"operand-missing-before-times"}"#,
    ),
    (
        "t : ℕ\nt = zero +\n",
        r#"{"code":"operand-missing-at-the-end"}"#,
    ),
    (
        "t : ℕ\nt = (zero +)\n",
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"section"}}}],"code":"operand-missing-at-the-end"}"#,
    ),
    (
        "t : ℕ\nt = if\n",
        r#"{"before":null,"code":"argument-place-of-an-operator-is-empty","ended_by":["then"],"only_part_read":"if","operators":["if◌then◌else◌"]}"#,
    ),
    (
        "t : ℕ\nt = ⟨ + zero ⟩\n",
        r#"{"before":"+","code":"argument-place-of-an-operator-is-empty","ended_by":["⟩"],"only_part_read":"⟨","operators":["⟨◌⟩"]}"#,
    ),
    (
        "t : ℕ\nt = ⟨ ⟩\n",
        r#"{"before":null,"code":"argument-place-of-an-operator-is-empty","ended_by":["⟩"],"only_part_read":null,"operators":["⟨◌⟩"]}"#,
    ),
    (
        "infix 0 if◌so◌\nif◌so◌ : ℕ → ℕ → ℕ\nif◌so◌ a b = b\n\nt : ℕ\nt = if\n",
        r#"{"before":null,"code":"argument-place-of-an-operator-is-empty","ended_by":["so","then"],"only_part_read":"if","operators":["if◌so◌","if◌then◌else◌"]}"#,
    ),
    (
        "t : ℕ\nt = if zero zero\n",
        r#"{"at_the_end":true,"begun":["if◌then◌else◌"],"code":"name-part-expected-to-continue-an-operator","expected":["then"],"only_part_read":"if"}"#,
    ),
    (
        "t : ℕ\nt = if zero then zero\n",
        r#"{"at_the_end":true,"begun":["if◌then◌else◌"],"code":"name-part-expected-to-continue-an-operator","expected":["else"],"only_part_read":null}"#,
    ),
    (
        "t : ℕ\nt = if zero then zero ⟩\n",
        r#"{"at_the_end":false,"begun":["if◌then◌else◌"],"code":"name-part-expected-to-continue-an-operator","expected":["else"],"only_part_read":null}"#,
    ),
    (
        "t : Type 0\nt = ⟨ ℕ → ℕ ⟩\n",
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"cut-by-an-arrow","operators":["⟨◌⟩"]}}],"at_the_end":true,"begun":["⟨◌⟩"],"code":"name-part-expected-to-continue-an-operator","expected":["⟩"],"only_part_read":"⟨"}"#,
    ),
    (
        "t : ℕ\nt = suc ~ zero\n",
        r#"{"code":"application-of-an-operator-as-an-argument","operators":["~◌"],"part":"~"}"#,
    ),
    (
        "t : ℕ\nt = zero then zero\n",
        r#"{"code":"name-part-cannot-stand-here","operators":["if◌then◌else◌"],"part":"then"}"#,
    ),
    (
        "t : ℕ\nt = if λ x. x then zero else zero\n",
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"a-tail-reaches-as-far-right-as-it-can"}}],"code":"name-part-cannot-stand-here","operators":["if◌then◌else◌"],"part":"then"}"#,
    ),
    (
        "t : ℕ\nt = suc ◌+ zero\n",
        r#"{"code":"section-as-an-argument","operator":"◌+◌"}"#,
    ),
    (
        "t : Type 0\nt = ℕ (x : ℕ) × ℕ\n",
        r#"{"code":"sigma-binder-after-an-operand"}"#,
    ),
    (
        "t : ℕ\nt = zero ! {x = zero}\n",
        r#"{"code":"cannot-continue-the-expression"}"#,
    ),
    (
        "infixl 3 ◌⊢◌\n◌⊢◌ : ℕ → ℕ → ℕ\n◌⊢◌ a b = a\n\ninfixr 3 ◌⊢◌∶◌\n◌⊢◌∶◌ : ℕ → ℕ → ℕ → ℕ\n◌⊢◌∶◌ a b c = a\n\nt : ℕ\nt = zero ⊢ zero\n",
        r#"{"code":"first-name-part-shared-but-not-a-fixity","first":{"fixity":{"assoc":{"form":"left"},"level":3},"operator":"◌⊢◌"},"other":{"fixity":{"assoc":{"form":"right"},"level":3},"operator":"◌⊢◌∶◌"}}"#,
    ),
    // (one of the two has none)
    (
        "infixl 3 ◌⊢◌\n◌⊢◌ : ℕ → ℕ → ℕ\n◌⊢◌ a b = a\n\n◌⊢◌∶◌ : ℕ → ℕ → ℕ → ℕ\n◌⊢◌∶◌ a b c = a\n\nt : ℕ\nt = zero ⊢ zero\n",
        r#"{"code":"first-name-part-shared-but-not-a-fixity","first":{"fixity":{"assoc":{"form":"left"},"level":3},"operator":"◌⊢◌"},"other":{"fixity":null,"operator":"◌⊢◌∶◌"}}"#,
    ),
    (
        "infix 3 √◌\n√◌ : ℕ → ℕ\n√◌ a = a\n\ninfix 4 √◌∶◌\n√◌∶◌ : ℕ → ℕ → ℕ\n√◌∶◌ a b = a\n\nt : ℕ\nt = √ zero\n",
        r#"{"code":"first-name-part-shared-but-not-a-level","first":"√◌","first_level":3,"other":"√◌∶◌","other_level":4}"#,
    ),
    (
        "t : ℕ\nt = zero ∘ zero\n",
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"where-it-is-declared"},"operator":"◌∘◌"}"#,
    ),
    // (the example of a prefix application has a letter for each of the operator's places: one, and three)
    (
        "◌‼ : ℕ → ℕ\n◌‼ a = a\n\nt : ℕ\nt = zero ‼\n",
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"where-it-is-declared"},"operator":"◌‼"}"#,
    ),
    (
        "◌⟨◌⟩◌ : ℕ → ℕ → ℕ → ℕ\n◌⟨◌⟩◌ a b c = a\n\nt : ℕ\nt = zero ⟨ zero ⟩ zero\n",
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"where-it-is-declared"},"operator":"◌⟨◌⟩◌"}"#,
    ),
    (
        "t : (ℕ → ℕ → ℕ) → ℕ\nt = λ ◌⊕◌. zero ⊕ zero\n",
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"nowhere"},"operator":"◌⊕◌"}"#,
    ),
    (
        "mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n  t : ℕ\n  t = zero ⊕ zero\n",
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"in-its-module-block"},"operator":"◌⊕◌"}"#,
    ),
    (
        "record R : Type 0 where\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  q : zero ⊕ zero\n",
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"among-the-fields"},"operator":"◌⊕◌"}"#,
    ),
    (
        "mod _ (m : record { ◌⊕◌ : ℕ → ℕ → ℕ }) where\n  open m use ◌⊕◌\n\n  t : ℕ\n  t = zero ⊕ zero\n",
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"in-the-block-of-the-open-line"},"operator":"◌⊕◌"}"#,
    ),
    (
        "infix 3 ◌⊢◌\n◌⊢◌ : ℕ → ℕ → ℕ\n◌⊢◌ a b = a\n\ninfix 3 ◌⊢◌!\n◌⊢◌! : ℕ → ℕ → ℕ\n◌⊢◌! a b = a\n\nt : ℕ\nt = zero ⊢ zero ! !\n",
        r#"{"code":"expression-on-the-left-binds-looser","fixity":{"assoc":{"form":"left"},"level":9},"level_on_the_left":3}"#,
    ),
    (
        "t : ℕ\nt = zero ≟ zero ≟ zero\n",
        r#"{"code":"operators-of-one-level-side-by-side","earlier":{"assoc":{"form":"non"},"level":4},"later":{"assoc":{"form":"non"},"level":4}}"#,
    ),
    (
        "t : ℕ\nt = zero + zero ∸ zero\n",
        r#"{"code":"operators-of-one-level-side-by-side","earlier":{"assoc":{"form":"left"},"level":6},"later":{"assoc":{"form":"right"},"level":6}}"#,
    ),
    (
        "t : ℕ\nt = if◌thenelse◌ zero\n",
        r#"{"code":"section-fills-an-inner-place","operator":"if◌then◌else◌"}"#,
    ),
    (
        "t : Type 0\nt = ℕ + (x : ℕ) × ℕ\n",
        r#"{"code":"sigma-type-as-an-operand-that-binds-tighter","least_level":7}"#,
    ),
    (
        "t : Type 0\nt = ⟨ (x : ℕ) × ℕ ⟩\n",
        r#"{"code":"something-after-the-body-of-a-sigma-type"}"#,
    ),
    (
        "t : ℕ\nt = zero * ~ zero\n",
        r#"{"code":"looser-prefix-operator-as-an-operand","least_level":8,"level":1,"operator":"~◌"}"#,
    ),
    (
        "t : ℕ\nt = +◌\n",
        r#"{"code":"section-needs-an-operand-on-its-left","operator":"◌+◌"}"#,
    ),
    (
