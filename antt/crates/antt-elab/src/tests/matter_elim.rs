// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The findings around an `elim` and a recursive call that the elaborator makes itself, beside the compiler of matches, each on a real text.

use super::matter_decl::first_error;
use super::matter_term::short;

const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data Tree : Type 0 where\n    leaf : Tree\n    node : Forest → Tree\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nabbrev app : {A B : Type 0} → (A → B) → A → B\napp f a = f a\n\nabbrev K : Type 0 → ℕ → Type 0\nK A n = A\n\nShut : Type 0\nShut = ℕ\n\nboth : ℕ → ℕ → ℕ\nboth a b = a\n\n";

/// Each row: a text, which stands after [`PRE`]; the text at the error's place; the error's matter, every field ([`short`]); its whole message, as the program said it before these
/// places were converted.
const ROWS: &[(&str, &str, &str, &str)] = &[
    // the variable in a case; with a name that is written escaped, and a pattern that has a blank; in what a recursive call passes on
    (
        "t : ℕ → ℕ\nt n = elim n [ zero ↦ zero | suc m ↦ n ]\n",
        "n",
        r#"{"case":{"apart":null,"has_a_blank":false,"pattern":"suc m","variable":"n"},"code":"scrutinee-used-in-a-case"}"#,
        "inside this case of `elim n [ … ]`, `n` is `suc m` — for the matched value, write `suc m` — for the unmatched value, as in the type of a variable bound before the `elim`, write `_` where the rest decides it, or give the `elim` a motive, `elim n as (λ ī x. T) [ … ]`, with `T` the type of the whole `elim`, `x` for `n` in it and `ī` for the indices of the type of `n`, if it has any: then the cases may use `n` — without a motive they may not: the eliminator does not substitute it, so it would mean the unmatched value",
    ),
    (
        "t : Forest → Forest\nt «in» = elim «in» [ nil ↦ nil | cons _ f ↦ «in» ]\n",
        "«in»",
        r#"{"case":{"apart":null,"has_a_blank":true,"pattern":"cons _ f","variable":"«in»"},"code":"scrutinee-used-in-a-case"}"#,
        "inside this case of `elim «in» [ … ]`, `«in»` is `cons _ f` — for the matched value, write `cons _ f`, with a name for each `_`, in the pattern too — for the unmatched value, as in the type of a variable bound before the `elim`, write `_` where the rest decides it, or give the `elim` a motive, `elim «in» as (λ ī x. T) [ … ]`, with `T` the type of the whole `elim`, `x` for `«in»` in it and `ī` for the indices of the type of `«in»`, if it has any: then the cases may use `«in»` — without a motive they may not: the eliminator does not substitute it, so it would mean the unmatched value",
    ),
    (
        "t : ℕ → ℕ → ℕ\nt zero k = k\nt (suc n) k = elim k [ zero ↦ zero | suc j ↦ t n k ]\n",
        "k",
        r#"{"case":{"apart":null,"has_a_blank":false,"pattern":"suc j","variable":"k"},"code":"scrutinee-used-in-a-case"}"#,
        "inside this case of `elim k [ … ]`, `k` is `suc j` — for the matched value, write `suc j` — for the unmatched value, as in the type of a variable bound before the `elim`, write `_` where the rest decides it, or give the `elim` a motive, `elim k as (λ ī x. T) [ … ]`, with `T` the type of the whole `elim`, `x` for `k` in it and `ī` for the indices of the type of `k`, if it has any: then the cases may use `k` — without a motive they may not: the eliminator does not substitute it, so it would mean the unmatched value",
    ),
    // a case names its hypothesis: the variable in a recursive call; a call that stands at it
    (
        "t : ℕ → ℕ\nt zero = zero\nt (suc m) = elim m [ zero ↦ zero | suc (k → h) ↦ both h (t m) ]\n",
        "m",
        r#"{"case":{"apart":null,"has_a_blank":false,"pattern":"suc k","variable":"m"},"code":"scrutinee-in-a-recursive-call"}"#,
        "inside this case of `elim m [ … ]`, `m` is `suc k`, but a case of this `elim` names its induction hypothesis, so these cases also run at smaller values, where a recursive call at `m` still uses the `m` from outside; to keep the call at the outer `m`, bind it before the `elim`: `let r = … in elim m [ … r … ]`; to call at `suc k`, write `suc k`, or, if that is not structural, use nested clause patterns",
    ),
    (
        "mod _ (x : ℕ) where\n  t : ℕ → ℕ\n  t zero = x\n  t (suc m) = elim x [ zero ↦ zero | suc (k → h) ↦ both h (t m) ]\n",
        "t m",
        r#"{"case":{"apart":null,"has_a_blank":false,"pattern":"suc k","variable":"x"},"code":"call-stands-at-the-scrutinee"}"#,
        "inside this case of `elim x [ … ]`, `x` is `suc k`, but a case of this `elim` names its induction hypothesis, so these cases also run at smaller values, where a recursive call at `x` still uses the `x` from outside. This call does not name that variable, but it stands at it, as every recursive call here does: the variable is bound outside the function; bind the call before the `elim`, `let r = … in elim … [ … r … ]`, to keep it at the outer variable; or make that variable an argument of the function, so that each call says what stands for it",
    ),
    // the motives of an `elim … as`, and what it matches on
    (
        "t : ℕ → ℕ → ℕ\nt m n = elim n as K ℕ [ zero ↦ zero | suc k ↦ k ]\n",
        "ℕ",
        r#"{"code":"motives-are-not-one-for-each-type","types":["ℕ = scratch.T.ℕ"],"written":2}"#,
        "this `elim` has 2 motives after `as`, but `ℕ` is declared alone, so its eliminator takes one; if you meant one motive that is an application, put it in parentheses: `as (F x)`",
    ),
    (
        "t : Tree → ℕ\nt x = elim x as (λ _. ℕ) (λ _. ℕ) (λ _. ℕ) [ leaf ↦ zero | node f ↦ zero | nil ↦ zero | cons u f ↦ zero ]\n",
        "λ _. ℕ) (λ _. ℕ",
        r#"{"code":"motives-are-not-one-for-each-type","types":["Tree = scratch.T.Tree","Forest = scratch.T.Forest"],"written":3}"#,
        "this `elim` has 3 motives after `as`, but the scrutinee's data type is declared in a `mutual` block of 2 types: `Tree`, `Forest`; write one motive, for the scrutinee's own type, or one for each type of the block, in that order; if you meant one motive that is an application, put it in parentheses: `as (F x)`",
    ),
    (
        "t : ℕ\nt = app (λ x. elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]) _\n",
        "elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]",
        r#"{"code":"elim-with-a-motive-on-an-open-type","undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"app (λ x. elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"app"}}}}}"#,
        "`elim … as` needs a scrutinee of a data type, but this one has a type not yet determined here — it depends on ?0 (the implicit argument {A} of `app`); give it as `app {A = …}`, or give the scrutinee a type (annotate its binder, or bind it with a typed `let`)",
    ),
    (
        "t : (ℕ → ℕ) → ℕ\nt f = elim f as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]\n",
        "elim f as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]",
        r#"{"actual":"ℕ → ℕ","code":"elim-with-a-motive-on-no-data-type","reason":0}"#,
        "`elim … as` needs a scrutinee of a data type, but this one has type `ℕ → ℕ`",
    ),
    (
        "t : Shut → ℕ\nt s = elim s as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]\n",
        "elim s as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]",
        r#"{"actual":"Shut","added":[{"form":"the-line-of-a-trial-that-passed","line":["Shut = scratch.T.Shut"]}],"code":"elim-with-a-motive-on-no-data-type","reason":1}"#,
        "write the line `unfolding Shut` under the signature, as its one such line: a trial run with it got past this refusal; `elim … as` needs a scrutinee of a data type, but this one has type `Shut` — to compute this type further antt would have to unfold `scratch.T.Shut`, which does not unfold here: if the body needs it, name it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)",
    ),
    (
        "t : ℕ → ℕ\nt n = elim n as K [ zero ↦ zero | suc k ↦ k ]\n",
        "K",
        r#"{"actual":"Type 0 → ℕ → Type 0","code":"motive-has-another-type","expected":"ℕ → Type 0","reason":0}"#,
        "an `as` motive here must have type `ℕ → Type 0` (the scrutinee's indices, then the scrutinee, to the goal's universe), but this has type `Type 0 → ℕ → Type 0`",
    ),
    (
        "t : ℕ → ℕ\nt n = elim n as (λ _. Tree) [ zero ↦ leaf | suc k ↦ leaf ]\n",
        "λ _. Tree",
        r#"{"actual":"Tree","code":"motive-gives-another-type","expected":"ℕ","reason":0}"#,
