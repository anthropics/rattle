// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that the elaborator calls when it is already deep in a term. It checks the stack
//! budget (`probe_stack`) at each level, so it may have used all but `StackBudget::MARGIN` when it
//! calls something else: the clause compiler for an `elim`, `arg_term` for a recursive call's
//! arguments, the taking apart of a tuple pattern, a copy, a drop. Each of those must be a loop or
//! check the budget itself.
//!
//! Each text ends in a declaration `f` whose body is `inner` under `n` levels:
//! a nest of `elim`s, or `n` binders of one λ. `inner` holds something `m` deep or long, or
//! names something whose type is.
//!
//! A test program of its own: these checks use much memory, and a unit test
//! (`long_operator_chains_are_linear`) bounds the growth of its whole process's peak memory.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::StackBudget;

/// The checking thread's stack, sized for the dev profile (`opt-level` 1). The passes before
/// elaboration must follow n + m levels on it where the elaborator follows n: `survives` fails, and
/// says so, if they do not.
const STACK: usize = 64 << 20;

const NAT: &str = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
const PATH: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";

/// `inner` under `n` levels on each of which the elaborator needs more stack than the passes before it.
fn beneath(n: usize, inner: &str) -> String {
    format!(
        "{}{inner}{}",
        "elim zero [ zero ↦ zero | suc _ ↦ ".repeat(n),
        " ]".repeat(n)
    )
}
/// `suc (suc (… n … inner))`
fn wrap(n: usize, inner: &str) -> String {
    format!("{}{inner}{}", "suc (".repeat(n), ")".repeat(n))
}
/// `(comp sep (comp sep … m … last))`
fn right(m: usize, comp: &str, sep: &str, last: &str) -> String {
    let open = format!("({comp} {sep} ");
    format!("{}{last}{}", open.repeat(m), ")".repeat(m))
}
/// `(((first sep comp) sep comp) … m …)`
fn left(m: usize, first: &str, sep: &str, comp: &str) -> String {
    let close = format!(" {sep} {comp})");
    format!("{}{first}{}", "(".repeat(m), close.repeat(m))
}
/// `Big`, a type 2^20 deep made by twenty definitions, each applying the one before it twice.
fn tower(step: &str) -> String {
    let mut s = format!("abbrev Big0 : Type 0 → Type 0\nBig0 X = {step}\n");
    for k in 1..=20 {
        let j = k - 1;
        s += &format!("abbrev Big{k} : Type 0 → Type 0\nBig{k} X = Big{j} (Big{j} X)\n");
    }
    s + "abbrev Big : Type 0\nBig = Big20 N\n\n"
}

/// A source text whose last declaration is `f`, made from `n`, the depth of the descent, and `m`,
/// the size of the deep thing.
type Text = fn(n: usize, m: usize) -> String;

fn a_case_of_pairs(n: usize, m: usize) -> String {
    let cases = format!("elim x [ mk {} ↦ zero ]", right(m, "_", ",", "k"));
    let data = "data B : Type 0 where\n  mk : Big → B\n\n";
    let (big, body) = (tower("N × X"), beneath(n, &cases));
    format!("{NAT}{big}{data}abbrev f : B → N\nf x = {body}\n")
}
fn a_case_that_is_not_flat(n: usize, m: usize) -> String {
    let (pat, big) = (right(m, "_", ",", "_"), right(m, "A", "×", "A"));
    let cases = format!("elim x [ mk2 zero {pat} ↦ zero | mk2 (suc k) y ↦ zero ]");
    let data = "data B (A : Type 0) : Type 0 where\n  mk2 : N → Big A → B A\n\n";
    let body = beneath(n, &cases);
    format!(
        "{NAT}abbrev Big : Type 0 → Type 0\nBig A = {big}\n\n{data}abbrev f : {{A : Type 0}} → B A → N\nf x = {body}\n"
    )
}
fn a_case_after_one_that_cannot_be_stated(n: usize, m: usize) -> String {
    let pat = right(m, "_", ",", "_");
    let cases = format!("elim x [ c0 y ↦ zero | mk2 zero {pat} ↦ zero | mk2 (suc k) z ↦ zero ]");
    let data = "data B : Type 0 where\n  mk2 : N → Big → B\n  c0 : B\n\n";
    let (big, body) = (tower("N × X"), beneath(n, &cases));
    format!("{NAT}{big}{data}abbrev f : B → N\nf x = {body}\n")
}
fn a_case_with_an_argument_too_many(n: usize, m: usize) -> String {
    let body = beneath(
        n,
        &format!("elim x [ mk2 a b {} ↦ zero ]", right(m, "_", ",", "_")),
    );
    format!("{NAT}data B : Type 0 where\n  mk2 : N → N → B\n\nabbrev f : B → N\nf x = {body}\n")
}
fn a_case_whose_body_discharges(n: usize, m: usize) -> String {
    let cases = format!("elim x [ mk {} ↦ elim y [ ] ]", right(m, "_", ",", "k"));
    let data = "data E : Type 0 where\n\ndata B : Type 0 where\n  mk : Big → B\n\n";
    let (big, body) = (tower("N × X"), beneath(n, &cases));
    format!("{NAT}{big}{data}abbrev f : B → E → N\nf x y = {body}\n")
}
fn a_case_of_constructors(n: usize, m: usize) -> String {
    let body = beneath(
        n,
        &format!(
            "elim x [ c0 y ↦ zero | mk2 zero ({}) ↦ zero ]",
            wrap(m, "k")
        ),
    );
    format!(
        "{NAT}data B : Type 0 where\n  mk2 : N → N → B\n  c0 : B\n\nabbrev f : B → N\nf x = {body}\n"
    )
}
/// `n` binders of one λ in place of `n` `suc`s; the λ's type, `Fun big A`, has to be computed. If
/// `m` > 2, the body has a blank of a pair type that a projection splits in two, and the split goes
/// through the blank's context: the `n` binders again.
fn a_blank_beneath_many_binders(n: usize, m: usize) -> String {
    let mut s = format!(
        "{NAT}abbrev add : N → N → N\nadd zero k = k\nadd (suc j) k = suc (add j k)\n\nabbrev p0 : N\np0 = suc zero\n"
    );
    for k in 1..24 {
        let j = k - 1;
        s += &format!("abbrev p{k} : N\np{k} = add p{j} p{j}\n");
    }
    let big = (0..24)
        .filter(|k| (n >> k) & 1 == 1)
        .fold("zero".to_string(), |sum, k| format!("add p{k} ({sum})"));
    let xs: Vec<String> = (0..n).map(|i| format!("x{i}")).collect();
    let body = if m > 2 {
        "let p : A × A = _ in let q : P p.0 = h in a"
    } else {
        "a"
    };
    format!(
        "{s}\nabbrev big : N\nbig = {big}\n\nabbrev Fun : N → Type 0 → Type 0\nFun zero A = A\nFun (suc k) A = A → Fun k A\n
abbrev f : {{A : Type 0}} (P : A → Type 0) (a : A) (h : P a) → Fun big A\nf {{A = A}} P a h = λ {}. {body}\n",
        xs.join(" ")
    )
}
fn a_recursive_calls_argument(n: usize, m: usize) -> String {
    let body = beneath(n, &format!("f x ({})", wrap(m, "y")));
    format!("{NAT}abbrev f : N → N → N\nf zero y = y\nf (suc x) y = {body}\n")
}
fn a_tuple_pattern_in_first_components(n: usize, m: usize) -> String {
    let (pat, big) = (left(m, "a", ",", "_"), left(m, "N", "×", "N"));
    let body = beneath(n, &format!("let {pat} = x in zero"));
    format!("{NAT}abbrev Big : Type 0\nBig = {big}\n\nabbrev f : Big → N\nf x = {body}\n")
}
fn a_tuple_pattern_in_last_components(n: usize, m: usize) -> String {
    let body = beneath(n, &format!("let {} = x in zero", right(m, "_", ",", "k")));
    format!("{NAT}{}abbrev f : Big → N\nf x = {body}\n", tower("N × X"))
}
fn a_level(n: usize, m: usize) -> String {
    let body = beneath(
        n,
        &format!("let T = Type {} in zero", right(m, "0", "⊔", "0")),
