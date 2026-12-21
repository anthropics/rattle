// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That the test bites. Each strike is a small program with a case left out, read as the trees'
//! texts are, with antt's verdict PRETENDED to be "admitted": the comparison must turn RED and name
//! the missing case. Its honest twin, the same declarations with the clauses complete, must not.
//! Then the positive control: the reject fixtures pinned `MissingCases`.

use std::path::Path;

use antt_elab::session::{self, CheckOptions, NoModules};

use crate::decide::{Verdict, Why};
use crate::read::Reader;
use crate::{Antt, Job, Tally, Tree};

/// Declarations the strikes share.
const DATA: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data Maybe (A : Type 0) : Type 0 where
  nothing : Maybe A
  just : A → Maybe A
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data Interval : Type 0 where
  left right : Interval
  seg : (i : 𝕀) → Interval [ i = 0 ↦ left | i = 1 ↦ right ]
data At : Interval → Type 0 where
  atL : At left
  atR : At right
data Tag : Bool → Type 0 where
  tag : (b : Bool) → Tag b
data Color : Type 0 where
  zero red : Color
mutual
  data Even : ℕ → Type 0 where
    ezero : Even zero
    esuc : {n : ℕ} → Odd n → Even (suc n)
  data Odd : ℕ → Type 0 where
    osuc : {n : ℕ} → Even n → Odd (suc n)
";

/// The comparison over every function by clauses of `DATA` followed by `functions`, antt's verdict on
/// each pretended to be `antt`.
fn pretend(functions: &str, antt: Antt) -> Tally {
    let mut reader = Reader::new();
    let (module, _) = reader.text("", format!("{DATA}{functions}"), &mut NoModules);
    assert!(
        module.stopped.is_none() && module.unscoped.is_empty(),
        "{functions}\n{:?} {:?}",
        module.stopped,
        module.unscoped
    );
    let mut tally = Tally::default();
    for (f, (readings, _)) in module.functions.iter().zip(module.readings(&reader.prog)) {
        for reading in readings
            .clauses
            .into_iter()
            .chain(readings.elims.into_iter().map(|(_, r)| r))
        {
            tally.compare(f.spelled(), antt, reading);
        }
    }
    tally
}

/// The comparison over the same text with antt's own verdicts, not pretended ones.
fn really(functions: &str) -> Tree {
    let src = format!("{DATA}{functions}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let checked = session::check_file_with(&src, CheckOptions::under(limits));
        let mut reader = Reader::new();
        let (module, _) = reader.text("", src, &mut NoModules);
        let mut tree = Tree::default();
        crate::compare_text(&mut tree, &reader, "", &module, &checked.decls, false);
        tree
    })
}

/// `struck` admitted is RED for want of exactly `missing`; `honest` admitted is agreed covered. And antt itself, asked, admits
/// `honest` whole and reports `struck`'s missing case.
fn strike(struck: &str, missing: &str, honest: &str) {
    strike_on_the_reading(struck, missing, honest);
    let (twin, struck_one) = (really(honest), really(struck));
    let agreed = twin.clauses.agreed_covered + twin.elims.agreed_covered;
    assert_eq!(
        agreed,
        twin.clauses.read + twin.elims.read,
        "antt on:\n{honest}"
    );
    let missing = struck_one.clauses.agreed_missing + struck_one.elims.agreed_missing;
    assert_eq!(missing, 1, "antt on:\n{struck}");
    assert!(
        struck_one.clauses.red.is_empty() && struck_one.elims.red.is_empty(),
        "{struck}"
    );
}

/// [`strike`] without asking antt: for texts that antt refuses for another reason than their coverage.
fn strike_on_the_reading(struck: &str, missing: &str, honest: &str) {
    let red = pretend(struck, Antt::Admits).red;
    assert_eq!(
        red.len(),
        1,
        "one function is struck in:\n{struck}\n{red:?}"
    );
    assert!(
        red[0].ends_with(&format!("nothing for: {missing}")),
        "{}",
        red[0]
    );
    let twin = pretend(honest, Antt::Admits);
    assert!(
        twin.red.is_empty() && twin.undecided.is_empty(),
        "{honest}\n{:?}",
        twin.red
    );
    assert_eq!(twin.agreed_covered, twin.read, "{honest}");
    // and the other way round: MissingCases said of the honest twin is RED, of the struck one not
    assert_eq!(
        pretend(honest, Antt::MissingCases).red.len(),
        twin.read,
        "{honest}"
    );
    assert_eq!(
        pretend(struck, Antt::MissingCases).agreed_missing,
        1,
        "{struck}"
    );
}

/// A declaration with a path that no `use` line names is read, also where a second path shows only once the first is followed.
#[test]
fn a_path_that_no_line_names_is_followed() {
    let low = |name: &str| {
        let text = "pub data N : Type 0 where\n  z : N\n".to_string();
        (name.to_string(), text)
    };
    let mut modules = session::MemoryModules([low("lib.A"), low("lib.B")].into_iter().collect());
    let text = "f : lib.A.N → package.lib.B.N\nf lib.A.z = lib.B.z\n".to_string();
    let (module, _) = Reader::new().text("lib.C", text, &mut modules);
    assert_eq!((module.functions.len(), module.unscoped), (1, Vec::new()));
}

#[test]
fn a_plain_case_left_out() {
    strike(
        "abbrev f : Bool → ℕ\nf true = zero\n",
        "f false",
        "abbrev f : Bool → ℕ\nf true = zero\nf false = zero\n",
    );
}

#[test]
fn a_nested_case_left_out() {
    strike(
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc (suc n)) = n\n",
        "f (suc zero)",
        "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc zero) = zero\nf (suc (suc n)) = n\n",
    );
    strike(
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = n\nf (suc m) (suc k) = m\n",
        "f (suc _) zero",
        "abbrev f : ℕ → ℕ → ℕ\nf zero n = n\nf (suc m) zero = m\nf (suc m) (suc k) = m\n",
    );
    strike(
        "abbrev f : Maybe (Maybe Bool) → ℕ\nf nothing = zero\nf (just nothing) = zero\nf (just (just true)) = zero\n",
        "f (just (just false))",
        "abbrev f : Maybe (Maybe Bool) → ℕ\nf nothing = zero\nf (just nothing) = zero\nf (just (just b)) = zero\n",
    );
}

#[test]
fn an_indexed_case_left_out_where_the_constructor_is_possible() {
    // at a variable index both constructors fit; at `suc n` only `cons` does
    strike(
        "abbrev f : (n : ℕ) → Vec ℕ n → ℕ\nf n nil = zero\n",
        "f (suc _) (cons _ _)",
        "abbrev f : (n : ℕ) → Vec ℕ (suc n) → ℕ\nf n (cons x xs) = x\n",
    );
    // two deep: each tail's length is solved by the match above it, so `nil`, `cons x nil` and a
    // third `cons` need no clause
    strike(
        "abbrev f : Vec ℕ (suc (suc zero)) → Bool → ℕ\nf (cons x (cons y nil)) true = x\n",
        "f (cons {n = (suc zero)} _ (cons {n = zero} _ nil)) false",
        "abbrev f : Vec ℕ (suc (suc zero)) → Bool → ℕ\nf (cons x (cons y nil)) true = x\nf (cons x (cons y nil)) false = y\n",
    );
}

#[test]
fn a_case_that_only_an_empty_argument_rules_out_is_written() {
    // no other argument is searched for an empty type: the case is missing until an absurd clause says which argument shows it
    strike(
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf (suc n) i = n\n",
        "f zero _",
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
    );
    strike(
        "abbrev f : Bool → ⊥ → ℕ\nf true e = zero\n",
        "f false _",
        "abbrev f : Bool → ⊥ → ℕ\nf true e = zero\nf false e = elim e [ ]\n",
    );
    // an absurd clause holds only where every constructor is ruled out: `Fin zero` has none that fits, `Fin (suc zero)` has one
    strike(
        "abbrev f : (n : ℕ) → Fin (suc n) → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
        "f zero (fz {n = zero})",
        "abbrev f : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
    );
    // a cycle refutes, an equation that can be solved does not
    strike(
        "abbrev f : Bool → (m n : ℕ) → Id ℕ n (suc m) → ℕ\nf true m n e = zero\nf false m n e = elim e [ ]\n",
        "f false _ (suc _) refl",
        "abbrev f : Bool → (n : ℕ) → Id ℕ n (suc (suc n)) → ℕ\nf true n e = zero\nf false n e = elim e [ ]\n",
    );
}

#[test]
fn a_path_constructor_left_out() {
    strike(
        "abbrev f : S¹ → S¹\nf base = base\n",
        "f (loop _)",
        "abbrev f : S¹ → S¹\nf base = base\nf (loop i) = loop i\n",
    );
}

#[test]
fn a_constructor_at_an_index_of_a_higher_inductive_type_is_never_impossible() {
    // (antt is not asked: it cannot solve the index equations of either case, and since every clause must hold by `refl` it refuses
    // a clause that stands under such an equation, `IndexEquationNotSolved`, whatever the clauses cover)
    strike_on_the_reading(
        "abbrev f : At left → ℕ\nf atL = zero\n",
        "f atR",
        "abbrev f : At left → ℕ\nf atL = zero\nf atR = zero\n",
    );
}

#[test]
fn a_case_left_out_inside_a_tuple() {
    strike(
        "abbrev f : Bool × ℕ → ℕ\nf (true , n) = n\n",
        "f (false , _)",
        "abbrev f : Bool × ℕ → ℕ\nf (true , n) = n\nf (false , n) = n\n",
    );
    // a dependent component: its type follows the match on the first
    strike(
        "abbrev f : (n : ℕ) × Fin n → ℕ\nf (suc n , i) = n\n",
        "f (zero , _)",
        "abbrev f : (n : ℕ) × Fin n → ℕ\nf (zero , i) = elim i [ ]\nf (suc n , i) = n\n",
    );
}

#[test]
fn a_case_left_out_at_an_implicit_argument() {
    strike(
        "abbrev f : {b : Bool} → Tag b → ℕ\nf {b = true} t = zero\n",
        "f {b = false} _",
        "abbrev f : {b : Bool} → Tag b → ℕ\nf {b = true} t = zero\nf {b = false} t = zero\n",
    );
    // left out, an implicit argument is a variable; the match on the vector determines it
    strike(
        "abbrev f : {n : ℕ} → Vec ℕ n → ℕ\nf (cons x xs) = x\n",
        "f {n = zero} nil",
        "abbrev f : {n : ℕ} → Vec ℕ n → ℕ\nf nil = zero\nf (cons {n = m} x xs) = m\n",
    );
}

#[test]
fn a_case_left_out_in_a_where_bound_function() {
    strike(
        "abbrev f : ℕ → ℕ\nf n = go true where\n  go : Bool → ℕ\n  go true = n\n",
        "go false",
        "abbrev f : ℕ → ℕ\nf n = go true where\n  go : Bool → ℕ\n  go true = n\n  go false = n\n",
    );
    // a variable of the enclosing clause that nothing there determines is a variable here too
    strike(
        "abbrev f : (A : Type 0) → ℕ → ℕ\nf A n = zero where\n  go : A → Bool → ℕ\n  go a true = n\n",
        "go _ false",
        "abbrev f : (A : Type 0) → ℕ → ℕ\nf A n = zero where\n  go : A → Bool → ℕ\n  go a true = n\n  go a false = n\n",
    );
}

#[test]
fn a_case_left_out_in_a_mutual_block() {
    strike(
        "abbrev mutual\n  e : {n : ℕ} → Even n → ℕ\n  e ezero = zero\n  o : {n : ℕ} → Odd n → ℕ\n  o (osuc x) = e x\n",
        "e {n = (suc _)} (esuc _)",
        "abbrev mutual\n  e : {n : ℕ} → Even n → ℕ\n  e ezero = zero\n  e (esuc x) = o x\n  o : {n : ℕ} → Odd n → ℕ\n  o (osuc x) = e x\n",
    );
}

#[test]
