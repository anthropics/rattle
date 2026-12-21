// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Normal forms of the definitions of core texts.

use crate::session::{kernel::core_session_over, normal_form_of_a_core_definition};
use antt_terms::{Globals, StackBudget};
use antt_text::session::Normalizes;

const BY: Normalizes = normal_form_of_a_core_definition;

fn session() -> antt_text::Session {
    let g = Globals::on(StackBudget::UNLIMITED);
    let natives = g.natives();
    core_session_over(g, natives).expect("no extension")
}

fn load(src: &str) -> Result<antt_text::Session, antt_text::FrontError> {
    let mut s = session();
    s.load(src)?;
    Ok(s)
}

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
                   add : ℕ → ℕ → ℕ\nadd = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m\n\n\
                   two : ℕ\ntwo = suc (suc zero)\n\nit : ℕ\nit = add two two\n";

#[test]
fn everything_is_unfolded() {
    let church = "Nat : Type 1\nNat = (N : Type 0) → (N → N) → N → N\n\n\
                  two : Nat\ntwo = λ N s z. s (s z)\n\n\
                  add : Nat → Nat → Nat\nadd = λ m n N s z. m N s (n N s z)\n\n";
    let id = "id {α} : (A : Type α) → A → A\nid = λ A x. x\n\n";
    let pair =
        "pair : {0 : Type 1; 1 : Type 1}\npair = record {0 = Type 0; 1 = Type 0 → Type 0}\n\n";
    for (before, it, nf) in [
        (
            church,
            "it : Nat\nit = add two two\n",
            "λ N s z. s (s (s (s z)))",
        ),
        (
            church,
            "it : Nat → Nat → Nat\nit = λ x. add x\n",
            "λ x n N s z. x N s (n N s z)",
        ),
        (
            id,
            "it : (A : Type 3) → A → A\nit = id {4} ((A : Type 3) → A → A) (id {3})\n",
            "λ A x. x",
        ),
        (
            id,
            "it : Type 1\nit = id {2} (Type 1) {A : Type 0; a : A}\n",
            "{A : Type 0; a : A}",
        ),
        (pair, "it : Type 1\nit = pair.0\n", "Type 0"),
        (NAT, "", "suc (suc (suc (suc zero)))"),
    ] {
        let s = load(&format!("{before}{it}")).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(s.normal_form("it", BY).unwrap(), nf);
    }
}

#[test]
fn a_cofibration_that_shares_meets_the_limit_before_it_is_written_out() {
    let ty = "(K : 𝔽 → B) (i j : 𝕀) (α : 𝔽) → B";
    let mut src = format!("data B : Type 0 where\n  t : B\n\nd0 : {ty}\n");
    src += "d0 = λ K (i j : 𝕀) (α : 𝔽). K α\n\n";
    for k in 1..=40 {
        let twice = "((α ∧ i = 0) ∧ (α ∧ j = 0))";
        let call = format!("λ K (i j : 𝕀) (α : 𝔽). d{} K i j {twice}", k - 1);
        src += &format!("d{k} : {ty}\nd{k} = {call}\n\n");
    }
    let s = load(&src).unwrap();
    let short = s.normal_form("d2", BY).unwrap();
    assert_eq!(short.matches('α').count(), 1 + 4);
    let (g, mut nodes) = (s.globals(), 0);
    let graph = BY(g, g.lookup("d12").expect("it is there")).unwrap();
    g.terms().for_each_reachable(&[graph], |_, _| nodes += 1);
    assert!(nodes < 200, "{nodes}");
    let long = s.normal_form("d40", BY).map_err(|e| e.kind);
    assert_eq!(long, Err(antt_terms::ErrorKind::ResourceLimit));
}

#[test]
fn the_kernel_confirms_the_value_and_nothing_else() {
    let s = load(&format!("{NAT}\nT : Type 0\nT = ℕ\n")).unwrap();
    let g = s.globals();
    let id = |name| g.lookup(name).expect("it is there");
    let asked = |it| crate::session::confirmed(g, id("it"), it, "its value").map_err(|e| e.kind);
    assert_eq!(asked(BY(g, id("it")).unwrap()), Ok(()));
    let [another, a_type] = ["two", "T"].map(|other| asked(BY(g, id(other)).unwrap()));
    assert_eq!(another, Err(antt_terms::ErrorKind::Internal));
    assert_eq!(a_type, Err(antt_terms::ErrorKind::TypeMismatch));
}

#[test]
fn what_came_in_on_trust_computes() {
    let mut s = session();
    let trust = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    s.load_trusted(NAT, trust).unwrap();
    assert_eq!(
        s.normal_form("it", BY).unwrap(),
        "suc (suc (suc (suc zero)))"
    );
}

/// The case tried: `[r = s]` is made outside `λ [r = 0]` and read back inside it, where `r` stands
/// for 0.
#[test]
fn a_normal_form_is_its_own_normal_form() {
    let ty = "(A : Type 0) → (a : A) → (r : 𝕀) → (s : 𝕀) → (([r = s] → A) → A) → [r = 0] → A";
    let nf = |body: &str| {
        let s = load(&format!("k : {ty}\nk = {body}\n"));
        let s = s.unwrap_or_else(|e| panic!("{}", e.message));
        s.normal_form("k", BY).unwrap()
