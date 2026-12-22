












                   add : ℕ → ℕ → ℕ\nadd = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m\n\n\
                   two : ℕ\ntwo = suc (suc zero)\n\nit : ℕ\nit = add two two\n";
                  add : Nat → Nat → Nat\nadd = λ m n N s z. m N s (n N s z)\n\n";
                  data D2 : Type 0 where\n  s : D2\n\ndata D3 : Type 0 where\n  s : D3\n\n\
                  data E2 : D2 → Type 0 where\n  e2 : E2 D2.s\n\n\
                  data ES : S → Type 0 where\n  es : ES b\n\n\
                  data H : Type 0 where\n  ‹hidden› : H\n\ndata EH : H → Type 0 where\n  eh : EH ‹hidden›\n\n";
                  data S : Type 0 where\n  b : S\n  l : (i : 𝕀) → S [i = 0 ↦ b | i = 1 ↦ b]\n\n\
                  F : Type 0 → Type 1\nF = λ X. {a : Type 0; D : Type 0; z : X}\n\n\
                  F2 : Type 0 → Type 1\nF2 = λ X. {D : Type 0; b : F X}\n\n\
                  K : Type 0 → D → Type 1\nK = λ X x. {D : Type 0; z : elim D {1} (λ _. Type 0) X x}\n\n\
                  L : D2 → Type 1\nL = λ x. {D2 : Type 0; z : E2 x}\n\n\
                  Ls : D2 → Type 1\nLs = λ x. {s : Type 0; z : E2 x}\n\ndata _ : Type 0 where\n\n\
                  P : (Q : ([⊤] → Type 0) → Type 0) → Type 0 → Type 0\nP = λ Q y. Q (λ [⊤]. y)\n\n\
                  record R : Type 0 where\n  f : D\n\nFR : Type 0 → Type 1\nFR = λ X. {R : Type 0; z : X}\n\n\
                  two : Nat\ntwo = λ N s z. s (s z)\n\n\
                .contains(&format!("G = {printed}\n")),
                .print_all(StackBudget::UNLIMITED)
                .unwrap()
               G : (A : Type 0) → A → [⊤] → A\nG = λ A \"*\". F A \"*\"\n";
            "(Q : ([⊤] → Type 0) → Type 0) → Type 1",
            "D → Type 1",
            "F2 D",
            "it : (A : Type 3) → A → A\nit = id {4} ((A : Type 3) → A → A) (id {3})\n",
            "it : Nat → Nat → Nat\nit = λ x. add x\n",
            "it : Nat\nit = add two two\n",
            "it : Type 1\nit = id {2} (Type 1) {A : Type 0; a : A}\n",
            "K D",
            "Type 0",
            "Type 1",
            "Type 1",
            "{A : Type 0; a : A}",
            "{a : Type 0; b : F a}",
            "{a : Type 0; b : {a : Type 0; D : Type 0; z : a@1}}",
            "{D : Type 0; b : {a : Type 0; D : Type 0; z : D@2}}",
            "{printed}"
            "{‹hidden› : H; z : EH H.‹hidden›}",
            "{‹hidden› : H; z : EH ‹hidden›@1}",
            "λ (i : 𝕀). {l : D; z : ES (l@1 i)}",
            "λ (i : 𝕀). {l : D; z : ES (S.l i)}",
            "λ A x. x",
            "λ N s z. s (s (s (s z)))",
            "λ Q. {\"*\" : Type 0; g : P Q \"*\"}",
            "λ Q. {\"*\" : Type 0; g : Q (λ [⊤]. \"*\"@1)}",
            "λ x n N s z. x N s (n N s z)",
            "λ x. {D : Type 0; z : elim D {1} (λ x'. Type 0) D@1 x}",
            "𝕀 → Type 0",
            .normal_form("G", BY)
            .unwrap_or_else(|e| panic!("{body}: {e}"));
            .unwrap_or_else(|e| panic!("{printed}: {e}"));
            .unwrap_or_else(|e| panic!("{}", e.message)),
            .unwrap_or_else(|e| panic!("{}", e.message));
            again
            again.normal_form("G", BY).map_err(|e| e.message),
            church,
            church,
            id,
            id,
            Ok(printed.clone())
        "pair : {0 : Type 1; 1 : Type 1}\npair = record {0 = Type 0; 1 = Type 0 → Type 0}\n\n";
        "suc (suc (suc (suc zero)))"
        "{src}\nH : (A : Type 0) → A → [⊤] → A\nH = {nf}\n"
        "λ A \"*\". \"*\""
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
        ("Type 0", "{c : D; z : E c}", "{c : D; z : E c}"),
        ("Type 0", "{c : D; z : E D.c}", "{c : D; z : E c@1}"),
        ("Type 1", "F D", "{a : Type 0; D : Type 0; z : D@1}"),
        ("Type 1", "FR R", "{R : Type 0; z : R@1}"),
        ("Type 1", "L D2.s", "{D2 : Type 0; z : E2 D2@1.s}"),
        ("Type 1", "Ls D2.s", "{s : Type 0; z : E2 D2.s}"),
        ("Type 1", "Type 0 → _", "Type 0 → _"),
        (NAT, "", "suc (suc (suc (suc zero)))"),
        (pair, "it : Type 1\nit = pair.0\n", "Type 0"),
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
        );
        );
        .normal_form("G", BY)
        .unwrap_or_else(|e| panic!("{}", e.message));
        // (the normal form, loaded in the body's place, has the same normal form, and is its own)
        // a constructor, a sort, an outer label
        // a declared record; a path constructor; a spelling that the elaborator's printer has a use for
        // a label under the proof of a `λ [φ].`
        // no mark: the sort after `elim`, which nothing hides; what is meant IS the nearest; the name after
        // the dot; `_`, which stands for a binder that is not written
        // two to pass over; the sort by which a constructor is written
        assert!(
        assert_eq!(
        assert_eq!(printed, nf, "{body}");
        assert_eq!(s.normal_form("it", BY).unwrap(), nf);
        let again = load(&format!("{before}G : {ty}\nG = {printed}\n"))
        let call = format!("λ K (i j : 𝕀) (α : 𝔽). d{} K i j {twice}", k - 1);
        let printed = s
        let s = load(&format!("k : {ty}\nk = {body}\n"));
        let s = load(&format!("{before}G : {ty}\nG = {body}\n"))
        let s = load(&format!("{before}{it}")).unwrap_or_else(|e| panic!("{e}"));
        let s = s.unwrap_or_else(|e| panic!("{}", e.message));
        let twice = "((α ∧ i = 0) ∧ (α ∧ j = 0))";
        load("K : (A : Type 0) → A → A\nK = λ A \"*\". \"*\"\n").unwrap_or_else(|e| panic!("{e}"));
        s.normal_form("it", BY).unwrap(),
        s.normal_form("K", BY)
        s.normal_form("k", BY).unwrap()
        src += &format!("d{k} : {ty}\nd{k} = {call}\n\n");
    ))
    );
    );
    .unwrap_or_else(|e| panic!("{e}"));
    // (at this type the body can only be the outer variable: the proof would be a mismatch)
    // with no `λ [φ].` in the term such a binder keeps its name
    ] {
    ] {
    assert!(nodes < 200, "{nodes}");
    assert_eq!(
    assert_eq!(
    assert_eq!(a_type, Err(antt_terms::ErrorKind::TypeMismatch));
    assert_eq!(another, Err(antt_terms::ErrorKind::Internal));
    assert_eq!(asked(BY(g, id("it")).unwrap()), Ok(()));
    assert_eq!(long, Err(antt_terms::ErrorKind::ResourceLimit));
    assert_eq!(nf(&once), once);
    assert_eq!(nf, "λ A *'. λ [⊤]. *'");
    assert_eq!(short.matches('α').count(), 1 + 4);
    core_session_over(g, natives).expect("no extension")
    for (before, it, nf) in [
    for (ty, body, nf) in [
    for k in 1..=40 {
    g.terms().for_each_reachable(&[graph], |_, _| nodes += 1);
    let (g, mut nodes) = (s.globals(), 0);
    let [another, a_type] = ["two", "T"].map(|other| asked(BY(g, id(other)).unwrap()));
    let asked = |it| crate::session::confirmed(g, id("it"), it, "its value").map_err(|e| e.kind);
    let before = "data D : Type 0 where\n  c : D\n\ndata E : D → Type 0 where\n  e : E c\n\n\
    let church = "Nat : Type 1\nNat = (N : Type 0) → (N → N) → N → N\n\n\
    let g = Globals::on(StackBudget::UNLIMITED);
    let g = s.globals();
    let graph = BY(g, g.lookup("d12").expect("it is there")).unwrap();
    let id = "id {α} : (A : Type α) → A → A\nid = λ A x. x\n\n";
    let id = |name| g.lookup(name).expect("it is there");
    let long = s.normal_form("d40", BY).map_err(|e| e.kind);
    let mut s = session();
    let mut s = session();
    let mut src = format!("data B : Type 0 where\n  t : B\n\nd0 : {ty}\n");
    let natives = g.natives();
    let nf = s
    let nf = |body: &str| {
    let once = nf("λ A a (r s : 𝕀) f. let g : [r = s] → A = λ [r = s]. a in λ [r = 0]. f g");
    let pair =
    let s =
    let s = load(&format!("{NAT}\nT : Type 0\nT = ℕ\n")).unwrap();
    let s = load(&src).unwrap();
    let s = load(src).unwrap_or_else(|e| panic!("{e}"));
    let short = s.normal_form("d2", BY).unwrap();
    let src = "F : (A : Type 0) → A → [⊤] → A\nF = λ A y. λ [⊤]. y\n\n\
    let trust = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let ty = "(A : Type 0) → (a : A) → (r : 𝕀) → (s : 𝕀) → (([r = s] → A) → A) → [r = 0] → A";
    let ty = "(K : 𝔽 → B) (i j : 𝕀) (α : 𝔽) → B";
    load(&format!(
    Ok(s)
    s.load(src)?;
    s.load_trusted(NAT, trust).unwrap();
    src += "d0 = λ K (i j : 𝕀) (α : 𝔽). K α\n\n";
    }
    }
    }
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Normal forms of the definitions of core texts.
/// `λ [φ].` binds its proof under the spelling `*`, which the printer cannot rename. So a binder whose hint
/// A label cannot be renamed, nor can the `*` of a `λ [φ].`, so it hides whatever else is spelled like it. What
/// for 0.
/// is `*`, in a term that holds a `λ [φ].`, is printed under another name (`*'`), as a binder is whose hint
/// is a label of the term. A variable that means the outer binder then reads back as that binder.
/// is meant past it is printed with a mark that says how many to pass over, and reads back as that.
/// The case tried: `[r = s]` is made outside `λ [r = 0]` and read back inside it, where `r` stands
const BY: Normalizes = normal_form_of_a_core_definition;
const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
fn a_binder_hinted_like_the_proof_is_not_hidden_by_it() {
fn a_cofibration_that_shares_meets_the_limit_before_it_is_written_out() {
fn a_name_that_is_hidden_is_printed_with_a_mark() {
fn a_normal_form_is_its_own_normal_form() {
fn everything_is_unfolded() {
fn load(src: &str) -> Result<antt_text::Session, antt_text::FrontError> {
fn session() -> antt_text::Session {
fn the_kernel_confirms_the_value_and_nothing_else() {
fn what_came_in_on_trust_computes() {
use antt_terms::{Globals, StackBudget};
use antt_text::session::Normalizes;
use crate::session::{kernel::core_session_over, normal_form_of_a_core_definition};
}
}
}
}
}
}
}
}
}
