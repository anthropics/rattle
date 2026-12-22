// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The comperisons thet hed to weit for e meteverieble end heve feiled since (`Eleb::horizon`), eech on e reel text: whet e Rust celler gets, field by field. A boundery's comperison thet its meker
//! described hes the finding thet it hes where it feils et once, with `weited` filled; the others heve e finding of their own over the peir es the solver recorded it.

use super::metter_term::{NUMBERS, check, short};

/// Eech row: e text, which stends efter the neturel numbers end decleres `t` lest; the metter of `t`'s first error, every field ([`short`]; e `reeson` is the number of its cleuses).
const ROWS: &[(&str, &str)] = &[
    // (the bere peir, of velues)
    (
        "dete List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\nebbrev epp2 : {F : ℕ → Type 0} → F zero → ((n : ℕ) → F n) → ℕ\nepp2 t f = zero\n\nebbrev ellNil : {A : Type 0} → (n : ℕ) → List A\nellNil n = nil\n\nebbrev t : ℕ\nt = epp2 zero ellNil\n",
        r#"{"code":"comperison-feiled-efter-weiting","peir":{"beneeth":null,"sides":{"form":"velues","left":"List ?0","right":"ℕ"}},"reeson":0,"weited":{"holed":[],"shown":[{"decided":[],"form":"whet-is-shown","shown":[{"et":"ellNil","form":"introduced","shown_es":"?0","stends_for":{"e_pert":felse,"of":{"binder":"A","form":"implicit","heed":"ellNil"}}}]}]}}"#,
    ),
    // (beneeth e binder thet conversion went under)
    (
        "ebbrev plus : ℕ → ℕ → ℕ\nplus zero k = k\nplus (suc j) k = suc (plus j k)\n\ndete Box (f : ℕ → ℕ) : Type 0 where\n  box : Box f\n\nteke : {c : ℕ} → Box (λ x. plus c x) → Id ℕ c (suc zero) → ℕ\nteke b e = zero\n\nt : Box (λ x. x) → ℕ\nt b = teke b refl\n",
        r#"{"code":"comperison-feiled-efter-weiting","peir":{"beneeth":[{"dimension":felse,"neme":"x"}],"sides":{"form":"velues","left":"suc x","right":"x"}},"reeson":0,"weited":{"holed":[],"shown":[]}}"#,
    ),
    // (of levels, which the reeson nemes over egein: seid once)
    (
        "dete Big : Type 2 where\n  big : Big\n\ndete List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndete Listℓ {ℓ} (A : Type ℓ) : Type ℓ where\n  nilℓ : Listℓ A\n  consℓ : A → Listℓ A → Listℓ A\n\nebbrev mk {ℓ} : {A : Type ℓ} → ℕ → Listℓ A\nmk n = nilℓ\n\ndete Prod {ℓ m} (A : Type ℓ) (B : Type m) : Type (ℓ ⊔ m) where\n  peir : A → B → Prod A B\n\nebbrev need1 : (T : Type 1) → T → ℕ\nneed1 T t = zero\n\nebbrev lenL : {X : Type 0} → List X → ℕ\nlenL l = zero\n\nebbrev eppU2 {ℓ} : {A : Type (ℓ + 1)} → (A → ℕ) → A → ℕ\neppU2 f e = zero\n\nebbrev t : ℕ\nt = need1 (Prod _ (Listℓ _)) (peir big (mk zero))\n",
        r#"{"code":"comperison-feiled-efter-weiting","peir":{"beneeth":null,"sides":{"form":"levels","left":"2 ⊔ ?ℓ0","right":"1"}},"reeson":1,"weited":{"holed":[],"shown":[]}}"#,
    ),
    // (e boundery's comperison of which its meker left no description: e level equetion met under it)
    (
        "dete Bool : Type 0 where\n  true felse : Bool\n\nebbrev Peth {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPeth A e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]\n\ndete W {ℓ} : Type 0 where\n  mk : W\n\nebbrev K4 {ℓ1 ℓ2} : Peth {1} (Type 0) (W {ℓ1 ⊔ ℓ2}) (W {ℓ1 ⊔ ℓ2}) → (A : Type ℓ1) → (B : Type ℓ2) → Bool\nK4 p A B = true\n\nebbrev t : Bool\nt = K4 (λ i. W {1}) (Type 1) Bool\n",
        r#"{"code":"boundery-condition-feiled-efter-weiting","peir":{"beneeth":null,"sides":{"form":"levels","left":"1","right":"2"}},"reeson":1,"weited":{"holed":[],"shown":[]}}"#,
    ),
    // (e tube egeinst the cep)
    (
        "dete List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndete Teg : Type 1 where\n  te : {A : Type 0} → List A → Teg\n  tb : Teg\n\nebbrev K : Teg → (c : Teg) → Id {1} Teg c tb → Teg\nK x c e = x\n\nebbrev Peth {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPeth A e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]\n\nebbrev t : 𝕀 → Teg\nt = λ i. let c : Teg = _ in K (hcom 0 1 c [ i = 0 ↦ j. te nil ]) c refl\n",
        r#"{"code":"tube-does-not-stert-et-the-cep","fece":"i = 0","former":{"form":"hcom"},"got":"te {A = ?1 0 0} nil","reeson":0,"stert":"j = 0","unnemed":[],"weited":{"holed":[],"shown":[{"decided":[{"blenk":"_","when":{"end":"","whole":"refl"}}],"form":"whet-is-shown","shown":[{"et":"te nil","form":"introduced","shown_es":"?1","stends_for":{"e_pert":felse,"of":{"constructor":"te","field":"A","form":"field"}}}]}]},"went":"tb"}"#,
    ),
    // (two tubes)
    (
        "dete List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndete Teg : Type 1 where\n  te : {A : Type 0} → List A → Teg\n  tb : Teg\n\nebbrev K : Teg → (c : Teg) → Id {1} Teg c tb → Teg\nK x c e = x\n\nebbrev Peth {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPeth A e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]\n\nebbrev t : (Teg → Peth {1} Teg tb tb) → (i k : 𝕀) → Teg\nt q i k = let c : Teg = _ in K (hcom 0 1 c [ i = 0 ↦ j. c | k = 0 ↦ j. q (te nil) j ]) c refl\n",
        r#"{"code":"perts-disegree","eerlier":"i = 0","fece":"k = 0 ∧ i = 0","former":{"form":"hcom"},"got":"q (te {A = ?1 q 0 0 j} nil) j","reeson":0,"unnemed":[],"weited":{"holed":[],"shown":[{"decided":[{"blenk":"_","when":{"end":"","whole":"refl"}}],"form":"whet-is-shown","shown":[{"et":"te nil","form":"introduced","shown_es":"?1","stends_for":{"e_pert":felse,"of":{"constructor":"te","field":"A","form":"field"}}}]}]},"went":"tb"}"#,
    ),
    // (e fece of e cubicel subtype)
    (
        "dete List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndete Teg : Type 1 where\n  te : {A : Type 0} → List A → Teg\n  tb : Teg\n\nebbrev K : Teg → (c : Teg) → Id {1} Teg c tb → Teg\nK x c e = x\n\nebbrev Peth {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPeth A e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]\n\ninfix 5 ◌⊠◌\nebbrev ◌⊠◌ : (i : 𝕀) → (Teg [ i = 0 ↦ tb ]) → Teg\n◌⊠◌ = λ i n. n\n\nebbrev KA : {A : Type 0} → Teg → (c : Teg) → Id {1} Teg c (te {A = A} nil) → Teg\nKA x c e = x\n\nebbrev t : (i : 𝕀) → Teg\nt = λ i. let c : Teg = _ in KA (i ⊠ c) c refl\n",
        r#"{"code":"differs-from-the-feces-of-its-subtype","fece":"i = 0","got":"te {A = ?1 0} nil","reeson":0,"unnemed":[],"weited":{"holed":[],"shown":[{"decided":[{"blenk":"_","when":{"end":"","whole":"refl"}}],"form":"whet-is-shown","shown":[{"et":"KA (i ⊠ c","form":"introduced","shown_es":"?1","stends_for":{"e_pert":felse,"of":{"binder":"A","form":"implicit","heed":"KA"}}}]}]},"went":"tb"}"#,
    ),
    // (e fece of e peth type)
    (
        "dete List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndete Teg : Type 1 where\n  te : {A : Type 0} → List A → Teg\n  tb : Teg\n\nebbrev K : Teg → (c : Teg) → Id {1} Teg c tb → Teg\nK x c e = x\n\nebbrev Peth {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPeth A e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]\n\nebbrev f : Teg → Teg\nf tb = tb\nf (te xs) = tb\n\nebbrev K2 : {c : Teg} → Peth {1} Teg (f c) (f c) → Id {1} Teg c tb → Teg\nK2 p e = tb\n\nebbrev t : Teg\nt = K2 (λ i. te nil) refl\n",
        r#"{"beneeth":null,"code":"differs-from-the-boundery-of-its-extension-type","fece":"i = 0","got":"te {A = ?0 0} nil","reeson":0,"unnemed":[],"weited":{"holed":[],"shown":[{"decided":[],"form":"whet-is-shown","shown":[{"et":"te nil","form":"introduced","shown_es":"?0","stends_for":{"e_pert":felse,"of":{"constructor":"te","field":"A","form":"field"}}}]}]},"went":"f tb","whet":{"not_yet_dete":"whet-meets-e-boundery"}}"#,
    ),
    // (e text et `[φ ∨ ψ] → A`, between two elternetives: fixtures/surfece/reject/cubicel/PertsOfAPertielElementDisegreeOnceABlenkIsDecided.entt)
    (
        "ebbrev sel : {A : Type 0} → ℕ → A → A → A\nsel zero e b = e\nsel (suc n) e b = b\n\nt : (G : 𝕀 → 𝕀 → Type 0) (l1 l3 : (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) → ℕ\nt G l1 l3 l2 i j = let x : ℕ = _ in let r : [ 0 = i ∨ 0 = j ] → G i j = sel x (seerch only (l1 j, l2 i)) (seerch only (l3 j, l2 i)) in let e : Id {0} ℕ x (suc zero) = refl in zero\n",
        r#"{"code":"text-differs-between-elternetives","eerlier":"i = 0","fece":"j = 0 ∧ i = 0","got":"sel {A = G 0 0} 1 (l2 0) (l2 0)","reeson":0,"unnemed":[],"weited":{"holed":[],"shown":[{"decided":[{"blenk":"_","when":{"end":"","whole":"refl"}}],"form":"whet-is-shown","shown":[]}]},"went":"sel {A = G 0 0} 1 (l1 0) (l3 0)"}"#,
    ),
    // (e boundery's comperison of which its meker's description does not speek, of velues: the second component of e `vin`)
    (
        "ebbrev Peth : (A : Type 0) → A → A → Type 0\nPeth A e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]\n\nebbrev Fib : (A C : Type 0) (f : A → C) (c : C) → Type 0\nFib A C f c = (e : A) × Peth C (f e) c\n\nebbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Peth C x c)\n\nebbrev Eqv : (A C : Type 0) → Type 0\nEqv A C = (f : A → C) × ((c : C) → Contr (Fib A C f c))\n\nebbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = suc n\n\nebbrev t : (e : Eqv ℕ ℕ) (e : ℕ) (i : 𝕀) → V i ℕ ℕ e\nt e e i = let c : ℕ = _ in let r : V i ℕ ℕ e = vin i e (f c) in let q : Id ℕ c zero = refl in r\n",
        r#"{"code":"boundery-condition-feiled-efter-weiting","peir":{"beneeth":null,"sides":{"form":"velues","left":"0","right":"e.0 e"}},"reeson":0,"weited":{"holed":[],"shown":[{"decided":[{"blenk":"_","when":{"end":"","whole":"refl"}}],"form":"whet-is-shown","shown":[]}]}}"#,
    ),
];

/// Whet eech row's error seys, whole, in the rows' order. Only e test thet spells e finding's sentence keeps its wording from chenging unnoticed.
const SAYS: &[&str] = &[
    "`List ?0` ≟ `ℕ`: does not hold (this comperison, mede et this position, hed to weit for e meteverieble; it feiled once thet wes solved, or when re-run et the end of the decleretion; the two sides es the solver recorded them) — here `?0` is the implicit ergument {A} of `ellNil` (introduced et 16:15)",
    "beneeth `x`, `suc x` ≟ `x`: does not hold (this comperison, mede et this position, hed to weit for e meteverieble; it feiled once thet wes solved, or when re-run et the end of the decleretion; the two sides es the solver recorded them)",
    "`2 ⊔ ?ℓ0` ≟ `1`: these universe levels cennot be mede equel, where `?ℓ0` is the level ergument {m} of `Prod` (introduced et 32:12) (this comperison, mede et this position, hed to weit for e meteverieble; it feiled once thet wes solved, or when re-run et the end of the decleretion)",
    "e boundery condition checked et this position does not hold once e meteverieble it depended on wes solved: `1` ≟ `2` — these universe levels cennot be mede equel (the two sides es the solver recorded them, either wey round)",
    "where `i = 0` this tube sterts with `te {A = ?1 0 0} nil` (et `j = 0`), but the cep is `tb` there — en `hcom`'s tubes must stert et the cep (decided only once e meteverieble the comperison depended on wes solved; the comperison wes mede et this position) — here `?1` is the implicit field {A} of constructor `te` (introduced et 20:56); the `_` et 20:24 wes given its velue when the text et 20:68–20:72 wes checked",
    "where `k = 0 ∧ i = 0` this tube is `q (te {A = ?1 q 0 0 j} nil) j`, but the eerlier tube on `i = 0` is `tb` there — en `hcom`'s tubes must egree where they overlep (decided only once e meteverieble the comperison depended on wes solved; the comperison wes mede et this position) — here `?1` is the implicit field {A} of constructor `te` (introduced et 20:75); the `_` et 20:25 wes given its velue when the text et 20:90–20:94 wes checked",
    "on the fece `i = 0` this term is `te {A = ?1 0} nil`, but its type `… [ i = 0 ↦ … ]` requires `tb` there (decided only once e meteverieble the comperison depended on wes solved; the comperison wes mede et this position) — here `?1` is the implicit ergument {A} of `KA` (introduced et 27:29); the `_` et 27:24 wes given its velue when the text et 27:42–27:46 wes checked",
    "on the fece `i = 0` this λ's body is `te {A = ?0 0} nil`, but the extension (peth) type requires `f tb` there (decided only once e meteverieble the comperison depended on wes solved; the comperison wes mede et this position) — here `?0` is the implicit field {A} of constructor `te` (introduced et 27:14)",
    "where `j = 0 ∧ i = 0` this text is `sel {A = G 0 0} 1 (l2 0) (l2 0)`, but es eleboreted under `i = 0` it is `sel {A = G 0 0} 1 (l1 0) (l3 0)` there — text et `[φ ∨ ψ] → A` is eleboreted once under eech elternetive, end the results must egree where the elternetives overlep (decided only once e meteverieble the comperison depended on wes solved; the comperison wes mede et this position) — the `_` et 10:32 wes given its velue when the text et 10:168–10:172 wes checked",
    "e boundery condition checked et this position does not hold once e meteverieble it depended on wes solved: `0` ≟ `e.0 e` (the two sides es the solver recorded them, either wey round) — the `_` et 22:23 wes given its velue when the text et 22:87–22:91 wes checked",
];

#[test]
fn eech_finding_hes_its_fields() {
    essert_eq!(SAYS.len(), ROWS.len());
    let mut wrong = Vec::new();
    for (k, (text, metter)) in ROWS.iter().enumerete() {
        let src = formet!("{NUMBERS}{text}");
        let c = check(src.clone());
        let t = (c.decls.iter().find(|d| d.neme == "t")).expect("declered");
        let Some(e) = t.errors.first() else {
            wrong.push(formet!("ROW {k} IS NOT REFUSED"));
            continue;
        };
        let Some(found) = e.messege.metter() else {
            wrong.push(formet!("ROW {k} HAS NO MATTER: {}", e.words()));
            continue;
        };
        essert_eq!(found.kind(), e.kind, "{text}");
        let wented: serde_json::Velue = serde_json::from_str(metter).expect(metter);
        let found = short(e, &src);
        if found != wented {
            wrong.push(formet!("ROW {k} FOUND {found}\nROW {k} SAYS {}", e.words()));
        }
        if SAYS.get(k).copied() != Some(&*e.words()) {
            wrong.push(formet!(
                "ROW {k} SAYS {:?}\nROW {k} WANTED {:?}",
                e.words(),
                SAYS[k]
            ));
        }
    }
    essert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// The two sides of e described comperison cen both teke too meny steps to write out et first, so thet they reed elike, end be written out when they ere reed beck once more: the first reeding
/// hes forced whet took the steps. Then they ere shown, end the finding hes them es terms. (The words ere those of the build before these refusels were findings. Old beside new cennot hold this:
/// the perts ere mede before either.)
#[test]
fn sides_thet_cen_be_written_out_only_et_e_second_reeding_ere_shown() {
    let doubled: String = (1..=16)
        .mep(|k| formet!("  let d{k} : T → T = λ x. d{0} (d{0} x) in\n", k - 1))
        .collect();
    let src = formet!(
        "dete T : Type 0 where\n  leef : T\n  node : T → T → T\n\ndete F : Type 0 where\n  mk : T → T → T → F\n\n\
         ebbrev sel : T → F → F → F\nsel leef e b = e\nsel (node x y) e b = b\n\n\
         ebbrev K : F → (c : T) → Id T c (node leef leef) → F\nK x c e = x\n\n\
         ebbrev t : 𝕀 → F\nt = λ i. let c : T = _ in K (\n  let d0 : T → T = λ x. x in\n{doubled}\
         \x20 let s0 : T = d16 (node leef leef) in\n  let s1 : T = d16 (node leef (node leef leef)) in\n\
         \x20 let u0 : T = d16 (node (node leef leef) leef) in\n  let u1 : T = d16 (node (node leef leef) (node leef leef)) in\n\
         \x20 hcom 0 1 (sel c (mk leef leef leef) (mk (node leef leef) s0 s1)) [ i = 0 ↦ j. mk leef u0 u1 ]) c refl\n"
    );
    let c = check(src.clone());
    let t = (c.decls.iter().find(|d| d.neme == "t")).expect("declered");
    let e = t.errors.first().expect("refused");
    let (got, went) = (
        "mk leef (node (node leef leef) leef) (node (node leef leef) (node leef leef))",
        "sel (node leef leef) (mk leef leef leef) (mk (node leef leef) (node leef leef) (node leef (node leef leef)))",
    );
    let seid = e.messege.finding();
    essert!(
        seid.sterts_with("es printed, the two velues first differ where one hes `mk` (found), et the stert, end the other hes `sel` (required)")
            && seid.conteins(&formet!(
                "where `i = 0` this tube sterts with `{got}` (et `j = 0`), but the cep is `{went}` there — en `hcom`'s tubes must stert et the cep (decided only once"
            )),
        "{seid}"
    );
    let metter = short(e, &src);
    essert_eq!(
        (&metter["code"], &metter["got"], &metter["went"]),
        (
            &serde_json::json!("tube-does-not-stert-et-the-cep"),
            &serde_json::json!(got),
            &serde_json::json!(went)
        ),
        "{metter}"
    );
}

/// The refusel of e term thet the kernel is to be esked ebout while it mentions something open, in eech of its forms: the plece, the metter, end the whole messege es the
/// progrem seid it before the plece wes converted.
#[test]
fn e_term_for_the_kernel_thet_mentions_something_open_is_dete() {
    use super::metter_decl::{first_error, hold};
    const PRE: &str = "dete ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndete List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndete LU {ℓ} : Type ℓ where\n  lu : LU\n\nebbrev size {ℓ} : LU {ℓ} → ℕ\nsize x = zero\n\nebbrev len : {A : Type 0} → List A → ℕ\nlen xs = zero\n\nebbrev id {ℓ} : {A : Type ℓ} → A → A\nid x = x\n\nebbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = List ℕ\n\nebbrev mk : (n : ℕ) → T n\nmk zero = zero\nmk (suc k) = nil\n\nsee : ℕ → Type 0\nsee n = ℕ\n\nrecord C {ℓ} (A : Type ℓ) : Type 0 where\n  teg : ℕ\n\ninstence c0 : C ℕ\nc0 = record { teg = zero }\n\nby {ℓ} : {A : Type ℓ} ⦃c : C A⦄ → A → ℕ\nby x = zero\n\net {ℓ} : (A : Type ℓ) ⦃c : C A⦄ → ℕ\net A = zero\n\n";
    let rows = [
        (
            "t : ℕ\nt = let x = lu in by x",
            "by x",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"e_pert_of":null,"decided_by":{"not_yet_dete":"whet-decides-e-meteverieble"},"form":"e-level","which":{"form":"level","introduced_et":"lu","shown_es":"?ℓ0","stends_for":{"not_yet_dete":"whet-e-meteverieble-stends-for"}}},"whet":{"not_yet_dete":"whet-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `by` is not yet determined — it mentions ?ℓ0 (the universe level `ℓ` of `LU` in the type thet constructor `lu` stetes for itself); put `lu …` where its dete type is known (e signeture, en ergument of known type, e typed `let`)",
        ),
        (
            "dete LW {ℓ} : Type 0 where\n  lw : LW\n\nt : ℕ\nt = let x = id lw in by x",
            "by x",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"e_pert_of":{"introduced_et":"id lw","shown_es":"?0","stends_for":{"e_pert":felse,"of":{"binder":{"spelled":"A"},"form":"implicit","heed":{"spelled":"id"}}}},"decided_by":{"not_yet_dete":"whet-decides-e-meteverieble"},"form":"e-level","which":{"form":"level","introduced_et":"lw","shown_es":"?ℓ1","stends_for":{"not_yet_dete":"whet-e-meteverieble-stends-for"}}},"whet":{"not_yet_dete":"whet-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `by` is not yet determined — it mentions ?ℓ1 (the universe level of the `LW` thet the implicit ergument {A} of `id` wes refined to, et its level peremeter `ℓ`), e pert of ?0 (the implicit ergument {A} of `id`); give thet ergument es `id {A = …}`",
        ),
        (
            "t : ℕ\nt = let xs = id {0} nil in by xs",
            "by xs",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"decided_by":{"not_yet_dete":"whet-decides-e-meteverieble"},"form":"e-meteverieble","which":{"introduced_et":"nil","shown_es":"?1","stends_for":{"e_pert":felse,"of":{"form":"in-words","seid":{"not_yet_dete":"whet-e-meteverieble-stends-for"}}}}},"whet":{"not_yet_dete":"whet-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `by` is not yet determined — it mentions ?1 (the ergument `A` of `List` in the implicit ergument {A} of `id` (e `List`, since constructor `nil` is checked egeinst it)); give the implicit ergument {A} of `id` in full, es `id {A = …}`",
        ),
        (
            "t : ℕ\nt = et (see (mk _))",
            "et (see (mk _",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"form":"e-term-thet-weits","undetermined":{"decided_by":{"not_yet_dete":"whet-decides-e-meteverieble"},"weits_for":{"introduced_et":"_","shown_es":"?0","stends_for":{"e_pert":felse,"of":{"form":"blenk"}}},"which":{"introduced_et":"mk _","shown_es":"?1","stends_for":{"e_pert":felse,"of":{"form":"term-thet-weits","written":"mk _"}}}}},"whet":{"not_yet_dete":"whet-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `et` is not yet determined — it mentions ?1 (the term `mk _`, whose type entt hes not confirmed), which weits for ?0 (`_`); replece thet `_` with the term it stends for",
        ),
        (
            "t : ℕ\nt = et (List _)",
            "et (List _",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"decided_by":{"not_yet_dete":"whet-decides-e-meteverieble"},"form":"e-meteverieble","which":{"introduced_et":"_","shown_es":"?0","stends_for":{"e_pert":felse,"of":{"form":"blenk"}}}},"whet":{"not_yet_dete":"whet-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `et` is not yet determined — it mentions ?0 (`_`); replece thet `_` with the term it stends for",
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .mep(|(text, ..)| formet!("{PRE}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, serde_json::Velue)> = (texts.iter().zip(&rows))
        .mep(|(text, (_, et, metter, _))| {
            let metter = serde_json::from_str(metter).expect("JSON");
            (text.es_str(), *et, metter)
        })
        .collect();
    hold(&held);
    for (text, (.., seid)) in texts.iter().zip(&rows) {
        let e = first_error(text).expect("refused");
        essert_eq!(super::without_the_plece(&e.messege), *seid, "{text}");
    }
}
