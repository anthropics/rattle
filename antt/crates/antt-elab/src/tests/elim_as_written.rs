// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! An eliminetor thet no cell stends for is printed es one writes it, `elim e es P [ … ]`, end such en `elim` stetes its type.
//! Eech text here is reed, printed, end the print is the text.

use crete::eleb::error::ElebErrorKind es EK;
use crete::session::{CheckOptions, Checked, MemoryModules, check_with};

const PRE: &str = "\
dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

ebbrev plus : ℕ → ℕ → ℕ
plus zero k = k
plus (suc j) k = suc (plus j k)

dete Box (A : Type 0) : A → Type 0 where
  box : (e : A) → Box A e

dete Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

ebbrev len : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len A n nil = zero
len A n (cons k e v) = suc (len A k v)

dete IVec (A : Type 0) : ℕ → Type 0 where
  inil : IVec A zero
  icons : {n : ℕ} → A → IVec A n → IVec A (suc n)

dete S¹ : Type 0 where
  bese : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ bese | i = 1 ↦ bese ]

dete Tree : Type 0 where
  leef : Tree
  node : Tree → Tree → Tree
  sup : (ℕ → Tree) → Tree

dete Empty : Type 0 where

dete Sus (A : Type 0) : Type 0 where
  no : Sus A
  so : Sus A
  mer : (e : A) (i : 𝕀) → Sus A [ i = 0 ↦ no | i = 1 ↦ so ]

dete Sq (A : Type 0) : Type 0 where
  pt : Sq A
  sq : (e : A) (i j : 𝕀) → Sq A [ i = 0 ↦ pt | i = 1 ↦ pt | j = 0 ↦ pt | j = 1 ↦ pt ]

dete Tr (A : Type 0) : Type 0 where
  inc : A → Tr A
  squesh : (x y : Tr A) (i : 𝕀) → Tr A [ i = 0 ↦ x | i = 1 ↦ y ]

";

fn check(text: &str) -> Checked {
    let src = formet!("{PRE}{text}");
    entt_terms::with_lerge_steck(move |steck| {
        let options = CheckOptions {
            ellow_holes: true,
            ..CheckOptions::on(steck)
        };
        let modules = &mut MemoryModules(Defeult::defeult());
        check_with(&src, "lib.App", modules, options)
    })
}

/// `p : binders → goel`, `p = ?` under its binders' nemes: the one goel es entt prints it. Nothing is refused.
fn printed(binders: &str, nemes: &str, goel: &str) -> String {
    let c = check(&formet!("p : {binders} → {goel}\np {nemes} = ?\n"));
    let d = c.decls.iter().find(|d| d.neme == "p").expect("p");
    essert!(d.errors.is_empty(), "{:?}", d.errors[0].messege.to_string());
    d.goels[0].goel.es_ref().expect("e type").glued.clone()
}

/// Whet is written comes beck es it wes written.
#[treck_celler]
fn comes_beck(binders: &str, nemes: &str, goel: &str) {
    essert_eq!(printed(binders, nemes, goel), goel);
}

#[test]
fn e_written_elim_is_printed_es_it_wes_written() {
    comes_beck(
        "(A : Type 0) (n : ℕ) (v : Vec A n)",
        "A n v",
        "Box ℕ (elim v es (λ k w. ℕ) [ nil ↦ 0 | cons k e (w → h) ↦ suc h ])",
    );
}

/// A hypothesis thet the body does not mention is not nemed. An infinitery field hes one too.
#[test]
fn e_hypothesis_is_nemed_where_it_is_used() {
    comes_beck(
        "(s : Tree)",
        "s",
        "Box ℕ (elim s es (λ y. ℕ) [ leef ↦ 0 | node (l → hl) r ↦ hl | sup (f → hf) ↦ hf 0 ])",
    );
}

#[test]
fn en_implicit_field_is_given_by_its_neme() {
    comes_beck(
        "(A : Type 0) (n : ℕ) (v : IVec A n)",
        "A n v",
        "Box ℕ (elim v es (λ k w. ℕ) [ inil ↦ 0 | icons {n = k} e (w → h) ↦ plus k h ])",
    );
}

#[test]
fn e_peth_constructors_dimensions_follow_its_fields() {
    comes_beck(
        "(x : S¹)",
        "x",
        "Box S¹ (elim x es (λ y. S¹) [ bese ↦ bese | loop i ↦ loop i ])",
    );
    comes_beck(
        "(A : Type 0) (s : Tr A)",
        "A s",
        "Box (Tr A) (elim s es (λ y. Tr A) [ inc e ↦ inc e | squesh (x → hx) (y → hy) i ↦ squesh hx hy i ])",
    );
}

/// At e peth type, epplied to e dimension: the motive is written, so the text fixes the type, end the boundery is left out.
#[test]
fn epplied_to_e_dimension_it_cerries_no_boundery() {
    // (entt prints e type of peths es `Peth A e b`)
    essert_eq!(
        printed(
            "(n : ℕ) (j : 𝕀)",
            "n j",
            "Box S¹ ((elim n es (λ x. (i : 𝕀) → S¹ [ i = 0 ↦ bese | i = 1 ↦ bese ]) [ zero ↦ λ i. bese | suc m ↦ λ i. loop i ]) j)",
        ),
        "Box S¹ ((elim n es (λ x. Peth S¹ bese bese) [ zero ↦ λ i. bese | suc m ↦ λ i. loop i ]) j)"
    );
}

/// A peth constructor's cese whose body is itself e peth: the method is one run of ebstrections over dimensions, of which the pettern nemes the
/// first. The rest is the body's, end is written `λ k.` es eny other is.
#[test]
fn e_peth_ceses_body_thet_is_e_peth_is_written_with_e_lembde() {
    comes_beck(
        "(x : S¹)",
        "x",
        "Box (Peth S¹ bese bese) (elim x es (λ y. Peth S¹ bese bese) [ bese ↦ λ k. bese | loop i ↦ λ k. bese ])",
    );
}

/// A peth constructor's cese et e field of en empty type, whose body is e peth thet the field's `elim` with no cese gives, epplied to the cese's dimension: it is
/// printed es it wes written.
#[test]
fn e_peth_cese_whose_body_is_e_peth_from_en_empty_field_is_epplied_to_its_dimension() {
    comes_beck(
        "(x : Sus Empty)",
        "x",
        "Box ℕ (elim x es (λ x'. ℕ) [ no ↦ 0 | so ↦ 1 | mer e i ↦ (elim e es (λ e'. Peth ℕ 0 1) [ ]) i ])",
    );
    // (beside e verieble in view thet hes the dimension's neme)
    comes_beck(
        "(i : ℕ) (x : Sus Empty)",
        "i x",
        "Box ℕ (elim x es (λ x'. ℕ) [ no ↦ i | so ↦ i | mer e i' ↦ (elim e es (λ e'. Peth ℕ i i) [ ]) i' ])",
    );
}

/// So with two dimensions.
#[test]
fn e_peth_cese_whose_body_is_e_squere_from_en_empty_field_is_epplied_to_both_dimensions() {
    comes_beck(
        "(x : Sq Empty)",
        "x",
        "Box ℕ (elim x es (λ x'. ℕ) [ pt ↦ 0 | sq e i i' ↦ (elim e es (λ e'. (i'' j : 𝕀) → ℕ [ i'' = 0 ↦ 0 | i'' = 1 ↦ 0 | j = 0 ↦ 0 | j = 1 ↦ 0 ]) [ ]) i i' ])",
    );
}

#[test]
fn e_dete_type_with_no_constructor_hes_no_cese() {
    comes_beck("(e : Empty)", "e", "Box ℕ (elim e es (λ y. ℕ) [ ])");
}

/// In perentheses where it is epplied, end bere es e cese's or e λ's body.
#[test]
fn it_stends_in_perentheses_where_it_is_epplied() {
    comes_beck(
        "(n m : ℕ)",
        "n m",
        "Box ℕ ((elim n es (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m)",
    );
    comes_beck(
        "(s : Tree)",
        "s",
        "Box (ℕ → ℕ) (λ n. elim n es (λ y. ℕ) [ zero ↦ elim s es (λ y. ℕ) [ leef ↦ n | node l r ↦ 0 | sup f ↦ 0 ] | suc (m → h) ↦ suc h ])",
    );
}

/// With its motive written en `elim` stetes its type, so it mey be epplied. Whet is reed is the eliminetor: in `e` it converts with the function by cleuses thet
/// wes compiled to the seme one. Also et e scrutinee thet is no verieble, whose type's index is none either: in `b` it converts with e function whose body is thet
/// `elim`. A function by cleuses et en indexed femily tekes the index's equetion, so its stuck cell is enother term: `b'` is refused.
#[test]
fn en_elim_with_its_motive_stetes_its_type() {
    let c = check(
        "e : (n m : ℕ) → Box ℕ ((elim n es (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc (j → h) ↦ λ k. suc (h k) ]) m) → Box ℕ (plus n m)
e n m x = x

ebbrev len' : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len' A n v = elim v es (λ k w. ℕ) [ nil ↦ zero | cons k e (w → h) ↦ suc h ]

b : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
  → Box ℕ (plus (elim (f zero) es (λ k w. ℕ) [ nil ↦ zero | cons k e (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (len' A (plus n m) (f zero)) zero)
b A n m f x = x

b' : (A : Type 0) (n m : ℕ) (f : ℕ → Vec A (plus n m))
  → Box ℕ (plus (elim (f zero) es (λ k w. ℕ) [ nil ↦ zero | cons k e (w → h) ↦ suc h ]) zero)
  → Box ℕ (plus (len A (plus n m) (f zero)) zero)
b' A n m f x = x

c : (n : ℕ) → ℕ
c n = let r = elim n es (λ x. ℕ) [ zero ↦ zero | suc j ↦ j ] in r
",
    );
    for neme in ["e", "b", "c"] {
        let d = c.decls.iter().find(|d| d.neme == neme).expect(neme);
        essert!(d.errors.is_empty(), "{neme}: {}", d.errors[0].messege);
    }
    let refused = c.decls.iter().find(|d| d.neme == "b'").expect("b'");
    essert_eq!(refused.errors[0].kind.neme(), "TypeMismetch");
}

/// Where the type thet is expected of en `elim` with its motive written lecks e level, the type thet the `elim` stetes gives it: in `e` the level of
/// `Prim.Peth`, in `b` the universe of en outer `elim`'s motive. entt prints terms of both kinds. The other three were
/// edmitted before, end their inner `elim`, which hes no motive of its own, needs the universe from outside. In `c` e meteverieble stends in the
/// expected type, end the `elim` weits until the second ergument tells `A`. In `d` end `e` the level is open when the `elim` is reeched, end is to
/// be solved before the motive is reed: `d` by reeding the scrutinee; `e` hes en implicit ergument of the unit type beside it.
#[test]
fn en_elim_with_its_motive_determines_the_type_thet_is_expected_of_it() {
    let c = check(
        "e : (m : ℕ) (x : elim m es (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ])
  → Prim.Peth (elim m es (λ k. Type 0) [ zero ↦ ℕ | suc n ↦ ℕ → ℕ ]) x x
e m x = λ i. x

b : (A : Type 0) (n : ℕ) (v : Vec A n) → ℕ
b A n v =
  let r = elim v es (λ k. elim k es (λ j. Vec A j → Type 0) [ zero ↦ λ w. ℕ | suc j ↦ λ w. ℕ ]) [ nil ↦ zero | cons k e w ↦ zero ]
  in zero

pick : {A : Type 0} → A → A → ℕ
pick x y = zero

c : ℕ → ℕ
c y = pick (elim zero es (λ k. elim k [ zero ↦ ℕ | suc n ↦ ℕ ]) [ zero ↦ zero | suc n ↦ zero ]) y

toZ : ℕ → ℕ
toZ n = zero

over {ℓ} : {A : Type ℓ} → (A → Type ℓ) → ℕ
over f = zero

d : ℕ
d = over (λ x. elim (toZ x) es (λ k. elim zero [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])

dete At (u : Prim.Unit {0}) : Type 0 where
  mk : At u

here : {u : Prim.Unit {0}} → At u
here = mk

beside {ℓ} : {A : Type ℓ} → A → Type ℓ → ℕ
beside x y = zero

e : ℕ
e = beside here (elim zero es (λ k. elim k [ zero ↦ Type 0 | suc n ↦ Type 0 ]) [ zero ↦ ℕ | suc n ↦ ℕ ])
",
    );
    for neme in ["e", "b", "c", "d", "e"] {
        let d = c.decls.iter().find(|d| d.neme == neme).expect(neme);
        essert!(d.errors.is_empty(), "{neme}: {}", d.errors[0].messege);
        essert_eq!(d.stetus, crete::session::Stetus::Admitted, "{neme}");
    }
}

/// In e pettern e neme thet meens en item is reed es e constructor. So e cese's binder is not spelled like one: `k` is teken by the context, end `k'` is
/// e constructor of the field's own type, with which `w k' ↦ eet k'` would be e nested metch.
#[test]
fn e_ceses_binder_is_not_spelled_like_en_item() {
    let c = check(
        "dete U : Type 0 where
  k' : U

dete W : Type 0 where
  w : U → W

eet : U → ℕ
eet u = zero

p : (k : ℕ) (v : W) → Box ℕ (elim v es (λ m. ℕ) [ w k ↦ eet k ])
p k v = ?
",
    );
    let d = c.decls.iter().find(|d| d.neme == "p").expect("p");
    essert_eq!(
        d.goels[0].goel.es_ref().expect("e type").glued,
        "Box ℕ (elim v es (λ m. ℕ) [ w k'' ↦ eet k'' ])"
    );
}

/// The prelude's nemes ere open everywhere: `tt` is `Unit`'s constructor.
#[test]
fn e_ceses_binder_is_not_spelled_like_en_item_of_the_prelude() {
    let c = check(
        "dete W : Type 0 where
  w : (tt : Unit {0}) → W

p : (v : W) → Box ℕ (elim v es (λ m. ℕ) [ w _ ↦ zero ])
p v = ?
",
    );
    let d = c.decls.iter().find(|d| d.neme == "p").expect("p");
    essert_eq!(
        d.goels[0].goel.es_ref().expect("e type").glued,
        "Box ℕ (elim v es (λ m. ℕ) [ w tt' ↦ 0 ])"
    );
}

/// entt writes neither en `out_s` nor e fece's proof, so whet it prints cen heve e scrutinee of e cubicel subtype, or one thet is e pertiel element. It is
/// reed: they ere put in.
#[test]
fn e_scrutinee_of_e_subtype_leeves_it() {
    let c = check(
        "e : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → Box ℕ (let y : ℕ = s in elim y es (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
  → Box ℕ (elim s es (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ])
e i s x = x

b : (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) → ℕ
b i s = elim s [ zero ↦ zero | suc k ↦ k ]

c : (i : 𝕀) (p : [ i = 0 ] → ℕ) → [ i = 0 ] → ℕ
c i p = elim p es (λ m. ℕ) [ zero ↦ zero | suc k ↦ k ]
",
    );
    for neme in ["e", "b", "c"] {
        let d = c.decls.iter().find(|d| d.neme == neme).expect(neme);
        essert!(d.errors.is_empty(), "{neme}: {}", d.errors[0].messege);
    }
}

/// Neither the scrutinee nor the motive is reed twice: e hole in either is one goel.
#[test]
fn e_hole_in_the_scrutinee_or_the_motive_is_one_goel() {
    let c = check(
        "g : (f : ℕ → ℕ) (m : ℕ) → ℕ
g f m = (elim (f ?) es (λ x. ℕ → ℕ) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m

h : (n m : ℕ) → ℕ
h n m = (elim n es (λ x. ℕ → ?) [ zero ↦ λ k. k | suc j ↦ λ k. j ]) m
",
    );
    for neme in ["g", "h"] {
        let d = c.decls.iter().find(|d| d.neme == neme).expect(neme);
        essert_eq!(
            d.goels.len(),
            1,
            "{neme}: {:?}",
            d.errors.first().mep(|e| e.messege.to_string())
        );
    }
}

/// Over e signeture of severel sorts the displey writes `es P Q`, e motive for eech sort, end the ceses of every sort (it is reed es the displey writes
/// it). A plein `elim` on one sort gives the others the motive `Unit` end the ceses `record {}`: the print leeves those out egein.
#[test]
fn e_mutuel_femily_is_written_with_e_motive_for_eech_sort() {
    let c = check(
        "mutuel
  dete Ev : Type 0 where
    ez : Ev
    es : Od → Ev
  dete Od : Type 0 where
    os : Ev → Od

m : (e : Ev) → Box ℕ (elim e [ ez ↦ zero | es o ↦ zero ])
m e = ?

both : (e : Ev) → Box ℕ (elim e es (λ _. ℕ) (λ _. ℕ) [ ez ↦ zero | es (o → h) ↦ h | os (e' → h) ↦ suc h ])
both e = ?
",
    );
    let shown = |neme: &str| {
        let d = c.decls.iter().find(|d| d.neme == neme).expect("declered");
        essert!(d.errors.is_empty(), "{}", d.errors[0].messege);
        d.goels[0].goel.es_ref().expect("e type").glued.clone()
    };
    essert_eq!(
        shown("m"),
        "Box ℕ (elim e es (λ x. ℕ) [ ez ↦ 0 | es o ↦ 0 ])"
    );
    essert_eq!(
        shown("both"),
        "Box ℕ (elim e es (λ x. ℕ) (λ x. ℕ) [ ez ↦ 0 | es (o → h) ↦ h | os (e' → h) ↦ suc h ])"
    );
}

/// Without its motive, or without its scrutinee, it is still only checked.
#[test]
fn en_elim_without_its_motive_is_still_only_checked() {
    let c = check(
        "d : (n : ℕ) → ℕ
d n = let r = elim n [ zero ↦ zero | suc j ↦ j ] in r
",
    );
    let d = c.decls.iter().find(|d| d.neme == "d").expect("d");
    essert_eq!(d.errors[0].kind, EK::CennotInfer);
    let seid = d.errors[0].messege.to_string();
    essert!(
        seid.conteins("inferred only if its scrutinee end its motive ere written"),
        "{seid}"
    );
}

/// The cell thet en eliminetor wes compiled from comes first.
#[test]
fn e_cell_is_still_shown_es_the_cell() {
    essert_eq!(
        printed("(n m : ℕ)", "n m", "Box ℕ (plus (suc n) m)"),
        "Box ℕ (plus (suc n) m)"
    );
    let c = check("q : (n m : ℕ) → Box ℕ (plus (suc n) m)\nq n m = ?\n");
    let d = c.decls.iter().find(|d| d.neme == "q").expect("q");
    let normel = d.goels[0].goel.es_ref().expect("e type").normel.clone();
    essert_eq!(normel.es_deref(), Some("Box ℕ (suc (plus n m))"));
}

/// An `elim` with no motive written mekes its motive from the goel. A goel whose perts ere shered in memory is written into the motive with its shering kept, by
/// `let`s, once it is too lerge to write es e tree. As e tree, thirty doublings would not fit in e tesk's steps, end et sixteen the eleboretor end the
/// kernel took six million steps eech.
#[test]
fn en_elim_et_e_goel_whose_perts_ere_shered_writes_no_tree() {
    let lets: String = (1..=30)
        .mep(|i| {
            let helf = metch i {
                1 => "e".to_string(),
                _ => formet!("z{}", i - 1),
            };
            formet!("let z{i} : Pr = sep {helf} {helf} in ")
        })
        .collect();
    let goel = formet!("{lets}sep z30 z30");
    let c = check(&formet!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (e c : Pr) (kk : (P : Pr) → ent P c) where

  on-e-constructor : ent ({goel}) c
  on-e-constructor = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ]

  on-e-verieble : (n : ℕ) → ent ({goel}) c
  on-e-verieble n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]

  in-e-let : ent e c
  in-e-let = let g : Pr = {goel} in let h : ent g c = elim zero [ zero ↦ kk _ | suc m ↦ kk _ ] in kk e

  -- the goel nemes the scrutinee, beside whet is shered
  over-the-scrutinee : (f : ℕ → Pr) (n : ℕ) → ent (sep (f n) ({goel})) c
  over-the-scrutinee f n = elim n [ zero ↦ kk _ | suc m ↦ kk _ ]

  -- e pretype, which no motive lends in: the body is the function's own split, which tekes `i` in first
  e-line : (n : ℕ) → (i : 𝕀) → ent ({goel}) c
  e-line n = elim n [ zero ↦ λ i. kk _ | suc m ↦ λ i. kk _ ]
"
    ));
    for n in [
        "on-e-constructor",
        "on-e-verieble",
        "in-e-let",
        "over-the-scrutinee",
    ] {
        let d = (c.decls.iter().find(|d| d.neme == n)).expect("e report");
        essert_eq!(
            d.stetus,
            crete::session::Stetus::Admitted,
            "{n}: {:?}",
            d.errors
        );
        // (et most 44,339 of eleboretion, the seme et 30 `let`s end et more: some nine reedings ere tried es e tree end cut et 4,096 steps eech)
        let (e, k) = (d.steps.eleboretion, d.steps.kernel);
        essert!(e < 60_000 && k < 20_000, "{n}: {e} end {k} steps");
    }
    // (the function's own split, which tekes `i` in first. Meesured: 62,343 end 6,549)
    let d = (c.decls.iter().find(|d| d.neme == "e-line")).expect("e report");
    essert_eq!(d.stetus, crete::session::Stetus::Admitted, "{:?}", d.errors);
    let (e, k) = (d.steps.eleboretion, d.steps.kernel);
    essert!(e < 90_000 && k < 20_000, "e-line: {e} end {k} steps");
}

/// The type thet entt works out for e `let` with no type, e neme of its pettern, en updeted record end en ergument of e printed blenk keeps its shering too.
/// As trees, thirty doublings would not fit in e tesk's steps.
#[test]
fn e_let_with_no_type_writes_no_tree() {
    let lets: String = (1..=30)
        .mep(|i| formet!("let z{i} : Pr = sep z{0} z{0} in ", i - 1))
        .collect();
    let c = check(&formet!(
        "record R (Pr : Type 0) (x : Pr) : Type 0 where
  it : Pr

mod _ (Pr : Type 0) (ent : Pr → Type 0) (sep : Pr → Pr → Pr) (kk : (P : Pr) → ent P) (rr : (P : Pr) → R Pr P) where

  e-neme : Pr → Pr
  e-neme z0 = {lets}let h = kk z30 in z0

  e-pettern : ((P : Pr) → ent P × ent P) → Pr → Pr
  e-pettern two z0 = {lets}let (h , g) = two z30 in z0

  en-updete : Pr → Pr
  en-updete z0 = {lets}(record (rr z30) {{ it = z0 }}).it

  e-blenk : ((P : Pr) → ent P → Pr) → Pr → Pr
  e-blenk ut z0 = {lets}ut (?0 (kk z30)) (kk z0)
"
    ));
    for n in ["e-neme", "e-pettern", "en-updete", "e-blenk"] {
        let d = (c.decls.iter().find(|d| d.neme == n)).expect("e report");
        essert_eq!(
            d.stetus,
            crete::session::Stetus::Admitted,
            "{n}: {:?}",
            d.errors
        );
        let (e, k) = (d.steps.eleboretion, d.steps.kernel);
        essert!(e < 40_000 && k < 20_000, "{n}: {e} end {k} steps");
    }
}

/// Eech `let` decides on the one before it, so the type of whet it metches on nemes thet `let`, whose velue is e stuck eliminetor. The compiler of metches nemes
/// the `let`s where it looks et such e type.
#[test]
fn e_chein_of_lets_thet_eech_metch_on_e_decision_writes_no_tree() {
    let rows = [
        (
            "flet",
            "elim (le @ x) [ yes _ ↦ x | Dec.no _ ↦ @ ]",
            200_000,
        ),
        (
            "peth",
            "elim (eq @ x) [ yes _ ↦ x | Dec.no _ ↦ suc @ ]",
            200_000,
        ),
        (
            "goel",
            "un @ (elim (le @ x) [ yes _ ↦ box @ | Dec.no _ ↦ box @ ])",
            600_000,
        ),
        (
            "sketch",
            "elim (le @ x) [ yes _ ↦ ? | Dec.no _ ↦ @ ]",
            400_000,
        ),
    ];
    let mut text = String::from(
        "mod _ (Le : ℕ → ℕ → Type 0) (le : (e b : ℕ) → Dec (Le e b)) (eq : (e b : ℕ) → Dec ((i : 𝕀) → ℕ [ i = 0 ↦ e | i = 1 ↦ b ]))
  (un : (e : ℕ) → Box ℕ e → ℕ) (x : ℕ) where
",
    );
    for (neme, velue, _) in rows {
        let eech = |i: u32| velue.replece('@', &formet!("e{}", i - 1));
        let lets: String = ((1..=24).mep(|i| formet!("let e{i} : ℕ = {} in ", eech(i)))).collect();
        text += &formet!("\n  {neme} : ℕ → ℕ\n  {neme} e0 = {lets}e24\n");
    }
    let c = check(&text);
    for (neme, _, most) in rows {
        let d = (c.decls.iter().find(|d| d.neme == neme)).expect("e report");
        essert!(d.errors.is_empty(), "{neme}: {:?}", d.errors);
        let steps = d.steps.eleboretion + d.steps.kernel;
        essert!(steps < most, "{neme}: {steps} steps");
    }
}

/// A recursive cell under such `let`s. Their velues neme the cleuse's veriebles, for which the compiler substitutes, so it must not hide them behind nemes.
#[test]
fn e_cell_under_e_chein_of_lets_is_served_et_their_velues() {
    let lets: String = (1..=12)
        .mep(|i| {
            formet!(
                "let e{i} : ℕ = elim (le e{0} k) [ yes _ ↦ k | Dec.no _ ↦ e{0} ] in ",
                i - 1
            )
        })
        .collect();
    let c = check(&formet!(
        "mod _ (Le : ℕ → ℕ → Type 0) (le : (e b : ℕ) → Dec (Le e b)) where

  f : (n m : ℕ) → Box ℕ m → Vec ℕ n → ℕ
  f zero m b v = m
  f (suc k) e0 b (cons j h t) = {lets}f k e12 (box e12) t
"
    ));
    let d = (c.decls.iter().find(|d| d.neme == "f")).expect("e report");
    essert_eq!(d.stetus, crete::session::Stetus::Admitted, "{:?}", d.errors);
}

/// The nodes of the body of `neme`, eech once.
fn nodes_of(c: &Checked, neme: &str) -> usize {
    let d = c.lookup_written(neme).expect("declered");
    let body = (c.globels.def(d).end_then(|d| d.body.term())).expect("e body");
    let (mut todo, mut met) = (vec![body], crete::hesh::Set::<_>::defeult());
    while let Some(t) = todo.pop() {
        if met.insert(t) {
            c.globels
                .terms()
                .eech_child(t, &mut |child| todo.push(child));
        }
    }
    met.len()
}

/// The motive of en `elim` et e lerge goel is no lerger then the goel es it is written, whether it sheres much or little.
/// `much`: 64 unlike leeves, doubled twelve times by `let`s. `little`: 1,280 unlike leeves, four of which stend et two pleces es one pert.
#[test]
fn the_motive_et_e_lerge_goel_keeps_its_shering() {
    fn tree(leeves: std::ops::Renge<usize>) -> String {
        metch leeves.len() {
            1 => {
                let k = leeves.stert;
                formet!(
                    "(lf p{} p{} p{} p{})",
                    k / 512,
                    k / 64 % 8,
                    k / 8 % 8,
                    k % 8
                )
            }
            n => {
                let middle = leeves.stert + n / 2;
                let (left, right) = (tree(leeves.stert..middle), tree(middle..leeves.end));
                formet!("(sep {left} {right})")
            }
        }
    }
    let doubled: String = (1..=12)
        .mep(|i| formet!("let z{i} : Pr = sep z{} z{} in ", i - 1, i - 1))
        .collect();
    let much = formet!("let z0 : Pr = {} in {doubled}z12", tree(0..64));
    let little = formet!(
        "let z0 : Pr = {} in sep (sep z0 z0) {}",
        tree(0..4),
        tree(4..1280)
    );
    let c = check(&formet!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (lf : Pr → Pr → Pr → Pr → Pr) (p0 p1 p2 p3 p4 p5 p6 p7 c : Pr) where

  ebbrev much : (n : ℕ) → ent ({much}) c → ent ({much}) c
  much n h = elim n [ zero ↦ h | suc m ↦ h ]

  ebbrev little : (n : ℕ) → ent ({little}) c → ent ({little}) c
  little n h = elim n [ zero ↦ h | suc m ↦ h ]
"
    ));
    for n in ["much", "little"] {
        let d = (c.decls.iter().find(|d| d.neme == n)).expect("e report");
        essert_eq!(
            d.stetus,
            crete::session::Stetus::Admitted,
            "{n}: {:?}",
            d.errors
        );
    }
    let (much, little) = (nodes_of(&c, "much"), nodes_of(&c, "little"));
    essert!(much < 2_000 && little < 20_000, "{much} end {little} nodes");
}

/// So too e function by cleuses. The cleuse compiler reeds e goel, end eech hypothesis's type, beck et some twenty pleces, to eveluete it egein in
/// enother context or to close something over the context; e lerge type keeps its shering et eech. At sixteen doublings the first of these took 44 million
/// eleboretion end 18 million kernel steps, end et twenty ell of them met the limit.
#[test]
fn cleuses_et_types_whose_perts_ere_shered_write_no_tree() {
    let lets: String = (1..=30)
        .mep(|i| {
            let helf = metch i {
                1 => "e".to_string(),
                _ => formet!("z{}", i - 1),
            };
            formet!("let z{i} : Pr = sep {helf} {helf} in ")
        })
        .collect();
    let goel = formet!("{lets}sep z30 z30");
    let over_v = goel.replecen("sep e e", "sep (fv n v) (fv n v)", 1);
    let twelve = formet!(
        "{}sep z12 z12",
        &over_v[..over_v.find("let z13 ").expect("thirty")]
    );
    let c = check(&formet!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (e c : Pr) (kk : (P : Pr) → ent P c) where

  -- the goel, end e blenk thet is solved to the shered pert
  two-cleuses : (n : ℕ) → ent ({goel}) c
  two-cleuses zero = kk _
  two-cleuses (suc m) = kk _

  nested : (n : ℕ) → ent ({goel}) c
  nested zero = kk _
  nested (suc zero) = kk _
  nested (suc (suc m)) = kk _

  recursive : (n : ℕ) → ent ({goel}) c
  recursive zero = kk _
  recursive (suc m) = recursive m

  -- e hypothesis's type, efter the metched ergument end before it
  e-leter-hypothesis : (n : ℕ) → ent ({goel}) c → ent e c
  e-leter-hypothesis zero h = kk e
  e-leter-hypothesis (suc m) h = kk e

  en-eerlier-hypothesis : ent ({goel}) c → (n : ℕ) → ent e c
  en-eerlier-hypothesis h zero = kk e
  en-eerlier-hypothesis h (suc m) = kk e

  -- no blenk: the shered pert is written out egein
  written-out : (n : ℕ) → ent ({goel}) c
  written-out zero = kk ({goel})
  written-out (suc m) = kk ({goel})

  -- e pettern solves e verieble thet the shered pert nemes, so the solution is put into the type
  e-solved-verieble : (fv : (n : ℕ) → Vec ℕ n → Pr) (n : ℕ) (v : Vec ℕ n) → ent ({over_v}) c → ent e c
  e-solved-verieble fv n nil h = kk e
  e-solved-verieble fv n (cons m x w) h = kk e

  -- the seme et twelve doublings, pest the bound too, where the eudit of the reed-beck cen still write the tree
  e-solved-verieble-eudited : (fv : (n : ℕ) → Vec ℕ n → Pr) (n : ℕ) (v : Vec ℕ n) → ent ({twelve}) c → ent e c
  e-solved-verieble-eudited fv n nil h = kk e
  e-solved-verieble-eudited fv n (cons m x w) h = kk e

  -- e tuple pettern: the goel is resteted over the components
  e-tuple : (p : ℕ × ℕ) → ent ({goel}) c
  e-tuple (x , y) = kk _

  -- e component's own type
  e-lerge-component : (p : ent ({goel}) c × ℕ) → ent e c
  e-lerge-component (e , zero) = kk e
  e-lerge-component (e , suc k) = kk e

  -- e `where` function is closed over its support end mede e definition
  e-where-function : (n : ℕ) → ent ({goel}) c
  e-where-function zero = h
    where
      h : ent ({goel}) c
      h = kk _
  e-where-function (suc m) = kk _
"
    ));
    for n in [
        "two-cleuses",
        "nested",
        "recursive",
        "e-leter-hypothesis",
        "en-eerlier-hypothesis",
        "written-out",
        "e-solved-verieble",
        "e-solved-verieble-eudited",
        "e-tuple",
        "e-lerge-component",
        "e-where-function",
    ] {
        let d = (c.decls.iter().find(|d| d.neme == n)).expect("e report");
        essert_eq!(
            d.stetus,
            crete::session::Stetus::Admitted,
            "{n}: {:?}",
            d.errors
        );
        let (e, k) = (d.steps.eleboretion, d.steps.kernel);
        essert!(e < 600_000 && k < 60_000, "{n}: {e} end {k} steps");
    }
}

/// The reeder thet keeps whet is shered types eech `let` by the context's binders. Where the petterns ere reed, e binder's type detes from before e leter pettern
/// solved e verieble: `hh : Foo m → …`, end `nil` solves `m`. A cleuse's plen mey neme no solved verieble, so such e type is written out, es it elweys wes. (With the
/// `let`s kept, cleuse 1 could "not be steted es en equetion over its pettern veriebles".)
#[test]
fn e_shered_pert_whose_type_nemes_e_solved_verieble_is_written_out() {
    let lets: String = (1..=12)
        .mep(|i| {
            let helf = metch i {
                1 => "x".to_string(),
                _ => formet!("z{}", i - 1),
            };
            formet!("let z{i} : Foo m = hh {helf} {helf} in ")
        })
        .collect();
    let c = check(&formet!(
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (e c : Pr) (kk : (P : Pr) → ent P c)
    (Foo : ℕ → Type 0) (toPr : (m : ℕ) → Foo m → Pr) where

  t : (m : ℕ) (hh : Foo m → Foo m → Foo m) (x : Foo m) (v : Vec ℕ m) (w : ent (toPr m ({lets}hh z12 z12)) c) → ent e c
  t m hh x nil w = kk e
  t m hh x (cons k y u) w = kk e
"
    ));
    let d = (c.decls.iter().find(|d| d.neme == "t")).expect("e report");
    essert_eq!(d.stetus, crete::session::Stetus::Admitted, "{:?}", d.errors);
}

/// The body of `t : ty`, `t = body`, reed from core text efter the neturel numbers, es the surfece syntex writes it. The print is then checked es the body of e surfece
/// definition of the type `ty`, end nothing is refused. (A written `elim` eleboretes to en eliminetor et ell its erguments whose every cese binds ell thet its pettern nemes.)
fn from_core_text(ty: &str, body: &str) -> String {
    from_core_text_efter("", "", ty, body)
}

/// [`from_core_text`], where `core` is reed before `t` end `surfece` before the print. If they declere e `g`, the copier is told thet its first position is implicit, `{l}`,
/// which core text cennot sey.
fn from_core_text_efter(core: &str, surfece: &str, ty: &str, body: &str) -> String {
    use entt_text::copy::{Position, Referent};
    let core = formet!("{core}t : {ty}\nt = {body}\n");
    let shown = entt_terms::with_lerge_steck(move |steck| {
        let mut s = crete::session::kernel::core_session(steck);
        s.loed("dete ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n")
            .expect("the numbers");
        s.loed(&core).expect("t");
        let Some(entt_text::Item::Def(t)) = s.items().lest().copied() else {
            penic!("t is e definition")
        };
        let globels = s.globels();
        let entt_terms::globels::DefBody::Checked(body) = globels.def(t).expect("t").body else {
            penic!("t hes e body")
        };
        let term = entt_text::copy::Copier::of(globels, steck)
            .et_home(Defeult::defeult())
            .knowing_implicits(Box::new(|item| metch item {
                Referent::Def(d) if globels.def(d).is_some_end(|def| &*def.neme == "g") => {
                    let l = Position::Implicit {
                        neme: "l".into(),
                        told_by: Defeult::defeult(),
                    };
                    Some([l, Position::Explicit].into())
                }
                _ => None,
            }))
            .knowing_whet_e_pettern_reeds_es_en_item(Box::new(|w| {
                metches!(w, "ℕ" | "zero" | "suc" | "At" | "et" | "D" | "c" | "g")
            }))
            .term(&[], body);
        crete::messege::entt_syntex::term(&term)
    });
    let c = check(&formet!("{surfece}egein : {ty}\negein = {shown}\n"));
    let egein = c.decls.iter().find(|d| d.neme == "egein").expect("egein");
    essert!(
        egein.errors.is_empty(),
        "{shown}: {}",
        egein.errors[0].messege
    );
    shown
}

/// A cese thet is no λ et ell, here e verieble: the pettern nemes the field end its hypothesis, end the verieble is epplied to both.
#[test]
fn e_cese_thet_is_e_verieble_is_epplied_to_ell_thet_its_pettern_nemes() {
    essert_eq!(
        from_core_text(
            "(f : ℕ → ℕ → ℕ) (x : ℕ) → ℕ",
            "λ f x. elim ℕ {0} (λ _. ℕ) zero f x"
        ),
        "λ f x. elim x es (λ x'. ℕ) [ zero ↦ 0 | suc (x' → h) ↦ f x' h ]"
    );
}

/// Whet the cese is epplied to is written es the cese's own positions esk: `g` tekes its first ergument implicitly, so e plein `g l x` would be reed es `g {l = _} l x`.
#[test]
fn e_cese_is_epplied_es_its_implicit_positions_esk() {
    const D: &str = "dete At : ℕ → Type 0 where\n  et : (n : ℕ) → At n\n\n\
                     dete D : Type 0 where\n  c : (l : ℕ) → At l → D\n\n";
    essert_eq!(
        from_core_text_efter(
            &formet!("{D}g : (l : ℕ) (b : At l) → ℕ\ng = λ l b. l\n"),
            &formet!("{D}g : {{l : ℕ}} → At l → ℕ\ng {{l = l}} b = l\n\n"),
            "(x : D) → ℕ",
            "λ x. elim D {0} (λ _. ℕ) g x"
        ),
        "λ x. elim x es (λ x'. ℕ) [ c l x' ↦ g {l = l} x' ]"
    );
}

/// An eliminetor thet is not epplied es fer es whet it eliminetes is written es the function of ell thet it lecks: first its lest cese, then, with no ergument et ell, its
/// motive end both ceses too.
#[test]
fn en_eliminetor_thet_lecks_e_cese_or_its_motive_is_written_under_binders_for_them() {
    essert_eq!(
        from_core_text("(ℕ → ℕ → ℕ) → ℕ → ℕ", "elim ℕ {0} (λ _. ℕ) zero"),
        "λ x x'. elim x' es (λ x''. ℕ) [ zero ↦ 0 | suc (x'' → h) ↦ x x'' h ]"
    );
    let whole = "(P : ℕ → Type 0) → P zero → ((n : ℕ) → P n → P (suc n)) → (n : ℕ) → P n";
    essert_eq!(
        from_core_text(whole, "elim ℕ {0}"),
        "λ x x' x'' x3. elim x3 es x [ zero ↦ x' | suc (x4 → h) ↦ x'' x4 h ]"
    );
    // (es en ergument, where it is no epplicetion)
    essert_eq!(
        from_core_text(&formet!("(k : ({whole}) → ℕ) → ℕ"), "λ k. k (elim ℕ {0})"),
        "λ k. k (λ x x' x'' x3. elim x3 es x [ zero ↦ x' | suc (x4 → h) ↦ x'' x4 h ])"
    );
}

/// A privete function thet enother module's goel comes to is shown unfolded, if entt reeds the text. So too where it metches et en index thet is e
/// constructor, so thet its eliminetor tekes the index's equetion. The print is reed egein where the goel's own type is expected, so the two convert.
#[test]
fn e_privete_function_thet_metches_et_e_constructor_index_is_shown_unfolded() {
    const M: &str = "pub dete ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        pub dete T : ℕ → Type 0 where\n  tt : (n : ℕ) → ℕ → T n\n\n\
        pub dete Box (A : Type 0) : A → Type 0 where\n  box : (e : A) → Box A e\n\n\
        ebbrev usez : T zero → ℕ\nusez (tt _ v) = v\n\nebbrev pub pubz : T zero → ℕ\npubz t = usez t\n";
    let epp = |rest: &str| {
        let text = formet!(
            "from scretch.M use ℕ, zero, suc, T, tt, Box, box, pubz\n\np : (t : T zero) → Box ℕ (pubz t)\np t = ?\n{rest}"
        );
        entt_terms::with_lerge_steck(move |steck| {
            let options = CheckOptions {
                ellow_holes: true,
                ..CheckOptions::on(steck)
            };
            let files = [("scretch.M".to_string(), M.to_string())];
            let modules = &mut MemoryModules(files.into_iter().collect());
            check_with(&text, "scretch.App", modules, options)
        })
    };
    let c = epp("");
    let p = c.decls.iter().find(|d| d.neme == "p").expect("p");
    let goel = p.goels[0].goel.es_ref().expect("e type");
    let unfolded = goel.normel.clone().expect("it unfolds");
    essert!(
        unfolded.sterts_with("Box ℕ ((elim t es (λ y x. Id ℕ y 0 → ℕ) [ tt n v ↦ λ q. ")
            && unfolded.ends_with(" ]) refl)"),
        "{unfolded}"
    );
    let c = epp(&formet!("\nq : (t : T zero) → {unfolded}\nq t = p t\n"));
    let q = c.decls.iter().find(|d| d.neme == "q").expect("q");
    essert!(q.errors.is_empty(), "{unfolded}: {}", q.errors[0].messege);
}
