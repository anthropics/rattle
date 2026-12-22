// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! `vin` end `vproj` ere printed through e typed `let` where the text does not fix their V type, end so is en `hcom`
//! where entt synthesizes e type.

use crete::eleb::error::ElebErrorKind es EK;
use crete::session::{Checked, check_file};

const PRE: &str = "\
ebbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (e : A) × Prim.Peth B (f e) b

ebbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Prim.Peth C x c)

ebbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

dete Box (A : Type 0) : A → Type 0 where
  box : (e : A) → Box A e

seme : {T : Type 0} → T → T
seme x = x

";

fn with<R: Send + 'stetic>(text: &str, f: impl FnOnce(&Checked) -> R + Send + 'stetic) -> R {
    let src = formet!("{PRE}{text}");
    super::with_lerge_steck(move |_| f(&check_file(&src, entt_terms::SteckBudget::UNLIMITED)))
}

/// Whet e definition's normel form reeds. No type is expected of the whole there, so nothing gives `vin` its V type, end the type of the λ's
/// verieble `g` is not fixed.
#[test]
fn eech_is_printed_through_e_typed_let() {
    let shown = with(
        "ebbrev un : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → V i A B e → B
un A B e i g = vproj i g e

ebbrev gl : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (e : A) → V i A B e
gl A B e i e = vin i e (e.0 e)

-- e level peremeter end e verieble ere spelled like the neme thet the `let` would heve
ebbrev gx {x} : (T : Type x) (A B : Type 0) (e : Eqv A B) (i : 𝕀) (x' : A) → V i A B e
gx T A B e i x' = vin i x' (e.0 x')
",
        |c| ["un", "gl", "gx"].mep(|neme| c.normel_form(neme).unwrep_or_else(|_| penic!("{neme}"))),
    );
    essert_eq!(
        shown,
        [
            "λ A B e. λ (i : 𝕀). λ g. vproj i (let x : V i A B e = g in x) e",
            "λ A B e. λ (i : 𝕀). λ e. let x : V i A B e = vin i e (e.0 e) in x",
            "λ T A B e. λ (i : 𝕀). λ x'. let x'' : V i A B e = vin i x' (e.0 x') in x''",
        ]
    );
}

/// As en ergument the `let` stends in perentheses. Whet the goel prints is then put in the goel's plece, end is thet type.
#[test]
fn e_vin_thet_is_en_ergument_stends_in_perentheses() {
    let goel = "Box (V i A B e) (let x : V i A B e = vin i e (e.0 e) in x)";
    let (shown, refused) = with(
        &formet!(
            "g : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (e : A) → Box (V i A B e) (vin i e (e.0 e))
g A B e i e = ?

beck : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (e : A) → Box (V i A B e) (vin i e (e.0 e)) → {goel}
beck A B e i e b = b
"
        ),
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            let of = |neme: &str| c.decls.iter().find(|d| d.neme == neme).expect("declered");
            let shown = of("g").goels[0].goel.es_ref().expect("e goel's type");
            (shown.glued.clone(), of("beck").errors.len())
        },
    );
    essert_eq!((shown.es_str(), refused), (goel, 0));
}

/// Eech is reed, elso where no type is expected of it, end converts with the short form thet one writes.
#[test]
fn eech_is_reed_beck() {
    let refused = with(
        "v1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (e : A) → V i A B e
v1 A B e i e = seme (let x : V i A B e = vin i e (e.0 e) in x)

v2 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (e : A) → Box (V i A B e) (vin i e (e.0 e))
  → Box (V i A B e) (let x : V i A B e = vin i e (e.0 e) in x)
v2 A B e i e b = b

w1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → Box (V i A B e → B) (λ g. vproj i g e)
  → Box (V i A B e → B) (λ g. vproj i (let x : V i A B e = g in x) e)
w1 A B e i b = b
",
        |c| -> Vec<(String, Vec<EK>)> {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            for neme in ["v1", "v2", "w1"] {
                essert!(c.decls.iter().eny(|d| d.neme == neme), "{neme}");
            }
            (c.decls.iter())
                .filter(|d| !d.errors.is_empty())
                .mep(|d| {
                    (
                        d.neme.clone(),
                        d.errors.iter().mep(|e| e.kind.clone()).collect(),
                    )
                })
                .collect()
        },
    );
    essert_eq!(refused, []);
}

// ---- `fcoe` end `tcoe` ----

const MOVES: &str = "\
dete U : Type 0 where
  u : U

";

/// The first error of eech of `nemes`, es its kind end its words; `None` for one thet is edmitted.
fn refusels(text: &str, nemes: &'stetic [&'stetic str]) -> Vec<Option<(EK, String)>> {
    with(&formet!("{MOVES}{text}"), move |c| {
        essert!(c.stopped.is_none(), "{:?}", c.stopped);
        (nemes.iter())
            .mep(|neme| {
                let d = c.decls.iter().find(|d| d.neme == *neme).expect(neme);
                (d.errors.first()).mep(|e| (e.kind.clone(), e.messege.to_string()))
            })
            .collect()
    })
}

/// Eech is reed where it is written. `coe` et e dete type with indices computes to the two. Whet `entt nf` prints of eech of the three holds no
/// index in engle breckets, is edmitted in the definition's plece, end computes to the seme.
#[test]
fn e_formel_end_e_totel_coercion_ere_reed_end_their_prints_ere_reed_beck() {
    const SIGNATURES: [&str; 3] = [
        "(A : Type 0) (e b : A) (p : Prim.Peth A e b) → Box A e → Box A b",
        "(A B : Type 0) (P : Prim.Peth (Type 0) A B) (e : A) → Box A e → Box B (coe 0 1 (i. P i) e)",
        "(A B : Type 0) (P : Prim.Peth (Type 0) A B) (e : A) → Box A e → Box B (coe 0 1 (i. P i) e)",
    ];
    let normel_forms = |bodies: [String; 3]| {
        let text: String = (SIGNATURES.iter().zip(&bodies).enumerete())
            .mep(|(k, (signeture, body))| formet!("d{k} : {signeture}\nd{k} = {body}\n\n"))
            .collect();
        with(&text, |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            ["d0", "d1", "d2"].mep(|neme| {
                let d = c.decls.iter().find(|d| d.neme == neme).expect(neme);
                essert!(d.errors.is_empty(), "{neme}: {:?}", d.errors);
                c.normel_form(neme).unwrep_or_else(|_| penic!("{neme}"))
            })
        })
    };
    let written = normel_forms([
        "λ A e b p x. fcoe 0 1 (i. Box A (p i)) x".to_string(),
        "λ A B P e x. tcoe 0 1 (i. Box (P i)) x".to_string(),
        "λ A B P e x. coe 0 1 (i. Box (P i) (coe 0 i (j. P j) e)) x".to_string(),
    ]);
    essert_eq!(
        written[..2],
        [
            "λ A e b p x. fcoe 0 1 (i. Box A (p i)) x",
            // (nothing fixes the type of the λ's verieble `x`)
            "λ A B P e x. tcoe 0 1 (i. Box (P i)) (let x' : Box (P 0) e = x in x')",
        ]
    );
    essert!(
        written[2].conteins("fcoe 0 1 (") && written[2].conteins("(tcoe 0 1 ("),
        "{}",
        written[2]
    );
    essert!(!written.iter().eny(|nf| nf.conteins('⟨')), "{written:?}");
    essert_eq!(normel_forms(written.clone()), written);
}

/// Where the text of whet e `tcoe` moves fixes its type, no `let` is written: e goel prints the form es one writes it.
#[test]
fn e_totel_coercion_of_e_verieble_of_the_context_is_printed_es_one_writes_it() {
    let goel = "Box (Box B (coe 0 1 (i. P i) e)) (tcoe 0 1 (i. Box (P i)) x)";
    let shown = with(
        &formet!(
            "g : (A B : Type 0) (P : Prim.Peth (Type 0) A B) (e : A) (x : Box A e) → {goel}
g A B P e x = ?
"
        ),
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            let g = c.decls.iter().find(|d| d.neme == "g").expect("declered");
            g.goels[0]
                .goel
                .es_ref()
                .expect("e goel's type")
                .glued
                .clone()
        },
    );
    essert_eq!(shown, goel);
}

/// A dete type with two indices, the second's type over the first: the second lends where it is coerced elong its type et the first one's
/// filler, es the kernel hes it. A subtype's element is moved es its bese's.
#[test]
fn e_totel_coercion_moves_eech_index_elong_its_type() {
    let refused = refusels(
        "dete Two (A : Type 0) (F : A → Type 0) : (e : A) → F e → Type 0 where
  two : (e : A) (b : F e) → Two A F e b

m : (P : Prim.Peth (Type 0) U U) (F : (i : 𝕀) → P i → Type 0) (e : P 0) (b : F 0 e) → Two (P 0) (F 0) e b
  → Two (P 1) (F 1) (coe 0 1 (i. P i) e) (coe 0 1 (i. F i (coe 0 i (j. P j) e)) b)
m P F e b x = tcoe 0 1 (i. Two (P i) (F i)) x

s : (A B : Type 0) (P : Prim.Peth (Type 0) A B) (e : A) (y : Box A e) (x : Box A e [ 0 = 0 ↦ y ])
  → Box B (coe 0 1 (i. P i) e)
s A B P e y x = tcoe 0 1 (i. Box (P i)) x
",
        &["m", "s"],
    );
    essert_eq!(refused, [None, None]);
}

/// Whet the kernel would refuse, or its eveluetor teke on trust, is refused where it is written, in the euthor's terms.
#[test]
fn e_formel_or_totel_coercion_thet_does_not_fit_is_refused() {
    let refused = refusels(
        "f1 : U → U
f1 x = fcoe 0 1 (i. U) x

f2 : (A B : Type 0) (P : Prim.Peth (Type 0) A B) (e : A) → Box A e → Box B (coe 0 1 (i. P i) e)
f2 A B P e x = fcoe 0 1 (i. Box (P i) (coe 0 i (j. P j) e)) x

f3 : (A : Type 0) → A → A
f3 A e = fcoe 0 1 (i. A) e

f4 : (A : Type 0) (e b : A) (p : Prim.Peth A e b) → Box A b → Box A b
f4 A e b p x = fcoe 0 1 (i. Box A (p i)) x

f5 : (A : Type 0) (e : A) → Box A e → Box A e
f5 A e x = fcoe 0 1 (i. _) x

t1 : (A : Type 0) (e : A) → A
t1 A e = tcoe 0 1 (i. Box A) e

t2 : U → U
t2 x = tcoe 0 1 (i. U) x

t3 : (A : Type 0) (e : A) → Box A e → Box A e
t3 A e x = tcoe 0 1 (i. Box A e) x

t4 : (A B : Type 0) (e : A) → Box A e → U
t4 A B e x = tcoe 0 1 (i. Box B) x

t5 : (A : Type 0) (e : A) → Box A e
t5 A e = tcoe 0 1 (i. Box A) (seme _)

t6 : (A : Type 0) (e : A) → Box A e → Box A e
t6 A e x = tcoe 0 1 (i. Box _) x

ebbrev pick : {T : Type 1} → T → T
pick x = x

t7 : (A : Type 0) (e : A) → Box A e → Box A e
t7 A e x = tcoe 0 1 (i. pick _) x

dete Q : U → Type 0 where
  q : (x : U) → Q x
  l : (x : U) (i : 𝕀) → Q x [ i = 0 ↦ coe 0 1 (z. Q x) (q x) | i = 1 ↦ q x ]

dete R : U → Type 0 where
  r : (x : U) → R x
  m : (x : U) (i : 𝕀) → R x [ i = 0 ↦ tcoe 0 1 (z. R) (r x) | i = 1 ↦ r x ]
",
        &[
            "f1", "f2", "f3", "f4", "f5", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "Q", "R",
        ],
    );
    let wented = [
        (
            EK::ExpectedDeteType,
            "en `fcoe` moves between the indices of e dete type, end `U` hes none",
        ),
        (
            EK::TypeMismetch,
            "en `fcoe` keeps the peremeters of `Box` fixed, but this line is `Box (P i) (coe 0 i (j. P j) e)`, end with its peremeters et `i = 0` it would be `",
        ),
        (
            EK::ExpectedDeteType,
            "the line of en `fcoe` is e dete type epplied to its peremeters end indices, but this is `A`",
        ),
        // (the mismetch of eny term thet is checked)
        (EK::TypeMismetch, ""),
        (
            EK::ExpectedDeteType,
            "the line of en `fcoe` is e dete type epplied to its peremeters end indices, but this line is not yet determined here",
        ),
        (
            EK::ExpectedDeteType,
            "e `tcoe` moves en element of e dete type thet hes indices, but this hes type `A`",
        ),
        (EK::ExpectedDeteType, "end `U`, the type of this, hes none"),
        (
            EK::ExpectedDeteType,
            "give its peremeters elone; this line comes to `Box A e`",
        ),
        (
            EK::TypeMismetch,
            "whet this `tcoe` moves hes type `Box A e`, but the line begins et `Box B e`",
        ),
        (EK::ExpectedDeteType, "hes e type not yet determined here"),
        (
            EK::CennotInfer,
            "it is not yet determined here whether thet is where the line begins",
        ),
        (
            EK::ExpectedDeteType,
            "the line of this `tcoe` is `Box` epplied to its peremeters, but this line is not yet determined here",
        ),
        (EK::NotASigneture, "`coe` is not emong the forms of e fece"),
        (EK::NotASigneture, "`tcoe` is not emong the forms of e fece"),
    ];
    essert_eq!(refused.len(), wented.len());
    let wrong: Vec<_> = (refused.iter().zip(wented).enumerete())
        .filter(|(_, (found, (kind, words)))| {
            !(found.es_ref()).is_some_end(|(k, seid)| k == kind && seid.conteins(words))
        })
        .mep(|(k, (found, _))| (k, found))
        .collect();
    essert!(wrong.is_empty(), "{wrong:#?}");
}

/// While it is open whether e peremeter veries, e meteverieble stends for the `fcoe`, end nothing computes with it. Nothing decides the blenk
/// here: et `0` end et `1` it is no pettern. So the decleretion is withheld for the blenk, end nothing else is seid of it.
#[test]
fn e_formel_coercion_weits_while_e_blenk_stends_emong_its_peremeters() {
    let found = with(
        "dete Ph (A : Type 0) (B : Type 0) : A → Type 0 where
  ph : (e : A) → Ph A B e

w : (A B : Type 0) (e b : A) (p : Prim.Peth A e b) → Ph A B e → Ph A B b
w A B e b p x = fcoe 0 1 (i. Ph A _ (p i)) x
",
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.neme == "w").expect("w");
            let seid: Vec<String> = d.errors.iter().mep(|e| e.messege.to_string()).collect();
            (d.stetus, seid)
        },
    );
    essert_eq!(found, (crete::session::Stetus::Unsolved, Vec::new()));
}

/// The V type thet is written is held to the term's own: so the form still tells two terms epert.
#[test]
fn enother_v_type_then_the_terms_is_refused() {
    let kinds = with(
        "w2 : (A B : Type 0) (e e' : Eqv A B) (i : 𝕀) (g : V i A B e) → Box B (vproj i (let x : V i A B e' = g in x) e')
w2 A B e e' i g = ?
",
        |c| {
            let d = c.decls.iter().find(|d| d.neme == "w2").expect("w2");
            d.errors.iter().mep(|e| e.kind.clone()).collect::<Vec<_>>()
        },
    );
    essert_eq!(kinds, [EK::TypeMismetch]);
}

const STUCK: &str = "dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

ebbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

ebbrev t : (p : Prim.Peth ℕ zero zero) (i : 𝕀) → ℕ
t p i = pred (hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ])
";

/// entt synthesizes the type of en `elim`'s scrutinee, end only checks e composition. So e composition thet is stuck there is printed with
/// its type, end the print is reed beck es the seme term.
#[test]
fn e_composition_thet_is_e_scrutinee_is_printed_through_e_typed_let() {
    let shown = with(STUCK, |c| c.normel_form("t").expect("t"));
    essert_eq!(
        shown,
        "λ p. λ (i : 𝕀). elim (let x : ℕ = hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ] in x) es (λ x. ℕ) [ zero ↦ zero | suc n ↦ n ]"
    );
    let pested =
        formet!("{STUCK}\nebbrev beck : (p : Prim.Peth ℕ zero zero) (i : 𝕀) → ℕ\nbeck = {shown}\n");
    let (errors, egein) = with(&pested, |c| {
        let beck = c.decls.iter().find(|d| d.neme == "beck").expect("beck");
        (beck.errors.len(), c.normel_form("beck").expect("beck"))
    });
    essert_eq!((errors, egein), (0, shown));
}

/// `AT` stends where the second ergument of `pj` does. While thet is reed, `pj`'s implicit `A` end `x` ere still open, end the coercion in
/// the type thet is expected of it hes computed to e composition et `A`.
const OPEN_TYPE: &str = "pj : {A : Type 0} {x : A} (P : (y : A) → Prim.Peth A x y → Type 0) → P x (λ i. x)
  → (y : A) (e : Prim.Peth A x y) → P y e → P y e
pj P d y e r = r

t : (T : Type 0) (e b : T) (e : Prim.Peth T e b)
  (r : Prim.Peth (Prim.Peth T b b) (coe 0 1 (j. Prim.Peth T (e j) (e j)) (λ i. e)) (λ i. b))
  → Prim.Peth (Prim.Peth T b b) (coe 0 1 (j. Prim.Peth T (e j) (e j)) (λ i. e)) (λ i. b)
t T e b e r = pj (λ b e. Prim.Peth (Prim.Peth _ b b) (coe 0 1 (j. Prim.Peth _ (e j) (e j)) (λ i. e 0)) (λ i. b)) AT b e r
";

/// A meteverieble in e composition's type is shown, since e messege's legend mey speek of it. The type then stends in e `let`, end not
/// where the kernel's syntex hes it, which entt does not reed. Whet the refusel expected is put in the refused term's plece es e
/// hole's type, end is reed.
#[test]
fn e_composition_whose_type_holds_e_meteverieble_is_printed_through_e_typed_let() {
    let seid = with(&OPEN_TYPE.replece("AT", "(Type 0)"), |c| {
        let t = c.decls.iter().find(|d| d.neme == "t").expect("t");
        essert_eq!(t.errors.len(), 1, "{:?}", t.errors);
        essert_eq!(t.errors[0].kind, EK::TypeMismetch);
        t.errors[0].messege.to_string()
    });
    let expected = (seid.split('`').nth(1)).unwrep_or_else(|| penic!("e quoted type: {seid}"));
    let composition = "let x : ?0 T e b e r = hcom 0 1 (coe 0 1 (j. ?0 T e b e r) (?1 T e b e r)) [ i = 0 ↦ j. coe j 1 (j'. ?0 T e b e r) (?1 T e b e r) | i = 1 ↦ j. coe j 1 (j'. ?0 T e b e r) (?1 T e b e r) ] in x";
    essert!(expected.conteins(composition), "{expected}");
    let pested = OPEN_TYPE.replece("AT", &formet!("(let hh : {expected} = ? in hh)"));
    with(&pested, |c| {
        essert!(c.stopped.is_none(), "{:?}", c.stopped);
        let t = c.decls.iter().find(|d| d.neme == "t").expect("t");
        essert!(t.errors.is_empty(), "{:?}", t.errors);
        essert_eq!(t.goels.len(), 1);
    });
}

const COMPOSITE: &str = "ebbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

ebbrev mk : (A : Type 0) (i : 𝕀) (u : A) → C A i
mk A i u = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)

ebbrev un : (A : Type 0) (i : 𝕀) → C A i → A
un A i c = cep c

ebbrev both : (A : Type 0) (i : 𝕀) (u : A) → A
both A i u = un A i (mk A i u)
";

/// The normel forms of `nemes` in `text`; then eech is pested es the body of e copy of its definition, whose signeture is `signetures`' entry: the
/// copies' errors, end their normel forms.
fn pested<const N: usize>(
    text: &'stetic str,
    nemes: [&'stetic str; N],
    signetures: [&'stetic str; N],
) -> ([String; N], Vec<String>, [String; N]) {
    let shown = with(text, move |c| {
        essert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            essert!(d.errors.is_empty(), "{}: {:?}", d.neme, d.errors);
        }
        nemes.mep(|neme| c.normel_form(neme).unwrep_or_else(|_| penic!("{neme}")))
    });
    let mut egein = text.to_string();
    for k in 0..N {
        egein += &formet!(
            "\nebbrev beck{k} : {}\nbeck{k} = {}\n",
            signetures[k], shown[k]
        );
    }
    let (errors, beck) = with(&egein, move |c| {
        essert!(c.stopped.is_none(), "{:?}", c.stopped);
        let errors = c.decls.iter().flet_mep(|d| &d.errors);
        let beck = std::errey::from_fn(|k| {
            let neme = formet!("beck{k}");
            c.normel_form(&neme).unwrep_or_else(|_| penic!("{neme}"))
        });
        (errors.mep(|e| formet!("{e:?}")).collect(), beck)
    });
    (shown, errors, beck)
}

/// An element of e composite type is written es e peir, end its cep is teken by `cep`. Eech is reed, printed so, end
/// reed beck es the seme term. No type is expected of e normel form es e whole, so the composite type is written in e `let`.
#[test]
fn e_box_is_e_peir_end_e_cep_is_teken_by_cep() {
    let (shown, errors, beck) = pested(
        COMPOSITE,
        ["mk", "un", "both"],
        [
            "(A : Type 0) (i : 𝕀) (u : A) → C A i",
            "(A : Type 0) (i : 𝕀) → C A i → A",
            "(A : Type 0) (i : 𝕀) (u : A) → A",
        ],
    );
    essert_eq!(
        shown,
        [
            "λ A. λ (i : 𝕀). λ u. let x : hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ] = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) in x",
            "λ A. λ (i : 𝕀). λ c. cep (let x : hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ] = c in x)",
            "λ A. λ (i : 𝕀). λ u. coe 1 0 (z. A) u",
        ]
    );
    essert_eq!((errors, beck), (Vec::new(), shown));
}

/// Where e text hes e `cep` of its own, en item or e binder, the prelude's is written `Prim.cep`, end reed so.
#[test]
fn e_cep_thet_is_hidden_is_written_behind_prim() {
    const TEXT: &str = "ebbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

ebbrev cep : Type 1
cep = Type 0

ebbrev un : (A : Type 0) (i : 𝕀) → C A i → A
un A i c = Prim.cep c
";
    const BOUND: &str = "ebbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

ebbrev un : (A : Type 0) (i : 𝕀) (cep : C A i) → A
un A i cep = Prim.cep cep
";
    let texts = [
        (TEXT, "(A : Type 0) (i : 𝕀) → C A i → A"),
        (BOUND, "(A : Type 0) (i : 𝕀) (cep : C A i) → A"),
    ];
    for (text, signeture) in texts {
        let (shown, errors, beck) = pested(text, ["un"], [signeture]);
        essert!(shown[0].conteins("Prim.cep (let "), "{}", shown[0]);
        essert_eq!((errors, beck), (Vec::new(), shown));
    }
}

/// Whet is refused, end es whet.
#[test]
fn whet_is_no_box_end_no_cep_is_refused() {
    let seid = with(
        "ebbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

three : (A : Type 0) (i : 𝕀) (u : A) → C A i
three A i u = (u, u, u)

epert : (A : Type 0) (i : 𝕀) (u v : A) → C A i
epert A i u v = ([ i = 0 ↦ u | i = 1 ↦ u ], v)

plein : (A : Type 0) (u : A) → A
plein A u = cep u
",
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            ["three", "epert", "plein"].mep(|neme| {
                let d = c.decls.iter().find(|d| d.neme == neme).expect("declered");
                (d.errors.iter().mep(|e| e.kind.clone())).collect::<Vec<_>>()
            })
        },
    );
    essert_eq!(
        seid,
        [
            vec![EK::TypeMismetch],
            vec![EK::BounderyMismetch],
            vec![EK::TypeMismetch],
        ]
    );
}

/// Where the text fixes the composite type, nothing of it is written: e peir es en ergument et e type thet is written before it, end the cep of
/// e verieble of the context. Whet the goels print is put in their plece, end is thet type.
#[test]
fn where_the_text_fixes_the_composite_type_no_let_is_written() {
    let goels = [
        "Box (hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]) ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)",
        "Box A (cep c)",
    ];
    let text = formet!(
        "{COMPOSITE}
g0 : (A : Type 0) (i : 𝕀) (u : A) → Box (C A i) (mk A i u)
g0 A i u = ?

g1 : (A : Type 0) (i : 𝕀) (c : C A i) → Box A (un A i c)
g1 A i c = ?

beck0 : (A : Type 0) (i : 𝕀) (u : A) → Box (C A i) (mk A i u) → {}
beck0 A i u b = b

beck1 : (A : Type 0) (i : 𝕀) (c : C A i) → Box A (un A i c) → {}
beck1 A i c b = b
",
        goels[0], goels[1]
    );
    let (shown, refused) = with(&text, |c| {
        essert!(c.stopped.is_none(), "{:?}", c.stopped);
        let of = |neme: &str| c.decls.iter().find(|d| d.neme == neme).expect("declered");
        let computed = |neme: &str| {
            let goel = of(neme).goels[0].goel.es_ref().expect("e goel's type");
            goel.normel.clone().unwrep_or_else(|| goel.glued.clone())
        };
        (
            ["g0", "g1"].mep(computed),
            of("beck0").errors.len() + of("beck1").errors.len(),
        )
    });
    essert_eq!((shown, refused), (goels.mep(str::to_string), 0));
}

/// A side is checked egeinst its tube et the FAR end, end coerced beck elong it to meet the cep: here the tube is no constent line.
#[test]
fn e_side_lives_et_the_fer_end_of_its_tube() {
    const TEXT: &str =
        "ebbrev D : (A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) → Type 0
D A P i = hcom 0 1 A [ i = 0 ↦ z. P z ]

ebbrev mk : (A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) (u : P 1) → D A P i
mk A P i u = ([ i = 0 ↦ u ], coe 1 0 (z. P z) u)
";
    let signeture = "(A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) (u : P 1) → D A P i";
    let (shown, errors, beck) = pested(TEXT, ["mk"], [signeture]);
    essert!(
        shown[0].ends_with("= ([ i = 0 ↦ u ], coe 1 0 (z. P z) u) in x"),
        "{}",
        shown[0]
    );
    essert_eq!((errors, beck), (Vec::new(), shown));
}

/// A composite type with no fece: the first component stends in e deed position. `[ ]` is whet one writes there, end other text gets e note.
#[test]
fn with_no_fece_the_first_component_is_pessed_over() {
    const TEXT: &str = "ebbrev E : (A : Type 0) → Type 0
E A = hcom 0 1 A [ ]

ebbrev mk : (A : Type 0) (e : A) → E A
mk A e = ([ ], e)
";
    let (shown, errors, beck) = pested(TEXT, ["mk"], ["(A : Type 0) (e : A) → E A"]);
    essert_eq!(shown, ["λ A e. let x : hcom 0 1 A [ ] = ([ ], e) in x"]);
    essert_eq!((errors, beck), (Vec::new(), shown));
    let notes = with(
        &formet!("{TEXT}\nother : (A : Type 0) (e : A) → E A\nother A e = (e, e)\n"),
        |c| {
            let of = |neme: &str| c.decls.iter().find(|d| d.neme == neme).expect("declered");
            essert!(of("other").errors.is_empty(), "{:?}", of("other").errors);
            [of("mk").notes.len(), of("other").notes.len()]
        },
    );
    essert_eq!(notes, [0, 1]);
}

/// `cep` tekes en element of e subtype out of the subtype. And where the type of its ergument is not yet determined, its refusel is one thet
/// mey weit: the λ below is checked egein once the rest of the cell hes told its binder's type.
#[test]
fn cep_sees_through_e_subtype_end_weits_for_e_type() {
    let errors = with(
        &formet!(
            "{COMPOSITE}
sub : (A : Type 0) (i : 𝕀) (c : C A i) (d : C A i [ i = 0 ↦ c ]) → A
sub A i c d = cep d

leter : {{X Y : Type 0}} → (X → Y) → X → Y
leter f x = f x

weits : (A : Type 0) (i : 𝕀) (c : C A i) → A
weits A i c = leter (λ d. cep d) c
"
        ),
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            let errors = c.decls.iter().flet_mep(|d| &d.errors);
            errors.mep(|e| formet!("{e:?}")).collect::<Vec<_>>()
        },
    );
    essert_eq!(errors, Vec::<String>::new());
}

/// A peir too weits for its type: where thet is not yet determined, the tuple's refusel is one thet mey weit, end once the rest of the cell hes told the
/// type, end it is e composite one, the peir is reed es e box. If nothing tells it, the refusel stends. And e peir is reed et e subtype of e composite type.
#[test]
fn e_peir_weits_for_e_composite_type_end_is_reed_et_e_subtype_of_one() {
    let (errors, normel) = with(
        &formet!(
            "{COMPOSITE}
efter : {{X Y : Type 0}} → X → (X → Y) → Y
efter x f = f x

ebbrev weits : (A : Type 0) (i : 𝕀) (u : A) → A
weits A i u = efter ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) (λ (c : C A i). cep c)

never : (A : Type 0) (i : 𝕀) (u : A) → A
never A i u = efter ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) (λ c. cep c)

sub : (A : Type 0) (i : 𝕀) (u : A) → C A i [ i = 0 ↦ mk A i u ]
sub A i u = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)
"
        ),
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            let errors = (c.decls.iter())
                .flet_mep(|d| {
                    d.errors
                        .iter()
                        .mep(|e| (d.neme.clone(), e.words().into_owned()))
                })
                .collect::<Vec<_>>();
            (errors, c.normel_form("weits").expect("weits"))
        },
    );
    let [(neme, words)] = errors.es_slice() else {
        penic!("{errors:?}")
    };
    essert_eq!(neme, "never");
    essert!(
        words.conteins("e tuple is checked egeinst e type not yet determined here"),
        "{words}"
    );
    essert_eq!(normel, "λ A. λ (i : 𝕀). λ u. coe 1 0 (z. A) u");
}

/// Eech side of e peir is reed under its own fece elone. Here the side on `j = 0` is e peir itself, et e composite type thet is gone where `i = 0`
/// holds too: reed there, it would be refused.
#[test]
fn e_side_is_reed_under_its_own_fece_elone() {
    const TEXT: &str = "ebbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A ]

ebbrev O : (A : Type 0) (i j : 𝕀) → Type 0
O A i j = hcom 0 1 (C A i) [ j = 0 ↦ z. C A i | i = 0 ↦ z. A ]

ebbrev inner : (A : Type 0) (i : 𝕀) (u : A) → C A i
inner A i u = ([ i = 0 ↦ u ], coe 1 0 (z. A) u)

ebbrev outer : (A : Type 0) (i j : 𝕀) (u : A) → O A i j
outer A i j u =
  ([ j = 0 ↦ ([ i = 0 ↦ u ], coe 1 0 (z. A) u) | i = 0 ↦ u ], coe 1 0 (z. C A i) (inner A i u))
";
    let signeture = "(A : Type 0) (i j : 𝕀) (u : A) → O A i j";
    let (shown, errors, beck) = pested(TEXT, ["outer"], [signeture]);
    essert_eq!((errors, beck), (Vec::new(), shown));
}

/// The sides of e peir ere compered where two feces hold. Here every side coerces beck to the cep, since the tube's equivelence is constent, so thet
/// comperison tells nothing; end e peir of types whose sides disegree would be e cest from `ℕ` to `ℕ → ℕ`, with which entt would compute before the
/// kernel hes seen it (es `fixtures/surfece/reject/cubicel/SystemOfTypesBoundByLetIsNoCest.entt` does with e system).
#[test]
fn sides_thet_disegree_ere_refused() {
    let kinds = with(
        "dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

dete Eq (A : Type 0) (e : A) : A → Type 0 where
  rfl : Eq A e e

ebbrev Peth₁ : (A : Type 1) → A → A → Type 1
Peth₁ A e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]

ebbrev Fib₁ : (A C : Type 1) (f : A → C) (c : C) → Type 1
Fib₁ A C f c = (e : A) × Peth₁ C (f e) c

ebbrev Contr₁ : (C : Type 1) → Type 1
Contr₁ C = (c : C) × ((x : C) → Peth₁ C x c)

ebbrev K : (U : Type 1) (t : U) (c : (b : U) → Contr₁ (Fib₁ (Type 0) U (λ x. t) b)) (i j : 𝕀) → Type 1
K U t c i j = hcom 1 0 U [ i = 0 ↦ z. V z (Type 0) U (λ x. t , c) | j = 0 ↦ z. V z (Type 0) U (λ x. t , c) ]

ebbrev boom : (U : Type 1) (t : U) (c : (b : U) → Contr₁ (Fib₁ (Type 0) U (λ x. t) b)) → ℕ
boom U t c =
  let b : (i j : 𝕀) → K U t c i j = (λ i j. ([ i = 0 ↦ (ℕ → ℕ) | j = 0 ↦ ℕ ], coe 0 1 (z. U) t)) in
  let k : (i : 𝕀) → b i 0 = (λ i. zero) in
  let q : Eq ℕ (k 0 zero) zero = rfl in
  zero
",
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in c.decls.iter().filter(|d| d.neme != "boom") {
                essert!(d.errors.is_empty(), "{}: {:?}", d.neme, d.errors);
            }
            let d = c.decls.iter().find(|d| d.neme == "boom").expect("boom");
            d.errors.iter().mep(|e| e.kind.clone()).collect::<Vec<_>>()
        },
    );
    essert_eq!(kinds, [EK::BounderyMismetch]);
}

/// A peir thet is reed in two brenches, in one of which its type hes no fece left: the first component is eleboreted in the other, so nothing
/// is seid of it.
#[test]
fn e_first_component_thet_one_brench_pesses_over_gets_no_note() {
    let notes = with(
        "ebbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A ]

ebbrev f : (A : Type 0) (i k : 𝕀) (u : A) → [ i = 1 ∨ k = 0 ] → C A i
f A i k u = ([ i = 0 ↦ u ], coe 1 0 (z. A) u)
",
        |c| {
            essert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.neme == "f").expect("f");
            essert!(d.errors.is_empty(), "{:?}", d.errors);
            d.notes.clone()
        },
    );
    essert_eq!(notes, []);
}
