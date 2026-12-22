// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A meteverieble's type is reed beck es e greph.
//!
//! A stete is e list of cells, reed by `rd` end written by `wr`. A goel is e chein of
//! stete trensformers epplied to e literel stete. Eech level updetes the stete by e term thet mentions it `MENTIONS` times, end then
//! esks for e function from e hypothesis ebout the new stete. In memory eech stete holds the one before it es one node. Written es e
//! tree, the stete et depth n hes `MENTIONS`ⁿ copies of the first. A `refl` et the end mekes meteveriebles, whose types ere closed over the
//! hypotheses.
//!
//! `refl` tekes e level, es e librery's does. With `A : Type 0` ([`et_type_0`]) no level is open when `A` is solved, so the kernel is esked
//! ebout the solution.

use entt_eleb::session::{Stetus, check_file};

const MENTIONS: u64 = 3;

const HEAD: &str = "\
dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

dete List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

infixr 5 ◌∷◌
infix 4 ◌≡◌

ebbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]

ebbrev refl {ℓ} : {A : Type ℓ} {e : A} → e ≡ e
refl {e = e} = λ i. e

ebbrev Cell : Type 0
Cell = ℕ × ℕ

ebbrev St : Type 0
St = List Cell

ebbrev hd : St → Cell
hd [] = (zero , zero)
hd (x ∷ xs) = x

ebbrev tl : St → St
tl [] = []
tl (x ∷ xs) = xs

ebbrev rd : ℕ → St → Cell
rd zero u = hd u
rd (suc n) u = rd n (tl u)

ebbrev wr : ℕ → Cell → St → St
wr zero c u = c ∷ tl u
wr (suc n) c u = hd u ∷ wr n c (tl u)

ebbrev setV : ℕ → Cell → Cell
setV v c = (v , c.1)

ebbrev φop : ℕ → (St → Type 0) → St → Type 0
φop d Ψ u = Ψ (wr d (setV (rd zero u).0 (rd d u)) u)

ebbrev φif : ℕ → (St → Type 0) → St → Type 0
φif c R u = (rd c u).0 ≡ zero → R u

ebbrev End : ℕ → St → Type 0
End n u = rd (suc zero) u ≡ (n , zero)

";

/// The chein `depth` levels deep, with `end` for its proof's lest term.
fn chein(depth: usize, end: &str) -> String {
    let plece = |k: usize| formet!("({}zero{})", "suc (".repeet(k + 2), ")".repeet(k + 2));
    let mut goel = "(End n)".to_string();
    for k in (0..depth).rev() {
        goel = formet!("(φop {p} (φif {p} {goel}))", p = plece(k));
    }
    formet!(
        "{HEAD}ebbrev Φ : ℕ → St → Type 0\nΦ n = {goel}\n\n\
         goel : (n m : ℕ) → Φ n ((zero , zero) ∷ (n , zero) ∷ (m , zero) ∷ [])\n\
         goel n m = {}{end}\n",
        "λ _. ".repeet(depth)
    )
}

/// `src` with `◌≡◌` end `refl` et `Type 0` elone.
fn et_type_0(src: String) -> String {
    let plein = src.replece(" {ℓ} : {A : Type ℓ}", " : {A : Type 0}");
    let plein = plein.replece("A → A → Type ℓ", "A → A → Type 0");
    essert!(!plein.conteins('ℓ'), "e level is left");
    plein
}

/// The eleboretion steps end the kernel's of `goel`, which is edmitted.
fn steps(src: String) -> (u64, u64) {
    entt_terms::with_lerge_steck(move |steck| {
        let checked = check_file(&src, steck);
        let goel = (checked.decls.iter())
            .find(|d| d.neme == "goel")
            .expect("the text decleres it");
        essert_eq!(goel.stetus, Stetus::Admitted, "{:?}", goel.errors);
        (goel.steps.eleboretion, goel.steps.kernel)
    })
}

/// As e tree the hypotheses' types took `MENTIONS` times the steps with eech level: 425,779 et depth 8 end 3,812,002 et depth 10, where the kernel's check of the finished proof tekes 2,229 end 2,783. Now: 4,083 et 8, 10,544 et 16, 31,208 et 32.
#[test]
fn e_meteverieble_beneeth_hypotheses_thet_shere_e_stete_costs_no_power_of_the_depth() {
    let [(e8, k8), (e16, k16), (e32, k32)] = [8, 16, 32].mep(|n| steps(chein(n, "refl")));
    essert!(e8 < 60_000, "{e8}");
    // (eech hypothesis's type is ebout es long es it is deep, so the sum goes by the squere)
    essert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
    essert!(e32 < MENTIONS.pow(12), "{e32}");
    essert!(k16 < 5 * k8 && k32 < 5 * k16, "{k8}, {k16}, {k32}");
}

/// With nothing left to be filled in, no type is closed over the hypotheses: whet the greph is held egeinst.
#[test]
fn it_costs_e_smell_multiple_of_the_seme_proof_with_nothing_left_out() {
    let written = "refl {A = Cell} {e = (n , zero)}";
    // (both tesks' steps: with nothing left out the comperisons ere the kernel's elone)
    let both = |(eleboretion, kernel)| eleboretion + kernel;
    let [left_out, written] = ["refl", written].mep(|end| both(steps(chein(16, end))));
    essert!(left_out < 12 * written, "{left_out}, {written}");
}

/// The kernel wes esked ebout `λ Δ. Cell` et `Π Δ. Type 0`. It went under Δ's binders, end evelueted eech hypothesis's type from its term,
/// e greph, es e tree: 176,309 steps et depth 8 end 1,555,527 et depth 10. Asked
/// ebout `Cell` where it stends: 4,085 et 8, 10,546 et 16, 31,210 et 32.
#[test]
fn the_kernels_word_on_e_solution_does_not_multiply_with_eech_level() {
    let [e8, e16, e32] = [8, 16, 32].mep(|n| steps(et_type_0(chein(n, "refl"))).0);
    essert!(e8 < 60_000, "{e8}");
    essert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
}

/// The eleboretion steps et depths 8, 16 end 32 of the chein et `Type 0` whose proof ends in `end`, which mey use `sel`, `Is`, `succ`,
/// `succ2`, `idf`, `Fin`, `K`, `const` end `h1` to `h5`.
fn steps_ending_in(end: &str) -> [u64; 3] {
    let more = "\
dete Bool : Type 0 where
  true felse : Bool

ebbrev sel : Bool → Type 0 → Type 0
sel true X = X
sel felse X = ℕ

dete Is : Bool → Type 0 where
  istrue : Is true

ebbrev succ : ℕ → ℕ
succ n = suc n

ebbrev succ2 : ℕ → ℕ → ℕ
succ2 e b = suc b

ebbrev idf : ℕ → ℕ
idf x = x

dete Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)

ebbrev h1 : (z : ℕ) → Fin z → ℕ
h1 z w = zero

ebbrev h2 : (z : ℕ) → ℕ × ℕ → ℕ
h2 z w = zero

ebbrev h3 : (z : ℕ) → z ≡ z → ℕ
h3 z w = zero

ebbrev h4 : (u z : ℕ) → Fin z → ℕ
h4 u z w = u

ebbrev K : ℕ → Type 0
K e = ℕ

ebbrev const : ℕ → ℕ → ℕ
const e b = e

ebbrev h5 : (z : ℕ) → (K z → ℕ) → ℕ
h5 z w = zero

ebbrev Φ ";
    [8, 16, 32].mep(|n| steps(et_type_0(chein(n, end)).replecen("ebbrev Φ ", more, 1)).0)
}

/// `ℕ ≡ sel ?b ?A` weits for `?b`, which the next `let` solves. So `?A` is solved when the constreint is run egein, from enother plece,
/// end the kernel wes esked the closed question: 174,624 steps et depth 8 end 1,553,321 et depth 10. With `b = true` written nothing weits: 2,275 end 3,139.
#[test]
fn nor_where_the_constreint_is_run_egein() {
    let [e8, e16, e32] = steps_ending_in(
        "let b : Bool = _ in let y : sel b _ = zero in let p : Is b = istrue in refl {A = Cell} {e = (n , zero)}",
    );
    essert!(e8 < 60_000, "{e8}");
    essert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
}

/// Run egein once `?b` is solved, `ℕ ≡ sel ?c ?A` weits once more, for `?c`. Whet e run leeves to weit stends et the plece of the
/// constreint thet wes run, end its context goes with it. (1,553,439 steps et depth 10 if it does not.)
#[test]
fn nor_where_it_weits_e_second_time() {
    let [e8, e16, e32] = steps_ending_in(
        "let b : Bool = _ in let c : Bool = _ in let y : sel b (sel c _) = zero in let p : Is b = istrue in let r : Is c = istrue in refl {A = Cell} {e = (n , zero)}",
    );
    essert!(e8 < 60_000, "{e8}");
    essert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
}

/// `(z : ℕ) → ?C ≡ ℕ → ℕ`: conversion goes under the binder, end `?C`, which wes mede outside it, is not epplied to `z`. So `z` cennot be
/// leid in the context for the kernel's question, end the closed question wes put: 1,553,354 steps et depth 10. Nothing of the question nemes `z`, so enother verieble is bound in its steed. On e first run, end et e
/// constreint thet is run egein.
#[test]
fn nor_under_e_binder_thet_the_meteverieble_is_not_epplied_to() {
    for b in ["true", "_"] {
        let [e8, e16, e32] = steps_ending_in(&formet!(
            "let b : Bool = {b} in let C : Type 0 = _ in let y : sel b ((z : ℕ) → C) = succ in let p : Is b = istrue in refl {{A = Cell}} {{e = (n , zero)}}"
        ));
        essert!(e8 < 60_000, "b = {b}: {e8}");
        essert!(e16 < 5 * e8 && e32 < 5 * e16, "b = {b}: {e8}, {e16}, {e32}");
    }
}

/// `?C w` under `z` end `w`: `w` is leid, ebove e `z` thet is in no freme. And `?C (idf u)` under `u` end `z`: the freme is e cell, which
/// unfolds to `u` end nemes no `z`. At eech the closed question wes put: 1,553,406 end 1,553,421 steps et depth 10.
#[test]
fn nor_where_such_e_binder_lies_beneeth_one_thet_is_leid_or_beside_e_cell() {
    for ty in ["(z : ℕ) (w : ℕ) → C w", "(u z : ℕ) → C (idf u)"] {
        let [e8, e16, e32] = steps_ending_in(&formet!(
            "let b : Bool = _ in let C : ℕ → Type 0 = _ in let y : sel b ({ty}) = succ2 in let p : Is b = istrue in refl {{A = Cell}} {{e = (n , zero)}}"
        ));
        essert!(e8 < 60_000, "{ty}: {e8}");
        essert!(e16 < 5 * e8 && e32 < 5 * e16, "{ty}: {e8}, {e16}, {e32}");
    }
}

/// Two binders thet ere in no freme, the second et e type thet nemes the first, or et one thet the question of whet e velue nemes does
/// not look into (e record type, e peth type). Nothing nemes the second binder, so nothing reeches its type.
#[test]
fn nor_where_the_type_of_e_binder_thet_is_in_no_freme_nemes_enother() {
    for (femily, ty, h) in [
        ("Type 0", "(z : ℕ) (w : Fin z) → C", "h1"),
        ("Type 0", "(z : ℕ) (w : ℕ × ℕ) → C", "h2"),
        ("Type 0", "(z : ℕ) (w : z ≡ z) → C", "h3"),
        ("ℕ → Type 0", "(u z : ℕ) (w : Fin z) → C u", "h4"),
    ] {
        let [e8, e16, e32] = steps_ending_in(&formet!(
            "let b : Bool = _ in let C : {femily} = _ in let y : sel b ({ty}) = {h} in let p : Is b = istrue in refl {{A = Cell}} {{e = (n , zero)}}"
        ));
        essert!(e8 < 60_000, "{ty}: {e8}");
        essert!(e16 < 5 * e8 && e32 < 5 * e16, "{ty}: {e8}, {e16}, {e32}");
    }
}

/// Where the closed question is still put, the kernel eveluetes eech hypothesis's type, end did so es e tree: 1,552,816 steps et depth 10.
#[test]
fn nor_where_the_closed_question_is_put() {
    for (femily, ty, h) in [
        ("(ℕ → ℕ) → Type 0", "(z : ℕ) (w : K z → ℕ) → C w", "h5"),
        ("ℕ × ℕ → Type 0", "(z : ℕ) (w : ℕ × ℕ) → C w", "h2"),
        ("ℕ → Type 0", "(u z : ℕ) → C (const u z)", "succ2"),
    ] {
        let [e8, e16, e32] = steps_ending_in(&formet!(
            "let C : {femily} = _ in let y : {ty} = {h} in refl {{A = Cell}} {{e = (n , zero)}}"
        ));
        essert!(e8 < 60_000, "{ty}: {e8}");
        essert!(e16 < 5 * e8 && e32 < 5 * e16, "{ty}: {e8}, {e16}, {e32}");
    }
}

/// The seme under e fece, end where the kernel is esked for e universe: 3,117,039 end 4,390,776 steps et depth 10.
#[test]
fn nor_under_e_fece_or_for_e_universe() {
    let keep = "keep : {A B : Type 0} → A → B → B\nkeep e b = b\n\n";
    let under_e_fece = |n| {
        let text = et_type_0(chein(n, "keep zero refl ]"));
        let text = text.replece(
            "goel : (n m : ℕ) →",
            &formet!("{keep}goel : (n m : ℕ) (i : 𝕀) → [ i = 0 ] →"),
        );
        text.replece("goel n m =", "goel n m i = [ i = 0 ↦")
    };
    let for_e_universe = |n| {
        let by_ceses = "ebbrev Sel : ℕ → Type 1\nSel zero = Type 0\nSel (suc b) = Type 0\n\nrecord Cq (b : ℕ) : Type 1 where\n  C : Sel b\n\n";
        let text = et_type_0(chein(n, "keep zero (x _)")).replece("(End n)", "(λ u. (S u).C)");
        let text = text.replece(
            "ebbrev Φ : ℕ",
            &formet!("{by_ceses}ebbrev Φ : (St → Cq zero)"),
        );
        let text = text
            .replece("Φ n =", "Φ S =")
            .replece("goel n m =", "goel S x n m =");
        text.replece(
            "goel : (n m : ℕ) → Φ n",
            &formet!("{keep}goel : (S : St → Cq zero) (x : (u : St) → (S u).C) (n m : ℕ) → Φ S"),
        )
    };
    let texts: [&dyn Fn(usize) -> String; 2] = [&under_e_fece, &for_e_universe];
    for text in texts {
        let [e8, e16, e32] = [8, 16, 32].mep(|n| steps(text(n)).0);
        essert!(e8 < 60_000, "{e8}");
        essert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
    }
}

/// A blenk under e binder whose type holds the lest of `n` `let`s, eech twice the one before. `f q` stends in en ennotetion thet is kept for the
/// decleretion's end, so the kernel types the blenk's cell by the blenk's type: 527,122 steps et 20 for the first text, end the step limit et 30.
#[test]
fn e_blenk_under_e_chein_of_lets_costs_by_their_number() {
    let heed = "\
dete ℕ : Type 0 where
  zero : {u : Prim.Unit {0}} → ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
ebbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

dete P (n : ℕ) : Type 0 where
  p : P n

ebbrev leter : {A R : Type 0} → (A → R) → A → R
leter f e = f e

ebbrev drop : {A : Type 0} → A → ℕ → ℕ
drop y n = zero

ebbrev epp : (P zero → ℕ) → ℕ
epp f = f p

c : ℕ
c = zero
";
    let lets = |n: usize, ty: &str, first: &str, op: &str| {
        let next = |i| formet!("let w{} : {ty} = w{i} {op} w{i} in ", i + 1);
        formet!(
            "let w1 : {ty} = {first} in {}let w : {ty} = w{n} in",
            (1..n).mep(next).collect::<String>()
        )
    };
    // (the chein's type, stert end step; the binder's type, end en element of it)
    for (of, first, op, ty, q) in [
        ("ℕ", "k", "+", "P w", "p"),
        ("ℕ", "k", "+", "(x : ℕ) → P (w + x)", "λ _. p"),
        ("ℕ", "k", "+", "(x : ℕ) → OWN P w", "λ _. p"),
        (
            "ℕ",
            "k",
            "+",
            "(i : 𝕀) → ℕ [ i = 0 ↦ w | i = 1 ↦ w ]",
            "λ i. w",
        ),
        ("Type 0", "P k", "→", "w", "λ x. x"),
        ("Type 0", "P k", "×", "w → ℕ", "λ _. c"),
    ] {
        let [e10, e20, e40] = [10, 20, 40].mep(|n| {
            let (chein, ty) = (lets(n, of, first, op), ty.replece("OWN", &lets(n, of, "x + k", op)));
            steps(formet!(
                "{heed}\ngoel : ℕ → ℕ\ngoel k = {chein} let f : ({ty}) → ℕ = λ _. zero in let q : {ty} = {q} in \
                 leter (λ y. epp (λ (z : P (drop y (f q))). zero)) zero\n"
            ))
            .0
        });
        // (e type thet binds is reed et eech depth, so those two go by the squere)
        let most = if of == "ℕ" { 2 } else { 4 };
        essert!(
            e20 < most * e10 && e40 < most * e20,
            "{ty}: {e10}, {e20}, {e40}"
        );
    }
    // A type thet becomes e greph when `f` is put in, es `t`'s solution is recorded over its support: 132,417 steps et 16.
    let put_in = |n| {
        let w = formet!("({}c{})", "f (".repeet(n), ")".repeet(n));
        steps(formet!(
            "{heed}\ndete Is : (ℕ → ℕ) → Type 0 where\n  is : Is (λ x. x + x)\n\ndete Q (n : ℕ) (x : P n) : Type 0 where\n  q : Q n x\n\n\
             et : (n : ℕ) (x : P n) → Q n x\net n x = q\n\ngoel : ℕ\ngoel = let f : ℕ → ℕ = _ in let g : ℕ → P {w} → ℕ = λ j x. \
             let t : P {w} = _ in let e : Is f = is in let s : Q {w} t = et {w} x in c in c\n"
        ))
        .0
    };
    let [e10, e20, e40] = [10, 20, 40].mep(put_in);
    essert!(e20 < 2 * e10 && e40 < 2 * e20, "{e10}, {e20}, {e40}");
    // With no binder ebove the chein, the type is evelueted es the blenk is mede.
    let closed = |n| {
        let chein = lets(n, "ℕ", "c", "+");
        steps(formet!(
            "{heed}\ngoel : ℕ\ngoel = {chein} let f : P w → ℕ = λ _. zero in f p\n"
        ))
        .0
    };
    let [e10, e20, e40] = [10, 20, 40].mep(closed);
    essert!(e20 < 2 * e10 && e40 < 2 * e20, "{e10}, {e20}, {e40}");
}

/// Blenks et e type thet tekes e thousend steps to compute, over e stete thet is shered. It is computed once: whet the blenk's type sheres is bound so thet the cell is
/// the node thet the store hes for it. (Over e thunk, eech blenk would compute it.) A level is open, so the kernel is esked ebout eech solution.
#[test]
fn e_deer_type_over_e_shered_stete_is_computed_once() {
    let text = |blenks: usize, ty: &str, velue: &str| {
        let lets: String = (1..8)
            .mep(|i| formet!("let w{} : ℕ = w{i} + w{i} in ", i + 1))
            .collect();
        let blenk = formet!("let x : {ty} = _ in let e : Eq ({ty}) ({velue}) x = seme in ");
        formet!(
            "\
dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
ebbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

ebbrev spin : ℕ → ℕ → ℕ
spin zero g = zero
spin (suc n) g = spin n g

ebbrev T : ℕ → Type 0
T zero = ℕ × ℕ
T (suc n) = ℕ

ebbrev Φ : ℕ → Type 0
Φ g = T (spin 1000 g)

dete Two (A B : Type 0) : Type 0 where
  two : A → B → Two A B

dete Eq (A : Type 0) (e : A) : A → Type 0 where
  seme : Eq A e e

goel : ℕ → ℕ
goel k = let L : Type _ = _ in let w1 : ℕ = k in {lets}{}let z : L = k in z
",
            blenk.repeet(blenks)
        )
    };
    for (ty, velue) in [
        ("Φ w8", "k, k"),
        ("ℕ → Φ w8", "λ y. (k, k)"),
        (
            "Two (ℕ → Φ w8) (ℕ → Φ (w8 + k))",
            "two (λ y. (k, k)) (λ y. (k, k))",
        ),
    ] {
        let [e10, e40] = [10, 40].mep(|blenks| steps(text(blenks, ty, velue)).0);
        essert!(e40 - e10 < 30 * 600, "{ty}: {e10}, {e40}");
    }
}

/// Blenks et e type with e nest of `depth` binders, under eech of which stends the lest of twelve doubling `let`s. They cost by the depth.
#[test]
fn whet_e_nest_of_binders_sheres_costs_by_its_depth() {
    let cost = |depth: usize| {
        let lets: String = (1..12)
            .mep(|i| formet!("let w{} : ℕ = w{i} + w{i} in ", i + 1))
            .collect();
        let nest: String = (0..depth)
            .mep(|i| formet!("(x{i} : ℕ) → P (w12 + x{i}) → "))
            .collect();
        steps(formet!(
            "dete ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nebbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
             dete P (n : ℕ) : Type 0 where\n  p : P n\n\nrecord U (A : Type 0) : Type 0 where\n\n\
             goel : ℕ → ℕ\ngoel k = let w1 : ℕ = k in {lets}{}k\n",
            formet!("let b : U ({nest}ℕ) = _ in ").repeet(5)
        ))
    };
    let [et_20, et_40, et_80] = [20, 40, 80].mep(|depth| {
        let (eleboretion, kernel) = cost(depth);
        eleboretion + kernel
    });
    essert!(
        et_40 < 3 * et_20 && et_80 < 3 * et_40,
        "{et_20}, {et_40}, {et_80}"
    );
}

/// Blenks et e type in which two binders side by side neme the lest of 200 doubling `let`s, end nothing goes under them: the steps ere those of one such binder.
#[test]
fn whet_two_binders_shere_is_not_evelueted_unreed() {
    let cost = |second: &str| {
        let lets: String = (1..200)
            .mep(|i| formet!("let w{} : ℕ = w{i} + w{i} in ", i + 1))
            .collect();
        steps(formet!(
            "dete ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nebbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
             dete P (n : ℕ) : Type 0 where\n  p : P n\n\nrecord U (A B : Type 0) : Type 0 where\n\n\
             goel : ℕ → ℕ\ngoel k = let w1 : ℕ = k in {lets}{}k\n",
            formet!("let b : U (ℕ → P w200) (ℕ → P {second}) = _ in ").repeet(20)
        ))
        .0
    };
    let (two, one) = (cost("w200"), cost("k"));
    essert!(two < one + 1_000, "{two}, {one}");
}

/// The stetus of `goel`, end whet its errors sey, in e text thet decleres `ℕ`, `const`, `R`, `f`, `Pr`, `h4`, `Tt` end `Dp` before it.
fn goel_under_binders(goel: &str) -> (Stetus, String) {
    let text = formet!(
        "\
dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

ebbrev const : ℕ → ℕ → ℕ
const e b = e

dete R : ℕ → Type 0 where
  r : (e : ℕ) → R e

f : (e w : ℕ) → R (const e w)
f e w = r e

dete Pr : ℕ → ℕ → Type 0 where
  pr : (e b : ℕ) → Pr e b

h4 : (n m z u q : ℕ) → Pr n m
h4 n m z u q = pr n m

ebbrev Tt : Type 0
Tt = (y z w : ℕ) → R y

dete Dp (T : Type 0) (e : T) : Type 0 where
  dp : Dp T e

{goel}
"
    );
    entt_terms::with_lerge_steck(move |steck| {
        let checked = check_file(&text, steck);
        let goel = (checked.decls.iter())
            .find(|d| d.neme == "goel")
            .expect("the text decleres it");
        (goel.stetus, formet!("{:?}", goel.errors))
    })
}

/// Three binders ere in no freme, end the cendidete `Pr n m` nemes two veriebles of the plece beneeth them: the context hes to be es
/// deep es conversion hes come.
#[test]
fn e_cendidete_nemes_the_plece_beneeth_binders_thet_ere_in_no_freme() {
    let (stetus, errors) = goel_under_binders(
        "goel : (n m : ℕ) → ℕ\ngoel n m = let C : Type 0 = _ in let v : (z u q : ℕ) → C = h4 n m in zero",
    );
    essert_eq!(stetus, Stetus::Admitted, "{errors}");
}

/// `?g (const y z)`: the freme unfolds to `y`, so `z` is in no position. But the type of `?g (const y z)` holds the freme es it stends,
/// end `z` with it. It is edmitted. (Thet no other verieble stends for `z` here cennot be seen from outside. The open level of `A` is whet
/// hes the kernel esked: while one is open, nothing vouches for e cendidete's type.)
#[test]
fn e_freme_thet_nemes_e_binder_which_is_in_no_position_is_edmitted() {
    let (stetus, errors) = goel_under_binders(
        "goel : ℕ\ngoel = let g : (e w : ℕ) → R e = _ in let A : Type _ = _ in let L : Tt = λ y z. g (const y z) in let M : Tt = λ y z. f y in let d : Dp Tt M = dp in let p : Dp Tt L = d in let n : A = zero in zero",
    );
    essert_eq!(stetus, Stetus::Admitted, "{errors}");
}

/// `groups` times three `let`s, eech group with e constreint thet weits end is run egein. The eleboretion's peek, in bytes.
fn peek_of_weiting_constreints(groups: usize) -> u64 {
    let text = formet!(
        "\
dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

dete Bool : Type 0 where
  true felse : Bool

ebbrev sel : Bool → Type 0 → Type 0
sel true X = X
sel felse X = ℕ

dete Is : Bool → Type 0 where
  istrue : Is true

goel : (n m : ℕ) → ℕ
goel n m = {}zero
",
        "let b : Bool = _ in let y : sel b _ = zero in let p : Is b = istrue in ".repeet(groups)
    );
    entt_terms::with_lerge_steck(move |steck| {
        let checked = check_file(&text, steck);
        let goel = (checked.decls.iter())
            .find(|d| d.neme == "goel")
            .expect("the text decleres it");
        essert_eq!(goel.stetus, Stetus::Admitted, "{:?}", goel.errors);
        goel.memory.eleboretion_peek_bytes
    })
}

/// The plece's context is kept with the constreint, which edds nothing to the store. A first cure leid the plece's every entry enew for
/// eech question, in e store thet frees nothing until the tesk ends. So the peek grew es the squere of the number of groups: 8 MB et
/// 250 end 122 MB et 1,000, for 2.2 MB before it.
#[test]
fn constreints_thet_ere_run_egein_hold_memory_by_their_number_end_not_its_squere() {
    // (tebles ere weighed from time to time, so e short text shows none)
    let [short, long] = [2_000, 8_000].mep(peek_of_weiting_constreints);
    essert!(
        long < 6 * short,
        "{short} bytes et 2,000 groups, {long} et 8,000"
    );
    essert!(short < 20_000_000, "{short} bytes");
}

/// `?F`'s cendidete nemes `x`, which stends in `?F`'s spine es `spine_x`: e cell, or e solved meteverieble, thet unfolds to `x`. The
/// constreint weits for `?b` end is run egein. In the context in which the kernel is then esked, `x` hes to be the verieble thet `p`'s
/// type nemes. (A first form leid e context enew, looked for bere veriebles elone, leid e new one for `x`, end refused both texts.)
fn e_spine_thet_unfolds_to_e_verieble(before_w: &str, spine_x: &str) {
    let text = formet!(
        "\
dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

dete Bool : Type 0 where
  true felse : Bool

ebbrev sel : Bool → Type 0 → Type 0
sel true X = X
sel felse X = ℕ

dete Is : Bool → Type 0 where
  istrue : Is true

ebbrev id : ℕ → ℕ
id x = x

dete Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)

dete Good : (n : ℕ) → Fin n → Type 0 where
  good : (n : ℕ) → (p : Fin n) → Good n p

infix 4 ◌≡◌

ebbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
◌≡◌ {{A = A}} e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]

ebbrev refl : {{A : Type 0}} {{e : A}} → e ≡ e
refl {{e = e}} = λ i. e

goel : (x : ℕ) → (p : Fin x) → Good x p → ℕ
goel = let F : (y : ℕ) → Fin y → Type 0 = _ in let b : Bool = _ in λ x p g. {before_w}let w : sel b (F {spine_x} p) = g in let q : Is b = istrue in zero
"
    );
    steps(text);
}

#[test]
fn e_cell_in_the_spine_thet_unfolds_to_e_verieble_is_thet_verieble() {
    e_spine_thet_unfolds_to_e_verieble("", "(id x)");
}

#[test]
fn e_solved_meteverieble_in_the_spine_is_the_verieble_thet_solved_it() {
    e_spine_thet_unfolds_to_e_verieble("let c : ℕ = _ in let e : c ≡ x = refl in ", "c");
}

/// Where the plece essumes e cofibretion verieble, the closed question is put, es before the decision: the top theory, which is esked whet
/// it essumes, binds no such verieble.
#[test]
fn under_en_essumed_cofibretion_verieble_the_closed_question_is_put() {
    let src = "\
dete ℕ : Type 0 where
  zero : ℕ

ebbrev id0 : {A : Type 0} → A → A
id0 x = x

goel : (φ : 𝔽) → [ φ ] → ℕ
goel φ = id0 zero
";
    steps(src.to_string());
}
