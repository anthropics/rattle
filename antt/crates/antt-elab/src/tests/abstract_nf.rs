// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt nf` says what a definition computes to, with EVERYTHING unfolded: abstract definitions too, whoever may unfold them in
//! a proof (spec §4.14, "What is shown"). And what it prints is read back as a body at the definition's own signature.

use crate::session::{CheckOptions, Status, check_file, check_file_with};

/// The normal forms of `names` in `text`, which is admitted whole.
fn normal_forms(text: &str, names: &'static [&'static str]) -> Vec<String> {
    let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{text}");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
        let nf = |name: &&str| c.normal_form(name).expect("within the limits");
        names.iter().map(nf).collect()
    })
}

/// An abstract definition's normal form is its value, and not its own name. `four` has no `unfolding` line, since its check
/// needs none, and its value goes through `two` and `double`, which are abstract as well.
#[test]
fn the_normal_form_of_an_abstract_definition_is_its_value() {
    let text = "double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\n\
                two : ℕ\ntwo = suc (suc zero)\n\nfour : ℕ\nfour = double two\n";
    assert_eq!(
        normal_forms(text, &["two", "four"]),
        ["suc (suc zero)", "suc (suc (suc (suc zero)))"]
    );
}

/// So is an abbreviation's that mentions an abstract definition.
#[test]
fn the_normal_form_of_an_abbreviation_goes_through_what_is_abstract() {
    let text = "two : ℕ\ntwo = suc (suc zero)\n\nabbrev three : ℕ\nthree = suc two\n";
    assert_eq!(normal_forms(text, &["three"]), ["suc (suc (suc zero))"]);
}

/// Which types are propositions by their shape: a call at such a type stays, and a call at any other is computed.
#[test]
fn a_call_stays_where_its_type_is_a_proposition_by_its_shape() {
    let above = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\n\
        data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
        data Le : ℕ → ℕ → Type 0 where\n  z : {n : ℕ} → Le zero n\n  s : {m n : ℕ} → Le m n → Le (suc m) (suc n)\n\n\
        data Steps : ℕ → ℕ → Type 0 where\n  here : {n : ℕ} → Steps n n\n  on : {m n : ℕ} → Steps m n → Steps m (suc n)\n\n\
        data Vec (A : Type 0) : ℕ → Type 0 where\n  none : Vec A zero\n  more : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\n\
        data Acc : ℕ → Type 0 where\n  acc : {x : ℕ} → ((y : ℕ) → Le (suc y) x → Acc y) → Acc x\n\n\
        data At : S¹ → Type 0 where\n  at : At base\n\n\
        data Set : Type 0 where\n  of : S¹ → Set\n  hub : (S¹ → Set) → Set\n  spoke : (p : S¹) (f : S¹ → Set) (i : 𝕀) → Set [ i = 0 ↦ hub f | i = 1 ↦ f p ]\n\n\
        abbrev C : Type 0\nC = S¹\n\n\
        data Book : Type 0 where\n  page : Book\n  spine : (C → Book) → Book\n  leaf : (f : C → Book) (p : C) (i : 𝕀) → Book [ i = 0 ↦ spine f | i = 1 ↦ f p ]\n\n\
        mutual\n  data Ring : Type 0 where\n    on : Ring\n    round : (i : 𝕀) → Ring [ i = 0 ↦ on | i = 1 ↦ on ]\n  data None : Type 0 where\n\n\
        data Free : Type 0 where\n  free : Free\n  idle : (None → Free) → Free\n  never : (p : None) (f : None → Free) (i : 𝕀) → Free [ i = 0 ↦ idle f | i = 1 ↦ f p ]\n\n\
        data Ray : Type 0 where\n  from : Ray\n  to : (i : 𝕀) → Ray [ i = 0 ↦ from ]\n\n\
        data Fan : Type 0 where\n  mid : (Ray → Fan) → Fan\n  end : Fan\n  rib : (p : Ray) (f : Ray → Fan) (i : 𝕀) → Fan [ i = 0 ↦ mid f | i = 1 ↦ f p ]\n\n\
        data Cone : Type 0 where\n  tip : Cone\n  ray : (p : S¹) (f : S¹ → Cone) (i : 𝕀) → Cone [ i = 0 ↦ f p | i = 1 ↦ f p ]\n\n\
        record Both : Type 0 where\n  one : Le zero zero\n  two : Path ℕ zero zero\n\n";
    let cases = [
        ("Le zero zero", "z", true),
        ("Id ℕ zero zero", "refl", true),
        ("Path (List ℕ) nil nil", "λ i. nil", true),
        (
            "Path (ℕ → ℕ × ℕ) (λ n. (n, n)) (λ n. (n, n))",
            "λ i n. (n, n)",
            true,
        ),
        ("∥ ℕ ∥₁", "∣ zero ∣₁", true),
        ("Path Set (of base) (of base)", "λ i. of (loop i)", true),
        ("Set", "of base", false),
        ("Path Cone tip tip", "λ i. tip", false),
        ("Path Fan end end", "λ i. end", false),
        ("Path Book page page", "λ i. page", true),
        ("Path Free free free", "λ i. free", false),
        ("Vec Unit (suc zero)", "more tt none", true),
        ("Acc zero", "acc (λ y l. elim l [ ])", true),
        ("(n : ℕ) → ⊥ → Le n zero", "λ n b. absurd b", true),
        ("Both", "record { one = z; two = λ i. zero }", true),
        ("ℕ", "zero", false),
        ("Dec ℕ", "yes zero", false),
        ("Vec ℕ (suc zero)", "more zero none", false),
        ("Steps zero zero", "here", false),
        ("Path S¹ base base", "λ i. loop i", false),
        ("Id S¹ base base", "refl", false),
        ("Path (List S¹) nil nil", "λ i. nil", false),
        ("Path (List (List S¹)) nil nil", "λ i. nil", false),
        ("At base", "at", false),
        ("Path (Type 0) ℕ ℕ", "λ i. ℕ", false),
        ("(i : 𝕀) → ℕ [ ]", "λ i. zero", false),
        ("(i : 𝕀) → ℕ [ i = 0 ↦ zero ]", "λ i. zero", false),
        ("(n : ℕ) × Le zero n", "(zero, z)", false),
    ];
    antt_terms::with_large_stack(move |stack| {
        for (ty, value, stays) in cases {
            let text =
                format!("{above}given : {ty}\ngiven = {value}\n\nasked : {ty}\nasked = given\n");
            let c = check_file(&text, stack);
            assert!(c.accepted(), "{text}");
            let (nf, left) = c
                .normal_form_keeping_proofs("asked", (usize::MAX, false))
                .expect("small");
            let stayed = left == crate::session::Left::Proofs;
            assert_eq!((nf == "given", stayed), (stays, stays), "{ty}: {nf}");
        }
    });
}

/// A type that is wanted in head form and is stuck on an abstract definition: the refusal names that definition, though the
/// declaration's text does not mention it (a computation came to it). With the name on the line the declaration is admitted.
#[test]
fn a_type_that_is_stuck_on_an_abstract_definition_is_told_so() {
    let text = |line: &str| {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n\ndata B : Type 0 where\n  yes : B\n  no : B\n\n\
             inner : B → B\ninner b = b\n\nabbrev outer : B → B\nouter b = inner b\n\n\
             abbrev Pick : B → Type 0\nPick yes = ℕ × ℕ\nPick no = ℕ\n\n\
             p : Pick (outer yes)\n{line}p = (zero, zero)\n"
        )
    };
    let (stuck, open) = (text(""), text("unfolding inner\n"));
    let said = antt_terms::with_large_stack(move |_| {
        let c = check_file(&stuck, antt_terms::StackBudget::UNLIMITED);
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        (p.errors.iter().map(|e| e.message.finding())).collect::<Vec<String>>()
    });
    assert!(
        said.iter().any(|m| m.contains("a tuple is checked against")
            && m.contains("antt would have to unfold `")
            && m.contains("inner`, which does not unfold here")),
        "{said:?}"
    );
    let admitted = antt_terms::with_large_stack(move |_| {
        let c = check_file(&open, antt_terms::StackBudget::UNLIMITED);
        c.stopped.is_none() && c.decls.iter().all(|d| d.status == Status::Admitted)
    });
    assert!(admitted);
}

/// The normal form of `name` in `text`, after checking that it reads back: `text` is checked again with a definition `again` after it, whose level
/// parameters are `levels`, whose type is what `antt type` prints for `name`, and whose body is the normal form as it is printed. Nothing is
/// refused (holes are allowed), and the normal form of `again` is the same text.
fn read_back(text: &str, levels: &str, name: &'static str) -> String {
    read_back_unfolding(text, levels, "", name)
}

/// [`read_back`], where `again` has the line `unfolding` after its signature (empty, or a whole line with its line end).
fn read_back_unfolding(text: &str, levels: &str, unfolding: &str, name: &'static str) -> String {
    let ask = |text: String, name: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let c = check_file_with(&text, options);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                let stands = matches!(d.status, Status::Admitted | Status::HasHoles);
                assert!(stands, "{} in\n{text}", d.name);
            }
            let nf = c.normal_form(name).expect("within the limits");
            (nf, c.ty(name).expect("admitted"))
        })
    };
    let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{text}");
    let (nf, ty) = ask(text.clone(), name);
    let pasted = format!("{text}\nabbrev again{levels} : {ty}\n{unfolding}again = {nf}\n");
    assert_eq!(ask(pasted, "again").0, nf);
    nf
}

/// A body goes by its signature: at an implicit position antt binds a variable itself, unless the text has `{x}` there (spec §4.11, "implicit
/// λ-insertion"). So a λ of the normal form that stands at such a position is printed in braces. With plain binders the text is refused.
#[test]
fn a_normal_form_binds_an_implicit_position_in_braces() {
    let k = "abbrev k : {A : Type 0} (x : A) {B : Type 0} → B → A\nk x y = x\n";
    assert_eq!(read_back(k, "", "k"), "λ {A} x {B} y. x");
    let two = "abbrev two : {A B : Type 0} → A → B → A\ntwo a b = a\n";
    assert_eq!(read_back(two, "", "two"), "λ {A} {B} a b. a");
    let plain = "abbrev k : {A : Type 0} (x : A) {B : Type 0} → B → A\nk = λ A x B y. x\n";
    let refused_as = antt_terms::with_large_stack(move |_| {
        let c = check_file(plain, antt_terms::StackBudget::UNLIMITED);
        c.decls[0].errors[0].kind.clone()
    });
    assert_eq!(
        refused_as,
        crate::elab::error::ElabErrorKind::ExpectedFunctionType
    );
}

/// A hypothesis that is printed in front of a system reads otherwise in each of its faces, so it is printed as `0 = 0`.
#[test]
fn a_hypothesis_that_is_lifted_out_of_a_system_reads_back() {
    let text = "abbrev v : (i k : 𝕀) (φ : 𝔽) (a : ℕ) → [ i = 0 ∨ i = 1 ] → [ i = k ] → [ φ ] → {_ : Unit {0}} → ℕ\nv i k φ a = a\n";
    let nf = read_back(text, "", "v");
    assert!(nf.contains("[ i = 0 ∨ i = 1 ↦ [ 0 = 0 ↦ "), "{nf}");
}

/// A subtype or a `{_ : A}` between two faces is not written, and the outer face is.
#[test]
fn a_system_behind_what_is_not_written_reads_back() {
    let behind = "(i j : 𝕀) (φ : 𝔽) (a b : ℕ) → [ φ ] → [ i = 0 ] → {_ : Unit {0}} →";
    for text in [
        "abbrev v : (i : 𝕀) → [ i = 0 ] → (([ i = 1 ] → ℕ) [ ])\nv i = [ i = 0 ↦ [ ] ]\n"
            .to_string(),
        format!("abbrev v : {behind} [ i = 1 ] → ℕ\nv i j φ a b = [ φ ↦ [ ] ]\n"),
        format!(
            "abbrev v : {behind} [ j = 0 ∨ j = 1 ] → ℕ\nv i j φ a b = [ φ ↦ [ j = 0 ↦ a | j = 1 ↦ b ] ]\n"
        ),
    ] {
        read_back(&text, "", "v");
    }
}

/// No text can bind or give what is declared `{_ : A}`, so a print leaves it out.
#[test]
fn a_normal_form_leaves_out_an_implicit_position_with_no_name() {
    let text = "record U : Type 0 where\n\ndata D : Type 0 where\n  d : {_ : U} → ℕ → D\n\n\
                abbrev f : {_ : U} → ℕ → {_ : U} → D → D\nf n (d m) = d n\n";
    let nf = read_back(text, "", "f");
    assert!(
        nf.starts_with("λ n x") && nf.ends_with("[ d m ↦ d n ]"),
        "{nf}"
    );
}

/// At an instance position the binder, and an argument, stand in `⦃ ⦄`.
#[test]
fn a_normal_form_has_the_brackets_of_each_position() {
    let k = "abbrev k : {A : Type 0} ⦃o : A⦄ → A → A\nk ⦃o = x⦄ y = x\n";
    assert_eq!(read_back(k, "", "k"), "λ {A} ⦃o = x⦄ y. x");
    let boxed = "data Box : Type 0 where\n  box : ⦃n : ℕ⦄ → ℕ → Box\n\n\
                 abbrev swap : Box → Box\nswap (box ⦃n⦄ m) = box ⦃n = m⦄ n\n";
    let nf = read_back(boxed, "", "swap");
    assert!(nf.ends_with("[ box ⦃n = n⦄ m ↦ box ⦃n = m⦄ n ]"), "{nf}");
}

/// The faces of a system are read by the signature as the body is, so a λ at an implicit position there has braces too.
#[test]
fn a_normal_form_binds_an_implicit_position_at_a_face_in_braces() {
    let f = "abbrev f : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → ℕ → {A : Type 0} → (A → A) → A → A\n\
             f i = [ i = 0 ↦ λ b g x. x | i = 1 ↦ λ b g x. g x ]\n";
    assert_eq!(
        read_back(f, "", "f"),
        "λ (i : 𝕀). [ i = 0 ↦ λ b {A} g x. x | i = 1 ↦ λ b {A} g x. g x ]"
    );
}

/// A λ past the telescope's end has a plain binder, and so has one inside the body. A level parameter is no binder of the term.
#[test]
fn a_normal_forms_other_binders_are_plain() {
    let more = "abbrev Fun : Type 0 → Type 0\nFun A = A → A\n\n\
                abbrev more : {A : Type 0} → Fun A\nmore = λ x. x\n";
    assert_eq!(read_back(more, "", "more"), "λ {A} x. x");
    let inside = "abbrev inside : {A : Type 0} → ((A → A) → A) → A\ninside f = f (λ x. x)\n";
    assert_eq!(read_back(inside, "", "inside"), "λ {A} f. f (λ x. x)");
    let lev = "abbrev lev {ℓ} : {A : Type ℓ} → A → A\nlev x = x\n";
    assert_eq!(read_back(lev, " {ℓ}", "lev"), "λ {A} x. x");
}

/// The name in the braces is the position's. A variable of another name is bound after the `=`: one that cannot be spelled like the position,
/// here because the body names the data type `T`, and one that its author named otherwise.
#[test]
fn an_implicit_binder_of_another_name_is_bound_beside_the_positions() {
    let text = "data T : Type 0 where\n  t : T\n\nabbrev T2 : Type 0\nT2 = T\n\n\
                abbrev clash : {T : Type 0} → T → Type 0\nclash x = T2\n\n\
                abbrev renamed : {A : Type 0} → A → A\nrenamed = λ {A = B} x. x\n";
    assert_eq!(read_back(text, "", "clash"), "λ {T = T'} x. T");
    assert_eq!(read_back(text, "", "renamed"), "λ {A = B} x. x");
}

/// `{-` opens a comment and `-}` closes one, so a space keeps each brace from such a name.
#[test]
fn a_brace_is_kept_from_a_name_that_begins_or_ends_with_a_dash() {
    let text = "abbrev dashed : { -x- : Type 0 } → -x- → -x-\ndashed y = y\n";
    assert_eq!(read_back(text, "", "dashed"), "λ { -x- } y. y");
}

/// A definition in a `mod _` block takes the block's parameters first, each as the block declares it, and `antt type` prints them so.
#[test]
fn a_blocks_parameters_are_bound_as_the_block_declares_them() {
    let text =
        "mod _ {A : Type 0} (a : A) where\n  abbrev pick : {B : Type 0} → B → A\n  pick b = a\n";
    assert_eq!(read_back(text, "", "pick"), "λ {A} a {B} b. a");
}

/// A dimension, a cofibration and a face's proof each take a position of the telescope, and the proof is not written.
#[test]
fn the_positions_are_counted_through_every_sort_of_binder() {
    let text = "abbrev under : (i : 𝕀) (φ : 𝔽) → [ φ ] → {A : Type 0} → A → A\nunder i φ x = x\n";
    assert_eq!(
        read_back(text, "", "under"),
        "λ (i : 𝕀) (φ : 𝔽). λ {A} x. x"
    );
}

/// Under a disjunction a normal form is a system. antt binds an implicit position in front of it, and reads no system that is applied.
#[test]
fn an_implicit_position_is_bound_in_front_of_a_system() {
    let text = "abbrev one : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → {A : Type 0} → A → A\none i x = x\n\n\
                abbrev two : (i j : 𝕀) → [ i = 0 ∨ i = 1 ] → [ j = 0 ∨ j = 1 ] → {A B : Type 0} → A → B → A\ntwo i j x y = x\n\n\
                abbrev dead : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ] → {A : Type 0} → A → A\ndead i x = x\n";
    assert_eq!(
        read_back(text, "", "one"),
        "λ (i : 𝕀). λ {A}. [ i = 0 ↦ λ x. x | i = 1 ↦ λ x. x ]"
    );
    let inner = "[ j = 0 ↦ λ x y. x | j = 1 ↦ λ x y. x ]";
    assert_eq!(
        read_back(text, "", "two"),
        format!("λ (i : 𝕀) (j : 𝕀). λ {{A}} {{B}}. [ i = 0 ↦ {inner} | i = 1 ↦ {inner} ]")
    );
    assert_eq!(
        read_back(text, "", "dead"),
        "λ (i : 𝕀). λ {A}. [ i = 0 ↦ λ x. x | i = 1 ↦ [ ] ]"
    );
}

/// `g`'s normal form has no λ at `{A}`: it is stuck on `n` there. antt binds `A` all the same, and would hold the `elim` against `A → A`. So the
/// print binds it too, and applies the `elim` to it; `g2` has two such positions. `g3`'s is stuck at an explicit position: there antt binds nothing more and holds the rest
/// against the rest of the type, so nothing is added.
#[test]
fn a_normal_form_with_no_lambda_at_an_implicit_position_is_expanded_there() {
    let text = "abbrev h : (n : ℕ) (A : Type 0) → A → A\n\
                h n = elim n [ zero ↦ λ A x. x | suc m ↦ λ A x. x ]\n\n\
                abbrev g : (n : ℕ) {A : Type 0} → A → A\ng = h\n\n\
                abbrev h3 : (n m : ℕ) (A : Type 0) → A → A\n\
                h3 n = elim n [ zero ↦ λ m A x. x | suc k ↦ λ m A x. x ]\n\n\
                abbrev g3 : (n m : ℕ) {A : Type 0} → A → A\ng3 = h3\n\n\
                abbrev h2 : (n : ℕ) (A B : Type 0) → A → B → A\n\
                h2 n = elim n [ zero ↦ λ A B a b. a | suc m ↦ λ A B a b. a ]\n\n\
                abbrev g2 : (n : ℕ) {A B : Type 0} → A → B → A\ng2 = h2\n";
    assert_eq!(
        read_back(text, "", "g"),
        "λ n {A}. (elim n as (λ x. (A' : Type 0) → A' → A') [ zero ↦ λ A' x. x | suc m ↦ λ A' x. x ]) A"
    );
    assert_eq!(
        read_back(text, "", "g2"),
        "λ n {A} {B}. (elim n as (λ x. (A' : Type 0) → (B' : Type 0) → A' → B' → A') \
         [ zero ↦ λ A' B' a b. a | suc m ↦ λ A' B' a b. a ]) A B"
    );
    assert_eq!(
        read_back(text, "", "g3"),
        "λ n. elim n as (λ x. ℕ → (A : Type 0) → A → A) [ zero ↦ λ m A x. x | suc k ↦ λ m A x. x ]"
    );
}

/// antt reads the value of a record's field by the field's declared telescope, as it reads a body by its signature. The literal is found under the
/// λs and in a tuple, where the declared type shows which record it is of, be it through a shorthand. A record's parameters are no positions of
/// the field's own type.
#[test]
fn a_fields_value_binds_the_fields_implicit_positions_in_braces() {
    let text = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
                pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                abbrev idFam : Fam\nidFam = record { F = λ X. X ; map = λ f x. f x }\n\n\
                abbrev famOf : {A : Type 0} → A → Fam × ℕ\nfamOf a = (idFam , zero)\n\n\
                abbrev Short : Type 1\nShort = Fam\n\nabbrev short : Short\nshort = idFam\n\n\
                record Alg (C D : Type 0) : Type 1 where\n  pub op : {X : Type 0} → (X → C) → X → C\n\n\
                abbrev alg : Alg ℕ ℕ\nalg = record { op = λ f x. f x }\n";
    assert_eq!(
        read_back(text, "", "idFam"),
        "record {F = λ X. X; map = λ {X} {Y} f x. f x}"
    );
    assert_eq!(
        read_back(text, "", "famOf"),
        "λ {A} a. (record {F = λ X. X; map = λ {X} {Y} f x. f x}, zero)"
    );
    assert_eq!(
        read_back(text, "", "short"),
        "record {F = λ X. X; map = λ {X} {Y} f x. f x}"
    );
    assert_eq!(read_back(text, "", "alg"), "record {op = λ {X} f x. f x}");
}

/// A λ of the normal form binds a variable whose type the declared type shows. So that variable tells which record it is of, and the implicit
/// arguments of a field that is projected from it are written by name. So too in a λ that is an argument of a definition's call (`Takes` has a
/// hole, so its call is stuck).
#[test]
fn a_field_of_a_variable_that_a_normal_form_binds_takes_its_implicit_arguments_by_name() {
    let text = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
                pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                abbrev lift : (M : Fam) → (ℕ → ℕ) → M.F ℕ → M.F ℕ\nlift M f = M.map f\n\n\
                Takes : ((M : Fam) → (ℕ → ℕ) → M.F ℕ → M.F ℕ) → Type 0\nTakes = ?\n\n\
                abbrev given : Type 0\ngiven = Takes (λ M f. M.map f)\n";
    assert_eq!(
        read_back(text, "", "lift"),
        "λ M f. M.map {X = ℕ} {Y = ℕ} f"
    );
    assert_eq!(
        read_back(text, "", "given"),
        "Takes (λ M f. M.map {X = ℕ} {Y = ℕ} f)"
    );
}

/// `held` has a hole, so it has no body and is its own normal form. Its declared type tells which record it is of, so the implicit arguments
/// of a field that is projected from it are written by name.
#[test]
fn a_field_of_a_definition_with_no_body_takes_its_implicit_arguments_by_name() {
    let text = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
                pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                held : Fam\nheld = ?\n\n\
                abbrev via : (ℕ → ℕ) → held.F ℕ → held.F ℕ\nvia = held.map\n";
    assert_eq!(read_back(text, "", "via"), "held.map {X = ℕ} {Y = ℕ}");
}

/// In each of these places the value of a record literal's field binds the field's implicit positions in braces, and the normal form reads back.
/// `antt nf` unfolds everything, so it sees through an abstract definition too: that print is read under
/// the definition's own `unfolding` line.
#[test]
fn a_record_literal_is_found_wherever_the_declared_types_tell_its_record() {
    const FAM: &str = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
                       pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                       abbrev idFam : Fam\nidFam = record { F = λ X. X ; map = λ f x. f x }\n\n";
    const LITERAL: &str = "record {F = λ X. X; map = λ {X} {Y} f x. f x}";
    // what is declared after `Fam` and `idFam`; `t`'s `unfolding` line; the normal form of `t`, with `#` for the literal
    let cases = [
        (
            "data Holds : Type 1 where\n  holds : Fam → Holds\n\nabbrev t : Holds\nt = holds idFam\n",
            "",
            "holds #",
        ),
        (
            "data Wrap (A : Type 1) : Type 1 where\n  wrap : A → Wrap A\n\nabbrev t : Wrap Fam\nt = wrap idFam\n",
            "",
            "wrap #",
        ),
        (
            "abbrev t : Path Fam idFam idFam\nt = λ i. idFam\n",
            "",
            "λ i. #",
        ),
        (
            "abbrev t : ℕ → Fam\nt n = elim n [ zero ↦ idFam | suc m ↦ idFam ]\n",
            "",
            "λ n. elim n as (λ x. Fam) [ zero ↦ # | suc m ↦ # ]",
        ),
        (
            "Takes : Fam → Type 0\nTakes = ?\n\nabbrev t : Type 0\nt = Takes idFam\n",
            "",
            "Takes #",
        ),
        (
            "data Tag : Fam → Type 1 where\n  tag : (M : Fam) → Tag M\n\nTakes : {M : Fam} → Tag M → Type 0\nTakes = ?\n\n\
             abbrev t : Type 0\nt = Takes {M = idFam} (tag idFam)\n",
            "",
            "Takes (tag #)",
        ),
        (
            "record Has (A : Type 1) : Type 1 where\n  pub it : A\n\nabbrev t : Has Fam\nt = record { it = idFam }\n",
            "",
            "record {it = #}",
        ),
        (
            "abbrev Two : Type 1 → Type 1\nTwo A = A × A\n\nabbrev t : Two Fam\nt = (idFam , idFam)\n",
            "",
            "(#, #)",
        ),
        (
            "abbrev To : Type 1 → Type 1\nTo A = ℕ → A\n\nabbrev t : To Fam\nt = λ n. idFam\n",
            "",
            "λ n. #",
        ),
        (
            "T : Type 1\nT = Fam\n\nabbrev t : T\nunfolding T\nt = idFam\n",
            "unfolding T\n",
            "#",
        ),
        // (in a type: the ends of a path type, and a face of an extension type's system, are held against the type that is written before them)
        (
            "abbrev t : Type 1\nt = Path Fam idFam idFam\n",
            "",
            "Path Fam # #",
        ),
        (
            "abbrev t : Type 1\nt = (i j : 𝕀) → Fam [ i = 0 ↦ idFam | j = 0 ↦ idFam ]\n",
            "",
            "(i j : 𝕀) → Fam [ i = 0 ↦ # | j = 0 ↦ # ]",
        ),
        // (the cap and the tubes of a composition that stays, at a higher inductive type, are held against its type, which the kernel's term states; so are
        // the two parts of a `vin`, against the two types that it carries)
        (
            "data H : Type 1 where\n  d : Fam → H\n  loop : (i : 𝕀) → H [ i = 0 ↦ d idFam | i = 1 ↦ d idFam ]\n\n\
             abbrev t : (i : 𝕀) → H\nt i = hcom 0 1 (d idFam) [ i = 0 ↦ j. d idFam | i = 1 ↦ j. d idFam ]\n",
            "",
            "λ (i : 𝕀). hcom 0 1 (d #) [ i = 0 ↦ j. d # | i = 1 ↦ j. d # ]",
        ),
        (
            "abbrev Fib : (A C : Type 1) (f : A → C) (c : C) → Type 1\nFib A C f c = (a : A) × Path C (f a) c\n\n\
             abbrev Contr : (C : Type 1) → Type 1\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
             abbrev Eqv : (A C : Type 1) → Type 1\nEqv A C = (f : A → C) × ((c : C) → Contr (Fib A C f c))\n\n\
             abbrev t : (e : Eqv Fam Fam) (i : 𝕀) → V i Fam Fam e\nt e i = vin i idFam (e.0 idFam)\n",
            "",
            "λ e. λ (i : 𝕀). let x : V i Fam Fam e = vin i # (e.0 #) in x",
        ),
        // (What a `coe` moves is held against its line's body, and a `let`'s body against what the `let` is. Each stands in the type of `t`, which is pasted as a
