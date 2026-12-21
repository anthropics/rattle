// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms that an error's sentence quotes, as data in the report ([`crate::report::terms_json`]; s7 §7.2).

use crate::report::terms_json;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
use serde_json::{Value, json};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  false true : Bool

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero

";

fn check(text: &str) -> Checked {
    let src = format!("{HEAD}{text}");
    antt_terms::with_large_stack(move |stack| {
        let modules = &mut MemoryModules(Default::default());
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
    })
}

/// The first error of `name`: its words, and what [`terms_json`] and then [`crate::report::beneath_json`] write for it.
fn told(c: &Checked, name: &str) -> (String, Value) {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = d.errors.first().expect("an error");
    let mut o = json!({});
    terms_json(&mut o, &e.message);
    // (as the report does: it must leave no key `terms` on an error that lists no term)
    crate::report::beneath_json(&mut o, &e.message, &e.related);
    (e.words().into_owned(), o)
}

/// A mismatch's two types are listed in the order in which the sentence has them, each as the sentence spells it.
#[test]
fn the_terms_of_a_sentence_are_listed_in_its_order_and_in_its_words() {
    let c = check("f : (n : ℕ) → Vec Bool n → Vec ℕ (suc n)\nf n v = v\n");
    let (words, o) = told(&c, "f");
    assert_eq!(
        o["terms"],
        json!([
            {"text": "Vec ℕ (suc n)", "in": "finding"},
            {"text": "Vec Bool n", "in": "finding"},
        ]),
        "{words}"
    );
    let mut from = 0;
    for term in o["terms"].as_array().unwrap() {
        let quoted = format!("`{}`", term["text"].as_str().unwrap());
        from += words[from..].find(&quoted).expect(&words) + quoted.len();
    }
}

/// Where the clause in front of a refusal quotes what its two sides compute to whole, those two are listed too, before the sentence's own, and the words are as
/// they were.
#[test]
fn what_the_two_sides_compute_to_is_listed_where_it_is_quoted_whole() {
    let c = check(&format!(
        "plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
         data P : ℕ → Type 0 where\n\n\
         abbrev F : ℕ → Type 0\nF k = P (suc (plus k zero))\n\nabbrev G : ℕ → Type 0\nG k = P (suc k)\n\n\
         q : (n : ℕ) → G n → F n\nq n x = x\n\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  refl : Eq A a a\n\n\
         abbrev two : ℕ → ℕ\ntwo k = plus k zero\n\n\
         stuck : (n : ℕ) → Eq ℕ (two n) n\nstuck n = refl\n\n\
         data R (A : Type 0) : ℕ → Type 0 where\n\n\
         abbrev FR : {{A : Type 0}} → A → ℕ → Type 0\nFR {{A = A}} a k = R A (suc (plus k zero))\n\n\
         abbrev GR : {{A : Type 0}} → A → ℕ → Type 0\nGR {{A = A}} a k = R A (suc k)\n\n\
         r : {{A : Type 0}} → (a : A) → (n : ℕ) → GR a n → FR a n\nr a n x = x\n\n\
         abbrev FL : ℕ → Type 0\nFL k = P ({LONG}(plus k zero){CLOSE})\n\nabbrev GL : ℕ → Type 0\nGL k = Eq ℕ ({LONG}k{CLOSE}) k\n\n\
         long : (n : ℕ) → GL n → FL n\nlong n x = x\n\n\
         data A1 : Type 0 where\n  c : A1\n\ndata B1 : Type 0 where\n  c : B1\n\ndata Q {{T : Type 0}} : T → Type 0 where\n\n\
         abbrev FQ : ℕ → Type 0\nFQ k = Q {{T = A1}} c\n\nabbrev GQ : ℕ → Type 0\nGQ k = Q {{T = B1}} c\n\n\
         alike : (n : ℕ) → GQ n → FQ n\nalike n x = x\n",
        LONG = "suc (".repeat(60),
        CLOSE = ")".repeat(60),
    ));
    // (one of the two is its own normal form, and is not computed)
    let (words, o) = told(&c, "stuck");
    assert!(
        words.starts_with("computed as far as they go, the two indices are `plus n 0` (the constructor's) and `n` (the expected type's): "),
        "{words}"
    );
    assert_eq!(
        o["terms"].as_array().map(|terms| &terms[..2]),
        json!([{"text": "plus n 0", "in": "finding"}, {"text": "n", "in": "finding"}])
            .as_array()
            .map(|terms| &terms[..]),
        "{words}"
    );
    // (A variable that only the computed sides show, and that the clause passes over, is told of as data. The words don't move.)
    let (words, o) = told(&c, "r");
    assert!(
        words.starts_with("computed as far as they go, the two types are `R A (suc (plus n 0))` (expected) and `R A (suc n)` (found): ")
            && !words.contains("not in scope"),
        "{words}"
    );
    assert_eq!(o["terms"][0]["text"], "R A (suc (plus n 0))", "{words}");
    let r = c.decls.iter().find(|d| d.name == "r").expect("r");
    let not_named = crate::elab::error::Related::NotInScope { name: "A".into() };
    assert_eq!(
        (r.errors[0].related.iter())
            .filter(|it| **it == not_named)
            .count(),
        1,
        "{:?}",
        r.errors[0].related
    );
    // (two that differ in an implicit argument alone)
    let (words, o) = told(&c, "alike");
    assert!(
        words.starts_with("computed as far as they go, the two types are `Q {T = A1} c` (expected) and `Q {T = B1} c` (found): "),
        "{words}"
    );
    assert_eq!(o["terms"][0]["text"], "Q {T = A1} c", "{words}");
    assert_eq!(o["terms"][1]["text"], "Q {T = B1} c", "{words}");
    // (A side whose middle is left out is no term: the clause stays a string, and lists nothing.)
    let (words, o) = told(&c, "long");
    assert!(
        words.starts_with("computed as far as they go, the two types ")
            && words.contains(" bytes]…"),
        "{words}"
    );
    assert_eq!(
        o["terms"],
        json!([{"text": "FL n", "in": "finding"}, {"text": "GL n", "in": "finding"}]),
        "{words}"
    );
    let (words, o) = told(&c, "q");
    assert!(
        words.starts_with("computed as far as they go, the two types are `P (suc (plus n 0))` (expected) and `P (suc n)` (found): expected type `F n`, but this has type `G n`"),
        "{words}"
    );
    assert_eq!(
        o["terms"].as_array().map(|terms| &terms[..4]),
        json!([
            {"text": "P (suc (plus n 0))", "in": "finding"},
            {"text": "P (suc n)", "in": "finding"},
            {"text": "F n", "in": "finding"},
            {"text": "G n", "in": "finding"},
        ])
        .as_array()
        .map(|terms| &terms[..]),
        "{words}"
    );
}

/// Where a path constructor's case is held against its boundary, the refusal goes by the clause's own names. So nothing is said of a variable that the clause names, `m`; and of a field that
/// the clause leaves as `_`, which a computed side shows as `k`, it says that the text binds it so, and where. With a name written
/// there nothing is said.
#[test]
fn in_a_compiled_case_a_computed_side_tells_of_the_field_that_the_clause_leaves_as_a_blank() {
    let text = |field: &str| {
        format!(
            "plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
             abbrev two : ℕ → ℕ\ntwo k = plus k zero\n\n\
             data I3 : Type 0 where\n  pt : ℕ → ℕ → I3\n  seg : (n k : ℕ) (i : 𝕀) → I3 [ i = 0 ↦ pt n k | i = 1 ↦ pt n k ]\n\n\
             f : I3 → ℕ\nf (pt n k) = two (plus n k)\nf (seg m {field} i) = m\n"
        )
    };
    let not_in_scope = |c: &Checked| -> Vec<String> {
        let f = c.decls.iter().find(|d| d.name == "f").expect("f");
        (f.errors[0].related.iter())
            .filter_map(|it| match it {
                crate::elab::error::Related::NotInScope { name } => Some(name.clone()),
                _ => None,
            })
            .collect()
    };
    let c = check(&text("_"));
    let (words, o) = told(&c, "f");
    assert!(
        words.starts_with(
            "computed as far as they go, the two values are `m` (found) and `plus (plus m k) 0` (required): "
        ),
        "{words}"
    );
    assert_eq!(o["terms"][0]["text"], "m", "{words}");
    assert_eq!(o["terms"][1]["text"], "plus (plus m k) 0", "{words}");
    assert_eq!(not_in_scope(&c), ["k"], "{words}");
    assert!(
        words.contains("`k` is not in scope here, so what is shown does not paste back as it stands: the text binds it as `_`, at ")
            && words.contains("; write a name there first"),
        "{words}"
    );
    // (the advice taken: the refusal is the same, and nothing more is said)
    let named = check(&text("k"));
    let (words, _) = told(&named, "f");
    assert!(
        words.starts_with(
            "computed as far as they go, the two values are `m` (found) and `plus (plus m k) 0` (required): "
        ),
        "{words}"
    );
    assert_eq!(not_in_scope(&named), [""; 0], "{words}");
    assert!(!words.contains("not in scope"), "{words}");
}

/// A variable that the clause passes over is told of where only the type of a face's two values shows it, and is listed where only the data of a recursion's refusal show it.
#[test]
fn a_variable_that_only_a_faces_type_or_a_recursions_data_show_is_not_in_scope() {
    let c = check(
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
         f : {T : Type 0} → T → T → S → T\nf x y base = x\nf x y (loop i) = y\n\n\
         data W : ℕ → Type 0 where\n  vnil : W zero\n  vcons : {n : ℕ} → W n → W (suc n)\n\n\
         len : {n : ℕ} → W n → ℕ\nlen vnil = zero\nlen (vcons v) = len (vcons v)\n",
    );
    let listed = |name: &str, variable: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let name = variable.into();
        (d.errors[0].related).contains(&crate::elab::error::Related::NotInScope { name })
    };
    let (words, _) = told(&c, "f");
    assert!(
        words.contains("(at type `T`)") && words.contains("`T` is not in scope here"),
        "{words}"
    );
    assert!(listed("f", "T"), "{words}");
    let (words, _) = told(&c, "len");
    assert!(!words.contains("not in scope"), "{words}");
    assert!(listed("len", "n"), "{words}");
}

/// The kernel's words mention `y`, a binder that the kernel went under by itself. It is found in the motive, so the terms are listed beneath it too.
#[test]
fn terms_are_listed_beneath_a_binder_that_the_kernel_went_under() {
    let c = check(
        "t : (g : ℕ → ℕ) (F : ℕ → ℕ → Type 0) (Q : (m y : ℕ) → F m y → Type 0) (n : ℕ) (e : Path ℕ (g n) n) (w : (y : ℕ) → F (g n) y) → \
         ((y : ℕ) → Q (g n) y (w y)) → (y : ℕ) → Q (g n) y (w y)\nt g F Q n e w q = rw e q\n",
    );
    let (words, o) = told(&c, "t");
    assert!(
        words.contains("a well-typed family: beneath `x y`, `w y` has type `F (g n) y`"),
        "{words}"
    );
    assert_eq!(o["terms"][0]["beneath"], "x y", "{o}");
}

/// The two sides of an index equation that a case cannot solve are listed first, the constructor's side before the matched argument's, as the sentence has them.
#[test]
fn the_sides_of_an_index_equation_that_is_not_solved_are_listed() {
    let c = check(
        "data Eq2 (a : ℕ) : ℕ → Type 0 where\n  rfl2 : Eq2 a (suc a)\n\n\
         mod _ (x : ℕ) where\n  f : (y : ℕ) → Eq2 x (suc (suc y)) → ℕ\n  f y rfl2 = zero\n",
    );
    let (words, o) = told(&c, "f");
    assert!(
        words.starts_with("cannot solve the index equation `x` = `suc y`: "),
        "{words}"
    );
    assert_eq!(
        o["terms"].as_array().expect("terms")[..2],
        [
            json!({"text": "x", "in": "finding"}),
            json!({"text": "suc y", "in": "finding"}),
        ],
        "{words}"
    );
}

/// An error whose sentence holds no term as data has no such key.
#[test]
fn an_error_that_quotes_no_term_has_no_such_key() {
    let c = check("g : ℕ\ng = nowhere\n");
    let (words, o) = told(&c, "g");
    assert_eq!(o, json!({}), "{words}");
}

/// A term past the cap is given from its beginning, and says that it is cut. (A constructor's misfit prints the expected type whole.)
#[test]
fn a_long_term_is_given_from_its_beginning_and_says_that_it_is_cut() {
    let long = vec!["ℕ"; 3000].join(" → ");
    assert!(long.len() > crate::report::TERM_CAP);
    let c = check(&format!("h : {long}\nh = true\n"));
    let (words, o) = told(&c, "h");
    let terms = o["terms"].as_array().expect(&words);
    let cut: Vec<&Value> = terms.iter().filter(|t| t["cut"] == true).collect();
    assert_eq!(cut.len(), 1, "{}", terms.len());
    let given = cut[0]["text"].as_str().unwrap();
    assert!(
        long.starts_with(given) && given.len() > crate::report::TERM_CAP - 4,
        "{}",
        given.len()
    );
    assert!(given.len() <= crate::report::TERM_CAP, "{}", given.len());
}

/// The terms of one error share a bound: what is past it is listed, empty, and says that it is cut. A cut falls between two characters.
#[test]
fn the_terms_of_one_error_share_a_bound() {
    let c = check("f : (n : ℕ) → Vec Bool n → Vec ℕ (suc n)\nf n v = v\n");
    let d = c.decls.iter().find(|d| d.name == "f").expect("f");
    let message = &d.errors.first().expect("an error").message;
    // ("Vec ℕ" is seven bytes, of which ℕ has three)
    assert_eq!(
        crate::report::terms_within(message, 6, 100),
        vec![
            json!({"text": "Vec ", "in": "finding", "cut": true}),
            json!({"text": "Vec Bo", "in": "finding", "cut": true}),
        ]
    );
    assert_eq!(
        crate::report::terms_within(message, 100, 15),
        vec![
            json!({"text": "Vec ℕ (suc n)", "in": "finding"}),
            json!({"text": "", "in": "finding", "cut": true}),
        ]
    );
}

/// A term that the printer itself cut says so too, though it is under the cap. (A boundary's two values are printed up to 4 KiB.)
#[test]
fn a_term_that_the_printer_cut_says_so() {
    let deep = format!("{}zero{}", "s (".repeat(1200), ")".repeat(1200));
    let c = check(&format!(
        "s : ℕ → ℕ\ns n = n\n\nq : (i : 𝕀) → ℕ [ i = 0 ↦ {deep} | i = 1 ↦ zero ]\nq i = zero\n"
    ));
    let (words, o) = told(&c, "q");
    let terms = o["terms"].as_array().expect(&words);
    let cut: Vec<&str> = (terms.iter().filter(|t| t["cut"] == true))
        .map(|t| t["text"].as_str().unwrap())
        .collect();
    assert_eq!(cut.len(), 1, "{}", terms.len());
    assert!(cut[0].len() < crate::report::TERM_CAP, "{}", cut[0].len());
    assert!(
        cut[0].ends_with(antt_text::print::CUT_MARKER),
        "{}",
        &cut[0][cut[0].len() - 80..]
    );
}

/// The texts of `o`'s terms, after a check that the sentence `words` quotes each between backticks, in their order; or as the formula of a partial type that is
/// sketched, `[φ] → …`.
fn texts_in_the_order_of(words: &str, o: &Value) -> Vec<String> {
    let terms = o["terms"].as_array().expect(words);
    let mut from = 0;
    for term in terms {
        let text = term["text"].as_str().unwrap();
        from += [format!("`{text}`"), format!("`[{text}] → …`")]
            .iter()
            .filter_map(|quoted| Some(words[from..].find(quoted)? + quoted.len()))
            .min()
            .expect(words);
    }
    (terms
        .iter()
        .map(|t| t["text"].as_str().unwrap().to_string()))
    .collect()
}

/// A comparison that had to wait, and is refused at the declaration's end, lists its two sides (they were made into strings before they
/// reached the message).
#[test]
fn a_comparison_that_waited_lists_its_two_sides() {
    let c = check(
        "App : {A : Type 0} (F : A → Type 0) (a : A) → F a → ((x : A) → F x) → Type 0\nApp F a x y = ℕ\n\n\
         late : (n : ℕ) (u : Vec Bool n) (v : (x : ℕ) → ℕ) → Type 0\nlate n u v = App _ (suc n) u v\n",
    );
    let (words, o) = told(&c, "late");
    assert!(
        words.contains("≟") && words.contains("had to wait for a metavariable"),
        "{words}"
    );
    let mut texts = texts_in_the_order_of(&words, &o);
    texts.sort();
    assert_eq!(texts, ["Vec Bool n", "ℕ"], "{words}");
}

/// So does a boundary that was decided late: the face, the value that was found on it, and the one that the type requires there.
#[test]
fn a_boundary_that_was_decided_late_lists_its_face_and_its_two_values() {
    let c = check(
        "abbrev not : Bool → Bool\nnot true = false\nnot false = true\n\n\
         abbrev K : {c : Bool} → ((i : 𝕀) → Bool [ i = 0 ↦ not c | i = 1 ↦ not c ]) → Id {0} Bool c false → Bool\nK p e = true\n\n\
         abbrev lw : Bool\nlw = K (λ i. false) refl\n",
    );
    let (words, o) = told(&c, "lw");
    assert!(
        words.contains("decided only once a metavariable"),
        "{words}"
    );
    assert_eq!(
        texts_in_the_order_of(&words, &o),
        ["i = 0", "false", "not false"],
        "{words}"
    );
}

/// A boundary that is refused at once lists the same three.
#[test]
fn a_boundary_that_is_refused_at_once_lists_its_face_and_its_two_values() {
    let c = check("p : (i : 𝕀) → Bool [ i = 0 ↦ true | i = 1 ↦ true ]\np = λ i. false\n");
    let (words, o) = told(&c, "p");
    assert!(
        words.contains("on the face") && !words.contains("decided only once"),
        "{words}"
    );
    assert_eq!(
        texts_in_the_order_of(&words, &o),
        ["i = 0", "false", "true"],
        "{words}"
    );
}

/// Two faces of a system that disagree where they overlap: the overlap, the earlier face and the two values are listed. A formula is listed as the sentence has
/// it: read back, so variable-first, however the text writes it.
#[test]
fn faces_that_disagree_list_their_formulas_and_their_two_values() {
    for first in ["i = 0", "0 = i"] {
        let c = check(&format!(
            "s : (n : ℕ) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\ns n i j = [ {first} ↦ suc n | j = 0 ↦ suc (suc n) ]\n"
        ));
        let (words, o) = told(&c, "s");
        assert!(words.contains("must agree where they overlap"), "{words}");
        assert_eq!(
            texts_in_the_order_of(&words, &o),
            ["j = 0 ∧ i = 0", "suc (suc n)", "i = 0", "suc n"],
            "{words}"
        );
        // (a formula says that it is one; a term says nothing)
        let sorts: Vec<&Value> = o["terms"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| &t["sort"])
            .collect();
        assert_eq!(
            sorts,
            [
                &json!("formula"),
                &Value::Null,
                &json!("formula"),
                &Value::Null
            ],
            "{words}"
        );
    }
}

/// Where faces disagree at once, a value that holds a stuck eliminator is shown, and listed, as the call that was read, and not as a raw
/// `elim`. (The metavariable is solved by the call.)
#[test]
fn a_face_that_disagrees_shows_a_stuck_eliminator_as_the_call_that_was_read() {
    let c = check(
        "abbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = T n → ℕ\n\n\
         s : (n : ℕ) (g : T (suc n)) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → Type 0\n\
         s n g i j = let A : Type 0 = _ in let h : A → ℕ = g in [ i = 0 ↦ A | j = 0 ↦ ℕ ]\n",
    );
    let (words, o) = told(&c, "s");
    assert!(words.contains("must agree where they overlap"), "{words}");
    assert_eq!(
        texts_in_the_order_of(&words, &o),
        ["ℕ", "T n", "j = 0", "ℕ", "T n"],
        "{words}"
    );
}

/// `rw` lists the type of an argument that neither the goal nor the list settles.
#[test]
fn rw_lists_the_type_of_an_argument_that_nothing_settles() {
    let c = check(
        "infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
         infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev refl' {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl' {a = a} = λ _. a\n\n\
         abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero\ncond n h = rw h refl'\n\n\
         abbrev undet : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero\nundet f k = rw cond refl'\n",
    );
    let (words, o) = told(&c, "undet");
    assert!(words.contains("nor the list settles argument"), "{words}");
    assert_eq!(texts_in_the_order_of(&words, &o), ["k ≡ 0"], "{words}");
}

/// A tube that does not start at the cap, and whose binder the text leaves unnamed: the face is listed as a formula, and the point at which the tube starts as a point. `{! 0 !}`
/// parses, but as a numeral. (With a name for the binder: [`a_tube_that_does_not_start_at_the_cap_names_its_binder`].)
#[test]
fn a_tube_that_misses_its_cap_lists_its_face_as_a_formula_and_its_start_as_a_point() {
    let c = check("t : (n : ℕ) (i : 𝕀) → ℕ\nt n i = hcom 0 1 (suc n) [ i = 0 ↦ _. n ]\n");
    let (words, o) = told(&c, "t");
    assert!(words.contains("tubes must start at the cap"), "{words}");
    assert_eq!(
        texts_in_the_order_of(&words, &o),
        ["i = 0", "n", "0", "suc n"],
        "{words}"
    );
    let sorts: Vec<&Value> = o["terms"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| &t["sort"])
        .collect();
    assert_eq!(
        sorts,
        [
            &json!("formula"),
            &Value::Null,
            &json!("point"),
            &Value::Null
        ],
        "{words}"
    );
}

/// A term that misses the boundary of its cubical subtype lists the face and the two values.
#[test]
fn a_term_that_misses_its_subtypes_boundary_lists_its_face_and_its_two_values() {
    let c = check("sb : (i : 𝕀) → (ℕ [ i = 0 ↦ zero ])\nsb i = suc zero\n");
    let (words, o) = told(&c, "sb");
    assert!(words.contains("this term is"), "{words}");
    assert_eq!(
        texts_in_the_order_of(&words, &o),
        ["i = 0", "1", "0"],
        "{words}"
    );
}

/// Faces that do not cover what they must: the formula that is to be covered and the branch that no face reaches are listed, and so is the branch in
/// the advice. Each says that it is a formula.
#[test]
fn faces_that_do_not_cover_list_the_formula_and_the_branch_that_is_bare() {
    let c = check("half : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool\nhalf i = [ i = 0 ↦ true ]\n");
    let (words, o) = told(&c, "half");
    assert!(words.contains("these faces do not cover"), "{words}");
    assert_eq!(
        texts_in_the_order_of(&words, &o),
        ["i = 0 ∨ i = 1", "i = 0 ∨ i = 1", "i = 1", "i = 1"],
        "{words}"
    );
    let entries = o["terms"].as_array().unwrap();
    let within: Vec<&Value> = entries.iter().map(|t| &t["in"]).collect();
    assert_eq!(
        within,
        [
            &json!("finding"),
            &json!("finding"),
            &json!("finding"),
            &json!("advice")
        ],
        "{words}"
    );
    assert!(
        entries.iter().all(|t| t["sort"] == json!("formula")),
        "{words}"
    );
}

/// A `vin` whose second component is not the equivalence applied to the first: the equation on its dimension is listed as one formula. The refusal stands at the second
/// component: the two terms that it quotes have that one's type, and not the `vin`'s, so that is where they can be pasted back.
#[test]
fn a_vin_whose_premise_fails_lists_the_equation_on_its_dimension() {
    let text = "abbrev Path : (A : Type 1) → A → A → Type 1\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev Fib : (A C : Type 1) (f : A → C) (c : C) → Type 1\nFib A C f c = (a : A) × Path C (f a) c\n\n\
         abbrev Contr : (C : Type 1) → Type 1\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
         w : (c : (C : Type 0) → Contr (Fib (Type 0) (Type 0) (λ X. X) C)) (i : 𝕀) → V i (Type 0) (Type 0) (λ X. X , c)\n\
         w c i = vin i ℕ (ℕ → ℕ)\n";
    let c = check(text);
    let (words, o) = told(&c, "w");
    assert!(
        words.contains("the second component of this `vin`"),
        "{words}"
    );
    assert_eq!(
        texts_in_the_order_of(&words, &o),
        ["i = 0", "ℕ", "ℕ → ℕ"],
        "{words}"
    );
    assert_eq!(o["terms"][0]["sort"], json!("formula"), "{words}");
    let w = c.decls.iter().find(|d| d.name == "w").expect("w");
    let at = w.errors[0].span;
    assert_eq!(
        &format!("{HEAD}{text}")[at.start as usize..at.end as usize],
        "ℕ → ℕ"
    );
}

/// A path constructor that stands unapplied where a path is wanted is η-expanded, and no text binds the dimension of which its refusal speaks. The refusal says so, and each listed
/// term, the face too, has the binder: `λ (i : 𝕀). …` can be pasted at the place where `i = 0` names nothing.
#[test]
fn a_refusal_of_an_eta_expanded_path_constructor_says_beneath_which_dimension_it_stands() {
    let c = check(
        "data S : Type 0 where\n  a b : S\n  seg : (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         p : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\np = seg\n",
    );
    let (words, o) = told(&c, "p");
    assert!(
        words.contains(
            "beneath `(i : 𝕀)`, on the face `i = 0` this path constructor, η-expanded, is `a`, but the extension (path) type requires `b` there"
        ),
        "{words}"
    );
    let listed: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
        .map(|t| (t["text"].as_str().expect("text"), t["beneath"].as_str()))
        .collect();
    let beneath = Some("(i : 𝕀)");
    assert_eq!(
        listed,
        [("i = 0", beneath), ("a", beneath), ("b", beneath)],
        "{words}"
    );
    // (a λ that the text writes binds its dimension, and nothing is said)
    let c = check(
        "data S : Type 0 where\n  a b : S\n  seg : (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         p : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\np = λ i. seg i\n",
    );
    let (words, o) = told(&c, "p");
    assert!(!words.contains("beneath"), "{words}");
    assert!(
        (o["terms"].as_array().expect("terms").iter()).all(|t| t.get("beneath").is_none()),
        "{words}"
    );
}

/// The η-expansion can bind more than the cube whose face fails: fields before it, and every dimension of a square. The refusal names them all, a field by its name alone, and does
/// not say of one of them that it is out of scope as well.
#[test]
fn a_refusal_of_an_eta_expansion_names_all_that_the_expansion_binds() {
    const DATA: &str = "data S : Type 0 where\n  a b : S\n  seg : (n : ℕ) (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ a ]\n  \
         sq : (i j : 𝕀) → S [ i = 0 ↦ seg zero j | i = 1 ↦ seg zero j | j = 0 ↦ a | j = 1 ↦ a ]\n\n";
    for (text, beneath, face) in [
        (
            "p : (n : ℕ) (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ a ]\np = seg\n",
            "n (i : 𝕀)",
            "i = 0",
        ),
        (
            "p : (i j : 𝕀) → S [ i = 0 ↦ seg zero j | i = 1 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]\np = sq\n",
            "(i : 𝕀) (j : 𝕀)",
            "i = 1",
        ),
    ] {
        let c = check(&format!("{DATA}{text}"));
        let (words, o) = told(&c, "p");
        assert!(
            words.contains(&format!("beneath `{beneath}`, on the face `{face}` ")),
            "{text}: {words}"
        );
        assert!(!words.contains("not in scope"), "{text}: {words}");
        assert!(
            (o["terms"].as_array().expect("terms").iter())
                .all(|t| t["beneath"].as_str() == Some(beneath)),
            "{text}: {words}"
        );
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        assert!(
            !(p.errors[0].related.iter())
                .any(|it| matches!(it, crate::elab::error::Related::NotInScope { .. })),
            "{text}: {words}"
        );
    }
}

/// A path constructor's case in a function of more arguments is compiled to a function of those. Its refusal quotes the two sides at the clause's own variables, and not as
/// `λ n'. …`: it stands at the clause's body, where those variables are in scope.
#[test]
fn a_compiled_cases_refusal_quotes_its_sides_at_the_clauses_own_arguments() {
    let c = check(
        "data S : Type 0 where\n  a b : S\n  seg : (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         f : S → ℕ → ℕ\nf a n = n\nf b n = n\nf (seg i) n = suc n\n",
    );
    let (words, o) = told(&c, "f");
    assert_eq!(
        texts_in_the_order_of(&words, &o)[..3],
        ["i = 0", "suc n", "n"],
        "{words}"
    );
    assert!(!words.contains('λ'), "{words}");
    // A clause that binds fewer arguments than the function takes has a function for its body, and the sides stay functions of the rest.
    const IB: &str = "data IB (n : ℕ) : Type 0 where\n  ib : IB n\n  il : (i : 𝕀) → IB n [ i = 0 ↦ ib | i = 1 ↦ ib ]\n\n";
    for (text, sides) in [
        (
            "f : (m : ℕ) → IB m → ℕ → ℕ\nf m ib = λ z. z\nf m (il i) = λ z. suc z\n",
            ["λ z. suc z", "λ z. z"],
        ),
        (
            "f : (m : ℕ) → IB m → ℕ → ℕ\nf m ib = λ z. m\nf m (il i) = λ z. z\n",
            ["λ z. z", "λ z. m"],
        ),
        (
            "f : (m : ℕ) → IB m → ℕ → ℕ → ℕ\nf m ib a = λ z. a\nf m (il i) a = λ z. suc a\n",
            ["λ z. suc a", "λ z. a"],
        ),
        (
            "f : (m : ℕ) → IB m → ℕ → ℕ → ℕ\nf m ib a b = a\nf m (il i) a b = b\n",
            ["b", "a"],
        ),
    ] {
        let c = check(&format!("{IB}{text}"));
        let (words, o) = told(&c, "f");
        assert_eq!(
            texts_in_the_order_of(&words, &o)[..3],
            ["i = 0", sides[0], sides[1]],
            "{text}: {words}"
        );
    }
}

/// A comparison that had to wait can have been left beneath a binder that conversion itself went under, which no text binds where the refusal stands. Where the pair shows that
/// binder the refusal says so, and the two terms have it.
#[test]
fn a_pair_that_waited_beneath_a_binder_of_conversions_own_says_so() {
    let c = check(
        "abbrev plus : ℕ → ℕ → ℕ\nplus zero k = k\nplus (suc j) k = suc (plus j k)\n\n\
         data Box (f : ℕ → ℕ) : Type 0 where\n  box : Box f\n\n\
         take : {c : ℕ} → Box (λ x. plus c x) → Id ℕ c (suc zero) → ℕ\ntake b e = zero\n\n\
         t : Box (λ x. x) → ℕ\nt b = take b refl\n",
    );
    let (words, o) = told(&c, "t");
    assert!(words.contains("beneath `x`, `"), "{words}");
    let listed: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
        .map(|t| (t["text"].as_str().expect("text"), t["beneath"].as_str()))
        .collect();
    assert!(
        !listed.is_empty() && listed.iter().all(|(_, beneath)| *beneath == Some("x")),
        "{words}: {listed:?}"
    );
