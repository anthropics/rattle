// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The findings that the core makes, each on a real text: what a Rust caller gets, field by field. (Nothing but these rows reads a field that no word prints. The words were
//! held to the expressions that made them before, for the length of one change; since those went, the fixtures and the tests that quote a sentence hold them.)

use crate::session::{CheckOptions, Checked, check_file_with};
use serde_json::Value;

pub(super) const NUMBERS: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

pub(super) fn check(src: String) -> Checked {
    antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)))
}

/// An error's `matter` as the report writes it ([`crate::report::matter_json`]), made short, for a row that can be read. A term is its text; a name is its spelling, in `⦃ ⦄` if it is an
/// instance argument's, and `spelled = whole` if it has a whole name; a place is the text that stands there; a reason, whose data has tests of its own, is the number of its clauses.
pub(super) fn short(e: &crate::elab::error::ElabError, src: &str) -> Value {
    fn walk(value: Value, terms: &Value) -> Value {
        match value {
            Value::Object(term) if term.len() == 1 && term.contains_key("term") => {
                let k = term["term"].as_u64().expect("the term is listed") as usize;
                terms[k]["text"].clone()
            }
            Value::Object(name) if name.contains_key("spelled") => {
                assert!(!name.contains_key("out_of_reach"));
                match (&name["spelled"], name.get("whole")) {
                    (Value::String(spelled), None) if name.contains_key("instance") => {
                        format!("⦃{spelled}⦄").into()
                    }
                    (spelled, None) => spelled.clone(),
                    (Value::String(spelled), Some(Value::String(whole))) => {
                        format!("{spelled} = {whole}").into()
                    }
                    other => panic!("{other:?}"),
                }
            }
            Value::Object(fields) => (fields.into_iter())
                .map(|(key, field)| match (&*key, field) {
                    ("reason", Value::Array(clauses)) => (key, clauses.len().into()),
                    (_, field) => (key, walk(field, terms)),
                })
                .collect::<serde_json::Map<_, _>>()
                .into(),
            Value::Array(items) => items.into_iter().map(|item| walk(item, terms)).collect(),
            other => other,
        }
    }
    let mut o = serde_json::json!({});
    crate::report::terms_json(&mut o, &e.message);
    crate::report::matter_json(&mut o, &e.message, &|at| {
        src[at.start as usize..at.end as usize].into()
    });
    let terms = o["terms"].take();
    walk(o["matter"].take(), &terms)
}

/// Each row: a text, which stands after [`NUMBERS`]; the declaration that is refused; the matter of its first error, EVERY FIELD ([`short`]). In the order of the codes.
const ROWS: &[(&str, &str, &str)] = &[
    (
        "data B : Type 0 where\n  tt : B\n\nt : ℕ → ℕ\nt = λ (x : B). zero\n",
        "t",
        r#"{"actual":"B","code":"annotation-against-the-domain","expected":"ℕ","reason":0}"#,
    ),
    (
        "abbrev app2 : {A B : Type 0} → (A → B) → ℕ\napp2 f = zero\n\nt : ℕ\nt = app2 (λ f. f zero)\n",
        "t",
        r#"{"code":"applied-at-an-open-type","undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"app2 (λ f. f zero","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"app2"}}}}}"#,
    ),
    (
        "g : ℕ → ℕ\ng n = n\n\nt : ℕ\nt = g zero zero zero\n",
        "t",
        r#"{"actual":"ℕ","code":"applied-at-no-function-type","left_over":{"arguments":2,"head":"g"},"reason":0}"#,
    ),
    (
        "t : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]\nt = λ k. k zero\n",
        "t",
        r#"{"code":"dimension-applied-to-an-argument"}"#,
    ),
    (
        "t : ℕ → ℕ\nt n = n zero\n",
        "t",
        r#"{"actual":"ℕ","code":"applied-at-no-function-type","left_over":null,"reason":0}"#,
    ),
    (
        "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nt : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k\nt k v i = let h : Vec ℕ (?0 k (let a : ℕ = zero in i)) = v in h\n",
        "t",
        r#"{"argument_is":{"form":"interval"},"blank":"?0","code":"argument-of-a-printed-blank"}"#,
    ),
    (
        "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nt : (k : ℕ) → Vec ℕ k → (φ : 𝔽) → Vec ℕ k\nt k v φ = let h : Vec ℕ (?7 k (let a : ℕ = zero in φ)) = v in h\n",
        "t",
        r#"{"argument_is":{"form":"cofibrations"},"blank":"?7","code":"argument-of-a-printed-blank"}"#,
    ),
    (
        "t : ℕ\nt = let p = ? in zero\n",
        "t",
        r#"{"code":"bare-hole-where-no-type-is-known"}"#,
    ),
    (
        "t : Type 0\nt = 𝕀 [ ]\n",
        "t",
        r#"{"base_is":{"form":"interval"},"code":"base-of-a-subtype"}"#,
    ),
    (
        "t : (i : 𝕀) → 𝔽 [ i = 0 ↦ zero ] → ℕ\nt = λ i x. zero\n",
        "t",
        r#"{"base_is":{"form":"cofibrations"},"code":"base-of-a-subtype"}"#,
    ),
    (
        "t : (i : 𝕀) → ℕ → ℕ\nt = λ i (x : [ i = 0 ]). zero\n",
        "t",
        r#"{"code":"binder-annotated-as-a-proof"}"#,
    ),
    (
        "t : ℕ\nt = let p = 𝕀 in zero\n",
        "t",
        r#"{"code":"binder-sort-as-a-term","written":{"form":"interval"}}"#,
    ),
    (
        "abbrev id : {A : Type 0} → A → A\nid a = a\n\nt : ℕ\nt = let p = id 𝔽 in zero\n",
        "t",
        r#"{"code":"binder-sort-as-a-term","written":{"form":"cofibrations"}}"#,
    ),
    (
        "p : (i : 𝕀) → ℕ [ ]\np = λ i. zero\n\nt : ℕ\nt = p _\n",
        "t",
        r#"{"code":"blank-for-a-dimension"}"#,
    ),
    (
        "t : ℕ\nt = let p = _ in zero\n",
        "t",
        r#"{"code":"blank-where-no-type-is-known"}"#,
    ),
    (
        "t : ℕ → 𝕀\nt = λ n. 0\n",
        "t",
        r#"{"code":"codomain-of-a-function-type","codomain_is":{"form":"interval"}}"#,
    ),
    (
        "t : (i : 𝕀) → ℕ → [ i = 0 ]\nt = λ i n. zero\n",
        "t",
        r#"{"code":"codomain-of-a-function-type","codomain_is":{"form":"proofs"}}"#,
    ),
    (
        "t : 𝕀 → ℕ\nt i = let p = (i = 0) in zero\n",
        "t",
        r#"{"code":"cofibration-as-a-term"}"#,
    ),
    (
        "f : 𝔽 → ℕ\nf = λ φ. zero\n\nt : ℕ\nt = f zero\n",
        "t",
        r#"{"a_variable":false,"code":"cofibration-expected"}"#,
    ),
    (
        "f : 𝔽 → ℕ\nf = λ φ. zero\n\nt : ℕ → ℕ\nt n = f n\n",
        "t",
        r#"{"a_variable":true,"code":"cofibration-expected"}"#,
    ),
    (
        "t : record { a : ℕ ; b : 𝕀 → ℕ [ ] }\nt = record { a = zero ; b = λ i. zero }\n",
        "t",
        r#"{"code":"component-in-no-universe","component_is":{"form":"pretype"},"labeled":true,"only_lines":{"form":"lines-into-a-subtype-with-no-faces"}}"#,
    ),
    (
        "t : (i : 𝕀) → record { a : ℕ [ i = 0 ↦ zero ] }\nt = λ i. record { a = zero }\n",
        "t",
        r#"{"code":"component-in-no-universe","component_is":{"form":"pretype"},"labeled":true,"only_lines":null}"#,
    ),
    (
        "t : ℕ × 𝕀\nt = (zero , 0)\n",
        "t",
        r#"{"code":"component-in-no-universe","component_is":{"form":"interval"},"labeled":false,"only_lines":null}"#,
    ),
    (
        "t : ℕ × ((i : 𝕀) → ℕ)\nt = (zero , λ i. zero)\n",
        "t",
        r#"{"code":"component-in-no-universe","component_is":{"form":"pretype"},"labeled":false,"only_lines":{"form":"lines"}}"#,
    ),
    (
        "data Susp (A : Type 0) : Type 0 where\n  north : Susp A\n  south : Susp A\n  merid : A → (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]\n\nabbrev id : {A : Type 0} → A → A\nid a = a\n\nt : ℕ\nt = let p = id (merid zero) in zero\n",
        "t",
        r#"{"code":"constructor-at-an-open-type","constructor":"merid","each":[],"undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"id (merid zero","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"id"}}}},"why":{"form":"not-exactly-applied"}}"#,
    ),
    (
        "data Bin : Type 0 where\n  zero : Bin\n  suc : Bin → Bin\n\nabbrev app : {A : Type 0} {B : A → Type 0} → ((a : A) → B a) → (a : A) → B a\napp f a = f a\n\nt : ℕ\nt = let p = app suc in zero\n",
        "t",
        r#"{"code":"constructor-at-an-open-type","constructor":"suc","each":["Bin.suc","ℕ.suc"],"undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"app suc","shown_as":"?1","stands_for":{"a_part":false,"of":{"binder":"B","form":"implicit","head":"app"}}}},"why":{"form":"several-declare-it"}}"#,
    ),
    (
        "t : Type 0\nt = zero\n",
        "t",
        r#"{"beneath_binders":false,"code":"constructor-at-no-data-type","constructor":"zero","expected":"Type 0","of":["ℕ = scratch.T.ℕ"],"reason":0,"refl_at_a_path":false}"#,
    ),
    (
        "t : ℕ → Type 0\nt = suc\n",
        "t",
        r#"{"beneath_binders":true,"code":"constructor-at-no-data-type","constructor":"suc","expected":"ℕ → Type 0","of":["ℕ = scratch.T.ℕ"],"reason":0,"refl_at_a_path":false}"#,
    ),
    (
        "t : ℕ → ℕ → ℕ\nt = suc\n",
        "t",
        r#"{"bound":["_","_"],"code":"constructor-does-not-fit-the-binders","constructor":"suc = scratch.T.suc","counts":{"fields":1,"implicit_left_out":0},"left_open":0,"takes":1,"written":0}"#,
    ),
    (
        "data W : ℕ → Type 0 where\n  mk : {k : ℕ} → ℕ → W k\n\nt : ℕ → ℕ → W zero\nt = mk\n",
        "t",
        r#"{"bound":["_","_"],"code":"constructor-does-not-fit-the-binders","constructor":"mk = scratch.T.mk","counts":{"fields":2,"implicit_left_out":1},"left_open":0,"takes":1,"written":0}"#,
    ),
    (
        "t : (a b : ℕ) → ℕ\nt = suc\n",
        "t",
        r#"{"bound":["a","b"],"code":"constructor-does-not-fit-the-binders","constructor":"suc = scratch.T.suc","counts":{"fields":1,"implicit_left_out":0},"left_open":0,"takes":1,"written":0}"#,
    ),
    (
        "infixr 5 ◌∷◌\ndata L : Type 0 where\n  nil : L\n  ◌∷◌ : ℕ → L → L\n\nt : ℕ → ℕ → L\nt = (◌∷ nil)\n",
        "t",
        r#"{"bound":["_","_"],"code":"constructor-does-not-fit-the-binders","constructor":"◌∷◌ = scratch.T.◌∷◌","counts":{"fields":2,"implicit_left_out":0},"left_open":1,"takes":1,"written":1}"#,
    ),
    (
        "t : ℕ\nt = suc\n",
        "t",
        r#"{"bound":[],"code":"constructor-given-too-few-arguments","constructor":"suc = scratch.T.suc","counts":{"fields":1,"implicit_left_out":0},"written":0}"#,
    ),
    (
        "data P : Type 0 where\n  mk : ℕ → ℕ → ℕ → P\n\nt : (a : ℕ) → P\nt = mk zero\n",
        "t",
        r#"{"bound":["a"],"code":"constructor-given-too-few-arguments","constructor":"mk = scratch.T.mk","counts":{"fields":3,"implicit_left_out":0},"written":1}"#,
    ),
    (
        "data W : ℕ → Type 0 where\n  mk : {k : ℕ} → ℕ → ℕ → W k\n\nt : W zero\nt = mk zero\n",
        "t",
        r#"{"bound":[],"code":"constructor-given-too-few-arguments","constructor":"mk = scratch.T.mk","counts":{"fields":3,"implicit_left_out":1},"written":1}"#,
    ),
    (
        "data Bin : Type 0 where\n  zero : Bin\n\nt : ℕ\nt = let p = zero in zero\n",
        "t",
        r#"{"code":"constructor-needs-its-type","constructor":"zero","each":["Bin.zero","ℕ.zero"]}"#,
    ),
    (
        "data B : Type 0 where\n  tt : B\n\nt : B\nt = zero\n",
        "t",
        r#"{"code":"constructor-of-another-data-type","constructor":"zero","ends_in":null,"expected":"B","of":["ℕ = scratch.T.ℕ"],"of_the_same_spelling":false,"reason":0}"#,
    ),
    (
        "data B : Type 0 where\n  tt : B\n\nt : ℕ → B\nt = suc\n",
        "t",
        r#"{"code":"constructor-of-another-data-type","constructor":"suc","ends_in":{"data_type":"B = scratch.T.B","refl_at_a_path":false},"expected":"ℕ → B","of":["ℕ = scratch.T.ℕ"],"of_the_same_spelling":false,"reason":0}"#,
    ),
    (
        "data Dec (A : Type 0) : Type 0 where\n  ok : Dec A\n\nt : Dec ℕ\nt = yes\n",
        "t",
        r#"{"code":"constructor-of-another-data-type","constructor":"yes","ends_in":null,"expected":"Dec ℕ","of":["Prim.Dec = Prim.Dec"],"of_the_same_spelling":true,"reason":0}"#,
    ),
    (
        "data Dec (A : Type 0) : Type 0 where\n  ok : Dec A\n\nt : ℕ → Dec ℕ\nt = yes\n",
        "t",
        r#"{"code":"constructor-of-another-data-type","constructor":"yes","ends_in":{"data_type":"Dec = scratch.T.Dec","refl_at_a_path":false},"expected":"ℕ → Dec ℕ","of":["Prim.Dec = Prim.Dec"],"of_the_same_spelling":true,"reason":0}"#,
    ),
    (
        "data Dec (A : Type 0) : Type 0 where\n  ok : Dec A\n\nabbrev wants : {P : Type 0} → Dec P → ℕ\nwants d = zero\n\nt : ℕ\nt = wants (yes zero)\n",
        "t",
        r#"{"code":"constructor-of-another-data-type","constructor":"yes","ends_in":null,"expected":"Dec ?0","of":["Prim.Dec = Prim.Dec"],"of_the_same_spelling":true,"reason":1}"#,
    ),
    (
        "data B : Type 0 where\n  tt : B\n\nu : B → ℕ\nu = suc\n",
        "u",
        r#"{"binds":"B","code":"constructor-used-as-a-function","constructor":"suc = scratch.T.suc","place":{"form":"next-missing-field"},"reason":0,"wants":"ℕ"}"#,
    ),
    (
        "data B : Type 0 where\n  tt : B\n\ndata Susp (A : Type 0) : Type 0 where\n  north : Susp A\n  south : Susp A\n  merid : A → (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]\n\nu : ℕ → 𝕀 → Susp B\nu = merid\n",
        "u",
        r#"{"binds":"ℕ","code":"constructor-used-as-a-function","constructor":"merid","place":{"form":"next-argument"},"reason":0,"wants":"B"}"#,
    ),
    (
        "infixr 5 ◌∷◌\ndata L : Type 0 where\n  nil : L\n  ◌∷◌ : ℕ → L → L\n\ndata B : Type 0 where\n  tt : B\n\nu : B → L\nu = (◌∷ nil)\n",
        "u",
        r#"{"binds":"B","code":"constructor-used-as-a-function","constructor":"◌∷◌ = scratch.T.◌∷◌","place":{"form":"open-place"},"reason":0,"wants":"ℕ"}"#,
    ),
    (
        "q : (i j : 𝕀) → ℕ [ ]\nq = λ i j. zero\n\nt : 𝕀 → ℕ\nt i = q i\n",
        "t",
        r#"{"actual":"(i' j : 𝕀) → ℕ [ ]","arity":2,"code":"cube-applied-to-too-few-dimensions","given":1,"reason":0}"#,
    ),
    (
        "data D : Type 0 where\n  mk : Missing → D\n\nt : ℕ\nt = let p = mk in zero\n",
        "t",
        r#"{"code":"data-type-of-a-constructor-not-admitted","constructor":"mk","data_type":"D","one_of_several":false}"#,
    ),
    (
        "data D1 : Type 0 where\n  mk : Missing → D1\n\ndata D2 : Type 0 where\n  mk : ℕ → D2\n\nt : ℕ\nt = let p = mk in zero\n",
        "t",
        r#"{"code":"data-type-of-a-constructor-not-admitted","constructor":"mk","data_type":"D1","one_of_several":true}"#,
    ),
    (
        "data D : Type 0 where\n  mk : Missing → D\n\nt : Type 1\nt = let p = D.NoConfusion in Type 0\n",
        "t",
        r#"{"code":"derived-definitions-of-what-was-not-admitted","sort":"D"}"#,
    ),
    (
        "data Big : Type 16777216 where\n  b0 : Big\n  b1 : Big → Big → Big\n\nt : ℕ\nt = let p = Big.NoConfusion in zero\n",
        "t",
        r#"{"code":"derived-definitions-were-refused","sort":"Big","why":{"not_yet_data":"why-nothing-is-derived"}}"#,
    ),
    (
        "data «--S» : Type 0 where\n  «--a» «--b» : «--S»\n  «--seg» : («--i» : 𝕀) → «--S» [ «--i» = 0 ↦ «--a» | «--i» = 1 ↦ «--b» ]\n\np : («--j» : 𝕀) → «--S» [ «--j» = 0 ↦ «--b» ]\np = «--seg»\n",
        "p",
        r#"{"beneath":[{"dimension":true,"name":"«--j»"}],"code":"differs-from-the-boundary-of-its-extension-type","face":"«--j» = 0","got":"«--a»","reason":0,"unnamed":[],"waited":null,"want":"«--b»","what":{"not_yet_data":"what-meets-a-boundary"}}"#,
    ),
    (
        "data S : Type 0 where\n  a b : S\n  seg : (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ b ]\n\np : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\np = seg\n",
        "p",
        r#"{"beneath":[{"dimension":true,"name":"i"}],"code":"differs-from-the-boundary-of-its-extension-type","face":"i = 0","got":"a","reason":0,"unnamed":[],"waited":null,"want":"b","what":{"not_yet_data":"what-meets-a-boundary"}}"#,
    ),
    (
        "data Q (A : Type 0) : Type 0 where\n  qp : A → Q A\n  ln : (a b : A) (i : 𝕀) → Q A [ i = 0 ↦ qp a | i = 1 ↦ qp b ]\n\np : (a b : ℕ) (i : 𝕀) → Q ℕ [ i = 0 ↦ qp b | i = 1 ↦ qp a ]\np = ln\n",
        "p",
        r#"{"beneath":[{"dimension":false,"name":"a"},{"dimension":false,"name":"b"},{"dimension":true,"name":"i"}],"code":"differs-from-the-boundary-of-its-extension-type","face":"i = 0","got":"qp a","reason":0,"unnamed":[],"waited":null,"want":"qp b","what":{"not_yet_data":"what-meets-a-boundary"}}"#,
    ),
    (
        "p : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]\np = λ i. suc zero\n",
        "p",
        r#"{"beneath":null,"code":"differs-from-the-boundary-of-its-extension-type","face":"i = 0","got":"1","reason":0,"unnamed":[],"waited":null,"want":"0","what":{"not_yet_data":"what-meets-a-boundary"}}"#,
    ),
    (
        "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\np : Path ((x : ℕ) → ℕ) (λ n. n) (λ n. suc n)\np = λ _ _. suc zero\n",
        "p",
        r#"{"beneath":null,"code":"differs-from-the-boundary-of-its-extension-type","face":"x' = 0","got":"1","reason":1,"unnamed":[],"waited":null,"want":"x","what":{"not_yet_data":"what-meets-a-boundary"}}"#,
    ),
    (
        "p : (i : 𝕀) → (ℕ [ i = 0 ↦ zero ])\np _ = suc zero\n",
        "p",
        r#"{"code":"differs-from-the-faces-of-its-subtype","face":"i = 0","got":"1","reason":1,"unnamed":[],"waited":null,"want":"0"}"#,
    ),
    (
        "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev r : ℕ → ℕ\nr zero = zero\nr (suc n) = let q : (i : 𝕀) → (ℕ [ i = 0 ↦ zero ]) = λ i. r n in zero\n",
        "r",
        r#"{"code":"differs-from-the-faces-of-its-subtype","face":"i = 0","got":"r n","reason":0,"unnamed":[],"waited":null,"want":"0"}"#,
    ),
    (
        "abbrev ab : ℕ → ℕ\nab n = suc n\n\nt : (i : 𝕀) → (ℕ [ i = 0 ↦ ab zero ])\nt i = ab (suc zero)\n",
        "t",
        r#"{"added":[{"compared":{"form":"values"},"form":"what-they-compute","one":{"computed":true,"is":{"form":"found"},"term":"2"},"other":{"computed":true,"is":{"form":"required"},"term":"1"},"told":{"form":"whole"}}],"code":"differs-from-the-faces-of-its-subtype","face":"i = 0","got":"ab 1","reason":0,"unnamed":[],"waited":null,"want":"ab 0"}"#,
    ),
    (
        "t : (i : 𝕀) → ℕ [ ]\nt = λ (i : ℕ). zero\n",
        "t",
        r#"{"code":"dimension-binder-annotated-otherwise"}"#,
    ),
    (
        "p : (i : 𝕀) → ℕ [ ]\np = λ i. zero\n\nt : ℕ\nt = p (suc zero)\n",
        "t",
        r#"{"code":"dimension-expected","found":{"form":"another-form"}}"#,
    ),
    (
        "p : (i : 𝕀) → ℕ [ ]\np = λ i. zero\n\nt : ℕ → ℕ\nt n = p n\n",
        "t",
        r#"{"code":"dimension-expected","found":{"actual":"ℕ","form":"variable-of-another-type","reason":0}}"#,
    ),
    (
        "q : (i j : 𝕀) → ℕ [ ]\nq = λ i j. zero\n\nt : 𝕀 → ℕ\nt i = q i {x = zero}\n",
        "t",
        r#"{"code":"dimension-expected","found":{"arity":2,"form":"no-argument","nth":2}}"#,
    ),
    (
        "p : (i : 𝕀) → ℕ [ ]\np = λ i. zero\n\nabbrev app2 : {A B : Type 0} → (A → B) → ℕ\napp2 f = zero\n\nt : ℕ\nt = app2 (λ x. p x)\n",
        "t",
        r#"{"code":"dimension-expected","found":{"form":"variable-of-an-open-type","waits_on":{"introduced_at":"app2 (λ x. p x","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"app2"}}}}}"#,
    ),
    (
        "abbrev p : (i j : 𝕀) → ℕ [ ]\np = λ i j. zero\n\ndata C : Type 0 where\n  pt : C\n  mk : ℕ → C\n  seg : (x : C) (i : 𝕀) → C [ i = 0 ↦ mk (p x 0) | i = 1 ↦ pt ]\n",
        "C",
        r#"{"code":"dimension-expected","found":{"form":"no-variable-here"}}"#,
    ),
    (
        "t : [ ]\nt = zero\n",
        "t",
        r#"{"code":"empty-system-as-a-type"}"#,
    ),
    (
        "data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nu : (i j : 𝕀) → S¹ [ ]\nu = loop\n",
        "u",
        r#"{"code":"expected-type-binds-more-than-the-constructor-takes","constructor":"loop","has":"S¹","reaching":"S¹","reason":0,"remaining":1}"#,
    ),
    (
        "record R : Type 0 where\n  a : ℕ\n\nt : R\nt = record { a = zero ; a = zero }\n",
        "t",
        r#"{"code":"field-given-twice","field":"a"}"#,
    ),
    (
        "t : record { a : ℕ }\nt = record { a = zero ; a = zero }\n",
        "t",
        r#"{"code":"field-given-twice","field":"a"}"#,
    ),
    (
        "t : ℕ × ℕ → ℕ\nt r = r.a\n",
        "t",
        r#"{"code":"field-name-at-a-product","field":"a","of":"ℕ × ℕ","reason":0}"#,
    ),
    (
        "mod _ (r : record { x : ℕ }) where\n  open r use y\n\n  kept : ℕ\n  kept = zero\n",
        "y",
        r#"{"code":"has-no-field","fields":["x"],"label":"y","named_by":{"form":"open"},"of":"record {x : ℕ}","reason":0}"#,
    ),
    (
        "t : record { a : ℕ } → ℕ\nt r = r.3\n",
        "t",
        r#"{"code":"has-no-field","fields":["a"],"label":"3","named_by":{"form":"projection"},"of":"record {a : ℕ}","reason":0}"#,
    ),
    (
        "t : record { a : ℕ } → ℕ\nt r = r.c\n",
        "t",
        r#"{"code":"has-no-field","fields":["a"],"label":"c","named_by":{"form":"projection"},"of":"record {a : ℕ}","reason":0}"#,
    ),
    (
        "t : record { x : ℕ } → ℕ\nt = λ record { x = a ; y = b }. a\n",
        "t",
        r#"{"code":"has-no-field","fields":["x"],"label":"y","named_by":{"form":"pattern-of-a-record"},"of":"record {x : ℕ}","reason":0}"#,
    ),
    (
        "t : ℕ → ℕ\nt = λ {C} a. a\n",
        "t",
        r#"{"code":"implicit-binder-answers-nothing","written":"C"}"#,
    ),
    (
        "t : ℕ → ℕ\nt = λ a {C}. a\n",
        "t",
        r#"{"code":"implicit-binder-answers-nothing","written":"C"}"#,
    ),
    (
        "t : (i j : 𝕀) → ℕ [ ]\nt = λ i {x}. zero\n",
        "t",
        r#"{"code":"implicit-binder-at-an-extension-type","written":"x"}"#,
    ),
    (
        "t : ({A : Type 0} → A → A) → ℕ\nt f = zero\n",
        "t",
        r#"{"binder":"A","code":"implicit-binder-inside-a-type"}"#,
    ),
    (
        "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nt : Vec ℕ zero\nt = cons zero zero nil\n",
        "t",
        r#"{"as_data":null,"code":"index-of-a-constructor","constructor":"cons = scratch.T.cons","expected":"Vec ℕ 0","lands_at":"1","position":1,"reason":0,"wanted":"0"}"#,
    ),
    (
        "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nabbrev V0 : Type 0\nV0 = Vec ℕ zero\n\nt : V0\nt = cons zero zero nil\n",
        "t",
        r#"{"as_data":"Vec ℕ 0","code":"index-of-a-constructor","constructor":"cons = scratch.T.cons","expected":"V0","lands_at":"1","position":1,"reason":0,"wanted":"0"}"#,
    ),
    (
        "t : ℕ\nt = let p = in_s zero in zero\n",
        "t",
        r#"{"code":"ins-or-outs-written","ins":true}"#,
    ),
    (
        "t : ℕ\nt = let p = out_s zero in zero\n",
        "t",
        r#"{"code":"ins-or-outs-written","ins":false}"#,
    ),
    (
        "abbrev id : {A : Type 0} → A → A\nid a = a\n\nt : ℕ\nt = let p = id (λ x. x) in zero\n",
        "t",
        r#"{"code":"lambda-at-an-open-type","undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"id (λ x. x","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"id"}}}}}"#,
    ),
    (
        "abbrev id : {A : Type 0} → A → A\nid a = a\n\nt : ℕ\nt = let p = id (λ (x , y). x) in zero\n",
        "t",
        r#"{"code":"lambda-at-an-open-type","undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":null,"which":{"introduced_at":"id (λ (x , y). x","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"id"}}}}}"#,
    ),
    (
        "abbrev U : ℕ → Type 1\nU zero = Type 0\nU (suc n) = Type 0\n\nabbrev pickT : (n : ℕ) → U n\npickT zero = ℕ → ℕ\npickT (suc n) = ℕ\n\nt : ℕ\nt = let n : ℕ = _ in let T : Type 0 = pickT n in let f : T = λ x. x in zero\n",
        "t",
        r#"{"code":"lambda-at-an-open-type","undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":{"introduced_at":"_","shown_as":"?0","stands_for":{"a_part":false,"of":{"form":"blank"}}},"which":{"introduced_at":"pickT n","shown_as":"?1","stands_for":{"a_part":false,"of":{"form":"term-that-waits","written":"pickT n"}}}}}"#,
    ),
    (
        "t : ℕ\nt = λ x. x\n",
        "t",
        r#"{"at":{"form":"name","written":"x"},"bound_already":0,"code":"lambda-at-no-function-type","expected":"ℕ","left":1,"reason":0,"waits":false}"#,
    ),
    (
        "t : ℕ → ℕ\nt = λ x y. x\n",
        "t",
        r#"{"at":{"form":"name","written":"y"},"bound_already":1,"code":"lambda-at-no-function-type","expected":"ℕ","left":1,"reason":0,"waits":false}"#,
    ),
    (
        "t : ℕ → ℕ\nt = λ x record { a = y }. x\n",
        "t",
        r#"{"at":{"form":"pattern-of-a-record"},"bound_already":1,"code":"lambda-at-no-function-type","expected":"ℕ","left":1,"reason":0,"waits":false}"#,
    ),
    (
        "t : (a : ℕ) × Prim.Id ℕ a a → (a : ℕ) × Prim.Id ℕ a a\nt p = record p { 0 = zero }\n",
        "t",
        r#"{"actual":"Id ℕ p.0 p.0","code":"kept-field-has-another-type","expected":"Id ℕ 0 0","field":"1","in_part":false,"names":"0","reason":0}"#,
    ),
    (
        "t : ℕ → ℕ\nt = λ x (y , z). x\n",
        "t",
        r#"{"at":{"form":"tuple-pattern"},"bound_already":1,"code":"lambda-at-no-function-type","expected":"ℕ","left":1,"reason":0,"waits":false}"#,
    ),
    (
        "t : ℕ\nt = λ (y , z). y\n",
        "t",
        r#"{"at":{"form":"tuple-pattern"},"bound_already":0,"code":"lambda-at-no-function-type","expected":"ℕ","left":1,"reason":0,"waits":false}"#,
    ),
    (
        "F : Type 0\nF = ℕ → ℕ\n\nt : F\nt = λ x. x\n",
        "t",
        r#"{"at":{"form":"name","written":"x"},"bound_already":0,"code":"lambda-at-no-function-type","expected":"F","left":1,"reason":1,"waits":true,"added":[{"form":"the-line-of-a-trial-that-passed","line":["F = scratch.T.F"]}]}"#,
    ),
    (
        "F : Type 0\nF = ℕ → ℕ\n\nt : ℕ → F\nt = λ x y. x\n",
        "t",
        r#"{"at":{"form":"name","written":"y"},"bound_already":1,"code":"lambda-at-no-function-type","expected":"F","left":1,"reason":1,"waits":true,"added":[{"form":"the-line-of-a-trial-that-passed","line":["F = scratch.T.F"]}]}"#,
    ),
    (
        "t : (i j : 𝕀) → ℕ [ ]\nt = λ i. zero\n",
        "t",
        r#"{"arity":2,"binds":1,"code":"lambda-binds-too-few-dimensions","expected":"(i j : 𝕀) → ℕ [ ]","reason":0}"#,
    ),
    (
        "t : 𝕀 → ℕ\nt i = let s : 𝕀 = i in zero\n",
        "t",
        r#"{"annotated":true,"binds":{"form":"interval"},"code":"let-binds-a-binder-sort"}"#,
    ),
    (
        "t : 𝔽 → ℕ\nt φ = let s = φ in zero\n",
        "t",
        r#"{"annotated":false,"binds":{"form":"cofibrations"},"code":"let-binds-a-binder-sort"}"#,
    ),
    (
        "t : 𝕀 → ℕ\nt i = let s = i in zero\n",
        "t",
        r#"{"annotated":false,"binds":{"form":"interval"},"code":"let-binds-a-binder-sort"}"#,
    ),
    (
        "abbrev idl {ℓ} : (A : Type ℓ) → A → A\nidl A a = a\n\nt : ℕ\nt = idl ℕ {0} zero\n",
        "t",
        r#"{"code":"level-arguments-not-after-the-name"}"#,
    ),
    (
        "t : record { a : ℕ ; b : ℕ }\nt = record { a = zero }\n",
        "t",
        r#"{"code":"missing-field","field":"b","fields":["a","b"],"of":"record {a : ℕ; b : ℕ}","reason":0}"#,
    ),
    (
        "record R : Type 0 where\n  a : ℕ\n  b : ℕ\n  c : ℕ\n\nt : R\nt = record { b = zero }\n",
        "t",
        r#"{"code":"missing-fields-of-a-record","fields":["a","c"],"record":"R = scratch.T.R"}"#,
    ),
    (
        "data Pair (A B : Type 0) : Type 0 where\n  pair : A → B → Pair A B\n\naxiom f : {A : Type 0} → (A → ℕ) → {B : Type 0} → Pair A B\n\nt : Pair (ℕ × ℕ) ℕ\nt = f (λ (x , y). zero) {B = ℕ × ℕ}\n",
