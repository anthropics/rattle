


























                        let face = face.face(&mut p.m, &dim);
                        p.m.face_value(face)
                    None => dim(&mut p.m, x),
                    Some((_, Put::Dim(r))) => dim(&mut p.m, r),
                    Some((_, Put::Face(face))) => {
                    Some((_, Put::Term(t))) => p.term(t, None).expect("σ's term is read"),
                    }
                (*var, value)
                .unwrap_or_else(|_| panic!("a stop"));
                format!("({})", all.join(" ∨ "))
                let (_, var) = anew.iter().find(|(y, _)| *y == x).expect("it is left");
                let (r, s) = (dim(m, r), dim(m, s));
                let all: Vec<Face> = all.iter().map(|f| f.face(m, dim)).collect();
                let all: Vec<String> = all.iter().map(F::text).collect();
                let value = match sigma.iter().find(|(y, _)| y == x) {
                m.face_eq(r, s)
                m.face_or(&all)
                m.var_value(*var)
                Put::Dim(r) => (*r).to_owned(),
                Put::Dim(r) => format!("{x} := {r}"),
                Put::Face(face) => face.text(),
                Put::Face(face) => format!("{x} := {}", face.text()),
                Put::Term(t) => format!("({t})"),
                Put::Term(t) => format!("{x} := {t}"),
                };
            "0" => m.end(false),
            "1" => m.end(true),
            "at {}",
            && terms.unwrap_or_else(|_| panic!("a stop")).is_ok()
            &match put {
            (Ok(()), Ok(true)),
            .collect();
            .collect();
            .collect();
            .map(|(x, _)| (*x, p.outer(x).expect("a variable of Γ")))
            .map(|(x, put)| match put {
            .map(|(x, var)| {
            .replace("oi", "0")
            .replace("oj", "1"),
            .replace('@', "fi")
            all.push(vec![("oi", Put::Dim(end)), ("oj", Put::Dim(other))]);
            assert_eq!(said, (Ok(()), Ok(true)), "og := {g} in {decl}");
            assert_eq!(said, (Ok(()), Ok(true)), "oT := {ty} in {decl}");
            Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
            Ended::Stopped(_) => "stopped".to_owned(),
            F::Eq(r, s) => format!("({r} = {s})"),
            F::Eq(r, s) => {
            F::Or(all) => {
            F::Or(all) => {
            law_2(gamma, decl, sigma),
            let said = law_2(gamma, decl, &[("og", Put::Term(g))]);
            let said = law_2(gamma, decl, &[("oT", Put::Term(ty))]);
            names.join(", ")
            ok(p.m.instance(ty, &values)),
            ok(p.m.instance(value, &values)),
            p.m.instance(base, &sigma)
            return true; // no law is owed
            x => {
            x,
            }
            }
            }
            }
            })
            })
            },
        "@ : (b : Bool) (q : Sq) → ℕ\n@ true q = q oi oj\n@ false q = q oj oi",
        "@ : (n : ℕ) (q : Sq) → ℕ\n@ zero q = q oi oj\n@ (suc n) q = @ n q",
        "@ : (n : ℕ) (w : V0 ℕ (og n)) (z : Z n) → ℕ\n@ n w zz = zero\n@ n w (zs m) = suc zero";
        "@ : (p : Lp) → D2 (p oi) (p oj) → ℕ\n@ p d0 = zero\n@ p d1 = suc zero",
        "@ : (q : Sq) (n : ℕ) (e : EE ℕ n (q oi oj)) → ℕ\n@ q n rf = zero",
        "@ : (x : S¹) (q : Sq) → ℕ\n@ base q = q oi oj\n@ (loop k) q = q oi oj",
        "@ : S¹ → (p : Lp) → Cp (p oi) → Cp (p oj) → ℕ\n@ base p (cpt n) d = n\n@ base p (cnode c) d = @ base p c d\n@ base p (cseg n j) d = n\n@ (loop k) p (cpt n) d = n\n@ (loop k) p (cnode c) d = @ (loop k) p c d\n@ (loop k) p (cseg n j) d = n",
        "@ : S¹ → S¹ → Sq → C → ℕ\n@ base base q (pt n) = q oi oj\n@ base base q (node c) = @ base base q c\n@ base base q (seg n j) = q oi oj\n@ base (loop l) q (pt n) = q oi oj\n@ base (loop l) q (node c) = @ base (loop l) q c\n@ base (loop l) q (seg n j) = q oi oj\n@ (loop k) base q (pt n) = q oi oj\n@ (loop k) base q (node c) = @ (loop k) base q c\n@ (loop k) base q (seg n j) = q oi oj\n@ (loop k) (loop l) q (pt n) = q oi oj\n@ (loop k) (loop l) q (node c) = @ (loop k) (loop l) q c\n@ (loop k) (loop l) q (seg n j) = q oi oj",
        &all,
        &all,
        &all,
        &all,
        &all,
        &all,
        &all,
        &decl
        &mut p,
        );
        );
        );
        .collect()
        .collect();
        .collect();
        .collect();
        .copied()
        .filter(|(x, _)| !sigma.iter().any(|(y, _)| x == y))
        .into_iter()
        .map(|(x, _)| (*x, p.outer(x).expect("a variable of Γ")))
        .map(|(x, ty)| format!("({x} : {ty})"))
        .map(|face| vec![("oφ", Put::Face(face))])
        // The instance's module has bound what is left of Γ anew: σ puts those variables for the base's.
        all.push(vec![("oi", Put::Dim(end))]);
        all.push(vec![("oj", Put::Dim(end))]);
        assert_eq!(
        assert_eq!((base, instance), (Err(refused()), Err(refused())));
        assert_eq!(answer.is_ok(), same);
        assert_eq!(said, (Ok(()), Ok(true)), "{decl}");
        F::Eq("0", "0"),
        F::Eq("0", "1"),
        F::Eq("oi", "0"),
        F::Eq("oi", "oj"),
        F::Or(vec![F::Eq("oi", "0"), F::Eq("oj", "1")]),
        for g in ["gid", "gk"] {
        for other in ["0", "1"] {
        for ty in ["ℕ", "Bool", "ℕ → ℕ"] {
        if said.is_err() {
        let (base, instance) = law_2(WITH_A_COFIBRATION, decl, &sigma);
        let (its_ty, its_value) = (p.ty("fi").unwrap(), p.value("fi").unwrap());
        let (ty, value) = (
        let (ty, value) = (p.ty("fb").unwrap(), p.value("fb").unwrap());
        let anew: Vec<_> = (left.iter())
        let answer = judge::converts(&mut p.m, at, other, ty).unwrap_or_else(|_| panic!("a stop"));
        let at =
        let dim = |m: &mut Model, r: &str| match r {
        let names: Vec<String> = (sigma.iter())
        let ok = |answer: crate::sem::Ask<Val>| answer.unwrap_or_else(|_| panic!("a stop"));
        let said = law_2(gamma, decl, &[("oT", Put::Term("ℕ × ℕ"))]);
        let sigma = [(oi, p.m.end(ends.0)), (oj, p.m.end(ends.1))];
        let terms = judge::converts(&mut p.m, value, its_value, its_ty);
        let types = judge::types_convert(&mut p.m, ty, its_ty);
        let values: Vec<_> = (of_the_base.iter())
        match self {
        match self {
        p.ty("fi").unwrap(),
        p.value("fb").unwrap(),
        p.value("fi").unwrap(),
        return format!("{decl}\n");
        text = text.replace(
        tree::compile(m, f).map_err(|ended| match ended {
        TWO,
        TWO,
        TWO,
        TWO,
        TWO,
        TWO,
        TWO,
        types.unwrap_or_else(|_| panic!("a stop")).is_ok()
        }
        }
        }
        }
        }
        }
        })
        };
    "@ : (c : ℕ) (j : oT) (x : D1 oT c j) → D1 oT (suc c) j → ℕ\n@ c j x (e1 a b r) = suc (@ c j x r)",
    "@ : (c : ℕ) (j : oT) → D oT (suc c) j j → ℕ\n@ c j (dk a b d r) = suc (@ c j r)",
    "@ : (c : ℕ) (j : oT) → D1 oT (suc c) j → D1 oT c j → ℕ\n@ c j (e1 a b r) x = suc (@ c j r x)",
    "@ : (c : ℕ) (j : oT) → D1 oT (suc c) j → ℕ\n@ c j (e1 a b r) = suc (@ c j r)",
    "@ : (c : ℕ) (j l : oT) → D oT (suc c) j l → ℕ\n@ c j l (dk a b d r) = suc (@ c j l r)",
    "@ : (n : ℕ) (e : oT) (w : V0 ℕ n) (z : Zt oT n e) → ℕ\n@ n e w (zt0 t) = zero\n@ n e (vc p a vn) (zt1 m t) = zero\n@ n e (vc p a (vc q b u)) (zt1 m t) = suc (@ p t (vc q b u) (zt1 q t))",
    "@ : (n : ℕ) (e : oT) (y : Y oT n e) (z : Zt oT n e) → ℕ\n@ n e y (zt0 t) = zero\n@ n e (y0 a b) (zt1 m t) = m\n@ n e (y1 a b r) (zt1 m t) = suc (@ (suc m) t r (zt1 m t))",
    "@ : (n : ℕ) (w : V0 oT n) (z : Z n) → ℕ\n@ n w zz = zero\n@ n (vc p a vn) (zs m) = zero\n@ n (vc p a (vc q b t)) (zs m) = suc (@ p (vc q b t) (zs q))",
    (said, kept)
    )
    );
    );
    );
    );
    );
    );
    );
    );
    .unwrap();
    // (A third shape, in which every call writes `q oi oj` at an argument between the splits and y, is kept on the real judge.
    // 11.8's order: an entry of Σ has its place in a LATER column than y's
    // 6.3: y's indices are no variables, so the node puts equations, and each is solved at a copy of Σ
    // an index, solved by Binder
    // at a leaf, and under a cube
    // beside a call
    // in the bodies, beneath two circles
    // in the parameter of y's type, and of a later argument's
    // og stands in a later argument's index, which no equation reads
    // og stands in the DECLARATION's index: the field b is under it, and j is solved by `og b`
    // og stands in the SIGNATURE's index: a neutral is no leaf that 11.5 can name: refused at the base, and no law is owed
    // s stays (15.2): its type is a pretype, and lives before b
    // the diagonal
    // The model's reader does not read that call: "applied to too much".)
    // two parameters, each of which computes on one of the two
    // with an entry typed over the copies before y, and after it
    // σ, written out
    /// `r = s`, each an end or a variable of Γ.
    /// A closed term, or a closed type, as the text writes it.
    /// An end, or another variable of Γ.
    ];
    all
    all.push(vec![("oi", Put::Dim("oj"))]);
    all: &[Vec<(&'static str, Put)>],
    assert_eq!(base, Err("refused: IndexLeaf".to_owned()));
    decl: &str,
    decl: &str,
    Dim(&'static str),
    Eq(&'static str, &'static str),
    Face(F),
    faces
    fn face(&self, m: &mut Model, dim: &dyn Fn(&mut Model, &str) -> Val) -> Face {
    fn text(&self) -> String {
    for (ends, same) in [((false, true), true), ((true, false), false)] {
    for (x, put) in sigma {
    for decl in [declared, later] {
    for decl in AT_A_TYPE_OF_GAMMA {
    for decl in AT_A_TYPE_OF_GAMMA {
    for end in ["0", "1"] {
    for sigma in all {
    for sigma in on_the_cofibration() {
    format!("mod _ {} where\n{indented}", binders.join(" "))
    gamma: &[(&'static str, &'static str)],
    gamma: &[(&'static str, &'static str)],
    if gamma.is_empty() {
    kept_at_each(
    kept_at_each(
    kept_at_each(
    kept_at_each(
    kept_at_each(
    kept_at_each(
    kept_at_each(
    kept_at_each(WITH_A_COFIBRATION, decl, &all);
    let (base, _) = law_2(gamma, signature, &[("og", Put::Term("gid"))]);
    let (base, other, ty) = (
    let (oi, oj) = (p.outer("oi").unwrap(), p.outer("oj").unwrap());
    let all = on_the_cofibration();
    let all = on_two_dimensions();
    let all = on_two_dimensions();
    let binders: Vec<String> = (gamma.iter())
    let decl = "@ : (b : Bool) (q : Sq) → ℕ\n@ true q = q oi oj\n@ false q = zero";
    let decl = "@ : (b : Bool) (s : ℕ [ oφ ↦ zero ]) → ℕ\n@ true s = zero\n@ false s = suc zero";
    let decl = "@ : (b : Bool) → [ oφ ] → ℕ\n@ true = zero\n@ false = suc zero";
    let declared = "@ : (c j : ℕ) → Dg og (suc c) j → ℕ\n@ c j (g1 a b r) = suc (@ c j r)";
    let faces = [
    let gamma: &[(&str, &str)] = &[("og", "ℕ → ℕ")];
    let gamma: &[(&str, &str)] = &[("oT", "Type 0")];
    let gamma: &[(&str, &str)] = &[("oT", "Type 0")];
    let indented: String = decl.lines().map(|l| format!("  {l}\n")).collect();
    let instance = read(&mut p, &under(&left, &text));
    let kept = instance.map(|()| {
    let later =
    let left: Vec<(&str, &str)> = (gamma.iter())
    let mut all = Vec::new();
    let mut compile = |m: &mut Model, f: &Function<M>| {
    let mut p = Program::new();
    let mut p = Program::new();
    let mut text = decl.replace('@', "fi");
    let of_the_base: Vec<_> = (gamma.iter())
    let refused = || "refused: NotDesigned".to_owned();
    let said = read(&mut p, &under(gamma, &decl.replace('@', "fb")));
    let serve: Serve = Rc::new(rec::serve);
    let signature = "@ : (c j : ℕ) → D1 ℕ (suc c) (og j) → ℕ\n@ c j (e1 a b r) = suc (@ c j r)";
    Or(Vec<F>),
    p.read(text, &serve, &mut compile)
    read(
    read(&mut p, &under(TWO, &decl.replace('@', "fb"))).unwrap();
    read(&mut p, DECLARED).expect("the declarations are read");
    read(&mut p, DECLARED).unwrap();
    sigma: &[(&'static str, Put)],
    Term(&'static str),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
  base : S¹
  cnode : Cp s → Cp s
  cpt : ℕ → Cp s
  cseg : (n : ℕ) (j : 𝕀) → Cp s [ j = 0 ↦ cpt n | j = 1 ↦ cpt n ]
  d0 : (t : T) → D T zero t t
  d0 d1 : D2 s t
  dk : (a : ℕ) (b d : T) → D T a b d → D T a b d
  e0 : (t : T) → D1 T zero t
  e1 : (a : ℕ) (b : T) → D1 T a b → D1 T a b
  g0 : Dg g zero zero
  g1 : (a b : ℕ) → Dg g a (g b) → Dg g a (g b)
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  node : C → C
  pt : ℕ → C
  rf : EE A a a
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
  suc : ℕ → ℕ
  true false : Bool
  vc : (k : ℕ) → A → V0 A k → V0 A (suc k)
  vn : V0 A zero
  y0 : (a : ℕ) (b : T) → Y T a b
  y1 : (a : ℕ) (b : T) → Y T a b → Y T a b
  zero : ℕ
  zs : (m : ℕ) → Z (suc m)
  zt0 : (t : T) → Zt T zero t
  zt1 : (m : ℕ) (t : T) → Zt T (suc m) t
  zz : Z zero
";
#[derive(Clone)]
#[derive(Clone)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> (Result<(), String>, Result<bool, String>) {
) {
// ---- 11.3's pool, beneath one and two splits at higher inductive types, at two dimensions of Γ
// ---- 6.3's copy at a recursion node, and 11.8's order, at a type and at a function of Γ
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `law_2_at_the_ends` in the model's own tests.)
//! are held to the instance's by conversion: both halves of the law. (One dimension, at its two ends:
//! cofibration of Γ (a face, a disjunction, ⊤, ⊥). Each text goes through the model's reader and the whole crate, at the
//! Law 2 on the model, where σ moves more than one end: two dimensions of Γ (an end for either, for both, the diagonal) and a
//! open Γ and at the instance with σ written out in the text; where both are admitted, the base's TYPE and TERM at σ
/// 3.8, 15.6: a hypothesis that the match would bring in is refused whatever its face is.
/// `decl` is a signature with its clauses, `@` for the function's name, over Γ = `gamma`. What was said of the base; and
/// A face, a disjunction, ⊤ and ⊥ for a cofibration of Γ.
/// A face, as σ puts it for a cofibration variable: written in the text, and made as a value.
/// and Binder can have fired, and at the record type they fire again, with the same premises (7.0). It is no exception of 1.4's.
/// Every σ on two dimensions that puts an end or the other dimension for one or both.
/// of the instance at σ, with, where both are admitted, whether the base's type and term at σ convert with the instance's.
/// That the comparison is no empty one: the base at the diagonal does not convert with another function's instance.
/// The texts at `oT : Type 0` of Γ. In each but the last an equation stands at oT.
/// What σ does not name stays a variable of Γ, at the instance too.
/// What σ puts for a variable of Γ.
/// Where σ makes an equation's type a record type, the verdict and the term are kept: at a type with no head form only Field
];
const AT_A_TYPE_OF_GAMMA: &[&str] = &[
const DECLARED: &str = "
const TWO: &[(&str, &str)] = &[("oi", "𝕀"), ("oj", "𝕀")];
const WITH_A_COFIBRATION: &[(&str, &str)] = &[("oi", "𝕀"), ("oj", "𝕀"), ("oφ", "𝔽")];
data Bool : Type 0 where
data C : Type 0 where
data Cp (s : S¹) : Type 0 where
data D (T : Type 0) : ℕ → T → T → Type 0 where
data D1 (T : Type 0) : ℕ → T → Type 0 where
data D2 (s t : S¹) : Type 0 where
data Dg (g : ℕ → ℕ) : ℕ → ℕ → Type 0 where
data EE (A : Type 0) (a : A) : A → Type 0 where
data S¹ : Type 0 where
data V0 (A : Type 0) : ℕ → Type 0 where
data Y (T : Type 0) : ℕ → T → Type 0 where
data Z : ℕ → Type 0 where
data Zt (T : Type 0) : ℕ → T → Type 0 where
data ℕ : Type 0 where
enum F {
enum Put {
fn a_cofibration_of_gamma_in_the_type_of_an_entry_that_stays() {
fn a_hypothesis_at_a_cofibration_of_gamma_is_refused_at_the_base_and_at_each_instance() {
fn at_a_record_type_for_a_type_of_gamma_the_verdict_and_the_term_are_kept() {
fn kept_at_each(
fn law_2(
fn on_the_cofibration() -> Vec<Vec<(&'static str, Put)>> {
fn on_two_dimensions() -> Vec<Vec<(&'static str, Put)>> {
fn read(p: &mut Program, text: &str) -> Result<(), String> {
fn the_comparison_can_say_no() {
fn the_copy_at_a_node_and_the_order_of_a_calls_columns_at_a_type_of_gamma() {
fn the_copy_at_a_node_at_a_function_of_gamma() {
fn the_pool_at_two_dimensions_of_gamma() {
fn two_dimensions_of_gamma_in_a_body_a_parameter_and_an_index() {
fn under(gamma: &[(&str, &str)], decl: &str) -> String {
gid : ℕ → ℕ
gid x = x
gk : ℕ → ℕ
gk x = zero
impl F {
Lp : Type 0
Lp = (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
Qn : Type 0
Qn = (i : 𝕀) → ℕ [ ]
Sq : Type 0
Sq = (i j : 𝕀) → ℕ [ ]
use crate::judge;
use crate::model::read::{Program, Serve};
use crate::model::{Face, M, Model, Val};
use crate::text::Function;
use crate::why::Ended;
use crate::{rec, tree};
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
