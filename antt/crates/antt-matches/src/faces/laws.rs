// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Law 2 on the model, where σ moves more than one end: two dimensions of Γ (an end for either, for both, the diagonal) and a
//! cofibration of Γ (a face, a disjunction, ⊤, ⊥). Each text goes through the model's reader and the whole crate, at the
//! open Γ and at the instance with σ written out in the text; where both are admitted, the base's TYPE and TERM at σ
//! are held to the instance's by conversion: both halves of the law. (One dimension, at its two ends:
//! `law_2_at_the_ends` in the model's own tests.)

use std::rc::Rc;

use crate::judge;
use crate::model::read::{Program, Serve};
use crate::model::{Face, M, Model, Val};
use crate::text::Function;
use crate::why::Ended;
use crate::{rec, tree};

const DECLARED: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
Lp : Type 0
Lp = (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
Sq : Type 0
Sq = (i j : 𝕀) → ℕ [ ]
data D2 (s t : S¹) : Type 0 where
  d0 d1 : D2 s t
data EE (A : Type 0) (a : A) : A → Type 0 where
  rf : EE A a a
gid : ℕ → ℕ
gid x = x
gk : ℕ → ℕ
gk x = zero
data D (T : Type 0) : ℕ → T → T → Type 0 where
  d0 : (t : T) → D T zero t t
  dk : (a : ℕ) (b d : T) → D T a b d → D T a b d
data D1 (T : Type 0) : ℕ → T → Type 0 where
  e0 : (t : T) → D1 T zero t
  e1 : (a : ℕ) (b : T) → D1 T a b → D1 T a b
data Dg (g : ℕ → ℕ) : ℕ → ℕ → Type 0 where
  g0 : Dg g zero zero
  g1 : (a b : ℕ) → Dg g a (g b) → Dg g a (g b)
data V0 (A : Type 0) : ℕ → Type 0 where
  vn : V0 A zero
  vc : (k : ℕ) → A → V0 A k → V0 A (suc k)
data Z : ℕ → Type 0 where
  zz : Z zero
  zs : (m : ℕ) → Z (suc m)
data Zt (T : Type 0) : ℕ → T → Type 0 where
  zt0 : (t : T) → Zt T zero t
  zt1 : (m : ℕ) (t : T) → Zt T (suc m) t
data Y (T : Type 0) : ℕ → T → Type 0 where
  y0 : (a : ℕ) (b : T) → Y T a b
  y1 : (a : ℕ) (b : T) → Y T a b → Y T a b
Qn : Type 0
Qn = (i : 𝕀) → ℕ [ ]
data C : Type 0 where
  pt : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
data Cp (s : S¹) : Type 0 where
  cpt : ℕ → Cp s
  cnode : Cp s → Cp s
  cseg : (n : ℕ) (j : 𝕀) → Cp s [ j = 0 ↦ cpt n | j = 1 ↦ cpt n ]
";

/// A face, as σ puts it for a cofibration variable: written in the text, and made as a value.
#[derive(Clone)]
enum F {
    /// `r = s`, each an end or a variable of Γ.
    Eq(&'static str, &'static str),
    Or(Vec<F>),
}

impl F {
    fn text(&self) -> String {
        match self {
            F::Eq(r, s) => format!("({r} = {s})"),
            F::Or(all) => {
                let all: Vec<String> = all.iter().map(F::text).collect();
                format!("({})", all.join(" ∨ "))
            }
        }
    }

    fn face(&self, m: &mut Model, dim: &dyn Fn(&mut Model, &str) -> Val) -> Face {
        match self {
            F::Eq(r, s) => {
                let (r, s) = (dim(m, r), dim(m, s));
                m.face_eq(r, s)
            }
            F::Or(all) => {
                let all: Vec<Face> = all.iter().map(|f| f.face(m, dim)).collect();
                m.face_or(&all)
            }
        }
    }
}

/// What σ puts for a variable of Γ.
#[derive(Clone)]
enum Put {
    /// An end, or another variable of Γ.
    Dim(&'static str),
    Face(F),
    /// A closed term, or a closed type, as the text writes it.
    Term(&'static str),
}

fn read(p: &mut Program, text: &str) -> Result<(), String> {
    let serve: Serve = Rc::new(rec::serve);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        tree::compile(m, f).map_err(|ended| match ended {
            Ended::Stopped(_) => "stopped".to_owned(),
            Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
        })
    };
    p.read(text, &serve, &mut compile)
}

fn under(gamma: &[(&str, &str)], decl: &str) -> String {
    if gamma.is_empty() {
        return format!("{decl}\n");
    }
    let binders: Vec<String> = (gamma.iter())
        .map(|(x, ty)| format!("({x} : {ty})"))
        .collect();
    let indented: String = decl.lines().map(|l| format!("  {l}\n")).collect();
    format!("mod _ {} where\n{indented}", binders.join(" "))
}

/// `decl` is a signature with its clauses, `@` for the function's name, over Γ = `gamma`. What was said of the base; and
/// of the instance at σ, with, where both are admitted, whether the base's type and term at σ convert with the instance's.
/// What σ does not name stays a variable of Γ, at the instance too.
fn law_2(
    gamma: &[(&'static str, &'static str)],
    decl: &str,
    sigma: &[(&'static str, Put)],
) -> (Result<(), String>, Result<bool, String>) {
    let mut p = Program::new();
    read(&mut p, DECLARED).expect("the declarations are read");
    let said = read(&mut p, &under(gamma, &decl.replace('@', "fb")));
    let of_the_base: Vec<_> = (gamma.iter())
        .map(|(x, _)| (*x, p.outer(x).expect("a variable of Γ")))
        .collect();
    // σ, written out
    let mut text = decl.replace('@', "fi");
    for (x, put) in sigma {
        text = text.replace(
            x,
            &match put {
                Put::Dim(r) => (*r).to_owned(),
                Put::Face(face) => face.text(),
                Put::Term(t) => format!("({t})"),
            },
        );
    }
    let left: Vec<(&str, &str)> = (gamma.iter())
        .filter(|(x, _)| !sigma.iter().any(|(y, _)| x == y))
        .copied()
        .collect();
    let instance = read(&mut p, &under(&left, &text));
    let kept = instance.map(|()| {
        if said.is_err() {
            return true; // no law is owed
        }
        // The instance's module has bound what is left of Γ anew: σ puts those variables for the base's.
        let anew: Vec<_> = (left.iter())
            .map(|(x, _)| (*x, p.outer(x).expect("a variable of Γ")))
            .collect();
        let dim = |m: &mut Model, r: &str| match r {
            "0" => m.end(false),
            "1" => m.end(true),
            x => {
                let (_, var) = anew.iter().find(|(y, _)| *y == x).expect("it is left");
                m.var_value(*var)
            }
        };
        let values: Vec<_> = (of_the_base.iter())
            .map(|(x, var)| {
                let value = match sigma.iter().find(|(y, _)| y == x) {
                    Some((_, Put::Dim(r))) => dim(&mut p.m, r),
                    Some((_, Put::Face(face))) => {
                        let face = face.face(&mut p.m, &dim);
                        p.m.face_value(face)
                    }
                    Some((_, Put::Term(t))) => p.term(t, None).expect("σ's term is read"),
                    None => dim(&mut p.m, x),
                };
                (*var, value)
            })
            .collect();
        let ok = |answer: crate::sem::Ask<Val>| answer.unwrap_or_else(|_| panic!("a stop"));
        let (ty, value) = (p.ty("fb").unwrap(), p.value("fb").unwrap());
        let (ty, value) = (
            ok(p.m.instance(ty, &values)),
            ok(p.m.instance(value, &values)),
        );
        let (its_ty, its_value) = (p.ty("fi").unwrap(), p.value("fi").unwrap());
        let types = judge::types_convert(&mut p.m, ty, its_ty);
        let terms = judge::converts(&mut p.m, value, its_value, its_ty);
        types.unwrap_or_else(|_| panic!("a stop")).is_ok()
            && terms.unwrap_or_else(|_| panic!("a stop")).is_ok()
    });
    (said, kept)
}

const TWO: &[(&str, &str)] = &[("oi", "𝕀"), ("oj", "𝕀")];

/// Every σ on two dimensions that puts an end or the other dimension for one or both.
