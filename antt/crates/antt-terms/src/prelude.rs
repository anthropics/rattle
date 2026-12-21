// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The built-in definitions (`docs/kernel/universe.md`), written as s-expressions ([`crate::sexp`]). A session takes them unchecked,
//! under the first ids; tests of antt-core have each kernel type them.
//!
//! `Fiber`, `IsContr` and `Equiv` give names to what the V type's rule fixes. Each kernel has its own text of these three, by which
//! it checks, and those tests hold it to this one.
//!
//! `hcom:V`, `coe:V/along`, `coe:V/across` and `hcom:composite` state the right-hand sides of the universe's Kan rules, each at a
//! subtype that gives the rule's boundary. No kernel computes by them; the export lists them. Their names contain `:`, which the
//! text format cannot lex.

use crate::Globals;
use crate::syntax::DefId;

/// Handles of the prelude's definitions.
#[derive(Clone, Debug)]
pub struct Prelude {
    /// `Fiber {α} (A B : Type α) (f : A → B) (b : B) : Type α = {0 : A; 1 : Path B (f 0) b}`
    pub fiber: DefId,
    /// `IsContr {α} (C : Type α) : Type α = {0 : C; 1 : (c : C) → Path C c 0}` — the contraction
    /// points TO the center (App. B p.163).
    pub is_contr: DefId,
    /// `Equiv {α} (A B : Type α) : Type α = {0 : A → B; 1 : (b : B) → IsContr (Fiber A B 0 b)}`
    pub equiv: DefId,
}

/// The names of the prelude's shape definitions, in `DEFS`' order. They live in the built-in
/// module `Prim` like every builtin: a front end shows them unqualified and lets a file's own
/// `Fiber` shadow them, `Prim.Fiber` reaching the kernel's regardless; to the kernel they are
/// three definition names like any other, which a user's bare `Fiber` does not collide with.
pub const NAMES: &[&str] = &["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"];

/// How many definitions are built in. They have the first ids.
pub const BUILT_IN: u32 = DEFS.len() as u32;

/// (name, level parameters, type, body) in [`crate::sexp`] notation, in dependency order. The
/// shapes come first; then the Kan rules' right-hand sides (`universe.md`, "How the rules are
/// implemented"), whose names contain `:` so that no front end can write them. Each Kan term is
/// a closed function of its rule's data: dimensions, the types, the equivalence, and — for a
/// composition — ONE cofibration `φ` with ONE partial element `N : (y : 𝕀) → [y = r ∨ φ] → T`
/// standing for the cap (`N r *`) and every tube (`N y *` under `φ`), so that tube–cap
/// agreement holds syntactically and the kernel's own `hcom` rule admits the body for an
/// arbitrary `N`. Each result type is the cubical SUBTYPE stating the rule's own boundary
/// (`… ≡ N s` under `φ ∨ r = s` for a composition, `… ≡ u` under `r = s` for a coercion), so
/// admitting the term checks not only that it inhabits the right type but that it is a
/// composition / coercion structure there; the bodies are `in_s` of the construction.
const DEFS: &[(&str, &[&str], &str, &str)] = &[
    (
        "Prim.Fiber",
        &["α"],
        "(Pi A (Type α) (Pi B (Type α) (Pi f (-> A B) (Pi b B (Type α)))))",
        "(lam A B f b (Sg (0 A) (1 (Path B (f 0) b))))",
    ),
    (
        "Prim.IsContr",
        &["α"],
        "(Pi C (Type α) (Type α))",
        "(lam C (Sg (0 C) (1 (Pi c C (Path C c 0)))))",
    ),
    (
        "Prim.Equiv",
        &["α"],
        "(Pi A (Type α) (Pi B (Type α) (Type α)))",
        "(lam A B (Sg (0 (-> A B)) (1 (Pi b B ((def Prim.IsContr α) ((def Prim.Fiber α) A B 0 b))))))",
    ),
    // hcom r⇝s (V x A B e) [φ ↦ y.N y] (N r)  =
    //   vin x A B e (O s) (hcom r⇝s B [φ ↦ y. vproj (N y) | x=0 ↦ y. e.0 (O y) | x=1 ↦ y. hcom r⇝y B [φ ↦ N] (N r)] (vproj (N r)))
    //   with O y := hcom r⇝y A [φ ↦ N] (N r) under x = 0            (Mörtberg §5.1.1; App. B p.163 H̃)
    (
        "hcom:V",
        &["α"],
        "(Pi x I (Pi A (Pi _ (Prf (= x i0)) (Type α)) (Pi B (Type α) \
           (Pi e (Pi _ (Prf (= x i0)) ((def Prim.Equiv α) (A *) B)) \
           (Pi r I (Pi s I (Pi φ F \
           (Pi N (Pi y I (Pi _ (Prf (or (= y r) φ)) (V x (A *) B (e *)))) \
             (Sub (V x (A *) B (e *)) (or (= r s) φ) ((N s) *))))))))))",
        "(ilam x (lam A B e (ilam r (ilam s (clam φ (lam N \
           (let O (Pi _ (Prf (= x i0)) (Pi y I (A *))) \
                  (lam* (= x i0) (ilam y (hcom r y (A *) ((N r) *) (φ z ((N z) *))))) \
