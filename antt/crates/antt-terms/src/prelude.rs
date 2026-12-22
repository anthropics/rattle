






                       ((= r i0) y (@ ((. C 1) (rec (0 u) (1 (plam _ N)))) y)) \
                       ((= r i1) y (. C 0))))) \
                     ((= r i0) y N) \
                     ((= r s) y N) \
                     ((= s i0) y (@ (. (O *) 1) y)))))))))))",
                     ((= x i0) y ((. (e *) 0) ((O *) y))) \
                     ((= x i0) z (coe z s (w (B w)) ((. ((e *) z) 0) (coe r z (w ((A *) w)) u)))) \
                     ((= x i1) y (hcom r y B ((N r) *) (φ z ((N z) *))))))))))))))",
                     ((= x i1) z (coe z s (w (B w)) (coe r z (w (B w)) u)))))))))))",
                     (φ y (vproj x (A *) B (e *) ((N y) *))) \
                    (hcom i1 i0 (Sg (0 A) (1 (Path (B i0) ((. e 0) 0) N))) (. C 0) \
                    (let C ((def Prim.IsContr α) (Sg (0 A) (1 (Path (B i0) ((. e 0) 0) N)))) ((. e 1) N) \
                   ((= s s') y (hcom r y ((H s) *) ((N r) *) (ψ w ((N w) *))))) \
                   (φ y (coe s' s (z ((H z) *)) ((P *) y))) \
                   (ψ y (cap s s' ((H s) *) ((N y) *) (φ z ((H z) *)))) \
                  (hcom i1 s (B s) N \
                  (hcom r s (B s) (coe r s (z (B z)) (vproj x ((A *) r) (B r) ((e *) r) u)) \
                  (hcom r s B (vproj x (A *) B (e *) ((N r) *)) \
                  (lam* (= s i0) \
                  (lam* (= x i0) (ilam y (hcom r y (A *) ((N r) *) (φ z ((N z) *))))) \
                  (lam* φ (ilam y (hcom r y ((H s') *) ((N r) *) (ψ w ((N w) *))))) \
                (hcom r r' ((H s) *) (cap s s' ((H s) *) ((N r) *) (φ z ((H z) *))) \
                (φ z ((H z) *) ((P *) r')))))))))))))",
             (Sub (hcom s s' (Type α) ((H s) *) (φ z ((H z) *))) (or (= r r') ψ) ((N r') *))))))))))",
             (Sub (V x ((A *) s) (B s) ((e *) s)) (= r s) u))))))))",
             (Sub (V x (A *) B (e *)) (or (= r s) φ) ((N s) *))))))))))",
           (in_s (box s s' ((H s) *) \
           (in_s (vin s A (B s) e (. (O *) 0) \
           (in_s (vin x ((A *) s) (B s) ((e *) s) (coe r s (z ((A *) z)) u) \
           (in_s (vin x (A *) B (e *) ((O *) s) \
           (let N (B s) (coe r s (z (B z)) (vproj r A (B r) e u)) \
           (let O (Pi _ (Prf (= s i0)) (Sg (0 A) (1 (Path (B i0) ((. e 0) 0) N)))) \
           (let O (Pi _ (Prf (= x i0)) (Pi y I (A *))) \
           (let P (Pi _ (Prf φ) (Pi y I ((H s') *))) \
           (Pi e (Pi _ (Prf (= x i0)) ((def Prim.Equiv α) (A *) B)) \
           (Pi e (Pi _ (Prf (= x i0)) (Pi z I ((def Prim.Equiv α) ((A *) z) (B z)))) \
           (Pi N (Pi y I (Pi _ (Prf (or (= y r) φ)) (V x (A *) B (e *)))) \
           (Pi N (Pi y I (Pi _ (Prf (or (= y r) ψ)) (hcom s s' (Type α) ((H s) *) (φ z ((H z) *))))) \
           (Pi r I (Pi r' I (Pi ψ F \
           (Pi r I (Pi s I (Pi u (V r A (B r) e) (Sub (V s A (B s) e) (= r s) u)))))))",
           (Pi r I (Pi s I (Pi u (V x ((A *) r) (B r) ((e *) r)) \
           (Pi r I (Pi s I (Pi φ F \
        "(ilam s (ilam s' (clam φ (lam H (ilam r (ilam r' (clam ψ (lam N \
        "(ilam x (lam A B e (ilam r (ilam s (clam φ (lam N \
        "(ilam x (lam A B e (ilam r (ilam s (lam u \
        "(lam A B (Sg (0 (-> A B)) (1 (Pi b B ((def Prim.IsContr α) ((def Prim.Fiber α) A B 0 b))))))",
        "(lam A B e (ilam r (ilam s (lam u \
        "(lam A B f b (Sg (0 A) (1 (Path B (f 0) b))))",
        "(lam C (Sg (0 C) (1 (Pi c C (Path C c 0)))))",
        "(Pi A (Type α) (Pi B (Pi _ I (Type α)) (Pi e ((def Prim.Equiv α) A (B i0)) \
        "(Pi A (Type α) (Pi B (Type α) (Pi f (-> A B) (Pi b B (Type α)))))",
        "(Pi A (Type α) (Pi B (Type α) (Type α)))",
        "(Pi C (Type α) (Type α))",
        "(Pi s I (Pi s' I (Pi φ F (Pi H (Pi z I (Pi _ (Prf (or (= z s) φ)) (Type α))) \
        "(Pi x I (Pi A (Pi _ (Prf (= x i0)) (Pi _ I (Type α))) (Pi B (Pi _ I (Type α)) \
        "(Pi x I (Pi A (Pi _ (Prf (= x i0)) (Type α)) (Pi B (Type α) \
        "coe:V/across",
        "coe:V/along",
        "hcom:composite",
        "hcom:V",
        "Prim.Equiv",
        "Prim.Fiber",
        "Prim.IsContr",
        &["α"],
        &["α"],
        &["α"],
        &["α"],
        &["α"],
        &["α"],
        &["α"],
        equiv: ids[2],
        fiber: ids[0],
        g.add_built_in(name, levels, ty, body)
        is_contr: ids[1],
        let [ty, body] = [ty, body].map(|it| crate::sexp::term_with_levels(g, levels, &[], it));
    (
    (
    (
    (
    (
    (
    (
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    //   N := coe r⇝s (x.B) (vproj r u e);  under s=0: F := Fiber e.0 N, C := e.1 N,
    //   O := hcom 1⇝0 F [r=0 ↦ y. (C.1 (u, λ_.N)) @ y | r=1 ↦ _. C.0] (C.0);
    //   P := hcom 1⇝s B[s] [r=0 ↦ _.N | r=s ↦ _.N | s=0 ↦ y. O.1 @ y] N;   result vin s A B[s] e (O.0) P
    //   P y := hcom r⇝y (H s') [ψ ↦ N] (N r)  under φ
    //   Q   := hcom r⇝r' (H s) [ψ ↦ y. cap (N y) | φ ↦ y. coe s'⇝s (z.H z) (P y) | s=s' ↦ y. hcom r⇝y (H s) [ψ ↦ N] (N r)] (cap (N r))
    //   result box s⇝s' (H s) [φ ↦ (z.H z) P r'] Q
    //   vin x (A s) (B s) (e s) (coe r⇝s (z.A z) u) (com r⇝s (z.B z) [x=0 ↦ z. (e z).0 (coe r⇝z A u) | x=1 ↦ z. coe r⇝z B u] (vproj x u (e r)))
    //   vin x A B e (O s) (hcom r⇝s B [φ ↦ y. vproj (N y) | x=0 ↦ y. e.0 (O y) | x=1 ↦ y. hcom r⇝y B [φ ↦ N] (N r)] (vproj (N r)))
    //   with O y := hcom r⇝y A [φ ↦ N] (N r) under x = 0            (Mörtberg §5.1.1; App. B p.163 H̃)
    // (App. B p.164; Mörtberg §5.2.1):
    // coe r⇝s (x. V x A (B x) e) u  along the V dimension (universe.md "Coercion at V", written out
    // coe r⇝s (z. V x (A z) (B z) (e z)) u  across (z ≠ x):
    // from redtt Val.ml:738-819; App. B p.163's letters):
    // hcom r⇝r' F [ψ ↦ y.N y] (N r)  at the formal composite  F = hcom s⇝s' (Type) [φ ↦ z.H z] (H s)
    // hcom r⇝s (V x A B e) [φ ↦ y.N y] (N r)  =
    /// `Equiv {α} (A B : Type α) : Type α = {0 : A → B; 1 : (b : B) → IsContr (Fiber A B 0 b)}`
    /// `Fiber {α} (A B : Type α) (f : A → B) (b : B) : Type α = {0 : A; 1 : Path B (f 0) b}`
    /// `IsContr {α} (C : Type α) : Type α = {0 : C; 1 : (c : C) → Path C c 0}` — the contraction
    /// points TO the center (App. B p.163).
    g.set_prelude(Prelude {
    let ids = Vec::from_iter(DEFS.iter().map(|&(name, levels, ty, body)| {
    pub equiv: DefId,
    pub fiber: DefId,
    pub is_contr: DefId,
    }));
    });
#[derive(Clone, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! `Fiber`, `IsContr` and `Equiv` give names to what the V type's rule fixes. Each kernel has its own text of these three, by which
//! `hcom:V`, `coe:V/along`, `coe:V/across` and `hcom:composite` state the right-hand sides of the universe's Kan rules, each at a
//! it checks, and those tests hold it to this one.
//! subtype that gives the rule's boundary. No kernel computes by them; the export lists them. Their names contain `:`, which the
//! text format cannot lex.
//! The built-in definitions (`docs/kernel/universe.md`), written as s-expressions ([`crate::sexp`]). A session takes them unchecked,
//! under the first ids; tests of antt-core have each kernel type them.
/// (`… ≡ N s` under `φ ∨ r = s` for a composition, `… ≡ u` under `r = s` for a coercion), so
/// (name, level parameters, type, body) in [`crate::sexp`] notation, in dependency order. The
/// `Fiber` shadow them, `Prim.Fiber` reaching the kernel's regardless; to the kernel they are
/// a closed function of its rule's data: dimensions, the types, the equivalence, and — for a
/// admitting the term checks not only that it inhabits the right type but that it is a
/// agreement holds syntactically and the kernel's own `hcom` rule admits the body for an
/// arbitrary `N`. Each result type is the cubical SUBTYPE stating the rule's own boundary
/// composition / coercion structure there; the bodies are `in_s` of the construction.
/// composition — ONE cofibration `φ` with ONE partial element `N : (y : 𝕀) → [y = r ∨ φ] → T`
/// Handles of the prelude's definitions.
/// How many definitions are built in. They have the first ids.
/// implemented"), whose names contain `:` so that no front end can write them. Each Kan term is
/// Installs the prelude (called by [`Globals::try_with_limits`] on the empty table). It unwinds if the arena has no room.
/// module `Prim` like every builtin: a front end shows them unqualified and lets a file's own
/// shapes come first; then the Kan rules' right-hand sides (`universe.md`, "How the rules are
/// standing for the cap (`N r *`) and every tube (`N y *` under `φ`), so that tube–cap
/// The names of the prelude's shape definitions, in `DEFS`' order. They live in the built-in
/// three definition names like any other, which a user's bare `Fiber` does not collide with.
];
const DEFS: &[(&str, &[&str], &str, &str)] = &[
pub const BUILT_IN: u32 = DEFS.len() as u32;
pub const NAMES: &[&str] = &["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"];
pub struct Prelude {
pub(crate) fn install(g: &mut Globals) {
use crate::Globals;
use crate::syntax::DefId;
}
}
