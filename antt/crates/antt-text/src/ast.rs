// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parsed, still named, syntax of a file. Positions are byte offsets into the source.

/// A byte range in the source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// A level expression as written. It has no `Clone` and no `Debug`, as [`Raw`] has none.
/// ```compile_fail,E0277
/// fn has<T: Clone>() {}
/// has::<antt_text::ast::RawLevel>();
/// ```
/// ```compile_fail,E0277
/// fn has<T: std::fmt::Debug>() {}
/// has::<antt_text::ast::RawLevel>();
/// ```
pub enum RawLevel {
    Num(u32),
    Var(String, Span),
    Plus(Box<RawLevel>, u32),
    Max(Box<RawLevel>, Box<RawLevel>),
}

/// Freed by a loop, as [`Raw`] is.
impl Drop for RawLevel {
    fn drop(&mut self) {
        fn take(l: &mut RawLevel, todo: &mut Vec<RawLevel>) {
            let mut one = |l: &mut Box<RawLevel>| {
                if matches!(**l, RawLevel::Plus(..) | RawLevel::Max(..)) {
                    todo.push(std::mem::replace(&mut **l, RawLevel::Num(0)));
                }
            };
            match l {
                RawLevel::Num(_) | RawLevel::Var(..) => {}
                RawLevel::Plus(a, _) => one(a),
                RawLevel::Max(a, b) => {
                    one(a);
                    one(b);
                }
            }
        }
        let mut todo = Vec::new();
        take(self, &mut todo);
        while let Some(mut l) = todo.pop() {
            take(&mut l, &mut todo);
        }
    }
}

/// A term as written.
///
/// It has no `Clone` and no `Debug`. Those that the compiler derives recurse, a stack frame or more for each level
/// of the term, and nothing copies or prints one.
/// ```compile_fail,E0277
/// fn has<T: Clone>() {}
/// has::<antt_text::ast::Raw>();
/// ```
/// ```compile_fail,E0277
/// fn has<T: std::fmt::Debug>() {}
/// has::<antt_text::ast::Raw>();
/// ```
pub enum Raw {
    /// A name: local variable, record field in a telescope, or top-level definition. The number is its
    /// mark, `x@k`: how many nearer bindings of the spelling it passes over (0: none is written).
    Var(String, u32, Span),
    /// `c {ℓ̄}` — a name, with its mark, and explicit level arguments (only definitions take them).
    Inst(String, u32, Vec<RawLevel>, Span),
    Type(RawLevel, Span),
    /// `(x : A) → B`; `A → B` has binder `_`.
    Pi(String, Box<Raw>, Box<Raw>, Span),
    /// `(x y z : A) → B` — one domain shared by several binders. Kept distinct from nested
    /// `Pi`s because the later binders' copies of `A` live under the earlier binders and must
    /// be *weakened*, not re-read with those binders in scope (`(A B : A) → …` binds `B : A`
    /// at the OUTER `A`, as in Agda).
    Pis(Vec<(String, Span)>, Box<Raw>, Box<Raw>, Span),
    /// `λ x. t`, `λ (i : 𝕀). t`, `λ (φ : 𝔽). t` — the binder's sort is written (the kernel's λ
    /// carries it; the surface language will have one λ and take the sort from the type).
    Lam(BinderSort, String, Box<Raw>, Span),
    App(Box<Raw>, Box<Raw>, Span),
    Let(String, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    The(Box<Raw>, Box<Raw>, Span),
    RecTy(Vec<(String, Raw)>, Span),
    /// `(a : A) × (b : B) × C` — the positional record type with fields `0`, `1`, `2`, …: one
    /// entry per component, carrying the binder name later components may use (`_` when the
    /// component was written without one). At least two components; flat, so `A × (B × C)` is
    /// a two-field type whose second field is a pair (`docs/surface-syntax.md` §1.5).
    Sigma(Vec<(String, Raw)>, Span),
    Rec(Vec<(String, Raw)>, Span),
    /// `t.f` — a projection; or, when `t` is a sort's name, `X.c`, a constructor written by its
    /// sort (the scope checker decides), which may carry level arguments `X.c {ℓ̄}` (a path
    /// constructor's; refused on a real projection).
    Proj(Box<Raw>, String, Vec<RawLevel>, Span),
    /// `(t)`, at the two places where parentheses count (docs/listing.md, "What a name means in core text"): as what is projected from,
    /// `(t).f`, and as the head of an application, `(t) u`. Everywhere else the parser gives `t` itself.
    Paren(Box<Raw>, Span),
    Hole(Span),
    /// `\nat 5`, without the backslash.
    Lit(String, Span),
    /// `elim X` or `elim X {ℓ̄}` — a sort's eliminator (all level arguments: the data
    /// declaration's, then the motive universe).
    Elim(String, Vec<RawLevel>, Span),

    // ---- the cubical forms (`docs/kernel/cubical.md`) ----
    /// `𝕀`, `0`, `1`.
    I(Span),
    I0(Span),
    I1(Span),
    /// `𝔽`, `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥`.
    CofTy(Span),
    CofEq(Box<Raw>, Box<Raw>, Span),
    CofAnd(Box<Raw>, Box<Raw>, Span),
    CofOr(Box<Raw>, Box<Raw>, Span),
    CofTop(Span),
    CofBot(Span),
    /// `Υ c`: the symbol's name, the span of the name, and the span of the whole.
    CofSym(String, Span, Span),
    /// `[ φ ]` and `*`.
    PrfTy(Box<Raw>, Span),
    Star(Span),
    /// `λ [φ]. t` — abstraction over a proof of `φ`.
    LamP(Box<Raw>, Box<Raw>, Span),
    /// `Ext (i j. A) [φ₁ ↦ u₁ | …]` — the n-ary extension type; the binders scope over `A` AND the
    /// faces (`docs/kernel/extension-types.md`).
    Ext(Vec<String>, Box<Raw>, Vec<(Raw, Raw)>, Span),
    /// `PathP (i. A) a₀ a₁`; `Path A a₀ a₁` has binder `_` — the spelling of the unary extension type
    /// `Ext (i. A) [i=0 ↦ a₀ | i=1 ↦ a₁]`.
    PathP(String, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    /// `⟨i j⟩ t` — dimension abstraction (one node per binder).
    PLam(String, Box<Raw>, Span),
    /// `e @ r s` — extension application: head, dimensions.
    ExtApp(Box<Raw>, Vec<Raw>, Span),
    /// `Sub A [φ ↦ u]` — the cubical subtype.
    SubTy(Box<Raw>, Box<Raw>, Box<Raw>, Span),
    /// `in_s t`; `out_s t`.
    InS(Box<Raw>, Span),
    OutS(Box<Raw>, Span),
    /// `[ φ₁ ↦ t₁ | … ]` — a partial element by cases.
    Sys(Vec<(Raw, Raw)>, Span),
    /// `coe r s (i. A) t`.
    Coe(Box<Raw>, Box<Raw>, String, Box<Raw>, Box<Raw>, Span),
    /// `fcoe r s (z. T) t` — formal coercion between indices (a kernel value form, written mostly
    /// in normal forms): same shape as `Coe`.
    FCoe(Box<Raw>, Box<Raw>, String, Box<Raw>, Box<Raw>, Span),
    /// `tcoe r s (z. X ps) ⟨ē⟩ t` — total-space coercion along a parameter line, with the
    /// argument's index tuple.
    TCoe(
        Box<Raw>,
        Box<Raw>,
        String,
        Box<Raw>,
        Vec<Raw>,
        Box<Raw>,
        Span,
    ),
    /// `hcom r s A [ φ₁ ↦ i. t₁ | … ] b`.
    HCom(
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Vec<(Raw, String, Raw)>,
        Box<Raw>,
        Span,
    ),
    /// `V r A B e` (`docs/kernel/universe.md`).
    V(Box<Raw>, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    /// `vin r A B e u v` — the V type's data, then the two components.
    VIn(Vec<Raw>, Span),
    /// `vproj r A B e t` — the V type's data, then the principal.
    VProj(Vec<Raw>, Span),
    /// `box r s A [ φ₁ ↦ (i. B₁) u₁ | … ] a` — the cap type, each side with the tube it lives in.
    Box(
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Vec<(Raw, String, Raw, Raw)>,
        Box<Raw>,
        Span,
    ),
    /// `cap r s A [ φ₁ ↦ i. B₁ | … ] t` — the cap type, the tubes, then the principal.
    Cap(
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Vec<(Raw, String, Raw)>,
        Box<Raw>,
        Span,
    ),
}

/// Dropping a term frees its subterms, which the derived glue would do by recursion, one frame
/// per node. Some forms the parser builds by LOOPS, to any length from flat text — application
/// spines `f x₁ … xₙ`, projection chains, `∧`/`∨` chains, the binders of one `λ x₁ … xₙ.` or
/// `⟨i₁ … iₙ⟩`, a telescope `(x₁ : A) (x₂ : B) … → C` (twenty million arguments are a 40 MB
/// file and would be twenty million nested frames) — and the rest by a recursion it probes
/// against the reading thread's stack (`parser.rs`, `antt_terms::stack`). Rather than keep a
/// list of which is which, every node's children are moved onto a work list here and freed one
/// at a time, so no drop of a `Raw` recurses more than one level whatever built it. `Clone` is
/// still the derived, recursive one: nothing clones a parsed term (the parser moves them).
impl Drop for Raw {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        take_children(self, &mut pending);
        while let Some(mut r) = pending.pop() {
            take_children(&mut r, &mut pending);
            // `r` drops here with hole leaves (or emptied vectors) for children: one level of glue
        }
    }
}

/// Move `r`'s direct subterms onto `out`, leaving hole leaves in the boxes and the vectors empty
/// (a child that is already a childless leaf is left where it is: nothing below it to unhook).
fn take_children(r: &mut Raw, out: &mut Vec<Raw>) {
    fn leaf(r: &Raw) -> bool {
        matches!(
            r,
            Raw::Var(..)
                | Raw::Inst(..)
                | Raw::Type(..)
                | Raw::Hole(_)
                | Raw::Lit(..)
                | Raw::Elim(..)
                | Raw::I(_)
                | Raw::I0(_)
                | Raw::I1(_)
                | Raw::CofTy(_)
                | Raw::CofTop(_)
                | Raw::CofBot(_)
                | Raw::CofSym(..)
                | Raw::Star(_)
        )
    }
    let mut tk = |b: &mut Box<Raw>| {
        if !leaf(b) {
            out.push(std::mem::replace(
