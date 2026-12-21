













                    .flat_map(|(p, _, t)| [p, t]),
                    .flat_map(|(p, _, t, u)| [p, t, u]),
                    .into_iter()
                    .into_iter()
                    one(a);
                    one(b);
                    todo.push(std::mem::replace(&mut **l, RawLevel::Num(0)));
                &mut **b,
                if matches!(**l, RawLevel::Plus(..) | RawLevel::Max(..)) {
                Raw::Hole(Span { start: 0, end: 0 }),
                RawLevel::Max(a, b) => {
                RawLevel::Num(_) | RawLevel::Var(..) => {}
                RawLevel::Plus(a, _) => one(a),
                std::mem::take(sides)
                std::mem::take(tubes)
                | Raw::CofBot(_)
                | Raw::CofSym(..)
                | Raw::CofTop(_)
                | Raw::CofTy(_)
                | Raw::Elim(..)
                | Raw::Hole(_)
                | Raw::I(_)
                | Raw::I0(_)
                | Raw::I1(_)
                | Raw::Inst(..)
                | Raw::Lit(..)
                | Raw::Star(_)
                | Raw::Type(..)
                }
                }
            ));
            );
            );
            // `r` drops here with hole leaves (or emptied vectors) for children: one level of glue
            let mut one = |l: &mut Box<RawLevel>| {
            match l {
            out.append(dims);
            out.append(idx);
            out.extend(
            out.extend(
            out.extend(std::mem::take(faces).into_iter().flat_map(|(p, t)| [p, t]));
            out.extend(std::mem::take(faces).into_iter().flat_map(|(p, t)| [p, t]));
            out.extend(std::mem::take(fs).into_iter().map(|(_, t)| t));
            out.push(std::mem::replace(
            r,
            Raw::Var(..)
            Raw::Var(_, _, s)
            take(&mut l, &mut todo);
            take_children(&mut r, &mut pending);
            tk(a);
            tk(a);
            tk(a);
            tk(a);
            tk(a);
            tk(a);
            tk(a);
            tk(a);
            tk(a);
            tk(b);
            tk(b);
            tk(b);
            tk(b);
            tk(b);
            tk(b);
            tk(b);
            tk(c);
            tk(c);
            tk(c);
            tk(c);
            tk(c);
            tk(c);
            tk(d);
            tk(d);
            tk(d);
            tk(d);
            tk(d);
            | Raw::App(_, _, s)
            | Raw::Box(_, _, _, _, _, s)
            | Raw::Cap(_, _, _, _, _, s) => *s,
            | Raw::Coe(_, _, _, _, _, s)
            | Raw::CofAnd(_, _, s)
            | Raw::CofBot(s)
            | Raw::CofEq(_, _, s)
            | Raw::CofOr(_, _, s)
            | Raw::CofSym(_, _, s)
            | Raw::CofTop(s)
            | Raw::CofTy(s)
            | Raw::Elim(_, _, s)
            | Raw::Ext(_, _, _, s)
            | Raw::ExtApp(_, _, s)
            | Raw::FCoe(_, _, _, _, _, s)
            | Raw::HCom(_, _, _, _, _, s)
            | Raw::Hole(s)
            | Raw::I(s)
            | Raw::I0(s)
            | Raw::I1(s)
            | Raw::InS(_, s)
            | Raw::Inst(_, _, _, s)
            | Raw::Lam(_, _, _, s)
            | Raw::LamP(_, _, s)
            | Raw::Let(_, _, _, _, s)
            | Raw::Lit(_, s)
            | Raw::OutS(_, s)
            | Raw::Paren(_, s)
            | Raw::PathP(_, _, _, _, s)
            | Raw::Pi(_, _, _, s)
            | Raw::Pis(_, _, _, s)
            | Raw::PLam(_, _, s)
            | Raw::PrfTy(_, s)
            | Raw::Proj(_, _, _, s)
            | Raw::Rec(_, s)
            | Raw::RecTy(_, s)
            | Raw::Sigma(_, s)
            | Raw::Star(s)
            | Raw::SubTy(_, _, _, s)
            | Raw::Sys(_, s)
            | Raw::TCoe(_, _, _, _, _, _, s)
            | Raw::The(_, _, s)
            | Raw::Type(_, s)
            | Raw::V(_, _, _, _, s)
            | Raw::VIn(_, s)
            | Raw::VProj(_, s)
            }
            };
        &self.sort_tys[k.min(self.sort_tys.len() - 1)]
        )
        body: Raw,
        bound: Option<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        fn take(l: &mut RawLevel, todo: &mut Vec<RawLevel>) {
        if !leaf(b) {
        let mut pending = Vec::new();
        let mut todo = Vec::new();
        level_params: Vec<String>,
        level_params: Vec<String>,
        level_params: Vec<String>,
        match self {
        matches!(
        name: String,
        name: String,
        name: String,
        name: String,
        name: String,
        name_span: Span,
        name_span: Span,
        name_span: Span,
        Raw::Box(a, b, c, sides, d, _) => {
        Raw::Coe(a, b, _, c, d, _) | Raw::FCoe(a, b, _, c, d, _) => {
        Raw::Ext(_, a, faces, _) => {
        Raw::ExtApp(a, dims, _) => {
        Raw::HCom(a, b, c, tubes, d, _) | Raw::Cap(a, b, c, tubes, d, _) => {
        Raw::Lam(_, _, a, _)
        Raw::Let(_, a, b, c, _) | Raw::PathP(_, a, b, c, _) | Raw::SubTy(a, b, c, _) => {
        Raw::Pi(_, a, b, _)
        Raw::RecTy(fs, _) | Raw::Sigma(fs, _) | Raw::Rec(fs, _) => {
        Raw::Sys(faces, _) => {
        Raw::TCoe(a, b, _, c, idx, d, _) => {
        Raw::V(a, b, c, d, _) => {
        Raw::Var(..)
        Raw::VIn(args, _) | Raw::VProj(args, _) => out.append(args),
        Span,
        Span,
        Span,
        Span,
        span: Span,
        span: Span,
        String,
        take(self, &mut todo);
        take_children(self, &mut pending);
        ty: Raw,
        ty: Raw,
        ty: Raw,
        Vec<(Raw, String, Raw)>,
        Vec<(Raw, String, Raw)>,
        Vec<(Raw, String, Raw, Raw)>,
        Vec<Raw>,
        while let Some(mut l) = todo.pop() {
        while let Some(mut r) = pending.pop() {
        | Raw::App(a, b, _)
        | Raw::CofAnd(a, b, _)
        | Raw::CofBot(_)
        | Raw::CofEq(a, b, _)
        | Raw::CofOr(a, b, _)
        | Raw::CofSym(..)
        | Raw::CofTop(_)
        | Raw::CofTy(_)
        | Raw::Elim(..)
        | Raw::Hole(_)
        | Raw::I(_)
        | Raw::I0(_)
        | Raw::I1(_)
        | Raw::InS(a, _)
        | Raw::Inst(..)
        | Raw::LamP(a, b, _) => {
        | Raw::Lit(..)
        | Raw::OutS(a, _) => tk(a),
        | Raw::Paren(a, _)
        | Raw::Pis(_, a, b, _)
        | Raw::PLam(_, a, _)
        | Raw::PrfTy(a, _)
        | Raw::Proj(a, _, _, _)
        | Raw::Star(_) => {}
        | Raw::The(a, b, _)
        | Raw::Type(..)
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
    ),
    ),
    ),
    ),
    // ---- the cubical forms (`docs/kernel/cubical.md`) ----
    /// `(a : A) × (b : B) × C` — the positional record type with fields `0`, `1`, `2`, …: one
    /// `(t).f`, and as the head of an application, `(t) u`. Everywhere else the parser gives `t` itself.
    /// `(t)`, at the two places where parentheses count (docs/listing.md, "What a name means in core text"): as what is projected from,
    /// `(x : A) → B`; `A → B` has binder `_`.
    /// `(x y z : A) → B` — one domain shared by several binders. Kept distinct from nested
    /// `[ φ ]` and `*`.
    /// `[ φ₁ ↦ t₁ | … ]` — a partial element by cases.
    /// `\nat 5`, without the backslash.
    /// `axiom name {ᾱ} : ty`: a whole declaration, with no defining equation. The name is admitted by its type alone.
    /// `box r s A [ φ₁ ↦ (i. B₁) u₁ | … ] a` — the cap type, each side with the tube it lives in.
    /// `c {ℓ̄}` — a name, with its mark, and explicit level arguments (only definitions take them).
    /// `cap r s A [ φ₁ ↦ i. B₁ | … ] t` — the cap type, the tubes, then the principal.
    /// `coe r s (i. A) t`.
    /// `e @ r s` — extension application: head, dimensions.
    /// `elim X` or `elim X {ℓ̄}` — a sort's eliminator (all level arguments: the data
    /// `Ext (i j. A) [φ₁ ↦ u₁ | …]` — the n-ary extension type; the binders scope over `A` AND the
    /// `Ext (i. A) [i=0 ↦ a₀ | i=1 ↦ a₁]`.
    /// `fcoe r s (z. T) t` — formal coercion between indices (a kernel value form, written mostly
    /// `hcom r s A [ φ₁ ↦ i. t₁ | … ] b`.
    /// `in_s t`; `out_s t`.
    /// `PathP (i. A) a₀ a₁`; `Path A a₀ a₁` has binder `_` — the spelling of the unary extension type
    /// `Pi`s because the later binders' copies of `A` live under the earlier binders and must
    /// `record Name {ᾱ} (p : A)… : Type ℓ where` followed by one field `f : A` per line (the
    /// `sealed name {ᾱ} : ty`: a whole declaration, with no defining equation.
    /// `Sub A [φ ↦ u]` — the cubical subtype.
    /// `symbol name ≤ bound`, or `symbol name` for the bound `⊤`: a whole declaration.
    /// `t.f` — a projection; or, when `t` is a sort's name, `X.c`, a constructor written by its
    /// `tcoe r s (z. X ps) ⟨ē⟩ t` — total-space coercion along a parameter line, with the
    /// `V r A B e` (`docs/kernel/universe.md`).
    /// `vin r A B e u v` — the V type's data, then the two components.
    /// `vproj r A B e t` — the V type's data, then the principal.
    /// `λ [φ]. t` — abstraction over a proof of `φ`.
    /// `λ x. t`, `λ (i : 𝕀). t`, `λ (φ : 𝔽). t` — the binder's sort is written (the kernel's λ
    /// `Υ c`: the symbol's name, the span of the name, and the span of the whole.
    /// `⟨i j⟩ t` — dimension abstraction (one node per binder).
    /// `𝔽`, `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥`.
    /// `𝕀`, `0`, `1`.
    /// A name: local variable, record field in a telescope, or top-level definition. The number is its
    /// a two-field type whose second field is a pair (`docs/surface-syntax.md` §1.5).
    /// argument's index tuple.
    /// at the OUTER `A`, as in Agda).
    /// be *weakened*, not re-read with those binders in scope (`(A B : A) → …` binds `B : A`
    /// carries it; the surface language will have one λ and take the sort from the type).
    /// component was written without one). At least two components; flat, so `A × (B × C)` is
    /// constructor's; refused on a real projection).
    /// declaration's, then the motive universe).
    /// entry per component, carrying the binder name later components may use (`_` when the
    /// faces (`docs/kernel/extension-types.md`).
    /// in normal forms): same shape as `Coe`.
    /// level parameters, the parameters and the universe — and, in the shared form, the declared
    /// mark, `x@k`: how many nearer bindings of the spelling it passes over (0: none is written).
    /// ONE entry, every sort's ([`DataClause::sort_ty`] does the lookup either way).
    /// per name in `names` (the universes must agree); in the shared form `data A | B (ps) : T`
    /// same layout as `data`; the "constructors" slot holds the fields).
    /// sort (the scope checker decides), which may carry level arguments `X.c {ℓ̄}` (a path
    /// telescope (possibly empty; always empty for a `record`) ending in the universe, read in
    /// The declared type of sort `k` (see `sort_tys`: shared, it is the one written).
    /// The declared types of the sorts, after the colon: `(δ : Δ) → … → Type ℓ` — an index
    /// the scope of the parameters. In the per-sort form `data A (ps) : T₁ | B : T₂` one entry
    /// The sorts declared: one, or several separated by `|` for a mutual family (they share the
    /// type; see `sort_tys`).
    App(Box<Raw>, Box<Raw>, Span),
    Axiom {
    Box(
    Cap(
    Coe(Box<Raw>, Box<Raw>, String, Box<Raw>, Box<Raw>, Span),
    Cof,
    CofAnd(Box<Raw>, Box<Raw>, Span),
    CofBot(Span),
    CofEq(Box<Raw>, Box<Raw>, Span),
    CofOr(Box<Raw>, Box<Raw>, Span),
    CofSym(String, Span, Span),
    CofTop(Span),
    CofTy(Span),
    Data(DataClause),
    Def {
    Elim(String, Vec<RawLevel>, Span),
    Ext(Vec<String>, Box<Raw>, Vec<(Raw, Raw)>, Span),
    ExtApp(Box<Raw>, Vec<Raw>, Span),
    FCoe(Box<Raw>, Box<Raw>, String, Box<Raw>, Box<Raw>, Span),
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn leaf(r: &Raw) -> bool {
    HCom(
    Hole(Span),
    I(Span),
    I0(Span),
    I1(Span),
    InS(Box<Raw>, Span),
    Inst(String, u32, Vec<RawLevel>, Span),
    Interval,
    Lam(BinderSort, String, Box<Raw>, Span),
    LamP(Box<Raw>, Box<Raw>, Span),
    let mut tk = |b: &mut Box<Raw>| {
    Let(String, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    Lit(String, Span),
    match r {
    Max(Box<RawLevel>, Box<RawLevel>),
    Num(u32),
    OutS(Box<Raw>, Span),
    Paren(Box<Raw>, Span),
    PathP(String, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    Pi(String, Box<Raw>, Box<Raw>, Span),
    Pis(Vec<(String, Span)>, Box<Raw>, Box<Raw>, Span),
    PLam(String, Box<Raw>, Span),
    Plus(Box<RawLevel>, u32),
    PrfTy(Box<Raw>, Span),
    Proj(Box<Raw>, String, Vec<RawLevel>, Span),
    pub body: Raw,
    pub cons: Vec<(String, Span, Raw)>,
    pub end: usize,
    pub fn sort_ty(&self, k: usize) -> &Raw {
    pub fn span(&self) -> Span {
    pub level_params: Vec<String>,
    pub level_params: Vec<String>,
    pub name: String,
    pub names: Vec<(String, Span)>,
    pub params: Vec<(String, Raw)>,
    pub sort_tys: Vec<Raw>,
    pub span: Span,
    pub span: Span,
    pub start: usize,
    pub ty: Raw,
    Rec(Vec<(String, Raw)>, Span),
    Record(DataClause),
    RecTy(Vec<(String, Raw)>, Span),
    Sealed {
    Sig {
    Sigma(Vec<(String, Raw)>, Span),
    Star(Span),
    SubTy(Box<Raw>, Box<Raw>, Box<Raw>, Span),
    Symbol {
    Sys(Vec<(Raw, Raw)>, Span),
    TCoe(
    Term,
    The(Box<Raw>, Box<Raw>, Span),
    Type(RawLevel, Span),
    V(Box<Raw>, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    Var(String, Span),
    Var(String, u32, Span),
    VIn(Vec<Raw>, Span),
    VProj(Vec<Raw>, Span),
    }
    }
    }
    }
    }
    }
    },
    },
    },
    },
    },
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The parsed, still named, syntax of a file. Positions are byte offsets into the source.
///
/// (a child that is already a childless leaf is left where it is: nothing below it to unhook).
/// ```
/// ```
/// ```
/// ```
/// ```compile_fail,E0277
/// ```compile_fail,E0277
/// ```compile_fail,E0277
/// ```compile_fail,E0277
/// `data X {ᾱ} (p : A)… : Δ → Type ℓ where` (or `data X | Y … ` for a mutual family) followed by
/// `name {ᾱ} : ty` paired with its `name = body`.
/// `⟨i₁ … iₙ⟩`, a telescope `(x₁ : A) (x₂ : B) … → C` (twenty million arguments are a 40 MB
/// A byte range in the source.
/// a constructor); each constructor's target says which sort it belongs to and at which indices.
/// A level expression as written. It has no `Clone` and no `Debug`, as [`Raw`] has none.
/// A term as written.
/// against the reading thread's stack (`parser.rs`, `antt_terms::stack`). Rather than keep a
/// at a time, so no drop of a `Raw` recurses more than one level whatever built it. `Clone` is
/// Dropping a term frees its subterms, which the derived glue would do by recursion, one frame
/// file and would be twenty million nested frames) — and the rest by a recursion it probes
/// fn has<T: Clone>() {}
/// fn has<T: Clone>() {}
/// fn has<T: std::fmt::Debug>() {}
/// fn has<T: std::fmt::Debug>() {}
/// Freed by a loop, as [`Raw`] is.
/// has::<antt_text::ast::Raw>();
/// has::<antt_text::ast::Raw>();
/// has::<antt_text::ast::RawLevel>();
/// has::<antt_text::ast::RawLevel>();
/// It has no `Clone` and no `Debug`. Those that the compiler derives recurse, a stack frame or more for each level
/// its constructors `c : T`, one per line at a common indentation (deeper-indented lines continue
/// list of which is which, every node's children are moved onto a work list here and freed one
/// Move `r`'s direct subterms onto `out`, leaving hole leaves in the boxes and the vectors empty
/// of the term, and nothing copies or prints one.
/// One layout block: a type signature or a defining equation.
/// per node. Some forms the parser builds by LOOPS, to any length from flat text — application
/// spines `f x₁ … xₙ`, projection chains, `∧`/`∨` chains, the binders of one `λ x₁ … xₙ.` or
/// still the derived, recursive one: nothing clones a parsed term (the parser moves them).
/// What a λ binds in the core format (see [`Raw::Lam`]).
fn take_children(r: &mut Raw, out: &mut Vec<Raw>) {
impl DataClause {
impl Drop for Raw {
impl Drop for RawLevel {
impl Raw {
pub enum BinderSort {
pub enum Clause {
pub enum Raw {
pub enum RawLevel {
pub struct DataClause {
pub struct Decl {
pub struct Span {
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
