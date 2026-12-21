// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Core terms — the kernel's input language (`docs/kernel/core.md`, "Raw syntax"): [`Tm`] lists the forms.
//!
//! Terms live in a *safe index arena*: one
//! session-owned [`Terms`] holds every node, and a node is named by a 4-byte `Copy` handle
//! [`TmId`]. Nodes are immutable and immortal for the session; nothing is reference-counted or
//! dropped; handle equality is a sound (if incomplete) shortcut for term equality. Variable-size
//! parts — binder names, levels, record field lists, level-argument lists — are interned in
//! side tables of the same arena so that [`Tm`] itself stays small and `Copy`.
//!
//! [`Terms::add`] accepts a node only if every handle inside it was issued earlier by the same
//! arena, and so does a [`Draft`], so terms are finite DAGs by construction: a walk goes over them
//! without a cycle check. A handle from a *different* arena is a caller bug this cannot see:
//! there is one arena per [`crate::Globals`], and a handle names no session. Out of range it is
//! a panic. In range it names whatever this arena holds at that index, in silence.
//!
//! Term variables are de Bruijn *indices* (`Ix`, counting binders outward from the use). Binder names
//! are kept only as printing hints.

use crate::level::Level;
use crate::store::FixedState;
use antt_appendvec::{AppendVec, AtomicIndex, IndexWriter, Reader, Writer};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::convert::Infallible;
use std::sync::atomic::AtomicU32;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// The arena's own maps — the level interner, the memos of its rebuilding passes — keyed on its
/// ids and on level normal forms: hashed by the kernel's fixed hasher (`store::FixedHasher`), not
/// by `std`'s per-process seeded SipHash, whose resistance to adversarial keys nothing here needs
/// and whose rounds were measurable on every level interned and every node re-scoped.
type IdMap<K, V> = HashMap<K, V, FixedState>;

mod scratch;
pub use scratch::SCRATCH;
use scratch::Tab;

/// A de Bruijn index: `Ix(0)` is the nearest enclosing binder.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ix(pub u32);

/// A handle to a term node in a [`Terms`] arena.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TmId(u32);

impl TmId {
    /// The handle's position in the arena (for block arithmetic and diagnostics; not an
    /// invitation to fabricate handles — only [`Terms`] issues them).
    pub fn index(self) -> u32 {
        self.0
    }
    /// Whether the node was made in a scratch region or a task's arena (a final node cannot name it).
    pub fn is_scratch(self) -> bool {
        self.0 >= SCRATCH
    }
}

/// A handle to an interned [`Level`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LevelId(u32);

/// A handle to an interned [`Lit`] — a native extension's scalar literal.
/// Interned by content like a level: within one arena
/// and everything layered over its base, equal payloads of one extension are ONE id.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LitId(u32);

/// A scalar literal: the extension it belongs to and its payload — a byte string the kernel
/// treats as opaque except that it is CANONICAL (one byte string per abstract value; the
/// extension's single encoder guarantees it and [`crate::native`] states the law), so that byte
/// equality is the literal's equality and the bytes are what a content hash digests. Immutable
/// and shared (`Arc`); the shared arena holds its bytes in a payload table.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Lit {
    pub ext: crate::native::ExtIx,
    pub bytes: Arc<[u8]>,
}

/// The hasher of a task's maps that are keyed by a literal: std's SipHash. A text computes its payloads, so it could make many collide under the kernel's own
/// hasher. Nothing may be ordered or stored by this hash: std may change it.
pub(crate) type LitState = std::hash::BuildHasherDefault<std::hash::DefaultHasher>;

/// The hash of a literal in the arena's index, which places an entry by the low bits. Without the high ones, numbers that agree in their low bytes start at a few places.
/// (Payloads that are made to share the whole hash still do.)
pub(crate) fn lit_hash(l: &Lit) -> u64 {
    let fold = |h: u64| h ^ h >> 32;
    fold(hash_of(&fold(hash_of(l))))
}

/// An interned identifier: a binder name (a printing hint only) or a record field name
/// (significant: fields are projected by name).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Name(u32);

/// A definition in [`crate::Globals`], by position in admission order. A term can only be
/// admitted if the definitions that it names exist.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DefId(pub u32);

/// A metavariable of an elaborator's, which shares this term type
/// (`docs/kernel/interface.md`). No door admits a term that contains one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MetaId(pub u32);

// ---- data types ----

/// A data declaration in [`crate::Globals`], by position in admission order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DataId(pub u32);

/// A record declaration in [`crate::Globals`], by position in admission order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RecordId(pub u32);

/// One sort (type former) of a data declaration — declarations may be mutual families.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SortRef {
    pub data: DataId,
    pub sort: u32,
}

/// One constructor of a data declaration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ConRef {
    pub data: DataId,
    pub con: u32,
}

/// A run of argument terms in the arena (a constructor's fields, in declaration order).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Args {
    start: u32,
    len: u32,
}

impl Args {
    /// The empty run, which every arena has.
    pub const NONE: Args = Args { start: 0, len: 0 };

    /// Whether the run was made in a scratch region or a task's arena (a final node cannot name it).
    pub fn is_scratch(self) -> bool {
        self.start >= SCRATCH
    }
    pub fn len(self) -> usize {
        self.len as usize
    }
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// A run of `(field name, field type or value)` pairs in the arena: a record telescope or a
/// record literal's fields, in declaration order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fields {
    start: u32,
    len: u32,
}

/// A run of level arguments `{ℓ̄}` in the arena.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LevelArgs {
    start: u32,
    len: u32,
}

impl Fields {
    /// Whether the run was made in a scratch region or a task's arena (a final node cannot name it).
    pub fn is_scratch(self) -> bool {
        self.start >= SCRATCH
    }
    pub fn len(self) -> usize {
        self.len as usize
    }
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

impl LevelArgs {
    /// Whether the run was made in a scratch region or a task's arena (a final node cannot name it).
    pub fn is_scratch(self) -> bool {
        self.start >= SCRATCH
    }
    pub fn len(self) -> usize {
        self.len as usize
    }
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// One node of core syntax. In the notation of `core.md`:
///
/// ```text
/// t, u, A, B ::= x | c{ℓ̄} | let x : A = t in u | the A t | Type ℓ
///              | (x : A) → B | λx. t | t u
///              | {f₁ : A₁; …; fₙ : Aₙ} | record {f₁ = t₁; …} | t.f          (n ≥ 0)
///              | ?m                                                           (rejected)
///              | X{ℓ̄} | c t̄ | elim_X{ℓ̄, κ}
///              | n                          (a native literal of a bound sort)
///              | 𝕀 | 0 | 1 | 𝔽 | r = s | φ ∧ ψ | φ ∨ ψ | ⊤ | ⊥ | Υ c | [φ] | * | λ𝕀i. t | λ𝔽α. t | λ*:φ. t
///              | V r A B e | vin r A B e u v | vproj r A B e t | box r s A [φ ↦ (x.B) u] a | cap r s A [φ ↦ x.B] t
///              | Ext (ī). A [φ₁ ↦ u₁ | …] | ⟨ī⟩ t | e @ r̄ | A [φ ↦ u] | in_s t | out_s t
///              | [φ₁ ↦ t₁ | …] | coe r s (i.A) t | hcom r s A [φ ↦ i.t | …] b
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tm {
    /// `x` — a bound variable.
    Var(Ix),
    /// `c{ℓ̄}` — a reference to an admitted definition, instantiating its level parameters.
    Def(DefId, LevelArgs),
    /// `let x : A = t in u`.
    Let(Name, TmId, TmId, TmId),
    /// `the A t` — ascription, the one switch from checking to inference.
    The(TmId, TmId),
    /// `Type ℓ`.
    Type(LevelId),
    /// `(x : A) → B`.
    Pi(Name, TmId, TmId),
    /// `λx. t` — checkable only; the domain comes from the type.
    Lam(Name, TmId),
    /// `t u`.
    App(TmId, TmId),
    /// `{f₁ : A₁; …; fₙ : Aₙ}` — a record type: a dependent telescope of named fields (possibly
    /// none: `{}` is a unit type with η), each type binding the previous fields as variables
    /// (`core.md`, "Π and records").
    RecTy(Fields),
    /// `record {f₁ = t₁; …}` — a record literal: checkable only, fields in the type's order.
    Rec(Fields),
    /// `t.f` — projection of a named field.
    Proj(TmId, Name),
    /// `?m` — reserved for the elaborator; never admitted (`ErrorKind::MetaInKernel`).
    Meta(MetaId),

    // ---- data types (`docs/kernel/signatures.md`, `eliminators.md`) ----
    /// `X{ℓ̄}` — a sort's type former, a constant of type `(ps : Γ_P) → (δ : Δ) → Type ℓ`, applied
    /// to its parameters and then its indices by ordinary application.
    DataTy(SortRef, LevelArgs),
    /// `c t̄` — a POINT constructor applied to exactly its fields. Checkable only: the parameters
    /// come from the type it is checked against and are written nowhere in the term (R3); the
    /// indices of that type must be the ones the constructor's fields determine. A path
    /// constructor is [`Tm::PathCon`].
    Con(ConRef, Args),
    /// A native extension's SCALAR literal: a closed
    /// canonical form of the data type the session has bound to that extension, abbreviating a
    /// constructor term of it (`5` for `suc (suc … zero)`) — the extension peels one
    /// constructor layer off it wherever a rule matches on a constructor. Infers its type (the
    /// bound sort, which has no parameters, indices or levels); interval-free and variable-free.
    Lit(LitId),
    /// `elim_X{ℓ̄, κ}` — a sort's eliminator, a constant of type
    /// `(ps : Γ_P) → (P̄ : motives) → (m̄ : methods) → (δ : Δ) → (x : X ps δ) → P_X δ x`; the extra
    /// level `κ` is the motives' universe (large elimination).
    Elim(SortRef, LevelArgs),
    /// `c{ℓ̄}` — a PATH constructor, a constant of type `(ps : Γ_P) → (x̄ : fields) → (i : 𝕀) →
    /// X ps ē` applied by ordinary application (`hits.md`, "This stage"): unlike a point
    /// constructor it carries the level arguments and takes the parameters, because its value
    /// must compute to a face that may mention them with no type in hand (R3).
    PathCon(ConRef, LevelArgs),
    /// `R{ℓ̄}` — a declared (nominal) record's type former, a constant of type
    /// `(ps : Γ_P) → Type ℓ` applied to its parameters; its literals are `record {…}` and its
    /// eliminators the projections `.f` (`signatures.md`, "record declarations").
    RecordTy(RecordId, LevelArgs),

    // ---- the cubical fragment (`docs/kernel/cubical.md`) ----
    /// `𝕀` — the interval pretype, usable only as a Π domain.
    IType,
    /// `0`, `1` : 𝕀 (interval *variables* are ordinary `Var`s bound by a Π/λ over `𝕀`).
    I0,
    I1,
    /// `𝔽` — the pretype of cofibrations, usable only as a Π domain.
    CofType,
    /// `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥` : 𝔽.
    CofEq(TmId, TmId),
    CofAnd(TmId, TmId),
    CofOr(TmId, TmId),
    CofTop,
    CofBot,
    /// `Υ d` : 𝔽 — the proposition symbol that the entry `d` of the table declares: a cofibration
    /// variable that no binder binds (`docs/kernel/sealed.md`).
    CofSym(DefId),
    /// `[φ]` — the proof pretype of a cofibration, usable only as a Π domain.
    PrfType(TmId),
    /// `*` : `[φ]` when the context entails `φ`.
    Prf,
    /// `x. t` — a bare binder of an interval variable: the type line of `coe`, a tube of `hcom`.
    Bind(Name, TmId),
    /// `λi. t` over the interval and `λα. t` over `𝔽`: the binder's sort is part of the term
    /// (as cctt's `LLam`), because evaluation and read-back must instantiate the body with a
    /// variable of the right sort without a type at hand (conversion has the Π's domain).
    ILam(Name, TmId),
    CLam(Name, TmId),
    /// `λ*:φ. t` — abstraction over the proof sort `[φ]`; carries `φ` so that evaluation and
    /// read-back can assume it before going under the binder (conversion takes it from the
    /// type `[φ] → A`).
    LamP(TmId, TmId),
    /// `Ext (i₁ … iₙ). A [φ₁ ↦ u₁ | …]` — the n-ary extension type
    /// (`docs/kernel/extension-types.md`), one interval-binder layer per node: the child is the next
    /// `Ext` layer or the innermost [`Tm::ExtBody`], so the arity is the length of the chain
    /// (n ≥ 1). `PathP (i.A) a₀ a₁` is the unary instance with boundary `[i=0 ↦ a₀ | i=1 ↦ a₁]`
    /// ([`Terms::pathp`]).
    Ext(Name, TmId),
    /// `A [φ₁ ↦ u₁ | …]` under an extension type's binders: the family and the boundary — a `Sys`
    /// node whose cofibrations mention the BOUND dimensions only (no ambient dimension, no
    /// cofibration variable: the condition that makes the former Kan) and need not cover
    /// anything. The formation rule enforces that. Meaningful only as the innermost
    /// child of an `Ext` chain.
    ExtBody(TmId, TmId),
    /// `⟨i⟩ t` — dimension abstraction at an extension type (checkable only; nested for n > 1:
    /// the type it is checked against decides how many layers are one cube).
    ExtLam(Name, TmId),
    /// `e @ r₁ … rₙ` — application at n dimensions: the run is `e, r₁, …, rₙ` (n ≥ 1). Under a face of the boundary of
    /// `e`'s type that holds at `r̄` it is that face's component, on a stuck `e` too.
    ExtApp(Args),
    /// `A [φ ↦ u]` — the cubical subtype; `u` is checked under `φ` (typically a `Sys`).
    SubTy(TmId, TmId, TmId),
    /// `in_s t` (checkable); `out_s t`, which is `u` where the face `φ` of `t`'s type `A [φ ↦ u]` holds, on a stuck `t` too.
    InS(TmId),
    OutS(TmId),
    /// `[φ₁ ↦ t₁ | … | φₙ ↦ tₙ]` — the term-level split; the run is `φ₁, t₁, …, φₙ, tₙ`.
    Sys(Args),
    /// `coe r s (x.A) t`: `Coe(r, s, bind, t)` with `bind` a `Bind` node.
    Coe(TmId, TmId, TmId, TmId),
    /// `fcoe r s (z. X ps ē(z)) t` — formal coercion between the indices of an indexed sort, a
    /// VALUE when `r ≠ s` (`docs/kernel/kan-data.md` "Coercion"; CH Fig. 4): `FCoe(r, s, bind, t)`
    /// with `bind` a `Bind` node over a type line whose head is the sort and whose parameters do
    /// not vary. Refused at a sort with an empty index telescope.
    FCoe(TmId, TmId, TmId, TmId),
    /// `tcoe r s (z. X ps(z)) ⟨ē⟩ t` — total-space coercion along a PARAMETER line (CH Fig. 8),
    /// never a value: it computes on constructors, `fhcom` and `fcoe` values and is a stuck head
    /// on a neutral, which is the only way it reaches a term. The run is `r, s, bind, t, e₁…eₙ`:
    /// `bind` a `Bind` over a [`Tm::Spec`], `ē` the ARGUMENT's indices (at stage `r`; they do not
    /// vary — App. C (6.18)).
    TCoe(Args),
    /// `X{ℓ̄} ps` under the binder of a `tcoe`, and nowhere else: the run is the name of a sort, a
    /// [`Tm::DataTy`] node, and then its parameters. It is no term.
    Spec(Args),
    /// `hcom r s A [φ₁ ↦ x.t₁ | …] cap`: the run is `r, s, A, cap, φ₁, b₁, …` with `bᵢ` `Bind` nodes.
    /// At `A = Type ℓ` this is the formal composite type.
    HCom(Args),

    // ---- the universe (`docs/kernel/universe.md`) ----
    /// `V r A B e` — at `r = 0` it is `A`, at `r = 1` it is `B`; `e : Equiv A B` lives under `r = 0`.
    V(TmId, TmId, TmId, TmId),
    /// `vin r A B e u v` (checkable; at `r = 0` it is `u`, at `r = 1` it is `v`): the introduction
    /// of `V r A B e` CARRYING ITS TYPE'S DATA — the run is `r, A, B, e, u, v` — so that every
    /// premise of Angiuli App. B's rule (`r=0 ⊢ u : A`, `v : B`, `r=0 ⊢ e.0 u ≡ v : B`) is decided
    /// from the term under every restriction of the context, including where the V type it is
    /// checked against has already computed to `A` or `B`. A
    /// kernel forms `V r A B e`, checks the components against it, and compares it with the
    /// expected type. Conversion, type-directed, reads none of it; nor does any Kan rule.
    VIn(Args),
    /// `vproj r A B e t` (`e.0 t` at `r = 0`, `t` at `r = 1`): the projection out of `V r A B e`
    /// CARRYING THAT TYPE'S DATA — the run is `r, A, B, e, t` — so that its rule (the carried data
    /// form a type; that type is `t`'s; the result is `B`) is decided wherever the term stands, and
    /// so that it reduces on a neutral `t` when `r` becomes `0` (cooltt's `VProj` carries the same).
    VProj(Args),
    /// `box r s A [φ₁ ↦ (z.B₁) u₁ | …] a` (checkable; at `r = s` it is `a`, under a true `φₖ` it
    /// is `uₖ`): the introduction of the formal composite type `hcom r s (Type ℓ) [φₖ ↦ z.Bₖ] A`
    /// CARRYING THAT TYPE'S DATA — the run is `r, s, A, a, φ₁, b₁, u₁, …` with `bₖ` `Bind` nodes,
    /// the layout of `hcom`'s run with a side after each tube — so that every premise of App. B's
    /// rule (`a : A`; `φₖ ⊢ uₖ : Bₖ[s]`, `coe s⇝r (z.Bₖ) uₖ ≡ a : A`; sides agreeing on overlaps) is
    /// decided from the term under every restriction, including where the composite checked
    /// against has computed to `A` or a `Bₖ[s]`. A kernel forms the composite, checks the
    /// components against it, and compares it with the expected type.
    Box(Args),
    /// `cap r s A [φ₁ ↦ i.B₁ | …] t`: the projection out of the formal composite type
    /// `hcom r s (Type ℓ) [φₖ ↦ i.Bₖ] A` CARRYING THAT TYPE'S DATA — the run is `r, s, A, t, φ₁, b₁, …`
    /// with `bᵢ` `Bind` nodes, hcom's layout — so that its rule (the carried data form a type;
    /// that type is `t`'s; the result is `A`) is decided wherever the term stands, and so that it
    /// reduces on a neutral `t` under a face (cooltt's `Cap` carries the same).
    Cap(Args),
}

/// Binder and field names that are interned when a session's arena is created, so that they exist
/// before any task runs.
const FIXED_NAMES: &[&str] = &["_", "*", "0", "j", "w", "x", "y", "z"];

/// How much a session's shared arena reserves, per table (entries, not bytes). Address space
/// only — memory is committed as entries are written (`antt_appendvec`), except the three
/// interner indexes, committed whole when the session opens (their untouched pages stay the zero
/// page) — so the large figures cost nothing resident; what they must stay under is the process's address-space limit and the
/// `u32` id space. `LARGE`, `SMALL` and `with_nodes` give each run table as many entries as the node table.
/// [`Terms::final_lengths`] tells how full those four are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ArenaCapacity {
    pub nodes: usize,
    /// entries of each run table (`fields`, `level_args`, `args`)
    pub runs: usize,
    /// entries of the level and name tables; the literal table holds sixteen times as many;
    /// each payload arena holds sixteen atoms or bytes per entry of
    /// its table (but [`Self::literal_bytes`]); each index has four slots per entry of its table
    pub interned: usize,
}

impl ArenaCapacity {
    /// 2²⁹ nodes, ≈27 GiB of address space: what [`Self::for_this_process`] gives in a process
    /// with no address-space limit (sized from `docs/parallelism.md` "The session arena").
    pub const LARGE: ArenaCapacity = ArenaCapacity {
        nodes: 1 << 29,
        runs: 1 << 29,
        interned: 1 << 20,
    };
    /// A small arena, what [`Terms::new`] opens (the kernel's unit tests): 2²⁴ nodes, ≈0.6 GiB
    /// of address space.
    pub const SMALL: ArenaCapacity = ArenaCapacity {
        nodes: 1 << 24,
        runs: 1 << 24,
        interned: 1 << 16,
    };
    /// What a session should reserve when nobody sized it: [`Self::LARGE`] if the process has no
    /// address-space limit (`RLIMIT_AS`, `ulimit -v`); otherwise a capacity by
    /// [`Self::with_nodes`], within a sixty-fourth of the largest, whose reservation fits a quarter of the limit (the rest is left for
    /// other sessions — two or three more fit — the heap and thread stacks), never below
    /// [`Self::with_nodes`]'s 2¹⁶ floor. Address space only: nothing is resident until written.
    /// The `antt` binary additionally refuses to start when this falls below 2²⁰ nodes.
    pub fn for_this_process() -> ArenaCapacity {
        ArenaCapacity::for_address_space(crate::address_space_limit())
    }

    /// [`Self::for_this_process`]'s rule for a given address-space limit (`None`: unlimited).
    pub fn for_address_space(limit: Option<usize>) -> ArenaCapacity {
        let mut fit = ArenaCapacity::LARGE;
        while fit.nodes > 1 << 16 && limit.is_some_and(|limit| fit.reserved(true) > limit / 4) {
            fit = ArenaCapacity::with_nodes(fit.nodes - fit.nodes / 64);
        }
        fit
    }

    /// `LARGE` with the node count replaced (the `--arena-nodes` flag, or what fits an
    /// address-space limit), the other tables scaled to it in LARGE's proportions.
    pub fn with_nodes(nodes: usize) -> ArenaCapacity {
        let nodes = nodes.clamp(1 << 16, SCRATCH as usize - 1);
        ArenaCapacity {
            nodes,
            runs: nodes,
            interned: (nodes / 512).max(1 << 11),
        }
    }

    /// The room for the bytes of literals: 8 GiB in `LARGE`, and more in proportion. Where address space is short, in a smaller arena or
    /// under a limit, it is sixteen bytes a literal.
    fn literal_bytes(self, limited: bool) -> usize {
        let large = !limited && self.interned >= ArenaCapacity::LARGE.interned;
        (self.interned).saturating_mul(if large { 1 << 13 } else { 1 << 8 })
    }

    /// Address space a [`SharedTerms`] of this capacity reserves, in bytes: the sum over its ten
    /// tables (payload arenas included) and three indexes (whole pages each, so a slight
    /// underestimate).
    pub fn reserved_bytes(self) -> usize {
        self.reserved(crate::address_space_limit().is_some())
    }

    fn reserved(self, limited: bool) -> usize {
        use std::mem::size_of;
        let slots = |entries: usize| {
            let slots = entries.saturating_mul(4).max(16);
            (slots.checked_next_power_of_two()).map_or(usize::MAX, AtomicIndex::slots_for)
        };
        let (payload, lits) = (
            self.interned.saturating_mul(16),
            self.interned.saturating_mul(16),
        );
        [
            self.nodes.saturating_mul(size_of::<Tm>()),
            self.interned.saturating_mul(2 * size_of::<Span32>()),
            lits.saturating_mul(size_of::<LitRef>()),
            payload.saturating_mul(size_of::<u64>() + 1),
            self.literal_bytes(limited),
            self.runs.saturating_mul(
                size_of::<(Name, TmId)>() + size_of::<LevelId>() + size_of::<TmId>(),
            ),
            slots(self.interned).saturating_mul(2 * 8),
            slots(lits).saturating_mul(8),
        ]
        .iter()
        .fold(0usize, |a, &b| a.saturating_add(b))
    }
}

/// Where a shared level's atoms or a name's bytes lie in their payload arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Span32 {
    off: u32,
    len: u32,
}

/// A shared literal: its extension and where its bytes lie.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LitRef {
    ext: crate::native::ExtIx,
    len: u32,
    off: usize,
}

/// The SHARED part of a session's term arena: ten fixed-capacity append-only tables
/// (`antt_appendvec`; `docs/parallelism.md` "The session arena") that every thread reads without a
/// lock behind their published lengths, and that ONE thread at a time appends to — whoever holds
/// the [`Writers`] (the session's driver `Terms`, or the hand whose turn it is). Levels, literals and names are
/// interned: their tables hold handles into the payload arenas (`level_atoms`, `lit_bytes`,
/// `name_bytes`) and the three indexes find an existing entry by value, lock-free. Readers see whatever
/// was published when they took their snapshot; nothing is ever copied or frozen for them.
// (apart from the count of those who hold it, which is written often)
#[repr(align(128))]
pub struct SharedTerms {
    /// what was reserved (reported when a table fills, so the message can say what to raise)
    cap: ArenaCapacity,
    nodes: Arc<AppendVec<Tm>>,
    levels: Arc<AppendVec<Span32>>,
    level_atoms: Arc<AppendVec<u64>>,
    lits: Arc<AppendVec<LitRef>>,
    lit_bytes: Arc<AppendVec<u8>>,
    names: Arc<AppendVec<Span32>>,
    name_bytes: Arc<AppendVec<u8>>,
    fields: Arc<AppendVec<(Name, TmId)>>,
    level_args: Arc<AppendVec<LevelId>>,
    args: Arc<AppendVec<TmId>>,
    level_ix: Arc<AtomicIndex>,
    lit_ix: Arc<AtomicIndex>,
    name_ix: Arc<AtomicIndex>,
    /// The next scratch id of each kind, for every arena over these tables but a hand's (`syntax/scratch.rs`).
    scratch_ids: Arc<ScratchIds>,
}

/// One counter for each of the seven kinds of id that an arena can issue in scratch.
#[derive(Debug)]
struct ScratchIds {
    nodes: AtomicU32,
    levels: AtomicU32,
    lits: AtomicU32,
    names: AtomicU32,
    fields: AtomicU32,
    level_args: AtomicU32,
    args: AtomicU32,
}

impl Default for ScratchIds {
    fn default() -> ScratchIds {
        let first = || AtomicU32::new(SCRATCH);
        ScratchIds {
            nodes: first(),
            levels: first(),
            lits: first(),
            names: first(),
            fields: first(),
            level_args: first(),
            args: first(),
        }
    }
}

/// The one set of writers of a [`SharedTerms`], made with it and moved into the session's
/// driver [`Terms`], which holds them until there are hands, which take them in turn ([`Terms::hand`]).
pub struct Writers {
    nodes: Writer<Tm>,
    levels: Writer<Span32>,
    level_atoms: Writer<u64>,
    lits: Writer<LitRef>,
    lit_bytes: Writer<u8>,
    names: Writer<Span32>,
    name_bytes: Writer<u8>,
    fields: Writer<(Name, TmId)>,
    level_args: Writer<LevelId>,
    args: Writer<TmId>,
    level_ix: IndexWriter,
    lit_ix: IndexWriter,
    name_ix: IndexWriter,
    /// The interned values again, as values, for the writer's own reads: the holder of the
    /// writers (the driver) reads a level, literal or name it can see without decoding it from
    /// the payload tables. Complete for every id below `used`, since whoever appends an entry appends here.
    level_values: Vec<Level>,
    lit_values: Vec<Lit>,
    name_values: Vec<Arc<str>>,
    /// Level to id, for every level in `level_values` (entered when [`Terms::level`] makes it): a
    /// repeat of [`Terms::level`] is answered here and skips `level_atoms` and the index probe.
    /// A cache: every entry is what the probe would find, since levels are never discarded
    /// and the driver's ids are final.
    level_ids: IdMap<Level, LevelId>,
    /// the arena these writers belong to (so a driver cannot be paired with another's)
    shared: Arc<SharedTerms>,
}

impl Writers {
    /// The arena these writers write.
    pub(crate) fn shared(&self) -> &Arc<SharedTerms> {
        &self.shared
    }
}

/// One thread's SNAPSHOT of the shared tables: readers whose lengths were taken together,
/// nodes FIRST (a node names runs, levels, literals and names published before it, so lengths
/// read after the node length cover everything a visible node mentions — `docs/parallelism.md`,
/// "ordering").
struct Readers {
    nodes: Reader<Tm>,
    levels: Reader<Span32>,
    level_atoms: Reader<u64>,
    lits: Reader<LitRef>,
    lit_bytes: Reader<u8>,
    names: Reader<Span32>,
    name_bytes: Reader<u8>,
    fields: Reader<(Name, TmId)>,
    level_args: Reader<LevelId>,
    args: Reader<TmId>,
}

impl Readers {
    fn of(s: &SharedTerms, live: bool) -> Readers {
        let nodes = s.nodes.reader().live(live); // first: see the struct's comment
        Readers {
            nodes,
            levels: s.levels.reader().live(live),
            level_atoms: s.level_atoms.reader().live(live),
            lits: s.lits.reader().live(live),
            lit_bytes: s.lit_bytes.reader().live(live),
            names: s.names.reader().live(live),
            name_bytes: s.name_bytes.reader().live(live),
            fields: s.fields.reader().live(live),
            level_args: s.level_args.reader().live(live),
            args: s.args.reader().live(live),
        }
    }

    /// Re-take every length (nodes first), keeping the handles: no reference count is written
    /// (`docs/parallelism.md`, stage two, on per-item handles).
    fn refresh(&mut self) {
        self.nodes.refresh();
        self.levels.refresh();
        self.level_atoms.refresh();
        self.lits.refresh();
        self.lit_bytes.refresh();
        self.names.refresh();
        self.name_bytes.refresh();
        self.fields.refresh();
        self.level_args.refresh();
        self.args.refresh();
    }
}

impl std::fmt::Debug for SharedTerms {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SharedTerms({} nodes)", self.nodes.len())
    }
}

impl SharedTerms {
    /// Reserve a session's arena, returning its one set of writers, which carry it
    /// ([`Writers::shared`]; [`Terms::driver`] takes them).
    ///
    /// # Errors
    /// If the operating system refuses the reservation (an address-space limit below what
    /// `cap` asks is the usual cause), refuses to commit an index (a commit or memory limit), or
    /// a size passes the `u32` id space (`TooLarge`, which names no figure); the message says which.
    pub fn reserve(cap: ArenaCapacity) -> Result<Writers, antt_appendvec::ReserveError> {
        let too_large = antt_appendvec::ReserveError::TooLarge;
        let payload = cap.interned.checked_mul(16).ok_or(too_large)?;
        let slots = cap.interned.checked_mul(4).ok_or(too_large)?;
        // ids and payload offsets are u32, and the ids from `SCRATCH` up are for scratch
        let id_space = SCRATCH as usize - 1;
        if cap.nodes > id_space || cap.runs > id_space || payload > id_space {
            return Err(too_large);
        }
        let (nodes, w_nodes) = AppendVec::with_capacity(cap.nodes)?;
        let (levels, w_levels) = AppendVec::with_capacity(cap.interned)?;
        let (level_atoms, w_level_atoms) = AppendVec::with_capacity(payload)?;
        // (sized like a payload, sixteen times the other interned tables: `ArenaCapacity::interned`)
        let lits_cap = payload;
        let (lits, w_lits) = AppendVec::with_capacity(lits_cap)?;
        let room = cap.literal_bytes(crate::address_space_limit().is_some());
        let (lit_bytes, w_lit_bytes) = AppendVec::with_capacity(room)?;
        let (names, w_names) = AppendVec::with_capacity(cap.interned)?;
        let (name_bytes, w_name_bytes) = AppendVec::with_capacity(payload)?;
        let (fields, w_fields) = AppendVec::with_capacity(cap.runs)?;
        let (level_args, w_level_args) = AppendVec::with_capacity(cap.runs)?;
        let (args, w_args) = AppendVec::with_capacity(cap.runs)?;
        let (level_ix, w_level_ix) = AtomicIndex::with_capacity(slots)?;
        let (lit_ix, w_lit_ix) =
            AtomicIndex::with_capacity(lits_cap.checked_mul(4).ok_or(too_large)?)?;
        let (name_ix, w_name_ix) = AtomicIndex::with_capacity(slots)?;
        let shared = Arc::new(SharedTerms {
            cap,
            nodes,
            levels,
            level_atoms,
            lits,
            lit_bytes,
            names,
            name_bytes,
            fields,
            level_args,
            args,
            level_ix,
            lit_ix,
            name_ix,
            scratch_ids: Arc::default(),
        });
        // an index refuses at half its capacity; every table must refuse first, so that an
        // interned entry is never left without its slot (Terms::level's order relies on it)
        assert!(
            shared.level_ix.capacity() / 2 >= cap.interned
                && shared.name_ix.capacity() / 2 >= cap.interned
                && shared.lit_ix.capacity() / 2 >= lits_cap
        );
        let writers = Writers {
            nodes: w_nodes,
            levels: w_levels,
            level_atoms: w_level_atoms,
            lits: w_lits,
            lit_bytes: w_lit_bytes,
            names: w_names,
            name_bytes: w_name_bytes,
            fields: w_fields,
            level_args: w_level_args,
            args: w_args,
            level_ix: w_level_ix,
            lit_ix: w_lit_ix,
            name_ix: w_name_ix,
            level_values: Vec::new(),
            lit_values: Vec::new(),
            name_values: Vec::new(),
            level_ids: IdMap::default(),
            shared: Arc::clone(&shared),
        };
        Ok(writers)
    }

    /// Number of term nodes published.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// What this arena reserved.
    pub fn capacity(&self) -> ArenaCapacity {
        self.cap
    }
}

impl Writers {
    /// Make visible every interned entry, every run, and the nodes below
    /// `tail`, where the open segment starts: what lies above it — a
    /// candidate under construction — stays unpublished until its block is closed. Order:
    /// payload arenas and runs, then the interned tables, then nodes — the reverse of the order
    /// `Readers` takes its lengths in, so a reader that sees a node sees whatever it names.
    fn publish_below(&mut self, tail: usize) {
        self.level_atoms.publish();
        self.lit_bytes.publish();
        self.name_bytes.publish();
        self.fields.publish();
        self.level_args.publish();
        self.args.publish();
        self.levels.publish();
        self.lits.publish();
        self.names.publish();
        assert!(
            self.nodes.published() <= tail,
            "settle: the open segment starts below what is published"
        );
        self.nodes.publish_to(tail);
    }
}

/// An arena's own tables, numbered in scratch ids (`syntax/scratch.rs`) and dropped whole.
/// Interned SHARED-FIRST: a value the shared arena already holds, visibly to this
/// arena, keeps its shared id ([`Terms::level`]; a level asked for before is answered from
/// `level_ids`, which holds that same answer).
#[derive(Default, Debug)]
struct Scratch {
    nodes: Tab<Tm>,
    levels: Tab<Level>,
    /// Level to id, for every level this task has asked for: the ones in `levels`, and the
    /// shared ones [`Terms::level`] found for it (right for the snapshot's life, which ends at
    /// [`Terms::reset`], where this is cleared with the rest). A repeat is answered from here.
    level_ids: RefCell<IdMap<Level, LevelId>>,
    lits: Tab<Lit>,
    lit_ids: RefCell<std::collections::HashMap<Lit, LitId, LitState>>,
    names: Tab<Arc<str>>,
    name_ids: RefCell<BTreeMap<Arc<str>, Name>>,
    fields: Tab<(Name, TmId)>,
    level_args: Tab<LevelId>,
    args: Tab<TmId>,
}

/// Whether the DRIVER's scratch region is in use ([`Terms::scratch`]). (A task arena's scratch
/// always is.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Region {
    /// Nothing is in it: what the driver adds is final.
    Closed,
    /// What the driver adds (nodes and runs) goes into it.
    Open,
    /// It can be read, and what the driver adds is final again ([`ScratchRegion::seal`]).
    Sealed,
}

/// What a [`Terms`] appends to: the shared arena itself (the session's DRIVER, through the
/// writers — ids final as issued, nothing ever renumbered; or, while its scratch region is open,
/// that region) or only its own scratch over a snapshot (a pool task).
// (an arena is made once per session or per worker thread and never moved in bulk, and a box would
// put a hop on the driver's every read)
#[allow(clippy::large_enum_variant)]
enum Backing {
    Driver(RefCell<Writers>),
    /// One of several that write in turn, and publish what they write at once ([`Terms::hand`]). The writers lie in the first place between turns, and in the second during this hand's.
    Hand(Arc<Mutex<Pen>>, RefCell<Pen>),
    Task,
}

/// The term arena as ONE THREAD sees it: the session's shared tables ([`SharedTerms`]) through a
/// snapshot, plus what this thread appends — for the session's driver, the shared tables' own
/// unpublished tail (through the [`Writers`] it holds: its ids are final, `close_block` is O(1),
/// nothing it holds is ever renumbered); for a pool task ([`Terms::over`]), scratch tables
/// numbered in scratch ids (`syntax/scratch.rs`), which die with the task. Append-only, and
/// appendable through a shared reference. Nothing hands out a borrow of the
/// interior except the payload views (`with_level`, `name_str`). A scratch node may name a final
/// one; nothing final names a scratch one ([`Terms::add`]).
/// Interning looks in the shared tables first, so a name or level the shared arena holds keeps
/// its shared id in every task: `Name` equality (fields project by name) and `LevelId` equality
/// (level equality) stay meaningful (`docs/parallelism.md`, "interning").
pub struct Terms {
    shared: Arc<SharedTerms>,
    readers: Readers,
    backing: Backing,
    /// This arena's own tables: a task's, always in use; the driver's, while `region` says so.
    scratch: Scratch,
    /// Where their ids come from: the session's counters, or a hand's own.
    ids: Arc<ScratchIds>,
    region: std::cell::Cell<Region>,
    /// First node of the current task's segment: everything below it is closed into some
    /// admitted item's [`Block`] (or is inter-task scratch, or published); everything at or
    /// above it belongs to the candidate being built (`docs/parallelism.md`, per-definition term
    /// blocks, stage one).
    tail_base: std::cell::Cell<u32>,
    /// The runs of levels that [`Terms::level_args_once`] has written outside a region. A driver's or a hand's are final; a task's arena asks for none.
    level_runs: RefCell<IdMap<Box<[LevelId]>, LevelArgs>>,
    /// Of a hand: a count of the final nodes, and one of the run entries, that only its own writes move.
    by_this_hand: std::cell::Cell<[usize; 2]>,
}

impl std::fmt::Debug for Terms {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // (not `len`, which draws ids to answer and can raise the arena's limit)
        f.debug_struct("Terms")
            .field("final_nodes", &self.final_len())
            .field("scratch_nodes", &self.scratch.nodes.len())
            .field("region", &self.region.get())
            .field("driver", &matches!(self.backing, Backing::Driver(_)))
            .finish()
    }
}

/// One table of a session's shared arena ([`SharedTerms`]), or the scratch table of the same kind,
/// named in a full arena's refusal ([`ArenaFull::Table`]). (No index fills: its table does first.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArenaTable {
    /// The term nodes ([`Tm`]).
    Nodes,
    /// The interned universe levels.
    Levels,
    /// The levels' payload, one entry a number: a level's constant, then a parameter and an
    /// offset for each of its `(parameter, offset)` pairs.
    LevelAtoms,
    /// The interned literals.
    Literals,
    /// The literals' payload bytes.
    LiteralBytes,
    /// The interned binder and field names.
    Names,
    /// The names' payload bytes.
    NameBytes,
    /// The runs of record fields ([`Fields`]).
    Fields,
    /// The runs of level arguments ([`LevelArgs`]).
    LevelArgs,
    /// The runs of argument terms ([`Args`]): a constructor's arguments, and the operands of
    /// systems, `hcom`, `tcoe`, `vin`/`vproj`, `box`/`cap` and extension-type applications.
    Args,
}

/// How a session's term arena ran out (`store::Resource::TermArena`'s payload).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArenaFull {
    /// `table`, or the scratch table of its kind, has no room for the entry or run being added;
    /// `entries` is the capacity `table` reserved.
    Table { table: ArenaTable, entries: u64 },
    /// The operating system would not commit more of a table's reservation.
    Commit,
    /// A table met the `u32` space of ids and run offsets.
    IdSpace,
    /// The session's scratch ids of one kind are spent: 3 × 2³⁰, counted as they are drawn.
    ScratchIds,
}

/// The arena's ids and run offsets are `u32` and its tables have a reserved capacity: past
/// either nothing more can be interned. That is a resource limit of the session, raised like the
/// task limits (`store::Resource::TermArena`; the arena knows no task, so it raises the payload with
/// no bytes and no steps): inside a task the store's boundary puts the task's steps in and the front
/// door reports it on the declaration; outside one
/// (e.g. while a core file's text is loaded) it reaches the driver, which reports it and stops.
#[cold]
#[inline(never)]
fn arena_full_at(how: ArenaFull, limit: u64) -> ! {
    crate::store::raise_loudly(crate::store::Resource::TermArena(how), 0, limit)
}

/// A shared table answered with an index past the `u32` id space (its capacity is below that: not met).
#[cold]
#[inline(never)]
fn arena_full() -> ! {
    arena_full_at(ArenaFull::IdSpace, u64::from(u32::MAX))
}

/// The session's scratch ids of one kind are spent (`syntax/scratch.rs`): 3 × 2³⁰, counted as they are
/// drawn, whatever is kept.
#[cold]
#[inline(never)]
fn scratch_ids_spent() -> ! {
    arena_full_at(ArenaFull::ScratchIds, (1 << 32) - u64::from(SCRATCH))
}

/// The id a scratch table issued; a table that could issue none raises the arena's refusal.
#[inline]
fn issued(r: Result<u32, scratch::Spent>) -> u32 {
    r.unwrap_or_else(|scratch::Spent| scratch_ids_spent())
}

/// A door was given the scratch handle `r` as a root.
#[cold]
#[inline(never)]
fn scratch_root(r: TmId) -> ! {
    panic!(
        "a term given to this call ({r:?}) is a SCRATCH handle. A door takes final terms only: copy \
         what you submit into the final tables while its scratch region is still there \
         (`ScratchRegion::seal`, then `add` the copies). (No region is open now: its guard has \
         ended, or was leaked and this call has dropped the region.) Nothing was checked or \
         installed. If this was a `prepare_…` call, it keeps the id that it took until \
         `abandon_prepared`; if it was a one-shot `add_…` call, it used up the id that its candidate \
         was to get"
    )
}

/// Final nodes and runs that are laid out with no turn, and written in one ([`Terms::write_draft`]). Until then their handles are
/// numbered from 3 × 2³⁰ up, and name something in the draft alone; another draft, or this one once it is empty, issues the same numbers. Each entry names final things of one arena and earlier
/// entries, tested as it is drafted; so what is written names older nodes only, and it is written whole or not at all.
#[derive(Default)]
pub struct Draft {
    of: Option<Arc<SharedTerms>>,
    nodes: Vec<Tm>,
    args: Vec<TmId>,
    fields: Vec<(Name, TmId)>,
}

/// The first number of a draft's handles: far above the scratch ids that a session has issued, unless it has spent two thirds of them.
const DRAFT: u32 = 3 << 30;

const DRAFTED: &str = "a draft serves one arena, outside tasks and scratch regions, and takes well-made nodes over final things and its own earlier entries";

impl Draft {
    fn handle(k: usize) -> u32 {
        u32::try_from(k + DRAFT as usize).unwrap_or_else(|_| arena_full())
    }

    pub fn clear(&mut self) {
        self.nodes.clear();
        self.args.clear();
        self.fields.clear();
        self.nodes.shrink_to(1 << 14);
        self.args.shrink_to(1 << 14);
        self.fields.shrink_to(1 << 14);
    }
}

/// Where a draft was written: its handles as final ones.
#[derive(Clone, Copy)]
pub struct Written([u32; 3]);

impl Written {
    #[inline(always)]
    fn at(self, table: usize, handle: u32) -> u32 {
        handle
            .checked_sub(DRAFT)
            .map_or(handle, |k| self.0[table] + k)
    }

    #[inline(always)]
    pub fn tm(self, t: TmId) -> TmId {
        TmId(self.at(0, t.0))
    }

    #[inline(always)]
    pub fn args(self, Args { start, len }: Args) -> Args {
        let start = self.at(1, start);
        Args { start, len }
    }

    #[inline(always)]
    pub fn fields(self, Fields { start, len }: Fields) -> Fields {
        let start = self.at(2, start);
        Fields { start, len }
    }
}

/// `node`, with each term, run of terms, run of fields and run of levels that it holds put through one of these.
// (inlined: returning a node through memory is slow here)
#[inline(always)]
pub fn with_its_parts(
    node: Tm,
    tm: &impl Fn(TmId) -> TmId,
    (mut a, mut fs, mut ls): (
        impl FnMut(Args) -> Args,
        impl FnMut(Fields) -> Fields,
        impl FnMut(LevelArgs) -> LevelArgs,
    ),
) -> Tm {
    match node {
        t @ (Tm::Var(_)
        | Tm::Meta(_)
        | Tm::IType
        | Tm::I0
        | Tm::I1
        | Tm::CofType
        | Tm::CofTop
        | Tm::CofBot
        | Tm::CofSym(_)
        | Tm::Prf
        | Tm::Type(_)
        | Tm::Lit(_)) => t,
        Tm::Def(d, r) => Tm::Def(d, ls(r)),
        Tm::DataTy(d, r) => Tm::DataTy(d, ls(r)),
        Tm::Elim(d, r) => Tm::Elim(d, ls(r)),
        Tm::PathCon(c, r) => Tm::PathCon(c, ls(r)),
        Tm::RecordTy(x, r) => Tm::RecordTy(x, ls(r)),
        Tm::RecTy(r) => Tm::RecTy(fs(r)),
        Tm::Rec(r) => Tm::Rec(fs(r)),
        Tm::Con(c, r) => Tm::Con(c, a(r)),
        Tm::ExtApp(r) => Tm::ExtApp(a(r)),
        Tm::Sys(r) => Tm::Sys(a(r)),
        Tm::TCoe(r) => Tm::TCoe(a(r)),
        Tm::Spec(r) => Tm::Spec(a(r)),
        Tm::HCom(r) => Tm::HCom(a(r)),
        Tm::VIn(r) => Tm::VIn(a(r)),
        Tm::VProj(r) => Tm::VProj(a(r)),
        Tm::Box(r) => Tm::Box(a(r)),
        Tm::Cap(r) => Tm::Cap(a(r)),
        Tm::Let(x, t, u, v) => Tm::Let(x, tm(t), tm(u), tm(v)),
        Tm::The(t, u) => Tm::The(tm(t), tm(u)),
        Tm::Pi(x, t, u) => Tm::Pi(x, tm(t), tm(u)),
        Tm::Lam(x, t) => Tm::Lam(x, tm(t)),
        Tm::App(t, u) => Tm::App(tm(t), tm(u)),
        Tm::Proj(t, f) => Tm::Proj(tm(t), f),
        Tm::CofEq(t, u) => Tm::CofEq(tm(t), tm(u)),
        Tm::CofAnd(t, u) => Tm::CofAnd(tm(t), tm(u)),
        Tm::CofOr(t, u) => Tm::CofOr(tm(t), tm(u)),
        Tm::LamP(t, u) => Tm::LamP(tm(t), tm(u)),
        Tm::PrfType(t) => Tm::PrfType(tm(t)),
        Tm::InS(t) => Tm::InS(tm(t)),
        Tm::Bind(x, t) => Tm::Bind(x, tm(t)),
        Tm::Ext(x, t) => Tm::Ext(x, tm(t)),
        Tm::ExtLam(x, t) => Tm::ExtLam(x, tm(t)),
        Tm::ILam(x, t) => Tm::ILam(x, tm(t)),
        Tm::CLam(x, t) => Tm::CLam(x, tm(t)),
        Tm::ExtBody(t, u) => Tm::ExtBody(tm(t), tm(u)),
        Tm::SubTy(t, u, v) => Tm::SubTy(tm(t), tm(u), tm(v)),
        Tm::OutS(t) => Tm::OutS(tm(t)),
        Tm::Coe(t, u, v, w) => Tm::Coe(tm(t), tm(u), tm(v), tm(w)),
        Tm::FCoe(t, u, v, w) => Tm::FCoe(tm(t), tm(u), tm(v), tm(w)),
        Tm::V(t, u, v, w) => Tm::V(tm(t), tm(u), tm(v), tm(w)),
    }
}

type Pen = Option<Box<Writers>>;

/// How often a hand reaches for the pen before it sleeps.
const TRIES: usize = 500;

/// [`Terms::one_turn`].
pub struct Turn<'t>(MutexGuard<'t, Pen>, &'t RefCell<Pen>);

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        *self.0 = self.1.take();
        // (an entry that an unwinding left in an index, unpublished, would be written again by the next turn)
        if let Some(w) = self.0.as_mut().filter(|_| std::thread::panicking()) {
            w.publish_below(w.nodes.used());
        }
    }
}

/// Entry `k` of a final table as the driver has written it; refused in words if there is none. (The
/// table's own bounds test, which follows, folds into this one.)
#[inline(always)]
fn written<T: Copy>(w: &Writer<T>, k: usize, what: &str) -> T {
    if k >= w.used() {
        no_such_final(what, k as u32, w.used())
    }
    w.get(k)
}

/// Entry `k` of a final table as a task's snapshot sees it; refused in words if it does not.
#[inline(always)]
fn seen<T: Copy>(r: &Reader<T>, k: usize, what: &str) -> T {
    if !r.covers(k + 1) {
        no_such_final(what, k as u32, r.len())
    }
    r.get(k)
}

/// A read or a use of entry `k` of the final table of `what`, of which this arena sees `len` entries.
/// (For a term, a level, a literal or a name the entry's number is the handle. A list's handle is
/// where it starts and how long it is, and `k` one of the entries it spans.)
#[cold]
#[inline(never)]
fn no_such_final(what: &str, k: u32, len: usize) -> ! {
    panic!(
        "a handle names entry {k} of the session's final table of {what}s, of which this arena sees \
         {len}: either no arena of this session has issued that handle, or this is a task's arena \
         and the handle was issued after it took its snapshot of the session's tables"
    )
}

/// A read or a use of the scratch handle `id`, which this arena's scratch does not hold.
#[cold]
#[inline(never)]
fn no_such_scratch(what: &str, id: u32) -> ! {
    panic!(
        "this {what} handle ({id}) is a SCRATCH handle that names nothing in this arena now: either \
         the scratch region it was made in has been dropped (no handle outlives its region: what is \
         to be kept is copied first), or it was made in another arena. An arena issues each \
         scratch handle once, so here it names nothing but the entry that it was made for"
    )
}

/// `i + by`, for a de Bruijn index, a cutoff, a depth, a count of binders or a cursor. No context
/// is 2³² deep, so a sum past `u32::MAX` is a caller's mistake. It is refused in every build:
/// wrapped, it would name another variable or place.
#[inline]
pub fn raised(i: u32, by: u32) -> u32 {
    i.checked_add(by).unwrap_or_else(|| past_the_last(i, by))
}

#[cold]
#[inline(never)]
fn past_the_last(i: u32, by: u32) -> ! {
    panic!(
        "{i} raised by {by} passes {}, the largest index, depth or place there is, so what was \
         given to this call is not what was meant. {NOTHING_DONE}",
        u32::MAX
    )
}

/// `depth − 1 − l`: the index of the variable at level `l` of a context of `depth` binders, and
/// likewise the level of the one at index `l`. Where the context has no such variable, or is too
/// deep for an index, the caller's numbers are refused in every build: the difference would wrap,
/// and name another variable.
#[inline]
pub fn ix_at(depth: usize, l: usize) -> u32 {
    let ix = depth.checked_sub(l).and_then(|d| d.checked_sub(1));
    ix.and_then(|ix| u32::try_from(ix).ok())
        .unwrap_or_else(|| no_such_place(depth, l))
}

#[cold]
#[inline(never)]
fn no_such_place(depth: usize, l: usize) -> ! {
    panic!(
        "a context of {depth} variable(s) has none at place {l} that a de Bruijn index can name, \
         so what was given to this call is not what was meant. {NOTHING_DONE}"
    )
}

/// How a refusal of a caller's index, depth or level ends.
const NOTHING_DONE: &str = "Nothing was checked or installed. What the call had built \
     stays in the arena as dead nodes, and the session can be used as before";

/// A walk over terms met the node `t` naming `c`, which is not older than `t`. The doors' walks
/// raise it, and so does the public [`Terms::for_each_reachable`].
#[cold]
#[inline(never)]
fn names_no_older_term(t: TmId, c: TmId) -> ! {
    panic!(
        "the term {t:?} names {c:?}, which is not an OLDER term (a node may only name terms issued \
         before it). If a `prepare_…` or `add_…` call raised this: nothing was checked or installed \
         (a `prepare_…` call keeps the id that it took until `abandon_prepared`; a one-shot `add_…` call \
         used up the id that its candidate was to get); if the item's block was already \
         closed it stays closed as dead nodes. `Terms::add` never builds such a node and the \
         kernel never cuts a run under a node it keeps, so this is a KERNEL BUG: please report it \
         with this message"
    )
}

/// `table` of the shared arena, which reserved room for `entries`, has none for what was being
/// added; or the scratch table of its kind holds as many ([`scratch_room`]). The limit reported beside it is the arena's NODE capacity: `--arena-nodes N`
/// ([`ArenaCapacity::with_nodes`]) sizes every table from N, so for the command line that is the
/// figure to raise. A caller that set [`ArenaCapacity`]'s fields itself raises the field.
#[cold]
#[inline(never)]
fn table_full(table: ArenaTable, entries: usize, cap: &ArenaCapacity) -> ! {
    arena_full_at(
        ArenaFull::Table {
            table,
            entries: entries as u64,
        },
        cap.nodes as u64,
    )
}

/// A scratch table comes to hold `want` entries only if the shared table of its kind reserved
/// `room` for as many. So `--arena-nodes` stops a caller that writes nodes or runs without end.
/// (What a task's arena mints by value, names, levels and literals, has no bound.)
#[inline]
fn scratch_room(want: usize, table: ArenaTable, room: usize, cap: &ArenaCapacity) {
    if want > room {
        table_full(table, room, cap)
    }
}

/// The index a push to `table` of the shared arena returned, as a `u32`. A refused push raises
/// the arena's refusal and does not return: [`table_full`] when the table has no room for what
/// was pushed, the commit refusal (limit 0) when the OS would not commit more of the reservation.
#[inline]
fn pushed(r: Result<usize, antt_appendvec::Full>, table: ArenaTable, cap: &ArenaCapacity) -> u32 {
    u32::try_from(place(r, table, cap)).unwrap_or_else(|_| arena_full())
}

fn place(r: Result<usize, antt_appendvec::Full>, table: ArenaTable, cap: &ArenaCapacity) -> usize {
    match r {
        Ok(i) => i,
        Err(antt_appendvec::Full::Capacity { cap: entries }) => table_full(table, entries, cap),
        Err(antt_appendvec::Full::Commit { .. }) => arena_full_at(ArenaFull::Commit, 0),
    }
}

/// The driver's scratch region, open ([`Terms::scratch`]). Dropping it drops the region whole.
#[must_use = "dropping the guard drops the region at once"]
#[derive(Debug)]
pub struct ScratchRegion<'a> {
    ts: &'a Terms,
}

impl ScratchRegion<'_> {
    /// From now until the guard ends, what is added is FINAL again, and the region can still be read.
    /// This is how a caller keeps part of what it built: it seals the region, adds copies of what it
    /// wants (children first: a final node names final things only), and lets the rest go with the
    /// guard. The copying is the caller's, through `get` and `add`, and comes before anything is
    /// submitted: a door checks what it is then given.
    pub fn seal(&self) {
        self.ts.region.set(Region::Sealed);
        // (what other hands have written since this one last closed a block is no part of its next)
        if matches!(self.ts.backing, Backing::Hand(..)) {
            self.ts.tail_base.set(self.ts.final_len() as u32);
        }
    }
}

impl Drop for ScratchRegion<'_> {
    fn drop(&mut self) {
        self.ts.close_region();
    }
}

/// (So that an arena that is dropped gives back the scratch ids it drew and did not issue, as one
/// that is reset does.)
impl Drop for Terms {
    fn drop(&mut self) {
        self.drop_scratch();
    }
}

/// A level as its payload arena holds it: `constant`, then `(parameter, offset)` pairs.
fn level_atoms(l: &Level) -> crate::inline_buf::InlineBuf<u64, 3> {
    let (n, ps) = l.summands();
    let mut out = crate::inline_buf::InlineBuf::new(0);
    out.push(n);
    for &(p, k) in ps {
        out.push(u64::from(p.0));
        out.push(k);
    }
    out
}

/// The level whose payload atoms are `atoms` (written by [`level_atoms`]: a normal form).
fn level_of_atoms(atoms: &[u64]) -> Level {
    let pairs = atoms[1..].as_chunks::<2>().0.iter();
    let summands = pairs.map(|&[a, k]| (crate::level::LevelParam(a as u32), k));
    Level::from_normal_summands(atoms[0], summands)
}

const INDEX_FULL: &str =
    "an index of the term arena filled before its table: a KERNEL BUG, please report it";

/// What `at` spans of a payload arena.
fn payload<T: Copy>(r: &Reader<T>, at: Span32) -> &[T] {
    r.slice(at.off as usize, (at.off + at.len) as usize)
}

fn hash_of<T: std::hash::Hash + ?Sized>(x: &T) -> u64 {
    use std::hash::BuildHasher;
    FixedState::default().hash_one(x)
}

impl Terms {
    /// A driver arena over a fresh shared arena of the SMALL capacity (the kernel's unit tests; a session sizes its arena through `Globals::with_limits`). The kernel's fixed
    /// names are pre-interned.
    ///
    /// # Panics
    /// If the reservation is refused (see [`SharedTerms::reserve`]).
    pub fn new() -> Terms {
        Terms::with_capacity(ArenaCapacity::SMALL).unwrap_or_else(|e| panic!("Terms::new: {e}"))
    }

    /// A driver arena over a fresh shared arena of the given capacity, fixed names interned.
    pub fn with_capacity(cap: ArenaCapacity) -> Result<Terms, antt_appendvec::ReserveError> {
        let ts = Terms::driver(SharedTerms::reserve(cap)?);
        for s in FIXED_NAMES {
            ts.name(s);
        }
        ts.settle();
        Ok(ts)
    }

    /// THE driver arena of a session: it holds the arena's one set of writers (which
    /// [`SharedTerms::reserve`] returned) and builds in place.
    pub(crate) fn driver(writers: Writers) -> Terms {
        let shared = Arc::clone(writers.shared());
        let shared = &shared;
        let readers = Readers::of(shared, false);
        let tail = u32::try_from(writers.nodes.used()).expect("fits u32");
        Terms {
            shared: Arc::clone(shared),
            readers,
            scratch: Scratch::default(),
            ids: Arc::clone(&shared.scratch_ids),
            region: std::cell::Cell::new(Region::Closed),
            tail_base: std::cell::Cell::new(tail),
            backing: Backing::Driver(RefCell::new(writers)),
            level_runs: Default::default(),
            by_this_hand: Default::default(),
        }
    }

    /// An empty scratch arena over the shared arena AS PUBLISHED NOW: reads see that snapshot,
    /// then the scratch; writes go to the scratch, under scratch ids, which no other arena over
    /// these tables but a hand's issues, now or later (`syntax/scratch.rs`). What a pool task builds in
    /// ([`crate::globals::Worker`]). It closes no blocks.
    /// Its tables of nodes and runs are bounded as a region's are ([`Terms::scratch`]).
    pub fn over(shared: &Arc<SharedTerms>) -> Terms {
        Terms {
            shared: Arc::clone(shared),
            readers: Readers::of(shared, false),
            scratch: Scratch::default(),
            ids: Arc::clone(&shared.scratch_ids),
            region: std::cell::Cell::new(Region::Open),
            tail_base: std::cell::Cell::new(SCRATCH),
            backing: Backing::Task,
            level_runs: Default::default(),
            by_this_hand: Default::default(),
        }
    }

    /// The session's shared arena (to open tasks over it, or to hand to another session's
    /// reader).
    pub fn shared(&self) -> &Arc<SharedTerms> {
        &self.shared
    }

    /// While the turn lives, no other hand adds to the final tables, so its holder must wait for no other hand. `None` if there are no hands, or it is this one's turn already.
    pub fn one_turn(&self) -> Option<Turn<'_>> {
        match &self.backing {
            Backing::Hand(rack, pen) if pen.borrow().is_none() => {
                // (most turns are over long before a thread that went to sleep is awake again)
                let soon = (0..TRIES).find_map(|_| {
                    let free = match rack.try_lock() {
                        Err(std::sync::TryLockError::Poisoned(it)) => Some(it.into_inner()),
                        it => it.ok(),
                    };
                    free.or_else(|| {
                        (0..4).find_map(|_| {
                            std::hint::spin_loop();
                            None
                        })
                    })
                });
                let mut rack =
                    soon.unwrap_or_else(|| rack.lock().unwrap_or_else(PoisonError::into_inner));
                pen.replace(rack.take());
                Some(Turn(rack, pen))
            }
            _ => None,
        }
    }

    /// A second arena that adds final terms to the same tables. From here on this one and it take turns. It counts its scratch ids by itself, as another session's arena does.
    pub(crate) fn hand(&mut self) -> Terms {
        let end = self.close_block(&[]).end;
        self.settle();
        (self.by_this_hand).set([self.nodes_written(), self.run_entries()]);
        let writers = match std::mem::replace(&mut self.backing, Backing::Task) {
            Backing::Driver(w) => Arc::new(Mutex::new(Some(Box::new(w.into_inner())))),
            Backing::Hand(w, _) => w,
            Backing::Task => panic!("Terms::hand: of a task's arena"),
        };
        self.backing = Backing::Hand(Arc::clone(&writers), None.into());
        self.readers = Readers::of(&self.shared, true);
        let mut other = Terms::over(&self.shared);
        other.readers = Readers::of(&self.shared, true);
        other.backing = Backing::Hand(writers, None.into());
        other.region.set(Region::Closed);
        other.ids = Arc::default();
        other.tail_base.set(end);
        other
    }

    /// Whether this is a task's scratch arena (not the driver's).
    pub fn is_scratch(&self) -> bool {
        matches!(self.backing, Backing::Task)
    }

    /// Whether the nodes and runs added now go to this arena's scratch: always in a task's arena;
    /// in the driver's, while its region is open.
    #[inline(always)]
    fn adds_to_scratch(&self) -> bool {
        self.region.get() == Region::Open
    }

    /// The driver's writers, for a write or a read of its own tail.
    ///
    /// # Panics
    /// On a scratch arena.
    #[inline(always)]
    fn write<R>(&self, add: impl FnOnce(&mut Writers) -> R) -> R {
        match &self.backing {
            Backing::Driver(w) => add(&mut w.borrow_mut()),
            Backing::Hand(_, pen) => self.write_in_turn(pen, add),
            Backing::Task => panic!("Terms: a driver operation on a task's arena"),
        }
    }

    #[inline(never)]
    fn write_in_turn<R>(&self, pen: &RefCell<Pen>, add: impl FnOnce(&mut Writers) -> R) -> R {
        let _turn = self.one_turn();
        let mut pen = pen.borrow_mut();
        let w = pen.as_mut().expect("this hand's turn");
        let runs = |w: &Writers| w.args.used() + w.fields.used() + w.level_args.used();
        let (had, own) = ([w.nodes.used(), runs(w)], self.by_this_hand.get());
        let (added, all) = (add(w), w.nodes.used());
        (self.by_this_hand).set([own[0] + all - had[0], own[1] + runs(w) - had[1]]);
        w.publish_below(all);
        added
    }

    /// The driver's writers for a READ (`None` on a scratch arena or a hand, whose reads of shared
    /// entries go through its readers).
    fn held(&self) -> Option<std::cell::Ref<'_, Writers>> {
        match &self.backing {
            Backing::Driver(w) => Some(w.borrow()),
            _ => None,
        }
    }

    /// PUBLISH what the driver has settled: every interned entry and run it wrote, and the nodes
    /// below the open segment (an item admitted, or a load's prepared items at
    /// `Globals::begin_checking` — `docs/parallelism.md`, "The session arena"). Readers that take
    /// or refresh a snapshot afterward see it. A no-op on a scratch arena or a hand.
    pub fn settle(&self) {
        if let Backing::Driver(w) = &self.backing {
            let published = self.tail_base.get();
            w.borrow_mut().publish_below(published as usize);
        }
    }

    /// Empty this TASK arena's scratch and re-take its snapshot of the shared arena: afterward
    /// it is the arena [`Terms::over`] would build now (the scratch vectors keep their capacity up
    /// to a bound, the readers their handles — no reference count is written). A worker thread of a
    /// two-phase load checks item after item in ONE such arena (`Checking::worker`;
    /// `docs/parallelism.md`, stage two). Every scratch id this arena issued before the reset names
    /// nothing afterward, here or in any other task's arena.
    pub(crate) fn reset(&mut self) {
        assert!(
            self.is_scratch(),
            "Terms::reset on the driver arena (it would discard published blocks, not scratch)"
        );
        self.readers.refresh();
        self.drop_scratch();
    }

    /// Drop everything in this arena's scratch. Its ids are never issued again.
    fn drop_scratch(&self) {
        // exhaustive, so that a table added to `Scratch` cannot be forgotten here
        let Scratch {
            nodes,
            levels,
            level_ids,
            lits,
            lit_ids,
            names,
            name_ids,
            fields,
            level_args,
            args,
        } = &self.scratch;
        let ids = &self.ids;
        nodes.clear(&ids.nodes);
        levels.clear(&ids.levels);
        level_ids.borrow_mut().clear();
        lits.clear(&ids.lits);
        lit_ids.borrow_mut().clear();
        names.clear(&ids.names);
        name_ids.borrow_mut().clear();
        fields.clear(&ids.fields);
        level_args.clear(&ids.level_args);
        args.clear(&ids.args);
    }

    /// Open the DRIVER's scratch region: until the guard is dropped, the nodes and runs this arena
    /// adds go into the region, under scratch handles. Dropping the guard drops the region WHOLE; a
    /// handle made in it names nothing from then on in this arena, and every use of one here is
    /// refused in words. To keep part of it, [`ScratchRegion::seal`] the region and add copies. Names,
    /// levels and literals are interned by value in the final tables as always.
    ///
    /// This is how a caller gives memory back: build what may be dropped in a region. What is
    /// added with no region open is final, and no public call takes it back. Each of the region's
    /// four tables holds as many entries as the final table of its kind has room for; past that, the
    /// arena's refusal ([`ArenaFull::Table`]).
    ///
    /// # Panics
    /// On a task's arena (all it adds is scratch already), or if the region is open or sealed.
    pub fn scratch(&self) -> ScratchRegion<'_> {
        assert!(
            !self.is_scratch() && self.region.get() == Region::Closed,
            "Terms::scratch: {}",
            if self.is_scratch() {
                "this is a task's arena, where everything added is scratch already"
            } else {
                "this arena's scratch region is open already, and there is one: drop the first \
                 guard before opening it again (if that guard was leaked, any call that takes the \
                 `Globals` exclusively drops the region)"
            }
        );
        self.region.set(Region::Open);
        ScratchRegion { ts: self }
    }

    /// [`Terms::scratch`], unless a caller further out has the region.
    pub fn scratch_unless_open(&self) -> Option<ScratchRegion<'_>> {
        (!self.is_scratch() && self.region.get() == Region::Closed).then(|| self.scratch())
    }

    /// What ends a [`ScratchRegion`]: the region dropped whole, and closed.
    pub(crate) fn close_region(&self) {
        self.drop_scratch();
        self.region.set(Region::Closed);
    }

    /// Whether nothing has been interned in this arena's scratch.
    #[cfg(test)]
    pub(crate) fn scratch_is_empty(&self) -> bool {
        let s = &self.scratch;
        // (`level_ids` is not asked: it also remembers SHARED levels the task only looked up, and
        // everything it minted is in `levels`)
        s.nodes.is_empty()
            && s.levels.is_empty()
            && s.lits.is_empty()
            && s.lit_ids.borrow().is_empty()
            && s.names.is_empty()
            && s.name_ids.borrow().is_empty()
            && s.fields.is_empty()
            && s.level_args.is_empty()
            && s.args.is_empty()
    }

    /// Where the numbering of what is added NOW stands: with no scratch in use, the number of final
    /// nodes; otherwise the next scratch id. Of the handles of that kind, every one this arena has
    /// issued or can see is below it, and every one it issues until the kind changes (a region is
    /// opened, sealed or dropped) is at or above it. It is a place in a numbering, not a count: to count
    /// what was added, take the difference of two [`Terms::nodes_written`]; to index a table by what
    /// was added, [`Terms::written_index`].
    ///
    /// # Panics
    /// With the arena's resource-limit payload if the session's scratch ids are spent (an arena that
    /// has drawn none yet draws its first to answer).
    #[inline]
    pub fn len(&self) -> usize {
        if self.adds_to_scratch() {
            issued((self.scratch.nodes).next_id(&self.ids.nodes)) as usize
        } else {
            self.final_len()
        }
    }

    /// How many nodes lie in the table that what is added NOW goes to; a hand leaves out the other hands'. For the difference of two
    /// readings with nothing opened, sealed or dropped between them, which is the number of nodes this
    /// arena added meanwhile, whatever other arenas over the session did. (A difference of
    /// [`Terms::len`] is not: a scratch numbering jumps over the ids that other arenas drew. What is
    /// charged as steps must be the same on every schedule.)
    pub fn nodes_written(&self) -> usize {
        if self.adds_to_scratch() {
            self.scratch.nodes.len()
        } else if let Backing::Hand(..) = self.backing {
            self.by_this_hand.get()[0]
        } else {
            self.final_len()
        }
    }

    /// The scratch term `t` as a DENSE index: it was the `k`-th node added to this arena's scratch since
    /// that was last empty, counting from 0. `None` for a final handle, and for a scratch handle this
    /// arena does not hold now. (For a table with an entry per node written. The handles' own numbers
    /// have gaps wherever another arena drew between two of this one's extents.)
    pub fn written_index(&self, t: TmId) -> Option<usize> {
        self.scratch.nodes.row(t.0)
    }

    /// Number of entries in the three run tables that what is added now goes to: constructors'
    /// arguments and cubical operations' operands, records' fields, level arguments. (For the
    /// difference of two readings with nothing opened or dropped between them, as [`Terms::nodes_written`].)
    pub(crate) fn run_entries(&self) -> usize {
        if self.adds_to_scratch() {
            let s = &self.scratch;
            s.args.len() + s.fields.len() + s.level_args.len()
        } else if let Backing::Hand(..) = self.backing {
            self.by_this_hand.get()[1]
        } else {
            self.args_len() + self.fields_len() + self.level_args_len()
        }
    }

    /// How many FINAL nodes, field entries, level-argument entries and argument entries this arena
    /// sees (to tell whether something was left behind in the session's tables).
    pub fn final_lengths(&self) -> [usize; 4] {
        [
            self.final_len(),
            self.fields_len(),
            self.level_args_len(),
            self.args_len(),
        ]
    }

    /// How many FINAL nodes this arena sees: the driver everything it has written, a task its snapshot.
    #[inline]
    fn final_len(&self) -> usize {
        match &self.backing {
            Backing::Driver(w) => w.borrow().nodes.used(),
            _ => self.readers.nodes.now(),
        }
    }

    /// The handle of the `k`-th final node.
    #[cfg(test)]
    pub(crate) fn nth(&self, k: u32) -> TmId {
        assert!((k as usize) < self.final_len());
        TmId(k)
    }

    /// How many FINAL levels, literals, names, and entries of the three run tables this arena sees.
    fn levels_len(&self) -> usize {
        match &self.backing {
            Backing::Driver(w) => w.borrow().levels.used(),
            _ => self.readers.levels.now(),
        }
    }

    pub(crate) fn lits_len(&self) -> usize {
        match &self.backing {
            Backing::Driver(w) => w.borrow().lits.used(),
            _ => self.readers.lits.now(),
        }
    }

    fn names_len(&self) -> usize {
        match &self.backing {
            Backing::Driver(w) => w.borrow().names.used(),
            _ => self.readers.names.now(),
        }
    }

    fn fields_len(&self) -> usize {
        match &self.backing {
            Backing::Driver(w) => w.borrow().fields.used(),
            _ => self.readers.fields.now(),
        }
    }

    fn level_args_len(&self) -> usize {
        match &self.backing {
            Backing::Driver(w) => w.borrow().level_args.used(),
            _ => self.readers.level_args.now(),
        }
    }

    fn args_len(&self) -> usize {
        match &self.backing {
            Backing::Driver(w) => w.borrow().args.used(),
            _ => self.readers.args.now(),
        }
    }

    /// The node behind a handle.
    ///
    /// # Panics
    /// In words, if the handle names nothing here: a final handle this arena cannot see (past what
    /// the driver has written, or past a task's snapshot), or a scratch handle that is not of this
    /// arena's scratch as it stands (its region was dropped, or it is another arena's).
    // (every read is inlined: a node is 20 bytes, which a call returns through a slot on its caller's
    // stack. With no read a call the compiler can load just the fields the caller uses)
    #[inline(always)]
    pub fn get(&self, id: TmId) -> Tm {
        if id.0 < SCRATCH {
            let k = id.0 as usize;
            match &self.backing {
                Backing::Driver(w) => written(&w.borrow().nodes, k, "term"),
                _ => seen(&self.readers.nodes, k, "term"),
            }
        } else {
            match self.scratch.nodes.get(id.0) {
                Some(t) => t,
                None => no_such_scratch("term", id.0),
            }
        }
    }

    /// Whether a run or a node made now may name `t`, in an arena that sees `finals` final nodes: a
    /// scratch one whatever this arena holds, a final one final nodes only.
    #[inline]
    fn run_entry_ok(&self, t: TmId, scratch: bool, finals: u32) -> bool {
        t.0 < finals || (scratch && t.0 >= SCRATCH && self.scratch.nodes.row(t.0).is_some())
    }

    /// Appends a node and returns its handle.
    ///
    /// # Panics
    /// If the node mentions a `TmId`, `LevelId`, `LitId`, `Name`, `Fields`, `Args` or `LevelArgs` this
    /// arena has not issued. What a run names was tested when the run was made. A node is therefore
    /// built naming only older nodes, and no cycle can be built. This is an API-misuse check on the
    /// caller (an elaborator or parser building terms bottom-up satisfies it automatically), not a
    /// typing rule.
    ///
    /// Sharing is visible to a cache's hashes (`antt_text::digest::hash_term` writes a node reached twice as
    /// a back-reference): a producer should make the node sharing within one item's term a
    /// function of that item's source alone — reusing a handle at two occurrences is fine when
    /// the source dictates it, not when it depends on what else was elaborated — or accept that
    /// the item's digest, and its dependents' cached verdicts, move when the sharing does.
    /// Handles read back from two installed items can share nodes too.
    pub fn add(&self, t: Tm) -> TmId {
        let scratch = self.adds_to_scratch();
        // (a final node names final things only. A scratch node names whatever this arena holds, all
        // of it issued before the node is)
        let finals = self.final_len() as u32;
        let tm_ok = |id: TmId| self.run_entry_ok(id, scratch, finals);
        let runs = (
            |it| self.args_ok(it, scratch),
            |it| self.fields_ok(it, scratch),
        );
        let ok = self.is_well_made(t, scratch, tm_ok, runs);
        assert!(
            ok,
            "Terms::add: {t:?} refers to a handle that names nothing in this arena{}, or its run has \
             not the length this form takes",
            if scratch {
                " (one it has not issued, another arena's, or one of a scratch region that has been dropped)"
            } else {
                ", or to a scratch handle, which a final node cannot name (copy what it names first)"
            }
        );
        if scratch {
            let (want, cap) = (self.scratch.nodes.len() + 1, &self.shared.cap);
            scratch_room(want, ArenaTable::Nodes, cap.nodes, cap);
            return TmId(issued(self.scratch.nodes.push(t, &self.ids.nodes)));
        }
        let at = pushed(
            self.write(|w| w.nodes.push(t)),
            ArenaTable::Nodes,
            &self.shared.cap,
        );
        assert!(
            at >= finals,
            "Terms::add: a KERNEL BUG, please report it with this message"
        );
        TmId(at)
    }

    /// Whether all its handles name something, and its run has the length that its form takes.
    #[inline(always)]
    fn is_well_made(
        &self,
        t: Tm,
        scratch: bool,
        tm_ok: impl Fn(TmId) -> bool,
        (args_ok, fields_ok): (impl Fn(Args) -> bool, impl Fn(Fields) -> bool),
    ) -> bool {
        match t {
            Tm::Var(_) | Tm::Meta(_) => true,
            Tm::Def(_, args) => self.level_args_ok(args, scratch),
            Tm::Let(x, a, t, u) => self.name_ok(x) && tm_ok(a) && tm_ok(t) && tm_ok(u),
            Tm::The(a, t) => tm_ok(a) && tm_ok(t),
            Tm::Type(l) => self.level_ok(l),
            Tm::Pi(x, a, b) => self.name_ok(x) && tm_ok(a) && tm_ok(b),
            Tm::Lam(x, b) => self.name_ok(x) && tm_ok(b),
            Tm::App(f, u) => tm_ok(f) && tm_ok(u),
            Tm::RecTy(fs) | Tm::Rec(fs) => fields_ok(fs),
            Tm::Proj(t, f) => tm_ok(t) && self.name_ok(f),
            Tm::DataTy(_, ls) | Tm::Elim(_, ls) | Tm::RecordTy(_, ls) | Tm::PathCon(_, ls) => {
                self.level_args_ok(ls, scratch)
            }
            Tm::Con(_, args) => args_ok(args),
            Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => true,
            Tm::CofSym(_) => true,
            Tm::Lit(l) => self.lit_ok(l),
            Tm::CofEq(a, b) | Tm::CofAnd(a, b) | Tm::CofOr(a, b) | Tm::LamP(a, b) => {
                tm_ok(a) && tm_ok(b)
            }
            Tm::PrfType(a) | Tm::InS(a) | Tm::OutS(a) => tm_ok(a),
            Tm::Bind(x, a) | Tm::Ext(x, a) | Tm::ExtLam(x, a) | Tm::ILam(x, a) | Tm::CLam(x, a) => {
                self.name_ok(x) && tm_ok(a)
            }
            Tm::ExtBody(a, b) => tm_ok(a) && tm_ok(b),
            Tm::SubTy(a, b, c) => tm_ok(a) && tm_ok(b) && tm_ok(c),
            Tm::Coe(a, b, c, d) | Tm::FCoe(a, b, c, d) => {
                tm_ok(a) && tm_ok(b) && tm_ok(c) && tm_ok(d)
            }
            // an extension application's run is e, then n ≥ 1 dimensions
            Tm::ExtApp(r) => args_ok(r) && r.len >= 2,
            // a tcoe's run is r, s, line, t, then the index tuple
            Tm::TCoe(r) => args_ok(r) && r.len >= 4,
            Tm::Spec(r) => args_ok(r) && r.len >= 1,
            // a system's run is (φ, t) pairs; an hcom's is r, s, A, cap then (φ, tube) pairs
            Tm::Sys(r) => args_ok(r) && r.len % 2 == 0,
            Tm::HCom(r) => args_ok(r) && r.len >= 4 && r.len % 2 == 0,
            // a box's run is r, s, A, a then (φ, bind, u) triples; a cap's r, s, A, t then
            // (φ, bind) pairs; a vin's is r, A, B, e, u, v; a vproj's r, A, B, e, t
            Tm::Box(r) => args_ok(r) && r.len >= 4 && (r.len - 4).is_multiple_of(3),
            Tm::VIn(r) => args_ok(r) && r.len == 6,
            Tm::VProj(r) => args_ok(r) && r.len == 5,
            Tm::Cap(r) => args_ok(r) && r.len >= 4 && r.len % 2 == 0,
            Tm::V(a, b, c, d) => tm_ok(a) && tm_ok(b) && tm_ok(c) && tm_ok(d),
        }
    }

    /// [`Terms::add`], into a draft.
    ///
    /// # Panics
    /// Where that would, on a scratch handle, and if the draft is another arena's or this is a task's arena. So do the next two.
    pub fn draft(&self, to: &mut Draft, t: Tm) -> TmId {
        let held = self.in_draft(to);
        let drafted = |start: u32, len: u32, of: usize| {
            (start.checked_sub(DRAFT)).is_some_and(|k| k as usize + len as usize <= of)
        };
        let runs = (
            |it: Args| match it.is_scratch() {
                true => drafted(it.start, it.len, to.args.len()),
                false => self.args_ok(it, false),
            },
            |it: Fields| match it.is_scratch() {
                true => drafted(it.start, it.len, to.fields.len()),
                false => self.fields_ok(it, false),
            },
        );
        assert!(self.is_well_made(t, false, held, runs), "{DRAFTED}");
        to.nodes.push(t);
        TmId(Draft::handle(to.nodes.len() - 1))
    }

    pub fn draft_args(&self, to: &mut Draft, ts: &[TmId]) -> Args {
        assert!(ts.iter().copied().all(self.in_draft(to)), "{DRAFTED}");
        let (start, len) = (Draft::handle(to.args.len()), ts.len() as u32);
        to.args.extend(ts);
        Args { start, len }
    }

    pub fn draft_fields(&self, to: &mut Draft, fs: &[(Name, TmId)]) -> Fields {
        let held = self.in_draft(to);
        assert!(
            fs.iter().all(|&(f, t)| self.name_ok(f) && held(t)),
            "{DRAFTED}"
        );
        let (start, len) = (Draft::handle(to.fields.len()), fs.len() as u32);
        to.fields.extend(fs);
        Fields { start, len }
    }

    fn in_draft(&self, it: &mut Draft) -> impl Fn(TmId) -> bool + use<'_> {
        assert!(self.owns(it), "{DRAFTED}");
        let end = Draft::handle(it.nodes.len());
        let is_final = |t: TmId| self.has(t.0 as usize + 1, |w| &w.nodes, |r| &r.nodes);
        move |t| (DRAFT..end).contains(&t.0) || is_final(t)
    }

    /// Whether this arena sees `n` entries of a final table. A hand looks at what others have published only if it must.
    #[inline(always)]
    fn has<T: Copy>(
        &self,
        n: usize,
        written: impl FnOnce(&Writers) -> &Writer<T>,
        read: impl FnOnce(&Readers) -> &Reader<T>,
    ) -> bool {
        match &self.backing {
            Backing::Driver(w) => n <= written(&w.borrow()).used(),
            _ => read(&self.readers).covers(n),
        }
    }

    fn owns(&self, it: &mut Draft) -> bool {
        let of = it.of.get_or_insert_with(|| Arc::clone(&self.shared));
        Arc::ptr_eq(of, &self.shared) && !self.is_scratch()
    }

    /// All of it becomes final, in one turn, and it is empty again.
    ///
    /// # Panics
    /// If the draft is another arena's, or a scratch region is open. A full arena unwinds with its limit, and takes nothing.
    pub fn write_draft(&self, it: &mut Draft) -> Written {
        assert!(!self.adds_to_scratch() && self.owns(it), "{DRAFTED}");
        self.write(|w| {
            let at = Written([w.nodes.used(), w.args.used(), w.fields.used()].map(|n| n as u32));
            it.args.iter_mut().for_each(|t| *t = at.tm(*t));
            it.fields.iter_mut().for_each(|f| f.1 = at.tm(f.1));
            let runs = (|r| at.args(r), |r| at.fields(r), |r| r);
            (it.nodes.iter_mut()).for_each(|t| *t = with_its_parts(*t, &|t| at.tm(t), runs));
            let written = [
                (w.args.extend_from_slice(&it.args), ArenaTable::Args),
                (w.fields.extend_from_slice(&it.fields), ArenaTable::Fields),
                (w.nodes.extend_from_slice(&it.nodes), ArenaTable::Nodes),
            ];
            it.clear();
            if written.iter().any(|it| it.0.is_err()) {
                w.nodes.truncate(at.0[0] as usize);
                w.args.truncate(at.0[1] as usize);
                w.fields.truncate(at.0[2] as usize);
            }
            (written.into_iter()).for_each(|(it, table)| _ = pushed(it, table, &self.shared.cap));
            at
        })
    }

    fn name_ok(&self, x: Name) -> bool {
        if x.0 < SCRATCH {
            self.has(x.0 as usize + 1, |w| &w.names, |r| &r.names)
        } else {
            self.scratch.names.row(x.0).is_some()
        }
    }

    fn level_ok(&self, l: LevelId) -> bool {
        if l.0 < SCRATCH {
            self.has(l.0 as usize + 1, |w| &w.levels, |r| &r.levels)
        } else {
            self.scratch.levels.row(l.0).is_some()
        }
    }

    fn lit_ok(&self, l: LitId) -> bool {
        if l.0 < SCRATCH {
            self.has(l.0 as usize + 1, |w| &w.lits, |r| &r.lits)
        } else {
            self.scratch.lits.row(l.0).is_some()
        }
    }

    /// Whether the run `ls` lies within a table this arena holds, for a node that goes to the scratch
    /// (`scratch`) or to the final tables, whose nodes name final runs only.
    fn level_args_ok(&self, ls: LevelArgs, scratch: bool) -> bool {
        if ls.start < SCRATCH {
            let end = ls.start as usize + ls.len();
            self.has(end, |w| &w.level_args, |r| &r.level_args)
        } else {
            scratch && self.scratch.level_args.holds_run(ls.start, ls.len)
        }
    }

    /// The same for an argument run. (What a run names was tested when the run was made, and is older
    /// than any node that comes to name the run: nothing is cut from under a run that stays.)
    fn args_ok(&self, a: Args, scratch: bool) -> bool {
        if a.start < SCRATCH {
            self.has(a.start as usize + a.len(), |w| &w.args, |r| &r.args)
        } else {
            scratch && self.scratch.args.holds_run(a.start, a.len)
        }
    }

    /// The same for a field run.
    fn fields_ok(&self, fs: Fields, scratch: bool) -> bool {
        if fs.start < SCRATCH {
            self.has(fs.start as usize + fs.len(), |w| &w.fields, |r| &r.fields)
        } else {
            scratch && self.scratch.fields.holds_run(fs.start, fs.len)
        }
    }

    // ------------------------------------------------------------------ shared payloads

    /// The atoms of the SHARED level `id`, as a task or a hand reads them. (The driver reads its value mirror.)
    fn shared_atoms(&self, id: LevelId) -> &[u64] {
        payload(
            &self.readers.level_atoms,
            self.readers.levels.get(id.0 as usize),
        )
    }

    /// The same of a shared literal: its extension and its bytes.
    fn shared_lit(&self, id: LitId) -> (crate::native::ExtIx, &[u8]) {
        let r = self.readers.lits.get(id.0 as usize);
        let bytes = (self.readers.lit_bytes).slice(r.off, r.off + r.len as usize);
        (r.ext, bytes)
    }

    /// The same of a shared name: its bytes.
    fn shared_bytes(&self, n: Name) -> &[u8] {
        payload(
            &self.readers.name_bytes,
            self.readers.names.get(n.0 as usize),
        )
    }

    /// The shared name `n` as a string: the driver's from its value mirror (a clone of the
    /// `Arc`), a task's built from the payload bytes.
    fn shared_name(&self, n: Name) -> Arc<str> {
        match self.held() {
            Some(w) => w.name_values[n.0 as usize].clone(),
            None => (std::str::from_utf8(self.shared_bytes(n)).expect("a published name is UTF-8"))
                .into(),
        }
    }

    /// Whether the shared name `n` spells `s` — compared in place, nothing built.
    fn shared_name_is(&self, n: Name, s: &str) -> bool {
        match self.held() {
            Some(w) => *w.name_values[n.0 as usize] == *s,
            None => self.shared_bytes(n) == s.as_bytes(),
        }
    }

    /// Whether the shared literal `id` is `l` — compared in place.
    fn shared_lit_is(&self, id: LitId, l: &Lit) -> bool {
        match self.held() {
            Some(w) => w.lit_values[id.0 as usize] == *l,
            None => self.shared_lit(id) == (l.ext, &*l.bytes),
        }
    }

    /// Interns a level expression (already in normal form — see [`Level`]); equal levels get
    /// equal `LevelId`s — a level the shared arena already holds (as this arena sees it) keeps
    /// its shared id.
    pub fn level(&self, l: Level) -> LevelId {
        // a level this arena has been asked for before: its own map answers (the driver's in its
        // writers, a task's in its scratch)
        let known = match &self.backing {
            Backing::Driver(w) => w.borrow().level_ids.get(&l).copied(),
            _ => self.scratch.level_ids.borrow().get(&l).copied(),
        };
        if let Some(id) = known {
            assert!(
                self.with_level(id, |held| *held == l),
                "Terms::level: this arena remembers {l:?} as {id:?}, which no longer denotes it: \
                 a bug in the term arena (a task's snapshot or scratch changed without \
                 Terms::reset, or the driver's tables lost a level)"
            );
            return id;
        }
        let h = hash_of(&l);
        let atoms = level_atoms(&l);
        // Here as in `lit` and `name` the index is asked among the ids that this arena SEES: one beyond those is another writer's, which this
        // arena could never have been handed (`docs/parallelism.md`, "interning"). The driver's map holds every level that its
        // tables do, so it has nothing to ask.
        let is_it = |id| self.shared_atoms(LevelId(id)) == &*atoms;
        if self.held().is_none()
            && let Some(id) = (self.shared.level_ix).find(h, self.levels_len() as u32, is_it)
        {
            self.scratch.level_ids.borrow_mut().insert(l, LevelId(id));
            return LevelId(id);
        }
        match &self.backing {
            Backing::Driver(_) | Backing::Hand(..) => self.write(|w| {
                // (another hand may have come first)
                if let Some(&id) = w.level_ids.get(&l) {
                    return id;
                }
                let off = pushed(
                    w.level_atoms.extend_from_slice(&atoms),
                    ArenaTable::LevelAtoms,
                    &self.shared.cap,
                );
                let id = pushed(
                    w.levels.push(Span32 {
                        off,
                        len: atoms.len() as u32,
                    }),
                    ArenaTable::Levels,
                    &self.shared.cap,
                );
                assert_eq!(w.level_values.len(), id as usize);
                w.level_values.push(l.clone());
                (w.level_ix.insert(h, id)).expect(INDEX_FULL);
                w.level_ids.insert(l, LevelId(id));
                LevelId(id)
            }),
            Backing::Task => {
                let ids = &self.ids.levels;
                let id = LevelId(issued(self.scratch.levels.push(l.clone(), ids)));
                self.scratch.level_ids.borrow_mut().insert(l, id);
                id
            }
        }
    }

    /// Read the level behind `id`. `f` must not intern into this arena (`level`, `name`, `add` …):
    /// the level is borrowed in place while it runs — the driver's from its value mirror (the
    /// writers borrowed), a task's own from its scratch; only a task's SHARED level is decoded
    /// from its atoms into a local first.
    #[inline]
    pub fn with_level<R>(&self, id: LevelId, f: impl FnOnce(&Level) -> R) -> R {
        if id.0 >= SCRATCH {
            return (self.scratch.levels.with(id.0, f))
                .unwrap_or_else(|| no_such_scratch("level", id.0));
        }
        match &self.backing {
            Backing::Driver(w) => {
                let w = w.borrow();
                match w.level_values.get(id.0 as usize) {
                    Some(l) => f(l),
                    None => no_such_final("level", id.0, w.level_values.len()),
                }
            }
            _ => {
                if !self.readers.levels.covers(id.0 as usize + 1) {
                    no_such_final("level", id.0, self.readers.levels.len())
                }
                f(&level_of_atoms(self.shared_atoms(id)))
            }
        }
    }

    /// The level behind `id`, copied out.
    pub fn get_level(&self, id: LevelId) -> Level {
        self.with_level(id, Level::clone)
    }

    /// Interns a literal (its bytes already canonical — the extension's encoder made them);
    /// equal literals get equal `LitId`s — one the shared arena already holds gets its shared id.
    /// Also says whether this call added it (a fact about this arena's history, which a shared
    /// arena makes other tasks' business).
    pub fn lit(&self, l: Lit) -> (LitId, bool) {
        let h = lit_hash(&l);
        let (is_it, in_turn) = (
            |id| self.shared_lit_is(LitId(id), &l),
            self.held().is_none(),
        );
        let find = || (self.shared.lit_ix).find(h, self.lits_len() as u32, is_it);
        if let Some(id) = find() {
            return (LitId(id), false);
        }
        match &self.backing {
            Backing::Driver(_) | Backing::Hand(..) => self.write(|w| {
                if let Some(id) = in_turn.then(find).flatten() {
                    return (LitId(id), false);
                }
                let len = u32::try_from(l.bytes.len()).unwrap_or_else(|_| arena_full());
                let off = place(
                    w.lit_bytes.extend_from_slice(&l.bytes),
                    ArenaTable::LiteralBytes,
                    &self.shared.cap,
                );
                let id = pushed(
                    w.lits.push(LitRef {
                        ext: l.ext,
                        len,
                        off,
                    }),
                    ArenaTable::Literals,
                    &self.shared.cap,
                );
                assert_eq!(w.lit_values.len(), id as usize);
                w.lit_values.push(l.clone());
                (w.lit_ix.insert(h, id)).expect(INDEX_FULL);
                (LitId(id), true)
            }),
            Backing::Task => {
                if let Some(&id) = self.scratch.lit_ids.borrow().get(&l) {
                    return (id, false);
                }
                let ids = &self.ids.lits;
                let id = LitId(issued(self.scratch.lits.push(l.clone(), ids)));
                self.scratch.lit_ids.borrow_mut().insert(l, id);
                (id, true)
            }
        }
    }

    /// Read the literal behind `id`. `f` must not intern into this arena (borrowed in place as
    /// [`Terms::with_level`] borrows a level).
    pub fn with_lit<R>(&self, id: LitId, f: impl FnOnce(&Lit) -> R) -> R {
        if id.0 >= SCRATCH {
            return (self.scratch.lits.with(id.0, f))
