// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tree of one declaration group, as the core reads it: names are resolved, operators are parsed, nothing is typed.
//! One [`Tree`] holds the whole group, its `where` blocks and `mutual` members included. Nodes stand in flat arrays and are read by handle:
//! `tree[id]` gives a node (Copy), `tree[list]` a slice. Pages: docs/elaborator/s2 to s6, and matches/.
//!
//! VARIABLES. Each binder that a text writes is a [`Var`], and a use is that `Var`. Its `slot` is the number of `Var`s in scope where it
//! is bound, so the written variables of a context are an array by slot: bind them in the order of their slots. What binds no `Var` (the
//! domain of `A → B`, `_` in a pattern, a binder that the core inserts) takes no slot.
//!
//! NODES. A term or a pattern is a part of one other at most, so a walk meets it once. Nothing is said by the order of their numbers.

use crate::bytes::{Bytes, Keyed, bytes_enum, bytes_struct};
use std::marker::PhantomData;
use std::num::NonZeroU32;
use std::ops::Index;

macro_rules! handles {
    ($($(#[$doc:meta])* $id:ident),* $(,)?) => {$(
        $(#[$doc])*
        #[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
        pub struct $id(NonZeroU32);
        impl $id {
            pub fn new(ix: usize) -> $id {
                $id(NonZeroU32::new(u32::try_from(ix + 1).expect("a handle")).expect("above zero"))
            }
            pub fn ix(self) -> usize {
                self.0.get() as usize - 1
            }
        }
        impl Bytes for $id {
            fn put(&self, w: &mut Vec<u8>) {
                self.0.get().put(w)
            }
            fn take(r: &mut &[u8]) -> Option<$id> {
                NonZeroU32::new(u32::take(r)?).map($id)
            }
        }
    )*};
}

handles! {
    /// a term
    TmId,
    /// a pattern
    PatId,
    /// a universe level as written
    LevelId,
    /// a cofibration as written
    CofId,
    /// a written binder (see the head of this file)
    Var,
    /// a declaration of this tree
    DeclId,
    /// a call of a tactic
    CallId,
    /// a string of this tree; whoever builds the tree gives equal strings one handle
    Name,
}

/// An item outside the group: the number of its row in the session's table, which the looks take.
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Item(pub u32);

/// Where a thing stands: bytes of the module's text, or a host's ticket. The core hands it back, and compares places only to choose what it
/// tells. A host may give many nodes one place.
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
pub struct Place {
    pub start: u32,
    pub end: u32,
}

/// A run of `T`s in the tree's array of them.
pub struct List<T> {
    start: u32,
    len: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> List<T> {
    pub const EMPTY: List<T> = List {
        start: 0,
        len: 0,
        of: PhantomData,
    };
    pub fn len(self) -> usize {
        self.len as usize
    }
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
    /// All but the first `n`.
    pub fn skip(self, n: usize) -> List<T> {
        assert!(n <= self.len());
        List {
            start: self.start + n as u32,
            len: self.len - n as u32,
            of: PhantomData,
        }
    }
    /// The first `n`.
    pub fn take(self, n: usize) -> List<T> {
        assert!(n <= self.len());
        List {
            start: self.start,
            len: n as u32,
            of: PhantomData,
        }
    }
}

impl<T> Copy for List<T> {}
impl<T> Clone for List<T> {
    fn clone(&self) -> List<T> {
        *self
    }
}
impl<T> Default for List<T> {
    fn default() -> List<T> {
        List::EMPTY
    }
}
impl<T> std::fmt::Debug for List<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "[{}+{}]", self.start, self.len)
    }
}
impl<T> Bytes for List<T> {
    fn put(&self, w: &mut Vec<u8>) {
        (self.start, self.len).put(w)
    }
    fn take(r: &mut &[u8]) -> Option<List<T>> {
        let (start, len) = Bytes::take(r)?;
        Some(List {
            start,
            len,
            of: PhantomData,
        })
    }
}

/// A name as written, with its place: a field, a label, a declaration's own name, a level parameter.
#[derive(Copy, Clone, Debug)]
pub struct Label {
    pub name: Name,
    pub at: Place,
}

/// Where a name comes from.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Origin {
    Written,
    /// `_`: a binder that nothing can use
    Blank,
    /// a host gave it: text can name it by its spelling
    Given,
    /// a host generated it: no text names it, and `name` is a hint
    Generated,
    /// antt named a `⦃x⦄` that a pattern passes over, so that a look-up finds it (s4 §4.11a): no text names it
    Inserted,
}

#[derive(Copy, Clone, Debug)]
pub struct VarInfo {
    pub name: Name,
    pub at: Place,
    pub slot: u32,
    pub origin: Origin,
    /// bound in `⦃ ⦄` or by `let instance`: a candidate for look-ups in its scope (s4 §4.11a)
    pub instance: bool,
}

#[derive(Copy, Clone, Debug)]
pub enum Tm {
    /// a bound variable: of terms, of the interval or of cofibrations
    Var(Var),
    /// A definition, data type, record, field's projection function, tactic or set. An item of a `module _` block around this place is
    /// meant at the block's own variables (s4 §4.12). The steps are what its `use` line passes.
    Global(Item, Passes),
    /// an item of a block around this place, written by its module's whole path: it takes the blocks' levels and parameters as arguments
    FromOutside(Item),
    /// a constructor's name: every constructor so named in scope; the expected type picks (s4 §4.5)
    Con(List<Item>),
    /// a member of the group that is not admitted yet: the function in its own clauses, an enclosing one, one of its `mutual` block, a
    /// data type in its constructors (s4 §4.9, §4.12; matches §11)
    Sibling(DeclId),
    /// an earlier constructor of a data type of the group, by its number among that type's constructors (s4 §4.9)
    OwnCon(DeclId, u32),
    /// a function of a `where` block around this place: it is lifted over the clause's variables and applied to them (s4 §4.12)
    Where(DeclId),
    /// `Y.no_confusion` and the like (s6-derived-definitions). `from_outside`: as [`Tm::FromOutside`]; the steps are the data type's
    Derived {
        sort: Item,
        which: Derived,
        from_outside: bool,
        passes: Passes,
    },
    /// `?`, `?name`, or the probe `{! e !}` (s4 §4.7)
    Hole {
        name: Option<Name>,
        contents: Option<TmId>,
    },
    /// `_`; a printed blank `?0` too, which may be applied and projected (s4 §4.7)
    Blank,
    /// text that the scope pass refused: to elaborate it is to refuse with that refusal, whose number among the group's this is (s4 §4.7)
    Refused(u32),

    /// A head with all its arguments, at least one; the head is no `App`. An operator with every place filled is one: its operands come
    /// first.
    App(TmId, List<Arg>),
    /// an operator with a place left open, `(x ∷◌)`: a λ over the open places, left to right (s2 §2.4, s4 §4.4)
    Section(TmId, List<Option<TmId>>),
    /// `e.f`, and the use of a field that an `open` line brought; the type of `e` says what `f` is (s4 §4.5)
    Proj(TmId, Label),
    /// `e.k`; the place is the label's
    ProjN(TmId, u32, Place),

    /// `λ` with all the binders written after it; a λ written again in the body is another node
    Lam(List<LamBinder>, TmId),
    /// A telescope as written, and its codomain. A domain may be `𝕀`, `𝔽` or `[φ]`.
    Pi(List<Binder>, TmId),
    /// `(ī : 𝕀) → A [ φ ↦ u | … ]`: the extension type
    Ext(List<Var>, TmId, List<Face>),
    /// `A [ φ ↦ u | … ]` elsewhere: the cubical subtype
    Sub(TmId, List<Face>),
    /// `(a : A) × B × …`: flat, two components or more; `(B × C)` in brackets stays nested
    Times(List<Binder>),
    /// `record { f : A; g as x : B f }`: a record type with no name; each field's variable is bound in the later types
    RecTy(List<Field>),
    /// The pattern is a variable, a tuple's or a record's (s4 §4.2); `let instance x` is told by the variable.
    Let {
        pat: PatId,
        ty: Option<TmId>,
        val: TmId,
        body: TmId,
    },
    /// `unfold ḡ in e` (s4 §4.15)
    Unfold(List<Named>, TmId),

    Tuple(List<TmId>),
    RecordLit(List<(Label, TmId)>),
    /// `record r { f = e; … }`; a label may be a path, `f.0.g`, with its numbers in plain decimal
    RecordUpdate(TmId, List<(Label, TmId)>),

    Type(LevelId),
    /// `𝕀`
    I,
    /// `𝔽`
    F,
    /// `[φ]` as a type
    Prf(CofId),
    /// `0` (false) or `1`: an end of the interval or the number, by what is expected
    End(bool),
    /// always a number: its decimal digits, with no leading zero
    Numeral(Name),
    /// a quoted text in its one spelling, quotes included
    Text(Name),

    /// `(φ)` where a term stands
    Cof(CofId),
    /// a system by itself: a partial element
    Sys(List<Face>),
    /// `coe r s (i. A) a`, `fcoe`, `tcoe`; `dim` is bound in `line`
    Coe {
        kind: Coercion,
        r: TmId,
        s: TmId,
        dim: Var,
        line: TmId,
        body: TmId,
    },
    Hcom {
        r: TmId,
        s: TmId,
        cap: TmId,
        tubes: List<Tube>,
    },
    /// `dim` is bound in `line`
    Com {
        r: TmId,
        s: TmId,
        dim: Var,
        line: TmId,
        cap: TmId,
        tubes: List<Tube>,
    },
    V([TmId; 4]),
    Vin([TmId; 3]),
    Vproj([TmId; 3]),
    InS(TmId),
    OutS(TmId),

    Call(CallId),
    /// `← e`: an entry of a tactic's list
    Back(TmId),
    /// a set's name in a tactic's list, with the members that stand in its place, each perhaps under [`Tm::Back`]
    Brought(TmId, List<TmId>),

    /// `elim e as m̄ [ c p̄ ↦ b | … ]`; with no subject it is a function (s4 §4.10)
    Elim {
        subject: Option<TmId>,
        motives: List<TmId>,
        cases: List<Case>,
    },
}

impl Tm {
    /// A name, an application or a projection.
    pub fn is_spine(&self) -> bool {
        use Tm::*;
        matches!(
            self,
            App(..) | Proj(..) | ProjN(..) | Var(_) | Global(..) | FromOutside(_)
        ) || matches!(
            self,
            Con(_) | OwnCon(..) | Sibling(_) | Where(_) | Derived { .. }
        )
    }
}

/// What `use` lines pass to an item for the parameters of its `module` line (s4 §4.12). Most names pass nothing.
#[derive(Copy, Clone, Debug, Default)]
pub struct Passes {
    /// one for each line on the way, the nearest first
    pub steps: List<Step>,
    /// as many steps or fewer that come to the same; the core computes by these
    pub fewest: List<Step>,
}

#[derive(Copy, Clone, Debug)]
pub enum Step {
    /// over the level parameters in scope; `None`: nothing was given for it
    Levels(List<Option<LevelId>>),
    /// levels and terms: the definition that lists them
    Terms(Item),
    /// what the module at hand is given
    Same,
    /// levels and terms: a variable, whose value applies this definition to them
    Let(TmId, Item),
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Derived {
    NoConfusion,
    NoConfusionFn,
    Diag,
    BelowTy,
    Below,
    RecBelow,
    /// `set_by_fields`
    IsSet,
    /// `discrete_by_fields`
    Discrete,
    /// `ap_c`, for this constructor
    Ap(Item),
    /// `tail_c_d`
    Tail(Item, u32),
}

#[derive(Copy, Clone, Debug)]
pub struct Arg {
    pub kind: ArgKind,
    /// the place of the application up to this argument
    pub upto: Place,
}

#[derive(Copy, Clone, Debug)]
pub enum ArgKind {
    Explicit(TmId),
    /// `{x = e}` or `⦃x = e⦄`
    Named(ArgLabel, TmId),
    /// `{ℓ, …}`
    Levels(List<LevelId>),
}

/// `{x …}` or `⦃x …⦄`: it is for the implicit binder of that name in those brackets (s4 §4.11)
#[derive(Copy, Clone, Debug)]
pub struct ArgLabel {
    pub label: Label,
    pub instance: bool,
}

/// an item with the place of its name
#[derive(Copy, Clone, Debug)]
pub struct Named {
    pub item: Item,
    pub at: Place,
}

/// s4 §4.2, §4.11
#[derive(Copy, Clone, Debug)]
pub enum Level {
    Num(u32),
    /// the k-th of the declaration's [`Decl::levels`]
    Param(u32),
    Plus(LevelId, u64),
    Max(LevelId, LevelId),
    /// `_`: left to inference
    Blank,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Dim {
    Zero,
    One,
    Var(Var),
}

/// s4 §4.8
#[derive(Copy, Clone, Debug)]
pub enum Cof {
    Eq(Dim, Dim),
    And(CofId, CofId),
    Or(CofId, CofId),
    /// `∀ i. φ`
    Forall(Var, CofId),
    Var(Var),
}

/// `φ ↦ u`; the place is the cofibration's
#[derive(Copy, Clone, Debug)]
pub struct Face {
    pub cof: CofId,
    pub at: Place,
    pub body: TmId,
}

/// `φ ↦ j. u`; `dim` is bound in `body`
#[derive(Copy, Clone, Debug)]
pub struct Tube {
    pub cof: CofId,
    pub at: Place,
    pub dim: Var,
    pub body: TmId,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Coercion {
    Coe,
    /// `fcoe`: between the indices of a data type
    Formal,
    /// `tcoe`: along the parameters of an indexed data type; the line is a family
    Total,
}

/// `(x y : A)`: one position for each variable, and `A` is in the scope of none of them. With no variable it is ONE position that nothing
/// names: the domain of `A → B`, a component of `×`, `[φ]` (s4 §4.3).
#[derive(Copy, Clone, Debug)]
pub struct Binder {
    pub kind: BinderKind,
    pub vars: List<Var>,
    pub ty: TmId,
}

impl Binder {
    /// How many positions of a telescope it is.
    pub fn positions(&self) -> usize {
        self.vars.len().max(1)
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum BinderKind {
    Explicit,
    Implicit,
    /// `⦃x : A⦄`
    Instance,
    /// `[φ]` as a domain: the type is a [`Tm::Prf`]
    Cof,
}

/// s4 §4.4
#[derive(Copy, Clone, Debug)]
pub enum LamBinder {
    /// `x` or `_`
    Var(Var),
    /// `{x}`, `{x = y}`, or either in `⦃ ⦄`
    Implicit(ArgLabel, Var),
    /// `(x y : A)`; `A` is in the scope of none of them
    Typed(List<Var>, TmId),
    /// a tuple's or a record's pattern of variables, `_` and such patterns, perhaps with its type
    Pattern(PatId, Option<TmId>),
}

/// A field of a record type: its label (a name or a numeral), the variable that stands for it in the later fields' types, its type.
#[derive(Copy, Clone, Debug)]
pub struct Field {
    pub label: Label,
    pub var: Var,
    pub ty: TmId,
}

/// s2 §2.3, matches §8. Variables are bound left to right as written.
#[derive(Copy, Clone, Debug)]
pub enum Pat {
    Var(Var),
    /// `_`
    Blank,
    /// `(x → h)`: a recursive field and its hypothesis
    Hyp(Var, Var),
    Tuple(List<PatId>),
    /// `record { x = p; y = q }`; `rest`: it ends in `..` and may leave fields out
    Record {
        parts: List<(Label, PatId)>,
        rest: bool,
    },
    Con(PatHead, List<ArgPat>),
}

#[derive(Copy, Clone, Debug)]
pub enum PatHead {
    /// every constructor of that name in scope
    Con(List<Item>),
    /// a constructor of a data type of the group
    Own(DeclId, u32),
    /// a definition marked `pattern`: the pattern is what its call computes to
    Def(Item),
}

#[derive(Copy, Clone, Debug)]
pub enum ArgPat {
    Explicit(PatId),
    /// `{x}`, `{x = p}`, or in `⦃ ⦄`
    Named(ArgLabel, PatId),
    /// No text writes it: if the pattern's constructor is `con`, the variable names its instance field number `field`, which the text
    /// passes over; else the variable is bound to nothing and unused. It stands where the field would be written, and is no argument (s4
    /// §4.11a).
    PassedOver {
        con: Item,
        field: u32,
        var: Var,
    },
}

/// `c p̄ ↦ b` (a [`Pat::Con`]), or `x ↦ b` and `_ ↦ b` for the constructors that are left
#[derive(Copy, Clone, Debug)]
pub struct Case {
    pub pat: PatId,
    pub body: TmId,
}

#[derive(Copy, Clone, Debug)]
pub struct Call {
    pub tactic: Item,
    /// which of the tactic's shapes the call was read by
    pub shape: u32,
    pub name_at: Place,
    /// one for each place of the shape that is no word; at a list's place a tuple is the list
    pub args: List<TmId>,
    /// which of the tactic's options, and its number
    pub options: List<(u32, u64)>,
    /// the set that the tactic names for itself
    pub own: Option<TmId>,
    /// how many variables are in scope
    pub slots: u32,
}

/// What is known of a term beside its form.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
pub struct Marks(pub u8);

impl Marks {
    /// its place shows other text: antt, a plug-in or a set made it
    pub const UNWRITTEN: u8 = 1;
    /// a member of a set ([`Tm::Brought`])
    pub const BROUGHT: u8 = 2;
    /// an application or a section that is written as an operator
    pub const OPERATOR: u8 = 4;
    /// a projection that is the use of an opened field
    pub const OPENED: u8 = 8;
    /// a `let` that lists the arguments for a module ([`Step::Let`])
    pub const ARGUMENTS: u8 = Marks::OPENED;
    /// text that antt read for a host
    pub const GUEST: u8 = 16;
    /// a blank that is written as antt prints one, `?0`: only such a blank may be applied or projected (s4 §4.7)
    pub const PRINTED: u8 = 32;
    /// a variable that a host gives as a dimension
    pub const DIMENSION: u8 = 64;
    /// a constructor that is written as from outside its blocks, as [`Tm::FromOutside`] is
    pub const WHOLE_PATH: u8 = 128;
    pub fn has(self, bit: u8) -> bool {
        self.0 & bit != 0
    }
}

#[derive(Copy, Clone, Debug)]
pub struct Decl {
    /// The declared name. Of a `mutual` block its first member's; of an `open` line the name that it defines, or else the first of its
    /// list.
    pub name: Label,
    pub origin: Origin,
    pub kind: DeclKind,
    /// not marked `pub`
    pub private: bool,
    /// The marks of a function's signature. A `mutual` block has them for all its members, but for `instance`.
    pub sealing: Sealing,
    /// the level parameters in scope: those of the blocks around first
    pub levels: List<Label>,
    /// `h ≥ ℓ`: the parameter's number and its bound, in rising order
    pub bounds: List<(u32, LevelId)>,
    /// how many variables are in scope where it begins: the blocks' parameters, and for a `where`-bound one the variables of the clauses
    /// around
    pub slots: u32,
}

/// s4 §4.14
