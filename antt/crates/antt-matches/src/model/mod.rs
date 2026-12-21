// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A small model of [`Sem`], with no kernel: so that every module of this crate can be tested alone.
//!
//! **What it has.** Typed terms over variables of Γ ([`Model::outer`]) and of Δ ([`Sem::fresh`]); data
//! types with parameters and indices from a table that is easy to add to ([`Model::declare_data`];
//! [`prelude`] has ℕ, Bool, ⊥, Vec, Fin, Le and Id); record types with η, the unit type ⊤ among them;
//! Π types with η, λ and neutral applications (`g a`); J and J', which compute at `refl`, and
//! eliminators, which compute at a constructor; universes,
//! and one pretype; metavariables that block. Conversion is type-directed, on normal forms. Values
//! can be put for OUTER variables ([`Model::instance`]), so that a test can hold a derivation at an
//! open text against one at an instance (Law 2). Stops are sticky (19.7); a limit is a count of
//! steps ([`Model::fuel`]). A term ([`Term`]) is a plain tree, which the model's own tests can print.
//!
//! The derived definitions (`no_confusion`, `ap_c`, `Below`, `rec_below`) compute by 9.6's equations
//! ([`Prim`]), so a test can ask of an emitted term that each clause holds by `refl`.
//!
//! **Dimensions** ([`cube`]): 𝕀 with 0, 1 and variables; faces, 𝔽 and `[φ]`; a context restricted to a face;
//! extension types, with their boundary met at a neutral too; path constructors, which compute to a
//! declared face's value where the face holds, and the eliminator at them (14.2). **No Kan operation:**
//! no `coe`, no `hcom`, no `V`; a declared face whose value is none of a constructor applied or a recursive
//! field is opaque, and of the kind Composite, at which section 14 only ever refuses. **Cubical subtypes**
//! `A [ φ ↦ u ]`, with what goes in and comes out, which the surface text does not write.
//!
//! **What it has not:** a type checker ([`Sem::debug_check`] is as provided). A stuck
//! `no_confusion` at one constructor on both sides has no type that the model knows, so what it is
//! applied to is compared with no η.
//!
//! **How a value is held.** A [`Val`] is a position in the model's arena of nodes, each in normal form.
//! A binder's variable has a number of its own, used once; a binder is only ever opened at a fresh
//! variable or at an argument, so substitution needs no renaming.

use std::cell::Cell;
use std::rc::Rc;

use crate::judge::Key;
use crate::sem::Bound;
use crate::sem::{
    Ask, Check, Client, ClosedBy, ConDecl, ConTele, Copied, Declared, Derived, Dom, ElimHead,
    ExtAt, FaceKind, FieldDecl, FieldSet, Hint, JForm, Leaf, Neutral, Open, Place, Question,
    Reading, Recursive, Rho, SegEntry, Segment, Sem, Silent, SortOf, Subject, Tele, TeleOf,
    TypeHead, Typed, Types, ValueHead, Waited,
};
use crate::state::{Label, Nodes};
use crate::stop::{Stop, Stopped};
use crate::text::{ClauseId, Form, FunctionId};
use crate::why::{Failed, Fault};

pub mod cube;
#[cfg(test)]
mod fixtures;
pub mod prelude;
pub mod print;
pub mod read;
#[cfg(test)]
mod tests;

pub use cube::Face;

/// The model's family of types: a marker.
pub struct M;

/// A value: a position in the arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Val(u32);
/// A variable, of any zone. (The order is that in which they were made.)
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct VarId(u32);
/// A declared data type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SortId(u32);
/// A declared constructor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConId(u32);
/// A declared record type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecId(u32);
/// A field of a declared record type, by its position.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldId {
    /// The record.
    pub rec: RecId,
    /// The position.
    pub index: usize,
}
/// The record of a [`FieldId`] of a record type that has no declaration (what `Below` computes to).
pub const NO_DECLARATION: RecId = RecId(u32::MAX);
/// A metavariable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MetaId(pub u32);
/// A span of text: a number that a test chooses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Span(pub u32);
/// A value under one binder.
#[derive(Clone, Copy, Debug)]
pub struct Clo {
    var: VarId,
    body: Val,
}
/// The model's one limit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Steps;

impl Types for M {
    type V = Val;
    type Cof = Face;
    type Sort = SortId;
    type Con = ConId;
    type Record = RecId;
    type Field = FieldId;
    type Meta = MetaId;
    type At = Span;
    type Clo = Clo;
    type Lv = u8;
    type Tm = Rc<Term>;
    type Var = VarId;
    type Limit = Steps;
    type Kernel = ();
}

/// A node of the arena: a normal form.
#[derive(Clone, Debug)]
enum Node {
    Var(VarId),
    /// A neutral application.
    App(Val, Val),
    Lam(VarId, Val),
    Pi {
        dom: Val,
        var: VarId,
        cod: Val,
    },
    Data(SortId, Vec<Val>, Vec<Val>),
    /// The parameters are not kept: a constructor's value is read at its type.
    Con(ConId, Vec<Val>),
    Record(RecId, Vec<Val>),
    Tuple(Vec<Val>),
    /// A neutral projection.
    Proj(Val, usize),
    Universe(u8),
    /// `Unit {ℓ}`: the record type with no field, at a level (9.5's padding; what `Below` computes to at
    /// a constructor with no recursive field, which must keep `Below`'s own universe: 3.3).
    Unit(u8),
    Pretype,
    /// 𝕀.
    Interval,
    /// 0 (`false`) or 1 (`true`).
    Dim(bool),
    /// 𝔽.
    Cofibrations,
    /// A cofibration as a value: what is put for a cofibration variable.
    Cof(Face),
    /// `[φ]`.
    Proofs(Face),
    /// `*`, the proof.
    Proof,
    /// `(ī : 𝕀) → A [ φₖ ↦ uₖ ]`: the family and each face with its value stand over the dimensions.
    Ext {
        dims: Vec<VarId>,
        family: Val,
        faces: Vec<(Face, Val)>,
    },
    /// `⟨ī⟩ t`.
    ExtLam(Vec<VarId>, Val),
    /// A neutral `e @ r̄`: no face of e's type holds at r̄.
    ExtApp(Val, Vec<Val>),
    /// A cubical subtype `A [ φₖ ↦ uₖ ]`: a pretype.
    Sub {
        ty: Val,
        faces: Vec<(Face, Val)>,
    },
    /// An element of a subtype, made of one of A. (The surface text writes neither this nor the next.)
    InS(Val),
    /// A neutral element of a subtype, taken as one of A: no face of its type holds.
    OutS(Val),
    Meta(MetaId),
    /// A J or a J' that is stuck on its equation.
    J {
        solved: JForm,
        ty: Val,
        a: Val,
        motive: Val,
        base: Val,
        b: Val,
        q: Val,
    },
    /// An eliminator that is stuck on its scrutinee.
    Elim(Rc<ElimNode>),
    /// A derived definition (9.6) with the arguments that it has so far: fewer than it takes, or all
    /// of them and stuck.
    Prim(Prim, SortId, Vec<Val>),
    /// A record type with no declaration: a × type, `(x : A) × B x`, of any number of fields, each
    /// with its binder and its type over the earlier binders. It is also what `Below` computes to
    /// (9.6), and 7.2's L. It has η, as every record type has.
    Sigma(Vec<(VarId, Val)>),
    /// What the model does not compute: a derived definition, a body that no test gave, by its print.
    Opaque(Rc<str>),
}

/// A derived definition of a data type (9.6), as the model computes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prim {
    /// `Y.no_confusion {κ} ps R s t e`; at `(c ā , c ā , refl)` it is `λ k. k refl̄ refl`. (The level
    /// is kept for the print alone; the model's data types have no level parameter.)
    NoConfusion(u8),
    /// `Y.ap_c ps ā b̄ q̄`; at `refl̄` it is `refl`.
    Ap(ConId),
    /// `Y.Below ps P ȳ y`; at `c z̄` it is the record type that lists, for each recursive field z in
    /// order, `P z` and `Y.Below ps P z`.
    Below(u8),
    /// `Y.rec_below ps P F ȳ y`, which is `F ȳ y (Y.below ps P F ȳ y)`.
    RecBelow(u8),
    /// `Y.below ps P F ȳ y`; at `c z̄` it is the record that lists, for each recursive field z in
    /// order, `Y.rec_below ps P F z` and `Y.below ps P F z`. No rule emits it.
    BelowValue(u8),
}

/// The parts of a stuck eliminator: `elim_X ps P m̄ ē x`.
#[derive(Clone, Debug)]
struct ElimNode {
    sort: SortId,
    ps: Vec<Val>,
    motive: Val,
    /// At a `mutual` signature: the motives of the other sorts that have one ([`ElimHead::siblings`]),
    /// in the signature's order. A sort that is neither X nor listed has `λ ȳ y'. Unit {level}`.
    siblings: Vec<(SortId, Val)>,
    /// κ: read for that padding alone.
    level: u8,
    /// The methods of X's and the listed sorts' constructors, in the signature's declared order.
    methods: Vec<Val>,
    indices: Vec<Val>,
    scrutinee: Val,
}

/// Where a variable comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Zone {
    /// Of Γ.
    Outer,
    /// Made by `fresh` or `copy`: of Δ, as far as the model knows.
    Ours,
    /// A binder's own, a declaration's generic variable, or a variable that a judgment made for
    /// itself.
    Bound,
}

struct VarInfo {
    name: String,
    ty: Val,
    zone: Zone,
}

struct DataDecl {
    name: String,
    level: u8,
    params: Vec<VarId>,
    indices: Vec<VarId>,
    cons: Vec<ConId>,
    below: Open,
    /// The sorts of its signature, itself among them.
    signature: Vec<SortId>,
}

struct ConInfo {
    name: String,
    sort: SortId,
    fields: Vec<VarId>,
    implicit: Vec<bool>,
    target: Vec<Val>,
    /// A path constructor's dimensions, bound after its fields; none at a point constructor.
    dims: Vec<VarId>,
    /// Its declared faces, each with its value, over the fields and the dimensions, and its kind (14.1).
    faces: Vec<(Face, Val, FaceKind<M>)>,
}

struct RecDecl {
    name: String,
    level: u8,
    params: Vec<VarId>,
    fields: Vec<VarId>,
}

/// What stopped the match first.
#[derive(Clone, Copy)]
enum Halt {
    Limit,
    Waits(MetaId),
    NoWitness(Typed<Val>, VarId, Client),
    /// Something outside the match refused: a body, or a call in one.
    Outside,
}

/// How a test gives a clause its body: from the leaf, a term.
pub type BodyOf = Rc<dyn Fn(&mut Model, &Leaf<M>) -> Ask<Rc<Term>>>;

/// The model.
pub struct Model {
    arena: Vec<Node>,
    vars: Vec<VarInfo>,
    /// The variables of zone `Ours` that are in scope, in the order in which they were made.
    alive: Vec<VarId>,
    data: Vec<DataDecl>,
    cons: Vec<ConInfo>,
    records: Vec<RecDecl>,
    /// The faces that have been made ([`cube`]).
    faces: Vec<cube::Disjuncts>,
    /// The faces that are assumed, as one substitution ([`Sem::assume`]); it ends with the scope.
    restricted: Vec<(VarId, Val)>,
    halted: Option<Halt>,
    /// How many steps of evaluation and conversion are left before the limit is met.
    pub fuel: u64,
    /// How often [`Sem::probe_stack`] was asked.
    pub probes: u32,
    /// Whether a hole is written in the declaration's text (16.6 (b)): then a face check that waits is
    /// forgotten and counted ([`Sem::a_face_check_waits`]).
    pub sketch: bool,
    /// The face checks that are owed so.
    pub owed_face_checks: u32,
    /// How often a term was stood for because a face check on which its type rests is owed
    /// ([`Sem::stands_for_what_is_owed`]). The model hands the term itself back: it has no metavariable to solve later.
    pub stood_for: u32,
    /// Whether [`Model::show`] writes each variable's number after its name: two variables of one name
    /// can then be told apart.
    pub numbered: bool,
    /// What [`Sem::seeking`] answers.
    pub second_run: bool,
    /// Whether [`Sem::seeking`] has answered `false`: the note without which there is no second run
    /// (19.4).
    pub unsought: Cell<bool>,
    /// The binders of the matches whose bodies are being read, outermost first.
    shelved: Vec<Vec<VarId>>,
    /// The word that stands at each span that [`Model::span`] made: a binder is named after it.
    words: Vec<String>,
    /// Why a body was refused outside the match, if one was ([`Stopped::refused_outside`]).
    pub said_outside: Option<String>,
    /// The refusal of a call in a body, if one was refused.
    pub refused_call: Option<Failed<M, ()>>,
    /// The clauses' bodies; a clause with none gets [`Term::Body`].
    pub bodies: Vec<(ClauseId, BodyOf)>,
    /// What [`Sem::states_clauses`] answers: whether each clause is stated (section 13).
    pub states: bool,
    /// The functions that are being defined, each as 13.6's opaque variable: a variable of Γ at the declared
    /// type, by the function's place in its block ([`Sem::the_function`]). A test that sets `states` fills it.
    pub opaque: Vec<(VarId, Val)>,
    /// Whether a body is being read by [`Sem::read_opaque`]: a call in it is then that variable applied.
    pub reading_opaque: bool,
    /// The questions that [`Sem::to_confirm`] was handed, in order: the clause; `Π Λ. Id …`, closed over all of Λ; how many
    /// binders Λ has; and which check asks.
    pub questions: Vec<(ClauseId, Rc<Term>, usize, Check)>,
    /// What [`Sem::tests_leaves`] answers: whether 20.7's test is made at each leaf.
    pub tests_leaves: bool,
    /// What [`Sem::silent`] was told, in order: the check, the clause, and the name of what was met (`TooLong` where Λ was).
    pub silent: Vec<(Check, ClauseId, String)>,
}

/// An emitted term: a plain tree.
#[derive(Debug)]
pub enum Term {
    /// A variable.
    Var(VarId),
    /// `λ x. t`.
    Lam(VarId, Rc<Term>),
    /// `(x : A) → B`.
    Pi(VarId, Rc<Term>, Rc<Term>),
    /// An application.
    App(Rc<Term>, Vec<Rc<Term>>),
    /// `elim_X ps P m̄ ē x`.
    Elim {
        /// X.
        sort: SortId,
        /// ps.
        ps: Vec<Rc<Term>>,
        /// P.
        motive: Rc<Term>,
        /// The other sorts' motives, at a `mutual` signature.
        siblings: Vec<(SortId, Rc<Term>)>,
        /// κ.
        level: u8,
        /// m̄.
        methods: Vec<Rc<Term>>,
        /// ē.
        indices: Vec<Rc<Term>>,
        /// x.
        scrutinee: Rc<Term>,
    },
    /// J or J', with its six arguments: T, a, the motive, the base, b, q.
    J(JForm, [Rc<Term>; 6]),
    /// `refl`.
    Refl,
    /// A data type applied: only a read-back makes one.
    Data(SortId, Vec<Rc<Term>>),
    /// A record type applied: only a read-back makes one.
    Record(RecId, Vec<Rc<Term>>),
    /// A constructor applied to its fields.
    Con(ConId, Vec<Rc<Term>>),
    /// `t.k`.
    Proj(Rc<Term>, usize),
    /// A record's value.
    Tuple(Vec<Rc<Term>>),
    /// `the A t`.
    Ascribe(Rc<Term>, Rc<Term>),
    /// `Type ℓ`.
    Universe(u8),
    /// `Unit {ℓ}`.
    Unit(u8),
    /// The pretype.
    Pretype,
    /// 𝕀.
    Interval,
    /// 0 or 1.
    Dim(bool),
    /// 𝔽.
    Cofibrations,
    /// A cofibration.
    Cof(Face),
    /// `[φ]`.
    Proofs(Face),
    /// `*`.
    Proof,
    /// `(ī : 𝕀) → A [ φₖ ↦ uₖ ]`.
    Ext(Vec<VarId>, Rc<Term>, Vec<(Face, Rc<Term>)>),
    /// `⟨ī⟩ t`.
    ExtLam(Vec<VarId>, Rc<Term>),
    /// `e @ r̄`.
    ExtApp(Rc<Term>, Vec<Rc<Term>>),
    /// `A [ φₖ ↦ uₖ ]`.
    Sub(Rc<Term>, Vec<(Face, Rc<Term>)>),
    /// Into a subtype.
    InS(Rc<Term>),
    /// Out of one.
    OutS(Rc<Term>),
    /// A metavariable.
    Meta(MetaId),
    /// A derived definition (9.6).
    Derived(SortId, Prim),
    /// A record type with no declaration: only a read-back makes one.
    Sigma(Vec<(VarId, Rc<Term>)>),
    /// Something by its name alone: what was opaque.
    Named(Rc<str>),
    /// The body of a clause that the test gave no body.
    Body(ClauseId),
}

// ---------------------------------------------------------------------------------------------
// Building: variables, declarations, values
// ---------------------------------------------------------------------------------------------

impl Model {
    /// An empty model: no declaration, no variable. [`prelude::Prelude::new`] gives one with a table.
    pub fn new() -> Model {
        Model {
            arena: Vec::new(),
            vars: Vec::new(),
            alive: Vec::new(),
            data: Vec::new(),
            cons: Vec::new(),
            records: Vec::new(),
            faces: Vec::new(),
            restricted: Vec::new(),
            halted: None,
            // (a stated clause costs steps of its own: see `states` below)
            fuel: match std::env::var_os("ANTT_MODEL_STATES") {
                Some(_) => 50_000_000,
                None => 1_000_000,
            },
            probes: 0,
            sketch: false,
            owed_face_checks: 0,
            stood_for: 0,
            numbered: false,
            second_run: false,
            unsought: Cell::new(false),
            shelved: Vec::new(),
            words: Vec::new(),
            said_outside: None,
            refused_call: None,
            bodies: Vec::new(),
            // (`ANTT_MODEL_STATES=1 cargo test` runs every test of the crate with each clause stated.)
            states: std::env::var_os("ANTT_MODEL_STATES").is_some(),
            opaque: Vec::new(),
            reading_opaque: false,
            questions: Vec::new(),
            tests_leaves: std::env::var_os("ANTT_MODEL_STATES").is_some(),
            silent: Vec::new(),
        }
    }

    fn node(&self, v: Val) -> &Node {
        &self.arena[v.0 as usize]
    }

    fn put(&mut self, node: Node) -> Val {
        self.arena.push(node);
        Val((self.arena.len() - 1) as u32)
    }

    fn new_var(&mut self, name: &str, ty: Val, zone: Zone) -> VarId {
        self.vars.push(VarInfo {
            name: name.to_owned(),
            ty,
            zone,
        });
        VarId((self.vars.len() - 1) as u32)
    }

    /// The variables that a term names which are the crate's own binders, and which no λ, Π or × ABOVE the
    /// occurrence binds, each once, in the order in which they are met; an ascription's type is looked
    /// into too. **An emitted definition has none:** the model evaluates a term that names a binder
    /// whose scope has ended without a murmur, and the real judge refuses it ("names the variable at
    /// level 3, which nothing above it binds").
    pub fn unbound(&self, t: &Term) -> Vec<VarId> {
        fn all(m: &Model, ts: &[Rc<Term>], bound: &mut Vec<VarId>, out: &mut Vec<VarId>) {
            for t in ts {
                go(m, t, bound, out);
            }
        }
        fn names(m: &Model, face: Face, bound: &mut Vec<VarId>, out: &mut Vec<VarId>) {
            for x in m.face_names(face) {
                go(m, &Term::Var(x), bound, out);
            }
        }
        fn go(m: &Model, t: &Term, bound: &mut Vec<VarId>, out: &mut Vec<VarId>) {
            match t {
                Term::Var(x) => {
                    let ours = m.vars[x.0 as usize].zone == Zone::Ours;
                    if ours && !bound.contains(x) && !out.contains(x) {
                        out.push(*x);
                    }
                }
                Term::Lam(x, body) => {
                    bound.push(*x);
                    go(m, body, bound, out);
                    bound.pop();
                }
                Term::Pi(x, dom, cod) => {
                    go(m, dom, bound, out);
                    bound.push(*x);
                    go(m, cod, bound, out);
                    bound.pop();
                }
                Term::Sigma(fields) => {
                    for (x, ty) in fields {
                        go(m, ty, bound, out);
                        bound.push(*x);
                    }
                    bound.truncate(bound.len() - fields.len());
                }
                Term::App(f, args) => {
                    go(m, f, bound, out);
                    all(m, args, bound, out);
                }
                Term::Elim {
                    ps,
                    motive,
                    siblings,
                    methods,
                    indices,
                    scrutinee,
                    ..
                } => {
                    all(m, ps, bound, out);
                    go(m, motive, bound, out);
                    for (_, p) in siblings {
                        go(m, p, bound, out);
                    }
                    all(m, methods, bound, out);
                    all(m, indices, bound, out);
                    go(m, scrutinee, bound, out);
                }
                Term::J(_, parts) => all(m, parts, bound, out),
                Term::Data(_, ts) | Term::Record(_, ts) | Term::Con(_, ts) | Term::Tuple(ts) => {
                    all(m, ts, bound, out);
                }
                Term::Proj(p, _) => go(m, p, bound, out),
                Term::Ascribe(ty, t) => {
                    go(m, ty, bound, out);
                    go(m, t, bound, out);
                }
                Term::Cof(face) | Term::Proofs(face) => names(m, *face, bound, out),
                Term::Ext(dims, family, faces) => {
                    bound.extend(dims);
                    go(m, family, bound, out);
                    for (face, value) in faces {
                        names(m, *face, bound, out);
                        go(m, value, bound, out);
                    }
                    bound.truncate(bound.len() - dims.len());
                }
                Term::ExtLam(dims, body) => {
                    bound.extend(dims);
                    go(m, body, bound, out);
                    bound.truncate(bound.len() - dims.len());
                }
                Term::ExtApp(e, dims) => {
                    go(m, e, bound, out);
                    all(m, dims, bound, out);
                }
                Term::Sub(ty, faces) => {
                    go(m, ty, bound, out);
                    for (face, value) in faces {
                        names(m, *face, bound, out);
                        go(m, value, bound, out);
                    }
                }
                Term::InS(t) | Term::OutS(t) => go(m, t, bound, out),
                Term::Interval | Term::Dim(_) | Term::Cofibrations | Term::Proof => {}
                Term::Refl
                | Term::Universe(_)
                | Term::Unit(_)
                | Term::Pretype
                | Term::Meta(_)
                | Term::Derived(..)
                | Term::Named(_)
                | Term::Body(_) => {}
            }
        }
        let mut out = Vec::new();
        go(self, t, &mut Vec::new(), &mut out);
        out
    }

    /// A new span of text, at which this word stands.
    pub fn span(&mut self, word: &str) -> Span {
        self.words.push(word.to_owned());
        Span((self.words.len() - 1) as u32)
    }

    /// Stops the match because something outside it refused (a body that does not check).
    pub fn refuse_outside<R>(&mut self, why: String) -> Ask<R> {
        self.said_outside.get_or_insert(why);
        self.halt(Halt::Outside)
    }

    /// A variable as a value.
    pub fn var_value(&mut self, x: VarId) -> Val {
        self.put(Node::Var(x))
    }

    /// A variable of Γ.
    pub fn outer(&mut self, name: &str, ty: Val) -> (VarId, Val) {
        let x = self.new_var(name, ty, Zone::Outer);
        (x, self.var_value(x))
    }

    /// A generic variable, for a declaration's parameter, index or field, or for a binder.
    pub fn generic(&mut self, name: &str, ty: Val) -> (VarId, Val) {
        let x = self.new_var(name, ty, Zone::Bound);
        (x, self.var_value(x))
    }

    /// A metavariable, as a type or as a value: every judgment that must look at it waits.
    pub fn meta(&mut self, m: MetaId) -> Val {
        self.put(Node::Meta(m))
    }

    /// `Type ℓ`.
    pub fn universe_value(&mut self, level: u8) -> Val {
        self.put(Node::Universe(level))
    }

    /// The one pretype.
    pub fn pretype(&mut self) -> Val {
        self.put(Node::Pretype)
    }

    /// 𝕀.
    pub fn interval(&mut self) -> Val {
        self.put(Node::Interval)
    }

    /// 0 or 1.
    pub fn end(&mut self, one: bool) -> Val {
        self.put(Node::Dim(one))
    }

    /// 𝔽.
    pub fn cofibrations(&mut self) -> Val {
        self.put(Node::Cofibrations)
    }

    /// A cofibration as a value: to be put for a cofibration variable ([`Model::instance`]).
    pub fn face_value(&mut self, face: Face) -> Val {
        self.put(Node::Cof(face))
    }

    /// `[φ]`.
    pub fn proofs(&mut self, face: Face) -> Val {
        self.put(Node::Proofs(face))
    }

    /// `(ī : 𝕀) → family [ face ↦ value … ]`, ī generic variables at 𝕀 over which the rest stands.
    pub fn ext_value(&mut self, dims: Vec<VarId>, family: Val, faces: Vec<(Face, Val)>) -> Val {
        self.put(Node::Ext {
            dims,
            family,
            faces,
        })
    }

    /// `⟨ī⟩ body`.
    pub fn ext_lam_value(&mut self, dims: Vec<VarId>, body: Val) -> Val {
        self.put(Node::ExtLam(dims, body))
    }

    /// `ty [ face ↦ value … ]`.
    pub fn sub_value(&mut self, ty: Val, faces: Vec<(Face, Val)>) -> Val {
        self.put(Node::Sub { ty, faces })
    }

    /// A variable's name as a print has it.
    fn shown_name(&self, x: VarId) -> String {
        let name = &self.vars[x.0 as usize].name;
        if self.numbered {
            format!("{name}#{}", x.0)
        } else {
            name.clone()
        }
    }

    /// `(x : dom) → cod`, x a generic variable over which `cod` stands.
    pub fn pi_value(&mut self, x: VarId, cod: Val) -> Val {
        let dom = self.vars[x.0 as usize].ty;
        self.put(Node::Pi { dom, var: x, cod })
    }

    /// `dom → cod`.
    pub fn arrow(&mut self, dom: Val, cod: Val) -> Val {
        let (x, _) = self.generic("_", dom);
        self.pi_value(x, cod)
    }

    /// `λ x. body`, x a generic variable over which `body` stands.
    pub fn lam_value(&mut self, x: VarId, body: Val) -> Val {
        self.put(Node::Lam(x, body))
    }

    /// Declares a data type: its parameters and its index variables are generic variables, each
    /// typed over the earlier ones. Its constructors follow by [`Model::declare_con`].
    pub fn declare_data(
        &mut self,
        name: &str,
        level: u8,
        params: Vec<VarId>,
        indices: Vec<VarId>,
    ) -> SortId {
        self.data.push(DataDecl {
            name: name.to_owned(),
            level,
            params,
            indices,
            cons: Vec::new(),
            below: Open::Open,
            signature: vec![SortId(self.data.len() as u32)],
        });
        SortId((self.data.len() - 1) as u32)
    }

    /// Says of data types that are declared, and have no constructor yet, that they are one `mutual`
    /// signature, in this order. They share their parameters.
    pub fn declare_together(&mut self, sorts: &[SortId]) {
        for s in sorts {
            let decl = &mut self.data[s.0 as usize];
            assert!(
                decl.cons.is_empty(),
                "a signature is declared before its constructors"
            );
            decl.signature = sorts.to_vec();
        }
    }

    /// Says of a declared data type that its shape has no `Below` (18.6, D2), for a test of `NoBelow`
    /// and of 11.3's second passing-over: the model has neither path constructors nor `mutual`.
    pub fn close_below(&mut self, sort: SortId, by: ClosedBy) {
        self.data[sort.0 as usize].below = Open::ClosedByShape(by);
    }

    /// Declares a constructor: its fields are generic variables (with whether each is implicit),
    /// typed over the type's parameters and the earlier fields; `target` is its target's indices,
    /// over the same.
    pub fn declare_con(
        &mut self,
        sort: SortId,
        name: &str,
        fields: Vec<(VarId, bool)>,
        target: Vec<Val>,
    ) -> ConId {
        let (fields, implicit) = fields.into_iter().unzip();
        self.cons.push(ConInfo {
            name: name.to_owned(),
            sort,
            fields,
            implicit,
            target,
            dims: Vec::new(),
            faces: Vec::new(),
        });
        let con = ConId((self.cons.len() - 1) as u32);
        self.data[sort.0 as usize].cons.push(con);
        con
    }

    /// Makes the constructor that was declared last a PATH constructor: `dims` are generic variables at 𝕀,
    /// bound after its fields; each face, with its value, stands over the fields and the dimensions. A
    /// face's kind is read off its value (14.1): an earlier constructor applied is a neighbor's; a
    /// recursive field, bare or applied, a hypothesis's; anything else is told as a composite. Such a shape
    /// has neither `no_confusion` nor `Below` (18.6, D2).
    pub fn declare_faces(&mut self, con: ConId, dims: Vec<VarId>, faces: Vec<(Face, Val)>) {
        let (sort, fields) = {
            let info = &self.cons[con.0 as usize];
            (info.sort, info.fields.clone())
        };
        let faces = (faces.into_iter())
            .map(|(face, value)| {
                let mut head = value;
                while let Node::App(f, _) = self.node(head) {
                    head = *f;
                }
                let kind = match self.node(head) {
                    Node::Con(d, _) if head == value => FaceKind::Neighbor(*d),
                    Node::Var(z)
                        if fields.contains(z) && self.ends_in(self.vars[z.0 as usize].ty, sort) =>
                    {
                        FaceKind::Hypothesis
                    }
                    _ => FaceKind::Composite,
                };
                (face, value, kind)
            })
            .collect();
        let info = &mut self.cons[con.0 as usize];
        (info.dims, info.faces) = (dims, faces);
        self.data[sort.0 as usize].below = Open::ClosedByShape(ClosedBy::PathConstructor);
    }

    /// Declares a record type, with η: its fields are generic variables, typed over its parameters
    /// and the earlier fields.
    pub fn declare_record(
        &mut self,
        name: &str,
        level: u8,
        params: Vec<VarId>,
        fields: Vec<VarId>,
    ) -> RecId {
        self.records.push(RecDecl {
            name: name.to_owned(),
            level,
            params,
            fields,
        });
        RecId((self.records.len() - 1) as u32)
    }

    /// The × type of these types, none of which depends on another.
    pub fn sigma_value(&mut self, types: Vec<Val>) -> Val {
        let fields = types
            .into_iter()
            .map(|ty| (self.generic("_", ty).0, ty))
            .collect();
        self.put(Node::Sigma(fields))
    }

    /// A data type at parameters and indices.
    pub fn data_value(&mut self, sort: SortId, ps: Vec<Val>, indices: Vec<Val>) -> Val {
        self.put(Node::Data(sort, ps, indices))
    }

    /// A record type at parameters.
    pub fn record_value(&mut self, rec: RecId, ps: Vec<Val>) -> Val {
        self.put(Node::Record(rec, ps))
    }

    /// A constructor at fields; a path constructor at its fields and then its dimensions.
    pub fn con_value(&mut self, con: ConId, fields: Vec<Val>) -> Val {
        // (after a stop nothing that is built is used)
        match self.con_at(con, fields.clone()) {
            Ok(value) => value,
            Err(_) => self.put(Node::Con(con, fields)),
        }
    }

    /// A record's value.
    pub fn tuple_value(&mut self, fields: Vec<Val>) -> Val {
        self.put(Node::Tuple(fields))
    }

    /// The field of a record type at a position.
    pub fn field(&self, rec: RecId, index: usize) -> FieldId {
        FieldId { rec, index }
    }

    /// A value at an instance of OUTER variables: σ on Γ (Law 2). **A variable of Γ whose own TYPE names what σ
    /// replaces keeps the type that it was declared at:** σ is to put a fresh variable, at the type's instance, for
    /// it too. (It matters at a cubical subtype alone, whose element is its boundary's value where a face holds.)
    pub fn instance(&mut self, v: Val, sigma: &[(VarId, Val)]) -> Ask<Val> {
        debug_assert!(
            sigma
                .iter()
                .all(|(x, _)| self.vars[x.0 as usize].zone == Zone::Outer)
        );
        self.subst(v, sigma)
    }
}

// ---------------------------------------------------------------------------------------------
// Stops
// ---------------------------------------------------------------------------------------------

impl Model {
    fn halt<R>(&mut self, halt: Halt) -> Ask<R> {
        self.halted.get_or_insert(halt);
        Err(Stop::made_by_the_implementation())
    }

    /// Runs `f` as on an instance of its own (19.7, 19.8): with no stop behind it, and, inside a body,
    /// with the match's own binders as Δ again. That is how a test's body calls
    /// [`crate::rec::serve`]. It says besides whether `f` waited, and on what; a wait there is forgotten
    /// afterward, as the elaborator's second instance is dropped, and any other stop stays.
    pub fn aside<R>(&mut self, f: impl FnOnce(&mut Model) -> R) -> (R, Option<MetaId>) {
        let before = self.halted.take();
        let inner = self
            .shelved
            .last()
            .cloned()
            .map(|ours| std::mem::replace(&mut self.alive, ours));
        let r = f(self);
        if let Some(inner) = inner {
            self.alive = inner;
        }
        let waited = match self.halted {
            Some(Halt::Waits(m)) => Some(m),
            _ => None,
        };
        if before.is_some() || waited.is_some() {
            self.halted = before;
        }
        (r, waited)
    }

    /// **Every level that is handed to a builder is held to the type that it is the level of** (9.5:
    /// "every level is read from the types in hand; none is guessed"): the surface text and the
    /// model's values drop levels, so without this no test could see a wrong one. A wrong level is a
    /// panic. The check costs the match no step, and is passed over once the match has stopped or
    /// where the type is a pretype.
    fn hold_the_level(&mut self, what: &str, level: u8, ty: impl FnOnce(&mut Model) -> Ask<Val>) {
        if self.halted.is_some() {
            return;
        }
        let fuel = std::mem::replace(&mut self.fuel, 1_000_000);
        if let Ok(ty) = ty(self)
            && let Ok(SortOf::Kan(found)) = self.sort(ty)
        {
            assert_eq!(
                found,
                level,
                "the level of {what}, which is {}",
                self.show(ty)
            );
        }
        self.fuel = fuel;
        self.halted = None;
    }

    /// Every operation that answers through `Ask` begins here: after the first stop it stops again
    /// (19.7), and a step is counted.
    fn tick(&mut self) -> Ask<()> {
        if self.halted.is_some() {
            return Err(Stop::made_by_the_implementation());
        }
        if self.fuel == 0 {
            return self.halt(Halt::Limit);
        }
        self.fuel -= 1;
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// Evaluation: substitution that keeps normal forms
// ---------------------------------------------------------------------------------------------

impl Model {
    fn subst_all(&mut self, vs: &[Val], map: &[(VarId, Val)]) -> Ask<Vec<Val>> {
        vs.iter().map(|v| self.subst(*v, map)).collect()
    }

    fn subst_beneath(&mut self, binder: VarId, v: Val, map: &[(VarId, Val)]) -> Ask<Val> {
        if map.iter().any(|(x, _)| *x == binder) {
            let rest: Vec<(VarId, Val)> =
                map.iter().filter(|(x, _)| *x != binder).copied().collect();
            return self.subst(v, &rest);
        }
        self.subst(v, map)
    }

    fn subst(&mut self, v: Val, map: &[(VarId, Val)]) -> Ask<Val> {
        self.tick()?;
        Ok(match self.node(v).clone() {
            Node::Var(x) => map.iter().find(|(y, _)| *y == x).map_or(v, |(_, to)| *to),
            Node::App(f, a) => {
                let (f, a) = (self.subst(f, map)?, self.subst(a, map)?);
                self.app_value(f, a)?
            }
            // (A binder's own variable can stand in the map: `lam` abstracts a variable of Δ. Beneath
            // the binder it is bound, and is not replaced.)
            Node::Lam(x, body) => {
                let body = self.subst_beneath(x, body, map)?;
                self.put(Node::Lam(x, body))
            }
            Node::Pi { dom, var, cod } => {
                let (dom, cod) = (self.subst(dom, map)?, self.subst_beneath(var, cod, map)?);
                self.put(Node::Pi { dom, var, cod })
            }
            Node::Data(s, ps, is) => {
                let (ps, is) = (self.subst_all(&ps, map)?, self.subst_all(&is, map)?);
                self.put(Node::Data(s, ps, is))
            }
            Node::Con(c, fields) => {
                let fields = self.subst_all(&fields, map)?;
                self.con_at(c, fields)?
            }
            Node::Cof(face) => {
                let face = self.face_under(face, map);
                self.put(Node::Cof(face))
            }
            Node::Proofs(face) => {
                let face = self.face_under(face, map);
                self.put(Node::Proofs(face))
            }
            Node::Ext {
                dims,
                family,
                faces,
            } => {
                let map = Model::but_for(map, &dims);
                let family = self.subst(family, &map)?;
                let mut under = Vec::new();
                for (face, value) in faces {
                    under.push((self.face_under(face, &map), self.subst(value, &map)?));
                }
                self.put(Node::Ext {
                    dims,
                    family,
                    faces: under,
                })
            }
            Node::ExtLam(dims, body) => {
                let map = Model::but_for(map, &dims);
                let body = self.subst(body, &map)?;
                self.put(Node::ExtLam(dims, body))
            }
            Node::ExtApp(e, dims) => {
                let (e, dims) = (self.subst(e, map)?, self.subst_all(&dims, map)?);
                self.ext_app_value(e, &dims)?
            }
            Node::Sub { ty, faces } => {
                let ty = self.subst(ty, map)?;
                let mut under = Vec::new();
                for (face, value) in faces {
                    under.push((self.face_under(face, map), self.subst(value, map)?));
                }
                self.put(Node::Sub { ty, faces: under })
            }
            Node::InS(v) => {
                let v = self.subst(v, map)?;
                self.put(Node::InS(v))
            }
            Node::OutS(x) => {
                let x = self.subst(x, map)?;
                self.out_value(x)?
            }
            Node::Record(r, ps) => {
                let ps = self.subst_all(&ps, map)?;
                self.put(Node::Record(r, ps))
            }
            Node::Tuple(fields) => {
                let fields = self.subst_all(&fields, map)?;
                self.put(Node::Tuple(fields))
            }
            Node::Proj(p, k) => {
                let p = self.subst(p, map)?;
                self.proj_value(p, k)
            }
            Node::J {
                solved,
                ty,
                a,
                motive,
                base,
                b,
                q,
            } => {
                let parts = self.subst_all(&[ty, a, motive, base, b, q], map)?;
                self.j_value(
                    solved, parts[0], parts[1], parts[2], parts[3], parts[4], parts[5],
                )
            }
            Node::Elim(e) => {
                let e = ElimNode {
                    sort: e.sort,
                    ps: self.subst_all(&e.ps, map)?,
                    motive: self.subst(e.motive, map)?,
                    siblings: {
                        let mut out = Vec::new();
                        for (s, p) in &e.siblings {
                            out.push((*s, self.subst(*p, map)?));
                        }
                        out
                    },
                    level: e.level,
                    methods: self.subst_all(&e.methods, map)?,
                    indices: self.subst_all(&e.indices, map)?,
                    scrutinee: self.subst(e.scrutinee, map)?,
                };
                self.elim_value(e)?
            }
            Node::Prim(prim, s, args) => {
                let args = self.subst_all(&args, map)?;
                self.prim_value(prim, s, args)?
            }
            Node::Sigma(fields) => {
                let mut out = Vec::new();
                for (x, ty) in fields {
                    out.push((x, self.subst(ty, map)?));
                }
                self.put(Node::Sigma(out))
            }
            Node::Universe(_)
            | Node::Unit(_)
            | Node::Pretype
            | Node::Interval
            | Node::Dim(_)
            | Node::Cofibrations
            | Node::Proof
            | Node::Meta(_)
            | Node::Opaque(_) => v,
        })
    }

    /// A substitution beneath binders: they are bound there, and are not replaced.
    fn but_for(map: &[(VarId, Val)], binders: &[VarId]) -> Vec<(VarId, Val)> {
        (map.iter().filter(|(x, _)| !binders.contains(x)))
            .copied()
            .collect()
    }

    /// A constructor applied. **A path constructor computes where a declared face holds:** `loop 0` IS `base`.
    fn con_at(&mut self, c: ConId, args: Vec<Val>) -> Ask<Val> {
        let info = &self.cons[c.0 as usize];
        if info.dims.is_empty() {
            return Ok(self.put(Node::Con(c, args)));
        }
        let map: Vec<(VarId, Val)> = (info.fields.iter().chain(&info.dims).copied())
            .zip(args.iter().copied())
            .collect();
        for (face, value, _) in info.faces.clone() {
            let face = self.face_under(face, &map);
            if self.face_is_top(face) {
                return self.subst(value, &map);
            }
        }
        Ok(self.put(Node::Con(c, args)))
    }

    /// `e @ r̄`. At a `⟨ī⟩ t` it computes; **at a neutral it is the boundary's value where a face of e's type holds
    /// at r̄**, which is why the model must know a neutral's type.
    fn ext_app_value(&mut self, e: Val, dims: &[Val]) -> Ask<Val> {
        if let Node::ExtLam(xs, body) = self.node(e).clone() {
            let map: Vec<(VarId, Val)> = xs.into_iter().zip(dims.iter().copied()).collect();
            return self.subst(body, &map);
        }
        if let Some(ty) = self.type_of_neutral(e)?
            && let Node::Ext {
                dims: xs, faces, ..
            } = self.node(ty).clone()
        {
            let map: Vec<(VarId, Val)> = xs.into_iter().zip(dims.iter().copied()).collect();
            for (face, value) in faces {
                let face = self.face_under(face, &map);
                if self.face_is_top(face) {
                    return self.subst(value, &map);
                }
            }
        }
        Ok(self.put(Node::ExtApp(e, dims.to_vec())))
    }

    /// An element of a subtype as one of the type beneath: what went in comes out; a neutral is the boundary's value
    /// where a face of its type holds.
    fn out_value(&mut self, x: Val) -> Ask<Val> {
        if let Node::InS(v) = *self.node(x) {
            return Ok(v);
        }
        // (a variable's type is kept as it was declared: the faces that are assumed are put through it here. A
        // subtype's faces, unlike an extension type's, name the dimensions of the context.)
        if let Some(ty) = self.type_of_neutral(x)? {
            let ty = self.forced(ty)?;
            if let Node::Sub { faces, .. } = self.node(ty).clone()
                && let Some((_, value)) = faces.iter().find(|(face, _)| self.face_is_top(*face))
            {
                return Ok(*value);
            }
        }
        Ok(self.put(Node::OutS(x)))
    }

    /// How many arguments a derived definition takes before it can compute.
    fn arity(&self, prim: Prim, s: SortId) -> usize {
        let d = &self.data[s.0 as usize];
        let sorts = d.signature.len();
        match prim {
            Prim::NoConfusion(_) => d.params.len() + 4,
            Prim::Ap(c) => d.params.len() + 3 * self.cons[c.0 as usize].fields.len(),
            Prim::Below(_) => d.params.len() + sorts + d.indices.len() + 1,
            Prim::RecBelow(_) | Prim::BelowValue(_) => {
                d.params.len() + 2 * sorts + d.indices.len() + 1
            }
        }
    }

    fn is_refl(&self, v: Val) -> bool {
        matches!(self.node(v), Node::Con(..))
    }

    /// A derived definition at arguments: it computes by 9.6's equations where it has all its
    /// arguments and the one that it looks at has a head; otherwise it stands as it is.
    fn prim_value(&mut self, prim: Prim, s: SortId, args: Vec<Val>) -> Ask<Val> {
        self.tick()?;
        if args.len() < self.arity(prim, s) {
            return Ok(self.put(Node::Prim(prim, s, args)));
        }
        let params = self.data[s.0 as usize].params.len();
        // (`ap_c` of a constructor with no field, at a type with no parameter, takes no argument)
        let last = args.last().copied().unwrap_or(Val(0));
        match prim {
            Prim::Ap(c) => {
                let fields = self.cons[c.0 as usize].fields.len();
                if args[params + 2 * fields..].iter().all(|q| self.is_refl(*q)) {
                    return Ok(self.put(Node::Con(prelude::REFL, Vec::new())));
                }
            }
            Prim::NoConfusion(_) => {
                if let (true, Node::Con(_, fields)) =
                    (self.is_refl(last), self.node(args[params + 1]).clone())
                {
                    let refl = self.put(Node::Con(prelude::REFL, Vec::new()));
                    let (k, k_value) = self.generic("k", args[params]);
                    let body = self.app_all(k_value, &vec![refl; fields.len() + 1])?;
                    return Ok(self.put(Node::Lam(k, body)));
                }
            }
            Prim::RecBelow(level) => {
                let before = params + 2 * self.data[s.0 as usize].signature.len();
                let step = args[before - 1];
                let below = self.prim_value(Prim::BelowValue(level), s, args.clone())?;
                let mut to = args[before..].to_vec();
                to.push(below);
                return self.app_all(step, &to);
            }
            Prim::Below(level) | Prim::BelowValue(level) => {
                if let Node::Con(c, fields) = self.node(last).clone() {
                    // what stands before the indices: ps and P̄, or ps, P̄ and F̄
                    let head =
                        args[..args.len() - 1 - self.data[s.0 as usize].indices.len()].to_vec();
                    let base = self.params_of_data(s, &args[..params]);
                    let tele = self.cons[c.0 as usize].fields.clone();
                    let as_a_type = matches!(prim, Prim::Below(_));
                    let mut listed = Vec::new();
                    for k in 0..fields.len() {
                        let ty = self.entry_type(&tele, &base, &fields[..k])?;
                        let Some(its) = self.end_of(self.vars[tele[k].0 as usize].ty, s) else {
                            continue;
                        };
                        let signature = &self.data[s.0 as usize].signature;
                        let place =
                            |sort| signature.iter().position(|t| *t == sort).expect("in it");
                        let (motive, mut head) = (params + place(its), head.clone());
                        // (a sort takes its own step last, the others' in the signature's order)
                        if let (false, Some(own)) = (as_a_type, head.pop_if(|_| !as_a_type)) {
                            let steps = params + signature.len();
                            head.insert(steps + place(s), own);
                            let own = head.remove(steps + place(its));
                            head.push(own);
                        }
                        // first `P z` (or the function at z), then the `Below` (or the `below`) of z
                        for whole in [false, true] {
                            let one = self.over_a_field(
                                fields[k],
                                ty,
                                &mut |m, mut at, part| {
                                    at.push(part);
                                    match (as_a_type, whole) {
                                        (true, false) => m.app_all(head[motive], &at),
                                        (false, false) => m.prim_value(
                                            Prim::RecBelow(level),
                                            its,
                                            [&head[..], &at[..]].concat(),
                                        ),
                                        (_, true) => {
                                            m.prim_value(prim, its, [&head[..], &at[..]].concat())
                                        }
                                    }
                                },
                                as_a_type,
                            )?;
                            listed.push(one);
                        }
                    }
                    return Ok(if as_a_type && listed.is_empty() {
                        let level = level.max(self.data[s.0 as usize].level);
                        self.put(Node::Unit(level))
                    } else if as_a_type {
                        self.sigma_value(listed)
                    } else {
                        self.put(Node::Tuple(listed))
                    });
                }
            }
        }
        Ok(self.put(Node::Prim(prim, s, args)))
    }

    fn app_all(&mut self, mut f: Val, args: &[Val]) -> Ask<Val> {
        for a in args {
            f = self.app_value(f, *a)?;
        }
        Ok(f)
    }

    /// The eliminator computes at a constructor: the method, applied to the fields, each recursive
    /// field followed by its hypothesis (9.4's second row).
    fn elim_value(&mut self, e: ElimNode) -> Ask<Val> {
        self.tick()?;
        let Node::Con(c, mut fields) = self.node(e.scrutinee).clone() else {
            return Ok(self.put(Node::Elim(Rc::new(e))));
        };
        let position = self.listed_cons(&e).iter().position(|d| *d == c);
        let mut term = e.methods[position.expect("a constructor of the eliminator's type")];
        let base = self.params_of_data(e.sort, &e.ps);
        let tele = self.cons[c.0 as usize].fields.clone();
        // (a path constructor's method is, under its fields, an element of an extension type: 14.2)
        let dims = fields.split_off(tele.len());
        for k in 0..fields.len() {
            term = self.app_value(term, fields[k])?;
            let ty = self.entry_type(&tele, &base, &fields[..k])?;
            if let Some(member) = self.end_of(self.vars[tele[k].0 as usize].ty, e.sort) {
                let at_member = self.turned_to(&e, member);
                let hypothesis = self.over_a_field(
                    fields[k],
                    ty,
                    &mut |m, indices, part| match &at_member {
                        Some(e) => m.elim_value(ElimNode {
                            indices,
                            scrutinee: part,
                            ..e.clone()
                        }),
                        // a sort with no member: the padded motive's one element
                        None => Ok(m.put(Node::Tuple(Vec::new()))),
                    },
                    false,
                )?;
                term = self.app_value(term, hypothesis)?;
            }
        }
        if dims.is_empty() {
            return Ok(term);
        }
        self.ext_app_value(term, &dims)
    }

    /// What the eliminator makes of a declared face's value, in the type of a path constructor's method
    /// (14.2): the boundary is made of the methods ALREADY GIVEN and of the method's own hypotheses. A
    /// recursive field z, bare or applied, goes to its hypothesis; an earlier constructor applied goes to its
    /// method, at the images of its own recursive fields; anything else (a composite, a constructor whose
    /// method is not given yet) is opaque.
    fn image(&mut self, e: &ElimNode, hypotheses: &[(VarId, Val)], v: Val) -> Ask<Val> {
        self.tick()?;
        let (mut head, mut spine) = (v, Vec::new());
        while let Node::App(f, a) = *self.node(head) {
            spine.push(a);
            head = f;
        }
        if let Node::Var(z) = *self.node(head)
            && let Some((_, h)) = hypotheses.iter().find(|(field, _)| *field == z)
        {
            spine.reverse();
            return self.app_all(*h, &spine);
        }
        let opaque = |m: &mut Model| {
            let print = format!("(the image of {})", m.show(v));
            Ok(m.put(Node::Opaque(print.into())))
        };
        let Node::Con(c, mut fields) = self.node(v).clone() else {
            return opaque(self);
        };
        let position = self.listed_cons(e).iter().position(|d| *d == c);
        let Some(mut term) = position.and_then(|k| e.methods.get(k).copied()) else {
            return opaque(self);
        };
        let own = self.cons[c.0 as usize].sort;
        let base = self.params_of_data(own, &e.ps);
        let tele = self.cons[c.0 as usize].fields.clone();
        let dims = fields.split_off(tele.len());
        for k in 0..fields.len() {
            term = self.app_value(term, fields[k])?;
            if self.ends_in(self.vars[tele[k].0 as usize].ty, own) {
                let ty = self.entry_type(&tele, &base, &fields[..k])?;
                let hypothesis = self.over_a_field(
                    fields[k],
                    ty,
                    &mut |m, _, part| m.image(e, hypotheses, part),
                    false,
                )?;
                term = self.app_value(term, hypothesis)?;
            }
        }
        if dims.is_empty() {
            return Ok(term);
        }
        self.ext_app_value(term, &dims)
    }

    /// Whether a field's type ends in X, after its own binders: the field is recursive (11.2). **It is
    /// asked of the DECLARED type:** at `Vec (Vec A m) n` the field `x : A` has a type that ends in
    /// `Vec`, and is not recursive.
    fn ends_in(&self, ty: Val, sort: SortId) -> bool {
        self.end_of(ty, sort).is_some()
    }

    /// The sort of X's signature in which a field's declared type ends, if it ends in one.
    fn end_of(&self, mut ty: Val, sort: SortId) -> Option<SortId> {
        while let Node::Pi { cod, .. } = self.node(ty) {
            ty = *cod;
        }
        match self.node(ty) {
            Node::Data(s, ..) if self.data[sort.0 as usize].signature.contains(s) => Some(*s),
            _ => None,
        }
    }

    /// For each of `sorts` what is `given`, or `body` under a λ for each of its indices and `more`.
    fn padded(
        &mut self,
        sorts: &[SortId],
        given: &[(SortId, Rc<Term>)],
        more: usize,
        body: Rc<Term>,
    ) -> Vec<Rc<Term>> {
        let each = |s: &SortId| match given.iter().find(|it| it.0 == *s) {
            Some((_, term)) => term.clone(),
            None => (0..self.data[s.0 as usize].indices.len() + more).fold(body.clone(), |t, _| {
                Rc::new(Term::Lam(self.generic("_", Val(0)).0, t))
            }),
        };
        sorts.iter().map(each).collect()
    }

    /// An eliminator's node from its head, as values.
    fn node_of(
        &mut self,
        head: &ElimHead<M>,
        methods: Vec<Val>,
        indices: Vec<Val>,
        scrutinee: Val,
    ) -> Ask<ElimNode> {
        let mut siblings = Vec::new();
        for (s, p) in &head.siblings {
            siblings.push((*s, self.eval_term(p)?));
        }
        Ok(ElimNode {
            sort: head.sort,
            ps: self.eval_all(&head.ps)?,
            motive: self.eval_term(&head.motive)?,
            siblings,
            level: head.motive_level,
            methods,
            indices,
            scrutinee,
        })
    }

    /// The constructors whose methods an eliminator takes: X's and the listed sorts', in the
    /// signature's declared order.
    fn listed_cons(&self, e: &ElimNode) -> Vec<ConId> {
        (self.data[e.sort.0 as usize].signature.iter())
            .filter(|s| **s == e.sort || e.siblings.iter().any(|(t, _)| t == *s))
            .flat_map(|s| self.data[s.0 as usize].cons.iter().copied())
            .collect()
    }

    /// The same eliminator at another sort of the signature: nothing, if that sort has no motive.
    fn turned_to(&self, e: &ElimNode, member: SortId) -> Option<ElimNode> {
        if member == e.sort {
            return Some(e.clone());
        }
        let motive = e.siblings.iter().find(|(s, _)| *s == member)?.1;
        let siblings = (self.data[e.sort.0 as usize].signature.iter())
            .filter(|s| **s != member)
            .filter_map(|s| {
                if *s == e.sort {
                    Some((*s, e.motive))
                } else {
                    e.siblings.iter().find(|(t, _)| t == s).copied()
                }
            })
            .collect();
        Some(ElimNode {
            sort: member,
            motive,
            siblings,
            ..e.clone()
        })
    }

    /// The motive of a sort of the signature, at indices and an element: `Unit {κ}` where it has none.
    fn motive_at(&mut self, e: &ElimNode, member: SortId, args: &[Val]) -> Ask<Val> {
        match self.turned_to(e, member) {
            Some(e) => self.app_all(e.motive, args),
            None => Ok(self.put(Node::Unit(e.level))),
        }
    }

    /// Goes under a recursive field's own binders w̄ (none, but at an infinitary field), and there
    /// hands `at_the_end` the indices v̄ of the field's type and the part `z w̄`. What comes back is
    /// bound over w̄ again: by Π if `as_a_type`, by λ otherwise.
    fn over_a_field(
        &mut self,
        part: Val,
        ty: Val,
        at_the_end: &mut dyn FnMut(&mut Model, Vec<Val>, Val) -> Ask<Val>,
        as_a_type: bool,
    ) -> Ask<Val> {
        match self.node(ty).clone() {
            Node::Pi { dom, var, cod, .. } => {
                let (w, w_value) = self.generic("w", dom);
                let part = self.app_value(part, w_value)?;
                let cod = self.subst(cod, &[(var, w_value)])?;
                let inner = self.over_a_field(part, cod, at_the_end, as_a_type)?;
                Ok(if as_a_type {
                    self.put(Node::Pi {
                        dom,
                        var: w,
                        cod: inner,
                    })
                } else {
                    self.put(Node::Lam(w, inner))
                })
            }
            Node::Data(_, _, indices) => at_the_end(self, indices, part),
            _ => panic!("a recursive field's type ends in a data type"),
        }
    }

    /// The type of c's method (14.2): `(z̄ with each hypothesis after its field) → P ū (c z̄)`; at a path
    /// constructor, `… → (ī : 𝕀) → P ū (c z̄ ī) [ φₖ ↦ the image of the face's value ]` ([`Model::image`]).
    /// `e` is read for its sort, ps, motives and level, and at a path constructor for the methods that it
    /// has so far; c is a constructor of X or of a listed sort.
    fn method_type_value(&mut self, e: &ElimNode, c: ConId) -> Ask<Val> {
        let own = self.cons[c.0 as usize].sort;
        let base = self.params_of_data(own, &e.ps);
        let (tele, target) = {
            let info = &self.cons[c.0 as usize];
            (info.fields.clone(), info.target.clone())
        };
        let (mut binders, mut fields, mut hypotheses) = (Vec::new(), Vec::new(), Vec::new());
        for k in 0..tele.len() {
            let ty = self.entry_type(&tele, &base, &fields)?;
            let name = self.vars[tele[k].0 as usize].name.clone();
            let (z, z_value) = self.generic(&name, ty);
            binders.push(z);
            fields.push(z_value);
            if let Some(member) = self.end_of(self.vars[tele[k].0 as usize].ty, own) {
                let hypothesis = self.over_a_field(
                    z_value,
                    ty,
                    &mut |m, mut args, part| {
                        args.push(part);
                        m.motive_at(e, member, &args)
                    },
                    true,
                )?;
                let (h, h_value) = self.generic(&format!("h_{name}"), hypothesis);
                binders.push(h);
                hypotheses.push((z, h_value));
            }
        }
        let mut map = base;
        map.extend(tele.into_iter().zip(fields.iter().copied()));
        let (declared_dims, declared_faces) = {
            let info = &self.cons[c.0 as usize];
            (info.dims.clone(), info.faces.clone())
        };
        let interval = self.interval();
        let mut dims = Vec::new();
        for i in &declared_dims {
            let name = self.vars[i.0 as usize].name.clone();
            let (j, j_value) = self.generic(&name, interval);
            dims.push(j);
            fields.push(j_value);
            map.push((*i, j_value));
        }
        let mut args = self.subst_all(&target, &map)?;
        args.push(self.con_at(c, fields)?);
        let mut ty = self.motive_at(e, own, &args)?;
        if !dims.is_empty() {
            let mut faces = Vec::new();
            for (face, value, _) in declared_faces {
                let value = self.subst(value, &map)?;
                faces.push((
                    self.face_under(face, &map),
                    self.image(e, &hypotheses, value)?,
                ));
            }
            ty = self.put(Node::Ext {
                dims,
                family: ty,
                faces,
            });
        }
        for var in binders.into_iter().rev() {
            let dom = self.vars[var.0 as usize].ty;
            ty = self.put(Node::Pi { dom, var, cod: ty });
        }
        Ok(ty)
    }

    fn app_value(&mut self, f: Val, a: Val) -> Ask<Val> {
        match *self.node(f) {
            Node::Lam(x, body) => self.subst(body, &[(x, a)]),
            Node::Prim(prim, s, ref args) if args.len() < self.arity(prim, s) => {
                let mut args = args.clone();
                args.push(a);
                self.prim_value(prim, s, args)
            }
            _ => Ok(self.put(Node::App(f, a))),
        }
    }

    fn proj_value(&mut self, p: Val, k: usize) -> Val {
        match self.node(p) {
            Node::Tuple(fields) => fields[k],
            _ => self.put(Node::Proj(p, k)),
        }
    }

    /// Both compute at `refl` (9.1).
    fn j_value(
        &mut self,
        solved: JForm,
        ty: Val,
        a: Val,
        motive: Val,
        base: Val,
        b: Val,
        q: Val,
    ) -> Val {
        match self.node(q) {
            Node::Con(..) => base,
            _ => self.put(Node::J {
                solved,
                ty,
                a,
                motive,
                base,
                b,
                q,
            }),
        }
    }

    /// The type of a × type's next field, at values for the earlier ones.
    fn sigma_field(&mut self, fields: &[(VarId, Val)], earlier: &[Val]) -> Ask<Val> {
        let map: Vec<(VarId, Val)> = fields
            .iter()
            .map(|f| f.0)
            .zip(earlier.iter().copied())
            .collect();
        self.subst(fields[earlier.len()].1, &map)
    }

    /// `Prim.tr A a P b e t : P a`, for `e : Id A a b` and `t : P b`: from `Id`'s index end to its
    /// parameter end. It is `J A a (λ y q. P y → P a) (λ t. t) b e t`, as Prim.antt defines it, and so
    /// computes at `refl`.
    fn tr_value(&mut self, ty: Val, a: Val, family: Val, b: Val, e: Val, t: Val) -> Ask<Val> {
        let (y, y_value) = self.generic("y", ty);
        let id = self.data_value(prelude::ID, vec![ty, a], vec![y_value]);
        let (q, _) = self.generic("q", id);
        let (from, to) = (self.app_value(family, y_value)?, self.app_value(family, a)?);
        let arrow = self.arrow(from, to);
        let over_q = self.lam_value(q, arrow);
        let motive = self.lam_value(y, over_q);
        let (x, x_value) = self.generic("t", to);
        let base = self.lam_value(x, x_value);
        let moved = self.j_value(JForm::J, ty, a, motive, base, b, e);
        self.app_value(moved, t)
    }

    /// 9.6's `Eqs_Φc(s̄ ; t̄)`, the type of its next equation at values for the earlier ones (matches §7,
    /// §6.7): `Id I_k[s̄] s_k C_k`. C_k is t_k, until an earlier field d on which some later field's type
    /// depends has acted: then the whole tail after d is moved along e_d into s̄'s types, as one tuple
    /// (as itself where one field is left), by `Prim.tr`, and C_k is its projection. (The real
    /// definitions name each moved tail, `Y.tail_c_d`; that name unfolds to this.) "Depends" is, in
    /// the model, "the declared type mentions".
    fn eqs_type(
        &mut self,
        con: ConId,
        ps: &[Val],
        s: &[Val],
        t: &[Val],
        earlier: &[Val],
    ) -> Ask<Val> {
        let (sort, tele) = {
            let info = &self.cons[con.0 as usize];
            (info.sort, info.fields.clone())
        };
        let base = self.params_of_data(sort, ps);
        let (k, n) = (earlier.len(), tele.len());
        let mut c = t.to_vec();
        for d in 0..k {
            let later = d + 1..n;
            let depended_on = later
                .clone()
                .any(|j| self.mentions(self.vars[tele[j].0 as usize].ty, &tele[d..=d]));
            if !depended_on {
                continue;
            }
            // P = λ y. the later fields as ONE type, at s̄ before d and y at d
            let ty_d = self.entry_type(&tele, &base, &s[..d])?;
            let (y, y_value) = self.generic("y", ty_d);
            let mut at = s[..d].to_vec();
            at.push(y_value);
            let one = later.len() == 1;
            let tail_ty = if one {
                self.entry_type(&tele, &base, &at)?
            } else {
                let mut fields = Vec::new();
                for _ in later.clone() {
                    let ty = self.entry_type(&tele, &base, &at)?;
                    let (x, x_value) = self.generic("_", ty);
                    fields.push((x, ty));
                    at.push(x_value);
                }
                self.put(Node::Sigma(fields))
            };
            let family = self.lam_value(y, tail_ty);
            let tail = if one {
                c[d + 1]
            } else {
                self.put(Node::Tuple(c[d + 1..].to_vec()))
            };
            let moved = self.tr_value(ty_d, s[d], family, c[d], earlier[d], tail)?;
            for j in later {
                c[j] = if one {
                    moved
                } else {
                    self.proj_value(moved, j - d - 1)
                };
            }
        }
        let ty = self.entry_type(&tele, &base, &s[..k])?;
        Ok(self.data_value(prelude::ID, vec![ty, s[k]], vec![c[k]]))
    }

    /// The types of a declared telescope's variables, one at a time: entry k at `base` and at values
    /// for the earlier entries.
    fn entry_type(&mut self, tele: &[VarId], base: &[(VarId, Val)], earlier: &[Val]) -> Ask<Val> {
        let mut map = base.to_vec();
        map.extend(tele.iter().copied().zip(earlier.iter().copied()));
        let ty = self.vars[tele[earlier.len()].0 as usize].ty;
        self.subst(ty, &map)
    }

    fn params_of_data(&self, s: SortId, ps: &[Val]) -> Vec<(VarId, Val)> {
        self.data[s.0 as usize]
            .params
            .iter()
            .copied()
            .zip(ps.iter().copied())
            .collect()
    }

    fn params_of_record(&self, r: RecId, ps: &[Val]) -> Vec<(VarId, Val)> {
        self.records[r.0 as usize]
            .params
            .iter()
            .copied()
            .zip(ps.iter().copied())
            .collect()
    }

    /// Values with their types along a declared telescope.
    fn typed_along(
        &mut self,
        tele: &[VarId],
        base: &[(VarId, Val)],
        values: &[Val],
    ) -> Ask<Vec<Typed<Val>>> {
        let mut out = Vec::new();
        for k in 0..values.len() {
            let ty = self.entry_type(tele, base, &values[..k])?;
            out.push(Typed {
                value: values[k],
                ty,
            });
        }
        Ok(out)
    }

    /// The type of a neutral. `None`: the model does not know it (an opaque head).
    fn type_of_neutral(&mut self, v: Val) -> Ask<Option<Val>> {
        Ok(match self.node(v).clone() {
            Node::Var(x) => Some(self.vars[x.0 as usize].ty),
            // `Y.no_confusion ps R (c ā) (c b̄) e : (… → R) → R` (9.6): the model does not spell that type, and knows
            // what it gives: so that a stuck one at an extension type R meets R's boundary
            Node::App(f, _)
                if matches!(self.node(f), Node::Prim(prim @ Prim::NoConfusion(_), s, args)
                    if args.len() == self.arity(*prim, *s)) =>
            {
                let Node::Prim(_, s, args) = self.node(f) else {
                    unreachable!("just asked")
                };
                Some(args[self.data[s.0 as usize].params.len()])
            }
            Node::App(f, a) => match self.type_of_neutral(f)? {
                Some(fty) => match *self.node(fty) {
                    Node::Pi { var, cod, .. } => Some(self.subst(cod, &[(var, a)])?),
                    _ => None,
                },
                None => None,
            },
            Node::Proj(p, k) => match self.type_of_neutral(p)? {
                Some(pty) => self.field_type_at(pty, p, k)?,
                None => None,
            },
            Node::ExtApp(e, rs) => match self.type_of_neutral(e)? {
                Some(ety) => match self.node(ety).clone() {
                    Node::Ext { dims, family, .. } => {
                        let map: Vec<(VarId, Val)> = dims.into_iter().zip(rs).collect();
                        Some(self.subst(family, &map)?)
                    }
                    _ => None,
                },
                None => None,
            },
            Node::OutS(x) => match self.type_of_neutral(x)? {
                Some(xty) => match *self.node(xty) {
                    Node::Sub { ty, .. } => Some(ty),
                    _ => None,
                },
                None => None,
            },
            Node::J { motive, b, q, .. } => {
                let at_b = self.app_value(motive, b)?;
                Some(self.app_value(at_b, q)?)
            }
            Node::Elim(e) => {
                let at_indices = self.app_all(e.motive, &e.indices)?;
                Some(self.app_value(at_indices, e.scrutinee)?)
            }
            Node::Prim(prim, s, args) if args.len() == self.arity(prim, s) => {
                let params = self.data[s.0 as usize].params.len();
                match prim {
                    // `Type (κ ⊔ ℓ_Y)`
                    Prim::Below(level) => {
                        let level = level.max(self.data[s.0 as usize].level);
                        Some(self.put(Node::Universe(level)))
                    }
                    Prim::BelowValue(level) => {
                        let mut of = args.clone();
                        let sorts = self.data[s.0 as usize].signature.len();
                        of.drain(params + sorts..params + 2 * sorts);
                        Some(self.prim_value(Prim::Below(level), s, of)?)
                    }
                    Prim::Ap(c) => {
                        let n = self.cons[c.0 as usize].fields.len();
                        let ty = self.put(Node::Data(s, args[..params].to_vec(), Vec::new()));
                        let a = self.put(Node::Con(c, args[params..params + n].to_vec()));
                        let b = self.put(Node::Con(c, args[params + n..params + 2 * n].to_vec()));
                        Some(self.put(Node::Data(prelude::ID, vec![ty, a], vec![b])))
                    }
                    // at two constructors `NoConfusion ps R s t e` is R (9.6)
                    Prim::NoConfusion(_) => {
                        match (self.node(args[params + 1]), self.node(args[params + 2])) {
                            (Node::Con(c, _), Node::Con(d, _)) if c != d => Some(args[params]),
                            _ => None,
                        }
                    }
                    Prim::RecBelow(_) => None,
                }
            }
            _ => None,
        })
    }

    /// The type of the motive that an eliminator has for `sort`, a sort of its signature: `(ȳ : Ξ) → X ps ȳ → Type κ`.
    fn motive_type_value(&mut self, e: &ElimNode, sort: SortId) -> Ask<Val> {
        let base = self.params_of_data(sort, &e.ps);
        let tele = self.data[sort.0 as usize].indices.clone();
        let (mut binders, mut args) = (Vec::new(), Vec::new());
        for y in &tele {
            let ty = self.entry_type(&tele, &base, &args)?;
            let name = self.vars[y.0 as usize].name.clone();
            let (y, y_value) = self.generic(&name, ty);
            binders.push(y);
            args.push(y_value);
        }
        let at = self.put(Node::Data(sort, e.ps.clone(), args));
        binders.push(self.generic("x", at).0);
        let mut ty = self.put(Node::Universe(e.level));
        for var in binders.into_iter().rev() {
            let dom = self.vars[var.0 as usize].ty;
            ty = self.put(Node::Pi { dom, var, cod: ty });
        }
        Ok(ty)
    }

    /// 2.3b: the head of `v`, if `v` is a neutral whose head is a live variable of Δ (`Some`) or an assumed constant, which an
    /// opaque node stands for (`None`), under applications, projections and eliminators alone. What conversion compares
    /// along the spine is put into `parts`, each part with its type, in the spine's order. The outer `None`: `v` is no such
    /// neutral: a head of Γ, an extension application, what comes out of a subtype; a stuck J or derived definition, which the
    /// model keeps as nodes of their own; an argument under a head whose type the model does not know.
    fn inert_spine(
        &mut self,
        v: Val,
        parts: &mut Vec<Typed<Val>>,
        projections_only: &mut bool,
    ) -> Ask<Option<Option<VarId>>> {
        Ok(match self.node(v).clone() {
            Node::Var(x) if self.alive.contains(&x) => Some(Some(x)),
            Node::Opaque(_) => Some(None),
            Node::Proj(p, _) => self.inert_spine(p, parts, projections_only)?,
            Node::App(f, a) => {
                let Some(head) = self.inert_spine(f, parts, projections_only)? else {
                    return Ok(None);
                };
                *projections_only = false;
                let Some(fty) = self.type_of_neutral(f)? else {
                    return Ok(None);
                };
                let Node::Pi { dom, .. } = *self.node(fty) else {
                    return Ok(None);
                };
                let no_term = matches!(
                    self.node(dom),
                    Node::Interval | Node::Cofibrations | Node::Proofs(_)
                );
                if !no_term {
                    parts.push(Typed { value: a, ty: dom });
                }
                Some(head)
            }
            Node::Elim(e) => {
                let Some(head) = self.inert_spine(e.scrutinee, parts, projections_only)? else {
                    return Ok(None);
                };
                *projections_only = false;
                let ty = self.motive_type_value(&e, e.sort)?;
                parts.push(Typed {
                    value: e.motive,
                    ty,
                });
                for (sort, value) in &e.siblings {
                    let ty = self.motive_type_value(&e, *sort)?;
                    parts.push(Typed { value: *value, ty });
                }
                for (k, c) in self.listed_cons(&e).into_iter().enumerate() {
                    let ty = self.method_type_value(&e, c)?;
                    parts.push(Typed {
                        value: e.methods[k],
                        ty,
                    });
                }
                Some(head)
            }
            _ => None,
        })
    }

    /// The type of field k of `p : pty`, the earlier fields being p's own projections.
    fn field_type_at(&mut self, pty: Val, p: Val, k: usize) -> Ask<Option<Val>> {
        if let Node::Sigma(fields) = self.node(pty).clone() {
            let earlier: Vec<Val> = (0..k).map(|i| self.proj_value(p, i)).collect();
            return Ok(Some(self.sigma_field(&fields, &earlier)?));
        }
        let Node::Record(r, ps) = self.node(pty).clone() else {
            return Ok(None);
        };
        let base = self.params_of_record(r, &ps);
        let fields = self.records[r.0 as usize].fields.clone();
        let earlier: Vec<Val> = (0..k).map(|i| self.proj_value(p, i)).collect();
        Ok(Some(self.entry_type(&fields, &base, &earlier)?))
    }
}

// ---------------------------------------------------------------------------------------------
// Conversion: type-directed, with η at records, at the unit type and at functions
// ---------------------------------------------------------------------------------------------

/// What the comparison of two neutrals gives.
enum Neutrals {
    Differ,
    /// They convert, at this type, if the model knows it.
    Convert(Option<Val>),
}

impl Model {
    fn probe(&mut self, ty: Val) -> Val {
        self.generic("probe", ty).1
    }

    fn conv(&mut self, a: Val, b: Val, ty: Val) -> Ask<bool> {
        self.tick()?;
        if a == b {
            return Ok(true);
        }
        match self.node(ty).clone() {
            Node::Record(r, ps) => {
                let base = self.params_of_record(r, &ps);
                let fields = self.records[r.0 as usize].fields.clone();
                let mut earlier = Vec::new();
                for k in 0..fields.len() {
                    let (fa, fb) = (self.proj_value(a, k), self.proj_value(b, k));
                    let fty = self.entry_type(&fields, &base, &earlier)?;
                    if !self.conv(fa, fb, fty)? {
                        return Ok(false);
                    }
                    earlier.push(fa);
                }
                Ok(true)
            }
            Node::Pi { dom, var, cod, .. } => {
                let z = self.probe(dom);
                let (fa, fb) = (self.app_value(a, z)?, self.app_value(b, z)?);
                let cod = self.subst(cod, &[(var, z)])?;
                self.conv(fa, fb, cod)
            }
            Node::Sigma(fields) => {
                let mut earlier = Vec::new();
                for k in 0..fields.len() {
                    let (fa, fb) = (self.proj_value(a, k), self.proj_value(b, k));
                    let fty = self.sigma_field(&fields, &earlier)?;
                    if !self.conv(fa, fb, fty)? {
                        return Ok(false);
                    }
                    earlier.push(fa);
                }
                Ok(true)
            }
            Node::Unit(_) | Node::Proofs(_) => Ok(true),
            Node::Universe(_) => self.conv_types(a, b),
            Node::Interval => Ok(self.one_dimension(a, b)),
            Node::Cofibrations => {
                let (phi, psi) = (self.face_of(a), self.face_of(b));
                Ok(self.faces_are_one(phi, psi))
            }
            // η: two elements of an extension type convert if they do at fresh dimensions
            Node::Ext { dims, family, .. } => {
                let (map, fresh) = self.fresh_for(&dims);
                let (ea, eb) = (
                    self.ext_app_value(a, &fresh)?,
                    self.ext_app_value(b, &fresh)?,
                );
                let family = self.subst(family, &map)?;
                self.conv(ea, eb, family)
            }
            // η: two elements of a subtype convert if they do beneath
            Node::Sub { ty, .. } => {
                let (a, b) = (self.out_value(a)?, self.out_value(b)?);
                self.conv(a, b, ty)
            }
            Node::Meta(m) => self.halt(Halt::Waits(m)),
            Node::Data(s, ps, _) => match (self.node(a).clone(), self.node(b).clone()) {
                (Node::Con(c, mut xs), Node::Con(d, mut ys)) => {
                    if c != d {
                        return Ok(false);
                    }
                    let base = self.params_of_data(s, &ps);
                    let fields = self.cons[c.0 as usize].fields.clone();
                    // (a path constructor's dimensions stand after its fields)
                    let (rs, ss) = (xs.split_off(fields.len()), ys.split_off(fields.len()));
                    let dimensions = rs.iter().zip(&ss).all(|(r, s)| self.one_dimension(*r, *s));
                    Ok(dimensions && self.conv_along(&fields, &base, &xs, &ys)?)
                }
                _ => self.conv_neutral_or_not(a, b),
            },
            _ => self.conv_neutral_or_not(a, b),
        }
    }

    /// Whether two dimensions are one: both in normal form, so 0, 1 or a variable.
    fn one_dimension(&self, r: Val, s: Val) -> bool {
        match (self.node(r), self.node(s)) {
            (Node::Dim(a), Node::Dim(b)) => a == b,
            (Node::Var(i), Node::Var(j)) => i == j,
            _ => false,
        }
    }

    /// A cofibration's value as a face.
    fn face_of(&mut self, phi: Val) -> Face {
        match *self.node(phi) {
            Node::Cof(face) => face,
            Node::Var(x) => self.face_of_a_variable(x),
            _ => panic!("a cofibration is a face or a variable"),
        }
    }

    /// Fresh dimensions for these binders: the substitution, and the dimensions.
    fn fresh_for(&mut self, dims: &[VarId]) -> (Vec<(VarId, Val)>, Vec<Val>) {
        let interval = self.interval();
        let fresh: Vec<Val> = dims.iter().map(|_| self.probe(interval)).collect();
        (
            dims.iter().copied().zip(fresh.iter().copied()).collect(),
            fresh,
        )
    }

    /// Runs `f` under each disjunct of a face in turn, the context restricted to it; all must say yes.
    fn under_each_disjunct(
        &mut self,
        face: Face,
        f: &mut dyn FnMut(&mut Model) -> Ask<bool>,
    ) -> Ask<bool> {
        for disjunct in self.disjuncts(face).clone() {
            let before = self.restricted.clone();
            let more = self.as_a_substitution(&disjunct);
            let answer = self.restrict(more).and_then(|()| f(self));
            self.restricted = before;
            if !answer? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Two lists of values along one declared telescope.
    fn conv_along(
        &mut self,
        tele: &[VarId],
