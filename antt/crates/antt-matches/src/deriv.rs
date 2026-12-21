





















































                &self.0
                Step::Conflict(_) => (73, None),
                Step::Cycle(_) => (74, None),
                Step::Heads(_) => (77, None),
                Step::OneElement(_) => (71, None),
                Step::Opening(_) => (82, None),
                Step::Record(_) => (72, None),
                Step::Solution(it) => (79, Some((it.parts().by, it.parts().side))),
            .collect()
            .map(|step| match step {
            /// What the emitting code reads.
            a,
            by,
            frame,
            p.value = witnessed.witness();
            pub fn parts(&self) -> &$parts<T> {
            q,
            rebound,
            side,
            Step::Conflict(_) | Step::Cycle(_) => &[],
            Step::Conflict(x) => &x.parts().frame,
            Step::Cycle(x) => &x.parts().frame,
            Step::Heads(x) => &x.parts().frame,
            Step::Heads(x) => &x.parts().rebound,
            Step::OneElement(x) => &x.parts().frame,
            Step::OneElement(x) => &x.parts().rebound,
            Step::Opening(x) => &x.parts().frame,
            Step::Opening(x) => &x.parts().rebound,
            Step::Record(x) => &x.parts().frame,
            Step::Record(x) => &x.parts().rebound,
            Step::Solution(x) => &x.parts().frame,
            Step::Solution(x) => &x.parts().rebound,
            Subject::Type(ty) => ty,
            Subject::Value(t) => t.value,
            ty: ty.subject().ty(),
            w: other.of().before(),
            witness: other.witness(),
            }
            })
        $(#[$doc])*
        (entries.filter(|e| !self.0.kept.contains(&e.key())).cloned()).collect()
        (steps.iter())
        /// The other side is shut: w stays the variable in question.
        /// The scrutinee's side.
        /// The state that section 7 leaves: the subtree's.
        /// The steps taken, the refuting one last.
        /// The steps, in the order in which they were taken.
        /// The target's side; none where it IS a field of this case, which 7.6 never makes a candidate.
        /// x hangs past w.
        by: SolvedBy,
        Conflict(parts)
        Cycle(parts)
        debug_assert!(ty.before() == other.of().before(), "two yeses about one w");
        for (p, witnessed) in parts.data.ps.iter_mut().zip(&parameters) {
        frame: Frame<T>,
        frame: Frame<T>,
        hangs: HangsPast<T>,
        Heads(parts)
        impl<T: Types> $name<T> {
        left_out: Vec<Witnessed<T>>,
        let (Outcome::Yes { steps, .. } | Outcome::Refuted { steps }) = self;
        let _ = (by, stays);
        let _ = (stays, left_out);
        let _ = (stays, passed_over);
        let _ = stays;
        let _ = stays;
        let _ = stays;
        let _ = stays;
        let _ = stays;
        let a = match other.of().subject() {
        let entries = self.0.frame.xi.iter();
        match self {
        match self {
        matches!(self, Step::Conflict(_) | Step::Cycle(_))
        mut q: EquationAt<T>,
        one: OneElement<T>,
        OneElementStep(OneElementParts { q, frame, rebound })
        Opening(parts)
        other: Witnessed<T>,
        pub struct $name<T: Types>($parts<T>);
        q.equation.ty = one.ty();
        q: EquationAt<T>,
        rebound: Vec<Entry<T>>,
        rebound: Vec<Entry<T>>,
        Rec(parts)
        RecordStep(parts)
        scrutinee: Shut<T>,
        shut: Shut<T>,
        side: Side,
        Solution(SolutionParts {
        Split(parts)
        Split(SplitParts { kept, ..self.0 })
        state: Box<State<T>>,
        stays: AllStay<T>,
        stays: AllStay<T>,
        steps: Vec<Step<T>>,
        steps: Vec<Step<T>>,
        target: Option<Shut<T>>,
        ty: LivesBefore<T>,
        }
        }
        }
        }
        })
        };
    ($(#[$doc:meta])* $name:ident($parts:ident)) => {
    ) -> Self {
    ) -> Self {
    /// 11.5, 1: each parameter lives before e₀, with its witness (17.3, 4).
    /// 11.5, 3: the type of each entry of Δ₂ that stays lives before e₀; before y at an empty reach.
    /// 7.1.
    /// 7.12: the layers of c that the step takes at once. Then b̄ and ā are what lies beneath them all.
    /// 7.2.
    /// 7.2a: its place is bare, and the field that the place holds has been opened. Neither side is read.
    /// 7.2b: no step above has fired, and each side is shut.
    /// 7.3: c is a constructor of an indexed family. Then q̄'' is one equation, between the free fields, or none.
    /// 7.4, conflict. It refutes: it is the last step, and has no *rest*.
    /// 7.4, cycle. It refutes likewise.
    /// 7.5 and 7.6 at a record type: a premise "x lives before w" said no, and that no holds at every instance.
    /// 7.5 and 7.6, by 7.9.
    /// 7.7.
    /// 8.2.
    /// [`crate::sem::Declared::rests_on`]: ŷ_k is y_k carried forward along those positions'
    /// `ap(u, q₁, q₂)`, which the state has for q.
    /// `elim_X {ℓ̄ κ} ps (λ ȳ x'. Π Σ°. (q̄ : ȳ ≃ ē[ρ]) → Π Δ₂[x̂/x]. G[x̂/x]) m̄ ē x Σ refl̄ Δ₂`.
    /// `ind y` (11.6): each hypothesis is an entry, straight after its field.
    /// `q̄ : ū ≃ ē[Σ°]`.
    /// `q̄ : ȳ ≃ ē[ρ]`.
    /// `rec y` (11.7):
    /// `Unreachable`, clones it before it hands the state to [`crate::unify::equations`].)
    /// `X.rec_below {ℓ̄ κ} ps P (λ ȳ y' H. λ Σ° q̄ Δ₂. rest) ē y Σ refl̄ Δ₂`.
    /// `Y.ap_c ps_Y b̄ ā q̄''`, which the state has for q.
    /// `Δ₂[x̂_c/x]`: the movable entries under their new binders, less those that are kept.
    /// `Δ₂[ρ, ŷ]` under its new binders.
    /// A plain split (5.1). The kernel's method binds a hypothesis for each recursive field all the
    /// A solution `w ≔ a` (7.9), of Field (7.5) or of Binder (7.6): J where w is on the scrutinee's
    /// A split (5.1), an absurd one (4.8) and an `ind` node (11.6) among them:
    /// a', the witness (17.1): what the J is stated at, and what the state has for w.
    /// a, as the other side has it.
    /// All its fields, as the head form gave them.
    /// An opening (8.1), in the tree or in the equations (8.2): a β-redex at a stated type.
    /// As a split's: y for x, the reach, Δ₂ and G as they stood; its `form` is not read. **It is made
    /// Binder.
    /// bound, and [`crate::lower::motive`] takes a [`Split`].
    /// b̄, the fields of the target's side.
    /// c's cube, at a path constructor.
    /// c, the head constructor of both sides.
    /// c.
    /// c.
    /// entries of the state (9.8).
    /// equations (5.1, 9.2). The emitting code asks neither a sort nor a declaration, so
    /// facts of Y's declaration.
    /// Field: w is a field of the case, on the target's side.
    /// first,** with 11.5's tokens: H's type is `X.Below ps P ȳ y'`, so P is wanted before H can be
    /// form, whose parts are `fields` and the components' types.
    /// G, before the rule.
    /// H, straight after y'.
    /// hands it on into [`crate::state::Recursion::block`].
    /// Heads (7.7): `Y.no_confusion ps_Y (Π Ξ. G) v u q (λ q̄'' α. J' … (λ Ξ. rest) q α) Ξ`.
    /// How many fields it has.
    /// in the state (17.3, 2); T lives before w; the other side lives before w, or does but for Σ°,
    /// is one for every recursive field at every split; at a plain split they are bound and are no
    /// It has no token of its own: 11.5's premises are those of the [`Split`] that it holds.
    /// It is the q₂ of a Record step at three fields or more, the rest of the later fields: its parent chose (7.0).
    /// Its value.
    /// less what the step leaves out (6.3). The rule's term has the type `Π Ξ. G` and is applied to
    /// No equation is left.
    /// One element (7.1): `J T v (λ _ q'. Π Ξ[q'/q]. G[q'/q]) (λ Ξ. rest) u q Ξ`.
    /// over lives before x.
    /// parts are `fields` and `tele`, and `by`.
    /// Plain, or `ind`.
    /// Premise: the type of what stays lives before q (15.2). The guard is T's head form, whose
    /// Premise: the type of what stays lives before q (15.2). The guard is three head forms and two
    /// Premise: the type of what stays lives before q (15.2). The guard is three head forms.
    /// Premise: the type of what stays lives before x (15.2). That T is a record type is a head
    /// Premises, as 7.5 and 7.6 order them (the wall is a matter of positions, and has no token):
    /// Premises: T has one element (the guard); the type of what stays lives before q (15.2).
    /// Premises: the type of every variable of Δ₂ that stays lives before x, or before e₀ at a node
    /// Premises: the type of what stays lives before q (15.2); each field that the search passed
    /// ps_Y, each with its type.
    /// q̄'', one for each field: they stand where q stood.
    /// q₁, and q₂ unless one field was left: they stand where q stood.
    /// r's projections, and the emitting code asks no head form. Empty with two fields or fewer.
    /// r: that field's number among the recursive fields, for `.(2r+1)` and `.(2r)` (9.6).
    /// Record (7.2): one field and the rest.
    /// Refute by conflict (7.4): `Y.no_confusion ps_Y (Π Ξ. G) v u q Ξ`.
    /// Refute by cycle (7.4): `Y.rec_below {ℓ̄ κ'} ps_Y P F x q Ξ`.
    /// same; it is no entry of the state (9.8).
    /// side, J' where it is on the target's.
    /// T is a data type is a head form; that G is a Kan type is the frame's level.
    /// T's head form.
    /// T's head form.
    /// T's head form.
    /// T.
    /// The block's members, at a node of a block of functions (11.9): whoever makes the node's record
    /// The calls that the node serves, which leave S (11.3, 4).
    /// The case is closed by 7.4's term. (Whoever wants the label at the case, for 4.9's
    /// The components c̄, in field order: they stand where x stood.
    /// the cubes of origin (c) that stand at no place ([`Cube::places`] is `[None]`), in Δ's order.
    /// The declared position of the field through which the way goes on.
    /// The entries that y's indices name ([`crate::state::Recursion::pinned`]).
    /// The equation in hand, at a record type.
    /// The equation in hand.
    /// The equation in hand.
    /// The equation in hand.
    /// The equation in hand. Its T is the type that has one element.
    /// The equation in hand. q is left out of Ξ: the J binds it by itself.
    /// The fields of T's OWN head form: at a q₂ of an earlier Record step, L's own.
    /// The fields of the head form of this step's own L, the later fields as one type: `⟨b , r⟩` wants
    /// The head constructor of the target's side, then of the scrutinee's: two different ones.
    /// The head form of x's type. At a node with a reach, `ps` is its witness (17.3, 4).
    /// The hypotheses: for each, the position of its field, straight after which it is bound. There
    /// The layer's head constructor.
    /// The level of each index's type: "an `Id T a b` has T's level", which joins into κ (9.5).
    /// The new binder of each entry that is kept, with the old one, which the method names in its stead (5.4).
    /// The node's number in the state's records.
    /// The pattern, one place for each index.
    /// The positions of those that the pattern does not hold.
    /// The reach Σ as it stood, in order (11.5): empty at a plain split.
    /// The record's fields.
    /// The same split, whose term does not bind `kept` again (5.4).
    /// The side on which w stands.
    /// The side that IS the live variable x.
    /// The steps that the equations of each case so far have taken, but for the cases whose cube was put behind them (14.2).
    /// The term.
    /// The way from the other side t down to x, outermost layer first: what the search saw.
    /// Their types.
    /// Those of them that the term does not bind again (5.4).
    /// w.
    /// what stays (15.2); what is left out (6.3), each type with its witness, which the step has put
    /// What the term binds again of Δ₂.
    /// Whether the step refutes the case (5.3).
    /// Which step.
    /// Which steps were taken.
    /// whoever makes the record fills both.
    /// Whose body.
    /// with a reach (15.2; 11.5, 3); at such a node, each parameter lives before e₀ (11.5, 1). That
    /// with its witness. **w IS `other`'s `before`, a its subject, T `ty`'s.**
    /// x, the variable that is opened.
    /// x.
    /// x.
    /// y'.
    /// Y.
    /// ā, the fields of the scrutinee's side.
    /// ē, each with its type.
    /// ī, of the equation's type.
    /// ī, where T is an indexed family or `no_confusion` is not derived for it (7.3).
    /// ȳ.
    /// Δc: the fields, in order.
    /// Δᵍ, as it stands at the leaf (15.4): the variables with [`crate::state::Role::BroughtIn`], and
    /// Δ₂'s movable entries as they stood, and G.
    /// κ₀, where `G : Type κ₀`: that there is one is the premise "G is a Kan type" (15.4).
    /// Ξ and G.
    /// Ξ and G.
    /// Ξ and G.
    /// Ξ and G.
    /// Ξ and G.
    /// Ξ and G.
    /// Ξ as it stood before the rule, in order: every movable entry after the variable in hand,
    /// Ξ as it stood, and G, before the step.
    /// Ξ under its new binders.
    /// Ξ under its new binders.
    /// Ξ under its new binders.
    /// Ξ under its new binders.
    /// Ξ under its new binders: what `λ Ξ. rest` binds.
    /// Ξ under its new binders; nothing at a step that refutes.
    /// Ξ, which is every movable entry after x: nothing is left out of an opening (8.2, 2); and G.
    /// Ξ.
    /// Σ, by its keys, in Δ's order; it can be empty.
    /// Σ°, the reach's copy.
    /// Σ°.
    /// ℓ_Y, where the type stands in `Type ℓ_Y` (9.5).
    /// ℓ̄.
    AtAnOpenedPlace,
    Binder,
    BySides {
    Conflict(Conflict<T>),
    Conflict(ConflictParts)
    Cycle(Cycle<T>),
    Cycle(CycleParts)
    Field,
    Heads(Heads<T>),
    Heads(HeadsParts)
    Ind,
    OneElement(OneElementStep<T>),
    OneElementStep(OneElementParts)
    Opening(Opening<T>),
    Opening(OpeningParts)
    PassedOn {
    Plain,
    pub a: T::V,
    pub after: Vec<Entry<T>>,
    pub after: Vec<Entry<T>>,
    pub ap: Emitted<T>,
    pub ap: Emitted<T>,
    pub at: Split<T>,
    pub below: Bound<T>,
    pub block: Option<Rc<Vec<Member<T>>>>,
    pub brought_in: Vec<Entry<T>>,
    pub by: SolvedBy,
    pub clause: ClauseId,
    pub components: Vec<Bound<T>>,
    pub con: T::Con,
    pub con: T::Con,
    pub con: T::Con,
    pub con: T::Con,
    pub copies: Vec<Entry<T>>,
    pub copies: Vec<Entry<T>>,
    pub cube: Option<Cube<T>>,
    pub data: DataHead<T>,
    pub data: DataHead<T>,
    pub data: DataHead<T>,
    pub data: DataHead<T>,
    pub equations: Vec<EquationAt<T>>,
    pub equations: Vec<EquationAt<T>>,
    pub fields: usize,
    pub fields: Vec<Bound<T>>,
    pub fields: Vec<T::Field>,
    pub fields: Vec<T::Field>,
    pub fields: Vec<Typed<T::V>>,
    pub fn bound_again(&self) -> Vec<Entry<T>> {
    pub fn frame(&self) -> &Frame<T> {
    pub fn keeping(self, kept: Vec<T::Var>) -> Self {
    pub fn new(
    pub fn new(
    pub fn new(by: Apart<T>, stays: AllStay<T>, parts: RecordParts<T>) -> Self {
    pub fn new(parts: RecParts<T>) -> Self {
    pub fn new(stays: AllStay<T>, parameters: Vec<Witnessed<T>>, mut parts: SplitParts<T>) -> Self {
    pub fn new(stays: AllStay<T>, parts: ConflictParts<T>) -> Self {
    pub fn new(stays: AllStay<T>, parts: HeadsParts<T>) -> Self {
    pub fn new(stays: AllStay<T>, parts: OpeningParts<T>) -> Self {
    pub fn new(stays: AllStay<T>, passed_over: Vec<LivesBefore<T>>, parts: CycleParts<T>) -> Self {
    pub fn rebound(&self) -> &[Entry<T>] {
    pub fn refutes(&self) -> bool {
    pub fn taken(&self) -> Vec<Taken> {
    pub form: SplitForm,
    pub frame: Frame<T>,
    pub frame: Frame<T>,
    pub frame: Frame<T>,
    pub frame: Frame<T>,
    pub frame: Frame<T>,
    pub frame: Frame<T>,
    pub frame: Frame<T>,
    pub frame: Frame<T>,
    pub free: Vec<usize>,
    pub goal: T::V,
    pub goal_level: T::Lv,
    pub heads: (T::Con, T::Con),
    pub hypotheses: Vec<(usize, Bound<T>)>,
    pub index_levels: Vec<T::Lv>,
    pub index_variables: Vec<Bound<T>>,
    pub indices: Option<Vec<T::V>>,
    pub indices: Vec<T::V>,
    pub indices: Vec<Typed<T::V>>,
    pub invertible: Option<Invertible<T>>,
    pub kept: Vec<(T::Var, T::Var)>,
    pub kept: Vec<T::Var>,
    pub later: Vec<T::Field>,
    pub layers: Option<crate::sem::Layers<T>>,
    pub level: T::Lv,
    pub levels: Vec<T::Lv>,
    pub node: NodeId,
    pub nth: usize,
    pub parameters: Vec<Witnessed<T>>,
    pub parts: Vec<EquationAt<T>>,
    pub parts: Vec<EquationAt<T>>,
    pub path: Vec<CycleLayer<T>>,
    pub pattern: Vec<crate::sem::Place<T>>,
    pub pinned: Vec<T::Var>,
    pub position: usize,
    pub ps: Vec<Typed<T::V>>,
    pub q: EquationAt<T>,
    pub q: EquationAt<T>,
    pub q: EquationAt<T>,
    pub q: EquationAt<T>,
    pub q: EquationAt<T>,
    pub q: EquationAt<T>,
    pub reach: Vec<Entry<T>>,
    pub reach: Vec<T::Var>,
    pub rebound: Vec<Entry<T>>,
    pub rebound: Vec<Entry<T>>,
    pub rebound: Vec<Entry<T>>,
    pub rebound: Vec<Entry<T>>,
    pub rebound: Vec<Entry<T>>,
    pub rests_on: Vec<Vec<usize>>,
    pub scrutinee: Bound<T>,
    pub scrutinee_fields: Vec<Typed<T::V>>,
    pub serves: Vec<Served<T>>,
    pub side: Side,
    pub side: Side,
    pub sort: T::Sort,
    pub stays: AllStay<T>,
    pub taken: std::cell::RefCell<Vec<(T::Con, Vec<Taken>)>>,
    pub target_fields: Vec<Typed<T::V>>,
    pub tele: Tele<T>,
    pub tm: T::Tm,
    pub ty: T::V,
    pub value: T::V,
    pub w: T::Var,
    pub witness: T::V,
    pub x: Bound<T>,
    pub x: Bound<T>,
    pub x: T::Var,
    pub xi: Vec<Entry<T>>,
    Rec(RecParts)
    Record(RecordStep<T>),
    RecordStep(RecordParts)
    Refuted {
    Solution(Solution<T>),
    Solution(SolutionParts)
    Split(SplitParts)
    TheRestOfARecord,
    Yes {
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
    },
    },
    },
    },
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// Copyright 2026 Anthropic PBC
// Section 7: the steps
// Sections 5, 9 and 11: the nodes
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! "A step of a derivation is a struct whose only constructor takes the tokens of its premises, and
//! **How it is used.** A variable ends with the [`crate::sem::Sem::scope`] in which it was made, so
//! **The form of every record.** A record `X` is a sealed wrapper round a plain struct `XParts` whose
//! [`crate::elim`]) makes these records, and [`crate::lower`] reads them and picks nothing.
//! a case, [`crate::unify::equations`] takes the equations one by one and gives back the new state
//! asked about cannot be changed afterward either.
//! Each record holds what its rule's term needs (7.1 to 7.9, 8.1, 5.1, 11.6, 11.7, 9.7). What a
//! emitting code in a scope of its own, and stands in no record.
//! fields are public. Anyone can make an `XParts`; only `X`'s constructor, here, makes an `X`, and it
//! motive binds for itself (w' and q' of 7.9, α of 7.2 and 7.7, the ȳ and x' of 5.1) is made by the
//! nothing is emitted after the fact from a finished tree. The driver recurses. Inside one scope for
//! So the deciding code ([`crate::unify`], [`crate::tree`], [`crate::split`], [`crate::rec`],
//! state that it leaves, to build its own term while its variables are alive. A refuted case has the
//! steps round that term, the last step innermost. So a step is enough, with the term *rest* of the
//! steps taken so far and the refuting one last, and no *rest*.
//! takes its data out of them … The emitting code takes derivation steps and nothing else" (19.3).
//! The derivation as data: the seam between the code that decides and the code that emits.
//! wants the tokens. The emitting code takes `&X` and reads `x.parts()`: a shared loan, so what was
//! with the steps; the subtree beneath is built to a term; then [`crate::lower::steps()`] wraps the
/// [`crate::rec::place`], which alone knows why the reach starts where it does, and refuses there; spent
/// A constructor of an indexed family whose declared indices are a pattern over its own fields (7.3), at an instance.
/// A layer of 7.4's `C[z]`, which is t with z at the position that the search found, and there alone:
/// A leaf (9.7): the term is the body's, applied to Δᵍ where 3.8's rider brought one in. It has no
/// A step of a case's equations (7.0), or an opening among them (8.2).
/// A term that the deciding code needed as a value: the state goes through `[ap(…)/q]` (7.2, 7.7),
/// bind it** (9.4), which is the order of the case's state. It has no premise, and so no seal.
/// by [`crate::split::split`] (an `ind` node) or by `rec::node` (a `rec` node) in [`Split::new`].
/// Declares a record: the sealed wrapper round its parts, with the one reader.
/// premise of this crate's, and so no seal.
/// so every layer brings all its fields.
/// so the `ap` is emitted before its step is made, and the step's term uses the same one.
/// The head form of a data type, with the type's own level (2.2, 9.5).
/// The outcome of a case's equations (5.3). *Stuck* is a refusal, and no outcome.
/// The start of a case (5.2, 11.6, 14.2): what the method's λs bind, **in the order in which they
/// two are matters of the derivation so far and of a declaration, and have no token.
/// What 11.3 to 11.5 found for a recursion node, with the yeses of 11.5's premises: made by
/// What 11.7's term needs.
/// What 5.1's and 11.6's motive and elimination need.
/// What 7.1's term needs.
/// What 7.2's term needs.
/// What 7.7's term needs.
/// What 7.9's term needs.
/// What 8.1's term needs.
/// What every rule that binds again has in hand (7.0, 9.3, 9.5): Ξ as it stood, and the goal.
/// What the conflict's term needs.
/// What the cycle's term needs.
/// Whether a split is also a recursion node (11.4, 11.6).
/// Which step it is ([`Outcome::taken`]): the number of its section, and at a solution by what and on which side.
/// Which step solved (7.5, 7.6).
/// Why an equation at a record type is taken apart, and not solved whole (7.0): the second half of Record's guard. The first
impl<T: Types> Conflict<T> {
impl<T: Types> Cycle<T> {
impl<T: Types> Heads<T> {
impl<T: Types> OneElementStep<T> {
impl<T: Types> Opening<T> {
impl<T: Types> Outcome<T> {
impl<T: Types> Rec<T> {
impl<T: Types> RecordStep<T> {
impl<T: Types> Solution<T> {
impl<T: Types> Split<T> {
impl<T: Types> Step<T> {
macro_rules! sealed {
pub enum Apart<T: Types> {
pub enum Outcome<T: Types> {
pub enum SolvedBy {
pub enum SplitForm {
pub enum Step<T: Types> {
pub struct CaseStart<T: Types> {
pub struct ConflictParts<T: Types> {
pub struct CycleLayer<T: Types> {
pub struct CycleParts<T: Types> {
pub struct DataHead<T: Types> {
pub struct Emitted<T: Types> {
pub struct Frame<T: Types> {
pub struct HeadsParts<T: Types> {
pub struct Invertible<T: Types> {
pub struct LeafAt<T: Types> {
pub struct NodeAt<T: Types> {
pub struct OneElementParts<T: Types> {
pub struct OpeningParts<T: Types> {
pub struct RecordParts<T: Types> {
pub struct RecParts<T: Types> {
pub struct SolutionParts<T: Types> {
pub struct SplitParts<T: Types> {
pub type Taken = (u8, Option<(SolvedBy, Side)>);
sealed! {
sealed! {
sealed! {
sealed! {
sealed! {
sealed! {
sealed! {
sealed! {
sealed! {
use crate::judge::{AllStay, HangsPast, LivesBefore, OneElement, Shut, Witnessed};
use crate::sem::{Bound, Side, Subject, Tele, Typed, Types};
use crate::state::{Cube, Entry, EquationAt, Member, NodeId, Served, State};
use crate::text::ClauseId;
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
}
}
}
}
}
}
}
}
}
