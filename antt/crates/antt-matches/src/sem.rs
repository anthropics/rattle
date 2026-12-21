// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The seal: the trait [`Sem`], and the plain data that crosses it (sections 2 and 19).
//!
//! Everything that this crate learns of a core term, it learns by an operation of [`Sem`]. The
//! operations come in five kinds: the judgments (19.2), which answer; the constructions (19.4),
//! which build values from values and answer nothing; the declared facts (19.5), which are data
//! with no term in them; the builders (19.6), which write a term that nobody here can read; and
//! [`Sem::first_stop`] (19.7).
//!
//! **The operations of section 13 and of 20.7** are all provided. They serve two checks of antt's own work, neither of which
//! refuses a text ([`crate::statement`]): [`Sem::states_clauses`] and [`Sem::tests_leaves`] say which is made;
//! [`Sem::apart`], [`Sem::the_function`], [`Sem::read_opaque`], [`Sem::put_in`], [`Sem::to_confirm`] and [`Sem::silent`] are asked only
//! where one is. [`Sem::read_the_block`] alone is of the language.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::judge::Key;
use crate::state::Nodes;
use crate::stop::{Stop, Stopped};
use crate::text::{ClauseId, FieldLabel, FunctionId, Kids, PatPlace, PatVar};
use crate::why::{FailedOf, WhyEntry};

/// What an operation that can stop gives back (19.7). The only use of a [`Stop`] is `?`.
pub type Ask<T> = Result<T, Stop>;

/// A value with its type (2.1: the deciding code holds a core term only so).
#[derive(Clone, Copy)]
pub struct Typed<V> {
    /// The value.
    pub value: V,
    /// Its type, a value too.
    pub ty: V,
}

impl<V: Copy> Typed<V> {
    /// A type as a value with its type, where what is told of a question wants one: it stands as its own
    /// type.
    pub fn a_type(ty: V) -> Typed<V> {
        Typed { value: ty, ty }
    }
}

/// What a question of dependence is asked of (6.2): a type, or a value with its type.
#[derive(Clone, Copy)]
pub enum Subject<V> {
    /// "A lives before w": one conversion, of types.
    Type(V),
    /// "t : A lives before w": the type's conversion, then the value's.
    Value(Typed<V>),
}

impl<V: Copy> Subject<V> {
    /// The type that 6.2 asks first: the subject itself, or the value's type.
    pub fn ty(&self) -> V {
        match *self {
            Subject::Type(ty) => ty,
            Subject::Value(t) => t.ty,
        }
    }
}

/// The family of types that cross the interface (19.1): the associated types alone.
///
/// Every DATA type of this crate is generic over the family; every FUNCTION is generic over
/// [`Sem`], and takes data at `S::T`. The two are apart because the real implementation of [`Sem`]
/// holds the elaborator on loan, and so has a lifetime that is shorter wherever the elaborator calls
/// back from inside a body (19.8): a `Nodes<Judge<'e>>` could not be handed to a `Judge<'s>`. A
/// family is implemented by a marker that holds no loan, and both have the same one. The seal holds:
/// parametricity is over these types.
pub trait Types {
    /// A value. No `Eq`, `Ord`, `Hash`, `Debug`, `Display` or `'static`: each would read a spelling
    /// (19.1, "Why not even `Eq` or `Debug`").
    type V: Copy;
    /// A face: a cofibration (14.1).
    type Cof: Copy;
    /// A declared data type.
    type Sort: Copy + Eq;
    /// A declared constructor.
    type Con: Copy + Eq;
    /// A declared record type.
    type Record: Copy + Eq;
    /// A field of a record type.
    type Field: Copy + Eq;
    /// A metavariable: only to be put into `WaitsOn` (18.3).
    type Meta: Copy;
    /// A span of text.
    type At: Copy;
    /// A value under one binder.
    type Clo: Copy;
    /// A level.
    type Lv: Copy;
    /// An emitted term (19.6): made, never read.
    type Tm: Clone;
    /// The identity of a binder that this crate itself made, by [`Sem::fresh`],
    /// [`Sem::fresh_dims`] or [`Sem::copy`]. A variable of Γ has none (3.2, 19.2). Where a match
    /// stands inside another's body (section 12), the outer match's binders are of Γ⁺: it is the
    /// implementation that starts the inner match, and it answers for them as for Γ.
    type Var: Copy + Eq;
    /// Which limit was met: only to be put into `Limit` (18.3).
    type Limit: Copy;
    /// The kernel's refusal, whole: only to be put into `KernelRefused` (18.4).
    type Kernel;
}

/// The interface between this crate and the one file that sees a term (19.1).
///
/// Every answer must be invariant under conversion of the arguments, and every yes preserved by
/// substitution (2.9, 19.2). All the judgments are read-only: none solves a metavariable (16.4).
/// After the first stop of a match, every operation that returns an [`Ask`] stops again (19.7).
pub trait Sem: Sized {
    /// The family of its types.
    type T: Types;
    /// The context's clone, for a refusal (18.2). It stands off the family, since the real one
    /// names a lifetime that the place where the elaborator keeps a [`Nodes`] does not have. Only a
    /// [`crate::why::Failed`] holds one.
    type Here: Clone;

    // ---- 19.2: the judgments

    /// The head form of a type (2.2), answered plainly. Blocked on a metavariable, it stops with "waits"
    /// (2.11). **The deciding code cannot ask this:** it wants a [`Key`]. [`crate::judge::formed`] asks it
    /// and refuses at *none*, which is 2.2's rule; [`crate::judge::type_head_or_none`] is for the places
    /// that 2.2 excepts by name.
    fn type_head_plainly(&mut self, ty: V<Self>, key: Key) -> Ask<TypeHead<Self::T>>;
    /// The head form of an element at its type (2.3), answered plainly. The finder of a variable is complete: every
    /// live variable of Δ at a type that converts is tried by conversion (19.2). **`Variable` and
    /// `Component` mean something only at a type with more than one element** (2.3's last line): at a
    /// type with one, which of its spellings is in hand decides the answer. **So the deciding code cannot
    /// ask this:** it wants a [`Key`], which module `judge` alone can make, and
    /// [`crate::judge::value_head`] takes the type out of a token that says "more than one element".
    fn value_head_plainly(&mut self, v: Typed<V<Self>>, key: Key) -> Ask<ValueHead<Self::T>>;
    /// 2.3b's head form, `ne x s̄`, answered plainly: see [`Neutral`]. `None`: the value is no such neutral, and stays
    /// *other*. It is asked of a value of which [`Sem::value_head_plainly`] has just said [`ValueHead::Other`], at a type with
    /// more than one element, firm or not, and by two wrappers of module `judge` alone: [`crate::judge::value_head_for_hanging`],
    /// for 2.3c's reading, and the one for 2.3e's parts. So the typing of a spine's parts is paid for only in those two
    /// readings, and no other caller sees the form. A metavariable at the head stops with "waits" (2.11).
    fn neutral_plainly(&mut self, v: Typed<V<Self>>, key: Key) -> Ask<Option<Neutral<Self::T>>>;
    /// Whether a type **that has no head form** is an inert neutral (2.3b): its head a live variable of Δ or an assumed
    /// constant, and no frame in its spine that can fire on any head. It is asked of a type of which
    /// [`Sem::type_head_plainly`] has just said [`TypeHead::Stuck`]. The yes is kept by conversion and by σ; the no is not,
    /// and only stops a reading (2.9). Wrapped by [`crate::judge::firm`] and [`crate::judge::no_eta`].
    fn type_is_inert_plainly(&mut self, ty: V<Self>, key: Key) -> Ask<bool>;
    /// `a ≡ b : ty` (2.4), answered plainly. Deciding code calls [`crate::judge::converts`], whose
    /// answers are the tokens that a step's constructor takes (19.3, "Who makes a token").
    fn converts_plainly(&mut self, a: V<Self>, b: V<Self>, ty: V<Self>) -> Ask<bool>;
    /// `A ≡ B type` (2.4), answered plainly; wrapped by [`crate::judge::types_convert`].
    fn types_convert_plainly(&mut self, a: V<Self>, b: V<Self>) -> Ask<bool>;
    /// The sort of a type (2.5): Kan with its level, or a pretype; never which pretype.
    fn sort(&mut self, ty: V<Self>) -> Ask<SortOf<Lv<Self>>>;
    /// Two fresh variables of `ty` convert (2.6), answered plainly; wrapped by
    /// [`crate::judge::one_element`].
    fn one_element_plainly(&mut self, ty: V<Self>) -> Ask<bool>;
    /// `big ⊔ small` normalizes to `big` (2.5): the one judgment on levels. Its no may only refuse (2.9).
    fn lv_absorbs(&mut self, big: Lv<Self>, small: Lv<Self>) -> Ask<bool>;
    /// Two dimensions are equal, in the context as it is restricted. Section 2 has no row for it;
    /// 11.8, 3 compares every column of a call, a dimension's too (15.3's third example).
    fn dims_equal(&mut self, a: V<Self>, b: V<Self>) -> Ask<bool>;
    /// 6.4: a fast yes. `true` says that `v` mentions no variable of `seg`, so that the conversion
    /// of `v` with its copy would hold; `false` says nothing. Its `false` hangs on a spelling, so the
    /// deciding code must not have it (2.1, 6.5): it wants a [`Key`], which only [`crate::judge`] can
    /// make, and the implementation only receives. ([`crate::depend::spelled_among`] reads it, and decides nothing.)
    fn surely_free_of(&mut self, v: V<Self>, seg: &Segment<Self::T>, key: Key) -> bool;

    /// 6.2: while a value is compared with its copy, or with the value that is to stand for it, two elements of an empty type are
    /// told apart, since a term that names one cannot be written without it.
    fn compares_with_a_copy(&mut self, _does: bool) {}

    /// 11.3: whether this is the run in which a call may keep a place. It is asked only where the text allows one to.
    fn a_call_may_keep(&mut self) -> bool {
        false
    }

    // ---- 19.4: constructions. Binders and scopes

    /// A new binder in the context, at a type: its identity, and itself as a value.
    fn fresh(&mut self, ty: V<Self>, hint: Hint<Self::T>) -> (Var<Self>, V<Self>);
    /// New dimensions in the context: one for each hint.
    fn fresh_dims(&mut self, hints: &[Hint<Self::T>]) -> Vec<(Var<Self>, V<Self>)>;
    /// What `f` binds or assumes ends with `f`.
    fn scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R;
    /// Restricts the context to a face, for a face check (14.5) or to compute with the value there (14.1). `false`: the face cannot hold here;
    /// then NOTHING is asked under it: the check holds emptily, and the value stays as it is. It picks no road: a face that is
    /// false stays false at every instance, and one that turns false at an instance only drops a
    /// check that had passed at the base. The face is one disjunct: the crate visits each (14.9), and
    /// a disjunction handed over here is a fault.
    fn assume(&mut self, face: Cof<Self>) -> Ask<bool>;
    /// 16.6 (b): the conversion of a face check (14.5) has stopped. One of three answers ([`Waited`]): the
    /// stop stands; or it was a wait, in a sketch or after a leaf that was left open (9.7), and the check is owed;
    /// or it was such a wait, and the two differ whatever fills the hole. At the last two THE STOP IS
    /// FORGOTTEN: this one stop does not stick (19.7). Asked under the face, in the scope in which the
    /// conversion was asked; deciding code asks through [`crate::judge::a_face_check_stopped`]. As
    /// provided, every stop stands. (The values are handed over, and no closure: an implementation
    /// can give the comparison to a unifier of its own, which keeps it waiting on the hole.)
    fn a_face_check_waits(
        &mut self,
        _face: Cof<Self>,
        _found: V<Self>,
        _demanded: V<Self>,
        _goal: V<Self>,
        _at: At<Self>,
    ) -> Waited {
        Waited::Stands
    }
    /// 16.6 (b): `checks` asks the faces of the cubes that one node has bound, of the term of the subtree beneath them
    /// (14.5). Beside what `checks` gives: whether a check that it noted as owed ([`Waited::Owed`]) is owed still when it
    /// ends. **It answers nothing that deciding code branches on:** [`crate::faces`] goes by it to say with which TERM
    /// the tree goes on; no state and no refusal hangs on it. As
    /// provided, nothing is ever owed.
    fn the_faces_of_a_node<R>(&mut self, checks: impl FnOnce(&mut Self) -> R) -> (R, bool) {
        (checks(self), false)
    }
    /// 16.6 (b): "What rests on an owed face check is stood for." `whole` is `λ Ξ. M`, Ξ from the first of those cubes on,
    /// and `ty` is `B(Ξ ; G)`, which `whole` has only if the checks that [`Sem::the_faces_of_a_node`] has just said to be
    /// owed hold. What comes back is a stand-in that has the type `ty` outright, and that `whole` solves once each of them
    /// has held. Emission: **it answers nothing at all to deciding code.** As provided, `whole` itself.
    ///
    /// `above`: the state's binders that stand above the place at which what comes back is put. The implementation's context
    /// holds more: every binder that a step has removed or bound again stands there still ([`Leaf::live`]). The stand-in is
    /// made over these and Γ alone: it may name nothing else, since nothing else need be bound above it. With them comes the state's trail, which gives what has left its present value.
    fn stands_for_what_is_owed(
        &mut self,
        whole: Tm<Self>,
        _ty: Tm<Self>,
        _above: (&[Var<Self>], &crate::state::Trail<Self::T>),
        _at: At<Self>,
    ) -> Ask<Tm<Self>> {
        Ok(whole)
    }

    // ---- 19.4: substitutions

    /// Fresh copies of the listed entries, in order: each at its type under the part of the
    /// substitution made so far (6.1, 6.3).
    fn copy(&mut self, seg: &Segment<Self::T>) -> Ask<Copied<Self::T>>;
    /// The substitution that puts these values for these variables, all at once, and is the identity
    /// elsewhere:
    /// `[a'/w , refl/q]` (7.9), `[x̂/x]` (5.1), `[⟨c̄⟩/x]` (8.1).
    fn bind(&mut self, puts: &[(Var<Self>, V<Self>)]) -> Rho<Self::T>;
    /// Evaluation under a substitution.
    fn under(&mut self, v: V<Self>, rho: &Rho<Self::T>) -> Ask<V<Self>>;
    /// [`Sem::under`] of what the crate knows to be a TYPE: an entry's, an equation's, the goal. The answer converts with
    /// [`Sem::under`]'s. It is told apart for the implementation's sake, as [`Sem::quote_type`] is, and for the same reason:
    /// an implementation that substitutes by way of a read-back would write a tree here too.
    fn under_type(&mut self, ty: V<Self>, rho: &Rho<Self::T>) -> Ask<V<Self>> {
        self.under(ty, rho)
    }
    /// A face under a substitution: a cube that is copied or bound again has its faces at the new
    /// dimensions (14.3).
    fn under_face(&mut self, face: Cof<Self>, rho: &Rho<Self::T>) -> Ask<Cof<Self>>;
    /// [`Sem::under`] of the value at a face, which is typed under that face alone. `faces`: the face, and the face under
    /// `rho`. An implementation that substitutes by way of a read-back reads under the first and evaluates under the second.
    fn under_at_a_face(
        &mut self,
        v: V<Self>,
        faces: (Cof<Self>, Cof<Self>),
        rho: &Rho<Self::T>,
    ) -> Ask<V<Self>> {
        self.scope(|s| match s.assume(faces.1)? {
            true => s.under(v, rho),
            false => Ok(v),
        })
    }

    // ---- 19.4: values from values

    /// A value under one binder, at an argument.
    fn inst(&mut self, c: Clo<Self>, arg: V<Self>) -> Ask<V<Self>>;
    /// Application; at a dimension too, where `f` is a FUNCTION from 𝕀 (the pretype that
    /// [`Sem::pi_dim`] makes).
    fn apply(&mut self, f: V<Self>, arg: V<Self>) -> Ask<V<Self>>;
    /// `e @ r₁ … rₙ`: an element of an EXTENSION type at all its dimensions together. The boundary
    /// comes from e's type.
    fn ext_apply(&mut self, e: V<Self>, dims: &[V<Self>]) -> Ask<V<Self>>;
    /// `v.f` (4.7, 7.2).
    fn project(&mut self, v: V<Self>, f: Field<Self>) -> Ask<V<Self>>;
    /// `c Δc`, for a slot (3.5). A path constructor's dimensions come after its fields.
    fn con(&mut self, c: Con<Self>, lv: &[Lv<Self>], ps: &[V<Self>], fields: &[V<Self>])
    -> V<Self>;
    /// The label of `f`, field k of its type (8.1). Labels are part of the head form. As provided: its place.
    fn label_of(&self, f: Field<Self>, k: usize) -> FieldLabel<Self::T> {
        let _ = f;
        FieldLabel::Place(k)
    }
    /// What a record's pattern may write at field k of a declared record (8.1). `label`: where it names that field, to be noted for an editor. As provided: any pattern.
    fn may_write(
        &mut self,
        record: <Self::T as Types>::Record,
        k: usize,
        label: Option<At<Self>>,
    ) -> MayWrite {
        let _ = (record, k, label);
        MayWrite::APattern
    }
    /// For each field of a declared record, on what its declared type rests (2.8, 5.4).
    fn fields_rest_on(&mut self, record: <Self::T as Types>::Record) -> Vec<FieldRests>;
    /// `⟨c̄⟩` at the record type `ty` (8.1).
    fn tuple(&mut self, ty: V<Self>, fields: &[V<Self>]) -> V<Self>;
    /// `X {lv} ps indices`: a data type at other indices than a head form gave. x' of 5.1, y' of 11.7
    /// and every carrying's motive (9.2) want it; [`Sem::quote`] gives the term.
    fn data_type(
        &mut self,
        s: Sort<Self>,
        lv: &[Lv<Self>],
        ps: &[V<Self>],
        indices: &[V<Self>],
    ) -> V<Self>;
    /// `Id {level} ty a b`, where `ty : Type level`.
    fn id_type(&mut self, level: Lv<Self>, ty: V<Self>, a: V<Self>, b: V<Self>) -> V<Self>;
    /// `refl : Id ty a a`.
    fn refl_at(&mut self, ty: V<Self>, a: V<Self>) -> V<Self>;
    /// `a ⊔ b` (9.5).
    fn lv_join(&mut self, a: Lv<Self>, b: Lv<Self>) -> Lv<Self>;
    /// 7.12: both sides are literals that stand for `cⁿ a` and `cⁿ b`, at a type with one constructor `c` over itself and one with no field. It says n, a and b
    /// without going through the layers, or nothing. Either answer gives one verdict, but at a limit, and terms that convert. As provided: nothing.
    fn shared_layers(&mut self, target: V<Self>, scrutinee: V<Self>) -> Option<Layers<Self::T>> {
        let _ = (target, scrutinee);
        None
    }
    /// 7.12's `headsⁿ` for these layers, or `sameⁿ`, at a motive in `Type kappa`. Asked only of what [`Sem::shared_layers`] gave.
    fn heads_at_once(&mut self, layers: &Layers<Self::T>, kappa: Lv<Self>) -> Tm<Self> {
        let _ = kappa;
        layers.ap.clone()
    }

    // ---- 19.4: declarations instantiated

    /// The type of a telescope's next entry, at values for all the earlier ones: with
    /// `earlier.len() == k`, the type of entry k. See [`Tele`]. Of a family's indices it reads only those values that the entry's declared type names.
    fn tele_type(&mut self, tele: &Tele<Self::T>, earlier: &[V<Self>]) -> Ask<V<Self>>;
    /// The entries from `earlier.len()` on as ONE type, at values for the earlier ones: 7.2's
    /// `L[x]`. With one entry left it is that entry's type; with more, the record type of them, whose
    /// own fields answer to the telescope's later entries by position and are other `Field`s.
    fn tele_rest(&mut self, tele: &Tele<Self::T>, earlier: &[V<Self>]) -> Ask<V<Self>>;
    /// A constructor at levels and parameters (5.2): its fields as a telescope.
    fn con_tele(&mut self, c: Con<Self>, lv: &[Lv<Self>], ps: &[V<Self>]) -> Ask<ConTele<Self::T>>;
    /// The indices ū of a constructor's target, at values for all its fields (5.2).
    fn con_target(
        &mut self,
        tele: &ConTele<Self::T>,
        fields: &[V<Self>],
    ) -> Ask<Vec<Typed<V<Self>>>>;
    /// An extension type at dimensions, answered plainly: the family there, and **a row for each face that
    /// can hold here**, with its value (14.1 (b), 14.2). `dims.len()` is the `dims` of its [`TypeHead::Ext`].
    /// **How many rows there are is an answer:** whether a cube has a face is read by 3.4, 14.4 and 15.3. It is
    /// kept by σ if the dimensions are FRESH ones of the crate's own. For by the kernel's rule for the type
    /// (`ī ⊢ φₕ cof`: antt's docs/kernel/extension-types.md, 1) a face of its boundary is formed from the
    /// type's own dimensions, 0 and 1 alone, no variable of Γ among them, and one that can never hold is
    /// refused where the type is written: so at fresh dimensions every face can hold, whatever σ puts for Γ.
    /// At a dimension of Γ, or at an end, that is not so. **So the deciding code cannot ask this:** it wants a
    /// [`Key`], and [`crate::judge::opened`] makes the dimensions itself.
    fn ext_at_plainly(&mut self, ty: V<Self>, dims: &[V<Self>], key: Key) -> Ask<ExtAt<Self::T>>;
    /// The type of c's method: the eliminator's declared type at `ps`, the motive and the methods
    /// already emitted. It is read, by head forms, and never built (14.2).
    fn method_type(
        &mut self,
        c: Con<Self>,
        head: &ElimHead<Self::T>,
        earlier: &[Tm<Self>],
    ) -> Ask<V<Self>>;
    /// The value of an emitted term.
    fn eval(&mut self, t: &Tm<Self>) -> Ask<V<Self>>;

    // ---- 19.4: the witness, and the context for a refusal

    /// The witness of section 17, answered plainly: a value that converts with the subject (W2)
    /// and whose read-back names nothing of `from` (W1). None found is a stop, with the fault
    /// `NoWitness` (17.2). Wrapped by [`crate::judge::witness`], which takes the yes of "lives
    /// before", so that this cannot be asked before that has been.
    fn witness_plainly(
        &mut self,
        of: Subject<V<Self>>,
        before: Var<Self>,
        from: &Segment<Self::T>,
        client: Client,
    ) -> Ask<V<Self>>;
    /// Asked as the FIRST statement of a recursion of this crate's that goes as deep as a VALUE (an
    /// index read down through constructors and records, 11.5; 6.3's reading; 7.4's search). The
    /// implementation answers with the kernel's own check of the stack: where too little is left it
    /// unwinds, the declaration's task catches that, and the declaration is refused for a limit. It
    /// answers nothing, counts no step and picks no road. (The name is the one by which
    /// tools/recursion-audit knows a function that checks the stack.)
    fn probe_stack(&mut self);
    /// 17.5, tie (4): "a test runs the judgment and the walk together …; a disagreement is a bug that one
    /// text shows". Told of EVERY answer of "lives before" (6.2), the yes and the no, with what was
    /// asked. **It answers nothing, and no rule reads it;** it does nothing unless an implementation
    /// overrides it. One that is run for the tie has the walk run on the subject too, aside, and notes
    /// a disagreement: a yes with no witness (17.5's completeness), or a no with one (17.1: "has a
    /// witness" implies "lives before").
    fn lives_before_answered(
        &mut self,
        _subject: Subject<V<Self>>,
        _before: Var<Self>,
        _from: &Segment<Self::T>,
        _yes: bool,
    ) -> Ask<()> {
        Ok(())
    }
    /// The context as it stands, for a refusal (18.2).
    fn here(&self) -> Self::Here;
    /// Whether this is the second run of a refused declaration (18.2). It answers a question about
    /// the run and none about a term. **It notes as it answers:** a `false` also notes that
    /// something was left unsought, without which there is no second run. So it is asked exactly
    /// where a question would be asked for a refusal's sake alone, and nowhere else (19.4).
    fn seeking(&self) -> bool;
    /// For the words of 4.8's missing case, in the second run alone ([`Sem::seeking`]): `case` is a missing case, told as the tree
    /// comes to it, in the tree's order: the one that the first run was refused for, and then each that stands after it
    /// ([`crate::split::split`]). So the refusal can list every clause that is wanted, and not the first alone. A case of an
    /// absurd split that is not refuted is told likewise (4.8). It answers nothing. As provided it does nothing.
    fn is_missing(&mut self, _case: FailedOf<Self>) {}
    /// For a refusal's words: under a written motive the cases of `c` are gone through next (12.1). Their label holds `c`'s
    /// fields, and not `c`. It answers nothing. As provided it does nothing.
    fn turns_to_the_cases_of(&mut self, _c: Con<Self>) {}
    /// For the same words, in the same run: at the missing case that is told next, an absurd split of `y` (4.8) was tried
    /// apart and is admitted ([`crate::tree`], `seek_the_empty_arguments`): `elim y [ ]` would do for the clause's body. The
    /// rules make no such search (4.8): it is made so that the refusal can say the whole clause. It answers nothing. As
    /// provided it does nothing.
    fn is_empty(&mut self, _y: WhyEntry<Self::T>) {}
    /// For the same words, in the same run: runs `trial`, the trial of an absurd split, as a first run would make it: inside it
    /// [`Sem::seeking`] answers no, and notes nothing. So a trial ends at the first case that is not refuted, tells of no
    /// missing case, and seeks nothing itself. As provided it only runs it.
    fn in_a_trial(&mut self, trial: impl FnOnce(&mut Self)) {
        trial(self);
    }
    /// For the same words, in the same run: runs `f` with NO CLAUSE'S BODY READ: inside it [`Sem::body`] gives back, unread,
    /// something of the type that the body is checked against. Which cases are missing hangs on the patterns and the types
    /// alone (4.8), and a body that the first run never came to can be refused for a reason of its own, or leave in the
    /// elaborator what the first run's refusal did not have beside it. As provided it only runs it.
    fn reading_no_body(&mut self, f: impl FnOnce(&mut Self)) {
        f(self);
    }
    /// Whether a debug build also makes those checks of the crate's own work that compute. They cost steps, and a
    /// text must take the same steps in every build, so an implementation that counts steps says no
    /// unless a tool has asked.
    fn checks_what_computes(&self) -> bool {
        true
    }
    /// In a debug build: the subject is well typed, and names nothing of `gone`, the variables that
    /// have left Δ (3.9, (i) to (iii); 19.9, 2). A breach is a stop with an internal fault, so the
    /// answer cannot be read here. An implementation that checks nothing keeps this body (which, alone
    /// among the operations, answers after a stop too: nothing hangs on it).
    fn debug_check(&mut self, subject: Subject<V<Self>>, gone: &Segment<Self::T>) -> Ask<()> {
        let _ = (subject, gone);
        Ok(())
    }
    /// [`Sem::debug_check`] of a subject that costs something to make: `subject` is called only in a run in which the
    /// check looks at what it is handed. `None`: there is nothing to check. An implementation that checks nothing keeps
    /// this body.
    fn debug_check_of(
        &mut self,
        subject: impl FnOnce(&mut Self) -> Ask<Option<Subject<V<Self>>>>,
        gone: &Segment<Self::T>,
    ) -> Ask<()> {
        let _ = (subject, gone);
        Ok(())
    }
    /// Told, and nothing is answered: on this match's account the crate has come to hold `bytes` more of memory of its own.
    /// The implementation counts them against the task's memory, so that a derivation that outgrows it ends as at any
    /// other limit (18.5), with a verdict, and not with the process. Nothing is given back: what is freed when a case ends
    /// stays counted.
    ///
    /// **Told:** at every step of sections 5, 7 and 8, Ξ as it stood and as it stands, the step's substitution, and a round
    /// figure for the step's record with its equation ([`crate::state::State::bind_again`]); each copy of a state, for a case, for
    /// a check of faces or at a recursion node, and each copy of a label ([`crate::state::State::copied`],
    /// [`crate::state::Label::copied`]); each node's record, at a split and at an opening; each copy of a clause at a case.
    /// **Not told:** the equations of the parts that Heads and Record put; lists that live no longer than the function
    /// that makes them; the copy of a state that the second run of a refused declaration makes for its words; a block's
    /// members' states (11.9). What the implementation holds for the crate (binders, emitted terms) is its own to count.
    fn holds(&mut self, bytes: usize) {
        let _ = bytes;
    }
    /// Told, and nothing is answered: the crate has worked for about `steps` steps without asking anything that counts them. The
    /// implementation counts them against the task's limit, so that a search that does not end in time ends as at any limit (18.5).
    fn takes_steps(&mut self, steps: usize) {
        let _ = steps;
    }
    /// Told, and nothing is answered: the crate is about to put through a value the substitutions of steps that are past
    /// ([`crate::state::Carried`]). In a debug build the implementation holds that no face that [`Sem::assume`] has assumed is
    /// in force: there a substitution gives the value as the face restricts it.
    fn carries_late(&mut self) {}

    // ---- 19.5: declared facts

    /// What may be read of a data type's declaration (2.8), as data with no term in it. It goes
    /// through the recorded reads; `at` is the text on whose account it is read.
    fn declared(&mut self, s: Sort<Self>, at: At<Self>) -> Ask<Rc<Declared<Self::T>>>;

    /// The declaration of the data type WHOSE constructor `c` is: 11.2 compares a call's text with a
    /// pattern's at any depth, before any type is asked, and wants to know which fields of `c` are
    /// recursive.
    fn declared_by(&mut self, c: Con<Self>, at: At<Self>) -> Ask<Rc<Declared<Self::T>>>;
    /// [`ConDecl::target`], followed down also where it names no field (7.3). As provided: the target itself.
    fn target_in_full(&mut self, c: Con<Self>, at: At<Self>) -> Ask<Vec<Place<Self::T>>> {
        let declared = self.declared_by(c, at)?;
        Ok(declared.con(c).map_or(Vec::new(), |c| c.1.target.clone()))
    }

    // ---- 19.6: emission is write-only

    /// Read-back. What is read back can only be emitted.
    fn quote(&mut self, v: V<Self>) -> Ask<Tm<Self>>;
    /// [`Sem::quote`] of what the crate knows to be a TYPE. The term converts with [`Sem::quote`]'s.
    ///
    /// It is told apart because a value is a graph in memory and its plain read-back a tree: a goal of thirty `let`s, each
    /// naming the one before it twice, has thirty nodes and a tree of 2³⁰. An implementation may read a large type back with
    /// each part that stands at several places bound once by a `let`. **Whether a `let` is made then hangs on what is shared
    /// in memory, which two spellings that convert need not have alike.** So of two such spellings the emitted terms
    /// CONVERT, as everywhere in these rules (Law 1); they need not be one term.
    fn quote_type(&mut self, ty: V<Self>) -> Ask<Tm<Self>> {
        self.quote(ty)
    }
    /// A variable that [`Sem::fresh`] made. At a binder that was made at a PROOF's type, `[φ]`, the term
    /// is `*`: a proof's variable may stand nowhere in a term, and 9.7's `e Δᵍ` and 9.3's application to
    /// Ξ go over such binders as over any others.
    fn var(&mut self, x: Var<Self>) -> Tm<Self>;
    /// `λ x. body`; a dimension's binder too, at a function from 𝕀 ([`Sem::pi_dim`]; at an extension
    /// type it is [`Sem::ext_lam`]). It abstracts a variable that [`Sem::fresh`] made; indices and
    /// levels of binding are the implementation's.
    fn lam(&mut self, x: Var<Self>, body: Tm<Self>) -> Tm<Self>;
    /// `(x : dom) → cod`.
    fn pi(&mut self, x: Var<Self>, dom: Tm<Self>, cod: Tm<Self>) -> Tm<Self>;
    /// `(x : 𝕀) → cod`: the Π at a dimension, which is a pretype, and no line. A body under a
    /// dimension that 3.8's rider brought in is checked at `Π Δᵍ. G` (9.7, 15.4).
    fn pi_dim(&mut self, x: Var<Self>, cod: Tm<Self>) -> Tm<Self>;
    /// `(dims : 𝕀) → family [ face ↦ value … ]` (section 14's Notation, third line).
    fn ext(
        &mut self,
        dims: &[Var<Self>],
        family: Tm<Self>,
        faces: Vec<(Cof<Self>, Tm<Self>)>,
    ) -> Tm<Self>;
    /// `P₀ × … × P_{r−1}`: the flat record TYPE, not dependent, of positional fields 0 … r − 1, r ≥ 2
    /// (11.9.5: the motive of a sort that has several members). Its elements are [`Sem::tuple_tm`]'s
    /// and its projections [`Sem::proj_nth`]'s.
    fn product(&mut self, parts: Vec<Tm<Self>>) -> Tm<Self>;
    /// `(x₀ : P₀) × … × (x_{r−1} : P_{r−1})`: [`Sem::product`] where a part may name the earlier binders.
    fn sigma(&mut self, parts: Vec<(Var<Self>, Tm<Self>)>) -> Tm<Self>;
    /// `⟨dims⟩ body`: the abstraction at an EXTENSION type, over all its dimensions. The kernel has two
    /// abstractions over a dimension and two applications at one, and the term says which: this one
    /// and [`Sem::ext_app`] go with [`Sem::ext`]; [`Sem::lam`] and [`Sem::app`] with
    /// [`Sem::pi_dim`]. Each λ is checked against its own former alone.
    fn ext_lam(&mut self, dims: &[Var<Self>], body: Tm<Self>) -> Tm<Self>;
    /// `e @ r₁ … rₙ`: all the dimensions of one extension type at once.
    fn ext_app(&mut self, e: Tm<Self>, dims: Vec<Tm<Self>>) -> Tm<Self>;
    /// Application; at a dimension too, where `f` is a function from 𝕀.
    fn app(&mut self, f: Tm<Self>, args: Vec<Tm<Self>>) -> Tm<Self>;
    /// `elim_X {ℓ̄ κ} ps P m̄ ē x` (5.1, 9.4).
    fn elim(
        &mut self,
        head: &ElimHead<Self::T>,
        methods: Vec<Tm<Self>>,
        indices: Vec<Tm<Self>>,
        scrutinee: Tm<Self>,
    ) -> Tm<Self>;
    /// `let x : ty = value in body`. `x` was made by [`Sem::fresh`], and `body` names it. It is a builder: nothing is asked.
    fn let_in(&mut self, x: Var<Self>, ty: Tm<Self>, value: Tm<Self>, body: Tm<Self>) -> Tm<Self>;
    /// `body` with the second variable of each pair put for the first, which `body` names in its stead. It is a builder: nothing is asked.
    fn renamed(&mut self, pairs: Vec<(Var<Self>, Var<Self>)>, body: Tm<Self>) -> Tm<Self>;
    /// `let e : ty = elim_X {ℓ̄ κ} ps P m̄ in body` (9.4, at a function's root): the eliminator with its motive and its
    /// methods, bound once, outside the λs of what it is applied to. `e` was made by [`Sem::fresh`] at `ty`'s
    /// value, and `body` names it. It is a builder: nothing is asked.
    fn let_eliminator(
        &mut self,
        e: Var<Self>,
        ty: Tm<Self>,
        head: &ElimHead<Self::T>,
        methods: Vec<Tm<Self>>,
        body: Tm<Self>,
    ) -> Tm<Self>;
    /// `J {ty_level, motive_level} ty a motive base b q`, or J' (9.1): `a` is the end that stays, `b`
    /// the end that is generalized, and the motive binds `(b', q')`. At [`JForm::J`], `q : Id ty a b`;
    /// at [`JForm::JPrime`], `q : Id ty b a`. `ty : Type ty_level`, and the motive lands in
    /// `Type motive_level` (9.5: every level is read from the types in hand).
    fn j(
        &mut self,
        form: JForm,
        ty_level: Lv<Self>,
        motive_level: Lv<Self>,
        ty: Tm<Self>,
        a: Tm<Self>,
        motive: Tm<Self>,
        base: Tm<Self>,
        b: Tm<Self>,
        q: Tm<Self>,
    ) -> Tm<Self>;
    /// `refl`.
    fn refl(&mut self) -> Tm<Self>;
    /// A constructor applied. A path constructor's dimensions come after its fields.
    fn con_tm(
        &mut self,
        c: Con<Self>,
        lv: &[Lv<Self>],
        ps: Vec<Tm<Self>>,
        fields: Vec<Tm<Self>>,
    ) -> Tm<Self>;
    /// `t.f`: `H .(2i)` (11.8), `x.f₁` (8.1).
    fn proj(&mut self, t: Tm<Self>, f: Field<Self>) -> Tm<Self>;
    /// The n-th component of a record whose type this crate has not asked for: `H .(2i)` and
    /// `.(2i+1)` on a `Below` (7.4, 9.6, 11.8), where no [`Types::Field`] is in hand.
    fn proj_nth(&mut self, t: Tm<Self>, n: usize) -> Tm<Self>;
    /// A record's value; `record {}` at no field.
    fn tuple_tm(&mut self, fields: Vec<Tm<Self>>) -> Tm<Self>;
    /// `the ty t` (8.1).
    fn ascribe(&mut self, ty: Tm<Self>, t: Tm<Self>) -> Tm<Self>;
    /// "This term is wanted in several places: admit it once, and give me a reference." 11.9.6 asks it
    /// once, of `λ p̄. B` at its stated type, and each member of the block names the reference; else every
    /// member's term carries all of B, and the kernel checks B once for each.
    ///
    /// **The contract.** `term`, and `ty`, its type, name nothing but Γ and what they bind themselves: none
    /// of the crate's binders stands free in them. `term` is handed over BARE, with no ascription round
    /// it. What comes back CONVERTS WITH `term`, MAY STAND AT THE HEAD OF AN APPLICATION (it states its
    /// type, or is a name that has one), and two copies of it are one head to conversion; it unfolds
    /// wherever the members' own terms are looked through. So no verdict and no law hangs on it: the
    /// members' terms convert with what they would have been. As provided, it is `the ty term`.
    fn shared(&mut self, term: Tm<Self>, ty: Tm<Self>) -> Ask<Tm<Self>> {
        Ok(self.ascribe(ty, term))
    }
    /// What `make` gives, a term that names nothing but Γ and may stand at the head of an application. It hangs on `which` and the levels alone, so an implementation may
    /// give back what it was given before for these. As provided it is made each time.
    fn made_once(
        &mut self,
        which: AtAFamily<Self::T>,
        levels: &[Lv<Self>],
        make: impl FnOnce(&mut Self) -> Ask<Tm<Self>>,
    ) -> Ask<Tm<Self>> {
        let _ = (which, levels);
        make(self)
    }
    /// `Id {level} ty a b`, where `ty : Type level`.
    fn id(&mut self, level: Lv<Self>, ty: Tm<Self>, a: Tm<Self>, b: Tm<Self>) -> Tm<Self>;
    /// P̄ of 11.7: a motive for each sort of X's signature, padded as [`ElimHead::siblings`] says.
    fn motives(&mut self, head: &ElimHead<Self::T>) -> Vec<Tm<Self>>;
    /// The steps that `X.rec_below` takes before X's own, for the other sorts of its signature: those of `given`, and a trivial one at a sort that has the motive `Unit`.
    fn steps_beside(
        &mut self,
        head: &ElimHead<Self::T>,
        given: &[(Sort<Self>, Tm<Self>)],
    ) -> Vec<Tm<Self>>;
    /// `Type lv`.
    fn universe(&mut self, lv: Lv<Self>) -> Tm<Self>;
    /// `Unit {lv}`, for `no_confusion`'s padding (9.5).
    fn unit(&mut self, lv: Lv<Self>) -> Tm<Self>;
    /// A derived definition at levels (9.6, 18.6 D1). Behind it stands the one door of 18.6, D3: a
    /// type whose derived definitions were refused stops here with "rests on", and not before.
    fn derived(
        &mut self,
        s: Sort<Self>,
        which: Derived<Self::T>,
        lv: &[Lv<Self>],
        at: At<Self>,
    ) -> Ask<Tm<Self>>;
    /// Hands a clause's body to the elaborator, at the leaf's state (9.7). Where the elaborator
    /// meets a call of the function there, it calls [`crate::rec::serve`] back (19.8).
    fn body(&mut self, leaf: Leaf<Self::T>) -> Ask<Tm<Self>>;
    /// **Of the language:** the clause takes the case at which it ends, a leaf or an absurd split (4.8). `covers` is as
    /// [`Leaf::covers`]. If a `pattern abbrev` of the clause is not its call there, the refusal comes back as a stop.
    /// As provided: nothing is asked.
    fn takes_the_case(&mut self, _clause: ClauseId, _covers: &Covers<Self::T>) -> Ask<()> {
        Ok(())
    }

    // ---- section 13 and 20.7: two checks of antt's own work ([`crate::statement`]). Neither ever refuses the text.

    /// Whether this run has each written clause stated from its text and confirmed (section 13: the oracle,
    /// [`Check::TheClause`]). Like [`Sem::seeking`] it is a fact of the run and no judgment: no value is asked about. As
    /// provided: no.
    fn states_clauses(&self) -> bool {
        false
    }
    /// Whether this implementation can answer for 20.7's test ([`Check::TheLeaf`]), which a debug build makes at each leaf.
    /// A fact of the implementation. As provided: no. Where this and [`Sem::states_clauses`] say no, none of
    /// [`Sem::the_function`], [`Sem::read_opaque`], [`Sem::to_confirm`] and [`Sem::silent`] is asked.
    fn tests_leaves(&self) -> bool {
        false
    }
    /// Runs `check` **apart**: with a stop state of its own (19.7). What stops in it does not stop the match: when it
    /// ends, the implementation forgets that stop, and stands as it stood before. As provided it only runs it, which will
    /// do where no check is made. **It gives nothing back, and `check` is to carry nothing out:** with a value out of it
    /// a rule could learn whether a question would stop, and go on: a road chosen by a stop, which 19.7 forbids. What a
    /// check meets goes to [`Sem::silent`] and [`Sem::to_confirm`], from inside, and neither answers. (rustc holds the
    /// first half alone: a closure can still write to what it captures. So each call of this operation is a place to
    /// be read: the one in [`crate::statement`]; and three that are made for a refusal's words, in the second run of a refused
    /// declaration alone ([`Sem::seeking`]), once a missing case has refused the match: in [`crate::tree`]
    /// (`seek_the_empty_arguments`), in [`crate::split::split`] and in [`crate::rec::together`]. What those meet goes to [`Sem::is_empty`] and
    /// [`Sem::is_missing`], from inside, and neither answers.)
    fn apart(&mut self, check: impl FnOnce(&mut Self)) {
        check(self);
    }
    /// A check could not be made of a clause, or found antt at fault: `why`. It is no refusal of the text. The
    /// implementation counts it, by its kind and the clause's name; where what was met is antt's own fault
    /// ([`crate::why::Why::Internal`]) it tells it as one.
    fn silent(&mut self, _check: Check, _clause: ClauseId, _why: Silent<FailedOf<Self>>) {}
    /// A function of the block as an opaque variable of its declared type (13.6): what heads the left side of a clause's
    /// equation, and what a call in [`Sem::read_opaque`]'s term is an application of.
    fn the_function(&mut self, _of: FunctionId) -> Tm<Self> {
        unreachable!("asked only where a check is made")
    }
    /// 13.6: hands a clause's body to the elaborator once more, to be read with the block's functions as opaque
    /// variables: no call is served. It is a reading for a check's sake, made after the leaf's own: it leaves no
    /// trace (no goal, no note, no definition that the text can name), and what it cannot read is a stop, which
    /// [`Sem::apart`] forgets.
    fn read_opaque(&mut self, _reading: Reading<Self::T>) -> Ask<Tm<Self>> {
        unreachable!("asked only where a check is made")
    }
    /// **Of the language, and asked in every run:** the `where` block of an absurd clause (4.8) is read, at the clause's
    /// absurd split, over the tree's own state there. Such a clause has no leaf and no body to read, and its block is
    /// read all the same: a refusal or a hole in it is the declaration's, and a refusal comes back as a stop, like a
    /// body's. As provided: nothing is read.
    fn read_the_block(&mut self, _reading: Reading<Self::T>) -> Ask<()> {
        Ok(())
    }
    /// 13.7: a clause's question, for the implementation to keep, and to put to the kernel once the block's functions are
    /// admitted. **The kernel's "no" is antt's own fault, and no refusal of the text.** The question is handed over in the
    /// scope in which its binders live, which ends soon after: what is to be kept is closed here ([`Question::closed`], or
    /// over fewer binders: see [`Question::over`]). `if_not` tells the "no", made where its values can still be read back: it is
    /// there only in a run that is made for words ([`Sem::seeking`]). It gives back nothing, and can only stop: the closing
    /// reads values back. A stop must come back from here: after 20.7's test has handed its question over it asks nothing
    /// more, so a stop that only lay in wait would be forgotten by [`Sem::apart`], and the clause neither confirmed nor counted.
    fn to_confirm(
        &mut self,
        _question: Question<Self::T>,
        _if_not: Option<FailedOf<Self>>,
    ) -> Ask<()> {
        unreachable!("asked only where a check is made")
    }
    /// `body[puts]`, as a term: `body` with each listed binder standing for the value beside it. A builder: it answers
    /// nothing. 13.7 makes `E[σ̂]` by it. As provided the body is evaluated, put under the substitution and read back, which
    /// normalizes it; an implementation does better to leave the body as it was read, and to bind each listed binder round
    /// it by a `let`.
    fn put_in(&mut self, body: &Tm<Self>, puts: &[(Var<Self>, V<Self>)]) -> Ask<Tm<Self>> {
        let value = self.eval(body)?;
        let rho = self.bind(puts);
        let value = self.under(value, &rho)?;
        self.quote(value)
    }

    // ---- 19.7

    /// What stopped the match first. Asked when nothing has stopped, it answers with an internal
    /// fault, [`crate::why::Fault::NothingStopped`]; so it does if it is asked again, where what it
    /// held could only be given away once (a kernel's refusal has no clone). Its one reader is
    /// [`crate::stop::finish`].
    fn first_stop(&mut self) -> Stopped<Self::T>;
}

/// `S`'s [`Types::V`].
pub type V<S> = <<S as Sem>::T as Types>::V;
/// `S`'s [`Types::Cof`].
pub type Cof<S> = <<S as Sem>::T as Types>::Cof;
/// `S`'s [`Types::Sort`].
pub type Sort<S> = <<S as Sem>::T as Types>::Sort;
/// `S`'s [`Types::Con`].
pub type Con<S> = <<S as Sem>::T as Types>::Con;
/// `S`'s [`Types::Field`].
pub type Field<S> = <<S as Sem>::T as Types>::Field;
/// `S`'s [`Types::At`].
pub type At<S> = <<S as Sem>::T as Types>::At;
/// `S`'s [`Types::Clo`].
pub type Clo<S> = <<S as Sem>::T as Types>::Clo;
/// `S`'s [`Types::Lv`].
pub type Lv<S> = <<S as Sem>::T as Types>::Lv;
/// `S`'s [`Types::Tm`].
pub type Tm<S> = <<S as Sem>::T as Types>::Tm;
/// `S`'s [`Types::Var`].
pub type Var<S> = <<S as Sem>::T as Types>::Var;

// ---------------------------------------------------------------------------------------------
// 19.2: what the judgments answer
// ---------------------------------------------------------------------------------------------

/// What [`Sem::a_face_check_waits`] answers of a face check whose conversion has stopped (16.6 (b)).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Waited {
    /// The stop stands: it was no wait, or no hole is written in the declaration's text.
    Stands,
    /// The check is noted as owed, told with the hole's goal; the stop is forgotten, and the tree goes on.
    Owed,
    /// The two differ WHATEVER fills the hole. The stop is forgotten, and the face is not met: the crate
    /// refuses as at any face check that says no (14.5).
    Differs,
}

/// The sort of a type (2.5, 15.1).
#[derive(Clone, Copy)]
pub enum SortOf<L> {
    /// A Kan type, `Type ℓ`.
    Kan(L),
    /// A pretype. Which one is not revealed (19.2).
    Pretype,
}

impl<L> SortOf<L> {
    /// Whether it is a pretype: an entry at one stays (3.4, 1).
    pub fn is_pretype(&self) -> bool {
        matches!(self, SortOf::Pretype)
    }
}

/// What a Π binds (2.5: the sort of a binder).
pub enum Dom<T: Types> {
    /// A term variable, at this type.
    Term(T::V),
    /// A dimension, 𝕀.
    Dimension,
    /// A cofibration; the value is the domain 𝔽 itself, as a type, so that the binder can be made.
    Cofibration(T::V),
    /// A proof; the domain `[φ]` as a type, and φ.
    Proof(T::V, T::Cof),
}
copy_type!(Dom);

/// The head form of a type (2.2, 19.2). It reveals the former, and its parts as values.
pub enum TypeHead<T: Types> {
    /// `data X {ℓ̄} ps ē`. `Id` is one: ps = (T, a), ē = (b).
    Data {
        /// X.
        sort: T::Sort,
        /// ℓ̄.
        levels: Vec<T::Lv>,
        /// The parameters, each with its type.
        ps: Vec<Typed<T::V>>,
        /// The indices ē, each with its type.
        indices: Vec<Typed<T::V>>,
    },
    /// A record type: a declared record, a × type.
    Record {
        /// Its fields, in order.
        fields: Vec<T::Field>,
        /// Their types, as a telescope.
        tele: Tele<T>,
        /// `record R {ℓ̄} ps` (2.2): which declared record it is, and its parameters, each with its type, as
        /// [`TypeHead::Data`] has them. None at a record type with no declaration (a × type, `Unit`). A
        /// declared record is nominal, as a data type is: conversion and σ keep R, and take ps along.
        declared: Option<(T::Record, Vec<Typed<T::V>>)>,
    },
    /// A Π.
    Pi {
        /// What it binds.
        dom: Dom<T>,
        /// The codomain.
        cod: T::Clo,
    },
    /// A path or extension type, of this many dimensions; [`crate::judge::opened`] opens it.
    Ext {
        /// How many dimensions it binds: one or more.
        dims: usize,
    },
    /// `Type ℓ`.
    Universe,
    /// A cubical subtype.
    Subtype,
    /// Any other former (𝕀, 𝔽, a proof type).
    Former,
    /// None: neutral. `V` and a composite type too, blocked on their dimension or face (2.2). On
    /// what it is stuck, or how, is not revealed. **A type with no head form refuses wherever its head
    /// form is asked in order to split, open or recurse at that type** (2.2): so whoever asks by
    /// [`crate::judge::formed`] never sees this variant. Two kinds of place ask for another end, and go on
    /// here: section 7's steps at an equation's type, and the reading down of 11.5 and 6.3; they ask by
    /// [`crate::judge::type_head_or_none`]. "None" is kept neither by σ nor by the cubical operations:
    /// `T (p i)`, p a path of Δ and i a dimension of Γ, is stuck on p, and at `i := 0` it is `T` at the
    /// path's end.
    Stuck,
}

/// The head form of an element at a type (2.3, 19.2).
pub enum ValueHead<T: Types> {
    /// A point constructor applied to fields.
    Con {
        /// c.
        con: T::Con,
        /// ā, each with its type.
        fields: Vec<Typed<T::V>>,
    },
    /// A path constructor applied. 2.3's `con` is a point constructor: to sections 4 and 7 this
    /// answer is *other* (4, Open 3), and [`crate::judge::value_head`] says so for them: 11.8 alone sees
    /// this variant, by [`crate::judge::value_head_for_a_call`].
    ///
    /// **It is answered only if every one of the constructor's dimension arguments is a dimension
    /// variable of Δ,** one of the crate's own binders; otherwise the answer is
    /// [`ValueHead::Other`], and whoever asked refuses (11.8, 2: `CallHasNoHead`). A path constructor as
    /// a head is not kept by σ at any other dimension: `seg a b i`, i of Γ, is `pt` at `i := 0`.
    PathCon {
        /// c.
        con: T::Con,
        /// Its fields, then its dimensions.
        fields: Vec<Typed<T::V>>,
    },
    /// v IS that live variable of Δ, up to η at functions and records.
    Variable(T::Var),
    /// v IS a projection path, of one or more steps, on a live variable of Δ.
    Component {
        /// The variable.
        of: T::Var,
        /// The path, outermost projection last.
        path: Vec<T::Field>,
    },
    /// Anything else, a variable of Γ among them: the deciding code cannot tell that from a stuck
    /// call, so it cannot solve it (3.2).
    Other,
}

/// 2.3b's head form, `ne x s̄`: the value's weak head normal form is a neutral whose head x is a live variable of Δ or an
/// assumed constant (a declared axiom: a definition that only stands by its signature, because it has holes, is none: to fill
/// the hole is an instance in all but name), and whose spine s̄ holds applications, projections and eliminations only: no frame that can fire on
/// any head. With an extension application in the spine, an unstable head (a `coe`, `hcom`, `cap`, `vproj` or `out_s` on a
/// neutral) or a variable of Γ at the head there is no such form. σ does not touch x, and no frame can fire: so conversion
/// and σ keep it (2.9).
pub struct Neutral<T: Types> {
    /// x, if it is a variable; none for an assumed constant.
    pub at_the_head: Option<T::Var>,
    /// What conversion compares along the spine, each part with its type, in the spine's order: an application's argument,
    /// but for a dimension, a cofibration or a proof; an eliminator's motives and methods. A projection adds nothing.
    pub along_the_spine: Vec<Typed<T::V>>,
    /// Whether s̄ is empty, or holds projections alone (2.3d's Lemma V).
    pub projections_only: bool,
}

/// An extension type opened at dimensions ([`crate::judge::opened`]).
pub struct ExtAt<T: Types> {
    /// The family there.
    pub family: T::V,
    /// Each face, in those dimensions, with the value that the type demands on it. At a path
    /// constructor's method they stand in the order of [`ConDecl::faces`].
    pub faces: Vec<(T::Cof, T::V)>,
}

// ---------------------------------------------------------------------------------------------
// 19.4: what the constructions take and give
// ---------------------------------------------------------------------------------------------

/// A binder that [`Sem::fresh`] made: its identity, itself as a value, and its type.
pub struct Bound<T: Types> {
