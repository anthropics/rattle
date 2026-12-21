



























        /// `0` or `1`
        /// `[φ]`, the proofs of a cofibration
        /// `[φ]`, the proofs of a cofibration
        /// `elim` without its scrutinee or its motive
        /// `hcom`
        /// `i ∧ j` or `i ∨ j`
        /// `record { … }` with fields
        /// `record {}`
        /// `ring`: the instances on that way, if none of them gets smaller, or else those on one shortest way from `premise` back to `of`; `fits`: another one fits the argument's type
        /// `unfold … in`
        /// `vin`
        /// `{x : A}`
        /// `⦃x : A⦄`
        /// `𝔽`
        /// `𝔽`, the cofibrations
        /// `𝕀`
        /// `𝕀`, the interval
        /// a `com`, whose parts are tubes
        /// a `where`-bound function: it is at the enclosing declaration's own levels
        /// a cofibration
        /// a constructor: they are its data type's
        /// a cubical subtype, whose parts are faces
        /// a dimension: dimension arguments are always written
        /// a hole
        /// a name that is no variable of the context here
        /// a name, or `_`
        /// a numeral
        /// a pretype
        /// a projection, `.f` or `.3`
        /// a proof sort `[φ]`
        /// a quoted text
        /// a record's pattern
        /// a record's pattern
        /// a recursive field of a constructor, which no later field's type nor the target can mention
        /// a system
        /// a system, whose parts are faces
        /// a tuple
        /// a tuple pattern
        /// a type under a cofibration, in one of its branches
        /// a value in the context of a recursive call
        /// a variable
        /// a variable of another type
        /// a variable whose type is not determined yet; whatever that becomes, it lies in a universe
        /// a λ
        /// an `hcom`, whose parts are tubes
        /// an argument stands in it again, and matching does not force that: written out, it matches this
        /// an endpoint is not declared in the family, `(x : A)`
        /// an entry of a tactic's list
        /// An explicit parameter is not written in its turn: nothing is left, or an argument given by a name stands there.
        /// an extension type, whose parts are faces
        /// antt cannot read the type at which it stands
        /// any other form
        /// it heads a case of `elim`, and comes to a tuple
        /// it is abstract, or a member of a `mutual` block
        /// it stands at another type than it ends in
        /// it stands under a face that splits
        /// it unfolds to an application that computes no further
        /// it unfolds to something other than an extension type
        /// it, or a definition that it unfolds to, has no body to read: an axiom, say, or a declaration with holes that stands by its
        /// it, or a definition that it unfolds to, is sealed: antt looks through no sealed definition here, whatever stands behind it
        /// its call comes to this literal of a native extension, or holds it
        /// its call comes to this, which is no constructor or tuple, nor beneath one an argument
        /// its clause covers several cases
        /// names share it
        /// no explicit argument, among a section's operands
        /// no explicit argument, in an application at an extension type. `nth`: which of the extension type's dimensions, counted from 1.
        /// no former: a term at `[φ ∨ ψ] → A`, which is elaborated once in each branch
        /// no instance fits; `premise`: one would, but nothing fits this premise of it
        /// signature
        /// the `B` of the V type that a `vproj` projects from
        /// the binders that conversion went under on its way to the pair, if one of them stands in the pair
        /// the body of a clause
        /// the check solved something
        /// the definition takes an argument that is neither the family nor an endpoint
        /// the explicit argument of this number, from 1, stands nowhere in it, or in implicit places alone
        /// the extension type has several dimensions
        /// the extension type's faces are not `i = 0` and `i = 1`, one of each
        /// the family is not declared as `(A : Type ℓ)`
        /// the family's universe is compound, `Type (ℓ + 1)`, or the definition has a level parameter of its own beside the family's
        /// the goal does not show every argument of the instance
        /// the goal is a function type, and the type of the instance is stuck on one of its arguments
        /// the goal or the instance binds a dimension, a cofibration or a proof of one
        /// the goal says what stands for a premise of the instance, and the look-up finds another or none
        /// the head of the case's pattern
        /// the instance fits the goal, an enclosing `elim` with no motive takes it apart, and no other fit equals it
        /// the instance may fit a premise of `of` that can lead back to itself and need not get smaller, so its own premise is not looked up;
        /// The kernel refuses the only candidate for `subject`.
        /// the kernel's kind, which is the error's too
        /// the limit that was met, if the refusal names one
        /// the line of the extension type is not one of the definition's arguments by itself: it is computed
        /// the list of an `open`
        /// the member of the block that names the constructor: the last on the way, or the function itself
        /// the number of the kernel's answer
        /// the numeral `0` or `1`, which only another front end makes
        /// The only candidate for `subject`, a path, differs on a face from what the path's type states there.
        /// the parameters of the data type that an `elim … as` splits
        /// the pattern gives it other arguments than its explicit ones, which are so many
        /// the proof of a cofibration, which is never written either
        /// the type of an omitted `⦃binder⦄` of `head`, or of the variable `instance` that it may be
        /// the type of what the argument is given to; `𝕀` if that is not known
        /// the type that an `elim` must produce
        /// the universe of a metavariable's solution, and the universe that it must lie in. `of`: the metavariable.
        /// The value of `subject` would have to contain itself.
        /// The value of `subject` would have to mention the variable of this level, which it cannot see.
        /// the variable that the `elim` matches on
        /// two fit, and they are not equal
        /// two terms at `ty`, or two types
        /// two universe levels
        /// Two universe levels have no common solution.
        /// what fits holds a private instance, and other modules read the text; `holds`: the instance unfolds, to text that names this private item
        /// What stands after the parameters is not one plain term for each explicit index, with implicit ones by name among them.
        /// what stands on a face is not one of the definition's arguments by itself
        /// what the types say of the argument does not hold of the one instance that fits
        /// What was found for `subject` lies in another universe than the one that is wanted.
        /// What was found for `subject` lies in no universe.
        /// whether it is a dimension
        /// written out, it matches this, which is no call of it
        AnotherForm,
        argument: Place,
        ArgumentLeftOpen { goal: Shown, instance: Thing },
        beneath: Option<Box<Beneath>>,
        BindsADimension { goal: Shown },
        call: Place,
        CandidateRefused { subject: Blank, said: Said },
        CannotBeHeld,
        Clause,
        Cofibration,
        Cofibrations,
        Cofibrations,
        Com,
        Connection,
        Constructor,
        constructor: Thing,
        DiffersFromTheTypes { found: Shown },
        Dimension,
        dimension: bool,
        Elim,
        EmptyRecord,
        Endpoint,
        EndpointComputed,
        EndpointNotInTheFamily,
        EndsInAnArgument { goal: Shown, instance: Thing },
        Entry,
        ExtensionType,
        FamilyComputed,
        FamilyNotAType,
        ForEachName,
        FurtherArguments,
        GoalNamesAnother { instance: Thing, premise: Shown },
        GoalOfAnElim,
        Hcom,
        Hcom,
        head: Thing,
        Hole,
        Implicit,
        Indices { given: u32, named: bool },
        InEachCase,
        Instance,
        InstanceArgument { binder: Thing, head: Thing, instance: Option<Thing> },
        Interval,
        Interval,
        IsPrivate { instance: Thing, holds: Option<Thing> },
        IsTakenApart { goal: Shown, instance: Thing },
        kind: KernelKind,
        Lambda,
        Leaves { argument: u32 },
        Levels { left: ShownLevel, right: ShownLevel },
        Levels { one: ShownLevel, other: ShownLevel },
        limit: Option<Limit>,
        MatchesMore { matched: Shown },
        Name { written: Thing },
        name: Thing,
        named_by: Thing,
        NoAbbrevByItself,
        NoArgument { nth: u32, arity: u32 },
        NoConstructorForACase,
        NoneFits { premise: Option<Shown> },
        NoOperand,
        NotAnExtensionType,
        NotRead,
        NotTheTwoEndpoints,
        NoUniverse { subject: Blank, family: bool, found: Sortless },
        NoVariableHere,
        Number,
        Numeral,
        Occurs { subject: Blank },
        OfAnotherType { its: Shown, matched: Shown },
        OffItsBoundary { subject: Blank },
        OnEachSide,
        Open,
        OtherLevels,
        OutOfScope { subject: Blank, level: u32 },
        Parameter { nth: u32 },
        ParametersOfAnElim,
        PartialElement,
        pattern: Place,
        PatternOfARecord,
        PatternOfARecord,
        PremiseNotFollowed { instance: Thing, premise: Shown, of: Thing, ring: Vec<Thing>, fits: Option<Shown> },
        Pretype,
        Projection,
        ProofOfACofibration,
        Proofs,
        Proofs,
        Proofs,
        QuotedText,
        RecordValue,
        RecursiveField,
        Sealed,
        sentence: Said,
        SeveralDimensions,
        sides: SidesThatWaited,
        solved: bool,
        Stops { at: Shown },
        StopsAtALiteral { at: Shown },
        StuckApplication,
        Subtype,
        System,
        System,
        Takes { arguments: u32 },
        Tuple,
        TuplePattern,
        Twice { matched: Shown },
        TwoFit { goal: Shown, first: Shown, second: Shown },
        ty: Shown,
        TypeInABranch,
        Unfold,
        Universe { of: Meta, level: ShownLevel },
        Universe { subject: Blank, family: bool, wants: ShownLevel, has: ShownLevel },
        UniverseOfAType,
        ValueAroundACall,
        Values { left: Shown, right: Shown, ty: Option<Shown> },
        Variable,
        variable: Thing,
        VariableOfAnOpenType { waits_on: Blank },
        VariableOfAnotherType { actual: Shown },
        Vin,
        WhereBoundFunction,
    /// A binder of a λ.
    /// A binder that no text binds at the refusal's place.
    /// A case of an `elim` on a variable.
    /// A form that has no rule of synthesis, or none as it is written.
    /// A refusal of the kernel's own.
    /// and its endpoints `x` and `y`: the first thing in the way.
    /// How a binder is written that is not explicit.
    /// How the way back to a `data` declaration closes, where it is not by the declaration's own name.
    /// In what a target's arguments differ from the declaration.
    /// One of the three sorts that may only be a binder's domain.
    /// The call whose explicit argument was refused by its own check: for hints alone.
    /// The two sides of a comparison that had to wait, as the solver recorded them: either way round.
    /// What a tube or a face was written under.
    /// What has to be closed in the middle of a declaration.
    /// What is never inferred.
    /// What lies in no universe.
    /// What names a field of a record.
    /// What stands where a dimension is read.
    /// What takes no level arguments.
    /// What was compared.
    /// Why a definition at the head of a pattern is none.
    /// Why a definition is no path-type definition, one that unfolds to `(i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]` over exactly its family `A`
    /// Why a look-up fills nothing.
    /// Why a text is read more than once.
    /// Why the solver answered "different".
    copy enum BinderSort {
    copy enum CheckedOnly {
    copy enum FieldNamedBy {
    copy enum Former {
    copy enum NeverInferred {
    copy enum NoPathType {
    copy enum NotExplicit {
    copy enum ReadAgain {
    copy enum Sortless {
    copy enum Unleveled {
    enum AtBinder {
    enum ForTheKernel {
    enum NoDimension {
    enum NoPattern {
    enum NotFilled {
    enum SidesThatWaited {
    enum Solvers {
    enum TargetsFault {
    struct Case {
    struct ClosedByAConstructor {
    struct InACall {
    struct PairThatWaited {
    struct Refused {
    struct UnwrittenBinder {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The types of findings' fields.
/// Binders that no text binds at the refusal's place, beneath which all its terms stand.
/// The operator of a section, if it has a name.
pub type Beneath = Vec<UnwrittenBinder>;
pub type Operator = Option<Thing>;
super::shapes! {
use super::{Blank, KernelKind, Limit, Meta, Place, Said, Shown, ShownLevel, Thing};
}
