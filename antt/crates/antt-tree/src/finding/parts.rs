// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of findings' fields.

use super::{Blank, KernelKind, Limit, Meta, Place, Said, Shown, ShownLevel, Thing};

/// Binders that no text binds at the refusal's place, beneath which all its terms stand.
pub type Beneath = Vec<UnwrittenBinder>;

/// The operator of a section, if it has a name.
pub type Operator = Option<Thing>;

super::shapes! {
    /// A binder of a λ.
    enum AtBinder {
        /// a name, or `_`
        Name { written: Thing },
        /// a record's pattern
        PatternOfARecord,
        /// a tuple pattern
        TuplePattern,
    }

    /// One of the three sorts that may only be a binder's domain.
    copy enum BinderSort {
        /// `𝔽`, the cofibrations
        Cofibrations,
        /// `𝕀`, the interval
        Interval,
        /// `[φ]`, the proofs of a cofibration
        Proofs,
    }

    /// A case of an `elim` on a variable.
    struct Case {
        /// the variable that the `elim` matches on
        variable: Thing,
        /// the head of the case's pattern
        pattern: Place,
    }

    /// A form that has no rule of synthesis, or none as it is written.
    copy enum CheckedOnly {
        /// `elim` without its scrutinee or its motive
        Elim,
        /// `record {}`
        EmptyRecord,
        /// `0` or `1`
        Endpoint,
        /// `hcom`
        Hcom,
        /// a λ
        Lambda,
        /// a numeral
        Numeral,
        /// a quoted text
        QuotedText,
        /// `record { … }` with fields
        RecordValue,
        /// a system
        System,
        /// a tuple
        Tuple,
        /// `unfold … in`
        Unfold,
        /// `vin`
        Vin,
    }

    /// How the way back to a `data` declaration closes, where it is not by the declaration's own name.
    struct ClosedByAConstructor {
        /// the member of the block that names the constructor: the last on the way, or the function itself
        named_by: Thing,
        constructor: Thing,
    }

    /// What names a field of a record.
    copy enum FieldNamedBy {
        /// the list of an `open`
        Open,
        /// a record's pattern
        PatternOfARecord,
        /// a projection, `.f` or `.3`
        Projection,
    }

    /// What has to be closed in the middle of a declaration.
    enum ForTheKernel {
        /// a type under a cofibration, in one of its branches
        TypeInABranch,
        /// the `B` of the V type that a `vproj` projects from
        UniverseOfAType,
        /// the parameters of the data type that an `elim … as` splits
        ParametersOfAnElim,
        /// the type that an `elim` must produce
        GoalOfAnElim,
        /// a value in the context of a recursive call
        ValueAroundACall,
        /// an entry of a tactic's list
        Entry,
        /// the body of a clause
        Clause,
        /// the type of an omitted `⦃binder⦄` of `head`, or of the variable `instance` that it may be
        InstanceArgument { binder: Thing, head: Thing, instance: Option<Thing> },
    }

    /// The call whose explicit argument was refused by its own check: for hints alone.
    struct InACall {
        call: Place,
        argument: Place,
        head: Thing,
        /// the type of what the argument is given to; `𝕀` if that is not known
        ty: Shown,
        /// the check solved something
        solved: bool,
    }

    /// What a tube or a face was written under.
    copy enum Former {
        /// a `com`, whose parts are tubes
        Com,
        /// an extension type, whose parts are faces
        ExtensionType,
        /// an `hcom`, whose parts are tubes
        Hcom,
        /// no former: a term at `[φ ∨ ψ] → A`, which is elaborated once in each branch
        PartialElement,
        /// a cubical subtype, whose parts are faces
        Subtype,
        /// a system, whose parts are faces
        System,
    }

    /// Why a text is read more than once.
    copy enum ReadAgain {
        /// names share it
        ForEachName,
        /// it stands under a face that splits
        OnEachSide,
        /// its clause covers several cases
        InEachCase,
    }

    /// What is never inferred.
    copy enum NeverInferred {
        /// a cofibration
        Cofibration,
        /// a dimension: dimension arguments are always written
        Dimension,
        /// the proof of a cofibration, which is never written either
        ProofOfACofibration,
        /// a recursive field of a constructor, which no later field's type nor the target can mention
        RecursiveField,
    }

    /// What stands where a dimension is read.
    enum NoDimension {
        /// any other form
        AnotherForm,
        /// `i ∧ j` or `i ∨ j`
        Connection,
        /// no explicit argument, in an application at an extension type. `nth`: which of the extension type's dimensions, counted from 1.
        NoArgument { nth: u32, arity: u32 },
        /// no explicit argument, among a section's operands
        NoOperand,
        /// a name that is no variable of the context here
        NoVariableHere,
        /// the numeral `0` or `1`, which only another front end makes
        Number,
        /// a variable whose type is not determined yet; whatever that becomes, it lies in a universe
        VariableOfAnOpenType { waits_on: Blank },
        /// a variable of another type
        VariableOfAnotherType { actual: Shown },
    }
