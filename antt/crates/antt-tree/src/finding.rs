// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals as data: a kind, a place and parts. The host makes the words.
//!
//! `TypeMismatch::OfATerm { .. }.at(place)` makes a [`Finding`]. A term, a level and a blank are handles into the [`Told`] of the group,
//! filled when the refusal is made final, so that a refusal that is caught or dropped reads nothing back.

pub mod matter;
pub mod of_match;
pub mod parts;

use crate::Item;
pub use crate::Place;
use crate::syntax::{DeclId, Name, TmId, Var};
pub use matter::*;
use parts::{InACall, SidesThatWaited, Solvers};

/// The kind of a refusal, as a report and a fixture's header name it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Parse,
    Layout,
    ResourceLimit,
    NoModule,
    Scope,
    ImplicitRequired,
    ImplicitNotDetermined,
    CannotInfer,
    ExpectedFunctionType,
    ExpectedRecord,
    ExpectedType,
    ConstructorOfWrongType,
    TypeMismatch,
    BoundaryMismatch,
    LevelTooLarge,
    NumeralTooLarge,
    NotStrictlyPositive,
    NotASignature,
    NestedRecursion,
    KernelRejected(KernelKind),
    DependsOnUnadmitted,
    NotYetSupported,
    Unsupported,
    NotExactSplit,
    OverlappingClauses,
    MissingCases,
    NotStructural,
    ConstructorArity,
    ExpectedDataType,
    UnreachableClause,
    IndexEquationNotSolved,
    ClauseNotConfirmed,
    ScrutineeInCase,
    RewriteNoOccurrence,
    RewriteMotiveIllTyped,
    RewriteUndetermined,
    RewriteNeedsPath,
    RewriteIntoPretype,
    TacticRefused,
    NoProofFound,
    Internal,
}

/// The kind of a refusal of the kernel's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KernelKind {
    MetaInKernel,
    UnboundVariable,
    UnknownDefinition,
    LevelArity,
    LevelScope,
    LevelTooLarge,
    DuplicateDefinition,
    ExpectedType,
    ExpectedFunction,
    ExpectedRecord,
    InvalidRecordType,
    FieldMismatch,
    UnknownField,
    CannotInfer,
    TypeMismatch,
    NotYetSupported,
    InvalidSignature,
    UnknownData,
    ExpectedDataType,
    ConstructorArity,
    IndexMismatch,
    InvalidLiteral,
    Internal,
    ResourceLimit,
    ExpectedDimension,
    ExpectedCofibration,
    NotKan,
    BoundaryMismatch,
    ExpectedPath,
    ExtBoundaryScope,
    AnnotationMismatch,
    CofibrationNotEntailed,
    IllSorted,
    InvalidSeal,
    ExpectedVType,
    ExpectedComposite,
}

impl Kind {
    /// The kind of that name; where the kernel has one of the same name, the elaborator's own.
    pub fn named(name: &str) -> Option<Kind> {
        use {KernelKind as K, Kind::*};
        let own = [
            Parse,
            Layout,
            ResourceLimit,
            NoModule,
            Scope,
            ImplicitRequired,
            ImplicitNotDetermined,
            CannotInfer,
            ExpectedFunctionType,
            ExpectedRecord,
            ExpectedType,
            ConstructorOfWrongType,
            TypeMismatch,
            BoundaryMismatch,
            LevelTooLarge,
            NumeralTooLarge,
            NotStrictlyPositive,
            NotASignature,
            NestedRecursion,
            DependsOnUnadmitted,
            NotYetSupported,
            Unsupported,
            NotExactSplit,
            OverlappingClauses,
            MissingCases,
            NotStructural,
            ConstructorArity,
            ExpectedDataType,
            UnreachableClause,
            IndexEquationNotSolved,
            ClauseNotConfirmed,
            ScrutineeInCase,
            RewriteNoOccurrence,
            RewriteMotiveIllTyped,
            RewriteUndetermined,
            RewriteNeedsPath,
            RewriteIntoPretype,
            TacticRefused,
            NoProofFound,
            Internal,
        ];
        let kernels = [
            K::MetaInKernel,
            K::UnboundVariable,
            K::UnknownDefinition,
            K::LevelArity,
            K::LevelScope,
            K::DuplicateDefinition,
            K::ExpectedFunction,
            K::InvalidRecordType,
            K::FieldMismatch,
            K::UnknownField,
            K::InvalidSignature,
            K::UnknownData,
            K::IndexMismatch,
            K::InvalidLiteral,
            K::ExpectedDimension,
            K::ExpectedCofibration,
            K::NotKan,
            K::ExpectedPath,
            K::ExtBoundaryScope,
            K::AnnotationMismatch,
            K::CofibrationNotEntailed,
            K::IllSorted,
            K::InvalidSeal,
            K::ExpectedVType,
            K::ExpectedComposite,
        ];
        (own.into_iter().chain(kernels.map(KernelRejected))).find(|it| it.name() == name)
    }

    /// The name in a report: a refusal of the kernel's goes by the kernel's kind.
    pub fn name(self) -> String {
        match self {
            Kind::KernelRejected(kind) => format!("{kind:?}"),
            kind => format!("{kind:?}"),
        }
    }
}

/// One refusal. One word wide, so that it widens no frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding(Box<Found>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    pub at: Place,
    /// the innermost text that was being read
    pub text: Option<crate::syntax::TmId>,
    pub matter: Matter,
    /// the blank or level that the refusal names as still open: a check that may wait is parked on it
    pub open: Option<Meta>,
    /// the abstract definitions that the refused comparison or head form was stuck on
    pub waits_on: Vec<Item>,
    /// the calls, innermost first, through whose arguments it came out
    pub within: Vec<InACall>,
    /// the recursive call and the column for whose blank it is refused: the blanks are then read (matches §11.2a)
    pub blank_of_a_call: Option<(crate::syntax::TmId, u32)>,
    /// of a comparison that waited: the written blanks for which it did
    pub decided: Vec<Blank>,
    /// of the cases and clauses out of which it came, the innermost first
    pub asides: Vec<Aside>,
    /// further refusals of the same declaration: other wrong fields or components, comparisons that waited and failed
    pub also: Vec<Finding>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Aside {
    /// the text is read in each case that a catch-all covers, and this is one
    InACopy(of_match::Whole),
    /// of the kernel's refusal of dropped text: something was open where that was read
    WasKept(Place),
    /// the type of the case names the subject of its `elim`, which has no motive
    GoalNamesTheSubject(Var),
    /// the types are those of this parameter of a block, which the name takes
    OfABlocksParameter(Var),
    /// the constructor is short of so many fields, and so a function whose parameters name no binder; its λ would fit
    ItsLambdaFits(Thing, u32),
    /// The recursive call at this place leaves out this argument of the function (`Thing::None`: it writes `_` at the argument of that
    /// number, from 1), and what is forced there may be another thing at an instance. So none of the calls' blanks is read.
    BlankIsNotFixed(Place, Thing, Thing, u32),
}

impl std::ops::Deref for Finding {
    type Target = Found;
    fn deref(&self) -> &Found {
        &self.0
    }
}

impl Finding {
    #[cold]
    pub fn new(at: Place, matter: impl Into<Matter>) -> Finding {
        let matter = matter.into();
        Finding(Box::new(Found {
            at,
            text: None,
            matter,
            open: None,
            waits_on: Vec::new(),
            within: Vec::new(),
            blank_of_a_call: None,
            decided: Vec::new(),
            asides: Vec::new(),
            also: Vec::new(),
        }))
    }

    /// The run ends with no verdict on the text. `why` is fixed and short, and nothing goes by it.
    #[cold]
    pub fn declined(at: Place, why: &'static str) -> Finding {
        Finding::new(at, Matter::Declined(why))
    }

    #[cold]
    pub fn internal(at: Place, what: &'static str) -> Finding {
        Internal::Invariant { what }.at(at)
    }

    /// It came out of this text, unless it names one further in.
    #[cold]
    pub fn in_text(mut self, text: Option<crate::syntax::TmId>) -> Finding {
        self.0.text = self.0.text.or(text);
        self
    }

    pub fn moved_to(mut self, at: Place) -> Finding {
        self.0.at = at;
        self
    }

    pub fn about(mut self, open: Meta) -> Finding {
        self.0.open = Some(open);
        self
    }

    pub fn for_a_blank(mut self, of: Option<(crate::syntax::TmId, u32)>) -> Finding {
        self.0.blank_of_a_call = of;
        self
    }

    pub fn waiting_on(mut self, items: Vec<Item>) -> Finding {
        self.0.waits_on = items;
        self
    }

    pub fn within(mut self, call: InACall) -> Finding {
        self.0.within.push(call);
        self
    }

    pub fn decided_by(mut self, blanks: Vec<Blank>) -> Finding {
        self.0.decided = blanks;
        self
    }

    pub fn aside(mut self, it: Aside) -> Finding {
        self.0.asides.push(it);
        self
    }

    pub fn and_also(mut self, others: impl IntoIterator<Item = Finding>) -> Finding {
        for mut it in others {
            let further = std::mem::take(&mut it.0.also);
            self.0.also.extend([it].into_iter().chain(further));
        }
        self
    }

    /// It and the further ones.
    pub fn each_alone(mut self) -> Vec<Finding> {
        let mut all = std::mem::take(&mut self.0.also);
        all.insert(0, self);
        all
    }

    pub fn kind(&self) -> Kind {
        self.matter.kind()
    }

    pub fn code(&self) -> &'static str {
        self.matter.code()
    }

    /// Whether it is a comparison that waited and then failed.
    pub fn is_late(&self) -> bool {
        use BoundaryMismatch as B;
        match &self.matter {
            Matter::TypeMismatch(TypeMismatch::ComparisonFailedAfterWaiting { .. }) => true,
            Matter::BoundaryMismatch(it) => match it {
                B::BoundaryConditionFailedAfterWaiting { .. } => true,
                B::DiffersFromTheBoundaryOfItsExtensionType { waited, .. }
                | B::DiffersFromTheFacesOfItsSubtype { waited, .. }
                | B::PartsDisagree { waited, .. }
                | B::TextDiffersBetweenAlternatives { waited, .. }
                | B::TubeDoesNotStartAtTheCap { waited, .. } => *waited,
                _ => false,
            },
            _ => false,
        }
    }

    pub fn is_declined(&self) -> bool {
        matches!(self.matter, Matter::Declined(_))
    }
}

/// A term, type, face or dimension that a finding shows: a number in [`Told::shown`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Shown(pub u32);

/// A level that a finding shows: a number in [`Told::levels`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ShownLevel(pub u32);

/// A blank of the task, by its number; [`Told::blanks`] says what it stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Blank(pub u32);

/// A blank or a level blank.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Meta {
    Blank(Blank),
    Level(u32),
}

/// What the kernel said of a part that it refused: the number of its answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Said(pub u32);

impl Said {
    /// The kernel was not asked: the limit was met as the part was written.
    pub const NOTHING: Said = Said(u32::MAX);
}

/// A name of the core's own table: a binder, label or level parameter of an item outside the group; [`Told::names`] spells it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Sym(pub u32);

/// What a finding names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Thing {
    /// a definition, data type, constructor, record, projection or tactic outside the group
    Item(Item),
    Decl(DeclId),
    /// a constructor of a data type of the group
    OwnCon(DeclId, u32),
    Var(Var),
    /// a declared record's field, by its row, as this projection takes it
    Field(Item, TmId),
    /// a name as the text writes it at this place
    Written(Place),
    /// a label or level parameter of the group's text
    Text(Name),
    Bare(Sym),
    /// a written `{x …}`, or with `true` `⦃x …⦄`
    Label(Name, bool),
    /// the binder of an implicit argument, `{x}`
    Implicit(Sym),
    /// the binder of an instance argument, `⦃x⦄`
    Instance(Sym),
    /// a numbered component, `.3`
    Position(u32),
    /// a binder that has no name
    None,
}

/// Why the unifier answered "different", where that is more than two rigid heads apart.
pub type Why = Option<Box<Solvers>>;

/// What meets the boundary of an extension type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Meets {
    LambdasBody,
    ClausesBody,
    Section,
    /// a path constructor that the expected type's binders expand
    PathConstructorExpanded,
}

/// What a task ran out of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Steps,
    /// work beside evaluation, as `antt-terms` counts it
    Toil,
    /// of values
    Bytes,
    /// of one of a task's tables
    Rows,
    Stack,
    /// a count has no number left
    Ids,
    /// the store of terms of `antt-terms`
    Arena,
    /// the system gives no more
    Memory,
    /// a definition's body is needed, and has not been given yet
    Body,
    /// of the work on the types of a data declaration, which is done once for all tasks; no option raises it
    ForAll,
}

/// Where a task stood when a limit stopped it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stopped {
    pub steps: u64,
    pub at: Option<Place>,
    /// the type expected of that text and its own, if they were being compared
    pub comparing: Option<(Shown, Shown)>,
    /// blanks stood in them, which are shown as they are solved by now
    pub with_blanks: bool,
    /// two calls that the comparison had gone on to compute, the expected side first, and the steps that it took
    pub computing: Option<(Shown, Shown, u64)>,
    /// the text of the comparison that had been put off and was being run again
    pub again: Option<Place>,
    /// what a tactic was deciding, by its number in `Made::remarks`
    pub doing: Option<u32>,
}

/// What a blank stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlankOrigin {
    /// `?`, `?name` or `{! e !}`
    Hole,
    /// `_`
    Written,
    /// the stand-in for the term at the blank's place, whose check waits
    StandIn,
    /// an omitted implicit or instance argument; `by_result`: only the result type determines it
    Implicit {
        head: Thing,
        binder: Thing,
        by_result: bool,
    },
    /// an omitted implicit field
    Field { con: Thing, field: Thing },
    /// a parameter or index of the type that a constructor states for itself; `applied`: as it is applied, not for its whole type
    StatedByCon {
        con: Thing,
        part: Thing,
        applied: bool,
    },
    /// a parameter, index or component of the type to which `from` was refined
    Refined { from: Blank, part: Thing },
    /// what is left of `from` after pruning; `on_behalf`: the blank whose scope forced it, none for an intersection
    Pruned {
        from: Blank,
        on_behalf: Option<Blank>,
    },
    /// a field of `from`, which was split
    Component { from: Blank, field: Thing },
    /// the term of a tactic's call
    Called { tactic: Thing },
    /// the type of an unannotated binder, or of a `let` or `where` binding
