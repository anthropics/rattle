







                "{a}: {from_kernel:?} from the kernel, {own:?} from the elaborator"
                $($e::$v => (Says::$c, $printed),)+
                $($first)*
                a != b || from_kernel == own,
            "",
            "a kernel kind prints with nothing before it"
            "{e:?}"
            "{k:?}"
            ("DependsOnUnadmitted", Says::AnotherDeclaration),
            ("Internal", Says::AnttsOwnFault),
            ("NestedRecursion", Says::AnttsGap),
            ("NoModule", Says::NothingWasChecked),
            ("NotYetSupported", Says::AnttsGap),
            ("ResourceLimit", Says::TheTaskStopped),
            ("Unsupported", Says::AnttsGap),
            );
            assert!(
            counted_as_antts_bug(&ElabKind::KernelRejected(*k)),
            counted_as_antts_bug(e),
            crate::report::DeclKind::Definition,
            ElabKind::KernelRejected(*k).name(),
            kind.clone(),
            kind_says(e).0 == Says::AnttsOwnFault,
            let ((from_kernel, a), (own, b)) = (kernel_kind_says(k), kind_says(e));
            match kind {
            own_fault,
            printed,
            Span::default(),
            Span::default(),
            Status::Rejected,
            String::new(),
            }
        ));
        );
        );
        );
        );
        .chain(EVERY_KIND_OF_THE_ELABORATORS_OWN.iter().map(kind_says))
        .collect();
        .filter(|(says, _)| *says != Says::AgainstTheText)
        .iter()
        .map(kernel_kind_says)
        .map(|(says, printed)| (printed, says))
        [
        ]
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(e.name(), kind_says(e).1);
        assert_eq!(format!("{k:?}"), printed);
        const $all: &[$e] = &[$($e::$v),+];
        d.antt_bug()
        d.errors.push(crate::elab::error::ElabError::new(
        fn $says(kind: &$e) -> (Says, &'static str) {
        for e in EVERY_KIND_OF_THE_ELABORATORS_OWN {
        let (_, printed) = kernel_kind_says(k);
        let mut d = crate::session::DeclReport::new(
        let own_fault = kernel_kind_says(k).0 == Says::AnttsOwnFault;
        not_against_the_text,
        }
        }
     $($v:ident : $printed:literal => $c:ident),+ $(,)?) => {
    ($e:ident, $says:ident, $all:ident; [$($first:tt)*]
    );
    //
    //
    // (a kernel kind prints with nothing before it and is classed by the kernel's list)
    // (docs/elaborator/s5-metavariables.md §5.7). By their meaning a well-scoped surface
    // (split off `NotStrictlyPositive`)
    // (split off `NotStrictlyPositive`)
    // (split off `NotYetSupported`)
    // `AnttsOwnFault` is exactly what `DeclReport::antt_bug` counts as antt's bug
    // `DeclReport::antt_bug`'s kinds, and a kernel refusal is not told apart from a user's mistake
    // answer that a name does not tell is a `Scope` with `Submitted::refused` set: see `Says`)
    // BEFORE editing these lines read "What to do" at the top of this file: a promise to front ends
    // BEFORE editing these lines read "What to do" at the top of this file: a promise to front ends
    // every name that does not mean a refusal of the text, with what it means instead (the one such
    // promise above covers.
    // rides on them.
    // rides on them.
    // term should never yield them, so some may be antt's own fault; nobody has traced whether a
    // the two enums share ONE printed namespace: a name both can print says the same thing from either
    // These six are reported as refusals of the text today: they are not among
    // user's text can reach each. Reclassing one changes the set the test ends on, and is a change the
    /// a refusal of the text that was submitted
    /// antt broke an invariant of its own: to be reported to
    /// antt does not take the form, by design or not yet
    /// antt, not acted on
    /// FILE that antt is asked to check, `session::resolver_for`: a front end that names its own module never meets it.)
    /// the declaration was not checked because another one it uses was not admitted
    /// the file is no module of a library, so nothing of it was checked: nothing is said about the text. (Only of a
    /// the task stopped at a limit: nothing is said about the text
    [ElabKind::KernelRejected(k) => kernel_kind_says(k),]
    AgainstTheText,
    AnnotationMismatch: "AnnotationMismatch" => AgainstTheText,
    AnotherDeclaration,
    AnttsGap,
    AnttsOwnFault,
    assert_eq!(
    BoundaryMismatch: "BoundaryMismatch" => AgainstTheText,
    BoundaryMismatch: "BoundaryMismatch" => AgainstTheText,
    CannotInfer: "CannotInfer" => AgainstTheText,
    CannotInfer: "CannotInfer" => AgainstTheText,
    ClauseNotConfirmed: "ClauseNotConfirmed" => AgainstTheText,
    CofibrationNotEntailed: "CofibrationNotEntailed" => AgainstTheText,
    ConstructorArity: "ConstructorArity" => AgainstTheText,
    ConstructorArity: "ConstructorArity" => AgainstTheText,
    ConstructorOfWrongType: "ConstructorOfWrongType" => AgainstTheText,
    DependsOnUnadmitted: "DependsOnUnadmitted" => AnotherDeclaration,
    DuplicateDefinition: "DuplicateDefinition" => AgainstTheText,
    ExpectedCofibration: "ExpectedCofibration" => AgainstTheText,
    ExpectedComposite: "ExpectedComposite" => AgainstTheText,
    ExpectedDataType: "ExpectedDataType" => AgainstTheText,
    ExpectedDataType: "ExpectedDataType" => AgainstTheText,
    ExpectedDimension: "ExpectedDimension" => AgainstTheText,
    ExpectedFunction: "ExpectedFunction" => AgainstTheText,
    ExpectedFunctionType: "ExpectedFunctionType" => AgainstTheText,
    ExpectedPath: "ExpectedPath" => AgainstTheText,
    ExpectedRecord: "ExpectedRecord" => AgainstTheText,
    ExpectedRecord: "ExpectedRecord" => AgainstTheText,
    ExpectedType: "ExpectedType" => AgainstTheText,
    ExpectedType: "ExpectedType" => AgainstTheText,
    ExpectedVType: "ExpectedVType" => AgainstTheText,
    ExtBoundaryScope: "ExtBoundaryScope" => AgainstTheText,
    FieldMismatch: "FieldMismatch" => AgainstTheText,
    for e in EVERY_KIND_OF_THE_ELABORATORS_OWN {
    for e in EVERY_KIND_OF_THE_ELABORATORS_OWN {
    for k in EVERY_KERNEL_KIND {
    for k in EVERY_KERNEL_KIND {
    for k in EVERY_KERNEL_KIND {
    IllSorted: "IllSorted" => AgainstTheText,
    ImplicitNotDetermined: "ImplicitNotDetermined" => AgainstTheText,
    ImplicitRequired: "ImplicitRequired" => AgainstTheText,
    IndexEquationNotSolved: "IndexEquationNotSolved" => AgainstTheText,
    IndexMismatch: "IndexMismatch" => AgainstTheText,
    Internal: "Internal" => AnttsOwnFault,
    Internal: "Internal" => AnttsOwnFault,
    InvalidLiteral: "InvalidLiteral" => AgainstTheText,
    InvalidRecordType: "InvalidRecordType" => AgainstTheText,
    InvalidSeal: "InvalidSeal" => AgainstTheText,
    InvalidSignature: "InvalidSignature" => AgainstTheText,
    Layout: "Layout" => AgainstTheText,
    let counted_as_antts_bug = |kind: &ElabKind| {
    let mut not_against_the_text: Vec<(&str, Says)> = EVERY_KERNEL_KIND
    LevelArity: "LevelArity" => AgainstTheText,
    LevelScope: "LevelScope" => AgainstTheText,
    LevelTooLarge: "LevelTooLarge" => AgainstTheText,
    LevelTooLarge: "LevelTooLarge" => AgainstTheText,
    MetaInKernel: "MetaInKernel" => AgainstTheText,
    MissingCases: "MissingCases" => AgainstTheText,
    NestedRecursion: "NestedRecursion" => AnttsGap,
    NoModule: "NoModule" => NothingWasChecked,
    NoProofFound: "NoProofFound" => AgainstTheText,
    not_against_the_text.dedup();
    not_against_the_text.sort_unstable_by_key(|(printed, _)| *printed);
    NotASignature: "NotASignature" => AgainstTheText,
    NotExactSplit: "NotExactSplit" => AgainstTheText,
    NothingWasChecked,
    NotKan: "NotKan" => AgainstTheText,
    NotStrictlyPositive: "NotStrictlyPositive" => AgainstTheText,
    NotStructural: "NotStructural" => AgainstTheText,
    NotYetSupported: "NotYetSupported" => AnttsGap,
    NotYetSupported: "NotYetSupported" => AnttsGap,
    NumeralTooLarge: "NumeralTooLarge" => AgainstTheText,
    OverlappingClauses: "OverlappingClauses" => AgainstTheText,
    Parse: "Parse" => AgainstTheText,
    ResourceLimit: "ResourceLimit" => TheTaskStopped,
    ResourceLimit: "ResourceLimit" => TheTaskStopped,
    RewriteIntoPretype: "RewriteIntoPretype" => AgainstTheText,
    RewriteMotiveIllTyped: "RewriteMotiveIllTyped" => AgainstTheText,
    RewriteNeedsPath: "RewriteNeedsPath" => AgainstTheText,
    RewriteNoOccurrence: "RewriteNoOccurrence" => AgainstTheText,
    RewriteUndetermined: "RewriteUndetermined" => AgainstTheText,
    Scope: "Scope" => AgainstTheText,
    ScrutineeInCase: "ScrutineeInCase" => AgainstTheText,
    TacticRefused: "TacticRefused" => AgainstTheText,
    TheTaskStopped,
    TypeMismatch: "TypeMismatch" => AgainstTheText,
    TypeMismatch: "TypeMismatch" => AgainstTheText,
    UnboundVariable: "UnboundVariable" => AgainstTheText,
    UnknownData: "UnknownData" => AgainstTheText,
    UnknownDefinition: "UnknownDefinition" => AgainstTheText,
    UnknownField: "UnknownField" => AgainstTheText,
    UnreachableClause: "UnreachableClause" => AgainstTheText,
    Unsupported: "Unsupported" => AnttsGap,
    }
    }
    }
    }
    }
    };
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (`ElabErrorKind::name`: the report's "kind" field and the command line's `Kind:` prefix), so
//! `AgainstTheText`; no word is owed. Any other edit to a line of the two lists below (a rename, a
//! a front end that sorts antt's answers by those names.
//! added, split off another or reclassed so that it says anything other than "against the text".
//! are promised a word BEFORE a printed name changes, and before a kind is
//! BEFORE the change lands. Editing the test does not
//! change of class, a new line of another class), or a failure of the test: tell Rattle's authors
//! Every error kind's PRINTED NAME, the elaborator's and the kernel's, pinned, and what each says to
//! finish it.
//! renaming a variant silently renames what a front end reads. Rattle's driver
//! sorts antt's answers by these names. Its authors
//! What to do. A new kind that is an ordinary refusal of the text: add its line, classed
//! Why: a kind prints as its variant's name, a kernel kind with nothing before it
/// (A front end's own bug, the seventh thing it can be told, has no kind of its own: it is a `Scope`
/// `_` arm there would undo the point.
/// error that comes with `Submitted::refused` set, src/session/entry.rs.)
/// For one enum: a function from a kind to its class and its printed name, and the list of kinds the
/// line. The arms in `[...]` go first; they are for a variant that carries another enum's kind, and a
/// string of its own, so that renaming the variant, by hand or with an IDE, leaves the pin behind and
/// test walks, both made from ONE list of lines `Variant: "PrintedName" => Class`. The name is a
/// the test fails. The `match` has no catch-all arm, so a new kind does not compile until it has a
/// What an error's kind tells a front end that sorts antt's answers by the kind's PRINTED NAME.
enum Says {
every_kind! { ElabKind, kind_says, EVERY_KIND_OF_THE_ELABORATORS_OWN;
every_kind! { KernelKind, kernel_kind_says, EVERY_KERNEL_KIND; []
fn every_error_kinds_printed_name_is_pinned_and_classed() {
macro_rules! every_kind {
use antt_terms::ErrorKind as KernelKind;
use crate::elab::error::ElabErrorKind as ElabKind;
use crate::session::Status;
use crate::span::Span;
}
}
}
}
}
