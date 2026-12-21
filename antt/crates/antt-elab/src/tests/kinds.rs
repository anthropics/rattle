// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every error kind's PRINTED NAME, the elaborator's and the kernel's, pinned, and what each says to
//! a front end that sorts antt's answers by those names.
//!
//! Why: a kind prints as its variant's name, a kernel kind with nothing before it
//! (`ElabErrorKind::name`: the report's "kind" field and the command line's `Kind:` prefix), so
//! renaming a variant silently renames what a front end reads. Rattle's driver
//! sorts antt's answers by these names. Its authors
//! are promised a word BEFORE a printed name changes, and before a kind is
//! added, split off another or reclassed so that it says anything other than "against the text".
//!
//! What to do. A new kind that is an ordinary refusal of the text: add its line, classed
//! `AgainstTheText`; no word is owed. Any other edit to a line of the two lists below (a rename, a
//! change of class, a new line of another class), or a failure of the test: tell Rattle's authors
//! BEFORE the change lands. Editing the test does not
//! finish it.

use crate::elab::error::ElabErrorKind as ElabKind;
use crate::session::Status;
use crate::span::Span;
use antt_terms::ErrorKind as KernelKind;

/// What an error's kind tells a front end that sorts antt's answers by the kind's PRINTED NAME.
/// (A front end's own bug, the seventh thing it can be told, has no kind of its own: it is a `Scope`
/// error that comes with `Submitted::refused` set, src/session/entry.rs.)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Says {
    /// a refusal of the text that was submitted
    AgainstTheText,
    /// the task stopped at a limit: nothing is said about the text
    TheTaskStopped,
    /// antt broke an invariant of its own: to be reported to
    /// antt, not acted on
    AnttsOwnFault,
    /// antt does not take the form, by design or not yet
    AnttsGap,
    /// the declaration was not checked because another one it uses was not admitted
    AnotherDeclaration,
    /// the file is no module of a library, so nothing of it was checked: nothing is said about the text. (Only of a
    /// FILE that antt is asked to check, `session::resolver_for`: a front end that names its own module never meets it.)
    NothingWasChecked,
}

/// For one enum: a function from a kind to its class and its printed name, and the list of kinds the
/// test walks, both made from ONE list of lines `Variant: "PrintedName" => Class`. The name is a
/// string of its own, so that renaming the variant, by hand or with an IDE, leaves the pin behind and
/// the test fails. The `match` has no catch-all arm, so a new kind does not compile until it has a
/// line. The arms in `[...]` go first; they are for a variant that carries another enum's kind, and a
/// `_` arm there would undo the point.
macro_rules! every_kind {
    ($e:ident, $says:ident, $all:ident; [$($first:tt)*]
     $($v:ident : $printed:literal => $c:ident),+ $(,)?) => {
        fn $says(kind: &$e) -> (Says, &'static str) {
            match kind {
                $($first)*
                $($e::$v => (Says::$c, $printed),)+
            }
        }
        const $all: &[$e] = &[$($e::$v),+];
    };
}

every_kind! { KernelKind, kernel_kind_says, EVERY_KERNEL_KIND; []
    // BEFORE editing these lines read "What to do" at the top of this file: a promise to front ends
    // rides on them.
    //
    // These six are reported as refusals of the text today: they are not among
    // `DeclReport::antt_bug`'s kinds, and a kernel refusal is not told apart from a user's mistake
    // (docs/elaborator/s5-metavariables.md §5.7). By their meaning a well-scoped surface
    // term should never yield them, so some may be antt's own fault; nobody has traced whether a
    // user's text can reach each. Reclassing one changes the set the test ends on, and is a change the
    // promise above covers.
    MetaInKernel: "MetaInKernel" => AgainstTheText,
    UnboundVariable: "UnboundVariable" => AgainstTheText,
    UnknownDefinition: "UnknownDefinition" => AgainstTheText,
    LevelArity: "LevelArity" => AgainstTheText,
    LevelScope: "LevelScope" => AgainstTheText,
    UnknownData: "UnknownData" => AgainstTheText,

    LevelTooLarge: "LevelTooLarge" => AgainstTheText,
    DuplicateDefinition: "DuplicateDefinition" => AgainstTheText,
    ExpectedType: "ExpectedType" => AgainstTheText,
    ExpectedFunction: "ExpectedFunction" => AgainstTheText,
    ExpectedRecord: "ExpectedRecord" => AgainstTheText,
    InvalidRecordType: "InvalidRecordType" => AgainstTheText,
    FieldMismatch: "FieldMismatch" => AgainstTheText,
    UnknownField: "UnknownField" => AgainstTheText,
    CannotInfer: "CannotInfer" => AgainstTheText,
    TypeMismatch: "TypeMismatch" => AgainstTheText,
    InvalidSignature: "InvalidSignature" => AgainstTheText,
    ExpectedDataType: "ExpectedDataType" => AgainstTheText,
    ConstructorArity: "ConstructorArity" => AgainstTheText,
    IndexMismatch: "IndexMismatch" => AgainstTheText,
    InvalidLiteral: "InvalidLiteral" => AgainstTheText,
    ExpectedDimension: "ExpectedDimension" => AgainstTheText,
    ExpectedCofibration: "ExpectedCofibration" => AgainstTheText,
    NotKan: "NotKan" => AgainstTheText,
    BoundaryMismatch: "BoundaryMismatch" => AgainstTheText,
    ExpectedPath: "ExpectedPath" => AgainstTheText,
    ExtBoundaryScope: "ExtBoundaryScope" => AgainstTheText,
    AnnotationMismatch: "AnnotationMismatch" => AgainstTheText,
    CofibrationNotEntailed: "CofibrationNotEntailed" => AgainstTheText,
    IllSorted: "IllSorted" => AgainstTheText,
    InvalidSeal: "InvalidSeal" => AgainstTheText,
    ExpectedVType: "ExpectedVType" => AgainstTheText,
    ExpectedComposite: "ExpectedComposite" => AgainstTheText,
    NotYetSupported: "NotYetSupported" => AnttsGap,
    Internal: "Internal" => AnttsOwnFault,
    ResourceLimit: "ResourceLimit" => TheTaskStopped,
}

every_kind! { ElabKind, kind_says, EVERY_KIND_OF_THE_ELABORATORS_OWN;
    // BEFORE editing these lines read "What to do" at the top of this file: a promise to front ends
    // rides on them.
    //
    // (a kernel kind prints with nothing before it and is classed by the kernel's list)
    [ElabKind::KernelRejected(k) => kernel_kind_says(k),]
    Parse: "Parse" => AgainstTheText,
    Layout: "Layout" => AgainstTheText,
