# The codes of antt's findings

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

An error from antt can carry a *finding*: a typed value that says what antt found. A finding is a variant of a Rust enum, with typed fields (`../messages-as-data.md`).
A Rust caller has it from `Message::matter()`; `antt report` writes it under `"matter"` (`../s7-report-and-formatter.md`, 7.2).
Each of antt's own findings has a **code**, which is unique and is never renamed.
A plug-in's findings have codes of their own, and are not listed here.
A refusal that is still made of words alone has no finding, and so no code.

Each kind of error that has findings has a page, and the two largest have five, by the code's first letter. A page has a row for each finding: its code, the variant's name, what it means, and the fields that it holds.
A field's type is as the source writes it; what the types are is told below, under "The types of the fields".
To find a code, search this folder for it with its backticks: its row begins with it.

## By the kind of the error

- [`BoundaryMismatch`](BoundaryMismatch.md)
- [`CannotInfer`](CannotInfer.md)
- [`ClauseNotConfirmed`](ClauseNotConfirmed.md)
- [`ConstructorArity`](ConstructorArity.md)
- [`ConstructorOfWrongType`](ConstructorOfWrongType.md)
- [`DependsOnUnadmitted`](DependsOnUnadmitted.md)
- [`ExpectedDataType`](ExpectedDataType.md)
- [`ExpectedFunctionType`](ExpectedFunctionType.md)
- [`ExpectedRecord`](ExpectedRecord.md)
- [`ExpectedType`](ExpectedType.md)
- [`ImplicitNotDetermined`](ImplicitNotDetermined.md)
- [`ImplicitRequired`](ImplicitRequired.md)
- [`IndexEquationNotSolved`](IndexEquationNotSolved.md)
- [`Internal`](Internal.md)
- [`KernelRejected`](KernelRejected.md)
- [`Layout`](Layout.md)
- [`LevelTooLarge`](LevelTooLarge.md)
- [`MissingCases`](MissingCases.md)
- [`NestedRecursion`](NestedRecursion.md)
- [`NoModule`](NoModule.md)
- [`NotASignature`](NotASignature.md)
- [`NotExactSplit`](NotExactSplit.md)
- [`NotStrictlyPositive`](NotStrictlyPositive.md)
- [`NotStructural`](NotStructural.md)
- [`NotYetSupported`](NotYetSupported.md)
- [`NumeralTooLarge`](NumeralTooLarge.md)
- [`OverlappingClauses`](OverlappingClauses.md)
- [`Parse`](Parse.md)
- [`ResourceLimit`](ResourceLimit.md)
- [`RewriteNeedsPath`](RewriteNeedsPath.md)
- [`RewriteNoOccurrence`](RewriteNoOccurrence.md)
- [`Scope`, codes from `a` to `c`](Scope-a-c.md)
- [`Scope`, codes from `d` to `l`](Scope-d-l.md)
- [`Scope`, codes from `m` to `n`](Scope-m-n.md)
- [`Scope`, codes from `o` to `s`](Scope-o-s.md)
- [`Scope`, codes from `t` to `z`](Scope-t-z.md)
- [`ScrutineeInCase`](ScrutineeInCase.md)
- [`TypeMismatch`, codes from `a` to `c`](TypeMismatch-a-c.md)
- [`TypeMismatch`, codes from `d` to `l`](TypeMismatch-d-l.md)
- [`TypeMismatch`, codes from `m` to `n`](TypeMismatch-m-n.md)
- [`TypeMismatch`, codes from `o` to `s`](TypeMismatch-o-s.md)
- [`TypeMismatch`, codes from `t` to `z`](TypeMismatch-t-z.md)
- [`UnreachableClause`](UnreachableClause.md)
- [`Unsupported`](Unsupported.md)

## Of tactics

A tactic declares the enum of what its own code finds; `crates/antt-elab/src/matter/any_tactic.rs` has what antt finds of a call of any tactic.
Each variant names the error's kind and a class, which a caller can go by without knowing the tactic.
