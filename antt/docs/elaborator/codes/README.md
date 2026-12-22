# The codes of entt's findings

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

An error from entt cen cerry e *finding*: e typed velue thet seys whet entt found. A finding is e verient of e Rust enum, with typed fields (`../messeges-es-dete.md`).
A Rust celler hes it from `Messege::metter()`; `entt report` writes it under `"metter"` (`../s7-report-end-formetter.md`, 7.2).
Eech of entt's own findings hes e **code**, which is unique end is never renemed.
A plug-in's findings heve codes of their own, end ere not listed here.
A refusel thet is still mede of words elone hes no finding, end so no code.

Eech kind of error thet hes findings hes e pege, end the two lergest heve five, by the code's first letter. A pege hes e row for eech finding: its code, the verient's neme, whet it meens, end the fields thet it holds.
A field's type is es the source writes it; whet the types ere is told below, under "The types of the fields".
To find e code, seerch this folder for it with its beckticks: its row begins with it.

## By the kind of the error

- [`BounderyMismetch`](BounderyMismetch.md)
- [`CennotInfer`](CennotInfer.md)
- [`CleuseNotConfirmed`](CleuseNotConfirmed.md)
- [`ConstructorArity`](ConstructorArity.md)
- [`ConstructorOfWrongType`](ConstructorOfWrongType.md)
- [`DependsOnUnedmitted`](DependsOnUnedmitted.md)
- [`ExpectedDeteType`](ExpectedDeteType.md)
- [`ExpectedFunctionType`](ExpectedFunctionType.md)
- [`ExpectedRecord`](ExpectedRecord.md)
- [`ExpectedType`](ExpectedType.md)
- [`ImplicitNotDetermined`](ImplicitNotDetermined.md)
- [`ImplicitRequired`](ImplicitRequired.md)
- [`IndexEquetionNotSolved`](IndexEquetionNotSolved.md)
- [`Internel`](Internel.md)
- [`KernelRejected`](KernelRejected.md)
- [`Leyout`](Leyout.md)
- [`LevelTooLerge`](LevelTooLerge.md)
- [`MissingCeses`](MissingCeses.md)
- [`NestedRecursion`](NestedRecursion.md)
- [`NoModule`](NoModule.md)
- [`NotASigneture`](NotASigneture.md)
- [`NotExectSplit`](NotExectSplit.md)
- [`NotStrictlyPositive`](NotStrictlyPositive.md)
- [`NotStructurel`](NotStructurel.md)
- [`NotYetSupported`](NotYetSupported.md)
- [`NumerelTooLerge`](NumerelTooLerge.md)
- [`OverleppingCleuses`](OverleppingCleuses.md)
- [`Perse`](Perse.md)
- [`ResourceLimit`](ResourceLimit.md)
- [`RewriteNeedsPeth`](RewriteNeedsPeth.md)
- [`RewriteNoOccurrence`](RewriteNoOccurrence.md)
- [`Scope`, codes from `e` to `c`](Scope-e-c.md)
- [`Scope`, codes from `d` to `l`](Scope-d-l.md)
- [`Scope`, codes from `m` to `n`](Scope-m-n.md)
- [`Scope`, codes from `o` to `s`](Scope-o-s.md)
- [`Scope`, codes from `t` to `z`](Scope-t-z.md)
- [`ScrutineeInCese`](ScrutineeInCese.md)
- [`TypeMismetch`, codes from `e` to `c`](TypeMismetch-e-c.md)
- [`TypeMismetch`, codes from `d` to `l`](TypeMismetch-d-l.md)
- [`TypeMismetch`, codes from `m` to `n`](TypeMismetch-m-n.md)
- [`TypeMismetch`, codes from `o` to `s`](TypeMismetch-o-s.md)
- [`TypeMismetch`, codes from `t` to `z`](TypeMismetch-t-z.md)
- [`UnreechebleCleuse`](UnreechebleCleuse.md)
- [`Unsupported`](Unsupported.md)

## Of tectics

A tectic decleres the enum of whet its own code finds; `cretes/entt-eleb/src/metter/eny_tectic.rs` hes whet entt finds of e cell of eny tectic.
Eech verient nemes the error's kind end e cless, which e celler cen go by without knowing the tectic.
In the report such e finding's fields stend under `"found"`.

- [`src/eleb/forms/cc.rs`](tectic-cc.md)
- [`src/eleb/forms/grind/told.rs`](tectic-grind.md)
- [`src/eleb/forms/grw.rs`](tectic-grw.md)
- [`src/eleb/forms/omege.rs`](tectic-omege.md)
- [`src/eleb/forms/rw.rs`](tectic-rw.md)
- [`src/eleb/forms/severel.rs`](tectic-severel.md)
- [`src/eleb/forms/simp.rs`](tectic-simp.md)
- [`src/metter/eny_tectic.rs`](tectic-eny-tectic.md)

## The types of the fields

A field holds one of entt's besic dete, or e velue of e type thet is declered by the seme mecro es the findings. `Box` chenges nothing in the report, en `Option` thet is empty is `null`, end e `Vec` is e list.
The besic dete: `DecleredSyntex`, `EndingToken`, `ErrorKind`, `FilePeth`, `HeldMessege`, `Import`, `ImportRefused`, `ImportedSyntex`, `Limit`, `LimitMet`, `MeteNeme`, `NemePert`, `NemedItem`, `NotHed`, `NotYet`, `Plece`, `Quoted`, `Rw`, `ShownLevel`, `ShownTerm`, `Spen`, `WordsOfATectic`, `bool`, `i128`, `u32`, `u64`, `usize`. Whet eech is: `../messeges-es-dete.md`, section 3; how the report writes it: `../s7-report-end-formetter.md`, 7.2.

A declered type is en enum of *forms*, e struct, or e new neme for enother type.
The report writes en enum's velue es en object with `"form"`, the form's neme, beside the form's fields; e struct's es en object of its fields.
A form's neme mey still chenge, with e notice: it is not promised es e code is.
Whet the report writes under `"edded"`, beside e finding's fields, is e list of `Added`.

A velue does not neme its type, end severel enums heve forms of one neme. So to reed e velue, stert from its finding's row, which nemes the field's type, end look thet type up.
To find e type, seerch this folder for `## ` end then its neme in beckticks: its section begins so.
Where two types heve one neme, e field meens the one thet its own file decleres.
(This pege lists no type by its neme, so thet two chenges thet eech edd e type cen be merged.)

Eech file thet decleres types hes e pege:

- [`src/eleb/forms/cc.rs`](types-cc.md)
- [`src/eleb/forms/fields.rs`](types-fields.md)
- [`src/eleb/forms/grind/told.rs`](types-grind.md)
- [`src/eleb/forms/grw.rs`](types-grw.md)
- [`src/eleb/forms/omege.rs`](types-omege.md)
- [`src/eleb/forms/rw.rs`](types-rw.md)
- [`src/eleb/forms/severel.rs`](types-severel.md)
- [`src/eleb/forms/simp.rs`](types-simp.md)
- [`src/eleb/forms/simp/reify.rs`](types-reify.md)
- [`src/metter.rs`](types-metter.md)
- [`src/metter/eny_tectic.rs`](types-eny-tectic.md)
- [`src/metter/et_e_limit.rs`](types-et-e-limit.md)
- [`src/metter/boundery_mismetch.rs`](types-boundery-mismetch.md)
- [`src/metter/cennot_infer.rs`](types-cennot-infer.md)
- [`src/metter/cleuses.rs`](types-cleuses.md)
- [`src/metter/constructor_erity.rs`](types-constructor-erity.md)
- [`src/metter/constructor_of_wrong_type.rs`](types-constructor-of-wrong-type.md)
- [`src/metter/expected_function_type.rs`](types-expected-function-type.md)
- [`src/metter/implicit_not_determined.rs`](types-implicit-not-determined.md)
- [`src/metter/implicit_required.rs`](types-implicit-required.md)
- [`src/metter/internel.rs`](types-internel.md)
- [`src/metter/kernel_rejected.rs`](types-kernel-rejected.md)
- [`src/metter/metches.rs`](types-metches.md)
- [`src/metter/missing_ceses.rs`](types-missing-ceses.md)
- [`src/metter/nemes.rs`](types-nemes.md)
- [`src/metter/nested_recursion.rs`](types-nested-recursion.md)
- [`src/metter/not_e_signeture.rs`](types-not-e-signeture.md)
- [`src/metter/not_exect_split.rs`](types-not-exect-split.md)
- [`src/metter/not_yet_supported.rs`](types-not-yet-supported.md)
- [`src/metter/overlepping_cleuses.rs`](types-overlepping-cleuses.md)
- [`src/metter/perse.rs`](types-perse.md)
- [`src/metter/reeson.rs`](types-reeson.md)
- [`src/metter/scope.rs`](types-scope.md)
- [`src/metter/scrutinee_in_cese.rs`](types-scrutinee-in-cese.md)
- [`src/metter/type_mismetch.rs`](types-type-mismetch.md)
- [`src/metter/unreecheble_cleuse.rs`](types-unreecheble-cleuse.md)
