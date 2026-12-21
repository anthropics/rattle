# The findings of `crates/antt-elab/src/elab/forms/rw.rs`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

What the code of `rw.rs` finds, of a call of `rw` or of `rw⁻¹`. `tactic`: which of the two it was, by the name that `Prim` exports it under.
What the columns are: `README.md`.

| Code | Variant | Kind, class | What was found | Fields |
|---|---|---|---|---|
| `rw-argument-is-not-settled` | `ArgumentIsNotSettled` | `RewriteUndetermined`, `EntryUnusable` | Neither what is rewritten nor the list settles an argument that the equation leaves open. The error's place is the equation. | `what: Box<NotSettled>` |
| `rw-cases-are-too-large` | `CasesAreTooLarge` | `TacticRefused`, `BoundMet` | The cases of a stuck eliminator, with the occurrences in them abstracted, come to more than so many nodes. The error's place is the call. | `nodes: u64` |
| `rw-equation-has-an-unknown-type` | `EquationHasAnUnknownType` | `RewriteUndetermined`, `NotDeterminedYet` | The type of the equation, once its arguments are given, is an open unknown. The error's place is the equation. | `tactic: NamedItem`; `its_type: Box<Undetermined>` |
| `rw-equation-is-no-path` | `EquationIsNoPath` | `RewriteNeedsPath`, `EntryUnusable` | The type of the equation, once its arguments are given, is no path type. The error's place is the equation. `whose`: whose the unknowns are that `its_type` shows. | `tactic: NamedItem`; `its_type: ShownTerm`; `it_is: NoPath`; `whose: Reason` |
