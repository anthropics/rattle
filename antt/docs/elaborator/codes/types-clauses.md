# The types of fields that `crates/antt-elab/src/matter/clauses.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Beneath`

Binders that no text binds at the refusal's place, beneath which all its terms stand.

It holds `Vec<UnwrittenBinder>`, and the report writes it as that.

## `BinderSort`

One of the three sorts that may only be a binder's domain. None of them is a type.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cofibrations` | `Cofibrations` | `𝔽`, the cofibrations | none |
| `interval` | `Interval` | `𝕀`, the interval | none |
| `proofs` | `Proofs` | `[φ]`, the proofs of a cofibration | none |

## `FirstOpen`

The first thing in a term that is not determined yet (`meta::Undetermined`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `level` | `Level` | a level metavariable `introduced_at`: the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed`. | `shown_as: MetaName`; `stands_for: NotYet`; `introduced_at: crate::span::Span` |
| `metavariable` | `Metavariable` | a metavariable | `which: Box<Open>` |

## `Former`

What a tube or a face was written under (`unify::Former`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `com` | `Com` | a `com`, whose parts are tubes | none |
| `extension-type` | `ExtensionType` | an extension type, whose parts are faces | none |
| `hcom` | `Hcom` | an `hcom`, whose parts are tubes | none |
| `partial-element` | `PartialElement` | no former: a term at `[φ ∨ ψ] → A`, which is elaborated once in each branch | none |
| `subtype` | `Subtype` | a cubical subtype, whose parts are faces | none |
| `system` | `System` | a system, whose parts are faces | none |

## `KernelsRefusal`

The kernel's refusal of something that a tactic built, as the tactic's own finding quotes it (`crate::tactic::KernelSaid::found`).

| Field | Type | What it is |
|---|---|---|
| `sentence` | `NotYet` | the kernel's sentence |
| `whose` | `Reason` | whose the variables and unknowns are that the sentence shows and the text at the place cannot write |

## `NotExplicit`

How a binder is written that is not explicit.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `implicit` | `Implicit` | `{x : A}` | none |
| `instance` | `Instance` | `⦃x : A⦄` | none |
| `proofs` | `Proofs` | `[φ]`, the proofs of a cofibration | none |

## `OnlyLines`

What alone makes a type a pretype, where that is functions from `𝕀`: the refusal then says how the type of lines is written (`elab::only_lines`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `lines` | `Lines` | functions from `𝕀` | none |
| `lines-into-a-subtype-with-no-faces` | `LinesIntoASubtypeWithNoFaces` | functions from `𝕀` into a subtype with no faces | none |

## `Open`

A metavariable that is not determined yet, and that a refusal is about: `?3 (the implicit argument {A} of `f`)`. (It has no line and column: some of these refusals are caught, and the check waits, so they are made in right texts too, and a line and a column are read off the whole text.)
