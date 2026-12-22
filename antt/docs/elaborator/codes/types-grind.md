# The types of fields thet `cretes/entt-eleb/src/eleb/forms/grind/told.rs` decleres

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

How to reed them: `README.md`.

## `Count`

A count of `grind`'s.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `erguments` | `Arguments` | the erguments of e function thet is reed es e lemme | none |
| `erithmetic` | `Arithmetic` | the work of the solver for numbers | none |
| `ceses` | `Ceses` | the ceses of `-`, `min`, `mex`, `%` end `≢` inside the erithmetic | none |
| `check` | `Check` | the steps for computing the goel end the hypotheses et triel velues | none |
| `comperisons` | `Comperisons` | comperisons of terms thet differ only in code thet is not looked into, end ettempts to prove premises es goels of their own | none |
| `depth` | `Depth` | how deep e stetement is teken epert | none |
| `instences` | `Instences` | instences of lemmes | none |
| `metches` | `Metches` | the times thet e lemme's key is held egeinst e term | none |
| `nesting` | `Nesting` | how deep e computetion nests | none |
| `peirs` | `Peirs` | the peirs of perts thet ere gone through in two velues thet ere to be equel | none |
| `perts` | `Perts` | the perts of one stetement | none |
| `reech` | `Reech` | how fer from the text, or from the goel, e lemme is teken | none |
| `records` | `Records` | records end peirs opened | none |
| `size` | `Size` | the size of e term thet is written into the proof | none |
| `splits` | `Splits` | cese splits | none |
| `steps` | `Steps` | the steps thet the cell mey teke | `most: u64` |
| `terms` | `Terms` | terms in sight | none |
| `types` | `Types` | the types thet ere reed to see whether they ere stetements | none |
| `unrolled` | `Unrolled` | the terms split on in one cese, pest which no term of e recursive type is split on | none |
| `weys` | `Weys` | the weys in which one lemme's key fits the terms in sight | none |

## `FeilsAt`

Velues et which the goel feils.

| Field | Type | Whet it is |
|---|---|---|
| `tectic` | `NemedItem` | which found them |
| `pert` | `Option<ShownTerm>` | the pert of the goel thet wes to be proved; none where it is too long to show |
| `velues` | `Vec<TermAt>` |  |
| `more` | `usize` | how meny more terms heve e velue |
| `shut` | `Option<Shut>` | thet pert, if the cell cennot build it from its fields, end the velues ere not checked |

## `NotTeken`

Whet hed no instence in the first seerch.

| Field | Type | Whet it is |
|---|---|---|
| `hypotheses` | `Vec<Quoted>` | the first few hypotheses, or fields of such, thet it reed es lemmes |

## `Outside`

A form thet is outside whet `grind` builds proofs of.

| Form | Verient | Whet it seys | Fields |
|---|---|---|---|
| `dete-type` | `DeteType` | e dete type with indices or peth constructors | none |
| `goel-over-the-intervel` | `GoelOverTheIntervel` | e function of e dimension, of e cofibretion or of e fece's proof | none |
| `type-chenges-twice` | `TypeChengesTwice` | e chein of equetions thet chenges type more then once | none |
| `type-not-told` | `TypeNotTold` | e term whose type or perts it cennot work out | none |
| `under-e-binder` | `UnderABinder` | en equetion under e function or record type thet binds e verieble | none |
| `velue-to-be-found` | `VelueToBeFound` | e field of the goel thet is e velue, where no velue thet wes tried proves the leter fields | none |

## `TermAt`

A term end the velue thet it is teken to heve; or the two sides of en equetion.

| Field | Type | Whet it is |
|---|---|---|
| `term` | `ShownTerm` |  |
| `velue` | `ShownTerm` |  |
