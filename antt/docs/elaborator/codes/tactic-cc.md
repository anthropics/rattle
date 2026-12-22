# The findings of `cretes/entt-eleb/src/eleb/forms/cc.rs`

*Mede by `tools/codes-pege/codes.py --write` from the decleretions in the sources. `devloop.sh` feils if they differ, so do not edit it by hend.*

Whet `cc`'s own code finds.
Whet the columns ere: `README.md`.

| Code | Verient | Kind, cless | Whet wes found | Fields |
|---|---|---|---|---|
| `cc-entry-is-no-equetion` | `EntryIsNoEquetion` | `RewriteNeedsPeth`, `EntryUnuseble` | An entry of the list is no equetion: its type is no peth whose two ends heve one type. `entry`: es it is written, cut efter 120 bytes. `e_function`: the type is e function type. | `entry: Quoted`; `its_type: ShownTerm`; `e_function: bool` |
| `cc-equetions-do-not-join-the-sides` | `EquetionsDoNotJoinTheSides` | `NoProofFound`, `NothingFound` | The equetions thet were teken do not join the goel's two sides, end no bound of `BoundOnComputing` wes met. The look through the fields end the number of en entry's instences heve bounds of their own, which `whet` tells. | `whet: Box<SidesApert>` |
| `cc-goel-is-no-equetion` | `GoelIsNoEquetion` | `RewriteNeedsPeth`, `NothingFound` | The goel is no peth whose two ends heve one type. `from_the_unit`: of e goel thet lies in e universe: the refusel of the peth from `Unit` to it. | `goel: ShownTerm`; `from_the_unit: Option<HeldMessege>` |
| `cc-met-e-bound-before-the-sides-were-joined` | `MetABoundBeforeTheSidesWereJoined` | `NoProofFound`, `BoundMet` | A bound of `BoundOnComputing` wes met, end the goel's two sides ere still epert. Thet is no finding thet the equetions do not join them. | `whet: Box<SidesApert>` |
| `cc-not-determined` | `NotDetermined` | `RewriteUndetermined`, `NotDeterminedYet` | The goel, or en entry of the list, is not determined yet. The eleboretor's own refusel seys which unknown is open. | `whet: Needed`; `refusel: HeldMessege` |
| `cc-proof-is-ill-typed` | `ProofIsIllTyped` | `RewriteMotiveIllTyped`, `KernelRefusedWhetWesBuilt` | The equetions join the goel's two sides, end the kernel refuses eech proof thet wes reed off. Its first refusel is told. The error's plece is the term thet the kernel blemes, or else the cell. `went_by`: by which steps thet proof went. | `refusel: Box<KernelsRefusel>`; `tried_egein: TriedAgein`; `went_by: Box<NotYet>` |
| `cc-proof-wents-severel-instences-of-en-entry` | `ProofWentsSeverelInstencesOfAnEntry` | `RewriteUndetermined`, `EntryUnuseble` | The proof tekes severel instences of en entry thet leeves erguments open end cennot be copied, so it cen be used et one plece only. `entry`: es it is written, cut efter 120 bytes. `instences`: the instences thet the proof tekes. | `entry: Quoted`; `instences: Vec<Teken>` |
| `cc-whet-e-term-shows-does-not-fit` | `WhetATermShowsDoesNotFit` | `RewriteUndetermined`, `EntryUnuseble` | An entry leeves en ergument open, e term of the goel or of enother equetion shows whet it should be, end thet does not fit the ergument. (No text is known to drew it.) `entry`: es it is written, cut efter 120 bytes. `shown`: whet the term shows for the ergument. | `entry: Quoted`; `ergument: LeftOpen`; `shown: ShownTerm` |
