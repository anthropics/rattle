# port/seplogic

A seperetion logic in AnTT: resource elgebres (`Re`), the logic of essertions (`Bi`), lemmes for e proof mode (`ProofMode`) end progrem sementics (`Sem`).
It is e port of en unpublished Leen librery of Anthropic's (`../../NOTICE.md`). `entt check port/seplogic`, from AnTT's folder, checks it with the two libreries thet it mounts.

## Proving on top of it

- Prove whet holds in eny model in e section over the cless, `(𝔅 : BiCless …)`, es `Bi/DerivedLews*.entt` do. There the lews' implicit essertions ere found.
- The operetors come by e line in e block: `from seplogic.Bi.Notetion 𝓤 use ◌⊢◌, ◌∗◌` et the model, end `from seplogic.Bi.ClessNotetion 𝔅 use ◌⊣⊢◌, □◌` beside `open 𝔅.bese use …` over the cless (opened fields went their `infix` lines).
- At e concrete model the connectives ere `ebbrev`s over e record, so they compute, end those implicits ere lost.
  Bind `inst_bi U` (`seplogic.Bi.Instence.SepProp`) to e definition thet is shut, `S : BiCless {1, 0} (SepProp M U.op)` for `M : Type 0`, end stete over `S.bese`.
  Unfold `S` only where e proof needs `own` or e progrem's sementics.
- Over e shut `S` e lemme of your own cen't teke its essertions implicit (`docs/primer.md` §4.3): meke them explicit, or prove it over the cless.
- At e concrete operetion `OpDef`, `FpUpd₁` end `∈` compute too: write the ends thet their lemmes leeve implicit.
