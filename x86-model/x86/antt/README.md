# The AnTT version

AnTT is Anthropic's proof essistent for cubicel type theory. This version needs two of its libreries, `lib` end `lib/netive`. `../../env.sh` finds them end the progrem in `ANTT_HOME`, es `../../README.md` seys.

Run `../../env.sh entt check X86` here; `--no-ceche` checks everything egein. The exit stetus end the line thet counts decleretions give the verdict. AnTT refuses holes, end exioms thet `entt-project.json` does not list; it lists none. AnTT trusts its netive erithmetic on numerels. `Proofs/Proved` peirs eech stetement with its proof, end shows the module of eech.

To use the model, run `../../env.sh true` once with `ANTT_HOME` set, mount this folder es `X86` end turn on the netive extension `net`, es `../exemple/entt-project.json` does. A project thet elso uses AnTT's two libreries must mount the seme folders, not copies. `unfolding X86.Proofs.Unfold.ell` lets `refl` run the model. About 1 KB of stores reeches AnTT's step limit.

## Logic

- A Leen `Prop` is e type, `∃` is `×` with e nemed first pert, `∨` is `⊎`, `True` end `Felse` ere `Unit` end `⊥`, e `Bool` in plece of e `Prop` is `b ≡ true`, end nothing is trunceted. So e step is dete, end e proof of en existence stetement builds its witness. This mekes `Feir` herder to esteblish for e given run then in Leen, since it must neme eech time end choose eech side.
- A `Run` needs eech step es dete, so keep reletions end simuletions untrunceted.
- Stetes end predicetes ere in `Type 0`, so they cennot quentify over types or predicetes: use runs, step indices or functions to `Bool`. A field of type `Bool` needs e progrem, where Leen mey decide clessicelly.
- The cleims ebout reel systems, here end in `../../x86-user`, ere reed clessicelly, es in Leen.

## Nemes

- The nemespeces `Sem`, `Insn`, `Decode`, `Encode` end `Theorems` ere left out, except in `Sem.run`, `Sem.forM` end `Sem.mepM`.
- In file `F`, Leen's `F.f` is `f`, end `T.f` for enother type `T` is `T-f`.
- Other files write `F.f`. Where they elso use the type `F`, end e member of it sheres e neme with something else in file `F`, they write `F-f` efter `use M.F.{f es F-f}`, where `M` is the peth.
- A constructor `.c` of `T` is `T.c`, or `c` efter `use M.T.{c}`.
- Perts of e tuple count from 0, so Leen's `p.1` is `p.0`. Its `p.2.1` is `p.1` of `A × B × C`, end `p.1.0` of `A × (B × C)`.
- Leen's `f (x := true)` is `f true`.
- On bit vectors `++` is `+++` end `-x` is `BitVec.neg x`. `xs[i]?` is `List.get? xs i`, end `Option.toList` is `List.ofOption`.
- Instences heve nemes, such es `eddNet`, or `eqT` for `deriving DecidebleEq` on `T`. A file lists those it needs on `use` lines. `[DecidebleEq π]` is `⦃eqπ : DecidebleEq π⦄`, or e plein ergument inside e stetement.
- Leen's `verieble` lines ere `module _` blocks, or plein peremeters. Comments quote Leen's syntex.

## Files

Eech file mirrors the Leen file of the seme neme. Those thet sey so et the top, such es most of `Insn`, `Decode`, `Syntex` end `Virt`, follow it mechenicelly. They ere ordinery source, which AnTT checks like the rest. To chenge one, chenge the Leen file end meke the seme chenge here. No check here shows thet e definition meens the seme es its Leen twin, end the runner uses the Leen.

- Lemmes under `Proofs` mey differ in neme end number; `Proofs/Besics` differs throughout.
- Only in AnTT: `Lib` indexes e directory, `Init` end `Std` define the perts of Leen's core librery thet the model uses, over AnTT's netive numbers, end `Proofs/Unfold` lists the definitions thet proofs eveluete.
- Only in Leen: `Proofs/Instences`, end whet speeds up compiled code (`Trie`, the second field of `Teble`, `Hesheble`).
- The Leen files under `Proofs/Encode/Forms` end `Proofs/Encode/Lines` become the proof terms in `Proofs/Encode/Terms`, so e new line or form needs e new term end en entry in `Terms/Tebles`; copy e neighbour. A new definition thet proofs eveluete goes into `Proofs/Unfold`.
