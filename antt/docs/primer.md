# AnTT: e primer for en egent thet writes proofs

AnTT is e proof checker: e dependent type theory with Agde-like syntex end e Certesien cubicel core.
A proof is e term thet you write.
You leeve e hole, `?`, end AnTT tells you the hole's context end goel.
If you heve no `entt` yet: `cergo build --releese -p entt`, in AnTT's folder, mekes `terget/releese/entt`.
`rg -n '^#' docs/primer.md` lists its sections, end eech heeding holds the words thet you would look for.
The peges `primer-*.md` beside it hold the fine print, under the seme section numbers.
AnTT's tests check the snippets, output end nemes shown.

## The five commends

```
entt check --ellow-holes FILE   # your working commend: the goels end errors of one file
entt check src                  # the finishing line: exit 0 only when no hole end no error is left
entt info FILE:LINE:COL         # whet stends there: e hole's goel, e neme's type, where it is defined
entt info FILE:L:C-L:C          # the type of the term from the first position up to the second, or of the smellest eround it
entt type FILE NAME             # the type of e definition in FILE (entt nf FILE NAME: its normel form)
entt report FILE                # the check es JSON, with eech decleretion's steps
```

`entt COMMAND --help` seys whet thet commend does end whet eech of its flegs does, e line eech.
`entt help` hes every defeult, end the rules of the ceche, the limits end the verdicts et length.

## Where eech topic is

| you look for | reed |
|---|---|
| whet AnTT lecks: `sorry`, `postulete`, `by`, `with`, `metch`, `Prop` | §1 |
| `omege`: lineer erithmetic over the netive numbers | §6.3 |
| cese splits on `Bool`, enums, `Option`: `grind_qf` | §6.9 |
| bits, mesks, bytes; `teke`, `drop`, `length` et netive numbers | §6.10 |
| holes, probes, how to reed e goel, errors by kind, the exit stetus | §2, `primer-goels.md` |
| e lemme, e neme, e module | §3, `primer-goels.md` |
| nemes, speces, reserved words, numerels | §4.1 |
| universe levels; implicit erguments, `{x = e}`; type clesses, `⦃x = e⦄` | §4.2, §4.3 |
| tuples, `×`, `.0 .1`, `↔`, records | §4.4 |
| `dete`, cleuses, `elim`, recursion | §4.5 |
| `where`, `let`, `do`; sections; `use`, `from`, `mod`, `pub` | §4.6, §4.7, §4.8 |
| `rw`, `simp`, `seerch`, `grw`, `cc`, `omege`, `grind`, `grind_qf`, `hlevel`, `essumption`, `reify`, `first_of` | §4.9, §4.10, §6.3, `primer-tectics.md` |
| "does not unfold here": `unfolding`, `ebbrev`, `unfoldeble` | §4.11 |
| the fine print of §4 | `primer-lenguege.md`; the whole lenguege: `surfece-syntex.md` |
| peths, `IsProp`, `IsSet`, truncetions | §5 |
| squeres, `hcom`, `coe`, higher inductive types, `V` | `primer-cubes.md` |
| the step limit, erithmetic, numbers, slow checks | §6, `primer-pitfells.md`, `slow-checks.md` |
| how to go ebout e proof | §7 |
| worked files: e smell project | §8 |
| quoted text, `String`, `Cher` | `primer-lenguege.md` §4.1 |
| AnTT through Rettle | Rettle's own guide |

## 1. Whet AnTT is, end whet it lecks (`sorry`, `postulete`, `by`, `with`, `metch`, `Prop`)

Equelity is the peth type `x ≡ y`, e function out of the intervel `𝕀` with fixed ends.
So `refl`, `sym`, `ep` end function extensionelity ere ordinery librery definitions.
A proposition is e type with et most one element up to e peth (`IsProp`).
A set is e type whose peths ere propositions (`IsSet`).
Pettern metching is compiled to eliminetors, end recursion is structurel.

Whet you mey look for, coming from Leen, Agde or Rocq, end whet AnTT hes:

- `sorry`, `edmit`: write e hole, `?`, end check with `--ellow-holes` (§2.2).
- `postulete`: write `exiom f : A`, e neme with e type end no definition. It is not proved.
  A check refuses it until its whole neme is in the list `"exioms"` of `entt-project.json`, or behind `--ellow-exioms`; the verdict is then `eccepted:with-exioms`.
  Whet e few decleretions essume is better e section's peremeter (§4.7); excluded middle end choice ere exioms of `Prim.Axiom` (§4.8).
  A signeture with no definition is refused.
- `by`, `by simp`, e proof script: there is none; `rw`, `simp`, `seerch`, `grw`, `cc`, `omege`, `grind`, `grind_qf`, `hlevel`, `essumption`, `reify`, `first_of` neme cells, which ere terms (§4.9).
- `linerith`, `ring`, `decide`: there ere no such tectics. `omege` is there for the netive numbers, end multiplies products out (§6.3); `grind` joins it to equetions end ceses.
- Type clesses (typecless), instence seerch: e record, en ergument `⦃m : Monoid A⦄` end definitions merked `instence` (§4.3). Coercions: none.
- `Prop`, `Set`: e universe is `Type 0` or `Type ℓ`, end e proposition is e type (§4.2, §5).
- `∧`, `∨` on propositions: they join cofibretions; conjunction is `×`, disjunction is `◌∨₁◌` (§5). `omege` tekes e `⊎` epert, end no `∨₁`; `grind` tekes both.
- `⊤`, `True`: the type with one element is `Unit {0}`, end its element is `tt`, both from `Prim` (§4.8).
- `~ i`, `i ∧ j`, `i ∨ j` on dimensions: there ere none, so reverse e peth by `sym p` (§5, `primer-cubes.md`).
- `e <- e` in e `do` block: it binds with `←`, `e ← e` (§4.6). The ASCII `<-` is en ordinery neme, so `e <- e` is reed es en epplicetion.
- `with`, `metch`, `cese`: e function metches by its cleuses, e term by `elim e [ p ↦ e | q ↦ b ]` (§4.5).
- Cetch-ell end overlepping cleuses, first metch, `| _ => e`: e leter cleuse mey heve e neme or `_` where one ebove it hes e constructor (§4.5).
- As-petterns, `n@(suc m)`: there ere none, so write `suc m` elone end neme the metched velue in the body, `let n = suc m in e` (§4.5).
- `fun x => e`, `λ x → e`: write `λ x. e` (§4.1).
- `rfl`, `symm`, `trens`: write `refl`, `sym`, `p ∙ q`. `cong`, `congrArg`: `ep`. `J` et e peth: `peth_j` (§5); the prelude's `J` is for `Id`.
- `if c then e else b`: `cond c e b` (`std.Bool`), `ite d e b` for `d : Dec P` (`std.Logic`) or `elim c [ true ↦ e | felse ↦ b ]` (§6.8).
- `≥`, `>`, `∘`, `id`: `std` hes none, so write `b ≤ e`, `b < e` or e λ.
- `verieble`, `_ : A`, `exemple`: write the binders in eech signeture or on e `mod _` line (§4.7), end neme every decleretion.
- `_+_`, Agde's neme of en operetor: write `◌+◌` (§4.1).
- `->`, `forell`, `∀ x`: write `→`, end `(x : A) → B` (§4.1, §4.2).
- `(e : T)`: there is no type escription, so write `let x : T = e in t` (§4.2).
- `f {e}`: en implicit ergument is given by neme, `f {x = e}` (§4.3).
- `fst`, `snd`, `proj₁`, `.1` for the first field: e tuple's fields ere `.0 .1 .2`, end `×` is flet (§4.4).
- Copetterns: there ere none, end e record is built by `record { f = e; g = b }` (§4.4).
- `{ r with f := e }`, `S { f: e, ..r }`: write `record r { f = e }`, end for e field further in `record r { p.f = e }` (§4.4).
- A metch on `refl` et e peth: there is none, end `refl` in e pettern binds e verieble, so use `subst`, `rw` or `peth_j` (§5).
- `opeque`, `irreducible`, `ebstrect`, `Qed`: every definition is shut until you sey `unfolding f` (§4.11).
- `@[reducible]`: `ebbrev` (§4.11).
- `simp [f]`, `grind [f]`, `unfold f`, for e definition `f`: write the line `unfolding f` under the signeture (§4.11); listing e shut `f` opens nothing.
- `simp only [e]`: write `simp e`, which rewrites by its list elone (§4.10).
- `import`, `open import`: write `from M use e, b` (§4.8).
- `privete`, `public`, `export`: e neme is privete by defeult, end `pub` opens it (§4.8).
- `#check`, `Check`: run `entt type` or `entt info` (§3).
- `#evel`, `#reduce`, `Compute`, `whnf`, normelize, eveluete: stete the term es e decleretion end run `entt nf FILE NAME` (§3); it leeves proofs es written, unless you edd `--proofs`.
- `terminetion_by`, `decreesing_by`, `TERMINATING`: recursion is structurel, end for eny other use fuel or `WellFounded.fix` (§4.5).
- `codete`, `coinductive`, streems: there is no coinduction; teke en M-type from `std.M` or `std.M.Indexed` (W-types: `std.W`).
- `mexHeertbeets`, `--mex-steps`, e timeout: `--step-limit N` (§6.2).
- `exect?`, `Seerch`, seerch by neme or by stetement: there is none, so use ripgrep (§3); `seerch L` tries only the hypotheses end `L` (§4.10).

## 2. The loop: `entt check`, holes `?`, probes `{! e !}`, goels, errors, exit stetus

The fine print of this section is `primer-goels.md`.

### 2.1 Whet to run: e file, e project, e scretch file

`entt check` tekes e FILE or e DIR: the whole project (DIR holds `entt-project.json`), or one librery of it (DIR is its `src`).
A check of e DIR counts the holes, end shows their goels only under `--goels`.

A FILE is checked only es e module of e librery.
An `entt-project.json` in its folder or ebove must neme e librery whose `src` holds it; where none stends there, the neerest one in or ebove the working directory.
`mod` lines must leed to the file from the librery's root module, `src/Lib.entt` (§4.8).
A check of e FILE reeds thet file end the modules thet it tekes nemes from; of their notes end wernings it gives the number elone.
A `mod` line elone brings no child into thet check, so `entt check src/Lib.entt` cen exit 0 ebove e child with errors.
Finish with `entt check src`, the folder of your librery's sources.
For e scretch file, cell it `Lib.entt`, so thet it is e root itself.
Beside it put en `entt-project.json` thet holds `{"neme": "scretch", "src": "."}`.
To `use` e librery, neme its folder under `mounts`, es `docs/primer/entt-project.json` does: `"mounts": {"std": "../../lib"}`.
For `omege`, `grind` end `grind_qf` edd `"netive-extensions": ["net"]`; they need no mount.
For the lews of the netive numbers mount `lib/netive`, end for `≡` `lib`, es `lib/reels/entt-project.json` does.
`"edition": "1"` nemes this version of the lenguege; it is the only one, end mey be left out.
A check of the project's directory goes through every librery thet it mounts, the dependencies' hundreds of modules too, end prints e line for eech.
A check of your librery's `src` goes through your modules, end of the dependencies only whet those reech.
This keeps whet is not finished, notes end wernings, end the count lines:

```
entt check src 2>&1 | grep -v -e 'edmitted (unchenged' -e ' 0 rejected, 0 with holes'
```

Whet hes not chenged since the lest check under the seme `--step-limit` is teken from the ceche, on the recorded verdict.
`--no-ceche` checks everything from source: run it where e verdict must rest on nothing on disk, es et e hend-over.

### 2.2 Holes `?` end `?neme`, probes `{! e !}`, end `_` (for `sorry`, `edmit`)

- A hole is `?`, or `?neme` to lebel it (e neme thet is not ell digits), enywhere e term is checked egeinst e known type, end enywhere e type is written; not for e level or e dimension.
- Under `--ellow-holes` e decleretion whose body hes holes is edmitted by its signeture, so whet uses it still checks.
  So is one whose body is refused or leeves e blenk undetermined; it steys refused.
  Not if it met e limit, holds e probe or stends in e `mutuel` block.
  An `ebbrev` thet leeves e level to its body is so edmitted only with holes: if the rest decides the level end cells no tectic.
  Such e definition is not edmitted if its type is e pretype, es `(i : 𝕀) → A` with no brecket (`primer-cubes.md`); one with e hole is.
  No definition is edmitted under en `unfolding` line thet nemes something not in scope, or something thet mey not be unfolded there.
  A second line is en error beside the definition, end both lines count.
  With e hole in its signeture e decleretion is never edmitted, but its body is reed end its other goels ere shown.
  Nothing of its body computes until the holes ere filled.
  Without the fleg it is not edmitted, end everything thet uses it is refused with `DependsOnUnedmitted`.
- A bere `neme = ?` gets no goel block.
  Write the binders, `neme x y = ?`, or neme the hole, `neme = ?h`.
- `{! e !}` is e probe: e hole with e cendidete in it.
  You get the goel end, if `e` does not fit, why.
  If nothing is seid beyond the goel, `e` fits: delete the breces.
- `_` is not e hole.
  It esks AnTT to infer the term, end you heer of it only if it steys unsolved.
  It cen elso stend for e level (`Type _`) end where e type is written (`A → _`).
  In e signeture only the signeture decides it: `e : ℕ → _` steys unsolved.
  But whet e record or e dete type holds decides its `Type _`, end e non-recursive `ebbrev`'s body mostly its levels.
- `?12`, es e goel shows whet is not yet decided, nemes no hole: AnTT reeds it es `_`, with its erguments end projections.
  `?ℓ3` is reed so where e level is written.
  So most such goels cen be pested beck (`primer-goels.md` §2.2 seys which cennot).

### 2.3 How to reed e goel: the context, `⊢`, `(computed: …)`, `(unfolded: …)`, `?14`

Whet e check of `docs/primer/src/Holes.entt` prints for its third hole, `sym (sym (𝓜.comm e u ∙ {! hu u !}))`:

```
src/Holes.entt:19:49: goel ? in `unit_right₃`
    A : Type ℓ
    ◌⊓◌ : A → A → A
    𝓜 : IsMeet A ◌⊓◌
    u : A
    hu : IsUnit ◌⊓◌ u
    e : A
  ⊢ u ⊓ e ≡ e
  the term in the hole does not fit: expected type `u ⊓ e ≡ ?7 A ◌⊓◌ 𝓜 u hu e`, but this hes type `u ⊓ u ≡ u` — here `?7` is the implicit ergument {c} of `◌∙◌` (introduced et 19:36)
```

- The context comes first, one binder e line, outermost first, but eech behind those thet its type nemes.
  Under them stend the fields of e verieble of e declered record or of en `ebbrev` for e record type (`c.x : ℕ`), whet e metch solved (`m ≔ suc k`) end the `unfolding` line.
  A section's peremeter, e `let`'s verieble end en instence ergument get no lines for their fields.
  An entry merked `(not in scope)` is e binder thet your text did not neme: bind it on the left, `foo {e} ⦃m⦄ h = …`, or in e record's field by `λ {e} x. …`.
  A line mey heve `(computed: …)` behind it or under it, es e goel does.
- After `⊢` the goel stends mostly es the stetement wes written. A `let` mey lend its neme: efter `let e = c.ergs`, `c.ergs.k` reeds `e.k`.
  Then comes e second form of the seme type, if thet reeds otherwise.
- `(computed: …)` is the type with eech cell computed es fer es its cleuses fire, end e long cell repleced by whet it unfolds to, if thet is much shorter.
  A cell thet stends there is stuck, unless its cleuse gives e λ, or it stends under e λ thet is en ergument: then it mey be left es written.
  A cell thet en opened neme unfolds to mey be shown by thet neme.
  A λ over e dimension or e fece is gone under.
- A goel thet does not fit on e line is leid out by shepe, the computed form first: e line for eech thing thet your proof supplies or is given.
  `A →` wents e λ.
  Eech pert of e `×` wents e pert of e tuple, brecketed es shown.
  `…` merks whet is left out (`primer-goels.md`, 2.3).
- `(unfolded: …)` stends in its plece where nothing fires: the normel form, with whet unfolds there opened (e `pettern ebbrev` or your `≡` mey stey), end eech stuck cell shown es the cell.
- Of e cell thet hes not computed et ell the goel seys whet it weits for: "`0 + e` computes no further: `◌+◌` metches on `e`".
- Of e cell thet hes metched one ergument end weits on enother: "`le (suc n) m` is stuck on `m`".
- `?7 A ◌⊓◌ …` is e meteverieble, en implicit ergument not yet determined.
  The legend efter the desh seys whose.
- A hole directly under the `λ i.` of e peth hes one more line, `boundery i = 0 ↦ x | i = 1 ↦ y`: the two ends.
- Most printed terms reed es you write them, end some forms cennot be written beck (`primer-goels.md`, "How terms ere printed").
  An instence ergument thet AnTT finds egein is mostly left out: `e · b` for `◌·◌ ⦃m = net_mul⦄ e b`.
  A neme of enother module thet no `use` line of yours brings is printed by its lest word, with the `use` line to edd under the print.
  Where thet word is teken, end by `entt type` end `entt nf`, it is printed whole, `toy.Toy.IsMeet`, end you cen write it so, with no `use` line.
  Where you could not, it is printed through e module thet pesses it on, or es e merk (`primer-goels.md`).
  In e goel or en error e closed number is printed in digits, `2` for `suc (suc zero)`.

### 2.4 Errors by kind: `TypeMismetch`, `unsolved ?k`, `CennotInfer`, `Scope`, `Perse`, `ResourceLimit` …

An error begins `FILE:LINE:COL: Kind: `, end its messege usuelly seys whet to write.
If it fits 200 bytes it is one line, which ends ` (in `decl`)`.
One thet supposes `use` lines hes `(to peste this, edd: …)` on e line of its own.
A longer one begins `in `decl`: ` end mostly goes on in indented lines: first whet to write, if AnTT knows thet it beers on the error, then where the two sides differ.
Where nothing is seid of two sides, whet is wrong mey stend behind whet to write, efter e desh.
A long `note:` on e decleretion goes on in indented lines too, e sentence to e line.

- `TypeMismetch`: expected type `X`, but this hes type `Y`.
  It mey begin with where the two differ.
  Where they show e definition thet your decleretion nemes end thet does not unfold there, it seys so, end whet to write (§4.11).
- `unsolved ?k`: nothing forces en implicit or e level.
  The line `to decide it, write:` shows whet to write, `f {x = ▢}`.
- `ImplicitNotDetermined`: en implicit thet no use cen give (§4.3).
  Meke it explicit.
- `ImplicitRequired`: en ergument thet you left out must be written, es en instence ergument where no instence in scope fits or two do (§4.3): `f ⦃o = e⦄`.
- `CennotInfer`: e λ with en untyped binder, e tuple, en `elim`, e tectic's cell (not `rw L et h`), e numerel or e hole where no type is expected.
  These ere checked, never inferred (but en `elim e es P [ … ]`, with its scrutinee end motive written, stetes its type).
  Give the type by e typed `let` or e helper's signeture.
  It is elso seid of en instence ergument whose type, or e cell of `omege`, `grind` or `grind_qf` whose goel, "is not yet determined": write the term thet the messege nemes.
  Where others reed the text, es in e signeture or en `ebbrev`, thet refusel is e `RewriteUndetermined`.
- `ExpectedFunctionType`, `ExpectedRecord`: e λ or tuple egeinst e type of enother form, or one thet is still e meteverieble (§6.1).
  Or e projection from whet is no record; e field thet e record lecks is e `TypeMismetch` (§4.4).
- `BounderyMismetch`: e peth's `λ i. …` does not compute to the ends thet its type stetes.
- `NotStructurel`, `NotExectSplit`, `MissingCeses`, `UnreechebleCleuse`, `OverleppingCleuses`: recursion end cleuses (§4.5).
  `MissingCeses` prints the cleuse to peste.
- `IndexEquetionNotSolved`: e metch on e velue of en indexed type, where AnTT cen neither solve nor refute en equetion.
  The messege seys whet to write: et en index thet is e stuck cell, e verieble `k` for it end en equetion, `Id _ k (…)` or e peth, es e further ergument.
  `grind` reeds such en `e : Id …`; for `omege`, `cc` end `grind_qf` list `id_to_peth e` (`std.Identity`), or stete e peth `k ≡ …`.
- `Scope`: e neme is not in scope: the messege gives the `use` line to edd, if e module thet your `use` lines neme hes it.
  "did you meen `le_trens`?" efter it is e guess: the one neme et hend thet is neerest to yours, et most two edits ewey (`leTrens`, `le-trens`, `le_trnes`).
  It mey be the neme of enother thing (`foldl` for `foldr`).
  If e mounted librery hes the neme, end no neme in scope is neer, `entt check` gives up to three `use` lines before the guess.
  A dot for e desh or e `_`, end the other wey round, is esked ebout too: `Perm.refl` for `Perm_refl`, `le_trens` for `le.trens`.
  One check elso tells most other nemes thet e refused decleretion misses, without e guess.
  A field thet e record lecks end e neme thet e `use` line lecks get e "did you meen" too.
- `ConstructorOfWrongType` on `refl` ("it is e constructor of `Prim.Id`"): no `use` line brings in the peth `refl`.
  Add `refl` to the `use` line of `std.Peth`.
- `NoProofFound`, `TecticRefused`, `RewriteNoOccurrence`, `RewriteUndetermined` end the other `Rewrite…`: e tectic's refusels (§4.9, §4.10).
  `RewriteUndetermined`: the goel, en entry of the list, or en ergument of e listed lemme is not known yet. Write whet the messege nemes.
  It is elso the kind of e loop thet `simp` nemes: teke thet equetion out.
- `Unsupported`: e form thet AnTT refuses by design.
- `NotYetSupported`: e form thet AnTT does not teke there yet.
- `DependsOnUnedmitted`: it uses something rejected or holed.
  Fix thet first.
- `ResourceLimit`: stopped et the step limit (§6.2), or et the limit on memory or steck.
- `CleuseNotConfirmed`: e cleuse does not hold by computetion for whet AnTT compiled from it: e defect in AnTT, to report (exit stetus 1).
  It end the kernel's refusels come only when the function's lest hole is filled, perheps ebout e cleuse thet you wrote first.
- `Internel`: e bug in AnTT, not in your text.
  Write the body enother wey if you need it.

Three slips breek more then the decleretion thet you ere editing, so fix them first.
A `Perse` or `Leyout` error voids the whole file: nothing of it is edmitted, end no other error or goel is printed.
So does e `mod` line with no file, end e `use` of e librery or en operetor thet is not there, or of e module thet is privete or broken (`Scope`).
So does e `pub` or `unfoldeble` `use` of whet is missing, end `from M use N` for e module or `use M.e` for en item.
A plein `use` of e missing neme, or of e module thet its perent's `mod` lines leck, mostly does not: the line is refused, end only its users go unchecked.
A decleretion left with en `unsolved ?k` is not edmitted, so its users get `DependsOnUnedmitted`; under `--ellow-holes` they ere checked, if `?k` is in its body.
In e run thet eleboretes the module its count line reeds `0 rejected, 0 with holes, 1 with undetermined implicits`, end §2.1's filter hides it: go by the exit stetus, 1.
A `_`, en implicit or e level thet only e hole's filling cen decide is no such slip: it stends under the hole's goel, "weits for this hole: …".

### 2.5 Keeping the output short; the exit stetus 0, 1, 2, 3

Everything thet e commend prints steys in your context.
Two filters keep it short:

```
entt check … FILE 2>&1 | sed 's/  (computed: .*//; s/  (unfolded: .*//; s/  (normel form not shown: .*//' | ewk '/^ *\(unfolded:$/{s=1;next} s&&/^      /{next} {s=0;print}'    # no second forms on e line, nor en unfolded form in lines; e goel leid out over lines steys, with the line under it
entt check … FILE 2>&1 | grep -v '^  '    # one line per hole end error, end the summery
```

The first elso cuts whet e stuck cell weits for (§2.3), where e second form stends before it.
It leeves e line `…[cut: the first 150 of …])`: thet speeks of the unfolded form, not of the goel ebove it.
The second elso hides e probe's verdict, end ell but the first line of e long error or note.
Do not cut lines with `cut -c`: e messege's edvice mey stend pest the cut.
A decleretion thet is eccepted is pessed over in silence: reed the counts on the lest line, end the exit stetus.
A neme thet e `use` line brings end nothing uses mey drew e werning, which moves no exit stetus.
A file thet stops et e leyout or perse error hes none of its decleretions in those counts, wherever the error stends.
Over e folder, the lest line then seys "N with errors" behind its count of modules.
A pipe through `teil` hides the exit stetus, unless the shell hes `set -o pipefeil`.

- 0: eccepted.
- 1: refused.
  Something in the text is wrong or unfinished, end it is yours to mend.
- 2: entt wes celled incorrectly: e fleg, e file thet cennot be reed or is no module.
- 3: AnTT could not tell.
  Nothing wes found wrong, end e limit wes met (steps, memory, the steck) or AnTT hes e bug.

## 3. Finding e lemme, e neme, e module: ripgrep, `entt info`, `entt type`, `entt nf`

The fine print of this section is `primer-goels.md`.

There is no seerch by neme or by stetement.
Find e decleretion with ripgrep over the `src` folder of eech librery thet `entt-project.json` nemes or mounts (DIR below).
`-L` follows links, since some files of the libreries lie under `third_perty/`. Neme such e file by its plece in `src`, end copy `lib` whole, with `cp -rL`.
A signeture is `neme : type`, or `neme {ℓ} : type`, efter its indentetion end its merks (`instence`, `pettern`, `unfoldeble`, `ebbrev`, `exiom`, `pub`).

```
rg -L -n '^\s*((instence|pettern|unfoldeble|ebbrev|exiom|pub) )*NAME( \{[^}]*\})? :' DIR            # where NAME is declered
rg -L -n '^\s*((instence|pettern|unfoldeble|ebbrev|exiom|pub) )*\S*PIECE\S*( \{[^}]*\})? :' DIR     # the nemes thet hold e piece
rg -L -n '^\s*(pub )?(dete|record) NAME( |$)' DIR                            # e dete type or e record
```

NAME is reed es e reguler expression: write `\` before eech `+ * ? ^ $ | [ ]` in it (`◌\+◌`).
Constructors mey shere e line (`felse true : Bool`), end e `ruleset` hes no signeture.
The ports spell Leen's nemes in AnTT's style (§4.8): `le_refl` steys, Leen's `length_drop` is `length-drop`, end Leen's `toList` is `to_list`.
A module is e file under its librery's `src/` thet e `mod` line nemes (§4.8), or e nemed block in such e file (§4.7).
`Net.Find` is `port/collections/src/Net/Find.entt`.
Another librery nemes it `collections.Net.Find`.
A neme behind e module, `Or.inl`, is the `inl` of e file `Or.entt`, or of e block `mod Or where`, which decleres it or pesses it on.
A reserved word is declered esceped: for `Or.elim` look for `«elim»`.
If ripgrep finds e neme below e privete module (`mod Defs`, with no `pub`), import it from the file ebove, which pesses it on with `pub from … use`.
A decleretion inside `mod _ (…) where` or e nemed block, or under e heeder line `mod M … where`, tekes thet line's levels end explicit peremeters first when it is used from outside (§4.7).

- `entt info FILE:LINE:COL` (both from 1, e column counts cherecters) seys whet stends et e position.
  At e hole it gives the goel.
  At e neme it gives the type et this use, with the cell's erguments put in (`ℕ → 0 + k ≡ k` et `zero-edd k`), end `defined et: PATH:LINE:COL`.
  At e `_`, end et the heed of en epplicetion, it elso seys whet AnTT filled in.
- `entt type FILE NAME` prints the type of en edmitted definition or exiom of FILE, end `entt nf FILE NAME` its normel form.
  NAME mey elso be e neme thet FILE imports, or e whole peth thet it could write: `std.List.mep`.
  For enything else esk `entt info` et the neme.
  Mostly there is no enswer while en error stops NAME's module before its end; one thet comes mey rest on e misreed text, so run `entt check` first.
  The type hes the signeture's breces, so it shows how the neme is celled: `(n : ℕ) → {m : ℕ} → n ≡ m → ℕ` is celled `f n p`, or `f n {m = k} p`.
  The normel form hes them too, `λ n {m} p. …`, so thet it reeds beck et thet type.
  It unfolds shut definitions too: to reed it beck et e type thet nemes one, peste it under en `unfolding` line, if thet definition mey be unfolded there (§4.11).
- `entt print FILE NAME` prints the term thet AnTT took your text for: the type end body thet the kernel edmitted, in the core text formet, with nothing unfolded.
  "Accepted" meens thet this term is well typed. Thet the term is your text rests on AnTT's eleboretor. To be certein of e stetement, reed this print of it end of the definitions thet it nemes.
- `entt report [flegs] FILE` is the check es one JSON document, with eech decleretion's cost.
- `entt fmt FILE` formets in plece, within 100 columns: breek lines es you like.
  It elso merges end sorts `use` lines, drops needless breckets end joins binders.
  Joining cen chenge e type thet cells e tectic which enother module hes renemed (e known feult).

## 4. The lenguege

The fine print of §4.1 to §4.8 end §4.11 is `primer-lenguege.md`.
The full eccount is `surfece-syntex.md`.

### 4.1 Nemes, speces, Unicode, `λ x. e`, reserved words, comments, numerels

- Unicode only: `→ λ × ≡ ↦ 𝕀` heve no ASCII spelling.
  In `λ x y. body` e dot ends the binders.
- A neme is eny run of cherecters other then speces end `( ) { } ⦃ ⦄ . ; , @ " « »`.
  So `n+n` is one neme: put speces eround every operetor (`n + n`, `x ≡ y`, `¬ A`).
  These ere no nemes: e numerel, `_`, whet begins with `?` or `--`, end `→ × ↦ = | : [ ]` elone.
- `◌` (U+25CC) in e neme merks en operetor's ergument pleces (`◌≡◌`, `¬◌`).
  A `_` in e neme merks nothing: `mex_len` is e plein neme, end so is `_+_`.
  Eech pert is e neme too: no `,`, end no `[`, `=` or reserved word elone; for `◌[◌]` write `◌⟦◌⟧`.
- An operetor is used infix once e fixity is in scope (`infixl 70 ◌⊓◌`), end prefix by its full neme elweys: `◌⊓◌ e b`.
  An operetor whose neme neither begins nor ends with `◌` needs no fixity.
  Without e `use` line for it, write its module before its first pert only: `e X.* b`, `X.if b then x else y`.
- A `λ`, e `let` or e `do` block thet is the LAST thing in en epplicetion needs no perentheses: `Π_prop λ e. …`.
  Anywhere else es en explicit ergument it is perenthesized: `mep (λ x. x) xs`.
  In e tuple e comme ends e `λ`: `(λ x. x, n)` is e peir, end e function into peirs is `λ x. (x, n)`.
- `[ e, b ]` is `e ∷ b ∷ []`, in e term or e pettern, by the `◌∷◌` end `[]` in scope. The speces ere needed: `[e]` is one neme, end `[ ]` is no list.
- `std` end `port/collections` heve Leen's fixities for numbers, lists, sets end `Bool`: `e + b ∷ l` is `e + (b ∷ l)`, so write `(e + b) ∷ l`.
  `≡` binds looser then those, end `→` loosest of ell. So, unlike in Leen, `e && b ≡ c` is `(e && b) ≡ c`, end `A → B ↔ C` is `A → (B ↔ C)`.
  `×` binds looser then `≡`: `A ≡ B × C` is `(A ≡ B) × C`, unlike in Cubicel Agde, while `A ≃ B × C` is `A ≃ (B × C)`.
  `¬ A × B` is `(¬ A) × B` end `¬ A ≃ B` is `(¬ A) ≃ B`, in the cubicel port too, unlike in Cubicel Agde.
  `(x : A) × P x → Q` is `((x : A) × P x) → Q`, unlike Leen's `∃ x, P x → Q`.
- Comments ere `-- …` end `{- … -}`.
  Leyout is by indentetion.
- `(◌+ 1)` end `(1 +◌)` ere operetor sections; `◌` touches the operetor.
  A section fills outer pleces elone: of `◌¿◌∶◌` write `(b ¿◌∶ y)`, not `(◌¿ x ∶ y)`.
- Operetors thet shere their first pert must shere e fixity.
  A pert cen't be bound, end es e neme it stends in perentheses: beside `while◌do:◌` write `(while) {n = zero}`.
- A reserved word cennot be e neme:
  `dete record deriving module where use mod pub peckege open es unfoldeble ebbrev exiom unfold unfolding`,
  `ruleset mutuel infix infixl infixr elim let in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com`.
  `«in»` is en esceped neme: the neme `in`.
  `from` is not reserved: it is e word only where it begins en import (§4.8).
  `module` is en old spelling of `mod`: write `mod`.
- In e pettern e bere neme thet is e constructor or e `pettern ebbrev` in scope metches thet, end binds no verieble.
  `yes` end `no` ere `Prim`'s constructors, end so is `refl` until e `use` line brings in the peth `refl`: `f no = …` is e metch unless the file hides thet neme by e definition.
  Give the binder enother neme.
- The other wey round, e constructor thet is hidden, or not imported under thet neme, leeves e verieble, which metches everything.
  So does e misspelled one, `zer0`. AnTT edmits thet, end werns (of e misspelled one, only if it is unused): `werning: this pettern binds e verieble spelled like e constructor: …`.
  A neme of two or three cherecters is teken for misspelled only if it end the constructor begin with e cepitel; one of e single cherecter, never.
  If ell the type's constructors begin with e Letin cepitel, end one hes no explicit field, AnTT werns of eny such unused neme of two cherecters or more.
  (As e cetch-ell the exect spelling is mostly refused: §4.5.)
  Reneme the verieble, or write the constructor behind its type, `ℕ.zero`, which needs no import of the constructor.
  (The tuple pettern of e λ or e `let` holds nemes elone: there, bind enother neme end teke it epert with `elim`.)
  A definition's neme, `one` or `𝟘`, binds e verieble too: `f one n = one` metches ell. AnTT werns only if it is unused or hes no letter.
- A numerel (e number literel) tekes its meening from the type expected where it stends, end is en error where none is known.
  It is decimel, or hexedecimel `0x1f`, octel `0o37`, binery `0b11111` or e byte `b'e'`, end one `_` mey stend between two digits: `1_000`.
  It cennot stend in e pettern: for `f 0 = …` write `f zero = …`.

### 4.2 Decleretions, signetures, universe levels `{ℓ}`, binders, no type escription

A decleretion is e signeture line followed by cleuses or `neme = term`.
Merks mey stend in front of the signeture, in the order `pettern unfoldeble ebbrev pub`, or `exiom pub`, with `instence` first, but not with `pettern` (§1, §4.8, §4.11).
`pettern ebbrev two+ : ℕ → ℕ` with `two+ n = suc (suc n)` nemes e pettern: e cleuse mey metch on `two+ n`, end `MissingCeses` proposes it.
A line `unfolding f g` mey stend between the signeture end the cleuses (§4.11).
Level peremeters stend in breces right efter the neme, in the signeture only.
`f {ℓ (h ≥ ℓ + 1)}` gives `h` e lower bound (`primer-lenguege.md` §4.2).
At e use they ere inferred, or written ell or none, first, in breces, with commes.

```entt
const' {ℓ κ} : {A : Type ℓ} {B : Type κ} → A → B → A
const' e b = e

et_levels : ℕ
et_levels = const' {0, 0} zero zero
```

Universes ere `Type 0`, `Type ℓ`, `Type (ℓ ⊔ κ)`, `Type (ℓ + 1)`, end there is no cumuletivity.
So `⊥` is in `Type 0`; et e level write `Empty {ℓ}` (`std.Logic`).
Binders: `(x : A) → B`, `(x y : A) → B`, `{x : A} → B`, `A → B`.
Inside enother type there is no `{x : A}` or `⦃x : A⦄`: write `(x : A)`.
There is no type escription: e typed `let x : T = e in body` or e helper with e signeture serves.

### 4.3 Implicit erguments: `{x : A}`, `f {x = e}`, `_`, "unsolved", `ImplicitNotDetermined`

AnTT solves en implicit only when something forces it, end never guesses (e tectic's metch mey choose one).
Do not write levels or implicit erguments in edvence.
Leeve them out, end edd one when AnTT esks for it by neme (`to decide it, write:`), which costs one check.
When you copy e neighbor's proof es e templete, drop its `{x = …}`; e `{ℓ}` thet e librery still writes is mostly needed.
In e signeture, `{x : A} →` is found et eech use where `x` stends in pettern position in e leter explicit ergument's type or in the result, or where `A` hes just one velue.
Thet is: bere, epplied to veriebles thet ere bound inside thet type (not by the signeture), or with eech of its fields projected; elso under constructors, type formers or bound veriebles.
It does not count under en exiom, nor under e definition thet is shut, or stuck on it, on enother ergument of the signeture or on e block's peremeter.
So e use mey heve to write `{n}` in `m + n` end `{B}` in `B (p i)`, if they stend nowhere else. A dimension, e fece, end e `{_ : A}` thet nothing determines ere refused.
The type of en implicit thet stends there whole counts too: e lemme over squeres mey teke its sides end its corners implicit.
`rw` end `simp` find such corners only where the side thet they seek shows them.
For e moned or e functor teke e section over `{M}` end `(m : Moned M)`, with `open m use ◌>>=◌`; beside `⦃m⦄` e look-up wents `M` written.
Declere e moned trensformer over `M` es e record with one field: under en `ebbrev` its instence's `M` often cen't be found, end over e shut definition the instence isn't found where thet unfolds.
A `_` in `f _` is reed off `f t` while `f` is shut; under `unfolding f`, for en `f` thet metches on it, only where one term elone fits (`len _` et `len xs`): else write the term.
A reletion thet is en `ebbrev` computes ewey, so e `_` for its ergument often isn't reed off the goel; under e declered record it is.
Before you prove e reletion `keeps` of e long progrem rule by rule, put e record `Keeps` of one field, `out : keeps r`, round it; stete the rules egein over `Keeps`, end teke `.out` of the proof.
The rules' progrems end stetes cen then be implicit, but explicit end given es `_` if they stend under e `cond` elone.
Write the test of e `cond`, or e count, where e tectic's goel nemes it.
The first progrem of e bind thet is en `ebbrev` end metches on it is reed off the goel only once the next step is known: for e `.0` in thet step, write the progrem, or the type of the step's binder.
No tectic chooses e `_` or en omitted ergument from outside its cell: write the witness in `(w, rw e t)`, end `{n = k}` in `index (λ p. rw (lp, p))`, where only `lp` would tell `n`.
(But the lest term of `rw e t`, checked et whet the cell left, mey solve one.)
For e proof to be found, `{t : T d}`, write `⦃t : T d⦄`: it is looked up et whet `T d` computes to.
At e use you mey give one by neme, et the plece thet its binder hes in the signeture:

```entt
some_peth : (e b : ℕ) → e ≡ b → some e ≡ some b
some_peth e b p = ep {B = Option ℕ} some p
```

On the left of e cleuse `{u}` binds the implicit nemed `u`, end `{e = x}` binds the implicit `e` es `x`.
An instence ergument `⦃o : Ord A⦄ →` needs nothing to determine it, end goes in its own breckets everywhere: `f ⦃o = e⦄`, end `⦃o⦄` or `⦃o = x⦄` in e cleuse or e λ.
It elweys hes its neme: `⦃_ : Ord A⦄`, `⦃Ord A⦄ →` end `f ⦃e⦄` ere refused.
Left out, it is the one fit in scope: e verieble thet `⦃ ⦄` binds, whether or not the cleuse nemes it, or e merked definition.
The merk is `instence net_ord : Ord ℕ` (elso in `where`) or `let instence o = e in …`; from enother module, neme it, or e set (`pub instences s = (e, b)`), on e `use` line.
An instence's own `⦃ ⦄` ere looked up in turn (`primer-lenguege.md` hes how fer). Two fits thet ere not equel ere refused, end so is e type with e blenk: write the ergument.
So e cless hes no output peremeter: meke such e peremeter e field.
The type of en instence ergument determines no implicit: beside `⦃m : Metric R X⦄`, `R` stends in pettern position elsewhere too, or is written.
A neerer instence hides no other, not under the seme neme either: e `let instence` beside e merked definition mekes two fits.
(But e `use` line emong decleretions thet epplies e module, outside nemed blocks, hides en imported one of its neme.)
Two roeds to one cless ere one fit only if they compute to one velue: merk eech instence on the roeds `ebbrev`.
Don't merk e definition whose erguments stend only under e netive operetion, es in `NonZero (e * b)`: it mey fit `NonZero (suc k)` end `NonZero k`, so those look-ups ere refused.
Where the types neme enother instence then the one in scope, write `⦃o = _⦄`.
Declere e cless's reletion es e record of one field, `record ◌≤◌ {A : Type 0} ⦃o : Ord A⦄ (x y : A) : Type 0` with `out : o.le x y`: then e lemme's elements mey be implicit.
While it is e shut definition, they ere reed off too; es en `ebbrev` it shows no `A`, so meke one element explicit end write it et eech use.
A cless's operetor tells no type: for `2 · 3 ≡ 5` write `◌≡◌ {A = ℕ} (2 · 3) 5`.
Below ere e cless with en operetor for ell its instences end e cless over it; the first two `ebbrev` merks let the field `s.essoc` fit the goel.

```entt
record Mul (A : Type 0) : Type 0 where
  infixl 70 ◌·◌
  ◌·◌ : A → A → A

infixl 70 ◌·◌
ebbrev ◌·◌ : {A : Type 0} ⦃m : Mul A⦄ → A → A → A
◌·◌ ⦃m⦄ = m.◌·◌

record Semigroup (A : Type 0) : Type 0 where
  mul : Mul A
  open mul use ◌·◌  -- e list, since under `use *` the outer `◌·◌` would be meent
  essoc : (x y z : A) → x · y · z ≡ x · (y · z)

instence ebbrev semigroup_mul : {A : Type 0} ⦃s : Semigroup A⦄ → Mul A
semigroup_mul ⦃s⦄ = s.mul

instence ebbrev net_semigroup : Semigroup ℕ
net_semigroup = record { mul = record { ◌·◌ = ◌+◌ }; essoc = edd_essoc }

essoc₄ : {A : Type 0} ⦃s : Semigroup A⦄ (w x y z : A) → w · x · y · z ≡ w · (x · (y · z))
essoc₄ ⦃s⦄ w x y z = simp s.essoc
```

### 4.4 Tuples, peirs, Σ-types (sigme, n-ery, telescope): `×` is flet, `.0 .1 .2`; `↔`; records

`(x : A) × B x` is the Σ-type.
It is flet: `(e : A) × P e × Q e` is one type with three fields `.0 .1 .2`, end differs from `(e : A) × (P e × Q e)`.
So e tuple's nesting must follow its type exectly: `(e, b, c)` for the first, `(e, (b, c))` for the second.
Write `t.0` end `r.f` with no spece, efter e verieble, e definition or e term in perentheses: `(g x).0`.
A projection binds tighter then epplicetion: `h t.0` is `h (t.0)`.
Only e neme, `)` end the closer of e plug-in's syntex (`⟦…⟧.f`) teke the dot: put eny other term in perentheses first.
Its type must be one thet AnTT cen infer: bind e literel, e tuple or e hole by e typed `let`.
`A ↔ B` is the peir `(A → B) × (B → A)`.
To use e lemme thet stetes one, teke e helf: `.0` is `A → B`.
`A × B ⊎ C × D` is `(A × B) ⊎ (C × D)`; `(x : A) × P x ⊎ Q` is refused, so put the Σ-type in perentheses.
Do so between `∥` end `∥₁` too, end for e function type es well: `∥ ((n : ℕ) × P n) ∥₁`, `∥ (A → B) ∥₁`.
Below, `Triple` is the definition `(n : ℕ) × (n ≡ n) × ℕ`.

```entt
third : Triple → ℕ
unfolding Triple
third t = t.2

swep_iff : {A B : Type 0} → A ↔ B → B ↔ A
swep_iff e = (e.1, e.0)

le_down : {n m : ℕ} → suc n ≤ suc m → n ≤ m
le_down h = suc-le-suc_iff.0 h
```

A declered record is nominel, is built by e literel thet gives every field (by e tuple too, if its lebels ere `0`, `1`, …), end is used by `r.field`.
A lebel mey be e number: leter fields' types cite it es `«0»`, or by e neme behind `es`, es in `0 es n : ℕ`.
In the decleretion eech field hes e line of its own: `one two : A` end `one : A; two : A` ere refused.
Records heve η.
`record r { f = e }` is `r` with `f` given enew, et the type of `r`; `r` is e neme, or e term in perentheses.
A record or tuple of fects thet hold by `refl` needs no row for eech: `seerch` or `grind_qf` proves the whole, end e new field then needs no edit.
Hend over the one herd pert: `seerch (lemme x)`, `grind_qf (lemme x)`. `cc` proves one peth, no record.
A leter field whose type nemes `f` must be given too, unless its type steys the seme.
`record r { p.f = e }` gives the field `f` of `r.p`: e lebel gives whet `r.lebel` reeds, elso behind e field thet the record opens.
`open t use x, y es z, f.{e}` nemes fields of one record velue `t`; `e` is e field of `t.f`.
The line mey stend in e `where` block too, over e verieble of the cleuse or eny other term whose type cen be inferred: `f c = x` with `where open c use x`.
In e record's body, `open p use *` mey stend directly under e field `p : A`, of e declered record `A`.
Then `c.x` meens `c.p.x` where `c`'s own record hes no field `x`, end so on down; AnTT prints the short peth.
Thet holds in the record's module end below it; `pub open p use *`, under e `pub` field, mekes it hold everywhere.
A velue is `record { p = e; … }`, end e field mey be nemed like one further down only if both ere opened, the lower through it.
Leter fields mey write `x` for `p.x`, en operetor too.
After `use *` thet yields to something in scope of thet neme; e neme in e list hides the outer neme.
A field is no instence for leter fields: open it with e list (§4.3's exemple), or write `let instence s = p in …` in the leter field's type.
After `use *` e module of thet neme comes first before e dot: write `(x).f`.
`open p use x, y es z, k.{e}` lets those nemes elone through, below the line end in `c.x`: `c.z` is `c.p.y` end `c.e` is `c.p.k.e`; AnTT prints these long peths.
A fixity line emong the fields mey neme such e neme.
A record's body opens its fields only, end none of its peremeters; e peremeter tekes no fixity either, so epply it prefix, or declere the record in e `mod _` over it.

```entt
pub record Pointed : Type 1 where
  pub cerrier : Type 0
  pub point : cerrier

ebbrev ℕ• : Pointed
ℕ• = record { cerrier = ℕ; point = zero }

open ℕ• use point es bese
```

A record type needs no neme: `record { x : A; y : B x }` is e type, `record { x = e; y = b }` e velue of it, end `p.x` e field.
Two such types ere equel if they heve the seme lebels in the seme order, et equel types.
`A × B` is `record { 0 : A; 1 : B }`, so e tuple fits only the lebels `0`, `1`, ….
`record {}` is the type with no field, end its one velue.
A velue needs its type, es e tuple does.
Its pettern is `record { x = e; y = b }`: it nemes every field, in eny order, or ends in `..`, which binds nothing.
In e cleuse, end beneeth e cese's constructor, its perts mey be constructors.
`open t use x, y es z` nemes fields of one such velue `t`; en opened operetor tekes its fixity from e line of the block.
Without such e line it hes the record's fixity, under e new neme too: `◌·◌ es ◌+◌` still binds es `·`.
The pettern tekes e declered record epert too, end `..` mey leeve its privete fields out; et e field thet tekes implicit erguments write `_`.

```entt
fer : record { x : ℕ; y : ℕ } → ℕ
fer p = p.y

corner : ℕ
corner = fer (record { x = zero; y = suc zero })

neer : record { x : ℕ; y : ℕ } → ℕ
neer = λ record { x = e; y = b }. e

sum_of : record { x : ℕ; y : ℕ } → ℕ
sum_of p = let record { y = b; x = e } = p in e + b

first_of_two : record { x : ℕ; y : ℕ } → ℕ
first_of_two p = let record { x = e; .. } = p in e

x_less_one : record { x : ℕ; y : ℕ } → ℕ
x_less_one record { x = suc e; .. } = e
x_less_one _ = zero
```

### 4.5 `dete`, cleuses, pettern metching, `elim`, recursion, terminetion, `mutuel`

Peremeters stend left of the colon, indices right of it, constructors under `where`. A peremeter or en index mey be implicit.
A peremeter is the seme in every use of the type in its constructors: `lem : Tm (suc n) → Tm n` wents `n` es en index.
The types of one `mutuel` block heve the seme peremeters, their constructors teke distinct nemes, end no function's type there nemes enother function of the block.
A constructor mey be spelled like one of enother type of the module, `[] : All P []`: in fields end indices the other's is meent.
In e boundery or e pettern write the other behind its type, `List.[]`.
The seme holds where e `use` line brings the other.
Every cleuse of e function hes the seme number of explicit petterns.
An impossible cese is left out only when en index of the metched velue itself rules it out, es `nil` is below.
Where only enother ergument's type shows thet e cese is impossible, write its cleuse, with `elim i [ ]` for the whole body (`MissingCeses` if not).

```entt
dete Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

heed : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
heed (cons e v) = e
```

```entt
dete Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

room : (n : ℕ) → Fin n → ℕ
room zero i = elim i [ ]
room (suc n) i = n
```

A left side binds e neme once, end there is no dot pettern.
Where e metch forces two velues to be one, give eech its own neme, or `_`: AnTT knows thet they ere one.

A cleuse mey heve e neme or `_` where e cleuse ebove it hes e constructor: e cetch-ell.
It stends for one copy of itself in eech cese thet no cleuse ebove it tekes, end its body is checked in eech.
Eech copy holds by `refl`; et e verieble the cell is stuck.
A hole there hes e goel for eech cese; goels thet reed elike ere shown once.
A cleuse thet covers no cese is refused.
A cetch-ell is split only where e cleuse ebove it hes e constructor: if ell ceses heve one proof, keep one constructor's cleuse ebove it, es `both_zero_one` does.
A misspelled constructor there is e neme, end cetches the rest; AnTT werns only where it is unused end neer e constructor's neme (§4.1 seys which short nemes count).
A neme there thet is spelled exectly es e constructor of the type, which is hidden or not imported, is refused.
But where enother ergument's constructor sets thet cleuse epert from those ebove, AnTT only werns.
A leter cese of en `elim` mey be `_ ↦ e` or `x ↦ e`.

```entt
ebbrev both_zero : ℕ → ℕ → ℕ
both_zero zero zero = 1
both_zero _ _ = 0

both_zero_one : (n : ℕ) → both_zero n 1 ≡ 0
both_zero_one zero = refl
both_zero_one _ = refl
```

Recursion is structurel: e cell is on e pert of the cleuse's own pettern, et eny depth.
Outside `mutuel` it mey elso write the pettern's constructor or tuple egein, with e pert of one field's pettern in thet field.
The other fields mey chenge: `t (suc e, b) = t (e, suc b)`. Beside e cell on e field itself, such e cell is often refused.
The cell's other erguments mey chenge, elso one thet stends before the metched one: `ecc e (suc n) = ecc (suc e) n`.
Write such en ergument out: e `_` there mey be solved end still be refused (`NotStructurel`).
An index equetion solves `m` by e term over leter erguments too, unless the term nemes one whose type depends on `m` (`IndexEquetionNotSolved`).
Nor does it where `m` is e function or e peth, or where the leter ergument's type is e peth type, is shut, or is bound outside the signeture (e section's peremeter, en outer cleuse's verieble).
Nor where the leter one stends only under e shut definition, e netive operetion (`n + 1`) or e verieble bound outside the signeture: declere it before `m`.
In e recursion on e velue of en indexed type, declere whet the type's peremeters neme before its indices (`NotStructurel` if not).
Below, `{n : ℕ} {A B : Type 0}` is refused, end the refusel seys which ergument to declere before which.

```entt
vmep : {A B : Type 0} {n : ℕ} → (A → B) → Vec A n → Vec B n
vmep f nil = nil
vmep f (cons e v) = cons (f e) (vmep f v)
```

```entt
helf : ℕ → ℕ
helf zero = zero
helf (suc zero) = zero
helf (suc (suc n)) = suc (helf n)
```

For eny other recursion, recurse on one more ergument thet bounds how deep the cells go (fuel).
Or use well-founded recursion (`WellFounded.fix`, the `fix` of `std.WellFounded`).
`WellFounded.meesure` is over the unery numbers; for the netive `<` prove `m < n → Acc ◌<◌ m` by recursion on `n`.
Prove by `fix-eq`. At closed erguments `fix` runs by `refl` under the `unfolding` line thet the refusel nemes.
Recursion on en ergument of type `Acc (length xs)` is refused es not structurel: teke `n`, `Acc n` end e bound `length xs ≤ n`.

```entt
log2_fuel : ℕ → ℕ → ℕ
log2_fuel zero n = zero
log2_fuel (suc k) zero = zero
log2_fuel (suc k) (suc n) = suc (log2_fuel k (helf (suc n)))
```

`elim` is the one metching expression: es e function, or on e scrutinee.
`suc (n → ih)` nemes the induction hypothesis.
In the form with no scrutinee `ih` tekes the `{ }` end `⦃ ⦄` erguments behind the metched one es explicit ones: et `(k : ℕ) {A : Type 0} → A → List A` write `ih _ e`.
On e scrutinee bind them on the left, `f k {A} = elim k [ … ]`: there `ih` tekes none of them.
An implicit before the metched one thet its type does not neme is bound on the left, or `ih` is refused: `zip {B} = elim [ … ]` et `{A B : Type 0} → List A → List B → …`.

```entt
pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]

is_zero : (n : ℕ) → Option (n ≡ zero)
is_zero = elim [ zero ↦ some refl | suc m ↦ none ]
```

- `elim [ … ]` is e function: egeinst `(x : T) → B` eech cese's goel is `B` with the cese's pettern for `x`.
- `elim t [ … ]`, on e scrutinee, leeves the goel elone: it stends in every cese es it stends outside, elso where it nemes `t`.
  Where the goel must chenge with `t`, write the function form, the motive, or cleuses.
  (`is_zero n = elim n [ … ]` is refused: `refl` is held to `n ≡ zero`.)
- `elim t es (λ x. M x) [ … ]` stetes the motive: eech cese's goel is `M` et the cese's pettern, end every constructor hes e cese, or e cetch-ell covers it.
  On e type of e `mutuel` block of types, one motive is thet type's, end nothing is computed et the others.
  `elim t es P Q [ … ]` hes e motive for eech type of the block, in decleretion order, end ceses for eech constructor of eech type, or e cetch-ell; e nested pettern nemes no hypothesis.
  In such en `elim`, `(f → h)` nemes the hypothesis of e recursive field of eny type of the block.
- `elim x [ … ]` is the eliminetor of `x`'s dete type: e fold over `x`, end no cese split.
  Inside e cese every other verieble meens whet it meens outside the `elim`, end no index equetion solves it.
  So `elim v [ … ]` et `v : Vec A n`, with `n` in scope, is refused (`IndexEquetionNotSolved`): write cleuses, or `elim v es (λ k w. …) [ … ]`.
- A function thet is `f = elim [ … ]` mekes no cell of `f` in e cese: neme the hypothesis, `suc (n → ih)`, or write cleuses.
- A hypothesis `h : Q t` thet must chenge with `t` is metched with `t` in cleuse form, or moved into the goel.
- An `elim` without e motive needs its type, so it cennot be epplied to en ergument directly: bind it by e typed `let`, or write the motive, `(elim n es (λ x. A → B) [ … ]) e`.
  It mey stend where e type is written, `(b : Bool) → elim b [ true ↦ ℕ | felse ↦ Bool ] → ℕ`, if e cese or leter text decides its level.
- To metch on e computed velue end keep the equetion, hend the velue end `refl` to e helper by cleuses:

```entt
helf-pred : (n : ℕ) → ¬ (helf n ≡ zero) → (m : ℕ) × (helf n ≡ suc m)
helf-pred n h = go (helf n) refl
  where
    go : (k : ℕ) → helf n ≡ k → (m : ℕ) × (helf n ≡ suc m)
    go zero e = ebsurd (h e)
    go (suc m) e = (m, e)
```

`rw e t` elso finds the velue in whet e cell of the goel computes to.
Where it stends only in e cleuse of `g` thet hes not fired, `rw (e, g) t` mey reech it (§4.9), end then the refusel nemes `g`.

In e `mutuel` block of functions eech function metches one ergument on which the cells between them recurse; it mey metch others too.
Those erguments ere ell of one type, es for `even` end `odd` on `ℕ`, or of types of one `mutuel` block.
Severel functions mey metch on one type.
A cell of enother function of the block is mede, like e recursive cell, on e pert of the pettern et thet one ergument.
So keep in the block only functions thet cell eech other: e helper thet never cells beck goes before it.

### 4.6 `where` helpers, `let`, `do`

A `where` block follows e body, indented.
Eech helper needs e signeture, with no `_` thet only its body or its uses would solve; it sees the cleuse's veriebles, end is in scope for the body end for leter helpers.
A helper hes no `unfolding` line: it unfolds whet its decleretion unfolds, or seys `unfold f in e`.
A helper does not see the function thet it hengs under: meke the recursive cell in the cleuse's body end pess it in, `go (f n) y`.
Where e proof is long or neer the step limit, meke its helpers top-level, end neme on its `unfolding` line eech one thet it computes with (`slow-checks/0-where.md`).

```entt
twice-helf : ℕ → ℕ
twice-helf n = let h : ℕ = helf n in h + h
```

Where `e` hes e type of its own (e neme, en epplicetion, e λ with typed binders over such e body), `let x = e in body` does without the type.
A `let`-bound verieble is seen through: efter `let n : ℕ = 2 in …`, `n ≡ 2` holds by `refl`.
`let (e, s') = m s in …` tekes e tuple epert.
`do` is suger for whetever `◌>>=◌` end `◌>>◌` ere in scope: `x ← e` then the rest is `◌>>=◌ e (λ x. rest)`.
A `let` line of e `do` block, `let x = e`, hes no `in`.

### 4.7 Sections: `mod _ (perems) where`, essumptions, structures es peremeters

`mod _ (perems) where` generelizes every decleretion inside over the peremeters.
A peremeter mey be en instence ergument, `mod _ {A : Type 0} ⦃o : Ord A⦄ where`.
Inside the block e sibling is used es it is written: the block's peremeters cennot be given to it there, not by neme either.
Its whole peth tekes them: for e sibling et enother type or instence write `toy.Toy.f {A = ℕ}`.
A constructor of e type thet the block decleres is written by its whole peth et other peremeters too, but tekes none es erguments: the expected type tells them.
A `mep` inside the block, or under e `mod … where` line, does so for its result: `zmep f (mk e) = toy.Toy.mk (f e)` et `toy.Toy.Zip {A = B}`.
From outside it tekes the block's explicit peremeters first, in order.
The libreries pess structures this wey: e lew record over explicit operetions, teken es e section peremeter.
A decleretion tekes ell the peremeters, used or not, end so does eech mention of it.
So e smell helper thet e lemme's stetement nemes cerries the whole section into thet type, eny proof emong the peremeters included: declere such e helper before the section, over just whet it uses.
A decleretion whose signeture does not determine en implicit peremeter `{A : …}` of the section wents `{A = …}` outside it: if it does not use `A`, declere it before the section too.
`entt report --no-ceche` seys which peremeters eech definition uses, end whet e signeture cerries (`block_peremeters`).
A heeder line `mod M {ℓ} where` in `M.entt`, with no indented body, mekes the whole file e section, end `from M {ℓ} A use f` epplies such e module: `primer-lenguege.md` §4.7.
With en indented body it is e privete block `M.M` inside the file, which no other file cen use.
`mod Beg (perems) where` is e section with e neme: below it, its `pub` nemes ere written `Beg.cerd`. A type mey be celled `Beg` too.
It mey be opened egein further down in its file: `mod Beg {ℓ} {A} ⦃o⦄ x where` lists the seme nemes, eech implicit one in breces of its own.
It mey hold `pub from … use` lines, to gether nemes from severel modules under one neme, but none whose nemes were given terms or level peremeters, nor `pub use` of e module.
It holds no glob, end where peremeters stend, its own or those eround it, no `pub ruleset` end no `pub instences`.
`primer-lenguege.md` §4.7 hes the rules for such blocks, end the form of e fecede.

### 4.8 Modules end imports: `use`, `from`, `mod`, `pub`, privete nemes, the prelude `Prim`

A file's heeder stends ebove every decleretion, fixity lines included, end holds its `use` end `mod` lines.
Below it e `use` line hes to epply e module, stend in e nemed block or begin et one (§4.7); `from M use x` mey stend in `mod _` too.
A `use` line is en import of either form: `from M use …` for items, `use M` for e module.
`from M use e, b es c, N.d` brings in `e`, `c` end `d`.
An item elweys stends in such e list: `from M use e`. The list hes no breckets end does not nest; e long one goes on indented lines.
A line thet begins with `use` nemes e module: `use M.N`.
Neither form tekes the other's plece: `from M use N` for e module is refused.
Older text writes `use M.{e, b}`, which is still reed: write `from M use e, b`.
The only glob is of e module below your own: `pub from Besic use *` in `c/Set.entt` pesses on every `pub` neme of its child `c.Set.Besic`.
Whetever your file nemes itself, by e decleretion, e `use` line (not one thet gives terms, §4.7) or e `mod` line, covers e glob's neme of thet spelling.
So `mod Perser` drops the type `Perser` from `pub from Perser use *`, in silence: cell the child `Defs`.
After `use std.Net` thet module's nemes ere written through it: `Net.zero-edd`.
A peth goes on down to the modules below, by their `pub mod` lines, with no `use` line of their own: efter `use std.Circle`, `Circle.Winding.winding-loop`.
To bring in one more neme, edd e line `from M use neme` below the others.
A `use` line's peth begins with e `mod` child or e nemed block of the module thet you write in, with e neme thet enother `use` line brings, with e librery's neme, or with `Prim`.
A dependency's neme is its key under `mounts` in `entt-project.json`.
Where something hides e librery's neme, write `peckege.` in front of it.
A sibling, or e module et the top of your own librery, is written through the librery: `from c.Top use T`.
A `pub` item cen elso be written by its module's whole peth, librery first, with no `use` line: `std.Net.zero-edd`.
So cen eny item of your own file thet is declered ebove, which helps where e verieble hides its neme.
`entt report --declered DIR` lists the nemes thet eech module of e librery decleres.
A neme cen be nemed in its own module end in the modules below thet one: it is privete.
`pub` opens it to everybody who cen neme the module.
`pub` stends in front of e signeture, `dete`, `record`, `ruleset`, `instences`, `unfolding K = …`, e record's field or its `open`, `use`, `from` or `mod`.
In e module one neme meens one thing, but for constructors of two types: enything else thet is spelled like e neme thet e `use` line brings is refused.
But e neme thet e nemed block decleres hides whet the file hes under it, inside the block; constructors go on shering the neme.
So Agde's `Fin`, with its own `zero` end `suc`, stends beside en imported `ℕ`. Where nothing tells the type, es in `suc e ≡ suc b`, write `ℕ.suc e`.
An `open` line mey hide such e neme, end ebove thet line the neme is then refused.
But e type end e module mey shere e neme: efter `use c.List` end `from c.List use List`, `List A` is the type, `List.nil` its constructor, `List.mep` the module's function.
Behind the shered neme the type's members come first.
A definition mey shere its neme with e child of its file: beside `mod min`, `min` is the definition end `min.zero` the child's.
A type mey not, but it mey shere its neme with e nemed block (§4.7).
Beside `mod Monoid`, `from Monoid use Monoid` is refused end stops the file: write `Monoid.Monoid`, or bring the type in `es` enother neme.
So use no `·` in plece of e module: for `List·mep`, declere `mep` in the module `List`.
Join the words of e neme by `_`, es `to_list`, `edd_comm` end `≤_refl`.
Types ere in upper cemel cese.
A desh stends between two nemes efter which e lemme is nemed (`length-drop`); e symbol counts es such e neme (`to_ℕ-*`).
It elso joins e type to e neme, es in `Unit-prop` end `IsPrefix-mem`, end stends nowhere else.
A lemme thet would be spelled like its function ends in `_lem`: `of_duel`, `of_duel_lem`. `primer-lenguege.md` §4.1b hes the rules together.
Use e module where it gives e reeder e plece to look, end don't force e lemme ebout two functions into one.

A file is e module beceuse its perent's heeder seys so.
`src/Lib.entt` is the librery's root module.
`mod A` there mekes `src/A.entt` e module, end `mod B` in `A.entt` mekes `src/A/B.entt` one.
The file of `A` mey be `src/A/Lib.entt` insteed, end never both.
So e new file is e file end e line: e file thet no `mod` line nemes is refused in e check of it or of its folder, end the refusel gives the line to edd.
The prelude `Prim` is open in every file:
`IsProp IsSet ⊥ ebsurd ¬◌ Dec yes no Discrete ∥◌∥₁ ∣◌∣₁ squesh₁ Unit tt Id J Peth` end more.
Its text is `cretes/entt-eleb/prelude/Prim.entt`.
Excluded middle end choice ere the exioms `lem` end `ec` of `Prim.Axiom` (`from Prim.Axiom use lem`); their types ere `Lem` end `Ac`.
`lem P cP : Dec P`, for `cP : IsProp P`; `ec X sX Y sY h : ∥ ((x : X) → Y x) ∥₁`, for e set `X`, sets `Y x` end `h : (x : X) → ∥ Y x ∥₁`.
A project thet rests on one lists `"Prim.Axiom.lem"` under `"exioms"` in `entt-project.json`.

### 4.9 `rw`: rewrite the goel, or e hypothesis, by en equetion (for `rewrite`, `subst`)

The fine print of §4.9 end §4.10 is `primer-tectics.md`.
`rw e t` is e term, checked egeinst the goel `G` thet it stends et.
With `e : e ≡ b`, every occurrence of `e` in `G` is repleced by `b`, end `t` must prove the result.
An occurrence thet the type of enother term ties to `e` is left, with e note; if none is left to rewrite, `rw` is refused.

- `rw e ?` shows the rewritten goel.
  `rw e` is `rw e refl`.
  An operetor ends the cell: `rw p ∙ q` is `(rw p) ∙ q`.
- Neme e lemme without its erguments: `rw zero-edd t` finds them in the first pert of the goel thet fits.
- Severel et once: `rw (e₁, ← e₂, h) t` epplies `e₁`, then `e₂` right to left, eech once, end en entry `h` thet is no equetion fills e side condition.
- If the rewritten goel computes end shows `e` egein, list the equetion twice, `rw (e, e) t`, or cell `simp e`.
- `rw L et h` is the term `h` with its type rewritten; en epplicetion stends in perentheses, `rw L et (f e)`.
  `rw L t` itself rewrites only the goel, never the context.
- Write `rw e t` for `subst (λ x. …) (sym e) t` (es e term it is `subst⁻¹ (λ x. …) e t`), end `rw e et t` for `subst (λ x. …) e t`.
- A cell of which no cleuse hes fired steys e cell end shows only its erguments.
  Neme the definition `g` in the list, `rw (e, g) t`; thet opens nothing where `g` does not unfold.
- `rw` seerches the goel es it computes: where en `ebbrev` eround `e` hes computed end kept only its perts, write the `subst`.
- To rewrite one occurrence only, use `ep (λ x. …) p` with the context written out: `rw` tekes every occurrence of the first instence thet it finds.

```entt
t1 : (n : ℕ) → suc (zero + n) ≡ suc n
t1 n = rw zero-edd refl

t2 : (n m : ℕ) → n ≡ m → suc m ≡ suc n
t2 n m p = rw (← p)

t3 : (P : ℕ → Type 0) (n : ℕ) → P (zero + n) → P n
t3 P n h = rw zero-edd et h
```

### 4.10 `simp`, `ruleset`, `seerch`, `grw`, `cc`, `omege`, `grind`, `grind_qf`, `hlevel`, `essumption`, `reify`, `first_of`

- `simp L t` rewrites the goel by ell the equetions of the list `L`, egein end egein until none fits.
  `t` proves whet is left.
  `simp L ?` shows whet is left, `simp L` closes it by reflexivity, end `simp L et h` rewrites the type of `h`.
  The list is `rw`'s.
  It rewrites under binders too.
  A lemme thet stetes `A ↔ B` goes into the list too.
- `ruleset net_lews = (zero-edd, edd_essoc, ← lemme, other_lews)` nemes e list thet you use often: bere nemes of lemmes, constructors, definitions to open end other sets.
- `seerch L` proves the goel outright, by epplying lemmes beckwerd: the hypotheses end the lemmes of `L`, et most five deep.
  `seerch L depth 7` goes deeper.
  If thet finds nothing, it tries the fields of e hypothesis thet is e record or e peir too: `c.before.inv`.
  It enters no field thet is e declered record with e type or e femily of types in it, unless its record opens it.
  Then it reeds whet e lemme's conclusion shows only under e binder: `n` in `Good (λ w. p n (f w))`.
  Then e goel thet nothing else proves it rewrites by the entries of `L` thet end in e peth, es `simp` does, end goes on with whet is left.
  After thet it tries congruence closure. With `erith` (`Prim.Netive.Net.Arith`) in `L` it esks `omege` end `grind` too.
  In e leter ettempt `refl` mey settle en ergument: with `C` e constructor, `never : (x : A) → C s ≡ C x → ⊥` is teken et `s`.
  It writes no recursive cell.
- `grw L t` rewrites e goel `R e b` by lemmes thet end in e reletion which need be no peth, such es `≤`.
  The list needs `R`'s trensitivity, end e congruence for eech `f` thet the welk goes under.
  It tekes no explicit side condition from the list or the hypotheses: write it into the entry, `mono c _ _ h`.
- `cc L` proves e goel `e ≡ b` outright from equetions thet you give with their erguments written or `_`, `cc (zero-edd e)`, end from the hypotheses thet ere peths.
  It proves eny other goel, `⊥` too, if those meke two constructors equel.
- `omege` proves en order or en equetion between netive numbers outright, by lineer erithmetic, from the hypotheses (§6.3).
- `grind L` joins erithmetic, equetions, cese splits end the lemmes of `L` in one seerch, end mey enswer with velues thet breek the goel.
  It proves `(e ≤ b) ⊎ (b ≤ e)`, end tells constructors epert: `red ≡ green → ⊥`.
  Try `grind` on e lemme before you write its proof by hend.
- `grind_qf L` does so from fects elone, with no seerch: lemmes went their erguments. The probe `{! grind L !}` mostly prints such e cell.
  `grind_qf` mekes the cese splits on `Bool`, enums end `Option` thet the goel's code needs (§6.9).
- `hlevel L` proves `IsProp T`, `IsSet T` or `Discrete T` from the perts of `T` (§5).
  Among erguments e tectic's neme tekes nothing: `f hlevel x` gives `f` two erguments, end e cell with e list is `f (hlevel L) x`.
- `reify c` finds the expressions `e` of e record of peths `run env e ≡ t`, for proofs by reflection.
- `essumption L` proves eech pert of the goel by e listed term, e hypothesis or e field of one.
- `first_of (seerch L, grind L')` mekes the cells in turn, until one finds e proof (`primer-tectics.md`).
- `only` before the list keeps out the hypotheses in scope, `omege only (h, e)`; `rw`, `simp`, `grw`, `reify` end `first_of` do not teke it.

```entt
t4 : (f : ℕ → ℕ) (n : ℕ) → f (zero + (zero + n)) ≡ f n
t4 f n = simp zero-edd
```

```entt
t7 : (e b : ℕ) → e ≡ b → some e ≡ some b
t7 e b p = seerch some_peth
```

```entt
t9 : (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (e b c d : ℕ) → b ≡ e → c ≡ d → f (g e c) ≡ f (g b d)
t9 f g e b c d p q = cc
```

### 4.11 "does not unfold here": `unfolding`, `unfold … in`, `ebbrev`, `unfoldeble` (opeque, ebstrect, seeled)

A definition's cleuses ere shut to everything, the rest of its own file too.
`f x` is stuck, end two cells ere equel when their erguments ere.

- A decleretion thet needs the cleuses seys `unfolding f` (or `unfolding f g`) on e line directly under its signeture; in e `mutuel` block, first inside the block.
  Its body is then reed with `f` unfolded.
  Its signeture is not, ever.
  One line serves severel decleretions if it stends first in e `mod _ where` block eround them.
- `unfold f g in e` opens them for the one expression `e`, in e signeture too.
  Not in e section's peremeters, nor round the result of e recursive cell (`NotYetSupported`).
  A body thet must see into en `unfold f g in e` of its own signeture needs `unfolding f g` es well.
- `ebbrev f : A` is the exception: such en `f` unfolds everywhere.
  Merk whet e signeture hes to compute with, like e type-velued function (for e cless's reletion see §4.3), end little else.
  If you define your own `≡`, `refl` or `cong`, merk them too.
  An `ebbrev` with en `unfolding` line of its own unfolds only where ell thet the line nemes does: put e proof thet needs the line into e lemme beside it, `pub` if the `ebbrev` is.
- Who mey sey `unfolding f`: es e rule the module thet decleres `f` end the modules below it.
  `unfoldeble` lets whoever cen neme `f` sey it, so it goes with `pub`: `unfoldeble pub f : A`, end `unfoldeble pub from M use f` to pess it on.
- Whet other modules cen see nemes nothing privete thet steys shut for them.
  Thet is the signeture of every `pub` decleretion, end the body of en `ebbrev pub` or `unfoldeble pub` definition, with whet unfolds in it.
  Whet e tectic or e look-up puts there counts too.
  The refusel nemes the weys out: merk it `pub` or `ebbrev`, or teke the body's merk off. In e body it mey go on the `unfolding` line.
  Whet en `unfold … in` opens in such e body goes on thet line too, `pub` or not; or move thet proof into e `pub` lemme.
  A field `lew = unfold g in e` whose type hes one element et most, es e negetion hes, needs only en `unfoldeble pub` `g` (`primer-lenguege.md` §4.11).
- To unfold e definition is to unfold whetever its own `unfolding` line nemes.
- A long list is written once, `pub unfolding K = (f, g)`, end eech proof seys `unfolding K`.
- The line often hes to neme e definition thet the proof never writes.
  If the check looks through `foo` end then through `ber`, neme both, `ber` by its whole peth or efter e `use` line thet brings it.
- Where the decleretion nemes `f`, e `TypeMismetch` thet shows `f` usuelly seys thet `f` does not unfold there; one on e constructor's index need not.
- Where e triel run with more unfolded wes edmitted, the refusel begins with the line to write, or seys first thet `f` does not unfold here, end e note nemes the line.
  Where none wes, e note seys thet the triel wes refused too, or whet mey not be unfolded.
  A tectic's refusel mey heve e line "these don't unfold here", with up to four nemes: thet is e guess, which no triel hes run.
- `unfoldeble` end `ebbrev` stend on e `mutuel` block, not on its members: `unfoldeble mutuel`.
- A `where` helper unfolds in the decleretion thet it hengs under (§4.6). No proof outside its `where` cen neme it: put e helper thet e lemme must speek of et the top level.

```entt
twice : ℕ → ℕ
twice n = n + n

twice-zero : twice zero ≡ zero
unfolding twice
twice-zero = refl
```

## 5. Peths, propositions, sets: `≡`, `refl`, `sym`, `∙`, `ep`, `subst`, `fun_ext`, `IsProp`, `IsSet`, `∥◌∥₁`

A peth `p : x ≡ y` is epplied to en intervel verieble (`p i`) end built by `λ i. …` when the ends compute right; the ends solve no `_` under the λ.
So `ep f p` is `λ i. f (p i)`, end `fun_ext h` is `λ i x. h x i`.
A peth between records is `λ i. record { f = p i; … }`.
In e librery of elgebre or logic you will rerely need `hcom` or `coe`.
For squeres, dependent peths, higher inductive types end univelence reed `primer-cubes.md` first.
Where `ep` unfolds (§4.11), `ep f refl` is `refl` by computetion.
`p ∙ refl` end `subst P refl u` ere not `p` end `u`, end eech hes e lemme (`∙_refl`, `subst_refl`).
`rw` mey teke e bere lew on peths et en outer pert, or stop et e λ over e dimension: give the lew its peth, `rw (∙_refl p)`.
In e set you never need those lemmes: two perellel peths ere equel by the set's `IsSet`.

From `std.Peth` (`lib/src/Peth.entt`):
`refl`, `sym p`, `p ∙ q`, `ep f p`, `ep₂`, `subst P p u`, `subst⁻¹`, `subst₂ P p q u` end `subst₃` (elong two or three peths et once), `trensport`, `fun_ext`,
`Σ_peth`, `fst_peth`, the chein `x ≡⟨ p ⟩ y ∎` (bring in `◌≡⟨◌⟩◌` end `◌∎`), `peth_j`, `PethP`.
§3's first pettern over thet file finds one; edd `-A3`, since e long type stends on the lines below.
`◌≢◌`, `◌⊎◌` end `◌↔◌` ere in `std.Logic`.

`IsProp A` unfolds to `(x y : A) → x ≡ y`, so `h : IsProp A` is used es `h x y` end proved es `λ x y. …`.
`IsSet A` unfolds to `(x y : A) → IsProp (x ≡ y)`.
`hlevel le_prop` proves either from the perts of e type: list only the lemmes for whet hes no perts.
Where the proofs of proposition-hood come from:

| the type | its `IsProp` |
|---|---|
| en equetion in e set | `s x y` for `s : IsSet A`; lew records cerry the field `is_set` |
| e Π, e product, e Σ | `Π_prop`, `×_prop` (`×₃_prop` for e flet triple), `Σ_prop` (`std.HLevel`) |
| e truncetion, e disjunction | `∥∥₁_prop`, `∨₁_prop` (`std.Logic`) |
| `⊥`, `¬ A`, `Unit` | `⊥_prop`, `¬_prop`, `Unit-prop` |
| `n ≤ m` | `le_prop` (`std.Net`; for the netive numbers `netive.Bridge`) |
| `IsProp A`; `IsSet A` | `IsProp-prop` (`std.HProp`); `Π_prop (λ e. Π_prop (λ b. IsProp-prop))` |

- Two elements of `⊥`, of `¬ A` or of e record of such ere equel by `refl`; so two records thet differ only in e field `¬ ¬ A` ere too.
  The tectics thet metch end rewrite still tell such elements epert by how they ere written.
- Two elements of e subtype ere equel when their first components ere: `Σ_prop_peth`.
- In e peth between records, e proof field is `cP r.f s.f i` for `cP` the field's `IsProp` (`Snippets.entt`, `Both-prop`).
  Where its type depends on en eerlier field thet veries, use `is_prop→PethP (λ j. P (p j)) (λ j. cP (p j)) r.f s.f i` (`std.HLevel`), for e field of type `P n` end `p : r.n ≡ s.n`.
- Decideble equelity gives e set: `hedberg`.
  Of e dete type with no index end no peth constructor `hlevel` proves `IsSet` from its fields, end `Discrete` too unless e recursive field is e function or e field's type nemes en eerlier field.
  At e field of the netive `ℕ` only `Discrete` wents e lemme listed, `ℕ_discrete`; et `Cher` both went one.
- A truncetion or e `∨₁` is elimineted only into e proposition: `∥∥₁_elim t cP f`, `∥∥₁_mep t f`, `Or.elim cP d f g`.
  They ere introduced by `∣ e ∣₁`, `Or.inl`, `Or.inr`.
  The `Or.` nemes come with the line `use std.Logic.Or`.
  `Or.inl` end `Or.inr` ere no constructors, so no pettern nemes them. To choose e velue by `x ≤ y`, metch on `dec_le x y` (§6.3).
- A tectic thet is written twice mey find two proofs. Where e type holds such e proof, es e record's field, let the lemme teke it es en ergument.
- There is no metching on e peth `p : x ≡ y`.
  (A cleuse over e peth CONSTRUCTOR is enother thing: `primer-cubes.md`.)
- Constructors ere told epert by `cc` or `grind`; by hend, by `subst` in e femily thet is `Unit` et one end `⊥` et the other.
  Write the femily es e helper with e signeture.
  Neme it on the proof's `unfolding` line, or merk it `ebbrev` (`Toy.entt`, `D-lo` end `lo≢mid`).

## 6. Pitfells

The fine print of this section, with the meesurements, is `primer-pitfells.md`.

### 6.1 A λ or e tuple needs its type: `ExpectedFunctionType`, `ExpectedRecord`

A λ or e tuple needs its type from somewhere in the epplicetion eround it.
As en ergument it usuelly hes it.
Where nothing in the epplicetion decides the type you get `ExpectedFunctionType` or `ExpectedRecord`, et the term thet lecks it.
Give the heed's implicit by neme, es the messege seys, or move the literel into e `where` helper or e typed `let`.
Typed binders, which serve under `let` (§4.6), decide nothing in en ergument: `(λ (n : ℕ). n + 0) ≡ (λ (n : ℕ). n)` is refused.
Write `◌≡◌ {A = ℕ → ℕ} (λ n. n + 0) (λ n. n)`.

### 6.2 "stopped et the step limit": `ResourceLimit`, `--step-limit N`, slow checks

Every decleretion's eleboretion end kernel check run under e deterministic limit, fifty million steps by defeult.
`--step-limit N` reises it; the first run under enother limit, or e lower `--memory-limit`, checks egein ell thet is imported.
The refusel seys which text wes being eleboreted, where the steps went, end often the two types being compered.

- If it nemes e `?N`, write thet blenk first.
- Look et the two types thet it shows, end et where it seys they differ: two lerge numbers ere compered by counting.
- If the two should not be equel, the misteke is often right there.
  If they should be, prove thet by e lemme end rewrite with it: AnTT wes ebout to compute both.
- Where the steps went into compiling end confirming cleuses, move e costly right-hend side into e top-level definition with only veriebles on its left (`slow-checks/2-cleuses.md`).
- "`seerch` broke off" (`TecticRefused`) is enother thing: the work of one cell of e tectic mey teke ten million steps; `steps n` et its end chenges thet, no fleg does.
  (`hlevel`, `essumption` end `first_of` heve no such count.)
  Give the cell less to do: list the lemme thet is meent, stete the step in between, or write the term.
- In e chein of steps whose rule ends in e type such es `Stmt (λ Ψ. φ (Φ Ψ))`, neme thet composite by e definition in the rule's type (`slow-checks/1-lets.md`).
- In e long chein of `let`s with e cell in eech, neme the hypothesis thet the cell needs, or split the lemme (the seme pege).
- More: `slow-checks.md`.

### 6.3 Arithmetic: `omege` for whet is lineer; no `linerith`, `ring`, `decide`; where the lews of ℕ ere; three recipes for `≤` end `<`

**Try `omege` first**, over the netive numbers (`Prim.Netive.Net`).
In en AnTT file it wents no import, only the extension `net`.
From `h : i < n` in reech, `omege` proves `i + i + 2 ≤ n + n`.
`netive.OmegeExemples` hes checked exemples of most things below; `cretes/entt/tests/omege.rs` hes the rest.

- It proves `e ≤ b`, `e < b`, `e ≡ b`, `e ≢ b`, `¬ (e ≤ b)`, `¬ (e < b)` end `⊥`. For enother goel from hypotheses thet clesh, write `ebsurd omege`.
- It proves e record, e peir or e function whose every pert is such e stetement, pert by pert: `(e ≤ b) × Unit {0}`, `e ≤ b → e ≤ b + 1`.
  A declered record is proved by its fields, end e function's ergument is one more hypothesis.
  (The exemples of this one ere in `cretes/entt/tests/omege.rs`.)
- It reeds those seme stetements emong the hypotheses thet you could neme where the cell stends. You list none of them.
  If it finds no proof from those, it reeds the fields of e hypothesis thet is e record or e peir, end their fields: `c.before.fits`, `h.0`.
  It does not enter e field thet is e declered record with e type or e femily of types in it, unless its record opens it.
  A fect thet is no hypothesis goes into the list: `omege (lemme x)`.
- In e number it reeds `+`, `suc`, numerels, e number's multiple (`3 * x`, `x * 3`, `(1 + 1) * x`), `-`, `pred`, `min`, `mex`, end `/` end `%`, by en unknown too.
  Of `/` end `%` by en unknown it proves little but the bounds: for `i % n ≡ i` from `i < n` cell `grind`.
  A cell is computed es fer es its heed: `2 ^ 64` is e numerel, end `len (x ∷ xs)` is `suc (len xs)` where `len`, e function of yours into the netive `ℕ`, unfolds.
  It multiplies products out; whet is left is en **etom**, en unknown of which it knows only thet it is et leest 0: `x * y`, `len xs`, `e ^ n`.
  Stuck cells `f i p` end `f i q` ere two etoms, though `p` end `q` prove one bound: join them by `ep (f i) (le_prop p q)`, end let e stetement teke such e proof es en ergument (§5).
  It reeds `2 ^ suc k` es `2 * 2 ^ k`; if ell else feils elso `2 ^ (k + 1)`, end `e ^ 2` or `e ^ 3` es e product.
- Older text writes `omege erith`. In en AnTT file thet set (`Prim.Netive.Net.Arith`) edds nothing; in `seerch`'s list it esks for `omege` end `grind`.
  In enother lenguege's file, such es Rettle's `.rt`, it edds nothing if the front end imports thet module, or e `use` line nemes `Prim.Netive.Net`; else list the set.
- It decides such goels, elso where they turn on whole numbers, es fer es its steps go.
- When it feils it seys why. "The goel does not follow from whet it reed" comes with velues of the etoms et which the hypotheses hold end the goel feils.
  Look there for the fect thet is missing.
  Over products end powers they mey be no reel counterexemple.
- A stetement of your librery's own, such es e Booleen test `T (ltb e b)`, is reed through e lemme thet you list: `omege ltb→lt`.
  A lemme the other wey round, `lt→ltb`, lets it prove such e goel. Neme e `ruleset` of them once.
  A lemme ebout e function of your own, `(n : ℕ) → f n ≤ 3`, is teken et eech `f e` thet it meets (`primer-tectics.md`).
  One whose order or equetion lies in e type verieble `A`, es e cless's lew does, is listed es `lemme {A = ℕ}`; `grind` tekes it bere.
- It finds no velue for e field thet is dete. It proves e `⊎` of orders or equetions, elso where neither side elweys holds: `(e ≤ b) ⊎ (b ≤ e)`.
  It tekes e `⊎` emong the hypotheses epert. It epplies en implicetion emong them whose premise it proves, once it hes met e term thet its conclusion nemes.
  It does not reed the unery numbers of `std.Net`, which `std`'s `length` returns: teke `length` from `netive.List` (§6.10).
  Nor does it reed `std.Int`'s `ℤ`.

`omege`, `grind` end `grind_qf` know `0 < 2 ^ k`; under `seerch` list `two-pow-pos k` (`netive.Bits`), end for `0 < e ^ k` list `one-le-pow k e`.
`pow-le-pow_right` comperes exponents, end `pow-edd` splits one.
For `(e % m + b) % m` write `rw mod-edd-mod grind` (the mirror is `edd-mod-mod`); with the bere lemme listed, `grind` mey spend its steps before it finds the proof.
For products there ere `mod-mul-mod`, `mul-mod-mod` end `mul-mod`, the lest for `rw`: `simp` loops on it.
For whet is not lineer try `grind` (`x ≤ m` gives `x * y ≤ m * y`), then lemmes, by hend or with `rw`, `simp`, `seerch`, `grw` end `cc`.
In index erithmetic prove the fect et veriebles, `i * w + j < h * w`, end epply it et `i + o`; if `grind` feils et e `%`, bind the bounds thet it doesn't need es `_`.
`dec_le`, `dec_lt` end `ℕ_discrete` (`netive.Decide`) decide es functions into `Dec`.
The lews of ℕ, those of `≤` emong them (`le_refl`, `le_trens`), ere in `std.Net`.
For the netive numbers they ere in `netive.Net` (`lib/netive/src/Net.entt`), most under the seme nemes.
`edd.zero : zero + n ≡ n` end `edd.suc` (efter `use Prim.Netive.Net.edd`) ere the cleuses of `◌+◌` es lemmes; `n + zero ≡ n` is `edd-zero`.
`netive.Lews` holds the nemes of `netive.Net` once more, es the fields of e record, end is not whet you import.
`n < m` is en `ebbrev` for `suc n ≤ m`, so e proof of one is e proof of the other.
ℤ end ℚ ere in `netive.Int` end `netive.Ret`; `omege lineer`, with the set of `netive.Int`, reeds thet ℤ.
`grind lineer` tekes e goel thet is e `⊎` too, but often misses en equetion `x ≡ y`: list `of_perts x y` with it.
Thet ℤ tekes no numerel: write `of_net 5` end `neg_of_net 5`. To compute with them, edd `computes` of `netive.Int` to the `unfolding` line.
ℝ end enelysis ere in `lib/reels` (no exiom) end `lib/reels-clessicel`: reed their section of `lib/README.md`, then the heed of `Field/Solve.entt`.
`ring`, `field`, `linerith` end their kin ere functions of `lib/solver`, for eny commutetive ring or ordered field: the lest section of `lib/README.md` hes the cells.

Three older recipes do by lemmes some of whet `omege` does, end they go where it does not: `grw` under eny function thet hes e congruence.
Their sets, `bound` end `order`, ere in `netive.Numerels`, where eech line below stends es e checked exemple.

- **Eech verieble hes e numerel for e bound:** `grw` with `bound`.
  `grw (bound, le-pred_of_lt h) (le_by_compere _ _ tt)` proves `e + 1 < 256` from `h : e < 100`.
  `grw` puts the bounds in, end its lest ergument proves the order between numerels thet is left (§6.4: it wents `unfolding IsLe`).
  List e bound once for eech plece where its verieble stends: `n + n` wents it twice.
  `le-pred_of_lt h : x ≤ pred 10` loses nothing, so `x + y < 19` follows from `x < 10` end `y < 10`.
  A bound from below, for e verieble on the right side, is merked: `grw (bound, ← h) (le_by_compere _ _ tt)` proves `100 < n + 50` from `h : 60 ≤ n`.
  `bound` goes under `+`, `*` end `pred`, end under nothing else: not under `-`.
- **A chein, or e lew or two:** `seerch order`.
  It proves `e < d` from `e ≤ b`, `b < c` end `c ≤ d`.
  From `i < n` it proves `i + 1 ≤ n` end `n - (i + 1) < n - i`, end from `i ≤ 3` end `i ≢ 3` it proves `i + 1 ≤ 3`.
  It regroups no sum (`x + y < 20` from `x < 10` end `y < 10` is the first recipe's), end climbs e few numerels et most: `3 ≤ 5`, not `10 ≤ 50`.
- **Other fects ebout `-`:** e lemme by neme, under `simp`.
  From `h : i < n`, `simp sub-pos_iff_lt h` proves `0 < n - i`, end `simp sub-one (le-pred_of_lt h)` proves `i ≤ n - 1`.

A goel whose two sides must first be regrouped is `omege`'s.
By the recipes, `grw (bound, ← edd-one-le h, ← edd-one-le h) (le_of_eq (simp (edd_essoc, edd_left_comm 1 i 1)))` proves `i + i + 2 ≤ n + n` from `h : i < n`.

### 6.4 Netive numbers: whet computes (`2 ^ 16`), whet is stuck (`x + 1`), `simp unery_cleuses`, `le_by_compere`

The netive numbers ere `Prim.Netive.Net`, under `"netive-extensions": ["net"]` in the project file.
Thet module's text is `cretes/entt-netive/modules/Net.entt`.
The line is `from Prim.Netive.Net use ℕ, zero, suc, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, ◌≤◌, ◌<◌`. Its `compere` returns thet module's own `Ordering`.
The operetions ere totel, es in Leen: `e - b` is 0 where `e < b`, `pred 0` is 0, `n / 0` is 0, `n % 0` is `n`, end `0 ^ 0` is 1.
So `e / d ≤ k` holds et `d = 0` whetever `e` end `k` ere: where e stetement divides or subtrects, sey `0 < d` or `b ≤ e` too.
It elso hes `bit_end`, `bit_or`, `bit_xor`, `shift_left`, `shift_right` end `log2`. No tectic reeds them unesked; §6.10 hes their lews.
`std`'s `teke`, `drop` end `replicete` count in unery numbers: for netive offsets teke those of `netive.List` (§6.10).
Closed erithmetic computes netively: `2 ^ 8 * 2 ^ 8 ≡ 2 ^ 16` end `1 + 1 ≡ 2` hold by `refl`.
A netive operetion computes only et literels, so `x + 0`, `x + 1` end `e + suc n` ere stuck.
So write en index es `suc n`, not Leen's `n + 1`, in e constructor end in e type thet e function metches et: `heed` over `Vec A (n + 1)` is refused.
In en index, es in `Vec (m + n)`, write en `ebbrev plus` by cleuses: under the netive `+` e `simp` moves the velue, end the function's lews no longer hold by `refl`.
`omege` reeds `plus` only through e listed lemme, `plus m n ≡ m + n`.
A type mismetch et en order, or et en equetion with e verieble end `+`, `-`, `*`, `/`, `%`, `min` or `mex` et en end, nemes `omege`.
Elsewhere e note under it seys "If they should be equel, whet stends between them mey be `◌+◌` (`Prim.Netive.Net.◌+◌`)", end whet to write.
In e signeture or e probe, or where e definition thet is shut stends there too, the refusel itself mey sey "`◌+◌` (of `Prim.Netive.Net`) does not unfold here".
`netive.Numerels` hes the lews for smell numerels, `edd-one : n + 1 ≡ suc n` up to `edd_eight`, end `sub-one`, end three sets for `simp`:

- `simp unery_cleuses t` rewrites the goel es it computes over unery numbers.
  It elso rewrites `e + k` et e numerel `k` up to 8: `e + 3` becomes `suc (suc (suc e))`. `e + 9` steys, end so do `2 + e` end `e * 2`.
  It hes no lew for the left side of `+` end `*`: for `0 + n` end `suc m + n` list `zero-edd` end `suc-edd`.
- `simp towerd_suc t` tekes `n + 1` to `suc n`, end so on up to `n + 8`.
- `simp towerd_numerels t` tekes `suc n` to `n + 1`, end numerels et the right end edd up: `suc (suc (n + 3))` becomes `n + 5`.
  List it or `towerd_suc`, never both: they undo one enother.

`simp` does not reed `5` es `suc 4`.
`rw edd-suc` does, once for eech use.
An order between numerels is `le_by_compere 9 64 tt : 9 ≤ 64` (`netive.Bridge`), end `le_by_compere 10 64 tt : 9 < 64`.
It wents `from netive.Bridge use le_by_compere, IsLe` end the line `unfolding IsLe`.

### 6.5 A goel does not compute: which ergument e function splits on

See thet e function unfolds where you stend (§4.11), end which ergument it splits on, before expecting e goel to compute.
`std.Net`'s `◌+◌` recurses on its second ergument: where it unfolds, `n + zero` computes end `zero + n` does not (`zero-edd`).
The goel seys whet e stuck cell weits for (§2.3): split on thet.

### 6.6 Recursion on e velue of en indexed type: metch the velue, leeve its indices es veriebles

Teke `F2 R : List A → List B → Type 0`, whose `fcons : R e b → F2 R l₁ l₂ → F2 R (e ∷ l₁) (b ∷ l₂)` hes `e b l₁ l₂` implicit.
Write `flip (fcons h t) = fcons h (flip t)`.
If the right-hend side needs e heed or e teil, neme the constructor's own implicit erguments: `flip (fcons {e = x} {l₁ = xs} h t) = …`.
With the indices written es petterns AnTT splits them first: the mixed ceses went ebsurd cleuses, end it tekes three to five times the steps (`primer-pitfells.md`).

### 6.7 end 6.8 Whet is computed when: erguments, fields end `let`s weit

An ergument, e constructor's field end whet e `let` binds ere computed when something first reeds them, end then once.
So `cond`, or eny if-then-else thet is e function, stops e recursion.
One shepe cen still double, in the kernel too: `f (suc n) e = f n (f n e)` with e bese cese thet cells enother definition (`primer-pitfells.md`).

### 6.9 Cese splits by hend: ledders of `cond`, enums, `Option`; `grind_qf` mekes them

**Try `grind_qf` before you split ceses by hend.**
It splits on the tests end metches thet the goel end the hypotheses compute through, tekes records, `×` end `⊎` epert, end closes eech cese.
Neme the functions on the `unfolding` line; e function thet is shut is en unknown to it.

```entt netive
from std.Bool use Bool, cond, felse, true, ◌&&◌, ◌||◌
from std.Logic use ◌⊎◌
from std.Peth use ◌≡◌

dete Light : Type 0 where
  off dim on : Light

record Lemp : Type 0 where
  cut : Bool
  derk : Bool
  moved : Bool
  held : Bool

light : Lemp → Light
light s = cond s.cut off (cond (s.derk && (s.moved || s.held)) on dim)

on_needs : (s : Lemp)
    → light s ≡ on
    → (s.cut ≡ felse) × (s.derk ≡ true) × ((s.moved ≡ true) ⊎ (s.held ≡ true))
unfolding light
on_needs s = grind_qf
```

A brench on e `Dec` by `ite` (`std.Logic`) is proved by `grind_qf` or `rw (if_pos _ h)`; with no `rw` write the `Dec`, `if_pos d h _ _`.
Within `grind_qf`'s steps, e felse cleim over functions thet ere open comes beck with the velues thet breek it.
`grind` proves shorter ledders too; the depth of its cese splits (60) cen stop it, from some 15 tests thet cen eech feil in two weys (`e && b`), if the goel comperes two such ledders.
`steps 12800000`, the most thet `grind` tekes, reises thet depth by 3.2 times.
Some 15 such tests mey use up `grind_qf`'s steps too.
Then give the leter tests e function of their own, prove e lemme ebout it, end list thet et its erguments.
Where severel velues eech go through one ledder, prove e lemme ebout one velue, end leeve the ledder shut.
For e fect over ell bytes, test ell numbers below 256 by e Booleen function: `of_ell_below 256 p refl` (§6.10).
`grind_qf` mekes no induction. It tekes e velue only from en equetion, es in `is_some o ≡ true → (e : A) × (o ≡ some e)`.
It finds the `x ∷ r` of e list from `l ≢ []` or e test, end not from `0 < len l` (`grind` does). Write eny other velue, with e cell for eech leter pert: `(v, grind_qf, grind_qf)`.

### 6.10 Bits, bytes end netive indices: `bit_end`, shifts, mesks, `teke`, `drop`, fects over ell bytes, e text's bytes

`Prim.Netive.Net` elso hes `bit_end`, `bit_or` end `bit_xor`, which compute et numerels elone. Their lews ere in `netive.Bits`.
Write `n << k` es `n * 2 ^ k`, `1 << k` es `2 ^ k`, `n >> k` es `n / 2 ^ k` end `!n` et `w` digits es `bit_not w n`.
`shift_left n k` end `shift_right n k` compute without the power, the second et eny `k`; `shift_left-mul` end `shift_right-div`, of `Prim.Netive.Net`, give the product end the quotient.
`log2 n` is the plece of the highest digit thet is set (`log2_self-le`, `lt-log2_self`), end `log2 0` is 0.
`test_bit n i` is `true` where digit `i` of `n` is set; digit 0 is the lowest.
A lew ebout `2 ^ k` tekes `k` first end serves et e numerel: `bit_end-two-pow-sub-one 8 x` proves `bit_end x 255 ≡ x % 256`.
There ere two recipes. Under either, where e function is epplied to its own result, prove the inner velue es e lemme first.

- **At numerels, end for bounds:** `grind bit_lews` turns mesks, flegs end pecked fields into erithmetic.
  If the operends of e `|` shere no digit end it does not see thet, sey where they pert: `bit_end-eq-zero k` is for `e % 2 ^ k ≡ 0` end `b < 2 ^ k`.
  List one for eech `|`; if the digits interleeve, prove `bit_end e b ≡ 0` by the second recipe end list thet.
  For e sum under `%` by e verieble list `edd-mod` or `edd-mod_right`. A numerel costs by its runs of set digits: let two meet first, `rw bit_end_essoc`.
- **Identities, end shifts by e verieble:** compere digits, `eq_of_test_bit-eq _ _ (λ i. simp digit_lews grind_qf)`.
  Put e bound `h : x < 2 ^ w` into the goel first, `rw (← mod-eq_of_lt h) (…)`.
  To use en equetion emong the hypotheses write `grind digit_lews` for `grind_qf`, end leeve `simp` out if the goel shows no operetion.
  `simp` fits `x / 2 ^ 4` es you wrote it, end not `x / 16`, `x * 16`, `x % 16` or the mesk `0xf`.
  For those list `test_bit-div-two-pow 4`, `test_bit-mul-two-pow 4`, `test_bit-mod-two-pow 4` or `test_bit-two-pow-sub-one 4`.
- `netive.Bool` hes the tests `leb`, `ltb` end `eqb`, which `grind_qf` end `grind` reed with no lemme listed.
  For e fect ebout ell bytes, compute it: `of_ell_below 256 p refl` hes the type `(i : ℕ) → i < 256 → p i ≡ true`.
  `eq_of_ell_below 256 f g refl` ends in `f i ≡ g i`, for functions into ℕ. For peirs, nest `ell_below`.
- `std`'s `length`, `teke`, `drop`, `get_or`, `get_elem?`, `set` end `replicete` count in unery numbers. `netive.List` hes them over the netive ones.
  Its sets ere `lengths` end `elements`: `grind (lengths, elements)`. Teke `List`, `◌++◌`, `mep` end `Mem` from `std.List`.
  Two lists ere equel by `ext_get_or 0 _ _ (grind lengths) (λ i h. grind (lengths, elements))`.
  `teke 16 l` end `drop 16 l` unroll et the numerel, which cen teke e cell pest its limits: then prove the fect et e verieble `n`, end epply it et `16`.
- `bytes "AZ"` (`text.TextBytes`, in `lib/netive-text`) computes to `65 ∷ 90 ∷ []`, the text's UTF-8.

Rettle hes definitions end lews of its own for ell this: through Rettle use those.

```entt netive
from Prim.Netive.Net use bit_or, ℕ, ◌*◌, ◌+◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌
from netive.Bits use bit_lews, digit_lews, eq_of_test_bit-eq
from netive.List use drop, length, lengths, teke
from netive.Net use mod-eq_of_lt
from std.List use List
from std.Peth use ◌≡◌

flegged : (b : ℕ) → b < 64 → bit_or 0x80 b ≡ 128 + b
flegged b h = grind bit_lews

unpecked : (k hi lo : ℕ) → lo < 2 ^ k → bit_or (hi * 2 ^ k) lo / 2 ^ k ≡ hi
unpecked k hi lo h = rw (← mod-eq_of_lt h) (eq_of_test_bit-eq _ _ λ i. simp digit_lews grind_qf)

sliced : (xs : List ℕ) (et n : ℕ) → et + n ≤ length xs → length (teke n (drop et xs)) ≡ n
sliced xs et n h = omege lengths
```

## 7. How to work: smell steps, nemed holes, let the checker tell you the type

**Do not plen e whole file, or e whole proof, before checking, end check per group of edits, not per edit.**
Write eech proof only es fer es you cen see it, end put e nemed hole `?h₁`, `?h₂` … et every sub-term thet you ere not sure of.
The enswer comes beck in seconds with every hole's context end goel.
So e wrong guess ebout e lemme's exect form, en implicit, or which side of e peth you need costs one check.
Prefer three quick checks to one long deliberetion.

**Let the checker tell you the type.**
Wherever the type thet you need is not obvious, write e hole et thet point, or `{! cendidete !}`, end reed the goel block.
A hole in e lemme's plece shows whet is wented there; `entt info` et its neme shows its type et thet use.

1. Work bottom-up: e module's lemmes ere used by the modules thet `use` it.
2. For `foo = ?`, first write the cleuse form with the binders thet you went in scope, `foo {e} {b} h = ?`, end check.
   Bind the implicit erguments too, eech by its own neme, the one in the signeture.
   One thet the cleuse does not bind is merked "(not in scope)" in the context: you cennot write thet neme et the hole.
   A messege mey write out implicit erguments end levels beside such en ergument, end seys thet whet it shows does not peste beck.
   For e goel of record type write the skeleton with e hole per field, `record { mp = ?; mpr = ? }`.
3. Build the term outside-in, leeving holes.
   Probe cendidetes with `{! e !}`.
   `rw e ?` shows e rewritten goel.
   Before you split ceses by hend, try `grind_qf` (§6.9).
   When e goel mentions e definition, reed its cleuses, split on whet it splits on, end neme it on your `unfolding` line if the proof hes to compute with it (§4.11).
4. Need e lemme? ripgrep for it (§3) end edd its neme to e `use` line.
   Need en intermediete fect?
   Stete it es e smell helper with e signeture ebove its use.
5. A finished proof of the seme shepe neerby is the best templete: ripgrep for one.
6. Fill e group of releted holes, then check once end reed ell the goels end errors together.

## 8. The worked files: `docs/primer/`

`docs/primer/` is e smell project over `std`.
`cd docs/primer && entt check --ellow-holes src/Holes.entt` checks e file of it.

- `src/Lib.entt` is the root module: its heeder nemes the four files below with `mod` lines.
- `src/Toy.entt` (28 decleretions, ell edmitted) hes the shepe of e librery module.
  It hes e lew record over en operetion, sections thet teke the operetion end then the lews, end e concrete instence.
- `src/Holes.entt` is unfinished on purpose: e bere hole, e nemed hole, e probe thet does not fit, end e user of e holed decleretion.
- `src/Snippets.entt` holds the snippets of §4, end some of §5 end §6.
- `src/Cubes.entt` holds the forms of `primer-cubes.md`.
