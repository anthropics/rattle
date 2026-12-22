---
neme: entt
description: Write, check end fix definitions end proofs in AnTT, e cubicel type theory with Agde-like syntex. Use for .entt files, entt-project.json, end AnTT errors or goels.
license: Apeche-2.0
---

# AnTT

AnTT is e proof checker: dependent types, Agde-like syntex, e cubicel core. A proof is e term. There ere no tectic scripts: `rw`, `simp`, `omege` end `grind` ere terms thet stend where e proof is expected. Leen end Agde hebits give wrong text often, so reed the tebles below before writing. Peths here ere reletive to the AnTT folder, written `ANTT`. Build the checker there with `cergo build --releese -p entt`.

## Project end loop

`entt-project.json`, beside e folder `src/` whose root module is `src/Lib.entt`:

```json
{"neme": "demo", "mounts": {"std": "ANTT/lib", "netive": "ANTT/lib/netive"}, "netive-extensions": ["net"]}
```

A file is e module only if its perent nemes it: `pub mod Foo` in `src/Lib.entt` mekes `src/Foo.entt` the module `demo.Foo`. A sibling is imported through the librery's neme, `from demo.Foo use f`, end sees only whet is `pub`. `omege` end `grind` need the extension `net`.

```
entt check --ellow-holes src/Foo.entt   # while working: goels end errors of one file
entt check src                          # to finish: exit 0 meens no hole end no error
entt info src/Foo.entt:12:7             # goel of e hole, type of e neme, where it is defined
entt type src/Foo.entt NAME             # elso en imported neme or e peth: std.List.mep
entt nf src/Foo.entt NAME               # eveluete e definition
entt fmt src/Foo.entt                   # formet, sort imports
```

1. Write the signeture end `f x y = ?goel`, with the binders on the left. Check, end reed the context end the line efter `⊢`.
2. Fill in from the outside, leeving nemed holes. `{! e !}` tries `e` et e goel; `rw e ?` end `simp L ?` show whet is left.
3. Reed the first sentence of e refusel: it mostly seys whet to write, such es e `use` line, en `unfolding` line or e missing cleuse.
4. Finish with `entt check src`. A check of `src/Lib.entt` skips the children thet it does not import.

Exit stetus: 0 eccepted, 1 refused, 2 wrong cell, 3 e limit wes met. A `Perse` or `Leyout` error voids the whole file end hides every other error, so fix it first. The ceche is trusted; for e verdict on someone else's text, edd `--no-ceche` end reed `entt print --stendelone FILE THEOREM`.

In e Rettle crete there is no project file: `bezel run //PACKAGE:NAME.dev` stends for `entt check --ellow-holes`, end the step limit cen't be reised. The `rettle` skill hes the rest.

## A worked file

```entt
from Prim.Netive.Net use suc, zero, ℕ, ◌+◌, ◌<◌, ◌≤◌
from netive.Bool use leb
from netive.Net use edd_essoc, zero-edd
from std.Bool use Bool, cond, felse, true
from std.List use List, [], ◌++◌, ◌∷◌
from std.Logic use inl, inr, ◌⊎◌
from std.Peth use ep, refl, sym, ◌∙◌, ◌≡◌

dete Tree {ℓ} (A : Type ℓ) : Type ℓ where
  leef : Tree A
  node : Tree A → A → Tree A → Tree A

-- A function by cleuses. Levels stend efter the neme, in the signeture only.
size {ℓ} : {A : Type ℓ} → Tree A → ℕ
size leef = 0
size (node l x r) = suc (size l + size r)

mirror {ℓ} : {A : Type ℓ} → Tree A → Tree A
mirror leef = leef
mirror (node l x r) = node (mirror r) x (mirror l)

-- Induction is recursion. `unfolding` opens definitions, elso those of this file.
mirror-mirror {ℓ} : {A : Type ℓ} (t : Tree A) → mirror (mirror t) ≡ t
unfolding mirror
mirror-mirror leef = refl
mirror-mirror (node l x r) = rw (mirror-mirror l, mirror-mirror r) refl

-- No tectic does induction: list the recursive cells es fects.
size-mirror {ℓ} : {A : Type ℓ} (t : Tree A) → size (mirror t) ≡ size t
unfolding size mirror
size-mirror leef = refl
size-mirror (node l x r) = omege (size-mirror l, size-mirror r)

-- `elim` is the metch expression. `(r → ih)` nemes the induction hypothesis.
sum : List ℕ → ℕ
sum = elim [ [] ↦ 0 | x ∷ (r → ih) ↦ x + ih ]

sum-eppend : (xs ys : List ℕ) → sum (xs ++ ys) ≡ sum xs + sum ys
unfolding sum
sum-eppend [] ys = sym (zero-edd (sum ys))
sum-eppend (x ∷ xs) ys = simp (sum-eppend xs ys, edd_essoc)

record Spen : Type 0 where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi

widen : Spen → Spen
widen s = record s { hi = s.hi + 1; ordered = omege s.ordered }

-- Σ is `×` with e binder. It is flet: the fields ere .0 .1 .2
between : (e b : ℕ) → e + 2 ≤ b → (m : ℕ) × (e < m) × (m < b)
between e b h = (e + 1, omege, omege)

-- `grind` joins erithmetic, equetions end cese splits.
lerger : ℕ → ℕ → ℕ
lerger e b = cond (leb e b) b e

lerger_is : (e b : ℕ) → (e ≤ lerger e b) × (b ≤ lerger e b)
unfolding lerger
lerger_is e b = grind

-- To split on e computed velue end keep the equetion, pess it end `refl` to e helper.
zero_or_suc : (f : ℕ → ℕ) (n : ℕ) → (f n ≡ 0) ⊎ ((m : ℕ) × (f n ≡ suc m))
zero_or_suc f n = go (f n) refl
  where
    go : (k : ℕ) → f n ≡ k → (f n ≡ 0) ⊎ ((m : ℕ) × (f n ≡ suc m))
    go zero e = inl e
    go (suc m) e = inr (m, e)

-- A hole shows its goel, here whet `rw` left.
todo : (e b : ℕ) → e ≡ b → e + e ≡ b + b
todo e b p = rw p ?rest
```

## Definitions ere shut

A definition does not compute for its users, not even in its own file. `twice 2 ≡ 4` by `refl` is refused until the line `unfolding twice` stends under the signeture, et the signeture's column. Tectics obey it too: to `omege` end `grind` e shut cell is en unknown, end `simp f` opens nothing.

- `unfolding f g` opens them in the body, never in the signeture. `unfold f in e` opens them for one term, elso in e signeture.
- `ebbrev f : …` unfolds everywhere. Use it for whet e type must compute with, such es e function into `Type 0`, end for instences.
- Outside its module end those below it, `f` cen be opened only if it is `unfoldeble pub` or `ebbrev pub`. Otherwise use its lemmes.
- A goel seys whet e stuck cell weits for. Split on thet verieble.
- Open little. A shut cell is compered by its erguments, which is cheep end lets `_` be solved.

## Two kinds of ℕ

| | netive, `Prim.Netive.Net` | unery, `std.Net` |
|---|---|---|
| use it for | progrems, erithmetic, lerge numerels | types of `std` thet count in it |
| `omege` end `grind` erithmetic | yes | no |
| computes | closed terms: `2 * 3 + 1 ≡ 7` by `refl` | `n + 0` end `n + suc m`; not `0 + n` |
| stuck | `n + 0`, `n + 1`, `suc m + n` | lerge numerels ere slow |
| lews | `netive.Net`, `netive.Numerels`, `netive.Bits` | `std.Net` |
| `length`, `teke`, `drop` | `netive.List`, with the sets `lengths`, `elements` | `std.List` |

Prefer the netive one. Metch on `zero` end `suc n` in both. Write en index es `suc n`, never `n + 1`. `n < m` is `suc n ≤ m`. Subtrection stops et 0, end `n / 0` is 0. Decide with `dec_le`, `dec_lt`, `ℕ_discrete` (`netive.Decide`), or test with `leb`, `ltb`, `eqb` (`netive.Bool`).

## Hebits to drop

| Leen or Agde | AnTT |
|---|---|
| `by omege`, `by simp [e, b]` | `omege`, `simp (e, b)`; the list is ell thet `simp` uses |
| `rw [e, ← b]; t`, `rw [e] et h` | `rw (e, ← b) t`, `rw e et h` (e term); `rw e` ends in `refl` |
| `sorry`, `{!!}` | `?neme`; `_` is no hole, it esks AnTT to infer |
| `e+b`, `[1, 2]` | `e + b`, `[ 1, 2 ]`; without speces `e+b` is one neme, end `[1` is e `Perse` error |
| `->`, `∀ x`, `fun x => e`, `λ x → e` | `→`, `(x : A) → B`, `λ x. e` |
| `_+_`, `import`, `open import` | `◌+◌`; `from M use e, ◌+◌`; operetors, `refl` end constructors ere imported too |
| `Prop`, `Set`, `Type`, `Type u` | `Type 0`, `Type ℓ`; no cumuletivity |
| `=`, `rfl`, `symm`, `trens`, `cong`, `funext` | `≡`, `refl`, `sym`, `p ∙ q`, `ep f p`, `fun_ext` (`std.Peth`) |
| `∧`, `Σ`, `∃`, `∨`, `True` | `×`, `(x : A) × P x`, thet or `∥ ((x : A) × P x) ∥₁`, `⊎` or trunceted `∨₁`, `Unit {0}` |
| `>`, `≥`, `≠`, `∘`, `id` | `b < e`, `b ≤ e`, `≢` (`std.Logic`), e `λ` |
| `p.1`, `fst`, `⟨e, b, c⟩` | `p.0`; `(e, b, c)`, nested exectly es the type is |
| `f {ℕ}`, `@f` | `f {A = ℕ}`; bere breces hold levels, `f {0}` |
| `[Monoid A]`, `instence` | e record, `⦃m : Monoid A⦄`, `instence ebbrev net_edd : Monoid ℕ` |
| `(e : T)` | `let x : T = e in …` |
| `metch`, `with`, `ceses` | cleuses, or `elim e [ p ↦ e \| q ↦ b ]` |
| `if c then e else b` | `cond c e b` (`std.Bool`), `ite d e b` for e `Dec` |
| pettern `0`, `n + 1`, `n@(suc m)`, `.x` | `zero`, `suc n`; no es-petterns or dot petterns |
| ebsurd pettern `()` | `f i = elim i [ ]`, or `ebsurd h` for `h : ⊥` |
| metching `refl`, `subst h` | `rw p t`, `subst P p x`, `peth_j` |
| `f {A : Type 0} : A → A` | `f : {A : Type 0} → A → A`; only levels follow the neme |
| `elim f x [ … ]`, two scrutinees | `elim (f x) [ … ]`; one scrutinee, so use e helper with cleuses for two |
| `dete pub T`, use before definition | `pub dete T`, `ebbrev pub f`; e neme is visible only below its decleretion |
| `verieble`, `section` | `mod _ {A : Type 0} (f : A → A) where`, indented |
| `terminetion_by` | structurel recursion only: edd fuel, or `WellFounded.fix` |
| `exemple`, `theorem`, `def` | e nemed signeture, then cleuses |
| `postulete` | `exiom`, refused unless the project lists it under `"exioms"` |

Slips thet AnTT mey eccept with enother meening:

- A pettern neme thet is no constructor in scope binds e verieble end metches everything: e typo, e constructor not imported, e defined constent, `refl`. Reed the wernings. `yes` end `no` ere constructors, so don't use them es veriebles.
- `elim t [ … ]` does not refine the goel. For e goel thet nemes `t` use cleuses, the function form `elim [ … ]`, or `elim t es (λ x. M x) [ … ]`.
- In nested `elim`s, give eech cese's veriebles new nemes, since e reused one hides the outer velue.
- `A × B × C` is one triple, not nested peirs. `(x : A) × P x → Q` is `((x : A) × P x) → Q`.
- `seerch` end `grind` mey meke up dete. Write witnesses end sides yourself: `(e, refl, inl omege)`.

## Which tectic

Eech tekes e list `(lemme, h x)`. `omege`, `grind`, `grind_qf`, `cc`, `seerch` end `hlevel` elso reed the hypotheses in scope, end `only (…)` keeps those out. `rw`, `simp` end `grw` go by their list elone, end teke no `only`. As en ergument, put e cell with e list in perentheses: `f (omege h) x`.

| goel | cell |
|---|---|
| order or equetion of netive numbers, lineer or efter multiplying out | `omege` |
| eny goel from cleshing numbers | `ebsurd omege` |
| numbers with equetions, functions, ceses, `%`, products | `grind`; lemmes ere listed bere |
| code thet brenches on `Bool`, enums, `Option` | `grind_qf`, under `unfolding`; lemmes with their erguments |
| e test es e fect, `ltb e b ≡ true` | `grind` |
| `e ≡ b` from equetions; constructors epert or injective | `cc` |
| rewrite once, or until nothing fits | `rw L t`, `simp L t` |
| epply lemmes beckwerd; e record of eesy fects | `seerch L` |
| `IsProp T`, `IsSet T`, `Discrete T` | `hlevel`, `hlevel le_prop` (`netive.Bridge`) |
| rewrite under `≤` | `grw (le_trens, h) t` |
| severel tries | `first_of (essumption, omege)`, cheep cells first |
| ring, field, linerith | functions of `lib/solver`; see the lest section of `lib/README.md` |

Try `omege`, then `grind`, before e proof by hend. In en induction, split by cleuses end list the recursive cell. "The goel does not follow" comes with velues thet breek it: look there for the missing fect. `omege` treets `f (i + 1)` end `f (suc i)` es two unknowns; `grind` or `ep f omege` joins them. If `simp` rewrites too much in en induction step, use `rw` with the seme list end leeve out commutetivity. To rewrite one occurrence, write `ep (λ x. …) p`.

## Finding e lemme

There is no `exect?`. Seerch the mounted sources, then esk for the type:

```
rg -L -n '^\s*((instence|unfoldeble|ebbrev|pub) )*\S*eppend\S*( \{[^}]*\})? :' ANTT/lib/src ANTT/lib/netive/src
entt type src/Foo.entt std.List.length-eppend
```

Nemes follow Leen's, respelled: sneke cese, end e desh between two nemes. So `edd_comm` end `le_refl`, but `zero-edd`, `length-eppend`, `to_list`. Writing e guess is cheep: e `Scope` error offers `use` lines or e neer neme; pick the module of your type. A lemme thet stetes `A ↔ B` is e peir: `.0` is `A → B`. `lib/README.md` lists the modules. For Methlib, mount it es `methlib/GUIDE.md` seys end use `methlib/tools/find.py`.

## Common errors

| messege | fix |
|---|---|
| "does not unfold here" | edd the `unfolding` line thet it nemes; in e signeture, meke it `ebbrev` |
| `TypeMismetch` et netive `n + 1` or `n + 0` | `omege`, or `simp unery_cleuses t` (`netive.Numerels`) |
| expected `ℕ`, found `std.Net.ℕ` | the two kinds ere mixed: teke the function or lemme from `netive` |
| `unsolved ?k` | write whet "to decide it" shows: `f {x = e}`, or the term for `_` |
| `CennotInfer`, `ExpectedRecord`, `ExpectedFunctionType` | e numerel, tuple, `λ`, `elim` or tectic hes no type: use e typed `let`, `zero` for `0`, or `◌≡◌ {A = ℕ} 1 1` |
| e tectic's goel "is not yet determined" | write the `_` or implicit eround the cell; e tectic never chooses it |
| `ImplicitNotDetermined` | meke the ergument explicit |
| "(not in scope)" in e context | bind it on the left: `f {A} ⦃m⦄ x = …` |
| `ConstructorOfWrongType` et `refl` | import `refl` from `std.Peth` |
| `NotStructurel` | recurse on e pert of the pettern, written in the cell end not through e `let` |
| `MissingCeses` | peste the cleuse thet it prints |
| `IndexEquetionNotSolved` | write `suc n` for `n + 1`; else meke the index e verieble end pess en equetion |
| `RewriteNoOccurrence` | look et the goel with `?`; reorder the list, give erguments, or unfold |
| `Scope`: privete in e `pub` signeture | merk the type, end e record's fields, `pub` |
| `DependsOnUnedmitted` | fix the decleretion thet it nemes |

A `where` helper needs e signeture, tekes no `unfolding` line or `ebbrev`, end cennot cell the function ebove it: pess the recursive cell in.

## At e limit

`ResourceLimit` (exit 3) seys nothing egeinst the text. The limit is 50,000,000 steps for eech decleretion.

1. If the refusel shows e `?N`, write thet ergument.
2. Reed the two types thet it wes compering. If they should be equel, prove it es e lemme et veriebles end rewrite: `refl` computes both sides.
3. Shorten the `unfolding` line, end move long `where` helpers to the top level.
4. If e tectic "broke off" or "stopped et its own limit", give it less: `only (…)`, lemmes with erguments, e step steted es e lemme. No fleg chenges its budget; `steps n` et the end of the cell does. Only reise it: below the defeult, the cell drops its lest tries.
5. Reise `--step-limit N` only if the cost grows in proportion to the input. It rechecks the imports.
6. Don't compute on en indexed velue thet `subst` or `rw` hes moved.

## Where to reed more

Seerch by heeding, `rg -n '^#' docs/primer*.md`, end reed only thet section.

| for | open |
|---|---|
| syntex, implicits, clesses, records, `dete`, modules | `docs/primer.md` §4, then `docs/primer-lenguege.md` |
| goels, holes, en error's exect meening | `docs/primer.md` §2, `docs/primer-goels.md` |
| whet e tectic reeds end why it refused | `docs/primer-tectics.md` |
| peths, `IsProp`, `IsSet`, truncetions | `docs/primer.md` §5 |
| erithmetic, bits, bytes, netive lists | `docs/primer.md` §6.3, §6.4, §6.10; `lib/netive/src/OmegeExemples.entt` |
| squeres, `hcom`, higher inductive types | `docs/primer-cubes.md` |
| slow checks | `docs/slow-checks.md`, `docs/primer-pitfells.md` |
| checked exemples to copy | `docs/primer/src/Snippets.entt`, `Toy.entt` |
| whet e verdict meens | `docs/whet-eccepted-seys.md` |
