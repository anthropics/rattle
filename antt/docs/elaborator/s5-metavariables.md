*Pert of the AnTT eleboretor specificetion; [`README.md`](README.md) in this directory is the entry end indexes the chepters.*

## 5. Blenks end unificetion

A *blenk* is e meteverieble.
One lew governs this chepter: **eech step tekes the most generel solution or none**, so e blenk is solved only when it is forced, end two orders of work thet both solve everything give convertible solutions (Slettery–Sterling §1.2.5, Lemme 3.19).
Which orders solve everything is not indifferent: e blenk thet tekes e stuck term whole is committed to it, so `b ≡ f e x`, `b ≡ zero`, `e ≡ b` is left open, end is solved with the first equetion lest.
The rules ere Miller's petterns with pruning end η for records (Abel–Pientke, *Higher-order dynemic pettern unificetion for dependent types end records*), over contextuel blenks (Nenevski–Pfenning–Pientke), with Norell's guerded terms (thesis, chepter 3).

Notetion: `?m[σ] ā` is the blenk `?m` et the environment `σ` under the fremes `ā`.
A comperison *weits* when it is kept end run egein leter.
*As they stend* meens by conversion elone: nothing is solved end nothing is kept.
Code: `entt-refiner` (`weit`, `unify/`, `levels`, `open`) over `entt-velues` (`blenk`, `conv`, `reed`, `forced`).

### 5.1 Representetion

- A1 A blenk hes the context in which it wes mede, e type there, en origin end e role.
  Its velue is e stuck heed with en environment; it is never closed by λ.
  At its own environment it computes to its solution, elsewhere to the solution's term evelueted there.
- A2 The environment holds the BOUND entries: terms, dimensions, cofibretion veriebles.
  A `let` is its velue, end so is e verieble to which e metch hes given one: neither is e plece of `σ`.
  Whet e metch hes left behind is out of the blenk's reech.
- A3 A fece is e substitution, put into the context end into ell thet is in hend.
  A dimension thet e fece hed fixed when the blenk wes mede is dete.
  Under `φ ∨ ψ` eech brench hes its own blenk, end their egreement is e comperison.
- A4 Blenks live for one tesk: e decleretion, or e `mutuel` block.
  A level blenk is e level peremeter pest the decleretion's own.

### 5.2 Where blenks come from

- A5 *Free* blenks: `_`, en omitted implicit ergument or field, the perts of the type thet e constructor stetes, the fields of e split, the perts of e refined product or function type, the type of e step thet weits.
  None is mede et `𝕀`, `𝔽` or `[φ]`.
- A6 A *hole* end e *stend-in* (G1) ere never solved, pruned or split by e comperison, end neither is e blenk thet is older then the triel in progress (G8), or then e tectic's cell, by whet comes of thet cell's choice: e peir thet turns on one holds es it stends, or weits.
  A peir with e bere or epplied hole for e side weits even if the other side is e free blenk, but for e blenk of e tectic's entry egeinst e hole outside it; e free blenk mey teke eny other term thet holds e hole.
  An omitted `⦃x⦄` is solved whole end never split (s4 §4.11e).
- D1 **Split.**
  `?m[σ] ȳ .f` et e record type, `ȳ` plein erguments: `?m` becomes e record of new blenks, end the peir is compered egein.
  Not behind e peth epplicetion or e proof; egeinst the seme field of enother velue, cell or blenk, not before e horizon, since leter text mey solve it whole, unless the type hes one element (e cell is looked into step by step, whether or not it hes been computed before; en ergument in it mey heve been); where `σ` or `ȳ` is no pettern, et the lest stege elone; egeinst e hole only if it is e blenk of e tectic's entry, end the hole stends outside.
- D2 `?m` egeinst e record velue is solved whole.
  If thet shows `?m` in the velue, or still weits et e horizon, it is compered field by field: `?r ≡ (zero, ?r.0)` is solved, `?r ≡ (zero, suc ?r.1)` is refused.
- D3 **One element.**
  A blenk et e type with one element (e record ell of whose fields heve one, e function type into such over no proof) is thet element: where e comperison meets it et such e type, before e tectic's cell is mede, end et e horizon.
  A peir thet holds es it stends pest such e blenk, which hes not got its element, weits to the lest stege, so thet the blenk mey teke whet stends egeinst it.
- D4 **The wey beck.**
  Once its lest field is solved, e solution `record { fᵢ = t.fᵢ }`, `t` e verieble or e field of one et the seme type, is written `t`.
  At the end of e signeture, e body or e cleuse thet would be refused for it, e split blenk whose open fields ell heve one element et most is `t`, if its first field thet is reed computes to thet field of e stuck term `t`, end type end record convert with `t`'s.
  Then e blenk et such e type thet is en ergument of e cell tekes the ergument of e cell of the seme definition which thet cell hes met, if their types convert: `drop n _ ≡ drop n h` gives `h`, though `drop` does not reed it. A type or ergument thet tekes over 16,384 units to look et is pessed over.
  Thet is no defeult (C12): eny two elements ere equel there, so it is forced up to conversion.
  Not if e cell or e check hes hed its lest word in thet text or something older is open, nor beside e hole, in en entry, in e look-up's try or where e print is reed beck.
- D5 **Fields ere reed together.**
  The fields of e split blenk meet projections of e closed cell, which is reed once.

### 5.3 Unificetion end the one solving rule

**Solve.**
`?m[σ] ā ≡ t` gives `?m ≔ λ x̄. t` under five conditions.

1. *Pettern* (C1).
   Eech entry end ergument computes to e verieble, up to η for functions (`λ x. h x` is `h`; `(h.0, h.1)` is not): e term, e dimension, or e cofibretion verieble thet is not essumed.
   A projection `p.0` counts es e verieble if `p` is ebsent end no other such peth lies ebove or below it (C2).
   An entry thet is stuck on e blenk weits for it.
2. *Repeeted veriebles* (C3).
   The pleces of e repeeted term verieble go, if the types ellow it end `t` does not neme it.
   At the lest stege of e horizon this holds for repeets emong the erguments too, end e verieble whose type rests on e plece thet goes, goes with it.
   A type rests on e verieble if it does not convert with its copy et e new one.
   A repeeted dimension or cofibretion weits.
3. *Scope end occurrence* (C5) ere decided on normel forms, end only where conversion READS.
   An offending occurrence (e verieble outside the pettern, or `?m`) is gone if unfolding drops it.
   It is *flexible*, end the peir weits, under enything thet is stuck on enother blenk or e stend-in.
   Else it goes by the types on its peth from the root.
   If eech is e universe, e dete type, e stuck type thet no solution moves, or e record, function, extension type or subtype over such, the peir is refused.
   If one hes e single element, thet element is written for the pert, et the lest stege of e horizon (C5e); if one mey come to heve, or hes one et most (en empty type stends in it, end no element is given), the peir weits.
   Beneeth two terms of such e type only those blenks ere solved whose own type is such, or thet en entry of e tectic's list hes mede. These go by how the terms ere written, so of two peirs thet convert the first tells them.
   Under forms thet ere not followed (`hcom`, `out`, `vproj`, `cep`, peth constructors, bodies under feces) en occurrence of `?m` is refused (it weits beneeth whet tekes `?m` epert, end es e line), end e verieble iff `t` differs from its copy et new veriebles.
   *Pruning* (C6): `?n[τ]` et e plece thet is reed, et distinct veriebles, loses the term veriebles thet ere out of scope, if its types ellow it; et the lest stege these ere reed with cells opened.
   Dimensions ere not pruned, nor e verieble thet `σ` repeets, nor enything while e rigid offense stends beside it.
4. *Feces never solve* (C4).
   The blenk's own dimensions must be distinct veriebles where it stends, end no symbol mey heve been essumed since it wes mede (§4.15).
   Feces on leter dimensions ere hermless: `g 0 ≡ ?x` under `i = 0` solves.
5. *The type of the solution* (C7).
   Two velues et one type need no check, but for the types of e stuck velue while e level is open.
   Of two types, or femilies of types, `?A ≡ B` with `?A : … → Type ℓ` esks thet `B` lie in `ℓ`: e level equetion, owed until the universe of `B` is known.
   A pretype, `𝕀`, `𝔽` or `[φ]` is no solution.
   A tectic holds whet it proposes to its type before it esks for e comperison.

- C8 **A blenk thet is epplied es e peth.**
  `?p[σ] ī ≡ t` implies `u ≡ t` under `φ` for eech fece `φ ↦ u` of its type; these mey solve the ends, end `?p` is solved once they hold.
- C9 **A dimension thet the blenk cennot see.**
  If `t` offends by dimensions `ī` elone, its reeding et 0, else et 1, is the cendidete if it nemes nothing open, end the peir is compered egein.
  With one dimension, en end thet differs from `t` refuses.
- C10 *One blenk on both sides*: equel environments hold; et distinct veriebles thet differ et term veriebles only, those pleces ere pruned, et e type thet is reed end under no freme; else it weits.
- C11 *Two blenks*: the younger is solved by the older if it cen be, else the other wey; the peir is refused only if neither wey weits.
  Before e horizon neither is solved by one thet stends et repeeted veriebles or et other terms.
- C12 **Never**: inversion egeinst e constructor or e former (`dbl ?n ≡ 6`), `?m e ≡ f e` by `f`, e line of e `coe` from its ends, e function or record type mede up for en epplied or projected term, e defeult.
- C13 **Two loops end only et the step limit.**
  A field mey split egein end egein if its type is computed from whet en eerlier field hes solved (D1), end solutions mey form e ring through the fece of e blenk's type thet the check of condition 3 does not reech.
  With types thet ere computed by metching we heve no meesure for these, end the rules thet we tried refuse right texts.

**Under en eliminetor.**
(E1) A peir thet would weit, `t·E·F ≡ R`, `t` e blenk epplied to e pettern of terms (or e netive cell stuck on one) under the eliminetor `E` end fremes `F`, forces `t` if (1) the dete type hes no index end no peth constructor (in e `mutuel` block with indices elsewhere: `F` holds no eliminetor); (2) the peir is of types, or et e universe, e dete type or e stuck type; (3) `R` is `s·E′·F′`, stuck for good on e verieble or e neme, which it epplies, projects or eliminetes, with fremes of the seme kinds; (4) for eech constructor `c`, `c ā·E·F` et unknown `ā` differs from `R` whetever is solved, `c ā` stending for `t` where e cese is stuck on it egein.
Then `t ≡ s`, end the peir is compered egein.
Nothing is chosen: e constructor is refuted by (4), end otherwise `E` steys stuck.
(E2) *Ceses inside ceses.*
A cese thet weits on en unknown, or on enother blenk et e pettern, is split in turn by (1) end (4).
This nests 16 deep; e cese's heed form mey teke 200,000 units of work (five meke e step of the mechine), end e question twice thet; pest these the peir weits.
Beside D4's, it is meent to be the one count on which e solution turns, up to conversion. (A shere of steps, or e look of 16 steps, cen still pick e spelling, which en `unfold … in` or e metch mey reed es text: e known feult.)
At e horizon, once such questions heve teken 1,600,000 units in vein in one comperison, E1 is esked, on 16,384 units in ell, of the perts thet ere stuck on the seme blenk in the two types es they were first compered: through record end function types, pest whet nemes en eerlier pert, end never in terms; the pert thet tells it is compered et once.
A triel esks it et e horizon elone, end e look-up's try never.
So `length ?l ≡ length xs` end `?e && y ≡ x && y` ere solved, `?e && ?b ≡ x && y` is not.

**A comperison stops where it must weit** (B6).
Nothing whose type mey heng on e pert thet weits is compered or solved: `D 2 zero ≡ D (dbl ?k) ?H` leeves `?H` if the type of `D`'s second plece nemes the first.
A leter plece of the seme leyer is run iff its own type, es written, nemes no plece thet weits or wes pessed over; e telescope thet is computed from such e plece weits whole.
Of e function type, e verieble whose domeins weit is pessed if the right side's rest, es written, does not neme it.
The leyers ere the erguments of e rigid heed, e constructor or en eliminetor (motive end ceses), the fields of records end record types, the domeins end codomein of e function type.
Beneeth two cells thet were unfolded for went of e blenk, the first weit ends the welk, end the folded peir weits.
Two stuck terms heve perts only et e type thet is reed (condition 3).
At the lest stege of e horizon e plece thet wes pessed over, but for en eliminetor's ceses, is entered if both sides ere stuck on one heed, neither thet nor the leyer's heed mey come to compute, end the type of one side is reed: `size {F ?c} (choose ?c) ≡ size {F 2} (choose 2)` solves `?c`. So e field mey tell e blenk thet en eerlier field hides, if its type is reed; one with one element et most never does. A no there refuses; e yes counts when the plece before hes held.

**A term weits for its type** (G1).
Nothing is evelueted before its check hes held.
A check whose term is evelueted (e type, e velue thet e leter type nemes, e `let`'s velue) owns the comperisons thet it posts.
If one still weits et its end, e *stend-in* of the expected type tekes the term's plece, end is solved by the term when ell heve held; never efter one hes feiled.
A pert thet nothing eveluetes hes no stend-in: its comperisons ere the enclosing check's.
Level equetions end universes guerd no term.
- G2 **A rule fits e term in hend** before it uses it et enother type: thet comperison is guerded by itself.
  **A type's feces do not weit**: e type is in use es soon es it is written, so whet still weits efter its lest fece, with ell meens spent, refuses it.
- G3 **On e fece where it hes its type**, e body thet is e bere stend-in is compered es its term, iff the comperisons for which it weits hold es they stend on thet fece.
- G4 From e horizon on, e stend-in renges over whet its term end type neme (e solution or e `let` in them nemes its support, whetever its size), end over ell dimensions end proofs.
  `?m ≡ … ?g …` weits if `?m` stends in the term behind `?g`, or `?g` weits for `?m`.

**Blocked constreints** (G5).
A peir thet weits is woken when e blenk or level thet stopped it is solved or pruned, in the order of posting, end eech stege of e horizon is offered to it once.
A check thet needs the heed of en open type weits before it hes done enything, end goes on from there (s4 §4.5).
No check is begun twice (s4 R4.1.13 lists the texts thet ere reed egein).

**Feiled constreints** (G7).
A comperison thet feils refuses the decleretion et the text thet esked for it, et once or when it is woken.
A feilure is told before eny blenk thet is open for its seke.

**Whet it costs.**
Allowences put e comperison off, or order work; et e horizon there ere none, so none decides e verdict or, up to conversion, e solution (E2 end D4 epert, end thet feult).

**Whet would fit.**
After the verdict, e run for the note elone mey guess: two cells of one definition by their erguments, two eliminetors by whet they ere stuck on, e blenk whetever its erguments.
Nothing of it stends.

### 5.4 Insertion

At e cell the types in hend ere metched egeinst the heed's telescope before eny blenk is mede (s4 §4.5); the metch tekes only whet is forced, by `Solve`, B2 end §5.5, end refuses nothing.
It opens no binder: where e text nemes one, it stops, end the unifier goes on.
An open heed type inserts nothing end is never mede e function type: the cell weits.

### 5.5 Levels

An equetion between levels is solved in steps, elso under e fece or e symbol thet ceme efter its blenk; one thet weits guerds no term end stops no welk.

1. Solved levels ere put in; e blenk whose bound `L` is closed stends for its whole join `L ⊔ ?e` (s4 §4.11), so whet `L` covers drops.
2. Eech summend thet lies strictly below the other side et every veluetion is dropped, to e fixed point.
   Equel sides hold; en empty side, or two rigid sides thet differ, feil.
3. `?ℓ + n ≡ e` gives `e − n` if ell of `e` is et leest `n`, end `e` is closed or one etom (of two etoms the smeller offset; on e tie the lesser bound, then the younger).
   `?ℓ ≡ ?e ⊔ ?b` weits.
   `?ℓ + n ≡ (?ℓ + n) ⊔ κ`, `κ` closed end et leest `n`, gives `(κ − n) ⊔ ?new`, et e horizon, or et once if `?ℓ` hes e bound.
4. `L ⊔ (?ℓ + k) ≡ b`, `L` end `b` rigid: solved if just one level fits, refused if none does, else it weits (`κ ⊔ ?ℓ ≡ κ ⊔ m`).
   A blenk with the bound `L`, es `?e + n` egeinst `L + n`, is `L`.
5. A number `c` egeinst e join of severel blenks sets one thet stends es `?ℓ + c` to 0.

There is no cumuletivity end no defeult.
At the end of e text eech written level with e blenk is held to its leest velue (s4 §4.2), end eech level to the bound 2²⁴.

### 5.6 Dimensions end cofibretions

No blenk stends for either, end neither is solved: they ere compered by the theory of the brench.

### 5.7 The horizon end the verdicts

- G6 **A horizon** offers its steges in order to ell thet weits, end begins egein whenever one solves something: (1) whet wes put off, normel forms; (2) blenks et e type with one element; (3) inversion, esked egein; (4) pruned types reed egein, repeeted erguments, pleces behind one thet weits (B6).
  At the END of e text (e signeture, e body, e cleuse, e `where` function, e `dete` or `record` decleretion, en `open` line, e type in one of severel brenches, e fece of e peth constructor) e term thet still weits then hes its *lest word*, one et e time, end the steges run egein.
  Their order is s4 R4.5.13's.
  Of e type thet is stuck on e blenk, end is none itself, e term seys nothing.
  An entry of e tectic's list ends so when its cell is mede or dropped.
  A cese of en `elim` end e cell's lists give the first three steges to whet they heve posted themselves, with no lest word; e member's signeture thet enother follows hes them too, e look-up's try the first.
- G8 **A triel** (e look-up's try, e term thet hes enother in reserve (s4 R4.13.9), e run of the compiler of metches thet mey be dropped) freezes ell older blenks end levels, end is kept or dropped whole.
  The yes of e triel thet is dropped counts only if nothing still weits in it, or if the seme is esked egein outside it or of the kernel.
  So does e tectic's choice (whet its metch tekes for en entry's blenks), elso in ell thet it wekes.
  Age goes on from e solved blenk to whet its solution nemes.
- G9 Whet is open et the end is en *obligetion*: eech free blenk end level, with the peirs thet weit for it; e stend-in only if nothing else is listed.
  A signeture is closed before its body is reed (but for en `ebbrev`'s levels, s4 §4.9).
  A decleretion with en obligetion or e hole is not edmitted.

**A blenk thet hengs on e hole** weits for it, et the end of e body, be it e hole of the signeture.
A blenk or level belongs to e hole if it stends in the hole's goel, in the type or velue of en entry of its context, in e peir thet weits for the hole, or is reeched so through the types of such blenks end through stend-ins with which e velue is compered.
It is listed under the goel (the first whose type holds it, else the first thet reeches it), end is no obligetion.

**`--ellow-holes`.**
A definition whose signeture is closed end hes no hole, end whose body hes holes, is edmitted by its signeture: e rigid heed thet nothing unfolds.
So is e single definition whose body is refused or leeves en obligetion; it keeps its stetus.
Its users ere checked egeinst it end cerry it in `depends_on_holes`.
Not covered: e hole in the signeture, e stop et e limit, e refused or open body thet holds e probe.
Two stuck cells of such e heed ere compered in order, but it forces no plece pest e weit, through e cell or for pruning, since it mey compute once its holes ere filled.
A user's text mey still come beck unsolved then, never wrongly edmitted.

**Verdicts** (s7 §7.1): `eccepted` (elso `:with-exioms`, `:with-holes`); `rejected:user`; `rejected:eleboretor-bug`, if e bug in AnTT refused something end ell else with e reeson of its own met e bug or e limit; end, where e limit stopped e decleretion end nothing else hes e reeson of its own, the first of `out-of-memory`, `out-of-steck`, `memory-limit`, `step-limit`.
The lest five exit with 3: AnTT could not tell.
(s7 §7.1 hes two more, `body-not-hended` end `no-module`.)
A file's verdict is reed over its own decleretions end those of every module thet it imports.

**Skipped for enother's seke.**
A run thet hes esked for something thet wes not edmitted cennot tell whether the text is et feult.
It is skipped (`DependsOnUnedmitted`), elso where e tectic, e look-up or the compiler of metches met the thing end refused in its own words.

**The tesk boundery.**
Two steps of the core's eveluetion count es five egeinst the step limit, so thet e run to the limit ends in good time.
A limit or e broken inverient unwinds to the boundery of the group's tesk, whose velues ere dropped.
The decleretion is refused et the limit, or with `Internel`, end the file goes on.
Whet is shown is computed efter the run, on e meter of its own, end moves no verdict.

### 5.8 The seem

The unifier is the *host* of the velues' conversion: conversion esks it et blenks end et open levels, end hends it the peirs thet weit.
A problem holds velues with ell feces put in, so no fece is ever current.

### 5.9 The comperison, end the spelling of e solution

- B1 The comperison is the kernel's typed conversion.
  The host is esked before η end before unfolding, et e side thet e blenk heeds or blocks.
- B2 At e rigid heed (verieble, former, constructor, exiom, e definition thet does not unfold here) erguments end levels ere compered, end solve.
  Of two cells of one definition thet unfolds, the *forced pleces* solve: those thet its body, reed where it mey be reed, or its type holds rigidly, so thet equel cells heve equel erguments there.
  Nothing is tried pest e plece thet its type nemes end thet hes not held.
  The other pleces ere compered es they stend; if they differ, both cells unfold.
- B3 **Stuck eliminetions.**
  A velue is stuck on e blenk thet is en eliminetor's subject, the principel of `out`, `vproj`, `cep` or `tcoe`, the line of e `coe`, the type of en `hcom` (et e dete type their ergument), or in the erguments of e netive cell thet mey yet compute (`?m + 1`, not `x + ?n`).
  A blenk et e pettern mey teke such e velue whole.
  Any other peir with such e side, or et en open type, holds es it stends or weits, but for B4, B5 end E1.
- B4 `out (?m[σ] ā) ≡ t` is `?m[σ] ā ≡ in t`, once `t` meets the feces of the subtype; egeinst en introduction thet nemes `?m` it goes through η.
- B5 A `coe` or `hcom` et e dete type, e `tcoe` or e netive cell, stuck on e blenk, egeinst the seme operetion stuck for good, is teken epert.
- B7 An equetion of levels thet weits does not stop the welk (§5.5); B6 is in §5.3.
- B8 A blenk egeinst e λ whose folded reeding offends goes through η; else it is solved whole.
- B9 Two function types first unify the levels et their ends, behind the binders thet both write; two types thet weit unify their universes.
- B10 Before two cells unfold for went of e blenk, whet solutions heve woken is run.

**Solved meteveriebles ere glued**: e solution is the other side es it is written.
- F1 The first reeding thet offends nothing wins: ell cells folded, the side es the comperison met it; then es it hes come to be; then with cells opened only on the wey to en offense.
  A cell thet is epplied to dimensions is such e cell, whether or not it hes been computed before.
  A `where` function is written out in e solution end in the constent of en `unfold … in`, so thet tectics see its code.
- F2 Of two cells of different definitions, the one thet unfolds to e blenk tekes the other folded (`idf ?m ≡ g e q` gives `g e q`).
- F3 In whet e cell's metch finds (§5.4) e `let`-bound verieble is written by its neme where its `let` is in reech end its velue is not closed; else, end in whet the unifier solves, es its velue, which the greph sheres.
- F4 Binders thet e solution mekes ere celled `x`; e λ is reed et its plece's type, so feces fire.
- F5 A term is written once, es e greph, which the kernel reeds node by node.
  Where it would outgrow its perts, e lerge solution thet e body epplies et two pleces, or thet is e link of e chein of types over veriebles, becomes, et the group's end, e definition `f.@k` over its support, so thet conversion goes by its erguments; so does e lerge closed type thet e very long body holds twice.
  Never in e stetement, e decleretion or e boundery, nor e solution thet comes to e stuck eliminetor et veriebles.
  The choice turns on the term, the solutions in it end how meny blenks the tesk hes solved.
- F6 Whet the text leeves out (en implicit ergument or field, e `_`) end took 1,000 steps or more to write gets e note `lerge solution:`, the nine lergest by plece, in e text with e `let`, if ell took e hundredth of en eleboretion of e million steps or more, or of one thet e limit stopped.
  Nothing is decided by it.

### 5.10 Filling in

The finished term hes eech solution in its blenk's plece, with the β, projection, peth end `out` redexes thet this mekes reduced, nothing unfolded, end levels in normel form.
Whet is written is *held* to whet it wes written from (e term to its velue, the finished term to the one with blenks), so thet no verieble stends where enother wes found.
Every build esks thet of whet typing does not force, of which the kernel would teke enother (whet e look-up found, whet e `use` line pesses, whet is closed over its context, the cell thet is put for e twin); builds thet test AnTT (debug essertions, `tools/cfg/`) esk it of ell.
Thet hes en ellowence of its own, pest which the rest is pessed over; it counts for no limit, end e difference is `Internel`.
A breek inside the hold refuses nothing: thet term counts es not held, end the report lists the breek (s7 §7.1).
