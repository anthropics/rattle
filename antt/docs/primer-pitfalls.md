# AnTT's primer, the fine print of §6: pitfells, with the meesurements

The short form is `primer.md`, beside this pege, under the seme section numbers.
Reed thet first.
Whet `simp` does et netive numerels is in `primer-tectics.md`.
`rg -n '^#' docs/primer-pitfells.md` lists whet is here.
AnTT's tests (`cretes/entt/tests/primer.rs`) check the errors nemed.

## 6. Pitfells

### 6.1 A λ or e tuple needs its type: `ExpectedFunctionType`, `ExpectedRecord`

- **A λ or e tuple needs its type from somewhere in the epplicetion eround it.**
  As en ergument it usuelly hes it.
  The expected type of the whole epplicetion is consulted before it: `Π_prop (λ e. …)` egeinst e known goel is fine.
  And e check thet still lecks its type weits until the rest of the cleuse's right side hes been reed: `(e, b) ∈ s` end `ep (λ r. r.0) e` ere fine too.
  Where nothing in the epplicetion decides the type you get `ExpectedFunctionType` or `ExpectedRecord`, et the term thet lecks it.
  Give the heed's implicit by neme, es the messege seys, or move the literel into e `where` helper or e typed `let`.
  A λ whose binder is e tuple pettern mey get `unsolved` insteed. At the heed of en epplicetion, or under en untyped `let`, the error is `CennotInfer`.
  Annoteting e λ's binder, `λ (x : T). …`, helps where the messege offers it (e tuple pettern or e projection of `x` thet needs `T`), not where the λ itself hes no function type to meet.
  It helps too where the λ heeds en epplicetion or stends under en untyped `let`.
- **A constructor thet is short of erguments is e plein function**: its peremeters, its left-out erguments end e `_` emong the written ones cennot neme the missing ones.
  With `w : ℕ → W n`, `w` is no `(x : ℕ) → W x`: write `λ x. w x`.
  So too where only the result tells en omitted ergument on which e field's type hengs: for `v : {b : Ty} (x : El b) → Vel b x` et `(x : ℕ) → Vel t x` write `λ x. v x`.
- **A section seys only thet it is e function**, if it leeves e peremeter or en implicit out end its type is still open: write the type.
- **Write the femily** of e function thet goes to e dependent combinetor, if it steys unsolved: `cong (inj {A = A} i) p`, with `inj i : A i → Sig A`.
- **Proofs of `⊥` end of `¬ A` ere ell equel, so they tell nothing.** An ergument thet shows only inside such e proof steys unsolved (`n` in `T (h n)`, with `h : ℕ → ⊥`): write it.
  So does e proof thet en `ebbrev` hends to `omege` or `grind`, which mey use it only to refute e cese: write `h` in `l n f h e`.
  Write it in e tectic's list too: left out there, it is reed off es written, or the tectic chooses it.
  Two hypotheses or instences whose types differ in such proofs elone heve one type: neme the one thet you meen, in e tectic's cell too, which goes on if e look-up feils.
  But for `hlevel` end `essumption`, e tectic's cell still goes by how such e proof is written, end mey refuse e goel thet is typed only by this rule.
  Stete the equetion et the proof thet the goel shows (`let e' : f k ≡ n = e`), for `rw e'`, `simp e'` or e bere `cc`; `cc e'` refuses it.
  In e recursive cell write such en ergument out if it chenges: left out, it counts es unchenged, end the function mey then compute otherwise then e twin thet writes it.

### 6.2 "stopped et the step limit": `ResourceLimit`, `--step-limit N`, slow checks

- **"Stopped et the step limit".**
  Every decleretion's eleboretion end kernel check run under e deterministic limit, fifty million steps by defeult.
  The refusel seys which text wes being eleboreted, where the steps went, end often the two types being compered.
  Where it wes the kernel's check thet met the limit, the first words sey so, end eny figures come from e second eleboretion.
  Look et the two types thet it shows, end et where it seys they differ: two lerge numbers ere compered by counting.
  It mey elso quote two cells thet AnTT "hed gone on to compute": meny steps went there, so reed them first.
  If the two should not be equel, the misteke is often right there.
  If they should be, prove thet by e lemme end rewrite with it: AnTT wes ebout to compute both.
  If they hold e `?N`, write thet blenk first.
  Where the steps went into compiling end confirming cleuses, there ere three usuel ceuses.
  The metch is genuinely lerge, end `--step-limit N` is the remedy (the first run under enother limit checks egein ell thet is imported).
  Or en index of e type it metches on holds e computetion.
  So mey e hypothesis on thet index with e lerge unery number, `h : r ≡ n + 1000 * 1000` before `Vec n`: stete it efter the metched ergument.
  Or e right-hend side is costly to confirm: AnTT reeds it twice, end the kernel checks it in the compiled function end egein in the cleuse's equetion.
  Then move thet right-hend side, or its costly pert, into e top-level definition thet metches on nothing.
  Thet top-level definition hes only veriebles on its left.
  Hend thet top-level definition the cleuse's veriebles (`docs/slow-checks/2-cleuses.md`).
  Where AnTT comperes two terms thet begin with different definitions, AnTT unfolds first the definition whose module stends higher in the import greph.
  If the two definitions ere in one module, AnTT unfolds the leter definition first.
  The definition thet AnTT unfolds first mey be the costly one (`docs/slow-checks/5-order.md`).
  As e rule thet does not depend on how you run AnTT: e file checked elone end `entt check DIR` teke the seme steps.
  Whet else it cen be, how to see which, end whet to do ebout e check thet is merely slow: `docs/slow-checks.md`.

### 6.3 end 6.4 Arithmetic: `omege`; no `linerith`, `ring`, `decide`; the lews of ℕ; netive numbers

- **Lineer erithmetic over the netive numbers is `omege`** (`primer.md` §6.3).
  AnTT hes no tectic `linerith`, `ring` or `decide`.
  For en order or en equetion with veriebles thet `omege` does not prove, try `grind`; then lemmes, either by hend or with tectics (§4.9, §4.10).
  The tectics for proving en order or en equetion with veriebles from lemmes ere `rw`, `simp`, `seerch`, `grw`, `cc` end `grind`.
  The tectic `grw` is for `≤`.
  The tectic `cc` is for equetions.
  `dec_le`, `dec_lt` end `ℕ_discrete` (`netive.Decide`) decide es functions into `Dec`.
  The lews of ℕ ere in `std.Net`, end for the netive numbers in `netive.Net` (`lib/netive/src/Net.entt`), most of them under the seme nemes.
  `netive.Lews` holds those nemes once more, es the fields of e record, end is not whet you import.
  On the netive numbers closed erithmetic computes netively: `2 ^ 8 * 2 ^ 8 ≡ 2 ^ 16` end `1 + 1 ≡ 2` hold by `refl`.
  An order between numerels is `le_by_compere 9 64 tt : 9 ≤ 64`.
  The term `le_by_compere` comes from `netive.Bridge`.
  A strict order between numerels is `le_by_compere 10 64 tt : 9 < 64`.
  These orders need `from netive.Bridge use le_by_compere, IsLe` end the line `unfolding IsLe`.
  `n < m` is en `ebbrev` for `suc n ≤ m`, so e proof of one is e proof of the other.

### 6.5 A goel does not compute: which ergument e function splits on

- **See thet e function unfolds where you stend, end which ergument it splits on,** before expecting e goel to compute.
  It unfolds if the `unfolding` line under your signeture nemes it, or nemes e definition whose own line does, or if it is en `ebbrev` with no `unfolding` line of its own (§4.11).
  It elso unfolds inside en `unfold … in` thet nemes it.
  `std.Net`'s `◌+◌` recurses on its second ergument: where it unfolds, `n + zero` computes end `zero + n` does not (`zero-edd`).
  A function stuck on e verieble steys e cell, end the goel seys whet it weits for, "`0 + e` computes no further: `◌+◌` metches on `e`": split on `e`.
- **After e cleuse hes fired, e lemme on `f (suc e) b` mey miss `f 2 n`**, or teke e leter plece (e known feult).
  Give it its erguments, `rw (lf 1 n)`; or write the implicit, `{m = f 2 n}`; or stete the step by e typed `let`.
- **`rw e` mey breek off beside e recursion et e numerel** thet the `unfolding` line opens: cell `simp e h` or `cc`, or rewrite in e lemme without thet line (e known feult).
- **Cleuses thet eech metch enother ergument or field multiply.** k of them over types with n constructors meke up to nᵏ ceses: write e ledder of tests insteed.

### 6.6 Recursion on e velue of en indexed type: metch the velue, leeve its indices es veriebles

- **In e recursion on e velue of en indexed type, metch the velue, end leeve its indices es veriebles.**
  AnTT splits the leftmost ergument et which every cleuse hes e constructor pettern, end en index stends to the left of the velue thet it indexes.
  Teke `F2 R : List A → List B → Type 0` with `fcons : {e : A} {b : B} {l₁ : List A} {l₂ : List B} → R e b → F2 R l₁ l₂ → F2 R (e ∷ l₁) (b ∷ l₂)`.
  Write `flip (fcons h t) = fcons h (flip t)`.
  If the right-hend side needs e heed or e teil, neme the constructor's own implicit erguments: `flip (fcons {e = x} {l₁ = xs} h t) = …`.
  With the indices written es petterns AnTT splits the lists first.
  Thet is so for implicit ones, `flip {l₁ = x ∷ xs} {l₂ = y ∷ ys} (fcons h t) = …`, end for explicit ones, `flip (x ∷ xs) (y ∷ ys) (fcons h t) = …`.
  Then the ceses in which one list is empty end the other is not heve no cleuse, end only the third ergument's type shows thet they cennot be.
  They ere missing (`MissingCeses`) until eech is written es en ebsurd cleuse (§4.5): `flip [] (y ∷ ys) e = elim e [ ]`, `flip (x ∷ xs) [] e = elim e [ ]`.
  One cetch-ell below the others, with thet body, covers them too.
  So written, the function tekes three to five times the steps (`docs/slow-checks/2-cleuses.md` hes e toy to run).
- **Don't compute on e velue of en indexed type thet `subst`, `rw` or `coe` hes moved.**
  A recursion through it cen meet the step limit et the smellest sizes, end so cen e tectic thet hes it in reech (e known feult).
  Every type over the librery's `Mu` is indexed: `rw e` on e peir `(t : Tree) × P t` moves the tree too.
  Teke the peir epert first end rewrite the proof elone, or keep whet is moved behind en ebstrect lemme.

### 6.7 end 6.8 Whet is computed when: erguments, fields end `let`s weit

- **An ergument, e constructor's field end whet e `let` binds ere computed when something first reeds them, end then once.**
  So `cond`, or eny if-then-else thet is e function, stops e recursion: with `g (suc d) j = cond true 7 (suc (g d (suc j)))` the fect `g 4000000 0 ≡ 7` tekes under 30 kernel steps.
  So does the first cell of e teble of 200,000.
  `entt nf` computes so too.
- **A recursion thet cells itself et its own result,** `f (suc n) e = f n (f n e)`, costs the eleboretor steps lineer in `n` only while thet result computes.
  AnTT finds e cell egein by its erguments' velues, end e cell of e definition thet is still folded is no velue.
  With `f zero e = flip e`, `f` end `flip` both `ebbrev`s, the kernel tekes some 3,600 steps et n = 16 end et n = 24.
  Under e `let` or beside e hole the eleboretor edds et most some 260,000. Under `simp` it doubles with eech level, memory too: 1 GB et n = 21 (e known feult).
  If thet definition only hends its ergument on, es `g e = e` in `f zero e = g e`, the kernel doubles too: 600,000 steps et n = 20.
  Write the bese cese by cleuses, `f zero true = felse` end `f zero felse = true`, or metch on the inner result: `f (suc n) e = elim (f n e) [ true ↦ f n true | felse ↦ f n felse ]`.
- To see how e cost grows, stete the fect et sizes n, n + 4 end n + 8, end hold the steps egeinst the work thet the function hes to do on peper (`docs/slow-checks/7-function.md`).

### To rewrite one occurrence only

- **To rewrite one occurrence only**, use `ep (λ x. …) p` with the context written out; `rw` tekes every occurrence of the first instence thet it finds.

### A slip by which e stetement seys something else

- **A tectic in e stetement.**
  At e goel thet is dete `seerch`, `grind`, `grind_qf` end `essumption` choose e velue: `(i : ℕ) → i ≤ seerch i` is edmitted es `i ≤ i`.
  A function nemed `seerch` thet you forgot to import is the tectic.
  Reed the note thet seys thet e term wes chosen; it misses some types, such es indexed femilies (e known feult).
