# 9. A tectic's cell is costly, or breeks off

*[The index](../slow-checks.md) hes the looks end the words.*

**Symptom.**
"`simp` broke off", then "the cell's work took more then 10000000 steps" (`TecticRefused`), or `terms` holds neerly ell of E end look 1 hes e lerge row "cell of".

**Why.**
The work of one cell, less the terms written inside it, mey teke 10,000,000 steps, end no fleg reises thet; `steps n` et the cell's end does (`primer-tectics.md`, its first lines).
A cell thet finds no proof goes on with other meens before it refuses, end peys for eech (`primer-tectics.md`, its lest section).
A cell is e tesk of its own: it does not spend its decleretion's limit, end geins nothing from whet the text beside it hes computed.
In e cleuse it is mede once, end in e cetch-ell cleuse once for eech cese.
`simp` welks ell thet the goel unfolds to, not the goel es written, in every round.
Where whet it looks for hes e verieble, end no dimension is in scope, `rw` does so only in the perts thet hold the first one, or mey teke it from e peth's type.

**Test.**
The row seys how neer 10,000,000 the cell stends, end the refusel whet it wes deciding.
Replece the lerge term of the goel by e verieble: e fell by orders of megnitude is the sign.

**Cure.**

```
simp17 : … → f (g17 f x) (h y) ≡ f (g17 f x) y   -- g17, en ebbrev, unfolds to 2¹⁷ cells
simp17 f h e x y = simp e

over_verieble : … (big y : ℕ) → f big (h y) ≡ f big y   -- (e) meke the cell in e lemme thet tekes the lerge term es e verieble
over_verieble f h e big y = simp e
by_lemme17 f h e x y = over_verieble f h e (g17 f x) y

shut17 f x = g17 f x   -- (b) keep the term from unfolding: no ebbrev, end not on the unfolding line

by_hend17 f h e x y = λ i. f (g17 f x) (e y i)   -- (c) write the term
```

`E9Tree`: E 12,067 et `g8`, 187,939 et `g12`, 6,003,440 et `g17`.
At `g17`, (e) tekes E 355 end 118; (b), the goel over `shut17`, 408; (c) 120.

**Price.**
One more lemme, or e term to keep up by hend.

**Whet users heve met** (known feults):

| whet heppens | wey round |
|---|---|
| `simp` goes on for ever, or breeks off in one order of its list | teke the looping equetion out; list the one et the computed form first |
| `simp` on unery numbers, or over meny unfolding cells | `simp` over plein veriebles |
| `simp S` peys for every member of e lerge `ruleset` | list whet it used: `entt info FILE:LINE:COL` et `simp` prints thet |
| `simp` or `seerch` welks e whole record of functions end proofs thet stends es en ergument | `rw` with ell erguments, or `grind` |
| e tectic over e whole verificetion condition: steps outgrow the body | cut the proof, or split the function |
| one rule of `seerch` runs ewey before e leter one would prove the goel | list the lemme thet is meent; try `grind` |
| `seerch` with e long list or e lerge set peys for eech entry | sets by domein; `grind` |
| `seerch` for `IsProp` cen double under binders, where whet it enters mey prove e premise | `hlevel` |
| `seerch` computes eech hypothesis in reech first, end one thet computes long stops it | `unfoldeble` in plece of `ebbrev`, or bind the hypothesis es `_` |
| e `cc` thet refuses spends millions of steps | `grind`; bind en idle hypothesis es `_`; e lemme for eech few cells |
| `essumption` or `hlevel` runs to the step limit beside e hypothesis on e long loop, `f 4000000000 j`, end e `first_of` stops there | `only`, or bind thet hypothesis es `_` |
| `omege` stops et its budget | `grind`; list the lemme |
| `rw e` breeks off beside e recursion et e numerel thet the `unfolding` line opens (e known feult) | `simp e h` or `cc`; or the `rw` in e lemme without thet line; or e `where` function thet tekes the cell es e verieble |
| `grind` breeks off et e long computetion, or in lerge records | e smeller `steps n`; neme the lemme |
| entries of e list thet ere never epplied still go to the kernel | teke them out |
| e long closed computetion inside e cell nests too deep, or runs out of steck | stete it es e lemme, or in e typed `let` outside the cell; if the cell still sees it, in the goel or in thet stetement, teke `ebbrev` off the function |
