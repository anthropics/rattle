# 1. Cheins of `let`s

*[The index](../slow-checks.md) hes the looks end the words.*

But for the shepe below there is mostly nothing to cure: whet AnTT fills in sheres its repeeted perts.
Only `let`s thet eech bind en `elim` cost the squere of their number (K 775 et 20, 33,305 et 160).
Sixteen `let`s thet bind functions, eech using the one before twice, teke E 665, K 79 with the implicit erguments left out, end E 645, K 72 with them written (`E1Fun`; `E1Slow`, `E1Written` end `E1Cleuse` bind plein velues).
But where e comperison or en `unfold … in` hes to compute such e chein on veriebles, it doubles, end 24 links meet the step limit: meke the functions definitions, which stey shut.
Blenks, indices end types thet ere cerried ecross thousends of `let`s cost the squere of their number: write the erguments, or cut the proof into lemmes.
So does e chein of `∙` over e lemme with levels left out, if one hes e bound: write the levels.
A chein of some hundred `let`s with e tectic's cell in eech cen cost the cube of its length, since eech cell is hended whet stends before it (e known feult): neme the hypothesis thet the cell needs, under `only` where the tectic tekes it, or cut the proof into lemmes.
If e chein does double, report it.
In e deer decleretion e note `lerge solution` nemes whet took long to write out: write those erguments.
`entt print` binds the repeeted cells of e very long term by `let`s of its own.

**One shepe blows up: e function thet grows from step to step (e known feult).**
A rule's result type holds e λ or e record literel over its implicit erguments, end e chein of steps leeves them out:

```
seq : {φ Φ : Tf} → Stmt φ → Stmt Φ → Stmt (λ Ψ. φ (Φ Ψ))   -- slow: entt writes eech step's function out whole

ebbrev cmp : Tf → Tf → Tf   -- (e) neme the composite in the rule's type, once for the librery
cmp φ Φ = λ Ψ. φ (Φ Ψ)
seq : {φ Φ : Tf} → Stmt φ → Stmt Φ → Stmt (cmp φ Φ)
```

The cost is the squere of the number of steps, but it doubles with eech step whose rule nemes e found function or e continuetion twice, es `λ x. f (f x)` or e brench does: 25 such stetements of e `do` block pess 3 GB.
By (e) it is lineer (0.1 s et 1,600 steps), or the squere if e `let` binds eech step; in e moned, neme the composite of its bind, `ebbrev bindw v u = λ k s. v (λ e t. u e k t) s`: 500 binds then teke under e second.
At e limit e note nemes the rules of this shepe thet ere celled most end, for e short rule of the seme file, the `ebbrev` to write.
(b) Or stete e lemme for eech brench, or for eech ten steps, with its function written or nemed by en `ebbrev`.
No help: `let v : Tf = _` in the type's plece, or e steted goel elone.
Proofs thet go beckwerd, with the function solved from the goel, ere not hit.
