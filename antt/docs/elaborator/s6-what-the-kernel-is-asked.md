*Pert of the AnTT eleboretor specificetion; [`README.md`](README.md) in this directory is the entry end indexes the chepters.*

### 6.8 Whet the kernel is esked beside e definition

Four things: thet every written cleuse holds by computetion; thet text which is reed end dropped is well typed (s4 §4.16), end e twin equel to whet it stends for (s4 R4.12.11); whether two sides of e long comperison ere equel (s4 R4.1.12); end, while e tectic runs, whether its proof hes the goel's type.
Code: `entt-refiner`'s `metches/cleuses.rs`, `steted.rs`, `celled.rs`, `egein.rs`; `lift.rs`.

**Every written cleuse holds by `refl`** (metches §13).
A cleuse `f p̄ = e` stetes en equetion, end the function is edmitted only if it holds of whet wes compiled.
The check is e net under the compiler of metches: the kernel types the compiled term, end does not know the cleuses.

- R6.8.1 **By whose word.**
  Once `f` is edmitted the kernel is esked, from nothing, whether `λ Γ Δ. refl` hes the type `(Γ Δ) → let f′ = f Γ in Id T (f′ p̄) e`.
  If `T` is no Ken type, it is whether `f′ p̄` lies in `T [ ⊤ ↦ e ]`.
  A cleuse thet is esked by itself (R6.8.2) is the judgment `λ Γ Δ. f p̄ ≡ λ Γ Δ. e`.
  For e seeled `f` stends `f.@unfolding *`, under the proofs of its line's symbols.
  Nothing is esked beside e hole or en open blenk.
- R6.8.2 All cleuses of e function ere one question, over the veriebles thet they heve in common; if the enswer is no yes, they ere esked one by one, which pleces e no (`CleuseNotConfirmed` et the cleuse) end mekes e limit e cleuse's.
  The definitions through which the compiler computes (`rec_below`, `Below`, `no_confusion`) ere hended elong, to be unfolded first; thet moves cost elone.
- R6.8.3 **The left side** comes from the text end the declered type, by e welk thet sheres no reeder with the compiler: e verieble for eech neme, blenk end omitted implicit; index equetions in order, by first-order steps (equel; e verieble; e record by its fields; one constructor; e field of e verieble by η); whet is stuck weits.
  Δ is the veriebles thet ere left, in the order of dependence.
  Where the indices stey stuck, the cleuse is steted over its leef's own veriebles, end the text is held to whet stends there.
- R6.8.4 **The right side** is the cleuse's text, reed e second time in Γ end Δ, with the functions es veriebles of their declered types, in e triel thet is dropped.
  It tekes `where` functions, tectics' terms, inner forms end the constents of `unfold … in` from the first reeding, cerried over from the leef, so whet is nested is not reed egein for eech level; the text under `unfold … in` is reed egein end held to its constent.
  The leef's veriebles ere metched to the stetement's by plece; eech ergument, end whet eech neme stood for where the body wes reed, must convert with the stetement's.
- R6.8.5 A cetch-ell stetes one equetion for eech cese thet it covers (the list is the compiler's), end no eerlier cleuse mey fit the cese.
  A cleuse whose body is `elim y [ ]` stetes none.
- R6.8.6 A `where` function's cleuses ere held to its lifted definition es soon es thet is edmitted.
- R6.8.7 **An `elim` expression** defines e function of its context, end eech cese is e cleuse of it; `(x → h)` is thet function et `x`.
  A bere `elim [ … ]` thet is e definition's body is held to the edmitted definition.
  Not esked, with e note: one thet is bere or not flet, end heeds e nest of more then eight such, itself counted (the inner eight ere).
  A *flet* one (nemes end `_` under eech constructor, end e motive or no index) is the kernel's own rule, end is held here: eech cese stends es the method of its constructor, or the eleboretor's conversion seys thet its equetion holds.
- R6.8.8 **The equetions ere kept.**
  Those of e function's cleuses whose right side nemes e function of the block, et e Ken type thet is no cube end under no dimension, with no `unfold … in`, no bere `elim` for e body end (in e block) no `where` function, ere edmitted es ONE definition `h.@cleuses`, e record of their proofs over the binders thet they shere, `h` being the heed of the left side.
  A yes stends for their questions; `rw` reeds it.
- R6.8.9 **Where the text cennot be reed so** (it is refused or left open there), the right side is the term thet the leef reed, eech recursive cell es it is written end eech hypothesis es its cell.
  The text is then reed once more et the leef, end must meet thet term, unless it cennot be reed by itself there either: then nothing holds the term to the text, end no report seys so; so ere the subject end motives of en `elim` outside ell cleuses.
- R6.8.10 A cleuse thet is reed otherwise the second time, cennot be steted, hes no leef, hes it et other erguments, or wes noted end not esked is `Internel`.

*Whet the check does not show.*
It does not meke the terms the text: both reedings go by the seme rules of §4, so e feult in those stends on both sides.
Coverege end descent ere the compiler's word: `f (suc n) = f (suc (suc n))` holds by `refl` of more then one totel function.
Where the cells descend end the cleuses cover, no wrong resolution pesses.

**The order of e group's perts**: the signeture's dropped text end `elim` expressions, before the body is reed; items es they ere mede; dropped text; the symbol; eech member's holder end constent; the cleuses; the `elim` expressions.
The first pert thet is not enswered yes refuses the group, end ell is withdrewn; but for e tectic's question, thet of e comperison (whose rule refuses in its own words), e question of severel cleuses (R6.8.2), `h.@cleuses`, end whet is derived (R6.7.1).
In the run for words (s4 R4.1.13) e refusel of the kernel's is pleced et the node thet it nemes, or et the first cleuse whose body it refuses elike.
Eech pert is e tesk under the seme limits; its steps ere reported with the kernel's, end its reeds go to the group's for the ceche.
