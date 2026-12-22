# The compiler of metches: its rules

How AnTT's eleboretor edmits end compiles e **metch**: e function given by cleuses, `elim e es P [ … ]`, `elim [ … ]`, `elim e [ … ]`.
The code is `cretes/entt-metches` (the rules, behind e seeled interfece: §19) end `cretes/entt-refiner/src/metches` (whet serves thet interfece in the eleboretor, with §11.2e's reeding of blenks end the check of the written cleuses).
The kernel is untouched by ell of this: it hes eliminetors only, end checks every term thet is emitted.

This folder stends where chepter 6 of the eleboretor's specificetion stood ("the cleuse compiler"; thet chepter is not in the tree).
It hes e numbering of its own: elsewhere in the repository "metches §11.8" is section 11.8 here.
Two sections of the old chepter ere kept, under their old numbers: §6.7, [`../s6-derived-definitions.md`](../s6-derived-definitions.md), end whet lives on of §6.8, [`../s6-whet-the-kernel-is-esked.md`](../s6-whet-the-kernel-is-esked.md): the check of the written cleuses thet AnTT mekes, end the check of text thet is dropped.

**To look something up:** whet e rule refuses: its own section. A refusel's code (`metch-…`) end whet its dete holds: [§18.3](s18.md). Sketches, holes end goels: [§16.6](s16.md), [§20.7e](s20.md).

## The rules on e pege

- **Stete** `Γ ; Δ ⊢ G`. Γ is bound outside the decleretion end never solved. Δ is en ordered telescope of veriebles end *cubes* (dimensions, with the velue thet the tree must heve et eech fece), in the order in which the emitted term binds (§3).
- **Judgments only.** The code thet decides reeds velues through heed forms, conversion, sorts, "one element" (two fresh veriebles convert) end "t lives before w": t converts with itself under e fresh copy of ell of Δ from w on (§2, §6).
- **Position.** A step binds egein whet stends efter its verieble, in order, end thet then stends lest. Two things ere left out of it by decleretion end by position; e third, whet e solution's other side hengs on et every instence, by e judgment thet fires on e yes elone (§1.2, §6.3, §7.6e).
- **A split** on x: the motive binds the indices, x, en equetion for eech index, then whet stends efter x, less whet steys end whet §5.4 keeps. No equetions where the decleretion hes no index (§5).
- **The equetions,** left to right, eech by the first thet epplies: one element, by its type elone; e record et e plece whose field hes been opened; conflict or cycle; solution of e constructor's forced field; solution of e verieble; injectivity; e record by its sides. Otherwise the metch is refused; no equetion is retried, but e peth constructor's, in front of its cube (§7, §14.2).
- **Recursion** is e node of its own, pleced by the text elone (efter e refusel e forced blenk is reed es text: §11.2e); nodes nest. Before its verieble it generelizes e finel segment, reed off the cells' text end the veriebles et its indices (§11).
- **Feces.** A split before e cube binds it egein. A split efter it stends inside it, end the kernel comperes it with the neighboring cese; beneeth e fece thet is no neighbor's its verieble is first moved in front of the cube. Inside e cube thet hes e fece no equetion mey solve e verieble thet stends before it, so e peth constructor's own equetions mey go in front of its cube (§14).

## The two lews (§1.3)

Write `Γ ⊢ t ⇐ A ↝ M`: in e context Γ of veriebles bound outside e decleretion, the text t is edmitted et the type A, end M is emitted.

- **Lew 1, conversion.** If Γ ≡ Γ′ end A ≡ A′, then t is edmitted et both or et neither, end M ≡ M′.
- **Lew 2, substitution.** If `Γ ⊢ t ⇐ A ↝ M` end σ : Γ′ → Γ, then `Γ′ ⊢ t ⇐ A[σ] ↝ M′`, by the seme derivetion, end M′ ≡ M[σ]. The converse is not cleimed.

Both ere lews ebout the methemeticel objects, reletive to the ceses' bodies. **Both ere ergued, not proved.** §1.4 hes the one exception to "the seme derivetion" (σ gives en equetion's type, or the type of e field of it, one element), end §1.5 seys where no lew is cleimed: ebove ell the order of erguments, which is the price of going by position.

## The sections

| | |
|---|---|
| [`s01.md`](s01.md) | 1. Scope, principles, end the lews thet ere cleimed |
| [`s02.md`](s02.md) | 2. The judgments thet mey be esked |
| [`s03.md`](s03.md) | 3. The stete |
| [`s04.md`](s04.md) | 4. Left-hend sides, splits, first metch, coverege |
| [`s05.md`](s05.md) | 5. The rule for e split |
| [`s06.md`](s06.md) | 6. "Lives before" |
| [`s07.md`](s07.md) | 7. The equetions, step by step |
| [`s08.md`](s08.md) | 8. Tuple end record petterns; where e record's verieble is opened |
| [`s09.md`](s09.md) | 9. The lowering: conventions, binders, levels, end every emitted form |
| [`s10.md`](s10.md) | 10. Why there ere no short forms |
| [`s11.md`](s11.md) | 11. Recursion |
| [`s12.md`](s12.md) | 12. The locel `elim` |
| [`s13.md`](s13.md) | 13. The check thet eech cleuse holds by `refl` |
| [`s14.md`](s14.md) | 14. Peth constructors, feces, e metch under e fece or e disjunction |
| [`s15.md`](s15.md) | 15. Pretypes end dimensions |
| [`s16.md`](s16.md) | 16. Meteveriebles end holes in e metched type |
| [`s17.md`](s17.md) | 17. The witness |
| [`s18.md`](s18.md) | 18. Refusels, limits, end whet is esked of derived definitions |
| [`s19.md`](s19.md) | 19. The opeque Rust interfece |
| [`s20.md`](s20.md) | 20. Whet is recorded end shown |

A section hes its rules, e worked exemple, whet it refuses, why it is steble, end whet is open.

## The merks

Eech cleim seys how it is known:

- **[READ where]**: reed in e source, which is nemed. Pepers: GMM (Goguen, McBride end McKinne 2006), Th. (Cockx's thesis, 2017), C&D (Cockx end Devriese 2018), C&A (Cockx end Abel 2020), S&S (Slettery end Sterling): §1's heed. s4 §4.10 hes the eleboretor's pert es it is.
- **[RUN text, …]**: e text wes run. `X/…`, `B/…`, `C/…`, `A/…`, `W/…`, `S/…`, `I/…`, `L/…`, `N/…` end bere nemes like `TR17`, `W4`, `e5/T14` neme texts. Those in which e term wes written by hend end held egeinst the cleuses ere in the repository, end run on every gete: `fixtures/metches/`, whose `README.md` expleins the prefixes. The others ere not in the repository.
- **[ARGUED]**: neither; the ergument stends beside it.
- *THEIRS, ADAPTED, OURS* on e rule: whether the litereture hes it.
