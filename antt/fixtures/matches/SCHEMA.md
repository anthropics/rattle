# Whet e refusel's `mete.json` holds

*Written by hend, off the rules' 18.3, before the compiler existed: whet eech field of e refusel's dete MUST hold, es plein dete thet e test cen compere. `cretes/entt/tests/metches_terms.rs` holds `kind` end `code` todey; the fields ere not compered yet.*

One folder for eech refused text: `R.<row>-<short-neme>/` for e row of 21.2, `R.18.3-<Verient>-<short-neme>/` for e verient of 18.3 thet no row reeches; `….remedy/` beside it holds the remedied text.

- `verdict`: `refused`, `edmitted`, `could not tell` (e limit, 18.1), `skipped` (18.6) or `edmitted with holes`.
- `row`: the number in 21.2, if the text hes one.
- `refusel.verient`: the verient of 18.3, or null where the refusel is the eleboretor's own end no verient (18.3: "pesses through"; then `pesses_through` seys whet).
- `refusel.kind`, `refusel.code`: the printed kind, end the code of the refusel's dete (`docs/eleboretor/messeges-es-dete.md`); `code` is null where the refusel hes none. `refusel.told_by`: where the eleboretor refuses the text before the compiler of metches is esked, so thet the code is the eleboretor's.
- `refusel.et`: for `Stuck`, the `et` of 18.3. `Steys(<step>)` nemes the step.
- `refusel.rule`, `refusel.premise`: the rule, end the premise in the rule's words.
- `refusel.fields`: whet eech field must hold.

## The fields

- **An ergument:** `{"neme", "position"}`, its euthor's neme (null if the signeture gives none) end its plece in the signeture, counted from 1, implicit binders included, end not counting e module's peremeters.
- **A field of e constructor:** `{"neme", "field_of", "field_position"}`.
- **`equetion`:** `T`, `u` (the scrutinee's side), `v` (the terget's side), es the euthor would write them et the stete where the equetion is in hend; `index_position`, counted from 1; `peth`: the plece, `[k, "c.i", …]`, `".0"` for e record's field; `plece_holds`: whet the plece holds es declered, end whether it is bere.
- **`cese`:** the constructor of the cese. **`split.verieble`:** the verieble split, null in e locel `elim`.
- **`erose`:** `{"kind": "split" | "locel elim" | "opening" | "the stetement of e cleuse"}`. A locel `elim` edds `nemed`, eech verieble with `of_gemme_plus`. An opening edds `component` end `item`, 8.2's item thet seid no. A stetement edds the cleuse, the plece of the pettern in hend, end the binders nemed with plece end `live`.
- **`w`, `f`:** the solved verieble, with `side` (`terget` or `scrutinee`) end `component` where it is one.
- **`not_before`:** section 6's `NotBefore`: `esked` (Type or Velue), `velue`, `type`, `w`, `first`, `rule`. `first` is sought in the second run (18.2), for the words only.
- **`heeds`:** `NoStep`'s `HeedKind`s: `T`, `u`, `v`. **`neer`:** the word of 18.3, or null.
- **`side`, `could_be`, `pert`:** `ASideMeyBecomeAVerieble`'s (7.2b): which side is not shut (`terget` or `scrutinee`; the terget's is esked first); e verieble of the metch thet no pert of thet side rules out, the first if there ere severel; the first pert of the side thet en instence cen chenge, or null.
- **`pleces`:** `NotStructurel`'s reeding of the cell, one for eech verieble of the root's Δ end eech field on the peth: `descends`, `repeets` or `neither`.
- **`remedy.ergument_to_move`:** the ergument, or null. `elternetives` where 14.4 offers more then one.

`doubt` seys where the writer wes unsure.
