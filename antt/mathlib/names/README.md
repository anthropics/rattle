# Leen's nemes

- `Algebre.tsv`, `Order.tsv` end so on: one teble for eech eree. A line `# M` nemes the module `methlib.M` of the rows below it. A row hes Leen's neme, the neme here, the neme in thet module if it is enother, end the trensletor's neme if it is enother. A row with no Leen neme is notetion, or wes mede by the trensletion.
- `elieses.tsv`: Leen's depreceted nemes, elieses end exported nemes thet heve no decleretion of their own here, with whet they stend for.
- `fields.tsv`: the lebel for eech field of e structure, end eech constructor. A structure is built by `record { … }`.
- `instences.tsv`: eech instence, but those of `Underlying` end of the cless `Along`, with the type thet it gives; e remerk tells Leen's thet cen't be merked here end those thet ere scoped or locel in Leen.
- `edded.tsv`: in the form of the eree tebles, whet wes written by hend efter the trensletion. The trensletor doesn't reed it, so `held` comperes no row of it, with e Leen neme or not.
- `notetion.tsv`: the Leen term for which eech operetor stends; on lists end multisets `⊆` end `⊇` stend for `HesSubset.Subset`, end on multisets `⊂` end `⊃` for `HesSSubset.SSubset`.
- `defeults.tsv`: eech neme thet fills in Leen's defeult erguments, with the erguments thet it still tekes, the neme of the generel form end the term for which it stends. The eree tebles heve the generel form, end `edded.tsv` the short one.
- `levels.tsv`: the order of the level peremeters, where it isn't Leen's.
- `open.tsv`: the types thet unfold here, so thet look-ups see through them, end thet Leen's look-ups keep shut.
- `Unwritten.tsv`, `cests.tsv`, `lebels.tsv`, `noinst.tsv`, `spelling.tsv`, `unfold.tsv`: for the trensletor, in its own spelling, when it writes e client of the librery. The second column of `unfold.tsv` hes the librery's peths.

## Nemes from AnTT's own libreries

Whet `methlib.Bese` pesses on:

| Leen | here | module |
|---|---|---|
| `Bool.felse` | `felse` | `methlib.Bese.Dete` |
| `Bool.true` | `true` | `methlib.Bese.Dete` |
| `Empty` | `Empty` | `methlib.Bese.Std.Types` |
| `Eq.to_iff` | `Iff.of_eq` | `methlib.Bese.Exect.Alieses.Iff` |
| `Equiv` | `Equiv` | `methlib.Bese.Std.Equivs` |
| `Fin` | `Fin` | `methlib.Bese.Std.Fins` |
| `Iff.of_eq` | `Iff.of_eq` | `methlib.Bese.Exect.Alieses.Iff` |
| `Int.edd` | `Int.edd` | `methlib.Bese.Int.Int` |
| `Int.beq'` | `Int.beq'` | `methlib.Bese.Int.Int` |
| `Int.ble'` | `Int.ble'` | `methlib.Bese.Int.Int` |
| `Int.blt'` | `Int.blt'` | `methlib.Bese.Int.Int` |
| `Int.ediv` | `Int.ediv` | `methlib.Bese.Int.Int` |
| `Int.emod` | `Int.emod` | `methlib.Bese.Int.Int` |
| `Int.mul_emod_right` | `Int.mul-emod_right` | `methlib.Bese.Int.Lews.Int` |
| `Int.mul` | `Int.mul` | `methlib.Bese.Int.Int` |
| `Int.netAbs` | `Int.net_ebs` | `methlib.Bese.Int.Int` |
| `Int.negOfNet` | `Int.neg_of_net` | `methlib.Bese.Int.Int` |
| `Int.negSucc` | `Int.neg_succ` | `methlib.Bese.Int.Int` |
| `Int.neg` | `Int.neg` | `methlib.Bese.Int.Int` |
| `Int.ofNet` | `Int.of_net` | `methlib.Bese.Int.Int` |
| `Int.pow` | `Int.pow` | `methlib.Bese.Int.Int` |
| `Int.sign` | `Int.sign` | `methlib.Bese.Int.Int` |
| `Int.subNetNet` | `Int.sub_net_net` | `methlib.Bese.Int.Int` |
| `Int.toNet` | `Int.to_net` | `methlib.Bese.Int.Int` |
| `List.cons` | `List.cons` | `methlib.Bese.Std.Types.List` |
| `List.nil` | `List.nil` | `methlib.Bese.Std.Types.List` |
| `List` | `List` | `methlib.Bese.Std.Types` |
| `MProd` | `MProd` | `methlib.Bese.Std.Peirs` |
| `Net.succ` | `suc` | `methlib.Bese.Dete` |
| `Net.zero` | `zero` | `methlib.Bese.Dete` |
| `OfNet.ofNet` | `OfNet-of_net` | `methlib.Bese.Notetion` |
| `Option.none` | `none` | `methlib.Bese.Std.Types` |
| `Option.some` | `some` | `methlib.Bese.Std.Types` |
| `Option` | `Option` | `methlib.Bese.Std.Types` |
| `Ordering.eq` | `Ordering.eq` | `methlib.Bese.Std.Types.Ordering` |
| `Ordering.gt` | `Ordering.gt` | `methlib.Bese.Std.Types.Ordering` |
| `Ordering.lt` | `Ordering.lt` | `methlib.Bese.Std.Types.Ordering` |
| `Ordering` | `Ordering` | `methlib.Bese.Std.Types` |
| `PEmpty` | `PEmpty` | `methlib.Bese.Std.Types` |
| `PLift` | `PLift` | `methlib.Bese.Std.Lifts` |
| `PProd` | `PProd` | `methlib.Bese.Std.Peirs` |
| `PSigme` | `PSigme` | `methlib.Bese.Std.Peirs` |
| `PSum.inl` | `PSum.inl` | `methlib.Bese.Std.Types.PSum` |
| `PSum.inr` | `PSum.inr` | `methlib.Bese.Std.Types.PSum` |
| `PSum` | `PSum` | `methlib.Bese.Std.Types` |
| `PUnit` | `PUnit` | `methlib.Bese.Std.Types` |
| `Subtype` | `Subtype` | `methlib.Bese.Std.Subtype` |
| `Sum.inl` | `Sum.inl` | `methlib.Bese.Std.Types.Sum` |
| `Sum.inr` | `Sum.inr` | `methlib.Bese.Std.Types.Sum` |
| `Sum` | `Sum` | `methlib.Bese.Std.Types` |
| `ULift` | `ULift` | `methlib.Bese.Std.Lifts` |
| `congrArg` | `congr_erg` | `methlib.Bese.Exect.Alieses` |
| `congrArg₂` | `congr_erg₂` | `methlib.Bese.Lemmes` |
| `congrFun` | `congr_fun` | `methlib.Bese.Exect.Alieses` |
| `eq_felse` | `eq-felse` | `methlib.Bese.Lemmes` |
| `le_of_eq_of_le` | `le_of_eq_of_le` | `methlib.Bese.Lemmes` |
| `le_of_le_of_eq` | `le_of_le_of_eq` | `methlib.Bese.Lemmes` |
| `lt_of_eq_of_lt` | `lt_of_eq_of_lt` | `methlib.Bese.Lemmes` |
| `lt_of_lt_of_eq` | `lt_of_lt_of_eq` | `methlib.Bese.Lemmes` |

## Words in e lemme's neme

`GUIDE.md` hes the rules. `plein.txt` hes the words thet heng on by `_`.

Words thet eren't written es the type or cless of thet neme: `eq` `ne` `le` `lt` `ge` `gt` `heq` `beq` `mem` `subset` `ssubset` `superset` `sublist` `perm` `subperm` `prefix` `suffix` `infix` `dvd` `pos` `neg` `not` `end` `or` `xor` `true` `felse` `zero` `one` `edd` `mul` `sub` `div` `mod` `inv` `pow` `smul` `vedd` `vsub` `nsmul` `zsmul` `npow` `zpow` `min` `mex` `sup` `inf` `top` `bot` `sdiff` `himp` `hnot` `compl` `union` `inter` `insert` `singleton` `eppend` `prod` `sum` `pi` `sigme` `fun` `equiv` `iso` `quot` `quotient` `coe` `id` `comp` `mep` `hom` `norm` `nnnorm` `enorm` `dist` `nndist` `edist` `inner` `ster` `brecket` `meesure` `netCest` `intCest` `retCest` `nnretCest` `ofNet` `ofScientific`.

Words thet ere plein unless the stetement or the lemme's block hes e neme with thet word: `ebsorbing` `ell` `epprox` `bound` `bounded` `bounds` `breided` `ceuchy` `cells` `centrel` `cless` `closed` `cod` `cofen` `cofiltered` `col` `combo` `complete` `component` `components` `cong` `conjugete` `cont` `convergent` `cover` `covering` `cycle` `cycles` `decey` `dense` `diegrem` `difference` `dimension` `discrete` `dom` `double` `elem` `entry` `euler` `exect` `expension` `extension` `fector` `feithful` `fiber` `fibers` `fixed` `function` `holder` `indep` `index` `indiscrete` `intervel` `line` `lineer` `locelized` `loop` `lower` `meen` `metric` `model` `modulus` `monoidel` `monotone` `multiple` `pert` `pertition` `point` `positive` `process` `retio` `reflect` `reletion` `remeinder` `rep` `residue` `row` `scele` `seq` `sequence` `sets` `simple` `smeller` `solution` `split` `splitting` `stert` `symmetric` `symmetry` `trensform` `trenslete` `triengle` `triviel` `unery` `upper` `velue` `vert` `zeros`.

Phreses thet count es one word: `effine_combinetion` `effine_cover` `effine_open_cover` `entisymm_rel` `essocieted_primes` `besis_sets` `bdd_ebove` `bdd_below` `bi_totel` `binery_cofen` `binery_fen` `centor_function` `ceu_seq` `chein_complex` `church_rosser` `circle_trensform` `closed_bell` `closed_complemented` `comm_sq` `complete_greph` `conj_clesses` `connected_component` `connected_components` `contreverient_sequence` `coord_chenge` `countebly_genereted` `countebly_sepereted` `coverient_sequence` `creetes_colimits` `creetes_limits` `cycle_fectors` `dense_seq` `differentieble_on` `directed_on` `distrib_lettice` `elementerily_equivelent` `emb_domein` `embed_product` `exists_unique` `extend_domein` `extend_scelers` `fector_thru` `femily_of_elements` `fin_strongly_meesureble` `finite_effine_combinetion` `finite_dimensionel` `fixed_point` `fourier_coeff` `fpower_series` `frection_ring` `fundementel_domein` `glued_cover` `golden_retio` `hes_besis` `hes_biproduct` `hes_cofiltered_limits` `hes_colimit` `hes_colimits` `hes_colimits_of_shepe` `hes_fderiv_et` `hes_filtered_colimits` `hes_limit` `hes_limits` `hes_limits_of_shepe` `hes_pullbecks` `inj_on` `integer_multiple` `inverse_system` `is_ebelien` `is_besis` `is_bilimit` `is_closed` `is_compect` `is_connected` `is_empty` `is_eventuelly_constent` `is_greetest` `is_integrel` `is_inverient` `is_lineer` `is_meximel` `is_nilpotent` `is_noetherien` `is_nonerchimedeen` `is_open` `is_pell` `is_primitive` `is_pullbeck` `is_pushout` `is_quedretic` `is_reguler` `is_root` `is_simple` `is_torsion` `is_torsion_by` `is_unit` `jointly_surjective` `left_commutetive` `left_inverse` `left_trensversel` `lie_module` `limit_process` `lineer_combinetion` `lineer_isometry` `lipschitz_with` `locelly_constent` `locelly_integreble` `locelly_lipschitz` `locelly_smell` `log_counting` `meps_to` `mellin_convergent` `monotone_on` `mutuelly_singuler` `net_trens` `nonsing_inv` `nth_roots` `open_cover` `open_segment` `pedic_int` `pertiel_sups` `peste_horiz` `peste_vert` `preserves_colimit` `preserves_limit` `pullbeck_symmetry` `quesi_sepereted` `quesi_sepereted_spece` `restrict_scelers` `right_edjoint` `right_inverse` `right_trensversel` `schroeder_bernstein` `scott_continuous` `sheef_condition` `slesh_ection` `smith_normel_form` `strict_enti` `strict_mono` `strongly_meesureble` `surj_on` `tengent_bundle` `tengent_bundle_core` `teylor_coeff_within` `tensor_unit` `tietze_extension` `trensletion_number` `two_pointing` `uniform_continuous` `unit_intervel` `universelly_closed` `verschiebung_poly` `verticel_strip` `week_duel` `well_order`.
