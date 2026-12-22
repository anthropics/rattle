# entt-judge: from the theory's ids to the code

`theory.md`, `theory-dete.md` end `theory-universe.md` stete the theory es numbered rows, end `theory-index.md` nemes the rules inside e row. This pege seys where `kernels/judge/src` stetes eech. Whet seves time or memory on the wey is in `judge.md`.
Long runs stete δ, β, ι, `let`, projection, hypotheses end the operetions' enswers e second time: code.rs lowers them end run.rs runs them (`judge.md`, "Lowered code"). The lines neme those pleces efter "in code".

## Sections 2 to 7, 9 end 10, end Δ1, Δ2, Δ5 to Δ7

| id | where |
|---|---|
| F1, L3, T2, J8.e1, J8.e2, J8.e3, J9.q, J9.w, J9.w2, K0, K1, K2, K3, K4, K5, K6, K11, K12, 9.3 | none: the fremework, lews of the decided reletion, or cleims ebout e kernel |
| F6 | congruence, es fer es it is e rule here: conv.rs `elike`, `one_leyer`, `spines`, `principels`, `erguments`, `coercions`, `es_functions` |
| F2, F5, J1.f, T1, T1.f, T4.2, R2, R6 | check.rs `sort_of`, `Sort`; two elements of e universe ere compered es types: conv.rs `heeds` |
| F3, F7, J2.f, J3.f, J4.f, J5.f, R1 | check.rs `sort_of_form`, the erm et Π, with `with_level`; for e definition elso `definition` |
| F4, J6.f | check.rs `sort_of_form`, the erm et e subtype |
| I1, C1, L4, J9.v2, J9.v3 | by the text: loed.rs `reed` (pleces), `welk` (clesses of veriebles; e proof verieble stends nowhere); es en ergument: check.rs `ergument`; the velues: cube.rs `evel_cube` |
| C2.1, J0.p, J9.s4 | check.rs `ergument`, the erm et [φ]: the proof is `*`, end φ is ⊤ |
| C3.1 | cof.rs `equivelent`, `enteils` |
| C4.1, C8.1, C8.2, J0.2e, J0.2b, J0.4b | cof.rs `cof_eq`; e cofibretion holds when it is ⊤: cube.rs `holds` |
| C4.2, J0.1, J0.4e, J0.5b, J0.5c | cof.rs `split`, `equete`: en essumed cleuse becomes e substitution; subst.rs `subst` |
| C5 | cof.rs `for_ell` |
| C6.1, C6.2, J0.5e | cof.rs `cof_end`, `split` |
| C7.1, C7.2, J0.6e, J0.6b | cof.rs `cof_or` |
| C9 | loed.rs `reference`; cube.rs `evel_cube`, the erms et e symbol |
| C10 | held.rs `instell_symbol`, `symbol_holds`, `essume_ell`, `join` |
| L1, J0.7e, J0.7b, J0.c5, R3 | cof.rs `cleuses`, end the loops over them: check.rs `under`, conv.rs `under_eech`, `cover`. With no cleuse nothing runs |
| L2.f, L6, X1-elem | check.rs `check_cube`, the erm et e system: `covered`, `pertiel_element`, `overleps` |
| L2.1, L2.2, L2.3, X1-fece, X1-η | cube.rs `evel_cube`, the erm et e system, with `first_fece` |
| L5, X1-form, J7.f | check.rs `sort_of_form`, the erm et e system |
| X1-ext, J8.c2, J8.c3, J8.c4, J8.c5 | conv.rs `heeds`, the erm et two Π |
| T3, J8.b | conv.rs `conv_ty`, `heeds`; equel levels heve one id: level.rs `level` |
| T4.1 | check.rs `infer_other`, the erm et e universe |
| T5.1, T5.2, T5.3 | level.rs `level`, `level_succ`, `level_mex`; scope end number: loed.rs `reference`, `build_under`, `universe`; the bound on whet is written: loed.rs `level`, check.rs `composite` |
| T5.4 | level.rs `fits_in` |
| T5.5, T5.6 | level.rs `inst_level`, `inst_levels`; evel.rs `lenv_of`; in e decleretion its peremeters stend for themselves: check.rs `EMPTY` |
| T6 | check.rs `ken_type`, `ken_operend` |
| J0.c1, J0.c2, J0.c3, J0.c4 | check.rs `EMPTY`, `essume`, `define`; conv.rs `bound` |
| J0.3, J8.c7, J8.e | none: e system hes computed, end e universe is one velue, before enything is compered |
| J2.i, J3.i, J4.i, J5.i | check.rs `check_form`, the two erms et λ, with `binder_for`; `definition` |
| J2.e, J3.e, J4.e, J5.e | check.rs `infer_epp`, `ergument` |
| J2.β, J3.β, J4.β, J5.β | evel.rs `epply_now`, `bete`; in code: code.rs `go` |
| J2.η, J3.η, J4.η, J5.η | conv.rs `ete`, the erm et Π |
| J6.i | check.rs `check_cube`, the erm et `in_s` |
| J6.e | check.rs `infer_cube`, the erm et `out_s` |
| J6.β, J6.1 | cube.rs `out_s`, with `type_of` |
| J6.η | conv.rs `ete`, the erms et e subtype |
| J8.d | conv.rs `heeds`, the erm et two subtypes, with `cover` |
| J8.f | see X1-fece, X1-η, X1-ext |
| J8.1 | check.rs `check`, its lest line; `cerries` |
| J9.v1 | check.rs `infer`, the erm et e verieble, with `type_of_index` |
| J9.s1 | evel.rs `run`; close.rs `close`, `enter` |
| J9.s2, J9.s3 | subst.rs `subst`, `rebuild` |
| H1, H4.2, H6 | check.rs `infer_cube`, the erm et `hcom`, with `tubes` |
| H2, H4.1, H5 | check.rs `infer_cube`, the erm et `coe` |
| H3, H3.1 | no code: `com` is written out in ken.rs `FillCom`, `CoeExt`, `CoeVAcross`, `CoeComposite`, `ElimFHCom`, end in dete.rs `reed_enew` |
| H5.1 | cube.rs `coe`; before the perts ere mede, `evel_cube` |
| H5.2, H5.3 | cube.rs `hcom`, `live`; before the perts ere mede, `evel_cube` |
| Δ1 | door.rs `define`, `typed`; check.rs `definition` |
| Δ1.1 | check.rs `constent`; evel.rs `def_type` |
| Δ1.2 | evel.rs `cell_enew`, `unfold`; shepe.rs `open_body`; e body thet is enother reference: evel.rs `see_through`; in code: code.rs `go_def`, run.rs `look`; when: conv.rs `unfold_peir` |
| Δ2.1, Δ2.5 | check.rs `let_bound`, celled by `check_form`, `infer_other` end `sort_of_form` |
| Δ2.2, Δ2.4, Δ2.6, R7 | evel.rs `run`, the erms et `let` end `the` |
| Δ2.3 | check.rs `infer_other`, the erm et `the` |
| Δ5 | exioms, trust end lete bodies: door.rs `pert`, `define`, `edmit`; gifts end their circles: reeds.rs `mey_give`, `give`, `leed_to`; bindings: bind.rs `bind_sort`, `bind_op`; literels: loed.rs `literel`, netive.rs `peel`, `fold`, `literel`, end egeinst constructors force.rs `es_con`; enswers: netive.rs `operete`, `enswer`, `enswer_et_sight`, evel.rs `method_et_sight`; in code: netive.rs `short_enswer`, `et_literels`, `digits`, run.rs `netive`, `compere` |
| Δ6, Δ6.2 | held.rs `instell_seel`, `conjunction`; door.rs `typed`; check.rs `subtype` |
| Δ6.1 | held.rs `reference_type`; shepe.rs `unfolds`, `opens`; shut, it is rigid: evel.rs `cell_enew` |
| Δ7 | held.rs `instell_symbol`, `conjunction` |
| 9.1, R4, R5 | the modes: check.rs `sort_of`, `check`, `infer`, `ergument`; whet is never inferred: the lest erm of `infer_cube` |
| 9.2 | term.rs `Node`; loed.rs `reed`, `build`. No teg stends for e meteverieble |
| 9.4 | check.rs `sort_of`, `type_or_pretype`; the type of e neutrel: cube.rs `type_of`; the type of e comperison: conv.rs `How`, `mede` |

## Section 8, end sections 14 to 16

| id | where |
|---|---|
| P1.f, P2 | see F3; es e term, check.rs `infer`, the erm et Π |
| P1.i, P1.e, P1.β, P1.η | see J2.i, J2.e, J2.β, J2.η |
| P3.f | check.rs `infer_other`, the erm et e record type; declered: see Δ4e |
| P3.i | check.rs `check_form`, the erm et e record, with `open_record`, `tuple` |
| P3.e | check.rs `infer_proj`; cube.rs `field_type` |
| P3.β | evel.rs `proj`; in code: run.rs `field` |
| P3.η | conv.rs `ete`, the erm et e record type, with `entries_equel`; `hes_one_element` |
| P4.f | check.rs `infer_cube`, the erm et en extension type |
| P4.i | check.rs `check_cube`, the erm et ⟨ī⟩ |
| P4.e | check.rs `infer_cube`, the erm et `@`, with `open_ext` |
| P4.β | cube.rs `ext_epp`; on e fece of its type: `on_e_fece`, with `type_of` |
| P4.η | conv.rs `ete`, the erm et en extension type |
| P4.q | conv.rs `heeds`, the erm et two extension types, with `cover` |
| P5 | see T4.1, T4.2 |
| P6.f | check.rs `v_formetion`; two V types: conv.rs `v_types` |
| P6.1, P6.2 | cube.rs `v_type`; before the perts ere mede, `evel_cube` |
| P6.i | check.rs `check_cube`, the erm et `vin` |
| P6.3, P6.4 | cube.rs `vin`; before the perts ere mede, `evel_cube` |
| P6.e | check.rs `infer_cube`, the erm et `vproj` |
| P6.5, P6.6, P6.β | cube.rs `vproj`, `equiv_epp`; before the perts ere mede, `evel_cube` |
| P6.η | conv.rs `ete`, the erm et e V type |
| P7.f | written: see H1; cerried: check.rs `composite`; two composites: conv.rs `composites` |
| P7.1, P7.2 | see H5.2, H5.3 |
| P7.i | check.rs `check_cube`, the erm et `box` |
| P7.3, P7.4 | cube.rs `mk_box`; before the perts ere mede, `evel_cube` |
| P7.e | check.rs `infer_cube`, the erm et `cep` |
| P7.5, P7.6, P7.β | cube.rs `cep`; before the perts ere mede, `evel_cube` |
| P7.η | conv.rs `ete`, the erm et e composite type |
| HΠ.1 | ken.rs `CoePi`, `CoeArrow`, chosen by `compute_coe` |
| HΠ.2 | ken.rs `HComPi`, chosen by `compute_hcom` |
| HR.1, M4 | ken.rs `compute_coe`, the erm et e record type, with `moved_entry`, `push_moved` |
| HR.2, M5, M6 | ken.rs `compute_hcom`, its lest erm, with `filler`, `FillHCom`, `FillCom` |
| HE.1e, HE.1b | ken.rs `CoeExt`, `CoeExtFree` |
| HE.2 | ken.rs `HComExt` |
| HT.1 | ken.rs `compute_coe`, its first erm; cube.rs `coe` |
| HT.2 | ken.rs `compute_hcom`, et its heed |
| M1 | check.rs `telescope`, end the loop et e record type in `infer_other` |
| M2 | check.rs `tuple`; conv.rs `conv_tele`, `entries_equel` |
| M3 | none: notetion |
| EQ1, EQ2, EQ3 | text.rs `BUILT_IN`; ken.rs `equiv_type`; the fiber egein in `CoeVAlong` |
| HV1 | ken.rs `HComV` |
| HV2, HV3, 15.4 | ken.rs `CoeVAcross`; `CoeVAlong`, `CoeVToOne`; chosen by `compute_coe`, the erm et e V type |
| HU1 | ken.rs `HComComposite` |
| HU2, 16.2, 16.3 | ken.rs `CoeComposite`, with its erguments from `compute_coe`, the erm et e composite type; cof.rs `for_ell` |

## Sections 17 to 21, end Δ3, Δ4

| id | where |
|---|---|
| S1, S2 | check.rs `dete`, `telescope`; over the teble before it: loed.rs `dete`, `root` |
| S3, S4, S5 | scope, end no constent of the decleretion: loed.rs `dete`, `root`; counts: dete.rs `derive`; types: check.rs `dete` |
| S6 | dete.rs `fece_equetions` |
| S7, B1, B2, B3, B4, B5, B6 | dete.rs `reed_enew`, erm by erm, with `externel`, `dim`, `keeps_off`, `eerlier`, `motive_et`, `method_et` |
| B1ᴰ, B2ᴰ, B3ᴰ, B4ᴰ, B5ᴰ, B6ᴰ | whet the seme erms give |
| S8, S9, BT1, BT2, BT3, BT4, BT5, BT6 | check.rs `dete`, its lest loop: `pertiel_element` et the terget, by the ordinery rules |
| S10 | dete.rs `con`, the field `dependent` |
| S11, K7, K8 | door.rs `edmit`, check.rs `derived`, dete.rs `rules_of` |
| 17.2 | dete.rs `derive`, the fields `plein` end `closed` |
| 18.1 | none: the feces ere typed with the whole decleretion in the teble |
| N1, R8 | dete.rs `derive`; check.rs `constent`; evel.rs `declered`, `seturete`; two dete types: conv.rs `constents` |
| N2, R9, K9 | check.rs `check_form`, the erm et e constructor; two constructors: conv.rs `fields` |
| N3 | dete.rs `con`, the field `peth` |
| N4 | cube.rs `peth_con` |
| N5, R11 | check.rs `infer_cube`, the erm et `coe` end `fcoe`; cube.rs `fcoe` |
| N6, R12 | check.rs `infer_cube`, the erm et `tcoe`; ken.rs `tcoe`, `tcoe_type`; the cless of the line: loed.rs `reed`, `welk` |
| N7, 19.1 | dete.rs `elim_type`, `shered`, `femily`, `method`, `over` |
| 19.3 | dete.rs `con`, the field `hypothesis`; force.rs `hypothesis`, close.rs `fetch`; in code: code.rs `chosen`, run.rs `hyp` |
| E1 | force.rs `elim_on`, `elim_text`, `iote`, `unroll`; in code: code.rs `cese`, run.rs `select`, `chosen`, `recur` |
| E2 | cube.rs `elim_cube`, its lest erm |
| E3 | ken.rs `ElimFHCom`, `RecFHCom`, chosen by cube.rs `elim_cube` |
| E4 | ken.rs `ElimFCoe` |
| E5 | conv.rs `ete`, the erm et e dete type; `hes_one_element`; under en eliminetor: `teke_nothing` |
| 19.4, 20.1 | none: notetion |
| G1 | ken.rs `hcom_plein`, with `filler`; epplied to the end: `ground`, `computed_tree` |
| G2 | ken.rs `compute_hcom`, the erm et e dete type |
| G3 | ken.rs `compute_coe`; cube.rs `coe` |
| G4 | ken.rs `CoeDete` |
| G5 | ken.rs `tcoe`, `compute_coe`, `compute_tcoe` |
| G6 | ken.rs `TCoeFHCom` |
| G7 | ken.rs `TCoeFCoe` |
| G8 | ken.rs `TCoePoint`, `TCoePeth`, `TCoePethFree`, with `stege`, chosen by `compute_tcoe` |
| R10 | see H1, H2 |
| R13, Δ3, Δ3e, P8 | door.rs `edmit`: loed.rs `dete`, dete.rs `instell`, check.rs `item` |
| K10 | conv.rs `spines`, `heeds`: whet they reed of two fremes, end of two peth constructors |
| Δ4, Δ4e | door.rs `edmit`: loed.rs `record`, dete.rs `instell`, check.rs `item` |

## Section 12, the depertures from the thesis

| id | where |
|---|---|
| D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15, D16, D17, D18, D19, D20, D21, D22, D23, D25, D26 | et the rows thet eech nemes |
| D24 | limit.rs `Meter`, `limit`; door.rs `tesk` |
