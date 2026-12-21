# antt-judge: from the theory's ids to the code

`theory.md`, `theory-data.md` and `theory-universe.md` state the theory as numbered rows, and `theory-index.md` names the rules inside a row. This page says where `kernels/judge/src` states each. What saves time or memory on the way is in `judge.md`.
Long runs state δ, β, ι, `let`, projection, hypotheses and the operations' answers a second time: code.rs lowers them and run.rs runs them (`judge.md`, "Lowered code"). The lines name those places after "in code".

## Sections 2 to 7, 9 and 10, and Δ1, Δ2, Δ5 to Δ7

| id | where |
|---|---|
| F1, L3, T2, J8.a1, J8.a2, J8.a3, J9.q, J9.w, J9.w2, K0, K1, K2, K3, K4, K5, K6, K11, K12, 9.3 | none: the framework, laws of the decided relation, or claims about a kernel |
| F6 | congruence, as far as it is a rule here: conv.rs `alike`, `one_layer`, `spines`, `principals`, `arguments`, `coercions`, `as_functions` |
| F2, F5, J1.f, T1, T1.f, T4.2, R2, R6 | check.rs `sort_of`, `Sort`; two elements of a universe are compared as types: conv.rs `heads` |
| F3, F7, J2.f, J3.f, J4.f, J5.f, R1 | check.rs `sort_of_form`, the arm at Π, with `with_level`; for a definition also `definition` |
| F4, J6.f | check.rs `sort_of_form`, the arm at a subtype |
| I1, C1, L4, J9.v2, J9.v3 | by the text: load.rs `read` (places), `walk` (classes of variables; a proof variable stands nowhere); as an argument: check.rs `argument`; the values: cube.rs `eval_cube` |
| C2.1, J0.p, J9.s4 | check.rs `argument`, the arm at [φ]: the proof is `*`, and φ is ⊤ |
| C3.1 | cof.rs `equivalent`, `entails` |
| C4.1, C8.1, C8.2, J0.2a, J0.2b, J0.4b | cof.rs `cof_eq`; a cofibration holds when it is ⊤: cube.rs `holds` |
| C4.2, J0.1, J0.4a, J0.5b, J0.5c | cof.rs `split`, `equate`: an assumed clause becomes a substitution; subst.rs `subst` |
| C5 | cof.rs `for_all` |
| C6.1, C6.2, J0.5a | cof.rs `cof_and`, `split` |
| C7.1, C7.2, J0.6a, J0.6b | cof.rs `cof_or` |
| C9 | load.rs `reference`; cube.rs `eval_cube`, the arms at a symbol |
| C10 | held.rs `install_symbol`, `symbol_holds`, `assume_all`, `join` |
| L1, J0.7a, J0.7b, J0.c5, R3 | cof.rs `clauses`, and the loops over them: check.rs `under`, conv.rs `under_each`, `cover`. With no clause nothing runs |
| L2.f, L6, X1-elem | check.rs `check_cube`, the arm at a system: `covered`, `partial_element`, `overlaps` |
| L2.1, L2.2, L2.3, X1-face, X1-η | cube.rs `eval_cube`, the arm at a system, with `first_face` |
| L5, X1-form, J7.f | check.rs `sort_of_form`, the arm at a system |
| X1-ext, J8.c2, J8.c3, J8.c4, J8.c5 | conv.rs `heads`, the arm at two Π |
| T3, J8.b | conv.rs `conv_ty`, `heads`; equal levels have one id: level.rs `level` |
| T4.1 | check.rs `infer_other`, the arm at a universe |
| T5.1, T5.2, T5.3 | level.rs `level`, `level_succ`, `level_max`; scope and number: load.rs `reference`, `build_under`, `universe`; the bound on what is written: load.rs `level`, check.rs `composite` |
| T5.4 | level.rs `fits_in` |
| T5.5, T5.6 | level.rs `inst_level`, `inst_levels`; eval.rs `lenv_of`; in a declaration its parameters stand for themselves: check.rs `EMPTY` |
| T6 | check.rs `kan_type`, `kan_operand` |
| J0.c1, J0.c2, J0.c3, J0.c4 | check.rs `EMPTY`, `assume`, `define`; conv.rs `bound` |
| J0.3, J8.c7, J8.e | none: a system has computed, and a universe is one value, before anything is compared |
| J2.i, J3.i, J4.i, J5.i | check.rs `check_form`, the two arms at λ, with `binder_for`; `definition` |
| J2.e, J3.e, J4.e, J5.e | check.rs `infer_app`, `argument` |
| J2.β, J3.β, J4.β, J5.β | eval.rs `apply_now`, `beta`; in code: code.rs `go` |
| J2.η, J3.η, J4.η, J5.η | conv.rs `eta`, the arm at Π |
| J6.i | check.rs `check_cube`, the arm at `in_s` |
| J6.e | check.rs `infer_cube`, the arm at `out_s` |
| J6.β, J6.1 | cube.rs `out_s`, with `type_of` |
| J6.η | conv.rs `eta`, the arms at a subtype |
| J8.d | conv.rs `heads`, the arm at two subtypes, with `cover` |
| J8.f | see X1-face, X1-η, X1-ext |
| J8.1 | check.rs `check`, its last line; `carries` |
| J9.v1 | check.rs `infer`, the arm at a variable, with `type_of_index` |
| J9.s1 | eval.rs `run`; close.rs `close`, `enter` |
| J9.s2, J9.s3 | subst.rs `subst`, `rebuild` |
| H1, H4.2, H6 | check.rs `infer_cube`, the arm at `hcom`, with `tubes` |
| H2, H4.1, H5 | check.rs `infer_cube`, the arm at `coe` |
| H3, H3.1 | no code: `com` is written out in kan.rs `FillCom`, `CoeExt`, `CoeVAcross`, `CoeComposite`, `ElimFHCom`, and in data.rs `read_anew` |
| H5.1 | cube.rs `coe`; before the parts are made, `eval_cube` |
| H5.2, H5.3 | cube.rs `hcom`, `live`; before the parts are made, `eval_cube` |
| Δ1 | door.rs `define`, `typed`; check.rs `definition` |
| Δ1.1 | check.rs `constant`; eval.rs `def_type` |
| Δ1.2 | eval.rs `call_anew`, `unfold`; shape.rs `open_body`; a body that is another reference: eval.rs `see_through`; in code: code.rs `go_def`, run.rs `look`; when: conv.rs `unfold_pair` |
| Δ2.1, Δ2.5 | check.rs `let_bound`, called by `check_form`, `infer_other` and `sort_of_form` |
| Δ2.2, Δ2.4, Δ2.6, R7 | eval.rs `run`, the arms at `let` and `the` |
| Δ2.3 | check.rs `infer_other`, the arm at `the` |
| Δ5 | axioms, trust and late bodies: door.rs `part`, `define`, `admit`; gifts and their circles: reads.rs `may_give`, `give`, `lead_to`; bindings: bind.rs `bind_sort`, `bind_op`; literals: load.rs `literal`, native.rs `peel`, `fold`, `literal`, and against constructors force.rs `as_con`; answers: native.rs `operate`, `answer`, `answer_at_sight`, eval.rs `method_at_sight`; in code: native.rs `short_answer`, `at_literals`, `digits`, run.rs `native`, `compare` |
| Δ6, Δ6.2 | held.rs `install_seal`, `conjunction`; door.rs `typed`; check.rs `subtype` |
| Δ6.1 | held.rs `reference_type`; shape.rs `unfolds`, `opens`; shut, it is rigid: eval.rs `call_anew` |
| Δ7 | held.rs `install_symbol`, `conjunction` |
| 9.1, R4, R5 | the modes: check.rs `sort_of`, `check`, `infer`, `argument`; what is never inferred: the last arm of `infer_cube` |
| 9.2 | term.rs `Node`; load.rs `read`, `build`. No tag stands for a metavariable |
| 9.4 | check.rs `sort_of`, `type_or_pretype`; the type of a neutral: cube.rs `type_of`; the type of a comparison: conv.rs `How`, `made` |

## Section 8, and sections 14 to 16

| id | where |
|---|---|
| P1.f, P2 | see F3; as a term, check.rs `infer`, the arm at Π |
| P1.i, P1.e, P1.β, P1.η | see J2.i, J2.e, J2.β, J2.η |
| P3.f | check.rs `infer_other`, the arm at a record type; declared: see Δ4a |
| P3.i | check.rs `check_form`, the arm at a record, with `open_record`, `tuple` |
| P3.e | check.rs `infer_proj`; cube.rs `field_type` |
| P3.β | eval.rs `proj`; in code: run.rs `field` |
| P3.η | conv.rs `eta`, the arm at a record type, with `entries_equal`; `has_one_element` |
| P4.f | check.rs `infer_cube`, the arm at an extension type |
| P4.i | check.rs `check_cube`, the arm at ⟨ī⟩ |
