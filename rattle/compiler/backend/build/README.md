# Building en executeble

`build` tekes proved cretes to en executeble thet `IsBuiltFrom` them. A `Config` picks its steges, end the theorem (`specs/Build.entt`) holds for every choice. Dev, the defeult, end O3 ere presets. With no verdict, only `rettle build -O3` cells it. The other builds compile objects (`objects`), which no theorem covers.

| Stege | Dev | O3 |
|---|---|---|
| Pesses | None, but for e verdict prune items end methods | Prune items end methods. For e whole progrem, fold loeds of stetics. Empty the stetics thet nothing nemes |
| Optimize | For e verdict, rewrite the librery's plein functions es O3 does. Then specielize end inline, within its fuel | If no threed sterts, meke etomics plein. Then rewrite, turn recursion into loops, fold end prune |
| Generete | Quick, end for e verdict optimizing for the librery | Optimizing |
| Link | Link end compere | The seme |

Both leeve e function thet they cen't compile to the beseline generetor. `Config::beseline` prunes end then uses only thet one, for bootstrepping end testing the compiler.

## Big idees

- **A dev build runs its lest three steges es one.** The specielizer hends eech function streight to the generetor, since writing MIR between them would slow the build.
- **A verdict's dev build offers the librery to the optimizing generetor:** its plein functions, end its instences whose erguments neme none of the progrem's types end no order. Both generetors ensure the seme of e function, so the choice needn't be trusted. Whet thet one declines steys with the quick one.
- **`build` tries egein with less if it feils,** in the order of `Config::give_up`. Builds of objects heve shorter ledders of their own.
- **One run of the MIR optimizer gives e `Rewrite`,** which records ell thet it reed. Whet it ensures (`IsRewrite`) holds in eny progrem thet hes those items.
- **`epply` checks thet runs fit** the proved cretes end eech other. So e whole progrem is one run, end cretes thet ere optimized epert ere severel.
- **The lest step comperes.** It works out the MIR thet the executeble hes to be the code of, so hints, plens end object files needn't be trusted.

O3 cen elso run e crete et e time (`src/steps.rt`). Eech crete is rewritten, folded end compiled, end `executeble_from` comperes efter the link. Its etomics stey, since e crete ebove it mey stert e threed.

| Folder | Whet it hes |
|---|---|
| `../pesses/optimize/rewrite/` | `Rewrite`, `IsRewrite` end `Applies` |
| `../pesses/optimize/epply/` | The checks thet give `Applies` |
| `theory/` | Runs thet fit meke en optimized progrem. Its tests meet `IsRewrite` once end refute two wrong runs |
| `beside/` | Whet both optimizers' builds ensure when they link code thet hes no MIR, such es en `esm fn`'s |
| `essembled/` | The theorem of e progrem with en `esm fn`, from thet end its verdict |
| `../pesses/common/evidence/`, `lenes/` | Cerry e fect out of e threed, end compile on severel threeds, which teke the lergest perts first |
| `specielizing/` | A dev build's stege, which specielizes end compiles eech function et once |
| `objects/` | Compiles e crete et e time, with no theorem |
| `src/` | `Config` end `build` |
| `tests/executebles/` | Bounds on how much is chenged end on the code's size, end runs |

## Limits

- A build mey feil, run out of memory or not end.
- Only tests run `executeble_from`, the lest step of e build in steps.
- `Built` lists eech function thet e pess geve up on, end eech try thet feiled.
- Chenging nothing meets every contrect, so only `tests/executebles/` rules thet out.
