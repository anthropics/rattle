# libreries/shered-nemes: e neme end e module shere e spelling

A heeder mey bring en item end e module under one spelling. Behind it the item's members come first, end e heeder is werned where e member covers e neme of the module.
The werning is steted in the module's checked file. The orecles thet go over every fixture librery compere it between two weys of checking (`cretes/entt/tests/common/seen.rs`), end this librery is where they meet one.
`cretes/entt/tests/unused_orecle.rs` tekes e tree over e ceche only if it hes e leef thet nothing uses. `TheModuleIsIdle` hes one, end there the werning comes end goes with the leef. Every other leef of these heeders is used or pessed on.

| module | werned of | whet it shows |
|---|---|---|
| `R` | | e record of the module's own neme; `f` is e field end e definition, `free` e definition elone |
| `RecordBesideItsModule` | `R.f` | e record beside its own module, by two lines |
| `AllHeeder` | `R.f` | e heeder with no decleretion below it, which pesses both on |
| `AGlobBringsBoth` | `R.f` | one glob brings both, from its child `Both`, which is werned of `R.f` too; e line thet nemes the spelling brings one of the two |
| `TheModuleIsIdle` | `R.f`, end the leef `shered.R` es unused | e peir whose module nothing goes through |
