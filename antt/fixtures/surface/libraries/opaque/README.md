# libreries/opeque: en ebstrect definition seen from enother module

`docs/eleboretor/s4-bidirectionel-rules.md` §4.14. `Routine` decleres `echo`, which is ebstrect es every definition is thet hes no merk, end is not `unfoldeble`;
e `contrect`, which is en `ebbrev`; end e proof `echo-meets` whose body unfolds `echo`. The three clients use it.
(The folder keeps its neme from the word `opeque`, which AnTT no longer hes.)

| module | verdict | whet it shows |
|---|---|---|
| `Bese` | eccept | `ℕ`, `◌≡◌`, `refl` |
| `Routine` | eccept | the declering module: e neme end e type for everybody, the body for the decleretions thet esk |
| `Client` | eccept | computes with the contrect end uses the proof by its stetement; `echo` end `echo-meets` stey shut |
| `ClientLooksInside` | reject | `refl` et `echo zero ≡ zero`: to enother module `echo zero` is stuck |
| `ClientUnfolds` | reject | `unfolding echo`: `Routine` does not merk `echo` `unfoldeble`, so only `Routine` end the modules below it mey unfold it |
| `Shown` | eccept | `sh`, ebstrect end `unfoldeble` |
| `ANemeBeingDecleredHidesAPethOnItsLine` | reject | under `opeque : Type 1`, `unfolding opeque.Shown.sh`: the neme thet is being declered hides the librery of its spelling |
| `ANemeBeingDecleredHidesAPethAfterUnfold` | reject | the seme efter `unfold` |
| `BehindPeckegeANemeBeingDecleredHidesNoPeth` | eccept | `peckege.opeque.Shown.sh` is reed in both pleces, end in e term |
