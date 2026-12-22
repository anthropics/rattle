











   (`sum-l8-is` 14, `discrete-l16-l16-yes` 20, `sym-refl-is-r-unit` 4). Across All.core.antt 142 of
   (`trans-trans-filler`, `sym-trans-filler`, `stable-path-is-set`, `isoSqB`). Measured over ten
   2-dimensional proof bodies in GroupoidLaws and HLevels, a third to a half of the non-blank
   237 items read some body, overwhelmingly `add`/`mul`/`append`-like functions and type-valued
   `append {α} A (reverse {α} A l) (cons x acc)` for Agda's `reverse l ++ x ∷ acc`; `isoFill₂ {α} A B e y x₀ x₁ p₀ p₁ i j` at every use of the
   `equiv-retract`); or the statement computes or is a definitional coincidence of two names
   `equivFun (iso_to_equiv idIso) n16`), which opens the *constructions* (`iso_to_equiv`, `equivFun`,
   `hedbergFun-over`) is 17 lines. The checker's error when an annotation is wrong is good (it quotes the expected
   `i = 0`/`i = 1` walls — forced by the goal — restated by hand. An elaborator reading the goal
   `no`): the surface wants `Lift`, cumulativity, or level-polymorphic ⊤/⊥ in its prelude.
   `p @ r ⟨a₀, a₁⟩` restates what `p`'s type already says, and they nest: a filler used as a
   `Path (Path A x y) u v` can supply them.
   `reverse-reverse-l8` and their kin record 0 body reads. Where a leaf does record reads they
   `{…}` level groups in the 589 lines of List's section;
   a genuinely new square, `sym-conn`, where redtt's orientation needs none).
   after the prelude there were essentially no rejections during writing other than deliberate
   against paths in `IsContr`/`Fiber` (nicer than cubical Agda's ΣPathP route); `coe`/`hcom` through `nil`/`cons`
   always mechanical — exactly what clause-to-eliminator lowering will generate. The motive's
   and `coe` at closed ℕ hold by reflexivity and a closed list transported along `cong List refl`
   are of two other kinds: its ascribed type was simplified by hand (`n16` for
   ascribing the instantiated type never unfolds the lemma: `assoc-refl³`, `add-comm-16-4`,
   backward; the one connection Hedberg needs is the prelude's `conn-and`; the kernel's
   both endpoints explicitly, so a three-step chain writes each intermediate term in full, some
   boundaries with no help. `hcom`'s boundary errors print both sides but not which face; naming
   characters sit inside endpoint brackets; `sym-trans-filler`'s body is 10 lines for redtt's
   computes to itself; fillers as plain `𝕀 → 𝕀 → A` functions unfold through definition
   conversion up to η for records, functions and paths made `⟨j⟩ record {…}` check directly
   definitions, not proofs — the "proofs are never unfolded" behavior `docs/parallelism.md`
   endpoint). This is the first thing an elaborator removes, by ordinary inference from the
   filler for Agda's `fill2 i j`, where an anonymous module or `where` would share the eight
   form in the surface language would make such leaves one line.
   four times (`mul-suc`: ≈12 lines; `revAppend-spec`'s cons step: 20
   guess at the exact normal path inside `yes` (found with `antt nf`); a compute-and-compare
   head's type. (The core format writes no endpoints either: `p @ r`.
   hoped to find dynamically; the perf note has the full table.
   in `Path A x (q k)` whose endpoint moves; every law is an `hcom` in `A` under `⟨l i⟩` with the
   is "the composite that defines the left-hand side plus one more wall", so library statements
   large elimination (List's `PUnit {α}`/`PEmpty {α}` and a bridge back to `Empty` for `Dec`'s
   lines; `concat-append`: 15). Again pure restatement of what the arguments' types fix.
   mutants, each of which the checker caught face by face with a message naming the definition;
   once while writing, with a precise error pointing at the motive).
   parameters.
   redtt sources became a composition from 1 (`hcom 1 0`, `hcom 1 j`) or a filler read
   should keep the defining composite on the left (`l-cancel` stated the conventional way needed
   signature and the chain endpoints (some twenty inductive lemmas in List alone). Never wrong,
   the face would speed up 2-dimensional debugging and belongs in the elaborator's hole report.
   The figures are of the texts as they stood.)
   the numerals) but still not the lemma applied (`isoToEquiv-retract-16`: 9 reads, none of them
   to-the-center `IsContr` turned three proofs into `hcom 1 …`. The cheap shape for a path law
   universe is one more thing computed by hand per `elim` (47 of them in List's section; wrong
   wall of a cube is applied at two coordinates, the outer pair of endpoints being whole paths
   ∼6, and Hedberg's square (`stable-path-is-set` with
# bench/workload — a body of AnTT code to measure against
## Conventions
## Files
## Observations from writing it
(`./devloop.sh` does not read it).
(`fixtures/README.md`): types UpperCamelCase, functions camelCase, lemmas kebab-case.
(`sym-refl-is-r-unit`), and those do unfold bodies. The numerals `n4 … n32` and the lists
(`table=bytes` pairs); on stderr, after the admission total, one line with the
(Foundations.Prelude, Foundations.GroupoidLaws, Foundations.HLevels, Data.Nat.Properties,
1. **Endpoint annotations on path application are a large share of the text.** Every
10. **Closed instances read interfaces, not bodies.** Applying a lemma at concrete arguments and
2. **Equational chains spell every intermediate term.** `trans`/`sym`/`cong` take the type and
3. **Each `elim` restates its goal as the motive**, a third copy of the statement after the
4. **Mandatory level arguments and explicit type parameters** are the remaining noise: ≈730
5. **No cumulativity** forces per-level unit and empty types for codes of a `Type α`-valued
6. **No reversal and no connections cost no proofs, only a trick.** Every `~` in the Agda and
7. **`hcom` at a path type was never usable for a 2-path law**, because the natural walls live
8. **What was not laborious** (evidence for the kernel as it is): across the ≈215 items written
9. **Pinning a computed value** needs a Leibniz-style statement and, for a `Dec`-valued term, a
```
```
`assoc-refl³`, `reverse-reverse-l8`, `isoToEquiv-retract-16`, …) apply a general lemma at
`discrete-l4-l4-is-yes-refl`) or state a definitional coincidence between two names
`l4 … l16` are the size knob for the second kind.
A small cubical library written by hand in the core text format (`crates/antt-text`), plus a
and any body reads they record come from reconciling a hand-simplified endpoint in the ascribed
and the names of the interfaces and bodies its check read — the graph's edges — the peak
are not in this figure — then the counts
built-in definitions of exactly that shape (`docs/kernel/universe.md`, "The equivalence
carry Nat) and its own section starts at its header comment `-- bench/workload/<Name>.core.antt —`.
CHECK of the item — and its kernel step count (the
Closed instances at the end of each file are leaves of two kinds. Most (`add-comm-16-4`,
composite on the left, the reverse of cubical Agda's orientation (Observation 6 says why).
concrete arguments under an ascribed type: they read the lemma's *interface* and never its body,
copy of the file it depends on (GroupoidLaws carries Path; Nat carries Path; HLevels and List
Data.List.Properties, Relation.Nullary) and of redtt's
declaration's derivation and every item's block freezing happen when the file is prepared and
direction, J with propositional β only; data types through their eliminators with explicit
drifted (`--check` verifies just that, for reviews). When imports exist the prefixes go, and this paragraph with them.
Everything that does not need a fixed universe is level-polymorphic. Σ-shapes are the
first-hand from the file named.
for f in bench/workload/*.antt bench/workload/gen/*.antt; do cargo run --release -p antt -- check "$f"; done
from 1 rather than from 0 (`contr-is-prop`, `is-prop-is-contr`, `contr-cosing`) and costs
generator for synthetic dependency graphs. It exists to give `docs/parallelism.md` something
Kept here because they are evidence for the elaborator's design, each
load's phases: preparing (sequential) and checking (wall, how many of the `-j N` threads took
motives; no implicit arguments, no inference. Names follow AnTT's convention
nothing else. GroupoidLaws states the unit, inverse and associativity laws with the defining
Nothing here is trusted: every file is checked by the kernel like any other input.
numbers including the shared prefix: one row per item with its admission time — the kernel's
numerals computes to the constant path, because hcom and coe compute through ℕ's constructors,
one cost column that does not move with the machine or the run); in the two-phase loader (`docs/parallelism.md`, stage two) a data
opposite to the cubical Agda library's, which turns three proofs in HLevels into compositions
or connections (symmetry and connections are composites: `sym`, `conn-and`), `coe`/`hcom` in any
part, Σ check, critical path) and the process's peak RSS) and `assemble.py` refuses to build All.core.antt if a copy has
path library, proved anew by hand in AnTT's theory: Cartesian, so no interval reversal
positional record type `(a : A) × B a`, and `IsContr`, `Fiber` and `Equiv` are the kernel's
python3 bench/workload/assemble.py
python3 bench/workload/gen/fan.py 16 > bench/workload/gen/Fan16.core.antt
real to measure: per-definition check times and their distribution, which definitions' bodies
row bytes of the check's value store, and which of the store's tables held them at that peak
So each file checks alone (`antt check --timings bench/workload/List.core.antt` gives per-file
so such a leaf's statement holds by conversion alone. The others pin a computed value through
structure"; their names are reserved); `IsContr`'s contraction points **to** the center — the kernel's orientation,
the checker looks through while checking which others (the read trace each admission records),
The files cover the material of the corresponding cubical Agda library modules
the Leibniz equality (`mul-8-4-is-32`, `sum-l8-is`, `discrete-l16-l16-yes`,
the shape of the resulting dependency graph, and from those the predictions a per-definition
To regenerate and re-check everything:
type (add, mul, the numerals), not from the proof — in this theory every closed path between
Until AnTT has imports every area file is **self-contained**: it begins with a byte-for-byte
worker pool and a verifying-trace cache will later be held to. It is not part of the gate
| `All.core.antt` | GENERATED by `assemble.py` and not committed (git-ignored): Path.core.antt followed by every other file's own section — the whole hand-written workload as one dependency graph, no definition repeated. | 234 (225 definitions, 8 data, 1 record) |
| `assemble.py` | writes `All.core.antt`; `--check` verifies the prefix copies agree and All.core.antt is current. | |
| `gen/copies.py` | GENERATOR of K renamed copies of a file side by side (`python3 gen/copies.py All.core.antt K`): every declared name of copy k suffixed `·k`, so the copies are independent modules each with the original's internal dependency graph — the depth × width knob the parallel checker's measurements use (realistic item costs, K critical paths side by side). `antt check` on the output admits exactly K times what it admits on the input. | K × the file's |
| `gen/fan.py` | GENERATOR of `gen/FanN.core.antt`: N independent one-line lemmas over a two-item ℕ prelude, each reading only add's body, and one definition whose check unfolds all N — the width knob (N tasks with no dependencies among them) and the fan-in knob (one task whose trace has N + 1 body reads); a star, deliberately no depth. `gen/Fan16.core.antt` is committed as the example; larger N are generated where they are measured. | N+3 |
| `GroupoidLaws.core.antt` | the groupoid laws of paths — units, inverses, associativity, sym an involution, cong a functor, fillers as named squares, PathP versus transport — each a square or cube built against the exact composites sym/trans unfold to. Nothing downstream imports it: in All.core.antt it is a 37-item subtree hanging off the prelude alone. | +37 |
| `HLevels.core.antt` | h-levels 0–2: IsProp/IsSet over the prelude's IsContr; closure under Π (all three), Σ and retracts (contractible types and propositions); being contractible / a proposition / a set is a proposition; Hedberg's theorem and ℕ is a set; the kernel's built-in fibers and equivalences, the identity equivalence, Iso and isoToEquiv. | +58 (1 record) |
| `List.core.antt` | lists by their eliminator: append/map/foldr/reverse and their laws (several by a motive quantifying over an accumulator), Maybe, no-confusion and injectivity of cons, decidable equality by nested eliminators, coe/hcom computing through the constructors and transport-at-List = map transport, closed instances. | +82 (4 data) |
| `measure_lsp.py` | MEASURES the language server analyzing every `.core.antt` file under the given roots in one session (each opened after the previous one's diagnostics arrive): total and per-document times; run under different CPU affinities to compare pool sizes, since the server sizes its pool from the parallelism available to it. | |
| `measure_parallel.py` | MEASURES what the pool buys: for the workload files, renamed copies of All, fans, a wide data type and two fixtures, at each thread count, medians over several interleaved runs of the process's wall time and the binary's own phase numbers (`python3 measure_parallel.py BIN [--old OLD_BIN]`; the note it feeds is `docs/parallelism.md`'s). | |
| `Nat.core.antt` | ℕ by its eliminator: add/mul and their commutative-semiring equations (every proof an `elim` with a Path-valued motive), Empty/Unit, no-confusion by large elimination, decidable equality, a level-polymorphic Leibniz equality for pinning computed values, closed numerals. | +35 (4 data) |
| `Path.core.antt` | the cubical prelude: refl, cong, funExt; sym and trans by hcom; transport/subst and their fillers; squares and the two weak connections; contractible singletons (over the kernel's built-in IsContr); J and its propositional β. The root: every other file depends on it. | 22 |
| file | what it is | items (own section) |
|---|---|---|
