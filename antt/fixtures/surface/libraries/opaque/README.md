# libraries/opaque: an abstract definition seen from another module

`docs/elaborator/s4-bidirectional-rules.md` §4.14. `Routine` declares `echo`, which is abstract as every definition is that has no mark, and is not `unfoldable`;
a `contract`, which is an `abbrev`; and a proof `echo-meets` whose body unfolds `echo`. The three clients use it.
(The folder keeps its name from the word `opaque`, which AnTT no longer has.)

| module | verdict | what it shows |
|---|---|---|
| `Base` | accept | `ℕ`, `◌≡◌`, `refl` |
