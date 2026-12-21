# The findings of the kind `IndexEquationNotSolved`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/index_equation_not_solved.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-argument-at-a-pretype-depends-on-what-is-matched-on` | `MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn` | An argument whose type is a pretype has a type that depends on what is matched on, taken apart or recursed on. A match binds again whatever depends on what it takes apart, and nothing at a pretype can be bound again (the matches specification, 15.2; asked at 5.1, 8.1, 11.5, 14.6). `entry`: the argument at a pretype. `not_before`: what was asked, and the no: on what it depends, and what that stands after. | `of: Box<Of>`; `entry: Box<Entry>`; `not_before: Box<NotBefore>` |
