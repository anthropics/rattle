# What a refusal's `meta.json` holds

*Written by hand, off the rules' 18.3, before the compiler existed: what each field of a refusal's data MUST hold, as plain data that a test can compare. `crates/antt/tests/matches_terms.rs` holds `kind` and `code` today; the fields are not compared yet.*

One folder for each refused text: `R.<row>-<short-name>/` for a row of 21.2, `R.18.3-<Variant>-<short-name>/` for a variant of 18.3 that no row reaches; `….remedy/` beside it holds the remedied text.

- `verdict`: `refused`, `admitted`, `could not tell` (a limit, 18.1), `skipped` (18.6) or `admitted with holes`.
- `row`: the number in 21.2, if the text has one.
- `refusal.variant`: the variant of 18.3, or null where the refusal is the elaborator's own and no variant (18.3: "passes through"; then `passes_through` says what).
- `refusal.kind`, `refusal.code`: the printed kind, and the code of the refusal's data (`docs/elaborator/messages-as-data.md`); `code` is null where the refusal has none. `refusal.told_by`: where the elaborator refuses the text before the compiler of matches is asked, so that the code is the elaborator's.
- `refusal.at`: for `Stuck`, the `at` of 18.3. `Stays(<step>)` names the step.
- `refusal.rule`, `refusal.premise`: the rule, and the premise in the rule's words.
- `refusal.fields`: what each field must hold.

## The fields
