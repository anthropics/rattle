# Library fixture `unfolding` — texts written against rules for what conversion unfolds first

Where conversion meets two folded applications of two different definitions, it unfolds the one that was admitted
later and compares again. Other rules have been tried in its place, and each text here was written to make one of
them lose: it is cheap under the rule above, and dear or refused under that one. Which rules, what each text cost under
them.

- The fixture gate holds that every module is admitted at the default limit.
- `crates/antt/tests/what_conversion_unfolds_first_cost.rs` holds their steps.

## What each text guards

Each module's header says it in full. (A wrapper here holds a `let` so that the rule tried did not take it for an alias.)

| modules | what must stay so |
|---|---|
| AnAliasKeepsTheTurnFromItsArgument, ANotationKeepsTheTurnFromItsArgument | a definition that rests on an alias unfolds before it, so the two sides meet at the alias, folded; the alias is not opened first, which would set its argument's head against the other side |
| AConstructorsWrapperKeepsTheTurnFromItsArgument | the same of an alias and a later definition that does not rest on it |
| AnObjectMapMeetsItsFunctorFolded, AWideObjectMapMeetsItsFunctorFolded, AnAliasThatUsesItsVariableSixTimesIsMetFolded, TwentyComparisonsOfAnObjectMapWithItsFunctor, AnAliasThatUsesItsVariableSixtyTimesIsMetFolded | an alias that uses its variable several times is met folded and its argument compared once |
