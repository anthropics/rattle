






# Library fixture `unfolding` — texts written against rules for what conversion unfolds first
## Modules that import one another
## What each text guards
- `crates/antt/tests/what_conversion_unfolds_first_cost.rs` holds their steps.
- The fixture gate holds that every module is admitted at the default limit.
```
```text
Base ← Lib, Fun3, Fun4        (Lib: an alias and a wrapper over it; Fun3, Fun4: one function under two names)
Base, Lib, Fun3 ← UsesFun3    (likewise UsesFun4, UsesFunLifted)
Base, PickF, PickQ ← PickUses
Base, Tall1, Tall2 ← PickQ
Base, Tall2 ← FunLifted       (the same function, with a `use` line that nothing uses)
Base, Tall3 ← PickF           (the line for Tall3 is one that nothing uses)
Each module's header says it in full. (A wrapper here holds a `let` so that the rule tried did not take it for an alias.)
later and compares again. Other rules have been tried in its place, and each text here was written to make one of
Tall1 ← Tall2
Tall1, Tall2 ← Tall3
them lose: it is cheap under the rule above, and dear or refused under that one. Which rules, what each text cost under
them.
Where conversion meets two folded applications of two different definitions, it unfolds the one that was admitted
| ABodyOfSixtyFourNodesIsNoCliff with ABodyOfSixtyFiveNodesIsNoCliff | the size of a body that is never opened decides nothing |
| AConstructorsWrapperKeepsTheTurnFromItsArgument | the same of an alias and a later definition that does not rest on it |
| AHeadBehindAWrapperIsNotMetTooSoon | two sides are not taken to meet at a head that stands behind a wrapper, where the arguments would be compared first |
| AnAliasKeepsTheTurnFromItsArgument, ANotationKeepsTheTurnFromItsArgument | a definition that rests on an alias unfolds before it, so the two sides meet at the alias, folded; the alias is not opened first, which would set its argument's head against the other side |
| AnObjectMapMeetsItsFunctorFolded, AWideObjectMapMeetsItsFunctorFolded, AnAliasThatUsesItsVariableSixTimesIsMetFolded, TwentyComparisonsOfAnObjectMapWithItsFunctor, AnAliasThatUsesItsVariableSixtyTimesIsMetFolded | an alias that uses its variable several times is met folded and its argument compared once |
| modules | what must stay so |
| PickUses, with PickF and PickQ | a `use` line that nothing uses raises no module: with PickF's line counted, `uses` would have another body, and taking the line off would move it (`crates/antt/tests/unused_oracle.rs`) |
| TheSideThatNeedNotUnfoldStaysFolded | the side that need not unfold is not run |
| UsesFun3, UsesFun4, UsesFunLifted | neither a module's name nor a `use` line that nothing uses decides anything |
|---|---|
