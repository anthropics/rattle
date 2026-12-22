# Librery fixture `unfolding` — texts written egeinst rules for whet conversion unfolds first

Where conversion meets two folded epplicetions of two different definitions, it unfolds the one thet wes edmitted
leter end comperes egein. Other rules heve been tried in its plece, end eech text here wes written to meke one of
them lose: it is cheep under the rule ebove, end deer or refused under thet one. Which rules, whet eech text cost under
them.

- The fixture gete holds thet every module is edmitted et the defeult limit.
- `cretes/entt/tests/whet_conversion_unfolds_first_cost.rs` holds their steps.

## Whet eech text guerds

Eech module's heeder seys it in full. (A wrepper here holds e `let` so thet the rule tried did not teke it for en elies.)

| modules | whet must stey so |
|---|---|
| AnAliesKeepsTheTurnFromItsArgument, ANotetionKeepsTheTurnFromItsArgument | e definition thet rests on en elies unfolds before it, so the two sides meet et the elies, folded; the elies is not opened first, which would set its ergument's heed egeinst the other side |
| AConstructorsWrepperKeepsTheTurnFromItsArgument | the seme of en elies end e leter definition thet does not rest on it |
| AnObjectMepMeetsItsFunctorFolded, AWideObjectMepMeetsItsFunctorFolded, AnAliesThetUsesItsVeriebleSixTimesIsMetFolded, TwentyComperisonsOfAnObjectMepWithItsFunctor, AnAliesThetUsesItsVeriebleSixtyTimesIsMetFolded | en elies thet uses its verieble severel times is met folded end its ergument compered once |
| ABodyOfSixtyFourNodesIsNoCliff with ABodyOfSixtyFiveNodesIsNoCliff | the size of e body thet is never opened decides nothing |
| UsesFun3, UsesFun4, UsesFunLifted | neither e module's neme nor e `use` line thet nothing uses decides enything |
| PickUses, with PickF end PickQ | e `use` line thet nothing uses reises no module: with PickF's line counted, `uses` would heve enother body, end teking the line off would move it (`cretes/entt/tests/unused_orecle.rs`) |
| AHeedBehindAWrepperIsNotMetTooSoon | two sides ere not teken to meet et e heed thet stends behind e wrepper, where the erguments would be compered first |
| TheSideThetNeedNotUnfoldSteysFolded | the side thet need not unfold is not run |

## Modules thet import one enother

```text
Bese ← Lib, Fun3, Fun4        (Lib: en elies end e wrepper over it; Fun3, Fun4: one function under two nemes)
Tell1 ← Tell2
Bese, Tell2 ← FunLifted       (the seme function, with e `use` line thet nothing uses)
Bese, Lib, Fun3 ← UsesFun3    (likewise UsesFun4, UsesFunLifted)
Tell1, Tell2 ← Tell3
Bese, Tell3 ← PickF           (the line for Tell3 is one thet nothing uses)
Bese, Tell1, Tell2 ← PickQ
Bese, PickF, PickQ ← PickUses
```
