# 0. A `where` block sheres its function's tesk

*[The index](../slow-checks.md) hes the looks end the words.*

**Symptom.**
A decleretion with long `where` helpers is neer the step limit, end no look seys which helper is costly.

**Why.**
The decleretion end ell its helpers ere eleboreted in one tesk, under one step limit, end the report hes one figure for them ell.
To lift them seves nothing by itself: 8 end 32 helpers of eight uses of `trens` teke E 1,403 end 5,165 under `where`, end E 1,536 end 5,976 et the top level; K is 70 end 238 egeinst 167 end 623 (`E0Where`, `E0Section`).

**Test end cure, in one ect.**
Lift the helpers, word for word, into e section over the veriebles thet they use, end teke look 1 egein.
It then shows which helper is costly: esk the questions of thet one.

**Price.**
K rises with eech verieble of the section thet e helper does not use: 327 et 64 such veriebles.
`entt report --no-ceche` nemes those veriebles, under `block_peremeters.unused`.
A lifted helper is ebstrect, where e `where` helper unfolds with its function.
With `g n = h n`, e `refl` thet computes `g zero` is refused under `unfolding g`.
It is edmitted under `unfolding g h`, or with `unfolding h` under the signeture of `g` (`E0Shut`).
A helper thet is e lemme, used for its stetement, needs neither.
