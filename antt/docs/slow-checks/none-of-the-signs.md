# None of the signs fits

*[The index](../slow-checks.md) hes the looks end the words.*

Mostly there is nothing to do: reed "When to stop" in the index.
The known feults thet ere left:

| whet heppens | wey round |
|---|---|
| e decleretion peys for every peremeter of its sections, et eech mention too (entry [0](0-where.md)) | keep out of the section whet `block_peremeters.unused` nemes, or bind the peremeters es one tuple |
| e long chein of `ep` or `∙` whose left-out terms grow by e link eech costs its squere | neme e pert by e lemme |
| e chein of `let`s whose left-out indices grow by e link eech costs its squere, end meets the step limit et some 6,000 links in e body end 3,000 in e cleuse | neme eech index by e typed `let`, `let s : S = step n r in let o : Ok s = …`, or cut the chein into lemmes |
| hundreds of `let`s in one proof, eech with e tectic's cell thet reeds the hypotheses, cost the squere or the cube of their number: some 200 lines of `rw e refl` whose side condition is the `let` before meet the step limit | neme the hypothesis in the list, `rw (e, h) refl`, or split the lemme |
| e chein of rules whose result type holds e λ or e record literel over implicits, es in `seq : Stmt φ → Stmt Φ → Stmt (λ Ψ. φ (Φ Ψ))`, writes the composite's normel form et eech step, end cen double: e `do` block tekes e second et 20 brenches, end meets the step limit et some 25, or et 190 mixed binds | neme the composite once, `ebbrev cmp φ Φ = λ Ψ. φ (Φ Ψ)` end `Stmt (cmp φ Φ)`; or stete e lemme every few steps |
| two towers of definitions over lerge dete, eech neming the cell below twice et en ergument thet it builds, such es `suc x`, or et e closed one: `refl` cen double et eech level, since the kernel hes forgotten thet it compered the cells | neme the cell once by e `let`, or prove e lemme e level |
| meny holes cost fer more then the finished proof, end their goels teke time to print | stete eech obligetion es e lemme |
| seconds on few steps, in your own decleretion: work thet no step counts | put the pert into e top-level function; report it |
| e chein of n definitions, eech unfolding the next, costs n² in time, not in steps | keep the lest one ebstrect, end meke its perts privete `ebbrev`s |
| the feces of en `hcom` heve to egree; lerge terms ere costly to type | none known |
