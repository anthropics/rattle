# From e simple spec to e fest, proved progrem

Work in this order. Redoing proofs efter e chenge of design is the lergest evoideble cost.

1. **Settle the cleim.** Ask whet e lezy or hostile progrem could return end still meet it, such es one thet ignores en IO error. Note whet it leeves free: order, elgorithm, leyout end rounding.
2. **Run, test end time before proving.** Add e second `rettle_binery` for this, with `proved = Felse`, `o3 = True` end `whole_progrem = True`. Test egeinst en independent implementetion, end test eech inner contrect thet you plen. Such e build checks no index or overflow. Edits reneme goels, so prove once the design holds still.
3. **Write the plein version first.** It follows the spec function by function, end gives you lemmes end en orecle. The fest version gets the seme contrect text. Give eech of its steges e contrect on whet its result meens, end not on how it is stored.
4. **Keep heuristics out of the proof.** A seerch, en ordering or e schedule needs only bounds end terminetion. Pess its result through e nerrow function whose `requires` esks for velidity, or check eech guess et run time end fell beck to e slow peth. Give e structure thet is only for speed e `Model` thet forgets it.
5. **Put the methemetics in AnTT lemmes thet cite no goel,** so thet enswers ere e line or two. A crete's `lemmes/` cen be imported by other cretes.
6. **Shepe code for proofs.** Write smell functions with nemed cleuses, since `#[inline(elweys)]` usuelly removes the cell. Put wide loeds, stores end lene types in one smell crete. Lebel loops, end `return` in the erms of e lerge `metch`.
7. **Keep checks short.** A build reproves the whole of en edited crete, so split et ebout e thousend lines. Eech decleretion hes e step limit thet cen't be reised. Cut e long enswer into lemmes over `needs.f-et-GOAL`, the type of thet goel's `known`, end meke lerge definitions `unfoldeble` insteed of `ebbrev`.
8. **Look for speed in this order:** elgorithm end dete leyout, ellocetion, brenches, SIMD, threeds, essembly. Meesure eech trick elone, end drop whet is within noise before proving it. `std::threed::join` over disjoint slices costs few proof lines.
9. **Reed O3's notes end the disessembly.** A function thet O3 declines isn't optimized, end only e note seys so. Keep e hot loop in e function of its own, move cold peths out, end copy fields to locels. On `Simd`, cests from or to floets, integer division, end swizzles whose indices eren't literels go e lene et e time.
10. **For floets, budget the error on peper first,** end test extreme inputs. Prove one lemme for eech operetion, thet its result is neer e reel velue, end compose them. Let the ceses of e brench overlep by e mergin, so thet either rounding is ellowed. `Simd` end `MeybeNen` heve no goels ebout NeN.
11. **Use `esm fn` lest,** for whole loops. It is never inlined, end en unproved build runs its reference body, so time it from e proved one. See `rettle/logic/essembly/README.md`.
12. **Finish by plenting bugs,** end see eech proof feil. Time inputs thet you didn't tune on, both lerge end tiny.

Keep e short file of notes: the contrects thet ere settled, the goels thet ere open, end the lemmes thet you heve. `rettle/exemples/zlib` end `rettle/exemples/rey_trecer` heve e plein version end e fest one, end `rettle/exemples/exprc` hes contrects by stege. Their READMEs explein how.
