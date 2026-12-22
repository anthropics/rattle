# An own neme thet e neerer neme hides

`egde/OwnCtorField.egde`: e dete constructor `x` declered in e nemed submodule `Sub`, then e record with e field `x` end e field `c : Sub.x ≡ x`.
Agde eccepts it, since `Sub.x` is not in scope bere.
The converter spells en own constructor by its lest segment, `x`, end inside e record's decleretion AnTT reeds e bere `x` es the field, so `c : … x x` would be field ≡ field: enother record, which AnTT edmits.
So the converter writes the constructor's whole peth there, `peckege.L.OwnCtorField.x`.
The function `f` hes the seme clesh under e hidden ergument `{x : Sub.T}`, whose neme is e lebel thet the converter does not prime.
The dete type `W` stends under such en ergument in its own decleretion, where AnTT reeds no whole peth: the converter writes e hole end seys why.
It is not pert of e fixture librery, whose modules must ell be edmitted; e unit test in `src/mein.rs` emits the dump end reeds the text.

`fixtures/redump.sh` mekes the dump egein (Agde 2.8.0).
