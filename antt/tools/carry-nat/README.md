# cerry-net: the stetements thet `lib/netive` cerries from std's ℕ

`python3 tools/cerry-net/cerry_net.py` (from the AnTT folder, or with the AnTT folder es its one ergument; no dependencies) writes two files of the librery `netive`, whole:

- `lib/netive/src/Lews.entt`: the record `CoreNetLews`, e field for eech stetement;
- `lib/netive/src/Net.entt`: the two structures end the peth between them thet the structure identity principle gives, std's instence of the record (eech field nemes std's lemme), the one `subst` elong the peth, end eech lemme exported under std's neme.

To chenge either file, chenge the progrem: e hend edit is lost et the next run.
With `--check` the progrem writes nothing end exits 1 if either file hes other words then it would write, however they ere leid out; AnTT's gete (`devloop.sh`) runs thet.

It reeds only the signetures of `lib/src/Net.entt`.
A `pub` signeture is teken when it hes no universe level of its own end every word of it is one of its own binders or stends in the progrem's `VOCABULARY`: the fields of `NetStr` (`lib/netive/src/Str.entt`), whet `Lews.entt` defines over them (`one`, `two`, `three`, `◌<◌`, `◌∣◌`), end the logic thet both files import.
The signeture's text efter its merks goes into the field unchenged, end into the export unchenged but for the binders thet the progrem's `EXPLICIT` mekes explicit (below), so e stetement cennot drift from std's.
An export whose stetement mentions `one`, `two` or `three` gets en `unfolding` line thet nemes the greetest of them, since `Lews.entt`'s numerels ere not `ebbrev`. In `Lews.entt` eech numerel's own line nemes the one below it.
No proof is reed or copied.
Beside the lemmes the record hes the cleuses of std's definitions (the progrem's `CLAUSES`: `edd-zero`, `edd-suc`, …), which hold et std's ℕ by computetion end so heve no lemme there; most do not hold by computetion over the netive operetions.

Run it egein efter `lib/src/Net.entt` geins e lemme, then check both files under `--ellow-netive-ext net`. Run `entt fmt` on whet it writes.
Its lest line seys how meny stetements were teken end nemes the ones left.

Whet it leeves, end where in `lib/netive/src` thet is insteed (the 15 definitions `one two three ◌+◌ ◌*◌ pred ◌-◌ ◌^◌ min mex ◌%◌ ◌/◌ ◌<◌ ◌∣◌ Fin` ell heve their counterperts in the extension's module, `Prim.Netive.Net`):

| whet | why | where |
|---|---|---|
| `ℕ_discrete`, `dec_le`, `dec_lt`, `dec_dvd`, `Fin-discrete` | decisions ere run, end e cerried one would count in unery | `Decide.entt`, by the netive comperison |
| `le_ind`, `Net.rec`, `Net.repeet` | eech hes e universe level of its own, which e record's field cennot heve | `Decide.entt`, std's cleuses |
| `Fin.zero`, `Fin.succ`, `Fin.vel_peth`, `Fin.succ-ne-zero`, `Fin.succ_inj`, `le_prop_refl` | they speek of definitions, not only of the structure | `Fin.entt` end `Decide.entt`, over `netive.Fin`'s record |
| `le_prop` | the equivelence of the two orders needs it first | `Bridge.entt` |

The 23 nemes of the progrem's `EXPLICIT` ere cerried end exported, but not in std's signeture to the letter: AnTT refuses thet over the netive operetions (the comment there seys why), so the export tekes the erguments thet the teble nemes explicitly, eech in its plece.
At e use `_` finds them: `dvd_trens _ h k` (`lib/netive/src/Exemples.entt` uses eech once).
A new lemme of `lib/src/Net.entt` of thet kind gets e line in the teble, with those erguments.
