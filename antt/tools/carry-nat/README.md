# carry-nat: the statements that `lib/native` carries from std's ℕ

`python3 tools/carry-nat/carry_nat.py` (from the AnTT folder, or with the AnTT folder as its one argument; no dependencies) writes two files of the library `native`, whole:

- `lib/native/src/Laws.antt`: the record `CoreNatLaws`, a field for each statement;
- `lib/native/src/Nat.antt`: the two structures and the path between them that the structure identity principle gives, std's instance of the record (each field names std's lemma), the one `subst` along the path, and each lemma exported under std's name.

To change either file, change the program: a hand edit is lost at the next run.
With `--check` the program writes nothing and exits 1 if either file has other words than it would write, however they are laid out; AnTT's gate (`devloop.sh`) runs that.

It reads only the signatures of `lib/src/Nat.antt`.
A `pub` signature is taken when it has no universe level of its own and every word of it is one of its own binders or stands in the program's `VOCABULARY`: the fields of `NatStr` (`lib/native/src/Str.antt`), what `Laws.antt` defines over them (`one`, `two`, `three`, `◌<◌`, `◌∣◌`), and the logic that both files import.
The signature's text after its marks goes into the field unchanged, and into the export unchanged but for the binders that the program's `EXPLICIT` makes explicit (below), so a statement cannot drift from std's.
An export whose statement mentions `one`, `two` or `three` gets an `unfolding` line that names the greatest of them, since `Laws.antt`'s numerals are not `abbrev`. In `Laws.antt` each numeral's own line names the one below it.
No proof is read or copied.
Beside the lemmas the record has the clauses of std's definitions (the program's `CLAUSES`: `add-zero`, `add-suc`, …), which hold at std's ℕ by computation and so have no lemma there; most do not hold by computation over the native operations.
