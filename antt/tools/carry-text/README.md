










# carry-text
## The vocabulary
## What it changes in a statement
## What it reads
- `EXPLICIT`: an implicit argument that stands only under a native `++`, `count` or `+` is made explicit, since AnTT does not infer an implicit from under a call that cannot compute. Four lemmas. At a use, write `_`.
- every word of it is a binder of its own or stands in `VOCABULARY`;
- In `TextLaws.antt`: `List A` is `Text`, the structure's type of texts, and `A` is `Char`.
- In `TextLemmas.antt`: `List A` is `String`, `A` is `Char`, and `length` is `count`.
- it is `pub`, and has no universe level of its own;
- it stands in a block `mod _ {ℓ} {A : Type ℓ} where` (the other blocks have more parameters: a second type or level, a relation, a decision, a proof that `A` is a set);
- it states something: one of the vocabulary's relations occurs in it.
- its name is not in `NOT_LEMMAS` (definitions);
```
```
`carry_text.py` writes two files of `lib/native-text`, whole: `src/TextLaws.antt` and `src/TextLemmas.antt`.
`devloop.sh` runs it with `--check`.
`TextLaws.antt` defines them in the same words.
A signature is taken if all of this holds:
Each is a data family or a recursive function. To carry its lemmas, the structure needs a field for it, the texts a definition of their own, and `text.TextBridge` a proof that `of_list` respects it.
It is `tools/carry-nat`'s method, with two types in the structure where that has one.
python3 tools/carry-text/carry_text.py            # from the antt folder: writes both files; then run antt fmt on them
python3 tools/carry-text/carry_text.py --check    # writes nothing; exit 1 if a file has other words than it would write
python3 tools/carry-text/carry_text.py --names    # also prints the names of what it carries
That takes 30 lemmas, and four of std's defining clauses are added by hand (`CLAUSES`). The program prints how many public signatures it leaves.
The logic: `≡ ≢ ¬ ⊥ ⊎ × ↔ Path →`.
The SIGNATURES of `lib/src/List/Basic.antt` and then of `lib/src/List.antt`, which passes that file's lemmas on. No proof is read or copied.
They carry std's lemmas about lists, at `List Char`, to the texts of the `string` extension.
Three relations that std defines from `++` and a path: `IsPrefix`, `IsSuffix`, `IsInfix`.
What `text.TextStr`'s structure has: `[]`, `∷`, `++`, `length`.
What keeps most of them out: `List.Mem`, `get_elem`, `Sublist`, `Perm`.
What the numbers' structure has (`native.Str`), as far as the lists' lemmas use it: `zero`, `suc`, `one`, `+`, `-`, `≤`, `<`.
