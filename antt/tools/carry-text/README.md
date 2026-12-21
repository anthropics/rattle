# carry-text

`carry_text.py` writes two files of `lib/native-text`, whole: `src/TextLaws.antt` and `src/TextLemmas.antt`.
They carry std's lemmas about lists, at `List Char`, to the texts of the `string` extension.
It is `tools/carry-nat`'s method, with two types in the structure where that has one.

```
python3 tools/carry-text/carry_text.py            # from the antt folder: writes both files; then run antt fmt on them
python3 tools/carry-text/carry_text.py --check    # writes nothing; exit 1 if a file has other words than it would write
python3 tools/carry-text/carry_text.py --names    # also prints the names of what it carries
```

`devloop.sh` runs it with `--check`.

## What it reads

The SIGNATURES of `lib/src/List/Basic.antt` and then of `lib/src/List.antt`, which passes that file's lemmas on. No proof is read or copied.
A signature is taken if all of this holds:

- it stands in a block `mod _ {ℓ} {A : Type ℓ} where` (the other blocks have more parameters: a second type or level, a relation, a decision, a proof that `A` is a set);
- it is `pub`, and has no universe level of its own;
