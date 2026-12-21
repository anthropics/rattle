# sketch-sweep

`sweep.py` makes each clause of AnTT's accept fixtures a hole in turn, and runs two builds of AnTT on every text so made: the build before a change (the base) and the build with it (the head).
Its last line says how many of these sketches end differently on the two builds, names them, and says what they cost in steps.

## What it is for

AnTT's user works by sketches: a declaration that still holds a hole `?`, checked with `--allow-holes`, and filled in piece by piece.
The fixtures, `lib` and the ports are nearly all finished text, so the gate (`./devloop.sh`) says little about what a change does to a sketch.
This tool makes several thousand sketches out of texts that AnTT accepts, so each is a sketch of something right.
About a quarter of them end in `rejected:user` on both builds: not the declaration with the hole is refused, but another one that needs the clause that is gone, such as a test by `refl`.
They are compared like the rest.

**Its first finding.**
A change to which variables a hole lists passed its author's test sets and a comparison over all finished text.
The sweep then showed that four right sketches went from `accepted:with-holes`, at under a million steps, to `step-limit`, at fifty million (with 8 GB they run out of memory first), and that a new debug assertion failed on eight others.
That change did not land as it was.
The four, which AnTT accepts with their holes:
`clauses/AShortChainIsWrittenOutInACompiledCase:30`, `clauses/ASolutionMetOnceIsWrittenOutInACompiledCase:25`, `clauses/ACompiledCaseIsCutOnceTheSharedSolutionThatItNamesIs:37` and `hits/IndexedRecursionBeneathCircles:58`.

## When to run it

Run it on a change to the elaborator, the clause compiler or the unifier (`crates/antt-elab`), beside the gate or after the landing.
It is a reminder, not a gate: no landing waits for it, and the gate runs only `--cases`, which takes a few seconds and needs no antt.
To meet debug assertions, run it once more with two builds that have them on.

## How to run it

```
python3 tools/sketch-sweep/sweep.py --base PROGRAM --head PROGRAM --work DIR --jobs 12
python3 tools/sketch-sweep/sweep.py --cases
```

Both programs are builds of AnTT; build them alike (two release builds, or two with debug assertions).
Everything is written under `DIR`, which must lie outside the tree.
A run first empties `DIR/sketches` and `DIR/out`.
A run that cannot begin, as after a mistyped `--head`, leaves them as they were and writes only `DIR/out/line.txt`.
A whole sweep of two release builds takes one to four minutes with 12 jobs on a calm machine, and about ten on a busy one.

| option | meaning |
|---|---|
| `--tree TREE` | the AnTT tree whose texts are swept, which is only read; default: the one that holds this tool |
| `--jobs N` | how many sketches are worked on at a time; one program runs for each (default 4) |
| `--only GLOB` | only the texts whose path below `TREE` fits the pattern, as in `'*/hits/*'` |
| `--every K` | only every K-th sketch: a quick sample |
| `--text PATH` | one more text, by its path below `TREE`, as in `lib/src/Nat.antt`; once for each; `--only` applies to it too |
| `--timeout S` | how many seconds one run of a program may take (default 600) |
| `--memory GB` | how much address space one run of a program may take (default 8) |
| `--words` | compare the goals' and obligations' whole records too, not only how many there are |

What a run does:

1. It lists the `.antt` files under `TREE/fixtures/surface/accept`, and the texts that `--text` names.
2. It finds each text's clauses, and makes one sketch for each: the text with that clause's right-hand side replaced by `?`.
3. It writes each sketch to a folder of its own under `DIR/sketches`, as a project that AnTT can check.
   A text that imports nothing but `Prim`, as every accept fixture with a clause does, becomes `Lib.antt` beside a project file of its own.
   Any other text is replaced in a copy of its whole project, which shares the tree's files by hard links.
4. It runs `PROGRAM report --no-cache --allow-holes FILE` there, first the base, then the head.
   Each run has the time of `--timeout` and the address space of `--memory`.
   A declaration that meets that bound is refused for want of memory, where an author, who has no such bound, may see `step-limit` or an ordinary refusal.
   The verdict is then `out-of-memory`, unless something else is wrong with the text too.
   With `--no-cache` a text's imports are elaborated again for each sketch, so a text deep in `lib` or a port is slow.
5. It compares the two reports, writes a row to `DIR/out/rows.tsv`, and keeps the folder under `DIR/out/differs` if they differ.

## Several holes at once

```
python3 tools/sketch-sweep/multi.py --base PROGRAM --head PROGRAM --work DIR --jobs 12
```

`multi.py` is `sweep.py` with another maker of sketches: two and three clauses of a text are made holes at once (clauses i and i+1; i and i+2; all three), in the texts that mention a dimension.
A sketch is named `FILE:N`, where N is ten times the line of its first clause, plus 0, 1 or 2 for which clauses go with it. Some 10,700 sketches of 309 texts; about four minutes with 12 jobs.

**What it can see that `sweep.py` cannot.**
With one hole and all else right, at most one open thing stands in any comparison, and a helper with a hole is the only thing wrong with what rests on it.
So a change to what AnTT does once it has MET something open (goes on, waits, gives up) is hardly tried.
With several holes, two open things meet in one comparison, and a helper that does not compute stands beside a hole in the function that calls it.
Its first finding: a second look at a face that went on past what is open passed 8,361 sketches with one hole, 951 of which reached it, and refused 7 of these 10,695 that had stood.

**Ask of either sweep what reaches the code that was changed.**
`alike` from a sketch that never comes there says nothing. Count it: a line written to a file from the changed place, in a build of its own.

## How a clause is found

`antt report` gives each declaration's place in the text, but not its clauses'.
So the tool reads the text by layout and brackets, with the reader that `tools/paste-back/paste_back.py` has for this (`outline`), not with AnTT's parser.

- A definition is a signature, `name : type`, with or without `pub`, `abbrev` or `unfoldable` in front.
  Its clauses are the items that follow it at its indentation and hold a `=` outside every bracket.
- Definitions are found in the file itself and in `mod _`, `mutual` and `where` blocks, at any depth.
- A definition of one clause counts like any other.
- The right-hand side runs from the `=` to the clause's end, or to its `where`.
  If it takes several lines, they all go.
  The `where` block stays.

No sketch is made of:

- a clause whose right-hand side is a hole already;
