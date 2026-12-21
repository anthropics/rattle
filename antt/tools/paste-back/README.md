# paste-back

`paste_back.py` pastes what AnTT prints back into the text, at the place where AnTT printed it, and counts what AnTT then refuses.
Its docstring lists its commands and options.
It needs Python 3.10 or later.

## Why

AnTT's user is an agent, which pastes what a goal or a refusal shows back into its text.
A print that can't be read back is bad.
Thirteen known faults had that harm ("a print that can't be read back"), eight of them about names.
This tool is the measure for their cures: run it before a change and after it, and `compare` the two runs.

## How to run it

```
python3 tools/paste-back/paste_back.py --antt PROGRAM --tree . --out OUT --jobs 12 signatures goals refusals commands advice lines sentences
python3 tools/paste-back/paste_back.py compare before/rows.jsonl after/rows.jsonl
```

PROGRAM is a release build of AnTT.
OUT must lie outside the tree, and on the same file system if the copies are to be hard links.
The run prints a summary, and leaves it in `OUT/summary.txt` beside `OUT/rows.jsonl`.
Its exit status is 3, and the summary says "THE RUN IS NOT WHOLE", if somewhere AnTT gave no report (it crashed, or did not end within `--seconds`) or the tool failed on a file.
For a consumer's texts, `--tree` is a folder that holds the consumer's project and every library that its project file names, and `--project` is the project's folder below it. `refusals` and `sentences` also want a folder of refused texts, `--rejects`, inside a project: for a consumer that has none, name a folder of its project that does not exist, `--rejects PROJECT/none`.
`refused ROWS.jsonl` prints the rows that AnTT refused, the harness's own faults among them, and `rows ROWS.jsonl` prints all.
With `--no-texts` the rows have no print, no message, no variable's name, no `beside`, no `asks`, no `written` and no `stood`, for a consumer whose texts may not leave the machine.
Files' and definitions' names stay, and so does `kind`, which holds this tool's words and the names of AnTT's kinds alone.

At 12 jobs, all three makers over `lib`, the three ports and the reject fixtures (552 and 565 files) took 9 to 15 minutes, as the machine was loaded.
Of that, signatures took 42 seconds and refusals half a minute.
Signatures and goals over Rattle's logic took 18 minutes.
That was before the tool made a hole again by itself (below).
With that step, goals alone took 45 minutes over `lib` and the ports and 64 minutes over Rattle's logic, side by side at 12 jobs each, on a machine of 76 processors whose load was 100 to 220.
`--most 6` or `--only Data/Finset` makes a quicker run for a first look.
`--as-written` leaves each clause's left-hand side as it is ("What a check is", the last paragraph on `goals`): that is the text that an author has, and more of its prints mention a variable "(not in scope)".
`--alone` makes each hole of the maker `goals` as its file's only hole ("A hole alone in its file", below). It is slow: one file of the cubical port with 112 holes took a minute at 8 jobs, of which one job worked; a script that made the same holes one by one took 41 minutes at 4 jobs for the 25,232 goal holes of `lib` and the cubical port. It is meant for a night's run, or with `--only` for the files at hand.
`--places LIST` makes only the holes of LIST, each as with `--alone`; `--most` has no effect. LIST holds rows of an earlier run over the same texts: a hole is known by its `file`, `span` and `declaration`, and the rows' other fields are not read. So a run over everything can be made once, and the holes that matter (those with a long goal, say) made again under each new build. A file's listed holes go in lots of eight, each a job of its own. If a listed hole stands at no place of the text, or in another definition, the list was made for another text: its lot has one row that says so, and the run is not whole (exit status 3). A list that names a file which the projects do not have is refused at once. LIST is read before anything is deleted, so it may be `OUT/rows.jsonl` itself, which the run then replaces.
With `--places`, `--beside OTHER` gives each hole to a second program too. A worker asks both programs for their report of the text with the one hole in it, one right after the other, and they go first by turns; only then does it paste what each showed. OTHER has its own copies and cache, and its rows and summary are left in `OUT/beside`. `compare OUT/rows.jsonl OUT/beside/rows.jsonl` then also tells lengths, steps and seconds ("How a comparison is read").
Once it has found files to work on, a run deletes `OUT/work`, `OUT/rows.jsonl`, `OUT/summary.txt` and `OUT/beside`.
AnTT needs some 4 GB of address space to start, so a `ulimit -v` under that stops every call.

## What a check is

Each maker makes prints, pastes each back where it was printed, and writes one row for each print.

**signatures.**
After each definition of a file or of a `mod _` block the tool puts a copy of its signature, as the source writes it, with a hole for its body.
The hole's goal is the print, with the signature's leading implicit binders in front of it, each as the goal's context shows it.
Then the copy gets the print for its type and the definition's name for its body, with the levels and the leading implicit arguments written out.
It is admitted only if the print reads back as a type that the definition has.

**goals.**
The tool makes holes in real clauses: a clause's whole right-hand side, the body of a `λ`, the body of a `let`, a case of an `elim`, a parenthesized argument, and the last argument of an application.
It makes them in `where`-bound functions and in `mod _` blocks too.
Each hole's goal is a print, and so is the type in each line of its context whose variable is in scope.
Then the hole becomes a probe:

```
{! let c·0 : LINE 0 = x0 in let c·1 : LINE 1 = x1 in let hh : GOAL = ?q in hh !}
```

So AnTT reads each print at the very place, under the binders that are in force there.
It compares each line's type with its variable's, and the goal with the type that is expected there.
AnTT judges each probe of a declaration alone (`docs/elaborator/s4-bidirectional-rules.md` §4.7), so one refusal hides no other hole's verdict.
A refusal has a span, which says which print of the probe it is about; that print is taken out, and the rest is asked again.
Two holes of a definition that show the same context have its lines asked once.

*A goal laid out by shape.*
A long goal is printed over several lines, its computed form first, or its stated type where nothing computes (`by_shape` in the report).
That display is a print of its own, `shape`, beside the goal as stated.
It is pasted as `antt check` prints it, lines and all, in a probe of its own: `{! let hh : LINES = ?q in hh !}`.
Each line after the first is set further in by the column of the place, as an author would set it who pastes there.
A display that leaves something out holds `…`, and is marked so.
At the second hearing too it is asked by itself, apart from the goal as stated.
A hole that shows a display only when it is made by itself gets the row then.

*A text filled over lines.*
Where one line would be too wide, `antt check` prints two texts over several: a goal's type as stated, after `(computed from:` under its computed form (`stated_lines` in the report), and the type of a line of the context, behind `name : ` (`type_lines` in the line's entry).
Each is the one-line text with line breaks in it. The one line has its row, `goal` or `context`, but an author no longer sees it there.
So the lines are a print of their own, `stated-lines` or `context-lines`. They are pasted as `antt check` prints them, the later lines six columns in, or four, and then further in by the column of the place.
They stand where the one line stands, `let hh : LINES = ?q in hh` and `let c·0 : LINES = x0 in …`, and are held as it is. Their probes are their own, and are asked when every other print of the turn's holes has its verdict: so what is asked before them is what version 20 asked.
The row's `on_one_line` says how the same text stands on one line, in the words of `compare`: "read back", "not read back" or "not judged".
A refusal where the one line has read back is the line breaks' fault: the summary counts those in a line of its own.
Since version 23 a goal's normal form has such a row too, `unfolded-lines` (`unfolded_lines` in the report), beside the row `unfolded`. A value and a face's value that `antt check` prints over lines (`value_lines`, a face's `lines`) have no second row: the row `value` or `boundary` is pasted in those lines.
A list of one line is the one-line text, and has no row.
A hole that shows such lines only when it is made by itself gets the row then. If it shows them only beside other holes, the row is "not tried", in the words "nothing is printed".
A goal has its stated type in lines only under a computed form. So what holds of a second form holds of those lines ("What it cannot reach", "A second form as a hole shows it alone"): beside holes in other definitions a goal can lack the computed form, and with it the lines, that an author sees who makes one hole.
Over Rattle's logic (906 files, with debug assertions, 85 minutes at 10 jobs; `--most 6`, so a sample: at most six holes of a definition): all 996 stated types that were pasted in lines read back, and 1,353 of 1,359 context lines' types.
The other six hold blanks, and are refused on one line too, in the same words. So no refusal was the line breaks' fault.
Over `lib` and the three ports, with the same build and `--most 6`: all 306 stated types and all 550 context lines' types read back.
(Those runs asked a hole's lines after that hole's other prints, and not yet after the whole turn's. Over the 227 files of the control both forms give the same rows, byte for byte.)
*A control,* over 227 of the files of Rattle's logic: a wrapper dropped the middle word of the middle line from every such list in AnTT's reports, before the tool read them.
None of the 298 stated types and none of the 253 context lines' types then read back. Unspoiled, 298 and 247 do.

*A goal's second forms.*
The report gives up to two more forms of a goal's type: `computed`, the type computed only where something fires, and `goal.normal`, its normal form.
`antt check` prints one of them after the goal, on the same line if the two fit it: `(computed: …)` if there is one, and else `(unfolded: …)`. Under a display by shape it prints neither on that line.
Each is a print of its own here, `computed` or `unfolded`, and is pasted in a probe of its own, as a display by shape is. So an `unfolded` row of a goal that also has a computed form is a print of the report's, and none of `antt check`'s, unless the computed form is not shown whole.
Either is left out where it would read as the goal does. The computed form is also left out where it could not be made within the display's steps; why there is no normal form, the report says in `normal_note`.
A hole that shows a second form only when it is made by itself gets the row then.

*The rest of a goal's record.*
A goal shows more than types, and three more things are prints of their own here. Each has a probe of its own, which writes a type beside the print: the row's `beside`.

| `what` | the print | the probe | what a refusal says |
|---|---|---|---|
| `value` | what a defined entry of the context stands for, the `v` of `n ≔ v : T` | `let v·0 : (i· : 𝕀) → (T) [ i· = 0 ↦ n \| i· = 1 ↦ v ] = λ _. n in …` | The constant path at `n` ends in `v` only if the two convert. `BoundaryMismatch` at the `λ`: the value was read, as something else |
| `boundary` | what the filling has to be on each face, `i = 0 ↦ a \| i = 1 ↦ b` | `let hh : (GOAL) [ i = 0 ↦ a \| i = 1 ↦ b ] = ?q in hh` | What has that type is on each face what the print says, and AnTT holds that to what the place requires. `BoundaryMismatch`, wherever it stands: read as something else |
| `given` | what is assumed at the hole: the symbols of the definitions that unfold there, then a cofibration, `Υ f ∧ Υ {g, h} ∧ i = 0` | `unfold f g h in let gg : [ i = 0 ] → (GOAL) = [ i = 0 ↦ ?q ] in gg` | A partial element can be used only where its face holds. `TypeMismatch` at `in gg`: the face was read, and does not hold there. A symbol's NAME is what is pasted, after `unfold`: that it is read as a definition which may be unfolded there is all that is asked of it |

So a value is held to what it stands for, up to conversion, and not only to a type. A boundary is held so ON THE FACES THAT THE PRINT NAMES.
Every value and every boundary gets the second hearing too, whatever the first said: beside `?q` a face that the place does not require is held to nothing, and with the term put back it is held to the term.

*What these three do not see* (the prints of 13 files were corrupted before they were pasted):
- **A face that a boundary leaves out**: 685 of 685 prints with a face dropped still read back. Of faces that were added, 53 of 158 did, and 2 of 7 that were flipped. A wrong TERM on a named face is refused, unless it converts.
- **A symbol of a `given` line** is only read as the name of a definition that may be unfolded there: another such name passed 4,095 times of 4,836, and a conjunct that was dropped always. Nearly all `given` lines of `lib` and the ports are symbols alone (36,889 of 36,983), so the summary counts those with a cofibration apart. A cofibration is held: flipped 0 of 21, a face added 0 of 2,152.
- **A value in a pretype** (`plainly`) is held to its type alone: another value of that type passed 39 times of 39. The summary counts them apart.
If the type beside a print is itself marked, or mentions a variable that the text does not name, the row is "not tried": nothing would be learned of the print. So it is if the probe is refused and that type's own row, the goal's or the line's, is refused too: "the type beside it does not read back".
A boundary one of whose faces shows words in the place of a term ("the function's value where …") is "not tried", in the words "nothing is printed".
A `given` line with a symbol inside its cofibration, and not before it, is "not tried".
No path runs in a pretype. So a value whose type is one is asked again as `let v·0 : (T) = v in …`, held to its type alone, and its row has `plainly`.
A value is asked once for the holes of a definition that show the same context with the same values.
A hole that has to be made again by itself for one of these rows alone ("A hole by itself", below) is made in a later turn than the others, and gets no row of another kind for what it shows then: so the rows of the other kinds are what version 7 made.

*A hole by itself.*
As many holes are made at a time as do not stand inside one another, up to 24 in a definition (`--most`).
A hole takes away what the term there decided, so beside it another hole of its definition can show a blank.
With `dep : (n : ℕ) → Vec ℕ n → T` and a variable `k` in scope, the goal of `?b` in `dep ?a ?b` is `Vec ℕ (?0 k)`, where `?0` is the other hole; in `dep (suc k) ?b` it is `Vec ℕ (suc k)`.
Such a blank is this tool's doing, and a print that holds one says less than the hole would show alone.
So each hole with a print that holds `?N` is made once more, with no other hole in its definition.
(Until then the row is marked `?N`, or by another mark that the print holds: see "The verdicts".)
What the hole shows then replaces those prints, and is marked, pasted and judged like any other.
If AnTT refuses the hole by itself, the rows of those prints are "not tried".
The hole's other rows stay as they were.
Lines that holes show by themselves are not compared with one another, so one line can be asked for several holes.

*The second hearing.*
Many definitions of a file have holes at a time.
A definition with a hole does not compute, what the term at the hole decided stays open, and nothing with a hole is given to the kernel.
So the refused prints of each place, and every print that holds a blank, be it `?N` or the printer's own `_` (both below), are asked once more in a text without a hole: round brackets for the probe's, the term that stood there for `?q`, and no other change to the file.
The definition is then admitted, by the kernel too, or it is not, and the row's verdict is taken from that run.

*A blank that stays.*
Even by itself a hole takes away what the term there decided, so its goal can still hold `?N`.
AnTT reads `?0 k v` and, as a level, `?ℓ3` as it reads `_`, so such a print is pasted as it stands.
Beside the probe's own hole a blank may stay open without harm, so each such print gets the second hearing whatever the first said: there the definition is admitted only if every blank is decided.
"Read back" says less of such a print than of one with no blank: its words parse, their names are in scope, and some filling of the blanks fits.
A print that is one blank and nothing else says almost nothing: 149 of the 9,944 below are such.

*The printer's own blank.*
AnTT shows a stuck eliminator as the call of the function that it was compiled from, and writes `_` for an argument that the function never uses: `len ℕ _ xs`.
AnTT reads that `_` as a blank.
Nothing uses it, and often no type mentions it, so pasted back it can stay undetermined for ever.
Beside the probe's own hole that does no harm, so a print that holds one gets the second hearing too, whatever the first said.
So does a print whose probe writes a type beside it that holds one.
Where something decides the `_`, as the type of `v : Vec A n` does in `g _ v`, the print reads back; where nothing does, it is refused as `Unsolved`.
The other holes do not cause it, so no hole is made again for it.
The row's `underscores` counts them: each bare `_` that stands as a term, be it an argument, a field's value or the whole print.
Not counted are a binder (`λ _ x.`, `λ (_ : A).`, `(_ : A) → B`, `let _ : A = …`, a line's `(_. A)`, a tube's `φ ↦ _. t`), what stands before the `↦` of a case (`elim … [ con _ x ↦ … ]`), a name that holds the character (`◌∷◌`, `a_b`) and the variable `_@0`.
Nor is a `_` right before `…`: AnTT cuts a long print at a byte, so that `_` is most likely what is left of a name such as `◌∷◌`.
It cannot be told from an argument, but such a print is marked and never pasted.
They are told apart by this tool's own tokens and brackets, not by AnTT's parser.
56 of the 306,185 prints of a run over Rattle's logic held such a `_`, in 24 files.
24 of them are marked, for a `‹` that they also hold.
The other 32 (22 computed forms, 7 goals as stated, 3 unfolded forms) are refused as `Unsolved`.
In a run over `lib` and the ports none of 789,223 prints held one, so no verdict moves there.
In 11 more prints of the first run and 6 of the second a `_` stands right before a cut, and is not counted.
*A control:* a wrapper wrote `_` for the first argument of two made-up functions in AnTT's reports, before the tool read them.
The four prints of `walk _ v h k`, where `v : Tag n` decides the `_`, read back; the four of `depth _ k`, where nothing does, were refused as `Unsolved`.
AnTT itself printed no `_` that a later argument decides in the five made-up functions that were tried: it showed the argument, or left the eliminator as it is.

*A hole alone in its file* (`--alone`).
A definition with a hole does not compute. So beside holes in other definitions a goal, and above all its second forms, can be less computed than what an author sees who makes one hole ("What it cannot reach" has figures).
With `--alone` each hole is its file's only hole from the first, and none is made again. A print of it that still holds `?N` is pasted at once, and gets the second hearing.
Its rows have `only_hole`, and the summary has a line that says so.

Before any hole is made, each clause is made to bind the implicit arguments that it passes over, `f {a = a} x = …`, since nobody can paste a goal that mentions a variable "(not in scope)".
So the prints are those of that text, not quite the tree's.
A definition that AnTT refuses with those binders keeps its clauses; if the file stops with them, all its clauses stay.
With `--as-written` that step is left out, and the rows have `as_written`. Over `lib` and the ports, 8,118 of 180,360 goals as stated then mentioned such a variable, and 24,358 of 734,599 prints; with the step, 838 and 2,865.

**refusals.**
For each text under `fixtures/surface/reject` and each error in its report that has `expected` or `actual`, the text at the error's span gives way to a probe that holds the term.
Three things are held: the term parses, its names are in scope, and (since version 13) its labels name something.
"Read back" means that the file parsed and the probe's refusal, if it had one, was neither of the kind `Scope` nor one of AnTT's sentences on a label that names nothing (below, "sentences").
The term is most often a type that stands where a term of that type stood, so nothing more can be asked.
That holds of a term with a blank too: whether some filling fits is not asked here (22 of the 29 such terms read back).

**commands.**
`antt type FILE NAME` prints for a reader who writes after the file's last line, so there the print is pasted. It is asked of each definition of the file, those of its `mod _` blocks too, whose types it gives closed over the block's parameters; not of `where`-bound functions.

```
pb·t0 : {A : T} → {x : A 0} → B
pb·t0 {A = a·0} {x = a·1} = the name {A = a·0} {x = a·1}
```

The print's leading implicit arguments are handed on by name. Left to AnTT, one that stands only under a call, as `A` does in `{x : A 0}`, stays undetermined: that was so for 54 types of the ports.

`pb·t0` is admitted only if the print reads back as a type that the definition has, up to conversion, and up to the order of its implicit arguments.
A refusal inside the print is the print's, and so is a `TypeMismatch` at the name: the print was read, as another type. Any other is the harness's own, unless the control is taken: the same two lines with the signature as the source writes it (the row's `control`). A block's definition has no control, since its signature leaves the block's parameters out.
The prints of `lib` were falsified before they were pasted. Still read back: a changed level 0 of 344, a leading implicit binder dropped 0 of 286, added 0 of 562 or made explicit 0 of 286, the whole type made a function's 0 of 562.
Over `lib` and the ports, in eleven minutes at 12 jobs: all 22,404 types read back.
`crates/antt/tests/printed_types_read_back.rs` holds the same in the gate, over `lib`, the accept fixtures and part of the ports.

*`antt nf` has no row.* A first try pasted the normal form under the definition's signature and asked `antt nf` for it again. It was withdrawn: that compares the print with itself, so 34 of 182 falsified normal forms still read back. And a normal form sees through seals, which the signature does not, so 33 right ones of `lib` were refused; AnTT's report tells the `unfolding` line that helps (`unfolding_help`) for 24 of them.

**advice.**
Of an implicit argument that nothing determines AnTT says what to write: `to decide it, write: map {B = ▢} with ▢ : Type 0`. The report gives that as data (`obligations[].decided_by`): the edit, the place that it is to stand at, the slot's type.
Admitted text has no such argument, so the tool makes some. After the file's last line it writes a function that forgets its argument's type, and hands it each name that the file's clauses write, as the file writes it:

```
pb·k {ℓ} : {C : Type ℓ} → C → pb·U        pb·d0 : pb·U
pb·k c = pb·u                             pb·d0 = pb·k (NAME)
```

Where NAME has implicit arguments or levels, nothing determines them, and AnTT advises an edit for each. The edit is the print (`what` is `decide`).
It is made as told, in a declaration of its own, with `_` for `▢`, or `0` where the slot is a level's. (Not a hole: beside a hole AnTT lists what hangs on it under the hole, and no longer as undetermined.)
It has read back if three things hold:
- its head is the name as the file writes it at the edit's place, else the row is refused with this tool's kind `AnotherHead`;
- AnTT refuses nothing in the declaration;
- the report no longer lists that argument as undetermined, else `StillUndetermined`.

So what is held is the edit's head, the binder's name, the braces and the place.
An edit that holds `…` (arguments that it passes over) is marked, and not made. `pb·k`'s own arguments are undetermined too: those edits are left out.
A name that draws no edit has a row too, "not tried", which says why: it is not in scope after the file's last line (a variable, a `where`-bound function), it is a keyword, AnTT refuses it bare, nothing of it is undetermined, or AnTT advises no edit.

Over `lib` and the ports, in under two minutes: 33,334 edits, 10,539 of them distinct, 18,081 for a level: all read back. 21,860 names drew none, 18,688 of them for their scope.
With an antt from before a known fault was cured, an earlier form of this maker met 48 heads that were another name than the file writes; 14 of those edits AnTT refused, ten for a name out of scope and four because the name meant another item there.
The edits were falsified before they were made. On the form that stands, over the same texts, none still read back: the braces and the binder dropped 0 of 15,253, a binder that the head lacks 0 of 15,253, another binder of the same head 0 of 9,396, the group written twice 0 of 15,253.

*What it does not reach.*
- **The place.** It is always after the file's last line, and the head always stands bare. No local hides a name there, and no `open` line or block is in force. Where more than a name stands at the place, `at` spans the whole call, and "the bytes give way" is no longer all that an author has to do.
- **The forms with `…`**, a projection's `… .f {B = ▢}`, a constructor's field. `pb·k (NAME ?x)` draws the first kind: 3,262, all read back with the group put after what stands.
- **The slot's type**, `with ▢ : Type 0`, is not pasted. As `{A = let s· : SLOT = _ in s·}` it was taken 9,840 times of 9,908; 9,455 slots hold `?N`.
- **The advice of real refusals.** Of the 48 obligations in the reject fixtures 31 advise a term for a written `_`, which this maker never draws.

**lines.**
A definition that is refused because something does not unfold is told the `unfolding` line that helps. AnTT has run it again with that line, and its report gives the line as data (`unfolding_help`: `outcome`, `line`).
Each definition of the file that has an `unfolding` line loses it, one at a time, with the rest of the file as it is. Where AnTT then refuses the definition and advises a line whose outcome was `admitted`, that line is the print (`what` is `unfolding`). It is written where the old one stood.
It has read back if the definition is admitted again.

*What that measures.* That AnTT admits the definition with those definitions unfolded is AnTT's own run over again. What this maker adds is the text: whether the names as AnTT spells them are read there, and as something that the definition may unfold. A real name that is the wrong one passes where the right one is not needed.
A line that is the one that stood, letter for letter, gives the file as it was: it is not run, and the row has `as_it_stood`.
The verdict is on the one definition. Unfolding goes on through a definition's line, so a line that names less than the old one can leave another declaration refused, which unfolds this one: the row's `others_refused` counts those, and the summary has a line for them.
The row's `stood` is the line that the source has.
A definition that draws no such line has a row too, "not tried", which says why: it is admitted without its line; AnTT tries no line (the refusal names nothing that it waited on); the line that AnTT tried did not help, with its `outcome` (AnTT's own words on why, if any, are the row's `message`); or AnTT knows no way to write the line.
Not reached: the line of a `mutual` block, which gets no row; the `use` lines that AnTT proposes where it knows no name (`with_use_lines`: none arose in `lib` and the ports).
Over `lib` and the ports, in four minutes: 4,802 definitions have such a line.
- 3,732 lines were advised, and all read back. 2,569 are the line that stood, letter for letter; the other 1,163 were run. By their names 2,955 say what stood, 614 more, 97 fewer, 66 otherwise.
- 46 of them leave 164 other declarations refused.
- Of the 4,046 definitions that are refused without their line, 314 got no line that helps: for 204 AnTT tried none (`BoundaryMismatch` 117, `TypeMismatch` 63, four other kinds 24), 99 were still refused, of 10 the outcome is not known (a limit stopped the trial), 1 may not unfold.
- 756 are admitted without their line. 273 of those lines serve other declarations, and 483 are idle.

