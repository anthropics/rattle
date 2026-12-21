# The record of attack: AnTT's, and the public record of other systems

`overview.md` has the summary; this page has the rows.
It was first counted on 2026-11-24. Nearly all rows were found by AI agents that attacked or read the code, on made-up text.
A *wrong yes* is a text that AnTT accepted and should have refused, or that meant another term than it reads.
Faults cured before 2026-11-02 were not all kept, so the counts are lower bounds.
Paths are under `docs/` and `crates/`; dates are of 2026.
The figures on Rattle come from an earlier, unpublished version of it.
**"The kernel" on this page is the old one** (not published), which gave the verdicts until December; section 1a has the main one (`kernels/judge`), which the rows call new, and the proved one (`kernels/proved`).
The reference checker is not published.
Rows that name `rw`, `simp`, `grw`, `search`, `omega`, `cc`, `grind`, `grind_qf` and `first_of` were drawn on those tactics as they stood until Dec 15. They have been replaced since. The rows' texts were run again on the new ones: five open rows are shut by that, and no cured row on limits, axioms or seals is back; the others are left as they stood. Known of the new tactics, with no row and not counted: where a goal or a premise asks for data, `grind` and `grind_qf` above all, and calls that go through them, can take a value or an instance that nothing forces, or another value past a count, in part with no note. It shows where others read the term: in a statement, an `abbrev`, or a body that an `unfolding` line opens.

Kinds: **F** a false statement was admitted as checked; **S** the item was well typed, but stale or not what the text meant; **N** a rule was not enforced, and nothing false followed; **Q** a query gave a wrong answer, and nothing was admitted.

`overview.md` sorts the rows by what a user loses: **F**; **N**, with the kernels' K1, K3, K4 and J1; and **S** in three parts: a tactic's choice (rows C50, C51, C52, C54, C56, C60, C62, E24, E34, E39, E42, E53, E54, E55, E66, E67, E70, E71, E72, E77, E79, E81, E83, E86, E87, E91, E93, E94, E96, E97, E100, E101, E104, E106, E107, E110, E114, E115, E117, E122, E123, E125, E126, E127, E129, E132, E133, E134, E135, E136, E137, E138, E152, E154, E161, E162, E163, E164, E165, E166, E175, E187, E202, E218, E224, R6, R7, R13, R14, R18, R21, R22, R23, R24, R27, R28, R29, R30, R31, R32, R33, R34, R35, E229, E230, E231, R38, R39, R41, R44, R46, E233, R47, R49, E236, R50, R52, R53, R55, E238, E239, E240, E241, E242, E243, E244, R56, R57, E245, R61, R62, E250, E251, R63, E254, E255, E256, R64, R67, R70, R71, E257, E258, R74, R76, R81, E263, R85, R86, R87, R93, R94, R95, R98, R104, R105, R106, R107, R108, R112, R113, R123, R124, R125, R132, R135, R139, E301), the cache's other rows, and the rest.
A row is **F** if a run of `antt check`, or of a host that uses the interface as its pages say, accepted ⊥ or a statement that is false as that run reads it, or left unlisted an axiom that the text rests on or passes on. (A yes over stale files to a text that today's sources make false is **S**. So is a text that every run misreads alike, and that gives ⊥ only through an allowed axiom: E280 counts once, as **F**, for that class; E273, E274 and E291 were counted before that rule, and stay **F**.) Rows go by cause. Not counted: what a trusted extension computes (N1 to N3), what is left of N4 (steps that are built under two lists of a host's extensions), an axiom whose text means something else after an edit below it, by the rules as they are specified, and, as open, the mixes of files that `--interfaces` alone, or a host's unlinked steps, take on trust. By this rule eight are known to be open:

- E291, by the command: a file that lies very deep, behind some 40 links, in a folder that is closed to the reader, or below a module whose header does not parse is not seen. So a mount can stand over it, and an allowed axiom of that library reads otherwise, which a check of the project's folder refuses; an interface that was left over can stand for it, in that check too; and a module's second file there is listed and not read. And a link to a folder of the project that goes while the check runs makes that library count as outside, so its axioms pass with a note.
- C116, a class, by the command too: what AnTT fills in, in or beneath an allowed axiom's statement (a tactic's term, an instance, an implicit argument, the constant of an `unfold … in`), goes by the order of unfolding and by limits, which can differ from run to run, and by spelling. Faces that stand, among others: the value that `grind` takes at data, which can turn on a count, above all in a definition that an `unfolding` line opens (⊥ was drawn so by the command, at the default limits, in some ten made-up shapes, most with no note); the lemmas that `simp` applies under another step limit; the entry that `first_of` takes, where another clause leaves an argument blank, or where the elaborator drops a limit that the kernel met (two such places are known); interfaces against sources (past the link, with nothing stale), the size of a comparison beside an `unfold … in`; for hosts, lent files and libraries in another order. Shut since they were drawn: names that clash in a hash (R127), a chain of some 4,000 imports, a term nested so deep that a first reading runs out of stack, and a limit of the kernel's that a tactic's look-up of an instance passed over in silence. A made twin of the key of the tactics' memo (R135) would be a face; none was drawn.
- C93, by the command too: a changed axiom passes the link, by steps that were not run again (for instance after an edit that no step has read, after a project file changed or a file was added or removed, below a module whose file is gone or can't be read, where a look at a text fails, or over a folder that stands in for another), or by a host's doing (its own resolver, a save during the check); and ⊥ passes with no axiom where `check_with` or `Entry::open` is given a folder whose step is running. ⊥ also passes where the steps of two working copies overlap at one output folder, or where a link to a step's folder is turned to another build and back during the check. A step's output is named by the last 32 bytes of its sum, so a host's longer sums that end alike let any mix pass. By the command it passes so if an interface or a record was being overwritten in place while a run read it.
- E280, a class, by the command, from source, and for hosts: where AnTT reads a name, an operator, a fixity or an import otherwise than its rules say, the text can give ⊥ if it stands in or beneath an allowed axiom's statement. Each open row in which a text means another term may be a member; most members found since Dec 15 have no row of their own, and are not counted. ⊥ has been drawn from these, which stand: E273 and E291 (listed apart), E280 itself (where an operator is hidden or refused at a place, the text is not refused, but read by another operator, as a plain name, at the refused one's level, or, in a face, by the built-in connective), E172, E190, E269, E302, R89, R101, R111, R131. Shut since: E274, R138. A text that follows the rules, and only looks like another statement, is no fault and no member: check what a statement means by `antt type` or `antt info`, and for an audit by `antt print --standalone`.
- E273, for hosts: where another library's line that led to a plug-in tactic's own set is turned, a call in a host's term goes on with no set, so an allowed axiom over it can read otherwise.
- C104, for hosts, and by the command in a check of a folder below a library's root: a stale facade, or a text that only passes a name or a module on, lists no axiom; each text that uses the name lists it. A check of `src` or of a file does not list the axioms of a dependency's module that is passed on whole and that no text uses.
- C117, for hosts: an axiom over a plug-in's fall-back reads otherwise from run to run, where a cycle of paths, or one that the text lacks, is cut elsewhere.
- C125, for hosts: where a step's old parts can't be moved away as a check begins (a rename fails), an allowed axiom over a plug-in's fall-back can read otherwise. Give each step an empty folder.

By layer and month:

| where | Sep | Oct | Nov | a false statement checked | last found | met by users | open |
|---|---|---|---|---|---|---|---|
| **the kernel's admissions, from text** | **3** | **0** | **1** | **1**: 32-bit counters that wrap, shown only with narrowed counters | **Nov 27** | 0 | 0 |
| the new kernel's | | | 5 in Dec | **4**: closed proofs of ⊥ | Dec 14 | 0 | 0 |
| reading of text | 4 | 1 | 5 | 0, but one read as a proof of false | Nov 27 | 0 | 1 host's text that reads otherwise |
| the cache | 0 | 14 | 53, and 61 in Dec | **21**: a root whose look fails, old parts that could not be moved away, a file that passes for another by a literal, a made collision of a checksum, seven mixes of checked files from two states of the sources or two roads, a race of threads over a warm cache, two stale lists of a facade's axioms, two extensions of a host over one folder (N4), two ways in which an axiom reads otherwise in another run, a Rust host in a race with a rebuild, a host's session that only prints, two runs of `antt check` in a race over one cache folder, and a kept folder whose lower modules were checked apart (in a run that fails on a refusal further down, or a host's build over parts) | Dec 16 | 1, as terms that differ and convert | **5 false statements** (above); a stale yes that is left of the host's race (its first check, raced by its own tooling); 2 plug-ins that break their contract; 20 stale or other answers than a fresh check's; 1 class with no known case; 1 rule not asked of a host's later module |
| the elaborator | 10 | 10 | 141, and 144 in Dec | **4**: a mount that was served another folder, a name that fell back on a field, two ways in which an operator is read as another, one of which stands for a class | Dec 15 | 3 in audits, 1 in everyday use | **3 false statements** (above); 68 texts that read otherwise; 51 harmless |
| the new elaborator's own | | | 139 in Dec | **1**: an axiom that reads two ways | Dec 15 | 0 | 74 texts that read otherwise; 1 stale; 27 harmless |

## 1. The kernel's admissions, from text

| # | found | the kernel accepted | fixed |
|---|---|---|---|
| K1 | Sep 28 | ill-sorted text under a face that can't hold (14 of 29 texts, "nearly all … kernel bugs"); nothing false | Sep 28 |
| K2 | Sep 29 | **`boom : Empty`**: 32-bit counters wrap. Shown with a narrowed counter; full width needs `--step-limit 4e10`, ~215 GB (never run); found after a like fault in the reference checker | Sep 29 |
| K3 | Sep 29-30 | a `let` that binds a proof variable; "nothing false … in about 200 texts"; found by the reference checker | Oct 15 |
| K4 | Nov 27 | a written `tcoe` whose line only computes to a data type: transitivity, stability and canonicity fail there, and the kernel panics; no false statement was drawn from it; the reference checker breaks too | Dec 3 |


Two more faults broke a law and showed as a wrong no: untyped conversion (Sep 1) and `hcom` at records (Sep 21).
K2 at full width wants `--step-limit 4e10` and about 215 GB, and was never run.
Row E10 below is kernel code too, fooled while it served the elaborator; no admission is known to have leaned on it.
The daily attacks found none of the first three.
Not counted: text under a face that cannot hold, which the kernel does not type, by design; changes of design with no case, such as lines as forms (Oct 1); two known faults, which are argued and have no case.
A search for more, in the design history, the history of the theory and the refused fixtures' comments, found none; K4 came on Nov 27, from a new reading of the code.

## 1a. The new kernel, and the proved one

It has given the verdicts of `antt check` since December. Five wrong yeses of it have stood on the trunk: three for under three hours each, and two for three days or more, which some 80 hours of our own attacks, summed, did not draw.
The proved kernel rechecks finished files in `antt-core`. The old kernel decides nothing any more; it rechecks our libraries every night.

| # | found | the kernel accepted | kind | fixed |
|---|---|---|---|---|
| J1 | Dec 11 | what a remembered call came to where a sealed constant unfolds was used where it does not, so an abstract definition equaled its body | N | Dec 11 |
| J2 | Dec 11 | **a closed proof of ⊥**, also from ordinary source: what a remembered call came to kept a variable of a context that was gone, and a later variable of another type was taken for it | F | Dec 11 |
| J3 | Dec 11 | **a closed proof of ⊥**: a head form was carried over a substitution that changes it | F | Dec 11 |
| J4 | Dec 14 | **a closed proof of ⊥**, also from ordinary source, at a memory limit of 16 GiB or more for a task: a place in the lists of the compiler to bytecode was cut to 32 bits (run on a file of 98 KB at 24 GiB) | F | Dec 14 |
| J5 | Dec 14 | **a closed proof of ⊥**, also from ordinary source, at the default limits, given much memory (51 GiB from source, 20 GiB by a host's ordinary calls, or a crafted file of over 4 GB): the loader's count of operands was cut to 32 bits | F | Dec 14 |

| | |
|---|---|
| how it was written | in hours, from the rule pages, the source of the reference checker and of `antt-native`, three pages on the old kernel's devices for cost, a one-page design, and half of the suite below; it keeps the old kernel's trait for extensions and its kinds of error |
| a rival | another kernel was written from the same pages, with a compiled machine and a collector; it is not in this folder, and serves as a second judge in our tests. Eight wrong yeses were drawn from it |
| a second judge | the old kernel, whose rules and strategy it shares, and it was tested against the old kernel's verdicts while it was written; not the reference checker |
| real items | all of `lib`, the ports, Rattle's logic, a model of a processor, seven ports of Lean libraries (250,000) and two large proofs by reflection with their libraries (470,000 and more), and parts of Rattle's crates: all accepted, as by the old kernel |
| questions | 1.4 million with the old kernel's verdicts, half of them not in view while it was written: 2,287 fixtures and probes, mutants, 394,000 instances of the laws, 27,000 from texts of past attacks, and sets aimed at its devices; then 5.1 million random ones, 240,000 random programs, and 96,316 made-up texts checked from source (203 declarations newly pass and 3 newly stop, all at limits); then some 50 million random questions more, judged by their generators or by two other kernels, with each difference put to the old one: no wrong verdict (six jobs were dropped unread) |
| what the suite sees, before the compiler to bytecode | 1,537 of 1,553 faults planted in the old kernel that can move a verdict; in the new one 4,710 of 7,081 (1,021 of the 1,121 planted by hand); of the rest 579 are caught by texts written since (218 gave a wrong yes), some 1,770 are argued harmless, and about 160 are open (these groups overlap) |
| found in its drafts, past the suite | twelve wrong yeses: a name that was taken, decided by the order of threads; a huge power cut to zero; two lists out of step after a limit; a closure over the wrong frame; a missing body counted as an axiom; a stale head form; five in the compiler to bytecode, which was added last; and, in a later device, a seal whose stated type was not typed (by a host's calls); all mended or dropped. Three more devices for speed let ⊥ be proved in their drafts (one from core text, two by a host's calls), and were dropped. Some 120 other finds: a limit, no answer or much memory where the old kernel answers, two crashes, a deadlock, two races; some 60 kinds are open, all of cost; in one, a limit turns on the order of threads |
| its `unsafe` file | a race detector on 18 sets and a build that checks each raw access on 62: clean; Miri found one data race, mended, and passes the file's tests under both aliasing models; the gate holds that record |
| its newest rule | η at an empty type, added to both kernels and to the reference checker on one evening; hours of attack |
| not done | a proof; a reading by a person; months of use |

The proved kernel (`kernel/proved.md` has the theorem, its limits and what it trusts). No false statement is known to pass it within the theorem's premises.

| | |
|---|---|
| how it was written | from the new kernel's code and the rule pages; so it is no independent judge where its theorem is silent: exact levels, sealing, annotations |
| the proof, checked by us | translated again from the Rust, byte for byte the same; built with Lean 4.33.1; three standard axioms; replayed by Lean's own rechecker; two planted faults caught |
| the statement, read by us | two audits of an earlier version, before η at an empty type (one saw no translation, one read no proof), found no input within its premises that proves ⊥. They found what it leaves out: items on trust or under an axiom, a live `antt check`, one statement from bytes to verdict (since added), a proof that a real run meets the premises (an unproved census tests them) |
| real items | `lib`, the ports, all of Mathlib as translated terms, and, by an earlier version, Rattle's folder and compiler (130 million items, counted for each unit of the build, over 703 axioms and what other units judged): all accepted |
| questions | the new kernel's 1.4 million, with mutants of levels, seals, annotations and records among them: no other verdict, 8 unanswered. Of 9,109 accepted texts of past attacks it refuses none, and meets a limit on 3 |
| its `unsafe` code | Miri passes the store and small sessions under both aliasing models; a build whose heaps move at each reset gave no crash and no other verdict on 36 sets and five libraries at up to 16 threads (run only by the code's writer) |
| where it parted from the rules | an earlier version accepted an extension type whose last clause is `⊥ ↦ []` (nothing false followed), and refused two kinds of right text; and its filter of the grammar gave up after a count, so an edited file with an ill-formed term passed (nothing false followed); all mended. Open: a forged file can keep it running past its limits; and a made twin of a 64-bit hash makes it refuse a true text; and a count that wraps lets a crafted file skip the class check of its variables (a file of 4 GiB; nothing false followed) |
| not done | a proof of our own rules; a model under `lem` or `ac`; a reading by a person; months of use |

## 1b. The new elaborator

Its core (`crates/antt-refiner`, over `crates/antt-values`) and the tactics (`crates/antt-tactics`) replaced the old ones in December. The compiler of matches, the session, the cache, messages and prints stayed; the look-up of names was written anew later. The rows E below were found in the old code; a row stays "open" unless its text was run under the new one and the fault was gone.

| | |
|---|---|
| how it was written | the core in a day, from the specification and the tests; the tactics as a port |
| what rests on it | which term a text means; nothing that the kernel decides. Its evaluator is a copy of the new kernel's, with one file of `unsafe`, on which Miri ran small tests and found one fault of borrowing |
| against the old one | item by item, by conversion: no type, declaration or readable body differs in `lib`, the ports, Rattle's logic and `core`, a model of a processor and seven ports of Lean libraries (4.5 million types), and in 264 of Rattle's crates (36 million items); the old kernel passes its files of twelve projects; the reference checker refuses none of 101,767 items of `lib` and the ports and 142,220 of Rattle's logic (1,328 unanswered, and 9,733 rest on those) |
| texts of past attacks | 94,552, with 3.1 million declarations: some 17,000 newly pass and 6,000 are newly refused, three fifths of the refusals since a call no longer goes past a blank that is open; of the terms that moved some 40,000 convert, some 840 don't, each through a tactic's call, and some 500 were not judged |
| cured faults | of the 101 cured wrong yeses outside the cache that have a written description, 94 were written out again and hold; 7 need a host |
| open faults | of the 60 wrong yeses that were open before these attacks began, 33 stand, 6 stand in a kin's form, 9 are gone, and 12 could not be run |
| found in its drafts | in some twenty waves of attack, and by reading, causes in the new one alone: no false statement; some 190 texts that meant another term, 30 stale answers, 115 rules not held, 170 panics; most are mended. Drafts of later changes gave as many wrong yeses again, none false |
| proofs lost and won | half of the lemmas of `lib`, the ports and seven ports of Lean libraries, each restated and proved by a tactic from the lemma itself: the old `grind` proves 16,210, the new one loses 58 and wins 1,704; `rw` (8,413), `simp` (8,402) and `search` (25,206) lose none |
| a separate attack | some 380 false texts, 240 tries at hiding an assumption and 200 edits over a warm cache: nothing false passed, and no answer was stale |
| not done | a reading by a person; a second program for what a text means; months of use |

These were found in the new elaborator alone, on made-up text, and reached the trunk:

| # | found | what passes | kind | fixed |
|---|---|---|---|---|
| R1 | Dec 11 | the constant of an `unfold … in` takes an idle variable, under `∨` and by a dozen more roads, so it is another term than its twin's | S | open (listed) |
| R2 | Dec 11 | a recursive call's forced blank is read as one field in one copy of a clause and as another in the next | S | Dec 11 |
| R3 | Dec 11 | in the catch-all of a bare `elim`, or in a binder group, one text has two readings | S | open (listed) |
| R4 | Dec 11 | the readings of a call in a type are compared only where the goal is plainly data | S | open (listed) |
| R5 | Dec 11 | in a type under `∨` a check that waits is taken up in each branch | S | open (listed) |
| R6 | Dec 11 | a call that may not choose yet is passed over where its goal is no plain data type | S | open (listed) |
| R7 | Dec 11 | a `let` whose value waits is read as a no, so a plug-in takes another entry | S | Dec 11 |
| R8 | Dec 11 | the subject of an `elim` with no motive passes into an argument | N | open (listed) |
| R9 | Dec 11 | ill-typed text in an entry that is dropped is left unread, by four roads | N | open (listed): narrowed on Dec 11 |
| R10 | Dec 11 | an instance is filled with no look-up | N | open (listed) |
| R11 | Dec 11 | in a sketch a hole is spared or met late, or hides a level past its bound | N | open (listed) |
| R12 | Dec 11 | what a host passes to a module's name is dropped where a `let` stands round it | S | Dec 11 |
| R13 | Dec 11 | a plug-in's tactic is handed no hypothesis once 64 are in reach | S | open (listed) |
| R14 | Dec 11 | `simp L at h` has its last word past an entry with an outer blank, and states another type | S | open (listed) |
| R15 | Dec 11 | a library gives one verdict by its folder and another by its interface | S | open (listed) |
| R16 | Dec 11 | a trial that is kept loses the elaborator's own refusal, so a plug-in's or-else goes past it | N | open (listed) |
| R17 | Dec 11 | a written blank or a typed pattern in an entry is dropped, unchecked, with its `let`, its λ or a pattern's named argument | N | open (listed): narrowed on Dec 11 |
| R18 | Dec 11 | the order of last words goes by places, so a host's tree has two verdicts or two terms by the order of its texts | S | open (listed) |
| R19 | Dec 11 | a host's `where` function under its parent's name means the parent | N | Dec 11 |
| R20 | Dec 11 | a binder group whose call waits for an older blank is read once, so the use of one name decides the other's type | S | Dec 11 |
| R21 | Dec 11 | a constructor under a `let` in the list of `search` or `simp` is not applied, so another rule is taken | S | Dec 11 |
| R22 | Dec 11 | an entry whose blank is solved by an open `let` is passed over, so `hlevel` takes another | S | open (listed) |
| R23 | Dec 11 | `simp` in an entry says yes past an open hypothesis, and that decides a `first_of` at data | S | open (listed) |
| R24 | Dec 11 | `first_of` goes past an ambiguous instance under `grw` | S | Dec 11 |
| R25 | Dec 11 | a host's dimension node over a term variable passes at the head of an application | N | Dec 11 |
| R26 | Dec 11 | a recursive call whose blank hangs on a block's parameter passes where the clause names that column | N | open (listed) |
| R27 | Dec 11 | a call that breaks off in the list of a call that is not made is passed over, so `first_of` takes another entry | S | open (listed) |
| R28 | Dec 11 | `search` keeps a stale no, and at data gives another term | S | Dec 11 |
| R29 | Dec 11 | the witness that `grind` finds moves with a match in the clause | S | Dec 16: gone with the old tactics |
| R30 | Dec 11 | `rw` takes a plain fit before a written one that fits late | S | Dec 11 |
| R31 | Dec 11 | an entry's omitted record that is known by one field is split before `rw` matches, so another instance is rewritten | S | Dec 11 |
| R32 | Dec 11 | the open part of a listed call's split record is matched as a plain argument, and is solved unforced | S | open (listed): narrowed on Dec 11 |
| R33 | Dec 11 | a call that has waited is checked in the task's copy alone, meets a limit there, and `first_of` takes another entry | S | Dec 11 |
| R34 | Dec 11 | `rw L at h` fills the argument of a `where` function from the hypothesis before the list, and gives another value | S | Dec 11 |
| R35 | Dec 11 | in its block a constructor that is short of fields, listed by its whole path, is passed over for another entry | S | open (listed) |
| R36 | Dec 11 | a written blank under an entry's λ is solved by η, so `rw` takes a bare instance first | N | open (listed) |
| R37 | Dec 11 | a blank whose spine repeats a projection only after a long computation is solved, unforced | S | Dec 11 |
| R38 | Dec 11 | `rw` goes by an entry's head to tell whether the list fills its blanks first, so an idle `let` moves the place that it rewrites | S | open (listed) |
| R39 | Dec 11 | a later `simp` speaks before the call whose last term tells a hypothesis, and solves another value | S | open (listed) |
| R40 | Dec 11 | a recursive call in an entry that is dropped is forgotten while it holds a blank, so the eliminator differs from its written twin's | S | Dec 11 |
| R41 | Dec 11 | a named argument is matched to the last place of that name, so `rw` rewrites another place | S | open (listed): narrowed on Dec 11 |
| R42 | Dec 11 | a premise that speaks of its own variable alone is followed from any goal in a look-up | N | Dec 13: the look-up's rule allows it, and it ends |
| R43 | Dec 11 | at a subtype of a path type a look-up follows a candidate whose premise is under way | N | Dec 12 |
| R44 | Dec 11 | `grind` computes a closed product before it looks for a key, so another lemma gives the witness | S | Dec 16: gone with the old tactics |
| R45 | Dec 11 | in `rw L at h` an implicit record is solved whole from one field, unforced | S | open (listed) |
| R46 | Dec 11 | `rw` under a binder passes over an instance that names the variable in a dead case alone | S | open (listed) |
| R47 | Dec 11 | the value that `grind` gives turns on the name of a bound dimension | S | Dec 11 |
| R48 | Dec 11 | a written bound of `search` that equals the default is not kept in its second course | N | open (listed) |
| R49 | Dec 11 | under a binder `rw` computes a call first, so it takes a place that names the variable as written | S | open (listed) |
| R50 | Dec 11 | a solved blank is spelled by the first of two functions that are written alike, so `simp` fires another lemma, or the item lists an axiom that its text never names | S | open (listed) |
| R51 | Dec 11 | a blank that stands under another blank alone is solved by an opened call, so a lemma finds no call | S | open (listed) |
| R52 | Dec 11 | behind a typed `let` or a wrapper `rw` fills an entry's arguments in the order of the side that it found | S | open (listed) |
| R53 | Dec 11 | the memory of the search that rewrites goes by bound names, so a value turns on them | S | open (listed) |
| R54 | Dec 11 | a blank at a plain pattern is solved by the call to which its side has stepped, so a lemma finds no call | S | open (listed) |
| R55 | Dec 11 | `rw L at h` passes over the recursion that a fired clause left, and rewrites a later place; a shape that real text can write | S | open (listed) |
| R56 | Dec 11 | a blank that a synthesized constructor states in an entry leaves the call, so later text picks it | S | open (listed) |
| R57 | Dec 11 | the recursion that a fired clause leaves is read back as bare cases, so a later `rw` or `simp` takes another place or lemma; a shape that real text can write | S | open (listed) |
| R58 | Dec 11 | a `let` outside an `unfold … in` is computed under the form's line, so the constant takes fewer variables | N | open (listed) |
| R59 | Dec 11 | a function that is forced as an argument is read as its body, so another module's private name enters a public statement | N | open (listed) |
| R60 | Dec 11 | a recursive call's blank that is forced to a pattern with an unnamed implicit field is generalized further, so the eliminator differs from its written twin's | S | open (listed) |
| R61 | Dec 11 | what `cc` finds for a recursive call's blank in a trial reading of the clause is handed on, so the eliminator or a row's value differs from its written twin's | S | open (listed) |
| R62 | Dec 11 | in a copy of a catch-all the calls of a `first_of` no longer share what they compute, so a later call answers | S | open (listed) |
| R63 | Dec 11 | a plug-in that sees all is handed induction hypotheses with no type, and takes another term | S | open (listed) |
| R64 | Dec 11 | `grind` tries a lemma's later premise past its no and marks it as tried, so an idle lemma moves the witness | S | Dec 16: gone with the old tactics |
| R65 | Dec 11 | a look-up's answer goes by the order of two look-ups in one body | S | Dec 12 |
| R66 | Dec 11 | a blank that shows only under an element of an empty type is solved by that element's spelling, unforced | S | open (listed): narrowed on Dec 13 to an entry of a tactic's list |
| R67 | Dec 11 | a tactic fills an entry's blank that η at an empty type leaves free, so another term comes out | S | open (listed) |
| R68 | Dec 11 | two instances that differ only under elements of an empty type both fit, so a look-up, or a call, takes the other one | S | open (listed) |
| R69 | Dec 11 | a recursive call's left-out proof of a negation is read as the pattern's, so the eliminator differs from its written twin's | S | open (listed) |
| R70 | Dec 11 | η at an empty type stays on in a plug-in's task after a call of `assumption` or `hlevel` that refuses, so the plug-in takes another term | S | open (listed) |
| R71 | Dec 11 | in a record of over 64 parts a call at a path speaks later than in a short one, so a text passes whose short twin is refused | S | open (fix) |
| R72 | Dec 11 | what a term ranges over, or the name that is made for it, turns on its size, in three shapes | S | open (listed) |
| R73 | Dec 11 | past the size at which the table of values forgets, an idle `let` gives a blank another solution | S | open (fix) |
| R74 | Dec 11 | the matcher keeps a no and serves it where more is known, so `rw l at h` passes over the first place | S | open (fix) |
| R75 | Dec 11 | from 13 dimensions deep a face is put into a value that does not name it, so a found term is spelled otherwise | N | open (listed) |
| R76 | Dec 11 | whether the matcher's late reading is asked turns on the place that was walked last, so `grw` passes over the first place | S | open (listed) |
| R77 | Dec 11 | a tactic that a host refuses by name is reached through another tactic | N | Dec 12: a stated limit of the option |
| R78 | Dec 11 | a look-up takes a candidate whose type goes on behind an `abbrev`, and refuses it written out | N | open (listed) |
| R79 | Dec 12 | where two goals of a look-up are alike but lead otherwise, what has run before decides between a fit and a refusal | N | open (listed) |
| R80 | Dec 12 | in corners a proof that an `unfold … in` opens in a public field shows as its constant, or under a private mark | N | open (listed): narrowed on Dec 12 |
| R81 | Dec 12 | in the matcher's second reading a noted variable is dropped where its type can't be written without another, so `rw` refuses or takes another place | S | open (listed) |
| R82 | Dec 12 | fresh dimensions wrap at a fixed number, so a look-up's condition reads two nested lines as one | N | Dec 12 |
| R83 | Dec 12 | a host's import line with an empty list drops its path and levels unread | N | Dec 12 |
| R84 | Dec 12 | a `pub` set of instances brings a member that its module doesn't export, also into a client's `pub` signature | N | open (listed) |
| R85 | Dec 12 | a set of instances that is itself refused is passed over inside `first_of`, which answers by another entry | S | open (listed) |
| R86 | Dec 12 | what the matcher answers at a place turns on what earlier walks have left, so one entry's walk moves the instance that the next entry of `rw` takes | S | open (listed) |
| R87 | Dec 12 | past a million steps the matcher's clock, which an earlier entry starts, decides the instance that a later entry of `rw` takes | S | open (listed) |
| R88 | Dec 12 | a path has two meanings in one file, by the place: beside a named block of its first name, or past a second applied line under one name | S | open (listed): narrowed on Dec 12 |
| R89 | Dec 12 | an operator's chain reads by another fixity in a named block than below it, where the header or a section shares the name | S | open (listed): narrowed on Dec 12 to a `mutual` block, where a fixity line for an operator that a line brought is dropped in silence |
| R90 | Dec 12 | a host that lends a named block lends its whole file | N | open (listed) |
| R91 | Dec 12 | in a named block a glob is read after the lines below it, and a plain line fixes the levels of a header's name anew | N | Dec 12 |
| R92 | Dec 12 | in a named block a section's line that brings a constructor is not held against the block's later names, so the name has two meanings | S | open (listed) |
| R93 | Dec 12 | `grind` counts a match by the length of its binding, so at some 64 variables a try ends sooner and another lemma gives the value | S | Dec 16: gone with the old tactics |
| R94 | Dec 12 | past four million steps a call that is made again drops what its row had computed, so another entry of `first_of` answers | S | open (listed) |
| R95 | Dec 12 | past 4,096 rounds of a tail recursion `rw` no longer sees the call at its end, and rewrites a later place | S | open (listed) |
| R96 | Dec 12 | the terms that a line gives to a named block are put for a sibling block's parameter in a set's member, so a tactic takes another term | S | Dec 12 |
| R97 | Dec 12 | after a refusal in a block's first opening the second reads the header with later instances in scope | N | open (listed) |
| R98 | Dec 12 | in the last attempt of `search` a value at data may come from an instance that is looked up, past a listed term | S | open (listed) |
| R99 | Dec 12 | in named blocks three small rules are not held: one name for a module, the end of a line's right to unfold, and a built-in sign above the block's own operator | N | open (listed) |
| R100 | Dec 12 | a look-up is refused alone and passes after another that has computed its part, in two shapes | N | open (listed): narrowed on Dec 12 |
| R101 | Dec 12 | a line that goes through a type's name brings another constructor than the term means, or passes above the line that brings the type | S | open (listed) |
| R102 | Dec 12 | a `pub` signature with two `unfold … in`, the second's type naming the first, shows a private name | N | open (listed) |
| R103 | Dec 12 | an instance that is passed on at given arguments loses them when a host lends it to a snippet, so another value is admitted | S | open (listed): narrowed on Dec 12 |
| R104 | Dec 12 | where the stage of `simp` in the cases is cut at its count, a later attempt leaves another goal, so a value at data turns on the count | S | open (listed) |
| R105 | Dec 12 | the course of `grind` that runs as `grind_qf` gives a value at data that differs from its twin's at a variable relation | S | open (listed): also in everyday shape, where it makes up a field of the goal that nothing tells, an error or a result, alone or as an early entry of `first_of`; a note tells that this course gave the term |
| R106 | Dec 12 | a plug-in that hands its call on to `grind` gets fewer hypotheses once 64 names are in reach, so a value turns on idle ones | S | open (listed) |
| R107 | Dec 12 | joins of levels that a walk leaves behind are counted for each copy, so the matcher passes over a place by a count | S | open (listed) |
| R108 | Dec 12 | a plug-in's tactic that checks a text before it looks up an instance gets one over a variable with no type, and takes another course | S | open (listed) |
| R109 | Dec 12 | `antt fmt` reads a block's lines as the header's, so an alias that is spelled like the library changes a term | S | Dec 12 |
| R110 | Dec 12 | behind applied names a glob drops a module's names in silence, so the prelude's are meant | S | Dec 12 |
| R111 | Dec 12 | a glob's row that is spelled like the library covers the first name of a line below the header | S | open (listed) |
| R112 | Dec 12 | the last attempt of `search` may guess a composition at a sealed type that hides data, so the guess picks a value | S | open (listed) |
| R113 | Dec 12 | `rw` looks up no class at a place whose type has one element, so it passes over that place, and rewrites a later one | S | open (listed) |
| R114 | Dec 13 | a blank is solved by a path at a dimension that the path ignores, so a constant takes an idle dimension; and through a `coe` a statement still goes by what has run | S | open (listed) |
| R115 | Dec 13 | behind an applied name a child's line that gives one level is dropped, so a module is taken at another level | S | Dec 13 |
| R116 | Dec 13 | `antt fmt` takes a path's first name for the file's definition where a child has that name too, so it reads another fixity and changes a term | S | Dec 13 |
| R117 | Dec 13 | instances that a line below the header brings are tried in the written order, so of two fits that convert the order of lines picks one, with its axioms | N | open (listed): narrowed on Dec 13 to one instance that two lines give other terms, and to a file's own blocks |
| R118 | Dec 13 | `rw (law a) at h` takes the first of two instances that differ in a level alone, with no note | N | open (listed) |
| R119 | Dec 13 | a blank whose laws are filled last stays a record in a case of a local match, so it is spelled otherwise than its written twin, and may show a private law | N | open (listed) |
| R120 | Dec 13 | where a split blank has two laws, one told by the text and one open, the whole is written as the term that its data names, so the told law is dropped for one that converts | S | open (listed) |
| R121 | Dec 13 | whether a blank is split at a record, or a composition steps, goes by what has run, so an idle line moves a value | S | open (listed) |
| R122 | Dec 13 | a look-up puts an instance with the terms of an applied line into a `pub` signature, though these name something private | N | open (listed) |
| R123 | Dec 13 | in the further run of a refused `rw` or `simp` a count, such as eight late places, can decide which place is taken | S | Dec 13: that run was taken back |
| R124 | Dec 13 | past 100,000 steps a closing `simp` leaves instance arguments out, so the proof may be another one, and rest on another axiom, where the goal hides data | S | open (listed) |
| R125 | Dec 13 | the further run remakes the whole list, so `rw (e₁, e₂) t` may take another place than `rw e₁ (rw e₂ t)` | S | Dec 13: that run was taken back |
| R126 | Dec 13 | past a bound on fruitless work a blank takes the spelling of a later stuck type, so through a tactic a value moves | S | open (listed) |
| R127 | Dec 13 | two names of modules that were chosen to share a hash give two definitions one rank, so the order of admission decides which unfolds first, and a tactic's call beneath an allowed axiom makes it state ⊥ in some runs from source | F | Dec 13: such a clash stops the check |
| R128 | Dec 13 | a proof that two calls drop takes the first argument that was noted beside it, so through a tactic a value goes by the order of arguments or of `let`s | S | open (listed) |
| R129 | Dec 13 | at a family whose index is a coercion over a path field, a compiled case names the outer variable for its own, so a clause means another term | S | open (fix) |
| R130 | Dec 13 | past a share of steps a blank takes another spelling, which matches, derived definitions and the rule for fields read as text, so an eliminator or a type turns on a count | S | open (listed) |
| R131 | Dec 13 | behind an applied name a library that is mounted there gets nothing from the line, so its instance is looked up anew, and the type is another | S | open (listed) |
| R132 | Dec 14 | in the last try of `search` with its goal written out, a count at the default depth can choose the value at data | S | open (listed): also at a path in a type with loops, or in a universe, with no count and no note |
| R133 | Dec 14 | a look-up counts a candidate as apart by a premise with no fit, which the goal may yet name, or names in a more general text, so a text and its instance take different instances | S | open (listed) |
| R134 | Dec 14 | the start of a list in the syntax tree is cut to 32 bits, so in a group of some 300 GB a constructor reads an earlier list, and a statement means another term (shown only with narrowed counters) | S | Dec 14 |
| R135 | Dec 14 | the memo of tactics' calls goes by a hash that two chosen numerals can share, so a second call at data takes the first one's term on one road and not on another | S | open (fix) |
| R136 | Dec 15 | a costly comparison is put off, so the rule that a case of `elim v` may not name `v` is not enforced, and the unmatched value is admitted | N | open (listed) |
| R137 | Dec 15 | for a host, a plug-in's call that waits for its goal goes on as if it stood outside a type, so a module counts as accepted beside a hole in an alternative that was dropped; the admitted term has none | N | open (listed) |
| R138 | Dec 15 | an operator that an `open` finds through another record's `*` takes the fixity of another line, so a false equation of every ring passes as written | S | Dec 15 |
| R139 | Dec 15 | under more than 64 variables `rw` does not see that a blank is still open, so its choice decides a value outside its call | S | open (listed) |

## 2. The other layers

### The kernel through its Rust API

| # | found | what was accepted | kind | fixed / open |
|---|---|---|---|---|
| A1 | Sep 24 | two sessions' prepared items mixed: `absurd`, marks clean (found by a user of the kernel's API) | F | Sep 24 |
| A2 | Sep 24 | another arena's mark cuts a prepared item: `absurd` | F | Sep 24 |
| A3 | Sep 24 | an abandoned item is admitted later: two definitions, one name | N | Sep 24 and 28 |
| A4 | Sep 24 | prepared items listed out of order: ⊥ in a release build, marks clean | F | Sep 24 |
| A5 | Sep 24 | two stores' cores swapped: two types called equal | Q | Sep 24 |
| A6 | Sep 24 on | bare handles of another session, and since Dec 3 scratch handles of another thread, read as own: well typed as printed | S | open (as designed) |
| A7 | Sep 29 | ill-sorted text in a dead position, from Rust | N | Sep 29 |
| A8 | by Sep 24 | a handle kept across `discard_to` names another term | S | Sep 30 |
| A9 | Oct 2 | the trust door skips a declaration's universe; a later item at `Type 4000000000` | N | Oct 4 |
| A10 | Oct 2 on | public queries fooled, eight ways run; `infer` types a closed term as `Empty`; the admitting call refused each that was followed up | Q | open (listed) |
| A11 | Oct 2 | value handles kept past a collection: two wrong yeses | Q | Oct 22, collector deleted |
| A12 | Oct 25 | after a caught panic an id goes to another item ("a mislabel, not a wrong yes" as listed; counted here) | S | Oct 26 |
| A13 | Dec 11 | a caller's own judge behind a session admits any body, marks clean | F | Dec 11 |

### Native extensions

| # | found | what was accepted | kind | fixed / open |
|---|---|---|---|---|
| N1 | Oct 26 | an operation bound to a definition not written for it: closed ⊥; the trust report names it | F | open (listed) |
| N2 | Oct 27, in its draft; on the trunk since Oct 29 | the same door: an honest extension bound to a stricter declaration | F | open (same door; not listed) |
| N3 | Dec 11 | a host's own extension under one of AnTT's names is bound to the new kernel's operations by number, and read in its encoding | F | open (listed): narrowed on Dec 11 |
| N4 | Dec 12 | two extensions of a host's own ship one module, and a cached read of it counts as the build's, so ⊥ passes over a warm cache | F | Dec 13 (left: parts don't state the list of extensions, so a private name can pass, and ⊥ under an allowed axiom, linked too; two copies that differ in their Rust alone are trusted alike, and pass ⊥ over one folder) |

Not counted: 3.38, laws fail under an extension that breaks its duty (Nov 11; a stated limit).
The audit of Sep 29 found nothing here.

### Reading of text

| # | found | what was accepted | kind | fixed / open |
|---|---|---|---|---|
| T1 | Sep 28 | invisible characters: `Empty`+U+1D173 declared as `Bool` reads as a proof of `Empty`, report clean | S | Sep 29 |
| T2 | Sep 28 | core text: what stands before the first declaration unread; comments and white space unchecked | S | Sep 29 |
| T3 | Sep 29 | core reader drops text after a quoted name such as `"{-"`, and accepts (found by comparison with the reference checker) | S | Sep 29 |
| T3b | by Sep 30 | core text can name the kernel's four own definitions for the Kan rules (found the same way; `fixtures/reject/core/AKanRulesOwnDefinitionCannotBeMeant.core.antt`) | N | Sep 30 |
| T4 | by Oct 15 | `{-` swallows honest text; a look-alike hides a comment's end | S | left as designed, Oct 22 |
| T5 | Nov 8 | digits with a leading zero at labels and projections | N | Nov 8 |
| T6 | Nov 13 | layout: a block swallows the next lines | S | Nov 14 |
| T7 | Nov 27 | a postfix operator keeps its associativity beside an infix one with the same first part | N | Nov 27 |
| T8 | Nov 27 | the path of an empty group in a `use` line isn't read | N | Dec 8 |
| T9 | Nov 27 | a tab before the first line of a host's term counts one column, and a `do` block is read otherwise | S | open (listed): narrowed on Nov 28 |

Not counted: a fault of the formatter (it gave another program; cured Nov 13); the Agda converter's silent defects (Sep 23-24): tools, not the checker; rules of core text's names changed on Nov 7.

### The cache and its records, with honest files

| # | found | what was accepted | kind | fixed / open |
|---|---|---|---|---|
| C1-3 | Oct 4-8 | a key, a hash, a read left out (3); one admitted a statement that the edited file makes false | S | by Oct 9 |
| C5 | by Oct 21 | verdict by which modules the run imported | S | Oct 21 |
| C6 | Oct 30 | `use M.{R.f}` unrecorded; a `refl` theorem outlived its statement | S | Oct 30 |
| C7-8 | Oct 31 | a constructor's type; an `open` line's field (2) | S | Oct 31 |
| C9-12 | Oct 31 | roads that only a plug-in takes (3 + 1) | S | Oct 31 |
| C13-14 | Nov 3 | whole paths: privacy and `deps` unrecorded (2), closed in three hours | N | Nov 3 |
| C15 | Nov 5 | a stale part taken; 17 hours on the trunk; no landed host could reach it (found with Rattle) | S | Nov 5 |
| C16 | Nov 7 | two builds, one key, two proofs | S | Nov 7 |
| C17 | Nov 12 | a record without a stopped run's reads; read, never drawn | S | Nov 13 |
| C18 | Nov 14 | two checks at once record a refused module as accepted | S | Nov 14 |
| C19-20 | Nov 15 | parts lose a privacy refusal (2) | N | Nov 15 |
| C21 | Nov 16 | two steps at once mix their parts | S | Nov 16 |
| C22 | Nov 17 | a root stands over another valid file; the joint attack missed it | S | Nov 17 |
| C23 | Nov 17 | a failing `use` line unseen | S | Nov 18 |
| C24 | Nov 18 | unreadable entry dropped; a debug switch in no key; read | S | Nov 18 |
| C25 | Nov 18 | a mix of two states refused once, then accepted | S | Nov 18 |
| C26 | Nov 19 | a yes after a run at a lower step limit | N | Nov 19 |
| C27 | Nov 22 | cached under one limit, read under a higher: five texts | N | Nov 22 |
| C28 | Oct 4 on | the class: no known instance; tested, not proved | - | open (fix) |
| C29 | Oct | a plug-in's identity and mark are trusted | S | open (as designed): it breaks the contract, and plug-ins are trusted |
| C30 | Oct 31 | a plug-in goes by untracked data | S | open (as designed): it breaks the contract, and plug-ins are trusted |
| C31 | Nov 25 | a child that a host gives or takes away leaves the parent's file standing, also across the steps of a build | S | Nov 25 |
| C32 | Nov 25 | in a build in steps, a plug-in's look-up that a part answers "absent" isn't asked again above | S | Nov 26 |
| C33 | Nov 26 | cached under a small limit on memory, read under a larger one: a stop that nobody was told of | S | Nov 26 |
| C34 | Nov 26 | in a build in steps, a path through a private or mounted child that shares a definition's name is read as that definition's field | S | Nov 26 |
| C35 | Nov 26 | in a build in steps, a name below `open f use *` is read as a field where one check reads a module that no step carried | S | Nov 26 |
| C36 | Nov 26 | after an edit: what the kernel read to refuse a tactic's first proof is in no list of reads, though a second run is admitted | S | Nov 26 |
| C37 | Nov 26 | in a build in steps, a lower folder made anew from the same texts with another body leaves the file above standing; drawn with a plug-in that answers otherwise under one identity | S | Nov 26 |
| C38 | Nov 27 | in a build in steps, a plug-in goes on through a module's row to a part that shows no names, and its miss stands | S | Nov 27 |
| C39 | Nov 27 | a root stands by one record over an import that stands by another, which speaks of another file of the same text; drawn with a plug-in that answers otherwise under one identity | S | Nov 27 |
| C40 | Nov 27 | in a build in steps, a plug-in drops the refusal of a path to a module that no step carried, and builds another term than one check does | S | Nov 27 |
| C41 | Nov 27 | a visited module that ends with no file isn't held to its line, and the roots above stand; drawn with a plug-in that answers otherwise under one identity | S | Nov 27 |
| C42 | Nov 27 | after an edit: a plug-in dropped the refusal of a path into a stopped module, or a name was read as a field there, and the file holds when that module is mended | S | Nov 27 |
| C43 | Nov 27 | a plug-in dropped the refusal of a path into a native extension that was off, and its file holds when the extension is on | S | Nov 27 |
| C44 | Nov 27 | a plug-in dropped the refusal of its own term at a small stack's limit, and its file holds under the usual stack | S | Nov 27 |
| C45 | Nov 27 | after an edit: a pasted blank in a block's header becomes `_`, and the block's records are installed | S | Nov 27 |
| C46 | Nov 27 | a race: the lower steps' sum is taken at the start, their parts later; a stale yes can last, and the raced run itself accepted a closed false statement, on a lemma taken from the cache | F | open (listed): narrowed on Nov 27; and on Nov 29, after which the roads to false are those under C93; left: a stale yes after a raced first check, or a stale line on privacy, also by the command after a switch of branches during a check over interfaces |
| C47 | Nov 27 | after an edit: a note in a dropped try spent steps on reads that aren't kept; a stale yes at a count | N | Nov 27 |
| C48 | Nov 27 | a race between threads, with a cache or without: a clause over a pattern `abbrev` is admitted where two instances fit | N | Nov 27 |
| C49 | Nov 27 | a race: a module is made private while a host's check runs, and its user stands for good | N | Nov 27 |
| C50 | Nov 27 | after an edit: `search` finds another value over records than in a fresh check, since it compares nodes that items share or not | S | Nov 28 |
| C51 | Nov 27 | after an edit: a call's task numbers an eliminator's cases by their nodes, so `search` finds another value over records | S | Nov 28 |
| C52 | Nov 27 | after an edit: the members of a `mutual` block share nodes in a fresh check and not from records, so `search` finds another value | S | Nov 28 |
| C53 | Nov 27 | over parts a host's stated import of a private module is admitted | N | Nov 28 |
| C54 | Nov 27 | after a mount moves: a dropped refusal's print steers a count, and the file isn't held to the path; a stale yes at a count, or another term under a ceiling | S | Nov 29 |
| C55 | Nov 27 | over parts a mount that meets a child of which no part tells isn't refused | N | open (listed): narrowed on Dec 13 to a child of which no interface has a part |
| C56 | Nov 27 | an option that folds prints isn't in the checked file, and steers a count: a stale yes, or another term at a call's ceiling | S | Nov 29 |
| C57 | Nov 27 | a plug-in's look-up of an export finds it if a child was loaded and not if it was made, so another statement stands over the cache | S | Nov 28 |
| C58 | Nov 27 | a host drops a plug-in's refusal to lex a term, and the file stands after the exporter's table has moved | S | Nov 28 |
| C59 | Nov 28 | over parts, a part whose read fails counts as `pub`, so a private module can be named, and that lasts | N | Nov 28 |
| C60 | Nov 28 | the `where` helpers of a definition share a node in a fresh check alone, so `search` finds another value over the cache | S | Nov 28 |
| C61 | Nov 28 | over parts, a step that can't read a parent's text for a moment carries its private child as public | N | Nov 28 |
| C62 | Nov 28 | conversion's short cut goes by nodes, so a `search` with a ceiling of steps takes another term over the cache, and a lemma on it passes that a fresh check refuses | S | Nov 28: the roads from text; the root stays, with no wrong yes drawn |
| C63 | Nov 28 | a host's session that only prints fills a module anew, lets its old file stand without comparing, and takes the files above on trust; if the fill differs, `bad : Empty` is admitted there, and refused by the next check | F | Nov 28 |
| C64 | Nov 28 | a plug-in's refused try leaves a dead node that gives a definition another term; after an edit the cache accepts what a fresh check refuses | S | Nov 28 |
| C65 | Nov 28 | a module kept from the cache stands over a lower one whose file went or was rewritten during the run and that, checked again, came out otherwise, so a false statement passes, lastingly | F | Nov 28 |
| C66 | Nov 28 | after lower modules were checked by themselves over the same folder, one that is made again with another term goes unseen two steps up: a false statement is admitted above a kept stop at a step limit, or under `--allow-holes` above a refused lemma, in a run that fails; over a part, with a test's lever, a host's build accepts it | F | Nov 28 |
| C67 | Nov 29 | parts of one module that two lower steps made under two step limits are joined under the first limit, so a check above takes a term of the other, and accepts what one check over all refuses | S | Nov 29 |
| C68 | Nov 29 | over parts a module's definitions unfold in another order, so a call stops at the memory limit, a later run takes another lemma, and a step accepts a lemma about that term which one check over all refuses; it stays inside the step; listed since Nov 27 as a refusal | S | open (listed) |
| C69 | Dec 4 | over parts a plug-in dropped the refusal of a name taken at levels from a part that isn't shown, and its file holds when the part is shown | S | Dec 4 |
| C70 | Dec 4 | over a part that shows no names a module counted as taking no levels, for a plug-in that asks and for a line that it states, so a text passed which a check over the whole library refuses; on the trunk since that day | S | Dec 4 |
| C71 | Dec 6 | over parts a `pub` child with no part of its own (stopped by an error, a mount, or a lower step's module) counted as absent, so a plug-in dropped the refusal of a path into it and its other term passed, where a check from the texts answers otherwise; the rest of C42 | S | Dec 6 |
| C72 | Dec 9 | after a library gains, loses or changes a mount while another mount lies on the way to its modules, a path that a fresh check refuses, or reads as another library's, keeps its yes in the cache | S | Dec 9 |
| C73 | Dec 11 | a host's later module has its axioms held to the accepted list under the first module's name | N | Dec 11 |
| C74 | Dec 11 | a host's later module can take a name below an imported library, and see its private items | N | open (listed) |
| C75 | Dec 11 | what a plug-in is told of a promised item whose body is refused turns on the order of threads, and so do its module's items | S | Dec 13: a stated contract of the call |
| C76 | Dec 11 | the table of calls for read-back lists no read, so a respelled signature leaves a stale yes | S | Dec 11: gone with the old elaborator |
| C77 | Dec 11 | an edit below that brings a function's kept clauses leaves a stale yes | S | Dec 11 |
| C78 | Dec 11 | a file's key holds no places, though the places of a plug-in's nodes can decide a verdict: a stale yes | S | Dec 11 |
| C79 | Dec 11 | after an edit that refuses an item, a reader's steps move with no read: a stale yes at the step limit | S | Dec 11: gone with the old elaborator |
| C80 | Dec 11 | whether the new kernel makes its second run rests on the first run's reads, which a yes did not list: a stale yes where a fresh check meets a limit | S | Dec 11 |
| C81 | Dec 11 | a file's key holds its `mod` lines in 64 bits, so a `pub` that goes from a mounted module 64 deep leaves a stale yes | S | Dec 12 |
| C82 | Dec 11 | a host's resolver that states its mounts with no project gets one key for all mounts: a stale yes after a mount has moved | S | open (listed; breaks the contract): narrowed on Dec 12 |
| C83 | Dec 11 | a host's project with two libraries of one name is asked for the first one's mark: a stale yes after an edit of the second | S | Dec 12 |
| C84 | Dec 11 | in a host's editor session a name means another module with a cache than without | S | open (listed) |
| C85 | Dec 12 | the language server publishes no change when a lower step rewrites a mounted interface | S | open (listed): narrowed on Dec 12 |
| C86 | Dec 12 | where a host keeps no file for a module, each name read as absent there holds: a stale yes after an edit | S | Dec 12 |
| C87 | Dec 12 | through an interface over a mounted folder, a mark of `instance` or a ruleset's list that moves below is not seen: a stale yes | S | open (listed): narrowed on Dec 12 |
| C88 | Dec 12 | where a host gives a module's children, a new child under the name of a late line's alias is not seen: a stale yes | S | Dec 12 |
| C89 | Dec 12 | under `--recheck-links` a named block and a later module of its name each wrote one sealed body, so interface files of two states of the sources were linked as one build, and ⊥ was accepted | F | Dec 12 |
| C90 | Dec 12 | a name that has moved between a child module and a member of a type or named block has two owners in one session, while files checked before the move are in use, so ⊥ is accepted, under `--recheck-links` too; the old elaborator had it as well | F | Dec 12 |
| C91 | Dec 12 | the same root in a host's plain steps, with no interface and no block, also with empty caches: a lower step's output brings a text that is no longer declared | F | Dec 12 |
| C92 | Dec 12 | the same root in a plain check over a warm cache, for one run: the old file is left on disk, and a kept file reaches it through a broken module's leaf of syntax | F | Dec 12 |
| C93 | Dec 12 | a link holds an axiom by its name alone: a stale output rests on a false axiom that was once allowed, and today's private axiom of that name is allowed in its place, so ⊥ is accepted with empty caches; the old elaborator had it as well | F | open (listed): narrowed on Dec 13 to steps that were not run again, and to hosts: a module that is named like a built-in one, a resolver that departs from its project, a file that is saved during the check, a check that overlaps a step below it (there also with no axiom); the faces over what AnTT fills in are C116's |
| C94 | Dec 12 | where a child became a mount, an interface lists the name and leaves the mount out, so a stale part stands for it and a text means another item | S | open (listed): narrowed on Dec 13: `--recheck-links` refuses it, but for stale rows that come through a mount |
| C95 | Dec 12 | a stale interface's copy of a set stands beside today's item of that name, so a text over interfaces binds to the old one | S | Dec 13 |
| C96 | Dec 12 | over an interface a library may be mounted where the interface shows a child, which is refused over the folder | N | open (listed): narrowed on Dec 13 to a mount at the name of a shown type, row or block, or at the interface's own mount |
| C97 | Dec 12 | a race over a warm cache: an item that another thread has published and not yet noted is read as the build's own, so a kept file is never asked about it, and after an edit an axiom that nobody accepted passes, lastingly | F | Dec 12 |
| C98 | Dec 12 | under `--allow-holes`, over a stale interface or step, a row that is passed on binds by its name alone to the item of a new owner, so ⊥ is accepted, lastingly; the old elaborator had it as well | F | Dec 13 |
| C99 | Dec 12 | joined copies of a facade's part unite their imports, so a row binds to another owner's item | S | Dec 13 |
| C100 | Dec 12 | the levels on a leaf that a host's filled module states are not in its hash: a stale yes after they change | S | Dec 13 |
| C101 | Dec 12 | a step that reaches a module of its own by a path alone shows less from an empty cache than over a warm one, so the step above gets two verdicts | S | Dec 13 |
| C102 | Dec 12 | where two checks of a host share one folder, a part states the other run's native extensions and limits, so a check above takes native code's answer with none listed | S | Dec 13 |
| C103 | Dec 12 | where the copies of a parent's part can't be joined, a stale child still counts as `pub`, so a text means another item | S | Dec 13: `--recheck-links` refuses it |
| C104 | Dec 12 | in a host's steps the list of what a facade rests on leaves out what it passes on, so over a stale step, or beside another check in one folder, an axiom that nobody accepted passes unlisted; the old elaborator had it as well | F | open (listed): narrowed on Dec 13 to a stale facade, or a text that only passes its name on, as a root above a module that was made again; each text that uses the name lists the axiom |
| C105 | Dec 13 | a host's step that is run again under other limits, and refused, leaves an old file in its folder, which the check above takes for the step's: a stale yes | S | open (listed): narrowed on Dec 13: a file in a step's folder that the step did not write can still count as its own, and a step over a shown part has to be run again |
| C106 | Dec 13 | in a host's steps a warm check accepts where an empty cache stops, after a road or a limit has changed, in two shapes; a check from source accepts too | S | open (listed) |
| C107 | Dec 13 | two rows of one module share a name, one refused and one private, so over a warm cache a reader binds to the private one: in a run that stays refused, or, where a host's fill submits a name twice, with a yes | S | open (listed): narrowed on Dec 13 to a declaration's record, in a run that stays refused |
| C108 | Dec 13 | with holes allowed, an axiom that became a hole behind a part is still listed as the axiom over a warm cache | S | open (listed) |
| C109 | Dec 13 | over a warm cache, what a facade rests on is kept under the first sort of a `mutual` block, so when another sort leaves the block and takes up an axiom, a module that only passes its name on is accepted with the axiom unlisted, lastingly; the old elaborator had it as well | F | Dec 13 |
| C110 | Dec 13 | a step whose copies of a module differ leaves it out of its interface in silence, so a stale facade's copy stands alone for it under `--recheck-links` | S | Dec 13 |
| C111 | Dec 13 | an old child's interface, left below its parent's, is read by the check above and not by the parent's step, so the copies of the parent differ and the old child counts as `pub`: a text means the old item, and under `--interfaces` alone ⊥ is accepted (`--recheck-links` refuses it) | F | Dec 13: the parent's step is refused; a mix that is left wants `--interfaces` alone, which takes files on trust |
| C112 | Dec 13 | the fixity of an operator that an interface passes on is held to nothing, so after it changes below, a text above is read by the old one, linked too | S | open (listed) |
| C113 | Dec 13 | the main kernel meets its byte limit, begins again another way and says a plain yes, so the file serves a run under more memory that would stop at the step limit: a true statement passes warm alone | S | open (fix) |
| C114 | Dec 13 | over a stale step, the name that AnTT makes for an applied line is taken by another line of the same module, so a name that is passed on means a private item's application; the old elaborator had it as well | S | open (listed) |
| C115 | Dec 13 | where a host checks on two stack sizes over one cache, a limit that the reading ahead met is not always told, so a true statement passes warm that stops from an empty cache | S | Dec 13 |
| C116 | Dec 13 | a class: what AnTT fills in, in or beneath an allowed axiom's statement, goes by the order of unfolding, which can differ by the run's route, cache or limits, so ⊥ is accepted in one run and refused in another; its faces are listed at the head of this page | F | open (fix) |
| C117 | Dec 13 | where a host's plug-in, or a name under its flat names of modules, falls back on a refused path in an allowed axiom's statement, one run cuts a cycle of paths at another edge than another (warm, cold, or over a lent file), so the axiom reads otherwise, and ⊥ is accepted | F | open (listed) |
| C118 | Dec 13 | for a host with no project, a module whose starred field is named like a module that comes to use it stays accepted over a warm cache, where a cold check stops it | S | open (listed) |
| C119 | Dec 13 | a part that a step only carries stands for a module whose file is gone, so a linked check passes where the module's refused child and unaccepted axiom are seen by nobody | N | open (listed) |
| C120 | Dec 14 | the cache tells some states apart by 64-bit sums, which the author of two states of a text can make alike: two working copies that are checked at once over one cache folder, or a host that keeps its record over lower steps' files, load a file over another state of what it rests on, and ⊥ is accepted with no axiom; with holes allowed a hole drops from the list | F | Dec 14 |
| C121 | Dec 14 | a kept cache knows a file that it judged by two lines at their old places, so a second file that holds those lines in a string literal passes for the first: after an edit, a check of one file and the edit taken back, a stale term is loaded, and ⊥ is accepted with no axiom | F | Dec 14 |
