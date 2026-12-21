*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## 1. Pipeline and crate boundary

### 1.1 Crates

None of these is trusted for the typing of terms, but for the session's door to the kernel and its cache (`docs/what-accepted-says.md`); the kernel that decides is `antt-judge`, behind a boundary of bytes (`docs/kernel/judge.md`, `wire.md`).

| crate | what it does | chapters |
|---|---|---|
| `antt-tree` | what crosses between the parts: the tree of a group, rows of the table, the looks at other declarations, a tactic's task, findings, what a group gives back | |
| `antt-values` | the elaborator's own copy of the kernel's evaluator and conversion, with blanks; read-back; the writer of the wire's bytes | §5 |
| `antt-refiner` | the core: from the tree of a group to the parts that the kernel is given | §4, §5, §6 |
| `antt-matches` | the compiler of matches, over a trait that the core implements | `matches/` |
| `antt-tactics` | tactics, each a function from a call's task to a term | §4.13 |
| `antt-elab` | the front end (lexer, layout, parser, scope, operators), and the session: files, modules, tables, the cache, the choice of kernel (`door` is in `antt-text`), the words of messages, reports, the formatter, editors, plug-ins, the prelude | §2, §3, §7 |

[`crates.md`](crates.md) says more of each.
Surface files are `.antt`; the core format (`.core.antt`, crate `antt-text`) serves fixtures and `antt print`.
One rule of §4 has one site.
A rule uses conversion, head forms, binding, evaluation, and term constructors whose premises it has just established (Slattery–Sterling §4; cooltt's refiner is the model).

### 1.2 Phases, and what flows between them

```
bytes ─lexer, layout, parser→ concrete tree ─names, operators→ syntax tree ─lowering→ one Tree for each group
Tree + looks ─core→ parts (items, questions) ─wire→ kernel: yes | no | limit
             ╰→ rows, findings, goals, open blanks, notes, hovers ─session→ report
```

1. **Lexer and layout** (§2.1, §2.2): tokens with byte spans, and virtual block tokens by the offside rule.
2. **Parser** (§2.3, Appendix A): declarations, binders, brackets; an expression is an *application sequence*, whose operators are not yet known.
   Comments and line breaks are kept for the formatter.
3. **Names and operators** (§3, §2.4): each name is led to its binding, each sequence becomes an application tree.
   A *group* is a declaration, or a `mutual` block.
   What hangs on a type (the names that an `open` line brings) is asked of the core.
4. **The core** (§4 to §6) reads one group in one task.
   All that it learns of other declarations comes through a *look*, which records its read for the cache: rows (kind, skeleton, levels, marks, what determines an implicit), and items, loaded when first needed.
   It puts each item and question to the kernel as it is finished, and withdraws all if the group is refused.
   Its terms, reads and limits are a function of the group and of what it read.
5. **The session** enters the rows, and words what the core found: a refusal is data (kind, code, place, parts), and the core makes no sentence but for a fault of its own.

A lexical or parse error stops the file.
A scope or fixity error rejects its group, and later groups that name what it would have declared are skipped (§3.4 lists the few errors that stop the file).
So it is with an elaboration error; under `--allow-holes` later groups are read against the signature, if only the body was refused.

### 1.3 What the elaborator shares with the kernel

With the kernel that decides, nothing but bytes.
`antt-values` began as a copy of `antt-judge` and follows its rules of evaluation and conversion, so that what the core finds equal the kernel finds equal; a fault in the copy admits no ill-typed term, but it can refuse a right text, cost time, or fill a blank or an instance otherwise, and so change what a statement means.
It adds blanks (§5.1): a stuck head that the readers of values resolve once it is solved, and a host that conversion asks (§5.8).
Items come into it on trust, as the kernel has admitted them.
The session reads each item into its own terms and puts it through the doors that all items take, so what is printed and cached is what was judged.
