# The listing: what `antt print X.oantt` writes

*The grammar of a checked module's listing: its items and the s-expression notation of their terms.
How names, binders and the mark `x@k` work, and what is promised about the format, is `packaging.md` §4.3a; this file adds the heads and the order of their parts.
The printer is `print` in `crates/antt-text/src/binary.rs`, which is the list of record.*

Where this grammar comes from, so that nobody overrates it: it was written down from the reader of the reference checker, which was itself made from samples and from a description of the printer.
Measured once, the reader read all 34,948 items of lib, the ports, the built-in modules and the accepted surface fixtures by it, and the reference checker then accepted all but nine, on which it had no answer, so a head those items use is read as the kernel means it.
Without the heads `def` and `eapp`, and the mark on every variable that is applied, three kinds of text could be read two ways (`packaging.md` §4.3a).
Five heads occurred in none of them then (surface texts draw all five now): `box`, `cap`, `tcoe`, `fcoe`, `clam`.
For those the items of all 303 core fixtures under `fixtures/accept` were printed once as listings, with a separate tool: each of the five occurs in 6 to 15 of them, and the reference accepted all 2,083 items.
`lit` (new in format 16) occurs in lib/native's modules, in the built-in modules `Prim.Native.Char` and `Prim.Native.String`, and in what uses them.

## The file

Lines that start with `--@` come first: the artifact's header, one `key value` a line (`module`, one `import` per imported module, `natives`, and others: `tooling.md`, "A checked file as JSON", has a table of every line).
Then the items, each after what it mentions and starting in column 0. A module that was not admitted whole has a listing too: the header's `refused` and `skipped` lines name the declarations that were not admitted. A part of a module (`packaging.md` §4.3a, "Parts") has a comment line before each cluster of items, and a definition whose body the part leaves out has no `=` line: only the comment line after it tells it from an assumed one. A source-only mark has its header alone.
Then comment lines (`--`) on what the module read of other modules.
A term is written out as a tree, though the file's nodes are shared. An item that has more than 5,000,000 nodes as a tree, or nests too deep for the stack, has no listing: `antt print` puts comment lines in its place, with its name and, if that can be listed, its type, lists the other items and exits 3 (nothing is wrong with the file).
The tokens, comments, quoting and layout are the core text format's (`crates/antt-text/src/lib.rs`; for what stands between a name's quotes, "Names" below).
The printer writes no comment but whole lines that begin with `--`.
Where it cannot print a part of an item there is no listing.
A reader whose yes is to cover the whole listing (the reference checker) takes any other comment, and any name that begins with `‹`, for an error all the same.
That reader also takes bare digits that begin with a zero, `0` apart, for a name and no number; it stops where an external field's type is `I` or names a sort of its own declaration, and at a system as an index term of a sort in a header.
A name stands bare only if it reads back as that one name whatever stands before and after it; otherwise it is quoted. So a name that begins or ends with `-` is quoted: `{-a}` would open a block comment and `{b-}` close one. Most names that AnTT made hold an `@`, and those are quoted too: `"M.f.@unfolding"`, and with a mark `"f.@elim"@0`.
A number stands bare as a label of a `Sg` or `rec`, as a projection's label, and where a variable means such a label (a label binds in the fields after it, and a variable is written as its binder is), if it is spelled as one writes a number, in at most nine digits: `01` is quoted. Everywhere else a name spelled like a number is quoted: `(lam "7" "7")`, `(def "7")`, `{"0"}`. So a declared record's field `7` is `"7" : t` in the header and `"7"` as a variable, and `(. r 7)` in a projection. (An honest module can have one: an auxiliary definition made under an unnamed component of a `×` type has binders spelled `0`, `1`.) For the mark `x@k` a label `7` and a binder `"7"` are one spelling.
A character that cannot stand for itself between quotes is escaped ("Names", below).

```
definition   f {α β} : t                    -- the level parameters are left out when there are none
             f = t
assumed      f {α β} : t                    -- no = line: admitted by its type alone (an axiom; under --allow-holes also a body that has holes or was refused)
sealed       sealed f {α β} : t             -- no = line: a sealed constant (kernel/sealed.md)
symbol       symbol p ≤ t                   -- a proposition symbol with its bound, always written, ⊤ too (kernel/sealed.md)
record       record R {α β} (p : t) … : Type ℓ where
               l : t                        -- one field a line
data         data {α β} (p : t) … X : (x : t) → … → Type ℓ | Y : … where
               c : (x : G) → … → X p … e … [φ ↦ t | …]      -- one constructor a line; the boundary only if it has one
field type   G ::= t                        -- an external field
                 | 𝕀                        -- a dimension
                 | X p … e …                -- a recursive field; X is a sort of this declaration ("A sort in a header", below);
                                            -- the parameters p are variables, marked by the same rule as any
                 | ((z : t) → … → X p … e …)    -- the same with infinitary domains
```

In a `data` header the level parameters and parameters come before the first sort's name, unlike in the text format.
After `Type` in a header a level needs no brackets.

**A sort in a header.** In a constructor's line the sorts of the declaration are names like any other, bound outside everything else in the line.
A sort is written as a variable so bound would be. It stands bare where no nearer name has its spelling and it is none of the seven constant words (`I i0 i1 F top bot *`). Otherwise it has the mark: `D@1` under one nearer `D`, `F@0` for a sort named `F`.
So one bare word as a field's type is read as it would be in a term: one of the seven words is the constant, and any other word is the nearest name of its spelling. If that name is a sort, the field is recursive.
- **Which names a sort's mark counts**: those a variable's mark counts at the same place. At a field's type and at the target's head these are the parameters and the external fields before it, and in a recursive field's type also the binders of its domains. A recursive field and a dimension bind in the boundary only, so they are not counted: `c : (D : D) → D`, a recursive field named like its sort, is all bare.
- **The sorts are bound outside the parameters**, those of a `mutual` declaration alike. With a parameter `D` the sort `D` is `D@1` in every constructor's line, and `D@2` under one more `D`.
- **Only a lone word can be either.** `D p e`, several words with no brackets around them, can only be a sort applied. A head there that does not mean a sort by this rule, such as a bare `D` under a variable `D`, is a fault of the listing, and a reader refuses it.
- **A listing does not say which printer wrote it.** In `data D : Type 1 | E : Type 1 where`, `c : (D : (Type 0)) → (r : D) → E`, an older listing's `(r : D)` meant the sort. By this rule it is an external field: another declaration, and well formed. So a listing is read by the reader of its printer's own commit.

Core text has a declaration's own sorts in the same place, outside the local bindings ("What a name means in core text", below). What a mark counts differs: in core text a recursive field and a dimension count too.
A sort named `_` goes by the same rule. Every name that a mark counts there is counted even if it is spelled `_`, an unnamed external field's included: in `data _ : Type 1 where`, `c : (_ : (Type 0)) → _@1`, the target is the sort.
(Were a sort to stand bare whatever is nearer, a variable of its spelling, as a lone field's type, would be written `D@0`. A header in which a sort is spelled like a nearer name or like a constant word could then be read two ways, and the reference checker's reader would stop there. An honest file could meet that: one that belongs to no project and declares `data F`. No command lists such a file yet; a Rust caller can.)

## Names

*How a name that a text could not otherwise hold is written between quotes, in core text and in listings alike. The kernel does not refuse such a name, so the printers escape. Both readers and the printers take it (`antt_text::names`; the reference checker's lexer). "Today" below is the state before any of that, and "then" the state since.*

*Where AnTT falls short of it: a message of AnTT's about a core file states a name as it is, and the whole message is then made fit for one line, with an escape for the line end and for every character no text may hold. So a double quote or a backslash in a name stays as it is there, and the empty name is written as nothing. As a variable `_` has a spelling only where it is a label or a declared record's field. (`"_"` and `_` are one token.) In core text a name that cannot be renamed (a label, a declared record's field, the `*` under which `λ [φ].` binds its proof) hides whatever else is spelled like it. What is meant past it the printers write with a mark, `c@1`, `"*"@1` ("What a name means in core text", below); printed without the mark it would be read as something else. `antt nf` and `antt type` take the name on the command line as it is, not by its pieces. The `--@` header lines of an artifact are printed as the file has them.*

**The characters that cannot stand for themselves in a quoted name**, called E below, are exactly:
- `"` (U+0022) and `\` (U+005C);
- the line end, U+000A;
- every character that no AnTT text may hold anywhere: a control character (General_Category Cc), white space (the property White_Space) other than the space and the line end, and every character of the generated table `crates/antt-text/src/invisible_table.rs` (invisible, blank, format, private-use, right-to-left and unassigned characters, by Unicode 15.1.0).

The space is not in E, also at a name's ends. In a lexer with a test `is_forbidden` for the characters that no text may hold: `c == '"' || c == '\\' || c == '\n' || is_forbidden(c)`.

**A quoted name** is `"`, then zero or more pieces, then `"`. A piece is
- a character that is not in E, which stands for itself; or
- `\u{H}`, which stands for the character with the code H, and that character must be in E. H is one to six hexadecimal digits, in lower case, with no leading zero, except that U+0000 is `\u{0}`.

**Everything else is a lexical error**:
- inside quotes, a backslash that does not begin such a piece (`\n`, `\\`, `\u{}`, `\u{12`, seven digits, upper case, a leading zero, a code that is no Unicode scalar value);
- an escape of a character that is not in E (`\u{61}`);
- a backslash outside quotes and comments, wherever it stands, also in a word or after a projection's dot (but AnTT's own reader takes a native literal, `\nat 5`, in core text);
- an opening quote with no closing quote on its line (a raw line end is in E, so it is no piece).

So a name has exactly one quoted spelling, for one version of the table.

**`""` is the empty name**, a name like any other, also as a label. **No reader may use the empty string, or any other string that a text can spell, inside itself for a binder that cannot be named.** With the escape a text can spell every string. So the placeholder is no string at all: an option, or a flag beside the name. (`_` alone will not do in core text's readers: they find a label `_`.) With the empty string, `Path A "" ""` would resolve to the hidden dimension of the path, which is a false reading.

**In a comment line and in a line of a report a name is never written raw.** It is written as its pieces, without the quotes, that is the inside of its quoted spelling; or, where the line has it in quotes today (a listing's `-- "NAME": assumed — …`), in its quoted spelling. The empty name alone always keeps its quotes: `""`. Neither form holds a line end or a control character, so a name cannot end a line or forge the next. A name with no character of E in it is written as it is today. This holds of the comment lines a printer writes (`--   interface    Prim.Id 45bf…`) and of every line or message in which a READER states a name it has read: `PATH: accept NAME`, `reject […] NAME: why`, "`x` is not in scope". Also of a name inside a term, a type or a token that a message shows, and of `x@k`. Where a line is searched for a name, it is searched for the pieces.

**Reading the pieces back.** Two names never have one pieces form: the backslash is in E, so a backslash there always begins an escape, and a raw `"` never stands there, so `""` can only be the empty name. After `accept ` and `ASSUMED ` the pieces run to the end of the line, and nothing may trim them: a name may begin or end with spaces, or be nothing but spaces. In the other three kinds a name that holds `: ` cannot be cut from the reason, as today. Where a comment line holds more than one name, or a name and something else (`NAME HASH`, `DATA CONSTRUCTOR`, `a, b`), a name with a space or a comma in it cannot be cut out, as today. So no verdict may rest on a comment line.

| the name | today | then, in a term | then, in a comment or report |
|---|---|---|---|
| `a"b` | core text: `"a"b"`, which reads as something else; listing: refused | `"a\u{22}b"` | `a\u{22}b` |
| `a`, line end, `b` | the same | `"a\u{a}b"` | `a\u{a}b` |
| `a\b` | `a\b`, bare | `"a\u{5c}b"` | `a\u{5c}b` |
| a zero-width space | written bare, and both readers then refuse the whole text | `"\u{200b}"` | `\u{200b}` |
| the empty name | `""`, a lexical error | `""` | `""` |
| `std.Path.refl`, `-a`, `a b` | `"std.Path.refl"`, `"-a"`, `"a b"` | the same | `std.Path.refl`, `-a`, `a b`, as today |

**A later Unicode table.** Both readers and the printers of one build share one table. A newer table takes code points out of E (Unicode 16.0 and 17.0 have already assigned 9,988 that this table refuses). A listing from an older build that escapes one of them is then refused by the newer reader as a needless escape, and a newer listing is refused by an older reader, as it is today. Neither is ever read as something else. A program that gives no verdict, such as a translator, may decode any well-formed escape and needs no table.

**Why one form, and not `\"`, `\\`, `\n` beside it.** Each short form is one more rule in two lexers and a printer. **What it costs**: the backslash is an ordinary name character in the surface language, and `◌\◌` is a natural name for set difference. None exists today, but one would print as `"◌\u{5c}◌"` in core text and listings. If that weighs more, `\\` as the backslash's only spelling keeps every property above.

**Why not Lean's way** (anything up to the closing mark, line breaks included): a text holds only what a reader sees, no token runs over a line's end in either lexer, and the closing mark itself would still have no spelling.

