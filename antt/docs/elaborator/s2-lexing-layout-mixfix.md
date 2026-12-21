*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## 2. Lexical structure, layout, and mixfix parsing

### 2.1 Tokens

Source is UTF-8; no Unicode normalization is applied (identifiers compare by code-point sequence); unpaired surrogates are lexical errors.
So is every character a reader cannot count on seeing where it stands, a tab included, in code or in a comment (`antt_text::lexer::is_forbidden`, one rule for both front ends).
The error is at the character, names its code point and stops the file.
Columns, for layout, count code points from 0.

Following `surface-syntax.md` §2.1 (Agda's rule): a **name** is a maximal run of characters that are not whitespace and not one of `( ) { } ⦃ ⦄ . ; , @ " « »` — **[extends]** `,` is a delimiter here, unlike Agda, because tuples `(a , b)`, level-argument lists `{0, β}` and the lists of `from` and `open` lines (`use a, b as c`) use it as punctuation and there is no pair constructor to name `_,_`. `@` ends a name and has no other use: the lexer refuses it (s3). A name, `@` and a digit with no space between them, `n@1`, has an error of its own: that is the mark which AnTT prints on a variable that a nearer binder of its spelling hides.
A **numeral** (used in `Type 0`, level expressions, the endpoints `0 1`, projections `.0`, and as a term, §4.5 "numerals") is written in one of five ways, which are Rust's: decimal digits, `31`; `0x` and hexadecimal digits in upper or lower case, `0x1f`, `0x1F`; `0o` and octal digits, `0o37`; `0b` and binary digits, `0b11111`. The fifth is the byte literal: as a word of its own, `b'`, one visible ASCII character or a space (not `'` or `\`) or an escape (`\\ \" \' \n \r \t \0`, `\xHH` up to FF), and `'`; so `b'a'` is 97. The rule on comments passes over it as over a quoted text. Behind a dot it is read only if it holds no space and no delimiter, `p.b'0'` being `p.48`. Any other run that begins `b'` is a name, and `«b'a'»` writes the name of that shape.
One `_` may stand between two digits, `1_000`, `0x9e37_79b1`: never first, last, doubled or next to the prefix, which is stricter than Rust.
Only the number reaches the elaborator. Wherever a numeral stands, any spelling of that number may stand (`Type 0x1`, `p.0b1`), except where a bare number is a record's label (in a record type, a record's value or an `open` list): that takes digits with no leading zero. (Behind a module's or a record's name it is a name: `R.0x1` is the field `«0x1»`. Behind a value it is a number: `r.0x1` is the field `1`.) Goals and the elaborator's messages show every number in decimal, while a syntax error and `antt fmt` keep it as written.
Beside a byte literal, a run is read as a numeral if it begins with a digit and holds only digits and `_`, or if it begins with `0x`, `0o` or `0b` (or `0X`, `0O`, `0B`) and goes on in ASCII letters, digits and `_` only. Such a run that is not well formed (`1__0`, `1_`, `0x`, `0b2`, `0x_1`, and `0X1F`, since the prefix is written in lower case) is an error, which says what to write.
Every other run that begins with a digit is a name: `0≡m·0`, `3kg`, `0x≡0`.
A numeral too large for a `u32` is a token kind of its own (`BigNumeral`), accepted only as a term.
The following names are **reserved words** and never identifiers: `data record where deriving module mutual use mod pub package unfoldable abbrev axiom unfold open unfolding ruleset let in do elim as infix infixl infixr Type 𝕀 𝔽 coe fcoe tcoe hcom com λ → × : = ↦ | [ ] _ ?` (a tactic's name, `rw`, is not among them: §4.13; nor are `V vin vproj in_s out_s`) (one of the letter-spelled ones written where a binder's name must stand — `(com : A)`, `{in : A}`, `λ coe.`, `let as = …` — is reported as a reserved word that cannot name a binder, at the word; not `let`, `do` or `unfold` in a Π's binder, `(let : A)`, `{do : A}`, `(x do : A)`, which gets the parser's plain refusal).
`unfold` opens the expression `unfold f g in e` (§4.15).
Most errors that take such a word for a name also say how to write it as one, `«in»`: as a binder, a declared name, a constructor, a field, a name in an `open`'s list, a leaf of a `use` line or the name after its `as`, or the name on a `mod` line.
In a pattern (the left side of a clause or of an `elim`'s case, a tuple that `λ` or `let` binds) the parser cannot tell what the word was meant as. The error it gives there ends in a note that says the same, if reading stopped at such a word, or at a sign that ends the pattern after such a word and the names it took for its arguments (not for `let`, `where`, `λ`, `Type`, `𝕀`, `𝔽`).
`deriving` is never a name, escaped or not, and gets no such advice.
`package` is the first segment of a qualified name, `package.lib.M.x` (s3); no form has it standing alone. Escaped it is a name, `«package»`. Right behind `use` the lexer leaves `package.` out of the path's token; that it stood there is asked of the text (`token::behind_package`).
A qualified name is one token, so the lexer puts off saying what its segments are. `token::segments` says it on demand: it gives each segment's kind by the classifier that the lexer uses for a word that stands alone (`word_kind`), and an escaped segment is a name. So `package.x` begins with a reserved word and `«package».x` with a name, and no later phase compares spellings to tell them apart.
So `[]`, `[[◌]]`, `+_comm`, `x=y` and `∣◌∣` are names, while the *free-standing* `[`, `|`, `]`, `=` are tokens (a system written tight, `[i = 0 ↦ a]`, lexes `[i` as a name, and the parser's error ends in the note "`[i` was read as one name").
`≡`, `⊥`, `⊤` are *not* reserved (library/user names), nor are `∧`, `∨` and `∀`, which are names of `Prim.Cof` ("Cofibrations" below).
A file's HEADER is the run of `use`, `from` and `mod` lines that it begins with; each is perhaps marked `pub`, and a `use` or `from` line also `unfoldable` (docs/packaging.md §1).
The lexer reads the header's lines as it goes (`token/header.rs`), a `use` line's tree by the parser's own function (`parse/use_tree.rs`).
It reads on through the named blocks of `use` lines right below, so that the loader knows their modules early. The first token that does not fit ends the header, and whether it may stand there is the parser's to say.
If it stands on a line of the header, the parser's refusal of it is told before whatever the lexer cannot read further down.
Marks that turn out to stand in front of a declaration are that declaration's, and the header ended before them.
The header can be lexed alone (`lex_header`), so which modules a file's header uses and which children it has is read without reading the rest of the file.
An item marked `syntax` in the list of a `from` line (`syntax ⟦◌⟧`, `syntax ⟦◌⟧ as ⟪◌⟫`) names a pair of delimiters, `open◌close`: one `◌`, each part a name by itself with no letter or digit, neither part the beginning of the other, the opener not `-` alone. One word may stand before the pair, `syntax quote {◌}`, and the pair may then also be `(◌)`, `{◌}` or `[◌]`; where the syntax is brought in, nothing else is called like the word.
From the end of the header on, the opener where a token starts begins a BODY of raw text, which ends at a closer: three tokens, the opener, the body, the closer, which the parser takes as one atom.
At which closer, the plug-in of the module that the pair comes from says (`Plugin::extent`); unless it says otherwise, and where no plug-in is at hand, at the matching one, the pair counted and nothing else looked at. (A body is wholly its plug-in's, and a reader that has the host's plug-ins and none for the module refuses.)
A body may run over several lines, and its closer heads no line for §2.2.
It is held to what a comment is held to.
An opener inside a run, and a closer with nothing open, are name characters as ever: `x ^⟦ n ⟧` and `f⟦x⟧` read as before.
A file that marks nothing lexes as before.
`?` alone is a hole; a name *beginning* with `?` (`?goal1`) is a named hole, but for `?` and then digits alone (`?12`), which is a blank as AnTT prints one and is read as `_` is, as is `?ℓ` and then digits alone (`?ℓ3`) where a level is read, while `?` elsewhere in a name is an ordinary character (`even?` is a name); `{!` … `!}` delimit a hole with contents (may nest; lexed as one token pair enclosing a token sequence).
Right behind a group's dot, and in the list of an `open` line, `{!` is a brace and the start of a name: `use M.{!}` and `open r use {!}` bring `!`.
`_` alone is the placeholder term; otherwise it is a name character like another, and marks nothing: `max_len`, `x_1`, `a__b` and `_+_` are plain names.
`◌` (U+25CC) marks an operator's argument places. The lexer refuses a word that holds one unless places and parts alternate (`◌` alone, `a◌◌b`: `hole-of-no-operator`).
In a name that AnTT's own text declares or binds, every part between those places must itself be a name: a part that written alone is a reserved word, a numeral, a hole or the start of a comment is refused, at that part (`◌in◌`, `◌↦◌`, `[◌]`, `x◌1`; Agda's rule, which refuses `_in_` with "the part in is not valid because it is a keyword").
The refusal is the scope checker's (not the lexer's, which would hold every front end's names to a rule of this notation).
The reason is §2.4's: only a name token is read as a name part, so such an operator could never be written in operator form.
The message names the name, the part and what the part is, states the rule and says what to do.
Like every scope error it refuses the declaration it stands in, not the file (on a line of the header it stops the file).
Where punctuation is glued to a placeholder (`↦ _]`, `λ_.`), the "not in scope" error says that a space was probably meant.
A file that does not parse or lay out never reaches the scope checker, so a syntax error ends in a note on the nearest such word before it: it is a likely cause (`λ_. t`; `… ↦ _]`).
What is checked is each name the text introduces: a declaration's, a binder's, a level parameter's, a record field's, the name on a fixity line, the rename `a as b` in an `open`'s list or on a `use` line, and the name under which a `use` line brings a module. A module's name or alias holds no `◌` at all (`mod a◌b` and `use M as ◌+◌` are refused).
A plain use of such a spelling that nothing declares is "not in scope", like any other.
A name with such a part is not an operator (`is_operator_name`), so where one is in scope, by another front end's doing, its parts stay ordinary words.
A qualified name's segments are not checked, since such a name can only name a row whose declaration was checked, or the first part of one; nor is a projection's field name, which can only name a field whose declaration was checked.

**Escaped names**.
`«` and `»` (U+00AB, U+00BB; Lean's) enclose an **escaped atom**: `«in»`, `«--x»`.
**A name is a sequence of atoms and holes**: `◌+◌` is a hole, the atom `+`, a hole; a name with no hole is one atom, as `max_len` is. The marks make one atom of what stands between them.
Between them stand one or more characters that a name may hold, so no white space, parenthesis, brace, `⦃`, `⦄`, dot, comma, `;`, `@`, `"`, `«`, `»` or `◌` (`[` and `]` are characters of a name).
The marks are a way of writing and nothing more: `«w»` and `w` are one atom wherever the lexer reads the bare `w` as one atom, so `«x»` is `x`, and `«then»` is `then`.
An escaped atom is no reserved word and no start of a comment, and is a name whatever it spells. For the rest it is read as any word: §2.4 takes `«then»` for a part of `if◌then◌else◌` as it takes `then`. `(then)` is the identifier.
An escape touches a hole or nothing of its name: `◌«+»◌`, `M.«in».f`, `r.«in»`, and not `a«b»`. A reserved word is no part of an operator's name, escaped or not: `◌«in»◌` is refused as `◌in◌` is.
A name is kept as one string, its canonical spelling: its atoms bare, and each hole as `◌` (`antt_text::atoms`; `token::name_spelled` is the one road from text to a name).
Two spellings are no names, escaped or not: `_`, and anything that begins with `?` (a hole, a metavariable `?3`, a level metavariable `?ℓ3`). AnTT's printers write these where names stand. What is read bare as a numeral, well formed or not, is a name in marks, `«0x10»`, `M.«0b6a»`, `«1_000»`, `«0»`; the bare `0x10` beside it is the number, and none is a part of an operator's name. (In a path a well-formed one is also found bare, `M.0x10`, `0x10.f`, as `M.in` is, but not one over 4294967295 behind a dot, nor one that stands alone behind `from` (write `from «3» use a`); a byte literal heads no path: write `«b'a'».f`. The printers tell variables of one name apart by a mark at the end, `x'`, `x''`, `x3`, `«0x3»`; after a hole or a number `x◌'3`, `0'3`.)
Nor is `deriving`, which no form uses. It is no module name segment either, nor are the two spellings above. (`where` can be a name. A segment that AnTT makes begins with `@` and is refused in a text: Appendix B.)
**An escape may stand wherever a name may stand**: in a module's name and its alias too, `use «package».M`, `use lib.«in»`, `use M as «in»`, `mod «in»`. One place takes no name but a spelling, and an escape there is refused: the delimiters after `syntax` on a `use` line.
A name part of an operator in scope cannot be bound (R1), escaped or not: `«then»` and `then` are one atom. (A label of a record type with no name may be so spelled, `record { then : A }`: §2.4.)
Outside an escape, a comment, a quoted text and a raw body, each of the two characters is an error.
Every printer that prints terms into this language writes names through `names::written`. A name that is one atom `written` escapes just when bare it would lex as something else (`«in»`); a segment of a qualified name, when the lexer would refuse it there or it is a numeral other than plain digits (`M.«0x1»`, `M.«1_000»`, `M.«b'a'»`). In a printed term, a name that begins with the opener of a syntax which the file brings has its first atom escaped too (`«⟦x»` under `⟦◌⟧`).
Most messages state a name in their prose the same way (`names::shown`), but for a spelling that they refuse as a spelling, which they show as it stands.
`+` and `⊔`, the signs of level expressions, are no level parameter's name, escaped or not.
`names::spelled` is its inverse: `antt nf` and `antt type` take a definition's name as it is written or printed, but not behind `package.`.
`antt fmt` keeps an escape as it is written, and writes the bare name `'` as `«'»`, since `b' '` is a byte.

The character `.` forms four tokens, decided lexically: (i) **qualified name** `M.N.f` — name runs joined by dots with no whitespace on either side of any dot, one token with segments; a segment after the first may be a numeral, `p.0`, but not right behind a first segment that is one (`1.5` is refused, `1.a.5` is read); whether the token is a path or the projections from a value, `r.f`, is the scope checker's to say (s3); (ii) **postfix projection** `.f` / `.0` — a dot immediately followed by a name run or numeral, which the parser takes only right behind `)`, the closer of a use of a plug-in's syntax or another projection, `(g x).f.0`: it belongs to the term that ends there, and the two are one atom; (iii) **binder dot** — a dot followed by whitespace (`λ x y. t`, `(i. A)`, `∀ i. φ`, `φ ↦ j. u`); (iv) anything else is a lexical error naming the three legal shapes (in particular `λ x.t` and `(i.A)` written tight lex as qualified names `x.t`, `i.A`; the parser refuses them, the first with "`x.t` reads as a qualified name; a binder's dot is followed by a space: `λ x. t`").
Besides, where a token begins, two dots with no third are one reserved sign, `..`, with which a record's pattern may end, and which may stand behind the path in `use a.b ..`.
In the list of an `open` line, which with no braces ends where the line does (§2.2), any other dot is the binder dot, so `f.x` is two names. A dot right before `{` is that token too: it stands between a path and its group, `a.b.{c, d}`, with no space on either side, and the parser takes it on a `use` line and in such a list alone.
`{` `}` `(` `)` `⦃` `⦄` `;` `,` are single-character tokens; `@` is unused (an error if met); `«` and `»` delimit an escaped name (above).

**A quoted text** `"…"` is one token, quotes and all (`Text`). Between the quotes stands any character but `"`, `\` and the newline, or an escape. The escapes are Rust's for a string literal: `\\ \" \' \n \r \t \0`, `\xHH` up to `7F`, and `\u{…}` of one to six hexadecimal digits that name a Unicode scalar value. A text ends on its line, and there is no raw form. A character that no text may hold stays refused inside one, and is written `\u{…}`. One text has one spelling, which `antt fmt` writes (`antt_text::quoted::write`): a character stands raw, but for `\\`, `\"`, `\n \r \t \0`, and the characters that no text may hold (`\u{…}`, lower case, no leading zero). As a term: §4.5 "quoted texts".
Comments: `--` to end of line where nothing stands before it, or a space, a line's end, or one of `( ) { } ⦃ ⦄ . ; , @ " »` (so `+_comm` and `a--b` are names, and `«--x»` is one), and nestable `{- … -}` anywhere; inside `{- … -}` only `{-` and `-}` count. In a quoted text nothing begins a comment: `"a -- b"` is a text.
That is a rule on characters alone. It ends at the opener of imported syntax and holds again after the closer: in a raw body nothing is a comment or a quoted text of AnTT's, and the plug-in is shown the text as it stands. (`quote {-x}` is refused: `{-` is one token.) What is a quoted text is told by characters alone as well (`antt_text::quoted::extent`): from a `"` to the next `"` on its line that no backslash takes along; a `"` that is not so closed is a character like any other there, and outside a body AnTT's lexer refuses it. Where a token starts right after a character that is not of that list (after `{!`, after the closer of imported syntax, at the first byte of a stretch that a plug-in or a host hands to AnTT), `--` is an error: "put a space before it".

Token kinds, then (`token::TokKind`): `Name`, `QName`, `Numeral(u32)`, `BigNumeral`, `Text`, `Rw(word)`, `ProjName`, `ProjNum(k)`, `Dot`, `Hole`, `NamedHole`, `HoleOpen`/`HoleClose`, `SyntaxOpen`/`SyntaxBody`/`SyntaxClose`, the punctuation, and the three **virtual** layout tokens `⟨` `;;` `⟩` of §2.2, which have no written form ("no brace-and-semicolon alternative", `surface-syntax.md` §2.1; the one exception is that between two statements of a `do` block a written `;` does what `;;` does, §2.2 (6)).

### 2.2 Layout

Agda's offside rule, specified as a token-stream transformer so that the grammar of §2.3 is context-free.
**Layout keywords**: `where` (after `data`/`record` heads, after `mod _ (Γ)`, and after a clause or definition body), `mutual`, and `do` (rule (5)).
The file body itself is an implicit block opened before the first token at that token's column (normally 0).

The transformer keeps a stack of open block columns.
(1) After a layout keyword, look at the next token `t`: if `t` is on a later line and its column is **greater** than the innermost open column, push `col(t)` and emit `⟨` before `t`; otherwise (next token at a column ≤ the enclosing block, or end of file) emit `⟨ ⟩` — an empty block (`data ⊥ : Type 0 where` with no constructors).
If `t` is on the *same* line as the keyword, push `col(t)` likewise (one-line blocks: `data Bool : Type 0 where true false : Bool` is legal).
(2) At the first token `t` of every subsequent physical line, with innermost open column `n`: `col(t) > n` — continuation, emit nothing; `col(t) = n` — emit `;;` (new item); `col(t) < n` — emit `⟩`, pop, and repeat the comparison against the new innermost column (closing several blocks at once; if after popping `col(t)` is strictly between two block columns it is an error: "this line starts at column c, inside the block it follows (whose items start at column n) but left of those items; …").
(3) End of file emits `⟩` for every open block.
(4) The transformer tracks the depth of the free-standing bracket tokens `( [ { ⦃ {!`: at depth > 0 rule (2) emits nothing; a line whose *first token closes the innermost open group* (`)`, `]`, `}`, `⦄`, `!}`) may stand at the enclosing block's column exactly (this is what lets a top-level declaration's multi-line `elim [ … ]` or `record { … }` end with the closer back at the declaration's own column, the formatter's shape, §7.5); any other line at or left of the innermost block column while a bracket is open, and a closer left of it, is the specific error "this line starts at column c, at or left of the enclosing block's column n, but the `[` opened at L′:c′ is still open; indent it past column n …".
Because blocks of declarations open only at declaration level — never inside parentheses, `elim [ … ]` brackets or `record { … }` braces — this replaces Haskell's `parse-error(t)` rule, which is not implemented: a clause body or `elim` that spans lines simply keeps its continuation lines indented past the block column.
(5) A `do` block stands inside an expression, and differs from a block of declarations in what follows. The transformer's stack holds blocks and brackets together, and a line is held to whichever was opened last.
- (5a) *It opens at any bracket depth*, by rule (1): at the next token's column, if that token is on `do`'s line or right of the innermost open block; otherwise it is empty, which the parser refuses. Inside it rule (2) holds, also where a bracket is open around it. A bracket opened inside it suspends it, by rule (4).
- (5b) *It ends at what belongs to the bracket that it was opened in*: that bracket's closer, wherever the closer stands, or one of its separators at that bracket's depth: a `,` or a `|`, and in the braces of `record { … }` a `;` (rule (6)).
  None of them can stand in a statement there.
  `f (do a) b`; `(do a , do b)`; `elim [ zero ↦ do a | suc n ↦ do b ]`; a record's field `x = do …;`.
  No column is looked at for this. The formatter relies on that (§7.5; `fmt::Around::astray`): it leaves such a block on a line that a plug-in began, where the block's column may be any.
- (5c) *It ends at a line that stands at its own column and begins with `where`, `in`, `=` or `use`*. None of them begins a statement, and beside (5b)'s tokens they are all the reserved words that the grammar lets follow an expression (`=` after a `let`'s type, `use` after the value of an `open`). So a clause's `where` may stand under the statements: `f = do` / `  a` / `  b` / `  where` / `    a = …`. Right of that column the word is the statement's own (a `let … in` over two lines).
- (5d) *The line that ends it may go on with the item around it*: the `where` of the clause, the `in` or `=` of a `let`, a closer, the next part of an operator (§2.3). After a block of declarations a line between two block columns stays the error of rule (2).
- (5d′) What a block ends is no arrow's domain (Appendix A: `closed+ '→'`), so a `→` right behind it is refused: `(W do …) → B` is written with the parentheses.
- (5e) *Nothing else ends it.* There is still no `parse-error(t)` rule: in `let x = do a in x`, on one line, the `in` is read into the statement and refused, and the message says to parenthesize the block.
- (5f) *A term read by itself* (a guest's: `parse_term`) stands in no block, so only its own `do`s open any and its lines may begin at any column (`layout::layout_term`). A term with no `do` passes unchanged, and `where` and `mutual` open nothing there.
(6) **Whose a `;` is**.
The innermost open bracket decides first.
If it is the brace of `record { … }` or `record r { … }`, the `;` is the record's: it parts the fields, and by (5b) it first ends every block opened in those braces.
Otherwise the `;` is the innermost `do` block's of those opened since that bracket (of all that are open, if no bracket is): it stands between two statements of that block, as a line that begins at the block's column does.
Where there is no such block it is refused, as it was: no other bracket and no block of declarations takes one.
- (6a) *What stands around the `;` decides, and nothing after it is looked at.*
  The transformer knows a record's brace by the `record` before it, or before the one token or bracket group that stands before it: `record r { … }`, `record (f x).p { … }`, but not `record R {x : A}` at the head of a declaration.
  It passes every other `;` on as it is, and the parser takes it where a `;;` could stand in a `do` block.
- (6b) *An inner block on one line takes the rest.*
  In `do a ; after λ r. do b ; c` the second `;` is the inner block's, which is the one opened last.
  Parentheses end the inner block sooner: `do a ; after (λ r. do b ; c) ; d`.
  A λ or a `let … in` that holds no block reaches as far as its statement, so in `do a ; after λ r. b ; c` the `c` is the outer block's and does not see `r`.
- (6c) *The clash.*
  In `record { f = do a ; g = b }` the `;` is the record's, as it has been since (5b).
  Parentheses give the other reading: `record { f = (do a ; b) ; g = c }`.
  What follows a record's `;` is read as a field, and where that fails after a block the refusal says whose the `;` was.
- (6d) *The block's column is still its first statement's.*
  `;` and new lines mix: `do a ; b` / `   c` has three statements.
  A line right of the column continues the statement before it, whichever way that one began, and a `;` may begin or end such a line.
- (6e) *It stands between two statements.*
  A `;` with none before it or none after it is refused at the `;`: `do ; a`, `do a ;`, `do a ;; b`, and `a ;` at the end of a line whose next line begins a statement at the column.
  A line of its own already parts the two.
- (6f) No text that was read before is read otherwise.
  A `;` was accepted only in a record's braces, where nothing has changed.
`let … in` is a single binding (`surface-syntax.md` §2.2) and opens no block; nor does a `do` block's `let`.
One consequence of rule (2) has its own report: a `mod _ (…)` header that does not end in `where` would take the members indented under it for continuation lines and fail only at some later line, so the first line indented under such a header that neither continues its telescope (`(`, `{`, `⦃`, `[`) nor is the `where` itself is reported there, naming the header and the missing `where`.
(7) The closer of an imported syntax heads no line, so behind a body of several lines a block can open, by (1), at or left of a block around it. With no bracket between the two, a later line that would go on the inner block, and that does not stand right of the column of the one around it, could belong to either, and is an error. Nor does (1) open a block at such a line. Haskell and Agda make such a block empty.

### 2.3 Declarations and expressions (grammar in Appendix A)

The parser is hand-written recursive descent over the laid-out token stream (the existing core parser, `crates/antt-text/src/parser.rs`, is the style model).
