*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## Appendix A. Concrete grammar (after layout; `⟨ ;; ⟩` virtual)

A test holds this grammar to the parser: what one accepts the other must too. `crates/antt-elab/tests/the_written_grammar_is_the_parsers.rs` reads this page.

**Tokens** (§2.1). A quoted word is a reserved word, a mark of punctuation, or a name that is a word only where the grammar quotes it (`pattern`, `instance`, `instances`, `syntax`, `←`, `*`, `+`, `⊔`, `≥`); `'0'` and `'1'` are the numerals of that value. `from` is a word, and no `Name`, only where nothing but marks stands before it on its line or in its block, no bracket is open, the line is no further line of an `open` or `from` line, and a `use` follows outside brackets, before any `:`, `=`, `;`, `where`, `mutual`, `open`, `let`, `in` or `do`. `!'x'` says that the next token is not `x`. `⟨`, `;;` and `⟩` open, part and close a layout block (§2.2). The classes: `Name`; `QName`, a dotted name; `Numeral`, one that fits 32 bits; `BigNumeral`, a larger one; `Digits`, a `Numeral` in plain digits; `Text`, a quoted text; `Proj`, `.f` or `.0` with no space before it; `Hole`, `?`, `?name` or a printed blank `?12`; `LevelBlank`, `?ℓ12`; `SyntaxOpen`, `SyntaxBody` and `SyntaxClose`, the three tokens of a use of imported syntax.

**What the rules cannot say.** The parser also refuses these, under the code that is given:

- `space-round-the-dot-of-a-group`: a space before or after the dot of `a.{b}` in a `use` line, or of `f.x` and `f.{x}` in the list of an `open` line.
- `second-module-line`: a second `module` line in a header.
- `hole-given-to-a-module`: a hole among the arguments on a `use` or `from` line.
- `two-dots-beside-more`: `..` behind a module's path in a file with more than `mod`, `use` and `from` lines, or with such a line that gives terms or names a level.
- `no-line-for-a-named-block`: in a named block, a `use` or `from` line that brings syntax, or has a glob or `..`; in `mod _`, such a line if it applies no module.
- `header-line-below-a-declaration`: below the header, a `use` or `from` line that applies no module, stands in no named block and does not begin with the name of one above; but not a `from` line in `mod _`.
- `use-above-its-block`: such a line, where the block of that name stands further down.
- `group-outside-the-header`: a brace right after the dot that ends a binder, `λ x.{…}`.
- `package-elsewhere-in-a-header`: a path that begins with `package.` in the braces of a `use` line, or in the list of a `from` line.
- `hole-in-the-value-of-an-open`: a hole in the expression of an `open` line.
- `comma-after-a-cofibration`: `[ x, ]` where `[ x ]` is a cofibration (§2.3 "Lists").
- `open-not-under-its-field`: an `open` line of a record that does not stand directly under the field that it names.
- Under several codes, a bare `←` used as a `Name` where the parser reads it as the arrow. That is right after a statement's first token or bracket group, elsewhere in the statement's own sequence, second behind a `do` block, and first in a parenthesis (§2.3 "`do`").
- In a cofibration, `∀` used as a `Name` before another name: the parser reads it as the binder.

```
file      ::= ⟨ ⟩ | ⟨ (header ;;)* (header | decl (;; decl)*) ⟩      -- every header line stands above every decl
header    ::= use | 'pub'? 'mod' Name | 'module' (lvls binder* | binder+) | 'mod' Name lvls? binder* 'where' ⟨ ⟩      -- docs/packaging.md §1
use       ::= 'unfoldable'? 'pub'? ('use' tree | 'from' path 'use' ('*' ('as' Name)? | listed) | applied)
applied   ::= 'use' '(' passed ')' (('as' Name)? | '.' '{' (branch (',' branch)* ','?)? '}') | 'use' passed ('as' Name)? | 'from' passed 'use' listed      passed ::= path (items | '..')
listed    ::= (leaf (',' leaf)* ','?)?      leaf ::= !'*' path ('as' Name)? | 'syntax' Name ('as' Name)?      -- `from a.b use c, d` is `use a.b.{c, d}`, and `from a.b use *` is `use a.b.*`
tree      ::= path ('as' Name)? | path '.' '{' (branch (',' branch)* ','?)? '}'      branch ::= tree | 'syntax' Name ('as' Name)?      path ::= QName | Name      -- right behind 'use', in no braces, a path names a module alone, and in braces an item alone; a path written with a bare last name `*`, `a.b.*`, is a glob (one QName token); `syntax` is a word only in braces and in `listed`, and a word with its pair behind it, `quote {◌}`, is that one Name
marks     ::= ('unfoldable'? 'abbrev'? | 'axiom') 'pub'?       pattern ::= 'pattern' 'unfoldable'? 'abbrev'      -- in front of what they mark; a line may be broken behind one, if the next stands further right (§2.2 (2))
decl      ::= local | 'instance' marks sig | (marks | pattern 'pub'?) (sig | Name items? body) | 'pub'? (data | record | ruleset | bundle) | ('unfoldable'? 'abbrev'? | pattern) mutual | modanon | 'pub'? modnamed | unfolding | use      -- a mark on a clause is read and then refused
local     ::= fixity | 'instance'? sig | def | open            -- all that a `where` block takes (no data/record: D3)
unfolding ::= 'unfolding' path+                                -- s4 §4.14: a line of its own. It is read wherever a decl may stand but in a `where` block, and then refused unless it stands directly under a sig, above the first clause, or first in a `mutual` block of functions or a `module _` block
fixity    ::= ('infix' | 'infixl' | 'infixr') Numeral Name+
sig       ::= Name lvls? ':' expr                              lvls ::= '{' ((!'≥' Name | '(' least ')')+ | !'≥' least) '}'      least ::= Name '≥' level        -- a definition's level parameters follow its name, before the colon: `f {ℓ} : T`, `f {ℓ ℓ'} : {A : Type ℓ} … → T`, as on data/record/module heads (no ':' or '=' inside, and the colon right after, distinguish lvls from a clause's `{x = p}` pattern)
def       ::= (!'record' items | values items?) body           body ::= '=' expr ('where' ⟨ local (;; local)* ⟩)?      -- the items are resolved by §2.4; their head after resolution must be the preceding sig's name
data      ::= 'data' Name lvls? binder* ':' expr 'where' ⟨ (con (;; con)*)? ⟩
con       ::= Name+ ':' expr | fixity                          -- several names share a type ("true false : Bool")
record    ::= 'record' Name lvls? binder* ':' expr 'where' ⟨ (fld (;; fld)*)? ⟩  -- fields optional (a unit type)
fld       ::= 'pub'? (typed | 'open' label 'use' ('*' | fields | unbraced)) | fixity      typed ::= label ('as' Name)? ':' expr      label ::= Name | Digits
mutual    ::= 'mutual' ⟨ decl (;; decl)* ⟩
modanon   ::= ('module' | 'mod') '_' lvls? binder* 'where' ⟨ (decl (;; decl)*)? ⟩
modnamed  ::= 'mod' Name lvls? (binder* | (Name | '{' !'≥' Name '}' | '⦃' Name '⦄')+) 'where' ⟨ decl (;; decl)* ⟩
open      ::= 'open' expr 'use' (fields | unbraced)            -- surface-syntax.md §2.2 "record": one record VALUE's fields; a variable or definition with `.f` projections makes no definition
bundle    ::= 'unfolding' Name '=' (path | '(' path (',' path)* ','? ')')      -- s4 §4.14, R4.14.9; at the top level of a file or of a `module _` block
ruleset   ::= ('ruleset' | 'instances') Name '=' atom          -- `instances` is a word in this place alone, before a name or parentheses that end the declaration, and not under the signature of a function whose clause it may be (s4 §4.11a); s4 §4.13 "Named sets": read as the list of a tactic's call, `(e , ← e')`, then each entry must be a definition's, a constructor's or a set's own name; at the top level of a file or of a `module _` block
fields    ::= '{' field (',' field)* ','? '}'                  field ::= opened | label '.' (field | fields)      unbraced ::= !'*' field (',' !'*' field)* ','?      -- no glob
opened    ::= label ('as' Name)?                               -- with no 'as', a numbered field `0` is opened as `«0»`
