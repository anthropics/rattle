# Libraries, imports and the build

§1 (imports), §2.2 (libraries, the tree of modules, the project file) and §4.3a (the checked-module artifact and the cache) describe AnTT as built.
The Bazel integration (§3) is not built.
§4.1 and §4.2 say what an artifact must and must not contain, and §4.4 how much cutoff it buys; proposals are marked as such.

## 1. Imports

### 1.1 The grammar

A file begins with its HEADER: its `use` lines, its `mod` lines and perhaps one `mod … where` line, which names the file itself, above every declaration.
(That they stand above every declaration is the implementation's choice: §1.2 item 5. A `use` line may also stand below if it applies a module, stands in a named block or begins at one, and a `from` line in `mod _`.)
No line of a header makes a kernel item, but for the file's own `mod … where` line, if it binds terms, and a `use` line that gives them.
A `use` line is an import of either form, `use a.b` or `from a.b use c, d`, and a *leaf* is one thing that it names: the module of the first form, each item of the second.

```
header ::= ( 'unfoldable'? 'pub'? import | 'pub'? 'mod' Name | 'mod' Name levels? binder* 'where' )*
import ::= 'use' module ('as' Name)?                      -- the module itself
         | 'from' module 'use' (item (',' item)* ','?)?   -- items of it
         | 'from' path 'use' '*'                          -- a glob: of a module below the file's own
module ::= path (argument* | '..')
item   ::= path ('as' Name)? | path '.' '*' | 'syntax' Name ('as' Name)?
path   ::= Name ('.' Name)*
```

— `use a.b.c [as d]`, `from a.b use c [as d], e.f, …`, `from a.b use *`, `from a.b t use c` and `mod B`, each perhaps marked, a `mod … where` line, and nothing else: no `hiding`, no separate `renaming` clause, no `open` of a module.
(Older spellings are still read: `use a.b.{c, d}`, `use a.b.*`, `use (a.b t).{c}`, `module _`, and a header line `module Γ`. `antt fmt --turn-imports` rewrites a file.)
(`from a.b use *` is a glob, for a module below the file's own and for no other.)
(`from` is not reserved: it is a word only where it begins a line or a block, marks apart, and a `use` follows, there or on the indented lines below, outside brackets and before any `:`, `=`, `;`, `where`, `mutual`, `open`, `let`, `in` or `do`.)
(There is an `open` for one RECORD VALUE's fields, `open t use …` — `surface-syntax.md` §2.2 "record" — which is no line of the header: it takes a value, its list is mandatory (in a record's body `use *` serves too), and its names are block-scoped and are no names of the module.)
(A long list goes on indented lines. The optional trailing comma is the separator convention of `surface-syntax.md` §2.1.)
(A leaf of a `from` line may be marked `syntax`, as in `from Rattle.hello.copy_in use syntax ⟦◌⟧, function`.
A marked leaf is SYNTAX that a plug-in's module exports: a pair of delimiters that encloses raw text from the end of the file's header on, with or without a word before it, `syntax quote {◌}`.
`syntax` is a word only there.
A module under a root that a registered plug-in owns is no file: the program that embeds AnTT supplies it (§2.2, "A library whose modules come from code"). Beside what its text declares, such a module may export tactics (`elaborator/s4-bidirectional-rules.md` §4.13), which are ordinary names: they are brought in with no mark.
The `antt` binary registers none that exports syntax, so it neither checks nor formats a file with a marked leaf.)

What each part means:

- **`mod B`** says that the module has the child module `B`.
  A file is a module only because its parent's header has that line (§2.2).
  The child's name is a name of the parent like any other: private, unless the line is `pub mod B`.
- **`mod X {ℓ} (A : Type ℓ) where`**, with declarations indented below it, is a *named block*: a module that is a part of its file. It stands wherever `mod _` may.

  ```antt
  from c.Nat use ℕ

  pub data Bag : Type 0 where
    empty : Bag

  pub mod Bag where
    from c.Count use count
    pub card : Bag → ℕ      -- `card` or `Bag.card` in here, `Bag.card` below, `c.P.Bag.card` in other files
    card b = count b
  ```

  - It is a section over its parameters, whose types are determined by themselves, as on a file's own `mod … where` line, and it sees what stands above it. What it declares is an item of the file, `c.P.X.f`. Its names, fixities and instances end with it; a line `from X use f` below it brings them back, and `use X t` gives the parameters that the place does not share with `X`, below the last opening of `X`. Behind a name that has arguments for what is around `X`, as in `use N.X t`, it gives the rest of the terms.
  - Its `pub` names are a table, and `X` is a row for that table in the block around, `pub` if it is so marked. Other files treat it as any such row: paths, `as` and passing on. But a glob of its file leaves it out, as it does a child; a block inside another is not passed on by itself; and a line that brings a block covers no module that a glob brings. A name with no `pub` is written in `X` alone. One with `pub` mentions nothing private, even if `X` is private, so the block of a private type has no `pub` lemma about it. Private fields and the right to unfold go by the file.
  - `use` lines stand in it, so it can gather names from several modules under one name. They bring no syntax and have no glob or `..`; a `pub` line passes on items alone, and nothing that was given terms or level parameters, nor an item of this file that lacks some of the block's parameters. Below a block, `pub from X use f` passes its names on. A line's first name is read in `X`, less what the line itself brings, then in the blocks around and the file; it may be a type that a line has brought, for its members, `from ℕ use zero`.
  - It may be opened again further down, with the same mark. The first opening declares the parameters, and a later one lists them all under the same names, `mod X {ℓ} A where`, but for those that are written `_`, which it leaves out. It stands directly in the same block as the first. What the earlier openings declared and brought holds there again, beside what has been declared since. The openings are one block: a name is declared once, and a fixity holds in all. Between them `X.f`, and a line that takes from `X`, have what stands so far, and no line applies `X` or a block in it. In any of them every name of an item of `X` is at the parameters of `X`, but for its whole path.
  - `X` may be spelled like a type or a definition, brought or declared beside it (§1.2: a type's members come first). No item of `X` is spelled like a member of a type that is declared beside it, or brought there below the header. A `pub` definition wants its block `pub`. If `X` itself declares or brings something under the name `X`, that is what `X.f` begins at inside it. At the top level it is refused beside a child or another module's name, and anywhere under the name of a constructor in scope.
  - Goals and refusals write `f` inside `X`, `X.f` below it, and the whole path where a nearer name hides those; a name that `X` keeps is a mark outside it. `antt type` and `antt nf` take `X.f` and print for a place outside the blocks.
  - A `pub ruleset` or a `pub` set of `instances` stands in a named block only where no parameters do, those of the file's own line included; so does any set in a `mod _` there. Elsewhere its members are brought by name, `from X t use f`, or the block is made a file, whose sets are applied with it.
  - In all the openings of a block a name means one thing: above the line that declares or brings it there it is refused, before a dot too (but for a constructor that a `mod _` inside the block brings: a known fault). So is a name that the file declares further down, which outside named blocks may still begin a library's path. A block's name for a thing hides what the blocks around and the file have under it, but for this: constructors go on sharing it; after `from T use T` the path `T.f` still reaches the module, behind a type's members; a module or a block leaves what the prelude alone has; and no line takes an instance out of the look-up. A line outside named blocks hides no block, and if it applies nothing it brings new names alone: an item beside its block, or beside a module that a line of the same block brings, and a constructor count as new.
- **`use a.b.c`** brings ONE name into the module, `c`, and nothing else.
  There `c` is a module, by its `mod` lines or by a row of `a.b`'s table that denotes one, and its names are then written `c.x`.
  An item always stands on a `from` line, `from a.b use c`: `use a.b.c` for an item is refused, in words that say how it is written.
  Provenance is then explicit at every use: a file's text says where each name that it uses comes from.
- **`from a.b use c, d.e`** brings one name for each leaf of the list, here `c` and `e`.
  Lists do not nest. An empty list, `from a.b use`, brings nothing, but its path has to lead to a module, which the file then needs. The path is read like a path in a term. In `from a.b t use` the arguments are checked.
  A leaf of the list is an item, and may itself be a path: the longest beginning of the whole path, `a.b.d.e`, less its last name, that is a module is the module, and what is left is looked up in its table.
  A leaf of the list that ends at a module and at no item is refused, in words that say how it is written: `use a.b.c`, on a line of its own.
- **`mod B {ℓ κ} (A : Type ℓ) where`**, with no indented body, makes the whole file one section over these parameters, as `mod _ … where` does for a block: every declaration takes all of them, used or not, and a child module does not see them. `B` is the last name of the path by which the library's own texts name the module. It may stand anywhere among the header's lines, and its types may use what any `use` line with no terms brings.
- **`from a.b {ℓ, 0} t use c`**, **`use a.b {ℓ, 0} t`** and **`use a.b {ℓ, 0} t as N`** apply the module `a.b` to arguments for the parameters of its `mod … where` line. In the header they are over the parameters of this file's own `mod … where` line.
  - *Levels alone:* one for each level parameter, written out. (A host that builds a module makes the line by `Builder::module_line`; what it passes over a line with a bound is joined with the bound, as in a text.) The terms stay to be given at each use.
  - *Terms:* as in a call, every explicit parameter is given, and levels, implicit and instance arguments may be left out. The line is elaborated once, so what is left out is solved there or the line is refused. No hole may stand in it, and a private instance that does not unfold everywhere is not looked up for it: write it. Such lines are read after the globs, whose names they do not cover, and in their order (one whose path begins with another's name after that one), after the `mod … where` line: an argument may use the names of those above it, and the `mod … where` line none of them. `antt check` counts the definitions that it makes for them as declarations.
  - *What a name means:* its item at those arguments. `c` and `N.c` mean `a.b.c {ℓ, 0} t`, and what is written after the name is for the item's own parameters. A name means what the line that brought it says, so two lines may apply one module differently under different names, and the path `a.b.c` to the module that declares `c` passes nothing. A `use` path that begins with `N` keeps its arguments; a glob there is refused.
  - It is notation: no item is made for a name. It holds for the fields and the derived definitions (`T.Below`) behind such a name, for an instance, for a lemma in a tactic's list and for the members of a `ruleset` (but below the block that holds the line a set's member has lost them: a known fault). Constructors and names in patterns get nothing from the line. Nor do the children of `a.b`, and a leaf that leads into one is refused. Right behind a name for a module that was given terms, another module that takes terms and gets none, a child or one that is passed on without arguments, is not applied: its names are refused, and so is a line that brings it with no arguments (but not a library that the reader's project mounts there: a known fault). So are the names of a module that takes terms and that such a module passes on in turn (`Up.D.O.o`): give it its terms on a line, `from Up.D.O t use o`. An argument that is more than a name is kept in a definition that no text can write, and that unfolds everywhere. (A host gives terms by `Group::arguments`, or by a `let` around the term if they name its variables, `Var::gives`. Its module takes terms by `Group::parameters`.)
  - *Passing on:* what `a.b` passes on by `pub from d {κ + 1} u use e` is taken at the arguments that the two lines compose to. Without arguments for `a.b`, `e` is refused, but in two cases: the line names none of `a.b`'s parameters (with terms: `a.b` has none); or it gives just `a.b`'s levels in order, none with a bound, and then `e` takes levels as `d.e` does. (Of a member of a `ruleset`, what is not given is the tactic's to find.)
  - *Two dots:* `from a.b .. use c` makes the parameters of `a.b` this file's, and passes them on as they are (Agda's `module F = a.b using (c)`). Whoever names the file gives it what `a.b` takes, or nothing, and a name that it passes on means what it means through `a.b`. The parameters have no names here, so the file holds only `mod` and `use` lines, and these give a module no terms and only numbers as levels. Several lines may have `..` if their modules take the parameters of one file's `mod` line, or as many levels and no terms. A line with no `..` passes nothing of them, unless its path begins with a name that such a line brings; an empty list takes nothing. (A host states `Passes::same`.)
  - *Among declarations:* such a line may also stand at the top level of the file or in a `mod _` block, where it sees the block's parameters and the declarations above it. Its names hold from the line to the end of the block, as those of an `open` do: they may hide an imported item's name, and with it, outside named blocks, an instance that no other name means (constructors go on sharing a name), are no names of the module, and take no `pub` (but see named blocks). Its path is read as a path in a term is. If one line brings an item under a name and a later line a module, or the reverse, a path that begins with the name is refused above the later line. It stands in no `where` or `mutual` block.
  - A fixity line may name an operator that a line among the declarations of its block brings, or a header line that is read after the file's `mod` line: `from Conn P use sep as ◌∗◌` with `infixr 35 ◌∗◌`.
  - Goals and refusals write a definition or a type by such a name where it stands at those arguments, and in a computed form also at what they compute to. Fields, instances, `antt type` and `antt nf` may use other names.
- **`from a.b use *`**, a glob, brings every name of the module `a.b` that the file may see.
  `a.b` must stand below the file's own module, at any depth; every other glob is refused.
  The module that the path leads to counts, not the path as written: a path may go through a row of a child that leads out of the family.
  It is there for a module that passes its children's names on: `mod Basic`, `mod Image`, `pub from Basic use *`, `pub from Image use *` in `c/Set.antt`, after which others write `Set.x`. (A child heads a path in its parent's text, §1.2; `pub from c.Set.Basic use *` says the same.)
  It need not be `pub`.
  - *What it brings:* a row for each row of the child's table, and a parent sees a child's `pub` rows alone.
    So its items, constructors too, and the modules that it passes on by `pub use`.
    Not its own children: a `mod` line makes no row, and a grandchild is passed on by a leaf that names it, `pub use c.Set.Deep.Er`.
    Not syntax, nor an item that a leaf would be refused for want of the child's arguments.
  - *What the file names itself covers what a glob brings:* a declaration at the file's top level, in a `mod _` block or in a `mutual` block, further down too; a leaf, within its kind; a `mod` line.
    A leaf that names an item covers the glob's items of that spelling, and one that names a module its module: the two kinds share a spelling (§1.2 item 5).
    What an `open` line, a `where` block or a binder brings is no name of the module: it hides a glob's name as it hides a leaf's, and the row stays.
    What is covered makes no row, so it is not passed on either.
    But a leaf that names the very thing that the glob would bring under that spelling is the same thing by two lines: one row, with the marks of both (§1.2 item 5, "Passing on").
    A leaf that names a module, under whatever name, also covers a glob's row for that module: a module has one name in a file (at each choice of levels).
    So a leaf without `pub` that gives the module another name passes it on under neither name, though a `pub` glob stands beside it.
    The order of the lines decides nothing.
    A glob's name in turn covers what lies further out, the prelude's names and the libraries': so a child's new `pub` name can change, in silence, what the text of the file that globs it means.
    So can a module that the child comes to pass on: beside a definition `X` that a leaf names, `X.v` is then the module's `v`, and the field is written `(X).v`.
  - *In a `use` line a glob's name covers no library in silence:* a row that is spelled like the first name of a `use` line of the file, where that name means a library, is refused, as a declaration so spelled is. That line is written behind `package.`. (The path before an empty list goes by the glob's name.) This holds for lines of the header alone: below it the glob's name wins (a known fault).
  - *Two globs that bring two different things under one spelling are refused* at the second; a leaf that names one of them settles it.
    One thing by two globs is one row.
  - *`unfoldable from a.b use *`* passes the right to unfold on where a row has it, and refuses nothing.
  - *The spelling:* `*` is the glob where it stands alone behind `use`, or last behind a dot in a list: `from c.Set use Basic.*, Image.*`.
    It takes no `as`.
    An item that is itself named `*` is escaped, `from a.b use «*»`, and so it is behind a dot, `from a use b.«*»`.
    No module is named `*`.
  - *No `use` path begins with a name that only a glob brings,* since the modules that its `use` lines need are read off its header, with nothing checked (§2.2). (The path before an empty list may, and so may a line below the header.)
- **`as`** renames what a leaf brings: `from a.b use c as d`, `use a.b as Y`.
  There is no other renaming mechanism.
- **`pub`.**
  A name of a module `M`, whether `M` declares it, brings it in by `use` or declares it as a child module, can be named from `M` and from the modules below `M`: its children in the tree, and theirs.
  `pub` opens it to everybody who can name `M`.
  Every step of a path is tested, so a `pub` name of a private module is out of reach for whoever cannot name that module (but for the known fault under `pub use`, below).
  `pub` takes no path: there is no `pub(crate)`.
- **`pub` on a `use` line**, `pub use a.b` or `pub from a.b use c`, passes a name on: whoever can name the module can then name it there, under the name that it has there.
- **Data types are like Rust's enums, records like Rust's structs.**
  A constructor is as public as its data type.
  A record's fields are marked one by one.
  Outside the record's module and the modules below it, a private field cannot be projected, opened or named, and `record { … }` cannot make a value of a record that has one.
  That is a rule about names: what a text may write.
  The scope checker tests it, and the elaborator tests `r.f` and `record { … }`, which find their record by type; `omega` and `search` pass over a hidden field where they go through a record's fields, but by other roads a tactic's term can still hold one.
  Unification, η, conversion and the kernel know no visibility, so a value of such a record can come to stand in a term that AnTT makes for a text outside (a blank that η fills, `rw` over a goal that holds one), and a Rust caller of the kernel's API can build one.
  Another road is `coe` along a path in a parameter; a module that wants more than a rule about names states it as a condition in a type.
- **One name, one meaning in a module.**
  A name brought by `use` is a name of the module like a declared one, so a declaration of the same spelling is refused, but for constructors (§1.2).
  One of the two is renamed; the name that the `use` line brings is renamed with `as`.
  What the prelude brings unasked can still be hidden, and what a glob brings is covered by whatever the file names itself.
- **No cycles.**
  A file is checked against the checked results of the files that it imports, so those come first, and of a parent and its child only one can `use` the other.
  So a parent that passes on names of a child cannot also lend that child its private names; a private sibling (`mod Internal`, with `pub` names in it) does that job.
- **`unfoldable`** in front of a `use` line says who may unfold what the line brings, not who may name it (`elaborator/s4-bidirectional-rules.md` §4.14).
  The marks come in the one order `unfoldable pub`.
- **An example**, three files of a library `shop` (checked as it stands):

  ```antt
  -- src/Lib.antt, the root
  pub mod Stock
  mod Till
  from Stock use Coin                 -- for a child's names a parent writes a line like anyone

  pub Purse : Type 0
  Purse = Coin

  -- src/Stock.antt
  pub data Coin : Type 0 where
    penny : Coin                      -- as public as Coin

  pub record Item : Type 0 where
    pub label : Coin
    cost : Coin                       -- private

  unfoldable pub cheap : Item
  cheap = record { label = penny; cost = penny }

  unfoldable pub price : Item → Coin
  price i = i.cost

  -- src/Till.antt
  from shop.Stock use Coin, penny, Item, cheap, price

  shown : Coin
  shown = cheap.label

  a_penny : Id Coin (price cheap) penny
  unfolding price cheap               -- both are `unfoldable` in Stock; with plain `pub cheap` this line is refused
  a_penny = refl
  ```

  In `Till`, `cheap.cost` is refused (the field is private), and so is `record { label = penny; cost = penny }` (a `record { … }` must name every field, and `cost` cannot be named outside its module and those below it).
- **`Prim`** (the prelude module, `elaborator/s1-pipeline.md` §1.4 — its surface text plus the kernel's own builtins `Fiber`, `IsContr`, `Equiv`, which the kernel admits as `Prim.…`, plus the tactics, which stand for code of the elaborator: `elaborator/s4-bidirectional-rules.md` §4.13) is the one implicit import: every file behaves as if it began with `use Prim` and `from Prim use` *every name of* `Prim`, with one departure: what no line of the file asks for yields.
  A declaration of its spelling hides it, and so, by an implementation default, does any name of its spelling that a `use` line brings, one that the line asks of `Prim` itself too (§1.2 item 5).
  Where a file's own declaration hides a `Prim` name, `Prim.x` still reaches the prelude's `x` — *unless the file has itself declared a data type or a record `Prim`*, which hides the module's name from that point on, so that `Prim.x` no longer reaches the prelude (as built, the scope error says so). So does any other top-level name `Prim`, and a variable of that spelling, by the ordinary shadowing rule. `package.Prim.x` reaches the prelude whatever the file binds, and no `use` line, in the header or below it, brings another module as `Prim`. `elaborator/s1-pipeline.md` §1.4 states the same caveat.
- **`Prim.Axiom`** (`elaborator/s1-pipeline.md` §1.4) is the second built-in module — the classical principles `Lem`, `Ac` and propositional resizing `PropResizing` as statements, the theorem `Lem→PropResizing` and the axioms `lem` and `ac` — present in every session with no file, but never open: its names are brought by a line (`from Prim.Axiom use Lem`), or written by their path, `Prim.Axiom.Lem` (with no line that names the module; in a term that a front end hands over, only beside such a line); what §1.2 item 5 and §2.2 say about `Prim` naming no library module holds for it too.
- **`Prim.Derive`** is the third: the lemmas that `hlevel`, `grind` and the derived definitions name. It is not open either, and a path names it with no line, in a host's term too.
- **`Prim.Cof`** has `∧`, `∨` and `∀`, the connectives of cofibrations. The prelude lends them, and a path names them in the same way.

The glob is there because a root module that passes its children's names on would otherwise have to list thousands.
So a file still says where each name comes from, but for the names of its own children.

### 1.2 Details the implementation takes as defaults

These are the implementation's own choices, recorded so the note and the code agree.
Those marked "after Rust" follow Rust's own rule.

1. **`as Y` replaces the module's name.**
   After `use A.X as Y` the module's names are written `Y.f`; `X.f` is unbound.
   One spelling per module per file keeps go-to-definition targets and error messages unambiguous.
2. **A leaf brings its one name only.**
   `from X use a as b` gives `b`: neither `a` nor `X.a` is in scope.
   For `X.a` the header says `use X` as well, and through the module's name one writes the module's own names: `X.a`, not `X.b`.
   An operator brings its fixity.
3. **Modules and files** (§2.2 gives the library-level form): one module per file, and no line of a file gives the file its name, which is its dotted path under `src/` after its library's name (`use mathlib.Data.Vec` ↔ `src/Data/Vec.antt`); the root, `src/Lib.antt`, is named as the library (§2.2). The file may also lie in the folder of the module's children, `src/Data/Vec/Lib.antt`; a module has one file, and none of a library of files is called `Lib`.
   `mod` lines stand in the header with the `use` lines, so the tree of modules is read off headers, with nothing checked.
   A `mod` line loads nothing: a module's verdict hangs on none of its children's, and for a child's names the parent writes a `use` line like anyone.
   A `mod` line whose child has no file is refused.
   Imports are acyclic (§1.1), and a cycle is an error that names it (`import cycle: L → L.A → L`).
   `mod _ (Γ) where` is a block of parameters, no module. A named block is a part of its file (§1.1).
   A plug-in's root is a library too (§2.2): for each of its modules the plug-in states the children that `mod` lines would declare, or leaves that to the `mod` lines of the module's text.
5. **Path and name discipline** (as built).
   *Paths.*
   Of a `use` path, the longest beginning that the `mod` lines make a module is the module (§2.2); on a `from` line the path goes on into each leaf, whose last name is no part of the module.
   The rest is looked up in that module's TABLE, which holds every top-level name of the module: what it declares and what its `use` lines bring.
   A file sees the whole table of its own module and of the modules that it stands below, and the `pub` names of any other.
   The rest may go on through a name that denotes a module: where `lib` says `pub use lib.Data.Nat`, `from lib.Nat use add` finds `add`.
   Through such a name a file sees what it sees by the module's own path: a dotted name in a declaration, a `use` line.
   Behind such a name the path goes on down by `mod` lines, from the module that the name denotes: `from lib.Nat.Deep use x` finds the `x` of `lib.Data.Nat.Deep`, also where `lib.Data` is private, or is a module of a library that the file's own does not declare. A line that brings syntax goes through no such name.
   A path may end in a member that is an item: a record's field (`from M use Pos.val` brings the projection function `val`), or a data type's constructor (`from M use N.z`, `from M.N use z, s`).
   The bare `from M use z` brings every constructor of `M` that is spelled `z`; behind its type's name it is that type's alone.
   It is the entry that the bare name would bring, with its fixity. So a module that passes a data type on without a constructor has nothing to bring under that path: one brings the type, and writes `N.z` in the term.
   And the names are the table's: after `pub from L.A use N as Nat, z as zero` the path is `Nat.zero`, though a term writes `Nat.z`.
   What AnTT makes on demand after a data type's name (`ℕ.NoConfusion`, `ℕ.Below`) is an item of no table, so a `use` line that names it is refused: bring `ℕ` and write `ℕ.Below`.
   If a constructor is spelled like one of those, `W.below` is the constructor, on a `use` line and in a term.
   A path's first name is read in the scope of the module that writes it, and then among the libraries. The scope holds the module's `mod` children and the names that its `use` lines bring. The libraries are the file's own, by its name, and those that it declares (§2.2). The nearer covers the further: beside `mod store`, or `use c.M as store`, a line `use store.X` does not name the library `store`.
   A first name that another line brings stands for that line's path, in whichever order the two are written: beside `use c.M as Q`, `from Q use x` is read as `from c.M use x`. A leaf's own name is no candidate for its own first name, so `use store` and `use store.X as store` read the library. Lines that go through one another in a circle are refused.
   A parent's names, a sibling's, and the top of the library are not in scope below the root. They are reached through the library: `c.Top`. There is no `self`, `super` or `crate`.
   Behind `package.` a path begins with a library's name, or `Prim`, alone, whatever is nearer, and `package.c` is the root of the file's own library `c`.
   The loader reads a `use` line's first name off the header alone. So a declaration of the file that is spelled like the first name of a line which means a library is refused, unless the line is written behind `package.`. And a line that brings syntax begins at a library: where its first name is also a child's or another line's, it is refused until it is written behind `package.`.
   A dotted name in a term begins at a name of its own file, so after `use lib.Data.Nat` one writes `Nat.x`, not `Data.Nat.x`.
   *Passing on.*
   `pub from … use` of a name that is not itself `pub`, which a file can see only because it stands below the name's module, is refused (after Rust), and so is `pub use` of a module whose `mod` line is not `pub` (a line that gives terms through another name for its parent is let through: a known fault).
   A `use` line without `pub` passes its names to the modules below alone.
   The same thing brought by two lines is one name of the module, with the marks of both.
   Syntax is not passed on: a line that has a `syntax` leaf takes neither `pub` nor `unfoldable`.
   A private name may not stand in the signature of a `pub` one, unless it is an `abbrev` with no `unfolding` line. What AnTT fills in is held to this too, for the file's own values. (The projection of a `pub` field can still name a record that is private to the parent: a known fault.)
   *One spelling, one thing.*
   §1.1's rule on declarations is widened (after Rust).
   Two `use` leaves that bring different things under one spelling are refused at the second.
   So is a `mod` line beside a declaration of its spelling or a `use` leaf of its spelling that brings another thing, and so is `mod B` written twice.
   So a module `P` with a child `P.S` declares no type called `S`, which keeps the kernel names `P.S.…` of the two apart; that is seen in `P`'s own text, with no look at the library's folders.
   A definition or an axiom `S` may stand there: `S` alone and `from P use S` are the definition, `S.x` and `use P.S` the child.
   The same thing brought twice under one name is one name, and one thing may be brought under two names (`from X use a, a as b`).
   A `use` of the module's own child under the child's name is the same thing under the same name, and is accepted.
   A module has one name in a file at each choice of levels, but for lines that give terms: `use A.X` beside `use A.X as Y` is refused in the header.
   *A name and a module may share a spelling*.
   `use c.List` and `from c.List use List` stand together, in either order.
   `List` alone is the type.
   `List.x` is the type's member `x` if the type has one (a constructor, a field, a definition that AnTT has derived for it), and else the module's name `x`: the type's members cover the module's names, but in operator form (a known fault).
   A longer path, `List.Sub.f`, goes to the module. Where it ends in projections it is read as its brackets are: `List.x.f` is `(List.x).f`.
   What is covered is written `package.c.List.x`, or behind another name for the module (`use c.List as L`).
   A warning names it, at the second of the two lines (for a type of the prelude, at the module's line; where a glob brings one of the two, or both, at the glob): "`R.f` means the member of `R`, not the name of the module `c.R`, …". Its words show three names and count the others; `antt report` has them all. It refuses nothing. A member that is the very thing that the module has under the name is one thing by both roads, and draws none: so a constructor in its type's own module. Beside another module, `from c.D use L` with `use c.M as L`, a constructor `nil` covers that module's `nil` like any member.
   The rule goes by the spelling, not by where the type was declared: `from a.Defs use Finset` beside `use a.Card as Finset` has it too.
   An item that has no members (a constructor, a definition) covers nothing: the bare name is the item, and before a dot the module answers.
   A module may also be brought under the name of a record or a data type of the prelude, `use c.Unit`: the prelude's members come first.
   A module that passes both on has two rows of one spelling, its readers go by the same rule (`Q.List.x`), and each form of leaf brings its own row alone: `from Q use List` the item, `use Q.List` the module.
   A reader is warned too, at its own path, on a `use` line or in a declaration, where that path ends at a member which covers a name of the module: "`c.Q.R.f` means the member of `c.Q.R`, not the name of the module `c.R`, which the module `c.Q` passes on under the same name: for that, bring the module in under another name, `use c.Q.R as …`, or write `package.c.R.f` if that module can be named from here". So a library that comes to pass on a type beside a module of its name turns no path that goes through its table in silence (a known fault). Who only names what such a reader passes on is told nothing. Nor is a host: neither a leaf nor a path in a term that it hands over draws a warning.
   Who wants both writes both lines.
   Still refused: two modules under one name; a declaration of the file beside a module that a line brings; a `mod` child beside anything else of its spelling but a declared definition, as above.
   (All this is said of leaves that name what they bring.
   What a glob brings under such a spelling is covered, and nothing is refused: §1.1.)
   A host hands over the leaves of ordinary `use` trees with a term. Such a leaf follows all that is said here of a file's leaf, as seen from the filled module, with two exceptions: its first name is a library's, and it cannot be a glob.
   A `where` function, a local variable and a name brought by `open t use x` are no names of the module, so each may hide a `use`d `x`.
   *Constructors.*
   Constructors of one spelling overload, whether the file declares them or `use` lines name them, unless the order of the lines would pick between them.
   So two constructors of ONE data type, which only a renaming brings under one spelling (`from M use a as t, b as t`, in one list or on two lines), and two whose declared fixities differ, under an operator's spelling that begins or ends with `◌` (`◌∷◌`, `¬◌`; not `⟨◌⟩`), are refused at the second (otherwise the first import's constructor, and its fixity, would silently win).
   A file's own constructor shares its name with the constructors that header lines name, but not beside a `pub from` line, nor in a module that a host program builds. An operator takes their fixity, and a line that gives another is refused; what a line with terms brings takes the file's. Beside anything else that a line brings it is refused like any other declaration (§1.1).
   *The prelude.*
   Another module's name of a spelling that the prelude also has, brought by a `use` line, HIDES what the prelude brought unasked, as a declaration does, fixity included (`from M use ¬◌` parses `¬` by M's fixity, not `Prim`'s).
   A line `from Prim use …` is a `use` line like any other: what it asks for is checked by the rules above against the file's other lines.
   What it brings hides what the prelude brought unasked, as any line's does: after `from Prim use no as yes`, `yes` is `Prim`'s `no`.
   *The rest.*
   A renamed operator keeps the fixity that it has in its module; the importing file cannot re-declare it, unless the line gives terms or stands among declarations (§1.1).
   `use` and `mod` lines stand at a file's top level, above every declaration of the file, fixity lines too; anywhere else the parser refuses them, but for a `use` line that applies a module, stands in a named block or begins at one, and a `from` line in `mod _` (were an import to take effect from where it stands, exchanging two import lines could change what a name used between them means).
      `use`, `mod` and `pub` are reserved words too; a name so spelled is written escaped, `«use»`. `from` is not reserved (§1.1).
   `Prim` (and `Prim.…`) cannot name a library module — a file at `src/Prim.antt` or below `src/Prim/` is refused at its top when checked (it could never be imported, since `use Prim.…` reads the prelude, whose refusal of a name that it lacks says so), a module name's segments are written as names are (no white space, delimiter or invisible character) and may not contain `/`, `\` or `:`, and no segment may be the word `deriving`.
4. **What an imported module *is* under `--no-cache`: its source, elaborated first.**
   Such a check elaborates each imported file through the kernel in dependency order into the same `Globals`; no artifact is read.
   That is the cache-free ground truth that §4's interface artifacts and `parallelism.md`'s verdict cache must agree with: the `verify` path.
6. **Where `pub` stands, and what goes with its type.**
   `pub` stands in front of a signature, `data`, `record`, `ruleset`, `instances S = …`, `unfolding K = …`, a record's field or its `open`, `use`, `from` and `mod`.
   In a `mutual` block or a `mod _` block it stands on each declaration, never on the block; any other `open`, fixity lines and `where` functions take none.
   Where a field is found by the record's type (`r.f`, `record { … }`) the elaborator tests whether it may be named, and everywhere else the scope checker does; conversion, unification and the kernel know no visibility.

Two small consequences of having no glob but of one's own children, worth stating because they will be met on day one: a data type's constructors are names of their own, so using `zero`/`suc` bare needs `from lib.Data.Nat use ℕ, zero, suc` (after `use lib.Data.Nat`, `Nat.zero` works wherever `ℕ` can be named; bringing `ℕ` does not bring its constructors: list them, or write `ℕ.zero`); and record projection functions are reached through the record's name (`Monoid.ε`, `surface-syntax.md` §2.2), so bringing the record's name, or its module's, is what makes them reachable (outside the record's module and the modules below it, only the fields marked `pub`).

## 2. Libraries

### 2.1 The rules in brief

Libraries have no versions; there is no `antt.toml`; sources lie under `<root>/src/`, or where the project file's `"src"` says (§2.2); the checker always reads the project file: there is no manifest-free mode.
A file is a module because its parent says `mod B` or `pub mod B`; a library's root module is `src/Lib.antt`; a file under `src/` that no `mod` line names is refused; there are no cycles between files.
A module comes from a file, from a folder's `Lib.antt`, from a mount or, under `--interfaces` or `--recheck-links`, from an interface file, and from one of them alone; each library has a tree of its own, in which it sees its modules and what is mounted for it.

### 2.2 The shape that follows

- **A library** is a directory with its project file at its root ("Declared dependencies", below; the Bazel package drawn here is not built: §3) and its sources under `src/`:

  ```
  mathlib/
    BUILD.bazel            -- not built (§3.3): one antt_library; per-file import entries generated
    src/
      Lib.antt             -- the root module, mathlib; it says: pub mod Data, pub mod Algebra
      Data.antt            -- module mathlib.Data; it says: pub mod Vec
      Data/Vec.antt        -- module mathlib.Data.Vec
      Algebra.antt         -- module mathlib.Algebra; it says: pub mod Monoid
      Algebra/Monoid.antt  -- module mathlib.Algebra.Monoid
  ```

- **The tree of modules.**
  A library's root module is `src/Lib.antt`, and it is named as the library.
  Every other file is a module only because its parent's header says `mod B` or `pub mod B` (§1.1): the root module declares the files beside it, and `src/A.antt`, or `src/A/Lib.antt` in its stead, declares `src/A/B.antt` or `src/A/B/Lib.antt`, or the library that is mounted at `A.B`.
  A file under `src/` to which no chain of `mod` lines leads from the root is no module.
  A check of it is refused, a check of its library fails on it, and either says which line is missing from which module's header.
  A `mod` line whose child has no file is refused too (§1.2 item 3).
  So a new file, a fixture too, is a file and a line.
  Two files for one module are refused.
  No module of a library of files is called `Lib`, and none stands in a folder `src/Lib`.
  The tree is read off the headers, with nothing checked, and what a file needs is read off its own text and the tree (§3.2): its header's paths, and the whole paths in its declarations.
- **Mounts.**
  Each library has a tree of its own: its modules, and what is mounted for it, which is itself or a dependency.
  `"mounts": {"Rattle.c.specs": "../c-specs"}` in its project file says that the library of that folder stands at that path; the plain case is a mount at the library's own name, `"std": "../lib"`, and `"."` mounts a library for itself.
  A mount at the top needs no `mod` line, and begins a path in every file of the library.
  Its path may have dots; what lies on the way, `Rattle` and `Rattle.c` for `Rattle.c.specs`, is a folder with no file, which nothing can name by itself.
  A library keeps one name, by which kernel items, checked files and reports know its modules.
  Where it is mounted at another path, a text can't write that name, and AnTT prints the path.
  So one path can mean two modules in two libraries, and a goal that is pasted into another library may read otherwise.
  Where a mount meets a child that another library declares, or, in a module on its way, a `pub` name other than a definition which that module declares, the session is refused as it opens.
  A mount below the library's own path is a child in its tree, for every reader: it is there by its `mod` line, private unless that is `pub`, and with no line it leads nowhere.
  A host may also state mounts as data (`Project::mounts`).
- **A library whose modules come from code**.
  A program that embeds AnTT can register a plug-in, which owns a root: the name of a library whose modules it makes.
  The program lists that library in the project as data, with its dependencies, like any other (`project::Source::Plugin`); no key of the project file says so.
  For each module the plug-in states what a file would: its children and whether each is `pub`, the modules that it imports, its declarations as data, with its `use` lines as data too, and a path for messages.
  A module that it has and does not build is a text, which the host's own resolver gives: a plug-in hands AnTT no source text.
  From there AnTT finds, names and loads the module as it does a file's.
  So all of this section holds for it: a module is there because its parent declares it; a child that is not `pub` is open to its parent and the modules below that; a library names the root's modules only if it declares the root; the root's modules name those of the libraries that the root declares.
  A whole path in a module's text leads into such a module too.
- **Module names.**
  Inside its library a file's module name is its path relative to `src/` with `/` read as `.` and the `.antt` suffix dropped (no path segment may contain a `.`, white space or anything else a name cannot — `surface-syntax.md` §2.1; a file with white space or a delimiter in a segment is refused as a module wherever it is reached).
  The root module is the exception: its file is `src/Lib.antt` and its name is the library's, inside the library too.
  Likewise `src/A/Lib.antt` is the module `A`.
  From another library the name begins with the library's name: `from mathlib.Data.Vec use …`.
  A file may also spell its own library's modules with the library's name, and messages print the full form. Below the root a module of the file's own library is written with the library's name, unless the path begins with something in the writing module's own scope (§1.2).
- **Declared dependencies and strict deps.**
  A file may import modules of its own library and of the libraries that its library's project file mounts (below), nothing reached transitively; anything else is an error naming the library whose declaration is missing.
  That bounds the first name of a path. What a declared library passes on by a `use` line marked `pub` is reached through it, a module with its `pub` children too.
  The checker (the language server, `antt check` over several libraries) reads that graph from the project files and enforces it itself.
  *As built (`crates/antt-elab/src/project/file.rs`):* a project file declares ONE library, and lies in that library's folder.
  `"name"` is the library's name, one segment. Its sources lie under `src/` beside the file; `"src"` names another folder, for the trees that keep them elsewhere (`"."`: beside the file).
  `"mounts": {path: folder, …}` names the libraries that it depends on, each by the folder that holds its project file. Those files are read in turn, at any remove, and a folder with no such file is an error.
  A library's interface may stand for its folder (`tooling.md`, `antt interface`).
  A library is its folder, as the file system resolves it: reached by two ways it is one library, and two folders that give one name are refused.
  To check several libraries in one session, a library mounts them all; its own root may be empty.
  `"native-extensions": [names…]` enables native extensions for every check that starts from this file, and `"axioms": [whole names…]` lists the axioms that such a check accepts. No mounted library's file is asked for either. A check of one file starts from the nearest project file, so each library states both lists itself.
  `"edition"` names the version of the syntax, elaboration and tactics that the library is written for. `"1"` is the only one, and a file without the key has it. Any other value is refused, in a mounted library's file too. In a check of the library it counts for every module, wherever a link leads and whatever project file stands in a folder below the root.
  A key that stands twice in one object is refused.
  A key that AnTT does not read is ignored; the command line says so, in a note on standard error that lists those it reads, so that `"mount"` written for `"mounts"` is seen.
  What a `use` path's first segment may name as a library is decided by the IMPORTING library's own file alone — its name and its mounts — so that a module resolves its imports identically in every session that loads it. (A known fault: a second project file below the root, or a link, can give a command on one file another project than a check of the folder has; row E288 of `soundness-record.md`.)
  A declared dependency's name makes `use base.Data.Vec` that library's module, and alone it names that library's root module.
  So does the library's own name, `use app.Main` inside `app` (a module can be imported by the name that AnTT prints).
  Before the libraries a first segment is looked for in the scope of the module that writes the path (§1.2). A module at the top of the importing library is in scope in the root's text alone, as the root's child. From below the root `use Main` is refused, and the refusal says that it is written `app.Main`.
  `use other.X` for an undeclared library `other` of the project, a dependency's dependency included, is refused saying that `other` is a library the importer does not declare, which ones it does, and how to declare it (strict deps).
  What a plug-in or a host hands over as data (an import line, a stated `use` line) meets no scope: it begins at the libraries.
  From another library every step of a path must be `pub` (§1.1).
  A module has ONE name, `<library>.<Module>`, in every session that meets it, its own library's too: in kernel names, messages, reports and the cache. What the elaborator prints about a module writes that module's own ITEMS bare, as they are written inside it, or whole where a written variable or a `where` function of that spelling hides one (not covered: above all the kernel's own refusals); every name that is data stays whole. A parent's path to its own child, `from B use x` in `app.A`, and the whole path `app.A.B` meet at that one module, loaded once.
  A module at the top of a library may be spelled like another library. It covers that library in the root's text, where it is in scope, and nowhere else; there `package.store` reaches the library.
  A module whose first path segment is the name of its OWN library, `c.c`, is refused as unusable wherever met, like `src/Prim.antt`: every whole name of a module of `c` begins with `c`. A host that calls `check_project` asks each library's part for the files that are no module (`unusable`), and the result for a library whose files could not be listed (`unlisted`: it and those after it are not checked): the session's `accepted()` counts neither.
  A dependency's modules that a dependent's modules reach count in the dependent's verdict as its own modules do, whether they were elaborated or loaded in a session of the dependent's or in the one session of a project's check (`antt check` and `antt report` on a file, `antt check` on a project, `antt-export`).
  An accepted verdict covers every module that the imports reach: a declaration that is not admitted in a dependency's module makes the dependent rejected, whether or not the dependent uses that declaration.
  (The two exceptions: a hole admitted by its signature under `antt check --allow-holes`, which in any module that the imports reach makes the dependent at best `accepted:with-holes`, `docs/elaborator/s5-metavariables.md` §5.7; and an axiom, which makes it at best `accepted:with-axioms` only if something that was checked rests on it.)
  No two libraries of one check may have the same or nested source roots, and a `"src"` over which another project file stands is refused (through a link it can pass: row E288).
  Nothing under a source root, file or folder, module or not, has a name that cannot be read by eye (a character no AnTT text may hold, a newline, a space at either end, bytes that are not UTF-8), and no component of `"src"` does: it is an error that names each such entry, and the library is not checked.
  A module's file stands at its real place under its source root: a symbolic link that leads to anything but a regular file (a folder, nothing, itself), whatever its name, and anything named `X.antt` that is no file (a FIFO, a socket, a device, a folder), is likewise an error that names each, and the library is not checked; a `use` path that would go through a link, or end at such a thing, is refused in words. A link to a regular file is the module that its own place under the root names, wherever it leads, for the library's check, for a check by its path and for an import alike (`Project::module_of` resolves the folder a file stands in, not the file). If the listing passed such entries over without a word while an import followed a link to a folder, and named a link to a file by its target, a library could be reported accepted while a module that an import could name was rejected, and through a link that leads back up one file could be imported under any number of names.
  The project file is text too, and may hold only the characters that any AnTT text may.
  The trees' project files are written by hand.
- **No manifest-free mode, even for one library**: it would be another conditional branch to maintain.
  Whenever `antt` checks more than one file outside a Bazel action it learns the library roots, names and mounts from the project files and from nowhere else.
  *As built*: a file is checked only as a module of a library.
  Nothing of it is elaborated, one error of kind `NoModule` stands at its top, the verdict is `no-module` and the exit status 2, in five cases: no project file is found for it; that file cannot be read; the file lies in none of its libraries' `src/` folders; its place there gives it no name that a `use` line could write (`src/Prim.antt`, `src/Vec.old.antt`); or no chain of `mod` lines leads to it from its library's root module.
  The project file of a path is the nearest `antt-project.json` in its folder or above. Where none stands there, it is the nearest one in the working directory or above it, if the `src` of one of its libraries holds the path: so the files of a library that lies outside its project's folder (`"src": "../gen/l"`) are checked one by one from inside that folder. A project file, its folder, its `src` or a mount whose real path the system can't give (too long, or a loop of links) is refused. So is a `src` or mount whose path has more than 2,048 bytes when it is joined to the project file's, as that has grown over mounts (a chain of some 60 libraries side by side meets it), a mount through a folder that is missing, a project with mounts below a folder that the user can't search, and one with a mount on whose way a module can't be read (but not where it is read and does not parse, or lies in a closed folder). A run from a working folder that has been deleted may be refused too. A project file is read whole, before `--process-memory` is in force, so one that is a link to a file with no end fills the memory.
  For a scratch file `X.antt`, two files beside it are enough: an `antt-project.json` that holds `{"name": "scratch", "src": "."}`, and a `Lib.antt` that says `mod X`.
  A scratch file that is itself called `Lib.antt` needs the first alone.
  `antt fmt` asks for a project file only where the text could use an operator of another module, whose fixity it reads off that module's text (`elaborator/s7-report-and-formatter.md` §7.5); a `.core.antt` file asks for none.
  The fixture and bench trees have project files too, small checked-in files written by hand or by script: in `accept`, `reject` and `report` under `fixtures/surface`, in `accept` and `reject` under `fixtures/native`, `crates/antt/tests/steps_bound_time/antt-project.json` and `bench/surface/antt-project.json`, so each text of those trees is a module of a library.
- Library dependency graphs are acyclic (Bazel requires it; so does checking in dependency order); library names are unique among those visible from any one library. A project file with a cycle is refused when it is read. In a project that a host builds by hand, a cycle makes every import of a library's module fail.
- A module under a plug-in's root is held to that library's dependencies whether or not the session has met it: the first segment of its name says which library it is. A name that the session has not met and that begins any other way counts as a module of the library that the session was opened for, because a host names its entries as it likes.

### 2.3 A tool-owned `antt.toml`

There is none: the project file is `antt-project.json` (§2.2).

## 3. The build: Bazel owns inter-file incrementality

### 3.1 The division of labor

Not built. The design: between files Bazel decides what runs, one check action per source file over the artifacts (§4) of the modules it imports; within a file AnTT's own cache does (`parallelism.md`).

### 3.2 Granularity

No Bazel rule is built, and there is no import scanner: since a term may name a module by a path, what a file needs is not read off its header.
**What a text's names led to is known from a check's own record alone:** `ModuleReport::walked`, and the `imports-written` line of a checked file.
What a header's `use` and `mod` lines name is fixed syntax. A whole path in a term is not: whether a dotted name is a path hangs on what is bound where it stands.

### 3.3 The generator and the project file

The generator is not built. The project file, `antt-project.json`, is written by hand (§2.2).

### 3.4 The rules

Not built.

### 3.5 Should-fail fixtures and tests

Should-fail files are test data: one Rust test (`crates/antt/tests/fixture_gate.rs`) holds each fixture under `fixtures/` to the `-- expect:` line at its head. Only expected behavior is committed, and a fixture joins the gate in the change that makes the checker agree with it, so the gate is green at every commit. An `antt_fixture_test` rule is not built.

## 4. The interface artifact

*§4.1 to §4.3 say what §3 requires of an artifact, as proposed; §4.3a says what is built.*

### 4.1 What it must contain

An importer needs, for every name of the imported module that it may name, everything the elaborator and the kernel consult when that name is used:

- **kernel content** — for a definition: its name, level parameters, type *and body* (conversion unfolds bodies: a definition applied in a type, a type alias, anything an eliminator computes on; `parallelism.md` "Is unfolding lazy enough"); for a data declaration: the whole signature (sorts, parameters, indices, constructors with their fields and boundaries — the eliminators and computation rules are *derived* from it, `kernel/eliminators.md`, and need not be stored); for a record: its telescope and field names (conversion compares field names); each as the terms that the item's roots reach, which the encoder walks from the roots and numbers anew. Other items are named through `Def`/`DataTy`/`Con`/`Elim` nodes carrying an id.
  Conversion (`elaborator/s4` §4.14) unfolds a definition everywhere only if it is marked `abbrev`. Any other definition is abstract, and an importer needs its body only if one of the importer's declarations unfolds it, by an `unfolding` line that names it or something that unfolds it. As built, the artifact still holds every body (§4.3a, "Sealed constants").
  Those ids — and `LevelId`s and interned names — are session-allocated, so the artifact writer translates them at the boundary to the **stable names** the content hashes' encoding and the kernel's trace entries already use (`parallelism.md`: "references to other definitions inside terms by stable name"), and the reader maps them back into the importing session; that translation is also what keeps admission order and interner state out of the bytes (§4.2).
  Because a block names items of *other* modules, an importer of `M` must also hold the artifacts of everything `M` imported, transitively: the rule's provider carries the transitive artifact set (the shape of GHC's `.hi` closure under `rules_haskell`, or `java_library`'s transitive compile-time jars), while *scope* is what the file's own header brings (§1.1);
- **elaborator content** the kernel does not know: the module's whole table with its marks, private names too, since the modules below it may name them (§1.1); each name's kind, declared fixities, the implicitness and names of declared telescope binders (the kernel's Π has no implicitness bit), constructor-overload sets, the `where`-lifted names' mapping, and the module's own import list (for strict-deps diagnostics and for tools);
- a **format version and the kernel-build identity** it was checked by (§4.4 says what the latter costs).

### 4.2 What it must not contain, or early cutoff never fires

Bazel's cutoff is on output **bytes**: a dependent's action is skipped exactly when every input artifact is byte-identical to last time.
So the artifact must be a deterministic function of (kernel build, the file's *semantics*, the artifacts it imported) and of nothing else.
Concretely, out of the artifact go:

- **source positions and spans** of every kind — including the binding-site position of each exported name, which shifts on any edit above it and would propagate into dependents' interfaces, so that cutoff never fires. AnTT's resolution table already targets imports by `(module, name)`, not `(file, span)` (`elaborator/s3-scope-and-resolution.md` §3.3), so nothing downstream *needs* a position from the artifact;
- **comments, doc text, formatting, the source text itself** (Agda embeds the whole source, `iSource`; AnTT must not);
- **timestamps, absolute paths, host names, the principal who ran the check**, and anything else that differs between two machines checking the same file;
- **hash-map iteration order** and any other accidental nondeterminism in serialization.
  Content hashing already runs over "an explicit injective encoding … one pre-order byte stream per root" (`parallelism.md`); the artifact writer is held to the same standard, with the cross-process double-build test proposed as a standing gate: write the artifact twice in separate processes, require identical bytes.

A **sidecar** for what only the editor wants, which no check action would take as an input, is proposed and not built.

**Binder names** are the one judgment call.
They are not semantic (the content hash excludes them: α-equivalent terms hash equally) but importers print them in goals and errors.
Keeping them in the artifact means renaming a bound variable in a dependency re-runs its dependents; moving them to the sidecar means a dependent's messages use invented names for imported binders.
Proposed: **keep them in** — renames are rare and legible messages are what a tool for agents is for — and revisit only if measured cutoff rates say otherwise.
*(As built: they are in the artifact, and the hashes to which a dependent's cached file and records are held cover them, so a renamed bound variable has the readers of that item checked again.)*

### 4.3 How it relates to `parallelism.md`'s signed, content-addressed records

Not built. Proposed: the artifact that Bazel sees carries content only, and a signature that names who ran the check lies outside those bytes, in the cache outside Bazel or in the sidecar (§4.2).

### 4.3a As built: the checked-module artifact and `antt check`'s cache
