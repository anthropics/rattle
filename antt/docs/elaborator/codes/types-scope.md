# The types of fields that `crates/antt-elab/src/matter/scope.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `Assoc`

How an operator associates.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `left` | `Left` | `infixl` | none |
| `non` | `Non` | `infix` | none |
| `right` | `Right` | `infixr` | none |

## `BindsTogether`

Where names are bound together, so that they must differ.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `bind` | `Bind` | the left side of one `←` | none |
| `lambda` | `Lambda` | one λ | none |
| `left-hand-side` | `LeftHandSide` | a clause's left-hand side | none |
| `pattern` | `Pattern` | one pattern: a case's, or that of a `let`, be it a `do` statement's. (The pattern of a λ is told as `BindsTogether::Lambda`, and that on the left of `←` as `BindsTogether::Bind`.) | none |
| `record` | `Record` | a record's fields | none |
| `sigma-binder` | `SigmaBinder` | one Σ binder | none |
| `telescope` | `Telescope` | one telescope | none |

## `BroughtByAGlobAlone`

The first name of a refused `use` path is no name that such a path can begin with, and a glob of the same header brings it.

| Field | Type | What it is |
|---|---|---|
| `glob` | `NamedItem` | the glob's path, from a library's name on |
| `first` | `NamedItem` | the first name of the refused path |
| `begin` | `NamedItem` | how the path is to begin instead, as a line of this file writes it |

## `Came`

How antt came by a line that imports.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `as-data` | `AsData` | it is a `use` line of the module that a host gives as data (`session::entry::UseLine`): it makes a row of the module's table, as a written one does | none |
| `written` | `Written` | it is a `use` line that stands in a text, or a leaf of a `use` tree that a host gives with a term (`session::entry::GuestUse`) | none |

## `Clash`

Two constructors that cannot be brought in under one name.

| Field | Type | What it is |
|---|---|---|
| `was` | `NamedItem` | the one that an earlier line brought, spelled behind a name under which the file can write its module |
| `is` | `NamedItem` | the one that this line brings, spelled so too |
| `under` | `NamedItem` | the name that they would share |
| `why` | `WhyTheyClash` |  |

## `Fixity`

A fixity as it is declared.

| Field | Type | What it is |
|---|---|---|
| `assoc` | `Assoc` |  |
| `level` | `u32` |  |

## `FixityCouldBeDeclared`

Where a fixity could be declared for an operator that has none in scope (`fixity::Declarable`).

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `among-the-fields` | `AmongTheFields` | the name is a field, used inside its record's body: among the fields | none |
| `in-its-module-block` | `InItsModuleBlock` | the name is a parameter of a `mod _` block: in that block | none |
| `in-the-block-of-the-open-line` | `InTheBlockOfTheOpenLine` | an `open` line brought the name: in the block in which that line stands | none |
| `in-the-module-that-declares-it` | `InTheModuleThatDeclaresIt` | the name is imported: only in the module that declares it | none |
| `nowhere` | `Nowhere` | nowhere: the name is bound by a λ, a Π or `×`, a pattern, a `let`, a case, or a parameter of a `data` or `record` declaration | none |
| `where-it-is-declared` | `WhereItIsDeclared` | this file declares the name: in the block that declares it | none |

## `FurtherOfADottedName`

What else is known of a dotted name `before.last`, where nothing that has members is named `before`.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-field-of-a-star` | `AFieldOfAStar` | the first name, `field`, is a field that a `*` brings, which yields to the library or module of that name; `rest` follows its dot | `field: NamedItem`; `rest: NamedItem` |
| `a-hole-or-a-blank` | `AHoleOrABlank` | the first name is a hole or a blank, which has no type to project from | none |
| `a-module-of-a-named-module` | `AModuleOfANamedModule` | `through`, a module that a `use` line of the file names, has a module `before` in its table, which has `last`: the line `add` brings it | `through: NamedModule`; `add: Box<crate::message::Import>` |
| `an-opener-of-another-language` | `AnOpenerOfAnotherLanguage` | `before` opens a binder in another language, as `λx` does in `λx.x`: antt's way of it is told (`crate::habits::way_of_an_opener`) | none |
| `ends-an-operator` | `EndsAnOperator` | the first name, `part`, is the last part of an operator in scope; `rest` follows its dot | `part: NamedItem`; `rest: NamedItem` |
| `last-name-of-a-module` | `LastNameOfAModule` | `before` is the last name of a module that a `use` line of the file names, and that has `last` as this file sees it | `module: NamedModule`; `write: ThroughTheModule` |
| `may-be-a-whole-path` | `MayBeAWholePath` | `before` may be meant for the whole path of a module: the sentence advises on that | `path: Box<WholePath>` |
| `perhaps-a-binders-dot` | `PerhapsABindersDot` | nothing: the sentence recalls that a binder's dot is followed by a space | none |

## `Guess`

What a name that is not in scope may have been meant to be.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `did-you-mean` | `DidYouMean` | the one name at hand that is strictly nearest (`crate::nearest`), or a path into a module, `Foo.a` for `Foo-a` or `Foo_a` `add`: the line that would bring it, or its module, if a module has it which a line names. `marks`: the two differ only in a hole for a `_`. | `name: NamedItem`; `add: Option<crate::message::Import>`; `marks: Option<WhichHasTheHole>` |
| `from-a-goal` | `FromAGoal` | it looks like a variable as a goal shows it, with a suffix | `bound: NamedItem`; `function: NamedItem`; `remedy: HowToBind` |
| `hidden` | `Hidden` | it looks so, and two variables are named `bound`; `nearer`: where the nearest is bound | `bound: NamedItem`; `nearer: Place` |
| `named-so-elsewhere` | `NamedSoElsewhere` | it is a name or keyword of another language: antt's way of it is told (`crate::habits::way_of_a_name`) | none |
| `passed-over` | `PassedOver` | it looks so, but is another variable than the argument `bound` | `bound: NamedItem`; `function: NamedItem`; `written: NamedItem` |

## `HidesALibrary`

A dotted name that begins with a module's whole path, whose first name a declaration of the file hides. `name`, `first` and `rest` are the author's text as it is written.

| Field | Type | What it is |
|---|---|---|
| `name` | `NamedItem` | the whole of it |
| `first` | `NamedItem` | its first name: the declaration's, and the library's |
| `module` | `NamedModule` | the module whose whole path it begins with |
| `rest` | `NamedItem` | what stands behind that path |
| `write` | `PastWhatHidesIt` |  |

## `Hint`

What antt knows besides of a name that a module does not offer.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-later-part` | `ALaterPart` | it is a later part of an operator that was begun behind a module | `part: NamedItem` |
| `begin-alike` | `BeginAlike` | where none is spelled nearly like it: some of the names that the module offers which begin as the one written does, the most alike first | `names: Vec<NamedItem>` |
| `being-declared` | `BeingDeclared` | the module is a named block that is still open, and the name is being declared | none |
| `built-in` | `BuiltIn` | a `use` line asks for a name of the prelude, or for a symbol of the syntax, as `×` by `◌×◌` | `word: NamedItem` |
| `did-you-mean` | `DidYouMean` | the name that the module offers which is spelled most like the one written, or a path into a module below it, `Foo.a` for `Foo-a` or `Foo_a` | `name: NamedItem` |
| `further-down-in-the-block` | `FurtherDownInTheBlock` | the module is a named block that is still open, and declares the name below | `line: u64` |
| `kept-by-a-block` | `KeptByABlock` | the module is a named block, which has a row of that spelling with no `pub` | none |
| `no-mod-line` | `NoModLine` | the path goes on behind `name`, which may be a file that no `mod` line of `module` declares | `module: NamedModule`; `name: NamedItem` |
| `of-prim` | `OfPrim` | the module is `Prim` | `hint: PrimHint` |
| `private-to` | `PrivateTo` | the module has a row of that spelling, which this importer does not see | `module: NamedModule` |

## `HowAHostGaveAVariable`

How a host gave a variable with a term.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `handed-over-under-the-key` | `HandedOverUnderTheKey` | among the scope's `handed`, under a key | none |
| `lent-as` | `LentAs` | among the scope's `locals` | none |

## `HowToBind`

What to do about a name that a signature binds, so that a clause can write it.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `at-its-place-among-the-arguments` | `AtItsPlaceAmongTheArguments` | it is implicit, after an explicit argument | `function: NamedItem`; `bound: NamedItem`; `written: NamedItem` |
| `on-the-left` | `OnTheLeft` | it is implicit, before every explicit argument: `f {bound = written} … = …` | `function: NamedItem`; `bound: NamedItem`; `written: NamedItem` |
| `use-what-the-left-writes` | `UseWhatTheLeftWrites` | it is an explicit argument, or one whose label the left writes | none |

## `InABlock`

A name of a named block that the place does not stand in.

| Field | Type | What it is |
|---|---|---|
| `block` | `NamedItem` | the block's path from the place |
| `begins_at` | `Option<NamedItem>` | the block of the file at which that path begins; none: it is another file's |
| `part_at` | `Option<u64>` | the line at which that block was last opened again |
| `goes_on` | `bool` | it is opened again below, and cannot be applied till then |
| `name` | `NamedItem` |  |
| `by_a_part` | `bool` | the text has a part of that name |
| `add` | `Option<crate::message::Import>` | the line that brings it; none if it, or a block on the way, lacks `pub` |
| `takes_parameters` | `bool` | at the place it takes parameters of the block |

## `Leaf`

How far antt had read one leaf of a `use` line when it found something: what the line says, and where the walk down the leaf's path stood.

| Field | Type | What it is |
|---|---|---|
| `taken_from` | `NamedModule` | The module that the line takes the leaf from: the part of the path that the loader found as a module. It was had, so it has a whole name. Spelled as the line names it, without the `package.` that a text may have in front. |
| `path` | `NamedItem` | what the line writes behind that, which may go on through rows: `Nat.add` in `from lib use Nat.add`. It has no whole name: see `name`. |
| `renamed` | `Option<NamedItem>` | `as …` |
| `public` | `bool` | the line is marked `pub` |
| `unfoldable` | `bool` | the line is marked `unfoldable` |
| `syntax` | `bool` | the leaf is marked `syntax` |
| `to_bring` | `Option<ToBring>` | what the leaf is to bring, where its form says so: that of `use a.b` brings a module; one in a list, and an item of a line that came with a host's term, an item. `None`: whatever the table has under the name |
| `came` | `Came` |  |
| `module_at` | `crate::span::Span` | Where the line names its module. Of a line that a host gave: the place that the host gave for the module's name, or else for the line, by which the host knows which of its lines it is. |
| `stood_in` | `NamedModule` | The module whose table the walk had come to: `taken_from`, or one that it reached from there through rows that denote modules. It has a whole name, and is spelled by it, with any escape that it needs. |
| `name` | `NamedItem` | The name at which the walk stood: the step of `path` that this table was asked for. Or, once the path has gone on behind an item of the table to a member of it that was found (`s` in `use L.A.N.s`), that member. Where one row that denotes an item answers to it, it is that item, with its whole name and its module. BUT FOR ONE CASE, in which both are `None`: the line came with a host's term, and the item is declared in a module that is not among the lines that the host's entry was opened with. There the scope checker is not told which module a file is. So it is with every item that a finding at such a line holds. |

## `MadeARow`

What has made a name a row of a module's table: a line of the module's header, or a child that the library has.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-mod-line-declares-a-child` | `AModLineDeclaresAChild` | a `mod` line of the text declares a child module of that name | none |
| `a-named-block` | `ANamedBlock` | a named block has it | none |
| `a-pub-use-line-passes-on-a-constructor` | `APubUseLinePassesOnAConstructor` | a `pub` line passes on a constructor under it, and the name is wanted for a constructor | none |
| `a-use-line-brings-a-module-under-it` | `AUseLineBringsAModuleUnderIt` | a `use` line brings a module under it | none |
| `a-use-line-brings-it` | `AUseLineBringsIt` | a `use` line brings an item under it | none |
| `the-library-has-a-child` | `TheLibraryHasAChild` | the library has a child module of that name, which no `mod` line of the text declares: the host gives it | none |

## `MarkOfABody`

A mark that says something of a definition's body.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `abbrev` | `Abbrev` | `abbrev` | none |
| `unfoldable` | `Unfoldable` | `unfoldable` | none |

## `MarksThatShow`

The marks by which other modules can unfold a definition.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `abbrev` | `Abbrev` | `abbrev` | none |
| `both` | `Both` | `unfoldable abbrev`, which has an `unfolding` line | none |
| `bundle` | `Bundle` | none: it is `pub unfolding K = (f, g)` | none |
| `unfoldable` | `Unfoldable` | `unfoldable` | none |

## `ModuleBrought`

A line, or a leaf of one, that brings a module in under a name.

| Field | Type | What it is |
|---|---|---|
| `module` | `NamedModule` | the module, which was had: it has a whole name, and is spelled by it, with any escape that it needs |
| `under` | `NamedItem` | the name that it is to get here |

## `NoConstructor`

Why a name in a pattern is no constructor.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `a-block-has-one` | `ABlockHasOne` | a named block has a constructor of that name | `in_it: Box<InABlock>` |
| `a-definition-has-the-name` | `ADefinitionHasTheName` | it names a definition that is not marked `pattern` | none |
| `a-module-has-one` | `AModuleHasOne` | a module that a `use` line names has a constructor of that name | `not_brought: NotBrought` |
| `none-in-scope` | `NoneInScope` | nothing in scope has the name | none |
| `something-else-has-the-name` | `SomethingElseHasTheName` | it names something else | none |

## `NoItem`

Why `head.member` at the end of a `use` path is no item.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `constructor-not-passed-on` | `ConstructorNotPassedOn` | `head` is a data type that has such a constructor, which the table does not have under that name | none |
| `derived` | `Derived` | `head` is a data type, and `member` names a definition that antt derives wherever it is written | none |
| `no-constructor` | `NoConstructor` | `head` is a data type | none |
| `no-field` | `NoField` | `head` is a record | none |
| `no-member` | `NoMember` | `head` is anything else | none |

## `NoPattern`

Why a definition at the head of a pattern is none.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `cannot-be-held` | `CannotBeHeld` | antt cannot read the type at which it stands | none |
| `leaves` | `Leaves` | the explicit argument of this number, from 1, stands nowhere in it, or in implicit places alone | `argument: u32` |
| `matches-more` | `MatchesMore` | written out, it matches this, which is no call of it | `matched: ShownTerm` |
| `no-abbrev-by-itself` | `NoAbbrevByItself` | it is abstract, or a member of a `mutual` block | none |
| `no-constructor-for-a-case` | `NoConstructorForACase` | it heads a case of `elim`, and comes to a tuple | none |
| `of-another-type` | `OfAnotherType` | it stands at another type than it ends in | `its: ShownTerm`; `matched: ShownTerm` |
| `stops` | `Stops` | its call comes to this, which is no constructor or tuple, nor beneath one an argument | `at: ShownTerm` |
| `stops-at-a-literal` | `StopsAtALiteral` | its call comes to this literal of a native extension, or holds it | `at: ShownTerm` |
| `takes` | `Takes` | the pattern gives it other arguments than its explicit ones, which are so many | `arguments: u32` |
| `twice` | `Twice` | an argument stands in it again, and matching does not force that: written out, it matches this | `matched: ShownTerm` |

## `NotBrought`

A constructor of a module that a `use` line of the file names, and that no line brings in.

| Field | Type | What it is |
|---|---|---|
| `add` | `crate::message::Import` | the line that would bring it |
| `module` | `NamedItem` | the module, as the file names it; of several, the first in the alphabet |

## `NotDeclaredSoFar`

Why a module's own path does not name something.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `being-declared` | `BeingDeclared` | it is being declared where the path stands | none |
| `brought-in` | `BroughtIn` | the module brings it in | none |
| `nothing-above` | `NothingAbove` | nothing of that name is declared above | none |
| `part-of` | `PartOf` | it is a part of an operator that is declared above | `operator: Box<NamedItem>` |

## `NotInAMutualBlock`

A declaration that cannot stand in a `mutual` block.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `bundle` | `Bundle` | `unfolding K = (f, g)` | none |
| `module` | `Module` | a `mod _` block | none |
| `mutual` | `Mutual` | another `mutual` block | none |
| `open` | `Open` | an `open` line | none |
| `record` | `Record` | a `record` declaration | none |
| `ruleset` | `Ruleset` | a `ruleset` | none |
| `use` | `Use` | a `use` line | none |

## `NotInScope`

A name that nothing binds, and what antt knows of why: the clause "`x` is not in scope …".

| Field | Type | What it is |
|---|---|---|
| `name` | `NamedItem` | the name, with its escape if it needs one |
| `why` | `Unbound` |  |
