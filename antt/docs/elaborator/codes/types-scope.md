



































































































































































# The types of fields that `crates/antt-elab/src/matter/scope.rs` declares
## `Assoc`
## `BindsTogether`
## `BroughtByAGlobAlone`
## `Came`
## `Clash`
## `Fixity`
## `FixityCouldBeDeclared`
## `FurtherOfADottedName`
## `Guess`
## `HidesALibrary`
## `Hint`
## `HowAHostGaveAVariable`
## `HowToBind`
## `InABlock`
## `Leaf`
## `MadeARow`
## `MarkOfABody`
## `MarksThatShow`
## `ModuleBrought`
## `NoConstructor`
## `NoItem`
## `NoPattern`
## `NotBrought`
## `NotDeclaredSoFar`
## `Note`
## `NothingBeforeTheDot`
## `NotInAMutualBlock`
## `NotInScope`
## `NotMeantEither`
## `OnlyBindsNames`
## `OperatorInScope`
## `Owner`
## `OwnerKind`
## `OwnerOfMembers`
## `OwnPart`
## `PastWhatHidesIt`
## `PrimHint`
## `SharesTheTelescope`
## `ShownDefinition`
## `ShownItem`
## `ThroughTheModule`
## `ToBring`
## `ToBringTheModule`
## `ToMarkPublic`
## `Unbound`
## `UnfoldWord`
## `WantedFor`
## `WantsAnOperator`
## `WhichHasTheHole`
## `WholePath`
## `WhoseWhere`
## `WhyTheyClash`
## `WordOfABody`
## `WrittenLikeAMember`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A `pub` definition whose body other modules can come to see.
A binder that joins the parameters of the enclosing `mod _` blocks in one telescope.
A constructor of a module that a `use` line of the file names, and that no line brings in.
A declaration that cannot stand in a `mutual` block.
A dotted name `before.last`, where nothing that has members is named `before`. The three names are the author's text as it is written, `«` and `»` and all: it may be no qualified name at all, as `λx.x` is none.
A dotted name that begins with a module's whole path, whose first name a declaration of the file hides. `name`, `first` and `rest` are the author's text as it is written.
A fixity as it is declared.
A line, or a leaf of one, that brings a module in under a name.
A mark that says something of a definition's body.
A name of a named block that the place does not stand in.
A name that nothing binds, and what antt knows of why: the clause "`x` is not in scope …".
A part of a declaration that is read before the declared name is in scope.
A place that binds names and matches nothing.
A word that says something of the bodies of a `mutual` block.
An item that a refusal of the rule on what other modules may see lists, with the definition through which they would meet it.
An operator, and the fixity that is in scope for it where it is written.
How a host gave a variable with a term.
How an item of a module is written where the first name of the module's whole path is hidden.
How an operator associates.
How antt came by a line that imports.
How far antt had read one leaf of a `use` line when it found something: what the line says, and where the walk down the leaf's path stood.
How to read them: `README.md`.
Of two names that differ only in a hole for a `_`.
One way to write an item of a module that a `use` line of the file names, and whose table of exports has that item.
The first name of a refused `use` path is no name that such a path can begin with, and a glob of the same header brings it.
The kinds of thing that have members.
The marks by which other modules can unfold a definition.
The word after which definitions are named that are to unfold.
Two constructors that cannot be brought in under one name.
What a leaf is to bring, and nothing else.
What a name is that is written behind the name of a record or a data type, and a dot.
What a name that is not in scope may have been meant to be.
What an item is behind which a member was looked for.
What antt knows besides of a name that a module does not offer.
What else has the spelling of a name that the file is declaring, and is not meant where that name is refused.
What else is known of a dotted name `before.last`, where nothing that has members is named `before`.
What has made a name a row of a module's table: a line of the module's header, or a child that the library has.
What has members: a name can be written behind its name and a dot.
What in a `do` block stands for an application of an operator.
What is said of a name that `Prim` does not export.
What is told of a dotted name `path.item` where `path` may be meant for the whole path of a module that is not to be had, or is that of the module at hand. It is advice: it stands behind what was found.
What the scope checker puts after what the operator parser has found: a likely cause. (An entry of the message's additions: `crate::matter::Added::NotedByTheScopeChecker`. Where the text may have been meant as a section, the note is the parser's `SlipOfForm`.)
What to do about a leaf that is to bring an item and whose path ends at a module.
What to do about a name that a signature binds, so that a clause can write it.
What wants a name that is a row of the module's table already.
What would have to be marked `pub` for a member of a `pub` set.
Where a fixity could be declared for an operator that has none in scope (`fixity::Declarable`).
Where names are bound together, so that they must differ.
Whose `where` block hides a function.
Why `head.member` at the end of a `use` path is no item.
Why a definition at the head of a pattern is none.
Why a module's own path does not name something.
Why a name in a pattern is no constructor.
Why nothing binds a name, as far as antt can tell. Each is a fact about what is declared, brought in or at hand, and no guess at a spelling.
Why two constructors cannot share a name.
| `a-block-has-it` | `ABlockHasIt` | a named block has it, or an operator of which it is a name part | `in_it: Box<InABlock>` |
| `a-block-has-one` | `ABlockHasOne` | a named block has a constructor of that name | `in_it: Box<InABlock>` |
| `a-block-hides-it` | `ABlockHidesIt` | it names a block here, which hides what has the name further out `path`: the whole path of that, if it needs no argument. | `path: Option<NamedItem>` |
| `a-child-module-is-so-named` | `AChildModuleIsSoNamed` | a module has it, but the file's module has a child module of that name, so that no line can bring it under it `of_module`: the module that has it, as a line can write it. | `of_module: NamedItem` |
| `a-comma-ends-a-binder` | `ACommaEndsABinder` | After `Finding::NotInScope` in a tuple: a λ or `let` that ends an earlier component binds that name. | none |
| `a-constructor` | `AConstructor` | a constructor of the data type | none |
| `a-constructor` | `AConstructor` | a constructor, or several, of data types that have a name here `write`: how to mean it: each behind its data type. | `name: NamedItem`; `write: Vec<NamedItem>` |
| `a-declaration` | `ADeclaration` | a declaration of the module's own: at its top, or in a `mod _` block at any depth. (One in a `where` block is not held to this.) | none |
| `a-definition-has-the-name` | `ADefinitionHasTheName` | it names a definition that is not marked `pattern` | none |
| `a-derived-name` | `ADerivedName` | the name of a definition that antt derives for a data type, whether or not this type has it | none |
| `a-field-of-a-star` | `AFieldOfAStar` | the first name, `field`, is a field that a `*` brings, which yields to the library or module of that name; `rest` follows its dot | `field: NamedItem`; `rest: NamedItem` |
| `a-hole-or-a-blank` | `AHoleOrABlank` | the first name is a hole or a blank, which has no type to project from | none |
| `a-label-before-as` | `ALabelBeforeAs` | it is the label of a field above, whose line gives the later fields another name for it, `x as y : A` | `binder: NamedItem` |
| `a-later-part` | `ALaterPart` | it is a later part of an operator that was begun behind a module | `part: NamedItem` |
| `a-let-has-no-clauses` | `ALetHasNoClauses` | After `Finding::NotInScope` in the type of a `let` that binds that name: a clause under a signature may have been read as a part of the type. | none |
| `a-list-asks-for-it` | `AListAsksForIt` | After `Finding::NotInScope` at a bracket or a comma: a list asks for that name. | none |
| `a-mod-line-declares-a-child` | `AModLineDeclaresAChild` | a `mod` line of the text declares a child module of that name | none |
| `a-mod-line` | `AModLine` | a `mod` line, for the child that it declares | none |
| `a-module-bars-it` | `AModuleBarsIt` | the loader found the path in the text, and could not fetch a module on the way, or this file may not name it | `bars: Box<crate::message::NotHad>` |
| `a-module-brought` | `AModuleBrought` | a `use` line, for the module that it brings `write`: the line under a name of the author's choice. | `write: Box<crate::message::Import>` |
| `a-module-has-it` | `AModuleHasIt` | a module that a `use` line of the file names has it, and no line brings it `group`: the path and arguments of a line whose list can take it; empty if `add` applies the module and no line does so. `also`: the other such modules. | `add: crate::message::Import`; `group: NamedItem`; `module: NamedItem`; `also: Vec<NamedItem>` |
| `a-module-has-one` | `AModuleHasOne` | a module that a `use` line names has a constructor of that name | `not_brought: NotBrought` |
| `a-module-of-a-named-module` | `AModuleOfANamedModule` | `through`, a module that a `use` line of the file names, has a module `before` in its table, which has `last`: the line `add` brings it | `through: NamedModule`; `add: Box<crate::message::Import>` |
| `a-module` | `AModule` | a module that the file names | `name: NamedItem` |
| `a-module` | `AModule` | a module | none |
| `a-module` | `AModule` | it names a module here, and no item | none |
| `a-named-block` | `ANamedBlock` | a named block has it | none |
| `a-named-block` | `ANamedBlock` | a named block | none |
| `a-native-module-has-it` | `ANativeModuleHasIt` | the module of a native extension that is enabled has it, and is not open | `module: NamedItem`; `add: crate::message::Import` |
| `a-pub-use-line-passes-on-a-constructor` | `APubUseLinePassesOnAConstructor` | a `pub` line passes on a constructor under it, and the name is wanted for a constructor | none |
| `a-tail-reaches-as-far-right-as-it-can` | `ATailReachesAsFarRightAsItCan` | After `Finding::PartCannotStandHere` inside a λ, a `let` or a `do` block that ends an expression: the part may go on with an operator that was begun left of that. | none |
| `a-use-line-brings-a-module-under-it` | `AUseLineBringsAModuleUnderIt` | a `use` line brings a module under it | none |
| `a-use-line-brings-it` | `AUseLineBringsIt` | a `use` line brings an item under it | none |
| `abbrev` | `Abbrev` | `abbrev` | none |
| `abbrev` | `Abbrev` | `abbrev` | none |
| `abbrev` | `Abbrev` | `abbrev` | none |
| `add-a-line` | `AddALine` | by the module's last name, once this line is added. What stands further down the file is not known, so the line is told with its condition. | `add: Box<crate::message::Import>` |
| `add-a-line` | `AddALine` | once this line is added, which brings the module in as `X`: that stands for a name that is free there | `add: Box<crate::message::Import>` |
| `add` | `crate::message::Import` | the line that would bring it |
| `add` | `Option<crate::message::Import>` | the line that brings it; none if it, or a block on the way, lacks `pub` |
| `also` | `Option<NotMeantEither>` | something else has the spelling of the name that is being declared, and is not meant in silence: one more sentence says whose it is and how to mean it |
| `among-the-fields` | `AmongTheFields` | the name is a field, used inside its record's body: among the fields | none |
| `an-item` | `AnItem` | an item | none |
| `an-opener-of-another-language` | `AnOpenerOfAnotherLanguage` | `before` opens a binder in another language, as `λx` does in `λx.x`: antt's way of it is told (`crate::habits::way_of_an_opener`) | none |
| `another-of-the-file` | `AnotherOfTheFile` | another item of the file | `name: NamedItem` |
| `as-data` | `AsData` | it is a `use` line of the module that a host gives as data (`session::entry::UseLine`): it makes a row of the module's table, as a written one does | none |
| `assoc` | `Assoc` |  |
| `at-its-place-among-the-arguments` | `AtItsPlaceAmongTheArguments` | it is implicit, after an explicit argument | `function: NamedItem`; `bound: NamedItem`; `written: NamedItem` |
| `axiom-is-brought-in-as` | `AxiomIsBroughtInAs` | it is `Axiom`, and a line brings the built-in axiom module in under `alias`, which may be `Axiom` itself | `alias: NamedItem` |
| `axiom-is-not-open` | `AxiomIsNotOpen` | it is `Axiom`, and no line brings the built-in axiom module | `add: crate::message::Import` |
| `before` | `NamedItem` | what stands before its last dot |
| `begin-alike` | `BeginAlike` | where none is spelled nearly like it: some of the names that the module offers which begin as the one written does, the most alike first | `names: Vec<NamedItem>` |
| `begin` | `NamedItem` | how the path is to begin instead, as a line of this file writes it |
| `begins_at` | `Option<NamedItem>` | the block of the file at which that path begins; none: it is another file's |
| `being-declared` | `BeingDeclared` | it is being declared where the path stands | none |
| `being-declared` | `BeingDeclared` | the module is a named block that is still open, and the name is being declared | none |
| `belongs-to-the-axiom-module` | `BelongsToTheAxiomModule` | the built-in axiom module exports it | `name: NamedItem`; `add: crate::message::Import` |
| `bind` | `Bind` | the left side of one `←` | none |
| `binding` | `Binding` | a statement that binds, `b ← e` | none |
| `block` | `NamedItem` | the block's path from the place |
| `both` | `Both` | `unfoldable abbrev`, which has an `unfolding` line | none |
| `bound-by-the-signature` | `BoundByTheSignature` | the signature of a function that is being defined binds it, and a signature's names do not reach the clauses | `function: NamedItem`; `remedy: HowToBind` |
| `brought-in-as` | `BroughtInAs` | by the name under which a line brings the module in | `name: NamedItem` |
| `brought-in` | `BroughtIn` | the module brings it in | none |
| `brought-under-another-name` | `BroughtUnderAnotherName` | a `use` line brings it under another name `from`: the module, as the file's line names it. | `from: NamedItem`; `alias: NamedItem` |
| `brought-with-its-module-so-named` | `BroughtWithItsModuleSoNamed` | an item that a `use` line brings, whose module is brought in under that spelling too | `name: NamedItem` |
| `brought-without-its-module` | `BroughtWithoutItsModule` | an item that a `use` line brings, whose module has no name here | `name: NamedItem` |
| `brought` | `Brought` | an item that a `use` line or the prelude brings `write`: how to mean it: each qualified spelling under which the file can write it. | `name: NamedItem`; `write: Vec<NamedItem>` |
| `built-in` | `BuiltIn` | a `use` line asks for a name of the prelude, or for a symbol of the syntax, as `×` by `◌×◌` | `word: NamedItem` |
| `bundle` | `Bundle` | `unfolding K = (f, g)` | none |
| `bundle` | `Bundle` | none: it is `pub unfolding K = (f, g)` | none |
| `by-its-whole-path` | `ByItsWholePath` | by the module's whole path, which needs no new line | none |
| `by-the-name-of-the-module` | `ByTheNameOfTheModule` | by a name under which a line has brought the module in, and which is not hidden too | `name: NamedItem` |
| `by_a_part` | `bool` | the text has a part of that name |
| `came` | `Came` |  |
| `cannot-be-held` | `CannotBeHeld` | antt cannot read the type at which it stands | none |
| `colon-set-tight` | `ColonSetTight` | it, or a name after it in a bracket that it begins, has a colon against it and is no name in scope: `(w x: A)`, `(x:A)`; or a binder in scope is it with a colon: `λ x: A. x` | `written: NamedItem` |
| `constructor-not-passed-on` | `ConstructorNotPassedOn` | `head` is a data type that has such a constructor, which the table does not have under that name | none |
| `cut-by-an-arrow` | `CutByAnArrow` | After `Finding::PartExpectedToContinue` at the end of an expression behind which an arrow stands: the parser cuts a text at an arrow before the operators are resolved. `operators`: the finding's `begun`. | `operators: Vec<NamedItem>` |
| `data-type` | `DataType` | a data type, whose members are its constructors and what antt derives for it | none |
| `data-type` | `DataType` | a data type, whose members are its constructors and what is derived for it `like_a_derived_name`: the member is spelled like something that is derived, so the sentence tells the derived names too. | `constructors: Vec<NamedItem>`; `like_a_derived_name: bool` |
| `declared-further-down` | `DeclaredFurtherDown` | the file declares it below | `line: u64` |
| `definition` | `Definition` | a definition with no members | none |
| `derived` | `Derived` | `head` is a data type, and `member` names a definition that antt derives wherever it is written | none |
| `did-you-mean` | `DidYouMean` | the name that the module offers which is spelled most like the one written, or a path into a module below it, `Foo.a` for `Foo-a` or `Foo_a` | `name: NamedItem` |
| `did-you-mean` | `DidYouMean` | the one name at hand that is strictly nearest (`crate::nearest`), or a path into a module, `Foo.a` for `Foo-a` or `Foo_a` `add`: the line that would bring it, or its module, if a module has it which a line names. `marks`: the two differ only in a hole for a `_`. | `name: NamedItem`; `add: Option<crate::message::Import>`; `marks: Option<WhichHasTheHole>` |
| `ends-an-operator` | `EndsAnOperator` | the first name, `part`, is the last part of an operator in scope; `rest` follows its dot | `part: NamedItem`; `rest: NamedItem` |
| `field-of-a-record` | `FieldOfARecord` | a field of a record | none |
| `first` | `NamedItem` | its first name: the declaration's, and the library's |
| `first` | `NamedItem` | the first name of the refused path |
| `fixities` | `Fixities` | they come with two fixities; `None`: with none declared | `was: Option<Fixity>`; `is: Option<Fixity>` |
| `fixity` | `Option<Fixity>` | its fixity there; none, where none is in scope for it |
| `from-a-goal` | `FromAGoal` | it looks like a variable as a goal shows it, with a suffix | `bound: NamedItem`; `function: NamedItem`; `remedy: HowToBind` |
| `further-down-in-the-block` | `FurtherDownInTheBlock` | the module is a named block that is still open, and declares the name below | `line: u64` |
| `further` | `FurtherOfADottedName` | how the sentence goes on |
| `generated` | `Generated` | a field's projection function | none |
| `give-it-as-a-module` | `GiveItAsAModule` | the leaf came as data: it is to be given as `LeafForm::Module` | none |
| `glob` | `NamedItem` | the glob's path, from a library's name on |
| `glued-punctuation` | `GluedPunctuation` | it is a placeholder with punctuation glued to it `written`: what was read as one name, as the text has it. `part`: the punctuation. | `written: NamedItem`; `part: NamedItem` |
| `goes_on` | `bool` | it is opened again below, and cannot be applied till then |
| `guess` | `Option<Guess>` | what the name may have been meant to be: advice that may not bear on what was found |
| `handed-over-under-the-key` | `HandedOverUnderTheKey` | among the scope's `handed`, under a key | none |
| `header` | `Header` | the parameters and the type of a `data` or `record` declaration | none |
| `hidden` | `Hidden` | it looks so, and two variables are named `bound`; `nearer`: where the nearest is bound | `bound: NamedItem`; `nearer: Place` |
| `hypothesis-pattern` | `HypothesisPattern` | `(x → h)` | none |
| `in-a-where-block` | `InAWhereBlock` | it is the function whose `where` block is being read, or another function of that one's `mutual` block, or a name part of such a function `name_part`: the name is a name part of `function`. `in_a_pattern`: it stands in a pattern, where nothing is called: the advice on how to pass the call is left out. | `function: NamedItem`; `whose: WhoseWhere`; `name_part: Option<NamePart>`; `in_a_pattern: bool` |
| `in-its-module-block` | `InItsModuleBlock` | the name is a parameter of a `mod _` block: in that block | none |
| `in-its-own-fields` | `InItsOwnFields` | it is the record whose fields are being read | `record: NamedItem` |
| `in-its-own` | `InItsOwn` | it is what is being declared, or a name part of that, and stands in a part of the declaration that comes before the name is in scope `name_part`: the name is a name part of `owner`. | `owner: NamedItem`; `part: OwnPart`; `name_part: Option<NamePart>` |
| `in-the-block-of-the-open-line` | `InTheBlockOfTheOpenLine` | an `open` line brought the name: in the block in which that line stands | none |
| `in-the-module-that-declares-it` | `InTheModuleThatDeclaresIt` | the name is imported: only in the module that declares it | none |
| `in_a_block` | `bool` | it stands in a `mutual` block, which carries the marks and the `unfolding` line |
| `is` | `NamedItem` | the one that this line brings, spelled so too |
| `item` | `NamedItem` | spelled as the text has it |
| `item` | `NamedItem` | the item. (A private type of the `mutual` block that is being declared is held by its spelling alone: it is no item yet.) |
| `its-data-type` | `ItsDataType` | the member is a constructor | none |
| `its-own` | `ItsOwn` | the function's own | none |
| `kept-by-a-block` | `KeptByABlock` | the module is a named block, which has a row of that spelling with no `pub` | none |
| `kind` | `OwnerKind` |  |
| `lambda` | `Lambda` | one λ | none |
| `last-name-of-a-module` | `LastNameOfAModule` | `before` is the last name of a module that a `use` line of the file names, and that has `last` as this file sees it | `module: NamedModule`; `write: ThroughTheModule` |
| `last` | `NamedItem` | what stands behind that dot |
| `leaves` | `Leaves` | the explicit argument of this number, from 1, stands nowhere in it, or in implicit places alone | `argument: u32` |
| `left-hand-side` | `LeftHandSide` | a clause's left-hand side | none |
| `left-of-a-bind` | `LeftOfABind` | the left side of `←`, where it is a bare name | none |
| `left` | `Left` | `infixl` | none |
| `lent-as` | `LentAs` | among the scope's `locals` | none |
| `level` | `u32` |  |
| `list` | `List` | a `ruleset`'s list | none |
| `mark-of-a-private-item` | `MarkOfAPrivateItem` | it is the first word of antt's mark for another module's private item, pasted back | none |
| `mark-of-what-is-out-of-reach` | `MarkOfWhatIsOutOfReach` | it is the first word of antt's mark for an item that it found no way to write, pasted back | none |
| `marks` | `MarksThatShow` |  |
| `matches-more` | `MatchesMore` | written out, it matches this, which is no call of it | `matched: ShownTerm` |
| `may-be-a-whole-path` | `MayBeAWholePath` | `before` may be meant for the whole path of a module: the sentence advises on that | `path: Box<WholePath>` |
| `module_at` | `crate::span::Span` | Where the line names its module. Of a line that a host gave: the place that the host gave for the module's name, or else for the line, by which the host knows which of its lines it is. |
| `module` | `Module` | a `mod _` block | none |
| `module` | `NamedItem` | the module, as the file names it; of several, the first in the alphabet |
| `module` | `NamedModule` | the module whose whole path it begins with |
| `module` | `NamedModule` | the module, which was had: it has a whole name, and is spelled by it, with any escape that it needs |
| `mutual` | `Mutual` | another `mutual` block | none |
| `name-part-of-an-operator-not-brought` | `NamePartOfAnOperatorNotBrought` | it is a name part of one operator that a module has which a `use` line names, and no line brings the operator | `name_part: NamePart`; `operator: NamedItem`; `module: NamedItem`; `add: crate::message::Import` |
| `name` | `NamedItem` |  |
| `name` | `NamedItem` | by its spelling alone: it is being declared, so it is no item yet |
| `name` | `NamedItem` | The name at which the walk stood: the step of `path` that this table was asked for. Or, once the path has gone on behind an item of the table to a member of it that was found (`s` in `use L.A.N.s`), that member. Where one row that denotes an item answers to it, it is that item, with its whole name and its module. BUT FOR ONE CASE, in which both are `None`: the line came with a host's term, and the item is declared in a module that is not among the lines that the host's entry was opened with. There the scope checker is not told which module a file is. So it is with every item that a finding at such a line holds. |
| `name` | `NamedItem` | the name, with its escape if it needs one |
| `name` | `NamedItem` | the whole of it |
| `name` | `NamedItem` | the whole of it |
| `named-so-elsewhere` | `NamedSoElsewhere` | it is a name or keyword of another language: antt's way of it is told (`crate::habits::way_of_a_name`) | none |
| `nested-action` | `NestedAction` | a nested action `(← e)` | none |
| `no-abbrev-by-itself` | `NoAbbrevByItself` | it is abstract, or a member of a `mutual` block | none |
| `no-constructor-for-a-case` | `NoConstructorForACase` | it heads a case of `elim`, and comes to a tuple | none |
| `no-constructor` | `NoConstructor` | `head` is a data type | none |
| `no-field` | `NoField` | `head` is a record | none |
| `no-member` | `NoMember` | `head` is anything else | none |
| `no-member` | `NoMember` | nothing: there is no such member | none |
| `no-mod-line` | `NoModLine` | the path goes on behind `name`, which may be a file that no `mod` line of `module` declares | `module: NamedModule`; `name: NamedItem` |
| `no-option-of-this-tactic` | `NoOptionOfThisTactic` | it stands before a numeral in a call of `tactic`, and is the word of another tactic's option `options`: the words of the options that `tactic` has. | `tactic: NamedItem`; `options: Vec<NamedItem>` |
| `no-such-extension` | `NoSuchExtension` | it is `Native` | none |
| `non` | `Non` | `infix` | none |
| `none-in-scope` | `NoneInScope` | nothing in scope has the name | none |
| `nothing-above` | `NothingAbove` | nothing of that name is declared above | none |
| `nothing-more-is-known` | `NothingMoreIsKnown` | nothing more is known | none |
| `nowhere` | `Nowhere` | nowhere: the name is bound by a λ, a Π or `×`, a pattern, a `let`, a case, or a parameter of a `data` or `record` declaration | none |
| `of-a-function-of-its-mutual-block` | `OfAFunctionOfItsMutualBlock` | that of another function of its `mutual` block | none |
| `of-another-type` | `OfAnotherType` | it stands at another type than it ends in | `its: ShownTerm`; `matched: ShownTerm` |
| `of-no-module` | `OfNoModule` | no module is found by it | `path: NamedItem` |
| `of-prim` | `OfPrim` | the module is `Prim` | `hint: PrimHint` |
| `of-the-module-at-hand` | `OfTheModuleAtHand` | `path` is the path of the module at hand, in a term that a front end hands over: such a term names only the modules that its import lines name `hidden`: another thing of that name hides the item where the term stands: a variable, a `where`-bound function, a name that an `open` line brings. | `item: NamedItem`; `hidden: bool` |
| `on-the-left` | `OnTheLeft` | it is implicit, before every explicit argument: `f {bound = written} … = …` | `function: NamedItem`; `bound: NamedItem`; `written: NamedItem` |
| `one-type` | `OneType` | both are constructors of this data type | `data_type: NamedItem` |
| `open` | `Open` | an `open` line | none |
| `opened-further-down` | `OpenedFurtherDown` | an `open` line further down, in a block that holds this use, brings it | `line: u64` |
| `operator` | `NamedItem` | the operator, by its spelling |
| `option_of` | `Option<NamedItem>` | the name is the word of an option of this tactic's call, and the option wants a numeral after it: a remark says so |
| `parameter-of-a-data-declaration` | `ParameterOfADataDeclaration` | a parameter of a data declaration | none |
| `parameter-of-a-record` | `ParameterOfARecord` | a parameter of a record | none |
| `parameter-of-an-inner-block` | `ParameterOfAnInnerBlock` | a parameter of a `mod _` block inside the other | none |
| `part-of` | `PartOf` | it is a part of an operator that is declared above | `operator: Box<NamedItem>` |
| `part_at` | `Option<u64>` | the line at which that block was last opened again |
| `passed-over` | `PassedOver` | it looks so, but is another variable than the argument `bound` | `bound: NamedItem`; `function: NamedItem`; `written: NamedItem` |
| `path` | `NamedItem` | what the line writes behind that, which may go on through rows: `Nat.add` in `from lib use Nat.add`. It has no whole name: see `name`. |
| `pattern-of-a-lambda-or-a-let` | `PatternOfALambdaOrALet` | a component of a tuple pattern or of a record's pattern that only binds: a λ's, a `let`'s, or that on the left of `←`. (The words name the first two.) | none |
| `pattern` | `Pattern` | one pattern: a case's, or that of a `let`, be it a `do` statement's. (The pattern of a λ is told as `BindsTogether::Lambda`, and that on the left of `←` as `BindsTogether::Bind`.) | none |
| `perhaps-a-binders-dot` | `PerhapsABindersDot` | nothing: the sentence recalls that a binder's dot is followed by a space | none |
| `prim-is-the-prelude` | `PrimIsThePrelude` | nothing is known of it | none |
| `private-to` | `PrivateTo` | the module has a row of that spelling, which this importer does not see | `module: NamedModule` |
| `public` | `bool` | the line is marked `pub` |
| `read-as-one-name` | `ReadAsOneName` | it can be cut at parts of operators in scope so that each piece between is a numeral or a name in scope, and each end is that or empty; not at a dash between two declared names `part`: the first of the parts. `several`: it is cut at more than one part. `write`: the words, with spaces between them. | `part: NamedItem`; `several: bool`; `write: NamedItem` |
| `record` | `Record` | a `record` declaration | none |
| `record` | `Record` | a record's fields | none |
| `record` | `Record` | a record, whose members are its fields | none |
| `record` | `Record` | a record, whose members are its fields' projection functions | none |
| `refused-by-the-host` | `RefusedByTheHost` | the front end that handed the term over binds it and refuses its use `reason`: the number that the front end gave with it. | `reason: u64` |
| `renamed` | `Option<NamedItem>` | `as …` |
| `rest` | `NamedItem` | what stands behind that path |
| `right` | `Right` | `infixr` | none |
| `ruleset` | `Ruleset` | a `ruleset` | none |
| `sequence` | `Sequence` | an `e` with statements after it | none |
| `set-apart-from-its-operator` | `SetApartFromItsOperator` | with the sign before it, it spells a part of an operator in scope: `≡ ⟨` `write`: that part. | `write: NamedItem` |
| `sigma-binder` | `SigmaBinder` | one Σ binder | none |
| `signature` | `Signature` | a definition's signature | none |
| `something-else-has-the-name` | `SomethingElseHasTheName` | it names something else | none |
| `something-else` | `SomethingElse` | anything else | none |
| `stood_in` | `NamedModule` | The module whose table the walk had come to: `taken_from`, or one that it reached from there through rows that denote modules. It has a whole name, and is spelled by it, with any escape that it needs. |
| `stops-at-a-literal` | `StopsAtALiteral` | its call comes to this literal of a native extension, or holds it | `at: ShownTerm` |
| `stops` | `Stops` | its call comes to this, which is no constructor or tuple, nor beneath one an argument | `at: ShownTerm` |
| `syntax` | `bool` | the leaf is marked `syntax` |
| `taken-by-the-block-further-down` | `TakenByTheBlockFurtherDown` | a named block around declares it below, and something further out has the name too | `line: u64` |
| `taken_from` | `NamedModule` | The module that the line takes the leaf from: the part of the path that the loader found as a module. It was had, so it has a whole name. Spelled as the line names it, without the `package.` that a text may have in front. |
| `takes_parameters` | `bool` | at the place it takes parameters of the block |
| `takes` | `Takes` | the pattern gives it other arguments than its explicit ones, which are so many | `arguments: u32` |
| `telescope` | `Telescope` | one telescope | none |
| `that-name` | `ThatName` | the name that is meant | none |
| `the-axiom-module-has-it` | `TheAxiomModuleHasIt` | the built-in axiom module has it, and is not open | `add: crate::message::Import` |
| `the-core-texts-abstraction` | `TheCoreTextsAbstraction` | it begins with `⟨`, as an abstraction over dimensions does in antt's core text format `next`: another dimension's name, for the example. | `dimension: NamedItem`; `next: NamedItem` |
| `the-library-has-a-child` | `TheLibraryHasAChild` | the library has a child module of that name, which no `mod` line of the text declares: the host gives it | none |
| `the-member` | `TheMember` | the member itself | none |
| `the-part-begins-a-statement` | `ThePartBeginsAStatement` | After `Finding::PartExpectedToContinue` in a statement of a `do` block: the next statement begins with that part. | none |
| `the-part-hides-a-name` | `ThePartHidesAName` | After `Finding::OperandMissingBeforeAPart`, `Finding::OperandMissingAtTheEnd` or `Finding::BracesBeginAnOperand`: a name of the part's spelling is in scope. `name`: that name, as a text writes it; with its whole name where it is one item's. | `name: NamedItem` |
| `this-name` | `ThisName` | the name as written | none |
| `through` | `Option<NamedItem>` | the definition in whose body `item` stands, where the refused text does not name `item` itself: other modules can unfold that definition, so they see its body too. (Another function of the refused definition's own `mutual` block is none.) |
| `to_bring` | `Option<ToBring>` | what the leaf is to bring, where its form says so: that of `use a.b` brings a module; one in a list, and an item of a line that came with a host's term, an item. `None`: whatever the table has under the name |
| `twice` | `Twice` | an argument stands in it again, and matching does not force that: written out, it matches this | `matched: ShownTerm` |
| `type` | `Type` | a constructor's type | none |
| `under` | `NamedItem` | the name that it is to get here |
| `under` | `NamedItem` | the name that they would share |
| `underscores-for-holes` | `UnderscoresForHoles` | it looks like an operator's name or a section with `_` for each hole, or like a part of such a name in scope | `meant: NamedItem` |
| `unfold` | `Unfold` | `unfold … in` | none |
| `unfoldable` | `bool` | the line is marked `unfoldable` |
| `unfoldable` | `Unfoldable` | `unfoldable` | none |
| `unfoldable` | `Unfoldable` | `unfoldable` | none |
| `unfoldable` | `Unfoldable` | `unfoldable` | none |
| `unfolded-in-its-own-declaration` | `UnfoldedInItsOwnDeclaration` | it stands after `unfold`, and is being declared there | none |
| `unfolding` | `Unfolding` | an `unfolding` line | none |
| `unfolding` | `Unfolding` | the block's `unfolding` line | none |
| `use-what-the-left-writes` | `UseWhatTheLeftWrites` | it is an explicit argument, or one whose label the left writes | none |
| `use` | `Use` | a `use` line | none |
| `wants-a-line` | `WantsALine` | in a text that a front end hands over: a line has to name the module `add`: the line. Where `last_name_is_taken`, it brings the module in as `X`, which stands for a name that is free there. `last_name`: the last name of `path`, under which the line would bring the module in. `last_name_is_taken`: that name means something else where the term stands. `first_name_is_the_last`: the first name of `path` is also its last, as in `a.a`: once the line brings that name in, the path as it stands no longer reads. | `path: NamedItem`; `item: NamedItem`; `add: Box<crate::message::Import>`; `last_name: NamedItem`; `last_name_is_taken: bool`; `first_name_is_the_last: bool` |
| `was` | `NamedItem` | the one that an earlier line brought, spelled behind a name under which the file can write its module |
| `where-it-is-declared` | `WhereItIsDeclared` | this file declares the name: in the block that declares it | none |
| `why` | `Unbound` |  |
| `why` | `WhyTheyClash` |  |
| `write` | `PastWhatHidesIt` |  |
| `write` | `Write` | The leaf is written: this line brings the module. `item`: the line for an item of the same name inside a child module; it is not checked that there is one. | `write: Box<crate::message::Import>`; `item: Option<Box<crate::message::Import>>` |
| `written-so-elsewhere` | `WrittenSoElsewhere` | it is a spelling from another language, or `arith`: antt's way of it is told (`crate::habits::way`) `written`: as the text has it; of a byte string, `b"a"`. | `written: NamedItem` |
| `written` | `Written` | it is a `use` line that stands in a text, or a leaf of a `use` tree that a host gives with a term (`session::entry::GuestUse`) | none |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
