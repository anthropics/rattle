# The findings of the kind `Scope`, codes from `d` to `l`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/scope.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `declaration-hides-a-library` | `DeclarationHidesALibrary` | A dotted name of a term or of a pattern is the whole path of a module that a `use` line names, and then more; but its first name is a record or a data type of the file's own here, which hides the library of that name, so that the path is not read as one. The error's place is the name. | `what: Box<HidesALibrary>` |
| `declared-already-in-this-block` | `DeclaredAlreadyInThisBlock` | A block declares a name that it has already: it has declared it, an `open` has brought it, or, of a `mod _` block, the enclosing block has it. (TO COME: what has the name.) | `name: NamedItem` |
| `declared-already-in-this-group` | `DeclaredAlreadyInThisGroup` | A group of declarations that are defined together declares a name twice. | `name: NamedItem` |
| `declared-but-not-defined` | `DeclaredButNotDefined` | A signature has no clause after it, and is not marked `axiom`. `in_a_where_block`: it is a `where`-bound function, which cannot be an axiom. | `name: NamedItem`; `in_a_where_block: bool` |
| `declared-twice-in-a-mutual-block` | `DeclaredTwiceInAMutualBlock` | Two constructors of a `mutual` block's data types have one name. | `constructor: NamedItem` |
| `definition-is-no-pattern` | `DefinitionIsNoPattern` | A definition heads a pattern, and its call computes to no pattern over its arguments, or the pattern gives it other arguments. | `definition: NamedItem`; `why: Box<NoPattern>` |
| `entry-of-instances-is-given-arguments` | `EntryOfInstancesIsGivenArguments` | An entry of `instances` in a module or block with parameters comes from a `use` line that applies its module. | none |
| `entry-of-instances-is-no-instance` | `EntryOfInstancesIsNoInstance` | An entry of `instances` is no bare name of a definition that is marked `instance`, nor of such a set. | none |
| `expression-on-the-left-binds-looser` | `LeftBindsLooser` | What stands left of an infix or a postfix operator is an application of an operator that binds looser than this one takes on its left. The error's place is this operator's first part, or the whole section of it. `level_on_the_left`: the level of the loosest operator at the top of what stands on the left. `fixity`: this operator's fixity; a postfix operator counts as left-associative. | `level_on_the_left: u32`; `fixity: Fixity` |
| `field-named-like-a-parameter-of-its-record` | `FieldNamedLikeAParameterOfItsRecord` | A field of a record is named like a parameter of the record. | `name: NamedItem` |
| `field-stands-twice-in-a-pattern` | `FieldStandsTwiceInAPattern` | A record's pattern names a field twice. | `field: NamedItem` |
| `field-stands-twice-in-a-record-type` | `FieldStandsTwiceInARecordType` | A record type names a field twice. | `field: NamedItem` |
| `first-name-part-shared-but-not-a-fixity` | `FirstPartSharedButNotAFixity` | Two infix or postfix operators begin with the same part after their first argument, and do not have one fixity. The error's place is the part. `first`: the first of those that share the part, in the order in which they are tried. `other`: the first of the others whose fixity is another. | `first: Box<OperatorInScope>`; `other: Box<OperatorInScope>` |
| `first-name-part-shared-but-not-a-level` | `FirstPartSharedButNotALevel` | Two prefix operators begin with the same part, and do not have one level. The error's place is the part. | `first: Box<NamedItem>`; `first_level: u32`; `other: Box<NamedItem>`; `other_level: u32` |
| `fixity-of-a-module-block-declared-outside` | `FixityOfAModuleBlockDeclaredOutside` | A name that has a fixity in a `mod _` block has one in the enclosing block already. | `name: NamedItem` |
| `fixity-of-a-parameter-of-an-enclosing-block` | `FixityOfAParameterOfAnEnclosingBlock` | A fixity line names a parameter of an enclosing `mod _` block, whose fixity is declared in the block that binds it. | `parameter: NamedItem` |
| `fixity-of-a-shared-constructor` | `FixityOfASharedConstructor` | A fixity line gives a constructor of the file another fixity than the constructor of that name that a `use` line brings. `brought`: the fixity that the `use` line brings. | `name: NamedItem`; `brought: Fixity` |
| `fixity-of-no-field-of-the-record` | `FixityOfNoFieldOfTheRecord` | A fixity line in a record's body names what is no field of the record, and is listed by none of its `open` lines. | `name: NamedItem` |
| `fixity-of-no-operator` | `FixityOfNoOperator` | A fixity line names what is no operator's name. | `name: NamedItem` |
| `fixity-of-what-is-not-declared-here` | `FixityOfWhatIsNotDeclaredHere` | A fixity line names what its block does not declare. | `name: NamedItem` |
| `fixity-of-what-the-block-does-not-declare` | `FixityOfWhatTheBlockDoesNotDeclare` | A fixity in a `mod _` block names something that the block does not declare. | `name: NamedItem` |
| `fixity-twice-in-a-block` | `FixityTwiceInABlock` | A block has two fixity lines for one name. `first_at`: where the first of the two lines names it. | `name: NamedItem`; `first_at: crate::span::Span` |
| `glob-among-declarations` | `GlobAmongDeclarations` | A glob stands below the header. | none |
| `glob-with-an-alias` | `GlobWithAnAlias` | In a `use` line that a front end has antt read for it, a glob is given another name by `as`. The error's place is that name. | none |
| `goes-on-behind-a-do-block` | `GoesOnBehindADoBlock` | A term goes on behind a `do` block with a name that is not the next part of an operator begun before the block. | none |
