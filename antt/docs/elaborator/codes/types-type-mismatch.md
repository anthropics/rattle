






















# The types of fields that `crates/antt-elab/src/matter/type_mismatch.rs` declares
## `Bound`
## `FieldElsewhere`
## `FieldNamedBy`
## `Fields`
## `FilledByABinder`
## `NoDimension`
## `Unleveled`
*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*
A place of a constructor that a binder of the expected type fills.
How many fields a constructor has.
How to read them: `README.md`.
It holds `Vec<NamedItem>`, and the report writes it as that.
The binders that were peeled off the expected type for a constructor's missing fields, by their names, the outermost first. Said as " (`x`, `y`)" after their number; not at all if none of them has a name.
What names a field of a record.
What stands where a dimension is read.
What takes no level arguments.
Where the nearest records are that do have a field which one record lacks. Either list is empty where antt found none.
| `another-form` | `AnotherForm` | any other form | none |
| `connection` | `Connection` | `i ∧ j` or `i ∨ j` | none |
| `constructor` | `Constructor` | a constructor: they are its data type's | none |
| `fields` | `usize` | all of them |
| `further_in` | `Vec<NamedItem>` | the projections that lead from the term to such a record |
| `further_out` | `Vec<NamedItem>` | the last projections of the term, without which it is of such a record |
| `hole` | `Hole` | a hole | none |
| `implicit_left_out` | `usize` | the implicit ones among them that the text leaves out, up to where the refusal was made |
| `next-argument` | `NextArgument` | a path constructor's next argument | none |
| `next-missing-field` | `NextMissingField` | a point constructor's next missing field | none |
| `no-argument` | `NoArgument` | the same, among the arguments of an application at an extension type `nth`: which of the extension type's dimensions, counted from 1. `arity`: the extension type's dimensions. | `nth: usize`; `arity: usize` |
| `no-operand` | `NoOperand` | no explicit argument: `{x = …}` or level arguments, among a section's operands at an extension type | none |
| `no-variable-here` | `NoVariableHere` | a name that is no variable of the context here | none |
| `number` | `Number` | the numeral `0` or `1`, which only another front end makes | `digit: Quoted` |
| `open-place` | `OpenPlace` | the place that a section leaves open | none |
| `open` | `Open` | the list of an `open` | none |
| `pattern-of-a-record` | `PatternOfARecord` | a record's pattern | none |
| `projection` | `Projection` | a projection, `.f` or `.3` | none |
| `variable-of-an-open-type` | `VariableOfAnOpenType` | a variable whose type is not determined yet; whatever that becomes, it lies in a universe | `waits_on: Box<Open>` |
| `variable-of-another-type` | `VariableOfAnotherType` | a variable of another type | `actual: ShownTerm`; `reason: Reason` |
| `variable` | `Variable` | a variable | none |
| `where-bound-function` | `WhereBoundFunction` | a `where`-bound function: it is at the enclosing declaration's own levels | none |
| Field | Type | What it is |
| Field | Type | What it is |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
| Form | Variant | What it says | Fields |
|---|---|---|
|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
|---|---|---|---|
