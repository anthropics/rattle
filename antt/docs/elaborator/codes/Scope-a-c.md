# The findings of the kind `Scope`, codes from `a` to `c`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/scope.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `already-a-name-of-this-module` | `AlreadyANameOfThisModule` | `name` is a row of this module's table already, and a module has one thing under one name (but for constructors that share one). The error's place is where the name is wanted a second time. (An item that a leaf brings under the name of a child has a code of its own: `import-under-the-name-of-a-child`.) `name`: spelled as a text writes it. | `name: NamedItem`; `made_by: MadeARow`; `wanted_for: WantedFor` |
| `ambiguous-in-a-module` | `AmbiguousInAModule` | A dotted name leads into `module`, which has several declarations of that name, not all of them constructors. | `written: NamedItem`; `module: Box<NamedModule>`; `declarations: usize` |
| `ambiguous-operator` | `AmbiguousOperator` | Several operators are complete with the parts that were read, and what follows fits each. The error's place is their first part. | `candidates: Vec<NamedItem>` |
| `application-of-an-operator-as-an-argument` | `ApplicationAsAnArgument` | After a whole expression stands the first part of a prefix or a closed operator that cannot be an argument as it stands. `operators`: every operator in scope that has the part, in name order. | `part: NamePart`; `operators: Vec<NamedItem>` |
| `argument-in-braces-begins-an-operand` | `BracesBeginAnOperand` | `{x = e}` or `{ℓ}` begins an operand. | none |
| `argument-place-of-an-operator-is-empty` | `ArgumentPlaceOfAnOperatorIsEmpty` | An argument place inside operators that are begun is empty. The error's place is what stands there, or the end of the expression. `operators`: the operators that are begun and may still be meant, in the order in which they are tried. `ended_by`: those of their parts that would end the place, each once. `before`: A part that stands there, begins no operand and wants one before it. `None`: a part that ends the place stands there, or the expression ends. `only_part_read`: Nothing but the operators' first part is read, their names begin with it, and no part that ends the place stands there: that part, which may have been meant as a variable. | `operators: Vec<NamedItem>`; `ended_by: Vec<NamePart>`; `before: Option<NamePart>`; `only_part_read: Option<NamePart>` |
| `arguments-of-a-module-are-no-list` | `ArgumentsOfAModuleAreNoList` | What a `use` line gives to a module is read as an operator's application. | none |
| `asked-of-a-part-that-lacks-names` | `AskedOfAPartThatLacksNames` | The check of a module asked another module for a name or for its levels, or went through its table, or looked for a module under a library. Of that module or library this check has at most what a lower step of the build carried, and that lacks names which the asker could see. So antt cannot tell whether the name is there. The error's place is the start of the text of the module that asked. | `module: Box<NamedModule>` |
| `asked-to-read-from-no-place-in-the-body` | `AskedToReadFromNoPlaceInTheBody` | A plug-in that says where a use of its syntax ends asked antt to read antt text from a byte that is no place in the body (`LexScope::antt`). This is what the plug-in is handed: the error that the text's author sees is `plug-in-says-wrongly-where-a-use-ends`. | `from: usize` |
| `atomic-expression-expected` | `AtomicExpressionExpected` | An argument of a tactic's call, a `ruleset`'s list or the last argument of `coe` is no atom. | none |
| `axiom-in-a-mutual-block` | `AxiomInAMutualBlock` | An axiom stands in a `mutual` block. | none |
| `axiom-with-clauses` | `AxiomWithClauses` | An axiom's signature is followed by clauses. | `axiom: NamedItem` |
| `blank-level-for-a-module` | `BlankLevelForAModule` | A blank stands among the levels that a `use` line gives to a module. | none |
| `block-is-applied-inside-itself` | `BlockIsAppliedInsideItself` | A `use` line gives arguments to a named block in which it stands. | `module: NamedModule` |
