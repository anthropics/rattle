
























































































                                    .name(&module.0)
                                    .name(last)
                                    .name(last)
                                    .name(name)
                                    .words(".")
                                    .words(".")
                                    .words("`");
                                    .words("`");
                                " or the block (a constructor cannot be spelled like a block)"
                                " or the child module (only a definition or an axiom may be spelled like a child)"
                                ", or bring the other in `as` another name"
                                ", so a constructor cannot share it; bring it by a line without `pub`, "
                                "An argument place is written `◌`: a `_` in a name marks nothing",
                                ticked(to, before);
                                ticked(to, name);
                                to.words(" names nothing else in this file");
                                to.words(", which is brought in as ");
                                to.words(": add `").import(add).words("`, if ");
                                to.words(": write `")
                                to.words(": write `")
                            "`e` with statements after it stands for `e >> …`"
                            "a `mod` line declares a child module of that name"
                            "a `use` line brings a module under it"
                            "a nested action `(← e)` stands for `e >>= λ x. …` before its statement"
                            "the library has a child module of that name"
                            );
                            .advice()
                            .import(add)
                            .import(add)
                            .import(item)
                            .import(write)
                            .import(write)
                            .list(ended_by, " / ", ticked_part);
                            .list(ended_by, " / ", ticked_part);
                            .list(operators, " / ", ticked)
                            .name(&module.0)
                            .name(&through.0)
                            .name(&what.rest)
                            .name(&what.rest)
                            .name(before)
                            .name(last)
                            .name(name)
                            .name(name)
                            .name(name)
                            .name(name)
                            .name(name)
                            .name(name)
                            .name(name)
                            .name(part)
                            .name(rest)
                            .notion(Notion::IMPORT_LINE)
                            .notion(Notion::IMPORT_LINE)
                            .words(" ")
                            .words(" as …`");
                            .words(" is given as one that brings a module (`LeafForm::Module`). To bring the item, give it as `LeafForm::Item`");
                            .words(" of this file names the module `")
                            .words(" one before ")
                            .words(" one before ")
                            .words(").")
                            .words(", which ")
                            .words(". ")
                            .words(".")
                            .words("` cannot have it too; rename one of the two");
                            .words("` has a module of that name: add `")
                            .words("` is in scope");
                            .words("` is in scope");
                            .words("` is in scope");
                            .words("`");
                            .words("`");
                            .words("`");
                            .words("`");
                            .words("`");
                            .words("`");
                            .words("`");
                            .words("`)");
                            .words("`)");
                            .words("`, or bring it under another name, `from Prim.Cof use ")
                            .words("`, with a name `X` that is free here, and write `X.")
                            .words("write `Prim.Cof.")
                            .words(want)
                            .words(want)
                            _ => ", and a module has one thing under one name; ",
                            crate::habits::way_of_an_opener(before.spelled()).unwrap_or_default(),
                            MadeARow::AModLineDeclaresAChild => {
                            MadeARow::ANamedBlock => {
                            MadeARow::APubUseLinePassesOnAConstructor => {
                            MadeARow::AUseLineBringsIt
                            MadeARow::TheLibraryHasAChild => " or the child module",
                            ThroughTheModule::AddALine { add } => {
                            ThroughTheModule::BroughtInAs { name } => {
                            ThroughTheModule::ByItsWholePath => {
                            to.name(module);
                            to.name(name);
                            to.words(
                            to.words("` is another name");
                            to.words("A `◌` marks an argument place, so `");
                            | MadeARow::APubUseLinePassesOnAConstructor
                            | MadeARow::AUseLineBringsAModuleUnderIt => {
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                        ", and once antt has filled in its blanks and tactics' calls, it names "
                        ", write a term that does without it, or take `abbrev` or `unfoldable` off "
                        "`, say) or apply it prefix",
                        "`, say) or apply it prefix",
                        "`, say) or apply it prefix",
                        "`, say, among the block's declarations) or apply it prefix",
                        "`; rename it, or bring the module in under another name (`use … as …`)",
                        "`unfolding K = …` cannot stand in a `mutual` block; put it before or after"
                        "a `mod` block cannot stand in a `mutual` block; put the `mutual` block inside it"
                        "a `ruleset` or `instances` cannot stand in a `mutual` block; put it after"
                        "a `use` line cannot stand in a `mutual` block; put it before"
                        "an `open` cannot stand in a `mutual` block; put it before or after"
                        "an `open` or `use` line brought it without one: declare one among the declarations of that line's block (`infixl 20 ",
                        "declare one among the record's fields (`infixl 20 ",
                        "declare one in its `mod _` block (`infixl 20 ",
                        "declare one where it is declared (`infixl 20 ",
                        "inside a `where` block of a function of its `mutual` block"
                        "records are not recursive and cannot stand in a `mutual` block"
                        "the variable handed over under the key "
                        );
                        .import(add)
                        .import(write)
                        .list(also, "`, `", |to, module| {
                        .name(&glob.glob)
                        .name(&module.0)
                        .name(constructor)
                        .name(item)
                        .name(name)
                        .name(name)
                        .name(name)
                        .name(name)
                        .name(name)
                        .name(name)
                        .name(name)
                        .name(operator)
                        .number((*argument).into()),
                        .number((*arguments).into())
                        .number(*given as u64),
                        .term(at)
                        .term(at)
                        .term(matched)
                        .term(matched)
                        .words(" : …`)");
                        .words(" here: a pattern for each explicit argument but its blocks' parameters, with no `(x → h)` inside a tuple"),
                        .words(" level(s), and this line gives ")
                        .words(" on ");
                        .words(" that they cannot write: mark ");
                        .words(" use *`, and is for a module below the file's own");
                        .words(": `")
                        .words(": `")
                        .words(": no `")
                        .words(": this module brings `")
                        .words("; or take `abbrev` off ");
                        .words("` brings ");
                        .words("` in and does not declare it, and a module's own path names only what it has declared: write `")
                        .words("` in it belongs to the operator in scope, write `"),
                        .words("` is a part of an operator such as `")
                        .words("` is being declared here, and a module's own path names only what it has declared already: write `")
                        .words("` is declared above this line in this module, and a module's own path names only what it has declared so far: move the declaration up, or check the spelling"),
                        .words("` or the path as it stands");
                        .words("`");
                        .words("`)");
                        .words("`, and a pattern cannot match a literal: write a number's constructors where the pattern stands, or compare in the function's body"),
                        .words("`, and write `X.")
                        .words("`, which is no call of it: it fixes a part that the type leaves open. Write the constructors"),
                        .words("`. Behind a module's own path, write the operator's whole name, and its arguments after it"),
                        .words("`. If that waits for a definition, name it on this declaration's `unfolding` line; a `data` or `record` declaration or an `open` line has none, so write the constructors there"),
                        .words("`. Take one more argument"),
                        .words("`; ");
                        .words("`; if a nearer name hides it, give that one another name"),
                        .words("`; if a nearer name hides it, write the path of the module that declares it"),
                        .words("rename this declaration")
                        .words(if one { "a name" } else { "names" })
                        .words(if one { "it" } else { "them" })
                        .words(if one { "that does" } else { "those do" })
                        .words(match made_by {
                        after.say(to);
                        after.say(to);
                        false => "them, or of anything they use",
                        if_a_variable_was_meant(to, first);
                        MadeARow::AModLineDeclaresAChild => {
                        MadeARow::ANamedBlock => "a `mod … where` block has it",
                        MadeARow::APubUseLinePassesOnAConstructor => "a `pub` line passes it on",
                        MadeARow::AUseLineBringsAModuleUnderIt => {
                        MadeARow::AUseLineBringsIt => "a `use` line brings it",
                        MadeARow::TheLibraryHasAChild => {
                        match write {
                        None
                        None
                        None => " ",
                        not_brought.add_it(to);
                        of.say(to);
                        of.say(to);
                        of.say(to);
                        return in_it.word(to);
                        return;
                        SharesTheTelescope::FieldOfARecord => "this record's field",
                        SharesTheTelescope::ParameterOfADataDeclaration => "this data declaration's parameter",
                        SharesTheTelescope::ParameterOfAnInnerBlock => "this inner block's parameter",
                        SharesTheTelescope::ParameterOfARecord => "this record's parameter",
                        Some(_) => ". ",
                        ticked(to, &table.0);
                        ticked(to, head);
                        ticked(to, head);
                        ticked(to, head);
                        ticked(to, head);
                        ticked(to, item);
                        ticked(to, member);
                        ticked(to, member);
                        ticked(to, member);
                        ticked(to, member);
                        ticked(to, name);
                        ticked(to, name);
                        ticked(to, name);
                        ticked(to, part);
                        ticked(to.words(": before a dot "), field);
                        ticked_part(to, first);
                        ticked_part(to, part);
                        to.advice().clause(&**path);
                        to.list(operators, " / ", ticked)
                        to.name(field).words(").").name(rest).words("`");
                        to.name(function);
                        to.name(function);
                        to.name(owner);
                        to.name(owner);
                        to.name_part(name_part);
                        to.name_part(name_part);
                        to.words(" (a binder's dot is followed by a space: `")
                        to.words(" and computes everywhere, so it needs no `");
                        to.words(" ends an operator, and to project from its application, put that in parentheses: `(… ")
                        to.words(" from the line");
                        to.words(" has a constructor ");
                        to.words(" has no constructor ");
                        to.words(" has no field ");
                        to.words(" has no item of that name");
                        to.words(" has no member ");
                        to.words(" has no such member");
                        to.words(" hides it (a variable, a `where`-bound function or a name that an `open` line brings): give that one another name, and write ");
                        to.words(" is a constructor of ");
                        to.words(" is a function of the `mutual` block that this line belongs to, and a block cannot unfold its own functions: remove ");
                        to.words(" is a name for a definition that antt derives for a data type, and such a definition computes everywhere, so it needs no `");
                        to.words(" is generated for ");
                        to.words(" is not a constructor");
                        to.words(" is not a constructor, nor declared `pattern abbrev`");
                        to.words(" is out of place in a cofibration, which is written `φ ∧ ψ`, `φ ∨ ψ` or `∀ i. φ`");
                        to.words(" is the definition that this line belongs to: a definition cannot unfold itself");
                        to.words(" is the first name part of ")
                        to.words(" is the library or module of that name; for the field, write `(");
                        to.words(" means something else here, so it does not build a cofibration")
                        to.words(" names nothing: ");
                        to.words(", and a constructor has no body to unfold");
                        to.words(", but here another ");
                        to.words(", but this module does not pass it on under that name. ");
                        to.words(", so the child module `")
                        to.words(", so this block cannot have it too. Rename one of the two; to add to another file's block `a.B`, drop that line and gather its names here, `pub from a.B use x`");
                        to.words(". Such a line ends in a name of a module, a record's field or a data type's constructor");
                        to.words(": write ");
                        to.words("; ").words(
                        to.words("; ");
                        to.words("; a ")
                        to.words("; bring the module in under another name (`")
                        to.words("; or, for an item of that name in the module, `")
                        to.words("; the module `")
                        to.words("; to project from a hole or a blank, give it a type first: `let x : A = ? in x.f`");
                        to.words("` is a name part of `");
                        to.words("` is a name part of `");
                        to.words("` is an item and no module: this ")
                        to.words("` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `")
                        to.words("` is not in scope ");
                        to.words("` is not in scope in its own ");
                        to.words("`");
                        to.words("`");
                        to.words("`");
                        to.words("`");
                        to.words("`");
                        to.words("`");
                        to.words("`, which is not in scope ");
                        to.words("`, which is not in scope in its own ");
                        to.words("add `")
                        to.words("before ");
                        to.words("data type ");
                        to.words("has one, but no line brings it in)");
                        to.words("here");
                        to.words("It comes to a tuple, which heads no case: match it in a clause, or inside a constructor's pattern")
                        to.words("it is a name for a definition that antt derives wherever it is written, if the type has one, so no module holds it. ");
                        to.words("it is imported without one, and a fixity can only be declared in the module that declares the name (it travels with the export): declare it there, or apply it prefix here");
                        to.words("It must be an `abbrev` outside any `mutual` block")
                        to.words("no constructor `")
                        to.words("no constructor `")
                        to.words("no constructor `")
                        to.words("no item has that path");
                        to.words("only a declared name, a `mod _` parameter or a record field can be given one, and this name is bound by another binder (a λ, a Π or `×`, a pattern, a `let`, a case, a `data` or `record` parameter); apply it prefix");
                        to.words("record ");
                        to.words("write `")
                        to.words(match made_by {
                        true => "it, or of anything it uses",
                        WantsAnOperator::Binding => "`b ← e` stands for `e >>= λ b. …`",
                        WantsAnOperator::NestedAction => {
                        WantsAnOperator::Sequence => {
                        WhichHasTheHole::ThatName => {
                        WhichHasTheHole::ThisName => {
                        WordOfABody::Abbrev => "abbrev",
                        WordOfABody::Unfoldable => "unfoldable",
                        WordOfABody::Unfolding => "unfolding",
                        write_it_there(to);
                        write_it_there(to);
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        })
                        })
                        });
                    " are private and stand"
                    " cannot hold a bare `→`: put the arrow and its two sides in parentheses)",
                    " does not mark it `unfoldable`. Give it a line of its own, without the mark",
                    " has its own. To gather from both, give this file a line `mod F (x : A) where` and write the arguments in place of each `..`, as in `pub from a.b x use f`",
                    " has no `pub` item to take these arguments: mark one so, or remove this line",
                    " is a declaration of this file here, and hides the library of that name, so `",
                    " is a name part of an operator in scope and cannot be bound here; rename it",
                    " is a variable in scope here, and it is also a name part of the operator ",
                    " is imported syntax, which stands for a term: it cannot stand in a pattern",
                    " is in scope where this block stands: define one or bring one in by a `use` line",
                    " is lent behind a name, and wants two names or more (a bug in the front end)",
                    " is not a usable name: in an operator name holes `◌` and name parts alternate",
                    " is not: whoever names the set from outside could not write its list. Mark ",
                    " is opened twice by this `open`; give one of them another name with `as`",
                    " is private and stands"
                    " is the name of what is being declared here; open the field `as` another name",
                    ") begins an operand here that a tighter operator takes; parenthesize it",
                    ") begins an operand here that a tighter operator takes; parenthesize the ",
                    ", and a declaration sees only what stands above it or in its `mutual` block",
                    ", and only the expected data type tells apart constructors that share a name",
                    ": its checked file, which a lower step of the build wrote, cannot be used: ",
                    ": remove `unfoldable` from this line, or mark it `unfoldable` in module ",
                    "` is being declared here, and `unfold` opens only what is declared above",
                    "` is not in scope as a term: it is a block here, which hides the outer one; ",
                    "` is not in scope in its own fields: records are not recursive (use `data`)",
                    "`'s signature binds it, but a signature's names do not reach the clauses; ",
                    "ap_c",
                    "diag",
                    "discrete_by_fields",
                    "no_confusion",
                    "NoConfusion",
                    "set_by_fields",
                    "this import line can give a module only numbers, as levels, as in `from a.b {0, 1} use c`",
                    "this section needs an operand on its left; parenthesize it together with one",
                    (Assoc::Non, Assoc::Non) => "non-associative operators of one level side by side; parenthesize",
                    (false, _) => " `pub`",
                    (false, false) => "the body of ",
                    (false, false) => {
                    (false, true) => ", write a term that does without it, or take `pub` off ",
                    (false, true) => "what unfolds with ",
                    (true, _) => ", do without the `unfold … in`, or take `pub` off ",
                    (true, _) => "the type of ",
                    (true, false) => " `unfoldable pub`",
                    (true, true) => " `pub` and its block `unfoldable mutual`",
                    )),
                    )),
                    )),
                    )),
                    );
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice();
                    .import(add)
                    .import(add)
                    .import(add)
                    .import(add)
                    .import(write)
                    .list(before, ", ", ticked)
                    .list(begun, " / ", ticked)
                    .list(candidates, " or ", ticked);
                    .list(expected, " or ", ticked_part)
                    .list(functions, ", ", ticked)
                    .list(operators, " / ", ticked)
                    .list(operators, " / ", ticked)
                    .list(private, ", ", ticked)
                    .list(private, ", ", ticked)
                    .name(&leaf.name)
                    .name(&leaf.path);
                    .name(&leaf.taken_from.0)
                    .name(&module.0)
                    .name(&module.0)
                    .name(alias)
                    .name(alias)
                    .name(binder)
                    .name(bound);
                    .name(bound);
                    .name(constructor)
                    .name(definition)
                    .name(field)
                    .name(function)
                    .name(function)
                    .name(item)
                    .name(labels)
                    .name(last_name)
                    .name(meant)
                    .name(module)
                    .name(name)
                    .name(name)
                    .name(name)
                    .name(name)
                    .name(name)
                    .name(named)
                    .name(operator)
                    .name(own)
                    .name(part)
                    .name(plugin)
                    .name(plugin)
                    .name(plugin)
                    .name(variable)
                    .name(word)
                    .name(written)
                    .name_part(part)
                    .not_yet(why);
                    .not_yet(why);
                    .notion(Notion::IMPORT_LINE)
                    .notion(Notion::IMPORT_LINE)
                    .notion(Notion::IMPORT_LINE)
                    .notion(Notion::IMPORT_LINE);
                    .number(*declarations as u64)
                    .number(*from as u64)
                    .number(*line)
                    .number(*position as u64)
                    .number(places.len() as u64)
                    .number(u64::from(*end))
                    .number(u64::from(*start))
                    .quoted(name)
                    .what_it_found(refusal)
                    .words(
                    .words(" ")
                    .words(" ");
                    .words(" : …`)");
                    .words(" `unfoldable` there, and also each `pub` line that passes ")
                    .words(" and cannot stand here; if a variable of that name is meant, rename it or write `(")
                    .words(" are not a range of the text that starts and ends between characters, and antt was asked to read a term there");
                    .words(" are not defined through each other, and the block only needs splitting in order: declare ")
                    .words(" are private to the record's module and the modules below it; use what that module offers for making one, or mark the fields `pub` there");
                    .words(" before ");
                    .words(" begun here");
                    .words(" brings in: add `")
                    .words(" can bring in: ");
                    .words(" cannot be unfolded here: take ")
                    .words(" declarations)");
                    .words(" declared, mark ")
                    .words(" here, which must be parenthesized to be an argument");
                    .words(" is given as one that brings an item (`LeafForm::Item`). To bring the module, give it as `LeafForm::Module`");
                    .words(" mutual`) and not on a member: move it there");
                    .words(" of record ");
                    .words(" of the same `mutual` block, and no signature, right-hand side or `where` block of ")
                    .words(" of this file names, has it, but no line brings it in)");
                    .words(" on (outside its own module and the modules below it, a definition can be unfolded only if it is so marked). An axiom has no body and takes no such mark: nothing can unfold it, so take it out. An `abbrev` that has its own `unfolding` line unfolds wherever all that its line names does: if you can name those definitions, name them here in its place. ")
                    .words(" out of this `");
                    .words(" private and ");
                    .words(" that they cannot write: mark ");
                    .words(" times on this left-hand side")
                    .words(" to continue ")
                    .words(" under another name, then read the goal again");
                    .words(" use …`)");
                    .words(" would share one telescope with it (the enclosing block's parameters come first in every telescope declared inside it): rename one of them");
                    .words(" … ");
                    .words(")");
                    .words(")");
                    .words(")");
                    .words("), not in this text");
                    .words(").")
                    .words(")`");
                    .words(")`)");
                    .words(", and a declaration sees only what stands above it");
                    .words(", and no ");
                    .words(", mentions ");
                    .words(", which is no place in the body");
                    .words(". See that step's output, or hand this check the library");
                    .words(".")
                    .words(".")
                    .words("..")
                    .words(".…`");
                    .words(".…`)");
                    .words(": there is one only after a field that a later field's type mentions and that has two or more fields after it");
                    .words("; or, if you can change where ")
                    .words("` and use the new name; or rename this one");
                    .words("` cannot be the name of a level parameter, escaped or not: it is a sign of level expressions (`ℓ + 1`, `ℓ ⊔ ℓ'`, `h ≥ ℓ`); choose another");
                    .words("` hides the module name `")
                    .words("` is bound ")
                    .words("` is built in: if you mean that one, take it off this line");
                    .words("` is not in scope");
                    .words("` is the built-in axiom module, which — unlike `Prim` — is not open: add `")
                    .words("` is the built-in module `")
                    .words("` names the hypothesis of a field of a nested pattern: a hypothesis can be named only on a field of the case's own constructor")
                    .words("` or `pub mod ")
                    .words("` stands on the block (`")
                    .words("` to write `Axiom.…`, or `from ")
                    .words("` wants `mod ")
                    .words("` with groups, and does not implement `Plugin::fill`: a bug in the plug-in (")
                    .words("`");
                    .words("`");
                    .words("`");
                    .words("`");
                    .words("`");
                    .words("`'s, not `Prim`'s: `")
                    .words("`)");
                    .words("`)");
                    .words("`)");
                    .words("`, and write `")
                    .words("`, say)");
                    .words("`, the built-in axiom module, is brought in here as `")
                    .words("`, the name behind its `as`");
                    .words("`. For a name in that module, if it is `pub`, bring the name in by a ")
                    .words("`: write `")
                    .words("`?");
                    .words("declare a fixity in that line's `where` block (`infixl 20 ")
                    .words("did you mean `")
                    .words("for that meaning put the call in parentheses; for the option, give the other another name");
                    .words("give each occurrence a name of its own, or write `_` where the value is decided by the others");
                    .words("if no import is missing, ")
                    .words("leave them out, and end the pattern with `..`");
                    .words("match the inner value by an `elim` of its own, or write the function by clauses");
                    .words("write the field's pattern alone, and call the function on it in the body");
                    .words("}`");
                    .words(axiom)
                    .words(axiom)
                    .words(axiom)
                    .words(axiom)
                    .words(crate::habits::way(written.spelled()).unwrap_or_default());
                    .words(crate::habits::way_of_a_name(name.spelled()).unwrap_or_default());
                    .words(crate::plugin::WHAT_NAMES_SYNTAX);
                    .words(crate::report::BY_ANOTHER_NAME);
                    .words(if one { "a name" } else { "names" })
                    .words(it)
                    .words(it)
                    .words(it)
                    .words(it)
                    .words(it_is)
                    .words(match it_is {
                    .words(match made_by {
                    .words(match one {
                    .words(match wanted_by {
                    .words(match word {
                    .words(s)
                    .words(s)
                    .words(word)
                    .words(word)
                    0 => to.words(" has no level parameters, so it takes no levels: remove them, as in `from a.b use x`"),
                    1 => "wants",
                    1 => ("it", "it is"),
                    _ => "operators of one precedence level whose associativity does not let them stand side by side (left with right, either with non; a prefix operator's operand admits only right-associative operators of its level); parenthesize",
                    _ => "want",
                    _ => ("them", "they are"),
                    _ => (to.words(" takes ").number(*takes as u64))
                    _ if *a_bundle => ", or take `pub` off ",
                    before,
                    BindsTogether::Bind => "one `←`",
                    BindsTogether::Lambda => "one λ",
                    BindsTogether::LeftHandSide => "one left-hand side",
                    BindsTogether::Pattern => "one pattern",
                    BindsTogether::Record => "one record",
                    BindsTogether::SigmaBinder => "one Σ binder",
                    BindsTogether::Telescope => "one telescope",
                    Could::AmongTheFields => Some((
                    Could::InItsModuleBlock => Some((
                    Could::InTheBlockOfTheOpenLine => Some((
                    Could::InTheModuleThatDeclaresIt => {
                    Could::Nowhere => {
                    Could::WhereItIsDeclared => Some((
                    dotted(to);
                    end: *end,
                    false => " is a constructor here, and ",
                    false => " is already a variable bound in an enclosing clause",
                    false => " is not a definition: `",
                    false => ", which is private",
                    false => "s",
                    false => (to.words("`").name(part))
                    false => _ = to.words(if one { "it" } else { "them" }),
                    false => it_is_private_to(to, private_to),
                    false => to.words(". For the name write `(").name(name).words(")`"),
                    false => {
                    false => {
                    false => {
                    false => {
                    further,
                    FurtherOfADottedName::AFieldOfAStar { field, rest } => {
                    FurtherOfADottedName::AHoleOrABlank => {
                    FurtherOfADottedName::AModuleOfANamedModule { through, add } => {
                    FurtherOfADottedName::AnOpenerOfAnotherLanguage => {
                    FurtherOfADottedName::EndsAnOperator { part, rest } => {
                    FurtherOfADottedName::LastNameOfAModule { module, write } => {
                    FurtherOfADottedName::MayBeAWholePath { path } => {
                    FurtherOfADottedName::PerhapsABindersDot => {
                    hint.word(to);
                    hint.word(to);
                    HowAHostGaveAVariable::HandedOverUnderTheKey => {
                    HowAHostGaveAVariable::LentAs => "the variable lent as ",
                    if let Some(item) = item {
                    if_a_variable_was_meant(to, first);
                    last,
                    let to = to.words(" — its constructors are ");
                    MarkOfABody::Abbrev => "abbrev",
                    MarkOfABody::Unfoldable => "unfoldable",
                    MarksThatShow::Abbrev => "`abbrev`",
                    MarksThatShow::Both => "`unfoldable` and `abbrev`",
                    MarksThatShow::Bundle => "`pub`",
                    MarksThatShow::Unfoldable => "`unfoldable`",
                    match marks {
                    name,
                    NoConstructor::ABlockHasOne { in_it } => {
                    NoConstructor::ADefinitionHasTheName => {
                    NoConstructor::AModuleHasOne { not_brought } => {
                    NoConstructor::NoneInScope => {
                    NoConstructor::SomethingElseHasTheName => {
                    NoItem::ConstructorNotPassedOn => {
                    NoItem::Derived => {
                    NoItem::NoConstructor => {
                    NoItem::NoField => {
                    NoItem::NoMember => {
                    None => {
                    None => {
                    None => {
                    None => {
                    None => {
                    None => {
                    NoPattern::CannotBeHeld => to.words("Here antt cannot tell that what they match is a call of it. Match in the clauses of a function, or write the constructors"),
                    NoPattern::Leaves { argument } => (to.words("It does not hold argument "))
                    NoPattern::MatchesMore { matched } => (to.words("Here those match `"))
                    NoPattern::NoAbbrevByItself => {
                    NoPattern::NoConstructorForACase => {
                    NoPattern::OfAnotherType { .. } => to,
                    NoPattern::Stops { at } => (to.words("It computes no further than `"))
                    NoPattern::StopsAtALiteral { at } => (to.words("It holds the literal `"))
                    NoPattern::Takes { arguments } => (to.words("It takes "))
                    NoPattern::Twice { matched } => (to.words("Here nothing does: the pattern would match `"))
                    NotDeclaredSoFar::BeingDeclared => to
                    NotDeclaredSoFar::BroughtIn => to
                    NotDeclaredSoFar::NothingAbove => to
                    NotDeclaredSoFar::PartOf { operator } => to
                    NotInAMutualBlock::Bundle => {
                    NotInAMutualBlock::Module => {
                    NotInAMutualBlock::Mutual => "`mutual` blocks do not nest",
                    NotInAMutualBlock::Open => {
                    NotInAMutualBlock::Record => {
                    NotInAMutualBlock::Ruleset => {
                    NotInAMutualBlock::Use => {
                    OnlyBindsNames::HypothesisPattern => "a hypothesis pattern `(x → h)`",
                    OnlyBindsNames::LeftOfABind => "the left side of `←`",
                    OnlyBindsNames::PatternOfALambdaOrALet => "the pattern of a λ or a `let`",
                    OwnPart::Header => "header",
                    OwnPart::List => "list",
                    OwnPart::Signature => "signature",
                    OwnPart::Type => "type",
                    PastWhatHidesIt::AddALine { add } => {
                    PastWhatHidesIt::ByTheNameOfTheModule { name } => {
                    return;
                    return;
                    return;
                    shown.itself(to);
                    shown.itself(to);
                    shown.whose(to);
                    Some(first) => {
                    Some(name_part) => {
                    Some(name_part) => {
                    Some(part) => {
                    Some(table) => {
                    Some(write) => {
                    start: *start,
                    super::clauses::labels(to, constructors, Some(member))
                    ticked(to, &glob.begin);
                    ticked(to, &glob.first);
                    ticked(to, &module.0);
                    ticked(to, before);
                    ticked(to, head);
                    ticked(to, last_name);
                    ticked(to, through);
                    to.advice().words("write a case for each constructor, and take a tuple apart first: `let (a, b) = e in elim b [ … ]`");
                    to.name(block).words(").").name(field).words("`");
                    to.name(function);
                    to.name(function);
                    to.name(group);
                    to.name(option).words("`");
                    to.name_in_a_list(name);
                    to.term(matched).words("`");
                    to.words(" (a bug in the front end)");
                    to.words(" (also `")
                    to.words(" (by way of the body of ");
                    to.words(" `unfolding` line");
                    to.words(" has the type `").term(its);
                    to.words(" If so, add `").import(add).words("`");
                    to.words(" in and write ");
                    to.words(" in module ");
                    to.words(" is a module, and a name in a list is an item: a module is brought by a line of its own. Write `")
                    to.words(" is in scope");
                    to.words(" means something else here, so choose a name that is free here, say `X`: add `")
                    to.words(" or the path as it stands");
                    to.words(" unfolds only where ")
                    to.words(" where it is used");
                    to.words(", and ");
                    to.words(", but the path of a `use` line begins with no name that only a glob brings, since the modules that a file needs are read off its header alone: begin the path ");
                    to.words(", name ")
                    to.words(", name it on an `unfolding` line");
                    to.words(", or rename the child module");
                    to.words(", which is `pub`, so other modules would meet ")
                    to.words(", which is `pub`. What is `pub` may mention nothing private, even in a private block: mark ");
                    to.words(", which unfolds for them)");
                    to.words(". For the field of the value write `(");
                    to.words(". Here `*` is a name like any other. A glob is written `from ")
                    to.words(". Run that step again with this build of antt");
                    to.words(". Run the lower steps again");
                    to.words(". The glob of `")
                    to.words(": a `where`-bound function is lifted out of the clause as a definition of its own over the clause's variables, so it cannot use `");
                    to.words(": a definition follows its signature (a name that is to have a type and no definition is an axiom, `axiom ")
                    to.words(": no module, record or data type ");
                    to.words("; ");
                    to.words("; `").name(name).words("` is not a constructor in scope here, so it would only bind a variable. Check the constructor's spelling and that its data type is in scope. If the scrutinee's type is a record with no fields, such as Prim's `Unit` (whose `tt` is a definition, not a constructor), there is nothing to match: drop the `elim` and write the body directly");
                    to.words("; a constructor that it hides is written `T.c`");
                    to.words("` (module `");
                    to.words("` in the clause's own right-hand side and pass it to the `where`-bound function as an argument. Pass a function (`λ k. …` round the call) if the `where`-bound function varies an argument of the call, or needs the call in some of its clauses only");
                    to.words("` that is there (module `");
                    to.words("` to a list of names from `");
                    to.words("`").name(head).words(".").name(member).words("`");
                    to.words("`").name(name).words("`");
                    to.words("`, and what is matched here has the type `");
                    to.words("`, or add `");
                    to.words("`, with the module's arguments in place of `…` (module `");
                    to.words("`. Make the call of `");
                    to.words("Bring ");
                    to.words("define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or ");
                    to.words("for the constructor write `")
                    to.words("the front end's list of instances would hide the implicit binders that this text begins with (a bug in the front end)");
                    to.words("this text calls a tactic, so it is read under the front end's list of instances, which would hide the implicit binders that it begins with: make them explicit");
                    to.words("this text leaves out `").braced(x).words("`, and the front end's list of instances cannot be used here, since it would hide the implicit binders that the text begins with: write `").braced_given(x).words("`");
                    to.words("write `").name(path).words("` for that, or ");
                    to.words(before).name(operator).words(behind);
                    to.words(if i == 0 { ", only `" } else { ", `" });
                    to.words(match add {
                    ToMarkPublic::ItsDataType => "its data type",
                    ToMarkPublic::TheMember => "the member",
                    true => " is a `pattern abbrev` here, and ",
                    true => " is a local variable here, not a definition: `",
                    true => " is already a parameter of an enclosing module",
                    true => "",
                    true => ", and an `unfold … in` in it opens ",
                    true => ", which is not `unfoldable pub`",
                    true => _ = listed(to, opened),
                    true => _ = to.words(KEPT_BY_A_BLOCK),
                    true => to.words(". The name cannot be used here"),
                    true => to.words("signs in it are the operators in scope, write `"),
                    true => {
                    true => {
                    true => {
                    use_end: *use_end,
                    use_start: *use_start,
                    wanted_next(to, false, behind);
                    WantedFor::ADeclaration => {
                    WantedFor::AModLine => {
                    WantedFor::AModuleBrought { write } => {
                    WantedFor::ANamedBlock => {
                    WhoseWhere::ItsOwn => "inside its own `where` block",
                    WhoseWhere::OfAFunctionOfItsMutualBlock => {
                    WrittenLikeAMember::AConstructor => {
                    WrittenLikeAMember::ADerivedName => {
                    WrittenLikeAMember::Generated => {
                    WrittenLikeAMember::NoMember => {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    })
                    })
                    })
                    })
                    });
                    },
                ", ",
                &[
                (to.advice()).words("write it on an `unfolding` line or after `unfold`");
                )
                )
                )
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                );
                ..
                ..
                .name(&what.module.0)
                .name(member)
                .name(member)
                .name(name)
                .name(name)
                .name(of)
                .name(tactic)
                .name_in_a_list(name)
                .not_yet(why);
                .words(" 7`.)");
                .words(" `pub` where it is declared or brought in, or take `pub` off the set");
                .words(" is `pub` in an `")
                .words(" only binds names: this would bind a variable called ");
                .words(" t use ")
                .words("; a `where`-bound function needs a fresh name");
                .words("` `mutual` block"),
                .words("` and no derived definition `")
                .words("` gives them)");
                .words("` has no constructor `")
                .words("` is not read as a module's whole path; ");
                .words("` wants a numeral after it: `")
                .words("`");
                .words("`, `")
                .words(marks)
                .words(match place {
                .words(match to_mark {
                // (a name on the line of an `abbrev` shuts it for its users, so the way that keeps it open comes first)
                // (what stands before the example of a fixity line, and behind it)
                ],
                a_block,
                a_block: true,
                a_bundle,
                a_variable,
                add,
                add,
                add,
                add,
                after,
                after,
                after.say(to);
                after.say(to);
                after.say(to);
                after.say(to);
                after.say(to);
                also,
                applied_prefix(to, &other.operator);
                applied_prefix(to, operator);
                at_the_end: _,
                before,
                before,
                begun,
                behind(to, *name)
                behind,
                block,
                bound,
                bound,
                bound,
                bound,
                brought.word(to);
                by_a_form,
                constructor,
                constructor,
                constructor,
                constructor,
                constructor,
                could_be_declared,
                data,
                declarations,
                declared(to, is);
                declared(to, was);
                declared,
                declared,
                definition,
                dotted(to);
                each_of(to, private);
                each_of(to, private);
                end,
                end,
                ended_by,
                expected,
                false => {
                first,
                first_level: _,
                first_name_is_the_last,
                fixity: _,
                for (i, option) in options.iter().enumerate() {
                function,
                function,
                function,
                function,
                function,
                function,
                functions,
                given,
                given,
                glob,
                group(to, bound, written);
                group(to, bound, written);
                group,
                hidden,
                hint,
                hint,
                if !also.is_empty() {
                if !first_name_is_the_last {
                if !given {
                if !in_a_pattern {
                if !in_a_where_block {
                if !matches!(further, FurtherOfADottedName::AFieldOfAStar { .. }) {
                if *in_a_private_block {
                if *last_name_is_taken {
                if *may_go_on_the_line {
                if *may_go_on_the_line {
                if *may_go_on_the_line || *may_be_abbreviations {
                if *of_a_module_that_is_built {
                if *run_it_again {
                if *run_them_again {
                if add.path.ends_with("…)") {
                if an_abbreviation {
                if an_abbreviation {
                if let NoConstructor::ADefinitionHasTheName = **why {
                if let NoPattern::OfAnotherType { its, matched } = &**why {
                if let Some((before, behind)) = around_the_line {
                if let Some(add) = add {
                if let Some(constructor) = constructor {
                if let Some(field) = project {
                if let Some(first) = only_part_read {
                if let Some(glob) = by_a_glob {
                if let Some(hint) = hint {
                if let Some(hint) = hint {
                if let Some(marks) = marks {
                if let Some(module) = glob {
                if let Some(module) = of_module {
                if let Some(name) = name {
                if let Some(path) = path {
                if let Some(through) = through {
                if let ToBringTheModule::Write { write, item } = instead {
                in_a_block,
                in_a_pattern,
                in_a_private_block,
                in_a_where_block,
                in_it.word(to);
                in_signatures,
                in_signatures,
                in_the_signature,
                instead,
                it_is,
                item,
                labels,
                last_name,
                last_name_is_taken,
                leaf,
                leaf,
                leaf: _,
                leaf: _,
                leaf: _,
                least_level: _,
                least_level: _,
                let (it, it_is) = match definitions.len() {
                let an_abbreviation = matches!(shown.marks, MarksThatShow::Abbrev);
                let around_the_line = match could_be_declared {
                let dotted = |to: &mut Wording| {
                let head = &leaf.name;
                let module = &leaf.stood_in.0;
                let NothingBeforeTheDot {
                let one = functions.len() == 1;
                let one = listed(to, opened);
                let one = listed(to, private);
                let one = listed(to, private);
                let s = match one {
                let want = match operators.len() {
                let word = match mark {
                let write_it_there = |to: &mut Wording| {
                level,
                level,
                level_on_the_left: _,
                library,
                line,
                local,
                local,
                made_by,
                mark(to, *may_be_abbreviations);
                mark(to, *may_be_abbreviations);
                marks,
                match &**why {
                match &**why {
                match &what.write {
                match a_block {
                match an_abbreviation {
                match before {
                match further {
                match hidden {
                match hidden {
                match it_is {
                match name_part {
                match name_part {
                match one_of_several {
                match only_part_read {
                match several {
                match table {
                match takes {
                match the_name_is_refused_here {
                match wanted_for {
                match why {
                match why {
                match write {
                may_be_abbreviations,
                may_be_abbreviations,
                may_go_on_the_line,
                may_go_on_the_line,
                member,
                member,
                module,
                module,
                module,
                module,
                module,
                module,
                module,
                module,
                module,
                module: _,
                name,
                name,
                name,
                name,
                name,
                name,
                name,
                name,
                name: meant,
                name_part,
                name_part,
                name_part,
                name_part,
                None => {
                None if *calls => {
                not_brought,
                not_brought.add_it(to);
                of,
                of,
                of_a_bundle,
                of_a_module,
                of_a_module_that_is_built,
                of_is,
                of_module,
                one_of_several,
                only_part_read,
                only_part_read,
                operator,
                operator,
                operator,
                operator,
                operator,
                operator,
                operators,
                other,
                other_level: _,
                own,
                owner,
                part,
                part,
                path,
                path,
                pattern_abbrev,
                place,
                position,
                private,
                private,
                private_to,
                project,
                refusal,
                refused,
                remedy,
                remedy.word(to);
                remedy.word(to);
                return;
                return;
                run_it_again,
                run_them_again,
                set,
                several,
                shown,
                shown.is_shown(to);
                shown.is_shown(to);
                shown.itself(to);
                shown.whose(to);
                Some(x) => {
                stands_in(to, opened, true);
                stands_in(to, private, false);
                stands_in(to, private, false);
                start,
                start,
                stood_in,
                table,
                taken_by: _,
                takes,
                the_name_is_refused_here,
                through,
                ticked(to, &first.0);
                ticked(to, &first.operator);
                ticked(to, &holds.0);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.name);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &leaf.stood_in.0);
                ticked(to, &line.module.0);
                ticked(to, &line.under);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &module.0);
                ticked(to, &other.operator);
                ticked(to, &path.0);
                ticked(to, &self.is);
                ticked(to, &self.name);
                ticked(to, &self.was);
                ticked(to, &stood_in.0);
                ticked(to, &what.first);
                ticked(to, &what.name);
                ticked(to, already_as);
                ticked(to, axiom);
                ticked(to, axiom);
                ticked(to, bundle);
                ticked(to, constructor);
                ticked(to, constructor);
                ticked(to, constructor);
                ticked(to, constructor);
                ticked(to, constructor);
                ticked(to, constructor);
                ticked(to, data);
                ticked(to, data);
                ticked(to, data);
                ticked(to, data_type);
                ticked(to, data_type);
                ticked(to, declared);
                ticked(to, declared);
                ticked(to, declared);
                ticked(to, definition);
                ticked(to, definition);
                ticked(to, definition);
                ticked(to, definition);
                ticked(to, field);
                ticked(to, field);
                ticked(to, field);
                ticked(to, field);
                ticked(to, field);
                ticked(to, first);
                ticked(to, first);
                ticked(to, function);
                ticked(to, function);
                ticked(to, function);
                ticked(to, given);
                ticked(to, given);
                ticked(to, hidden);
                ticked(to, hidden);
                ticked(to, item);
                ticked(to, item);
                ticked(to, item);
                ticked(to, item);
                ticked(to, library);
                ticked(to, local);
                ticked(to, local);
                ticked(to, local);
                ticked(to, member);
                ticked(to, module);
                ticked(to, module);
                ticked(to, module);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, of);
                ticked(to, of);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, operator);
                ticked(to, option);
                ticked(to, option);
                ticked(to, option);
                ticked(to, other);
                ticked(to, owner);
                ticked(to, parameter);
                ticked(to, path);
                ticked(to, path);
                ticked(to, path);
                ticked(to, record);
                ticked(to, record);
                ticked(to, record);
                ticked(to, record);
                ticked(to, set);
                ticked(to, set);
                ticked(to, syntax);
                ticked(to, tactic);
                ticked(to, tactic);
                ticked(to, tactic);
                ticked(to, under);
                ticked(to, under);
                ticked(to, under);
                ticked(to, under);
                ticked(to, variable);
                ticked(to, variable);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to, written);
                ticked(to.words(" begins at the block "), block);
                ticked(to.words("the block "), &module.0);
                ticked_part(to, name_part);
                ticked_part(to, part);
                ticked_part(to, part);
                ticked_part(to, part);
                to.advice().words("mark ");
                to.advice().words("write the term");
                to.advice_that_may_not_bear()
                to.advice_that_may_not_bear()
                to.advice_that_may_not_bear();
                to.advice_that_may_not_bear();
                to.advice_that_may_not_bear();
                to.clause(&**why);
                to.clause(&WhyNoName::OutsideTheUseInHand {
                to.import(add).words("` at the top of the file");
                to.import(add).words("` at the top of the file");
                to.import(add);
                to.list(&["below'", "ap'_c"], ", ", |to, name| behind(to, *name));
                to.list(definitions, ", ", ticked)
                to.list(names, ", ", |to, name| {
                to.list(write, " or ", ticked);
                to.list(write, " or ", ticked);
                to.name(&module.0).words(".x`, which takes them all");
                to.name(alias);
                to.name(alias);
                to.name(bound).words(" = ").name(written).words("}`");
                to.name(bound).words(" = ").name(written);
                to.name(bound);
                to.name(bound);
                to.name(dimension);
                to.name(dimension);
                to.name(dimension);
                to.name(dimension);
                to.name(from);
                to.name(function);
                to.name(function);
                to.name(meant).words("`");
                to.name(module);
                to.name(module);
                to.name(module);
                to.name(name)
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(name);
                to.name(next);
                to.name(next);
                to.name(of_module);
                to.name(of_module);
                to.name(operator);
                to.name(part);
                to.name(record);
                to.name(tactic).words("` has no option of that name");
                to.name(write).words("` with no space");
                to.name(write);
                to.name(written);
                to.name_in_a_list(name);
                to.name_part(name_part);
                to.not_had(bars);
                to.not_yet(why);
                to.notion(Notion::IMPORT_LINE)
                to.notion(Notion::IMPORT_LINE);
                to.notion(Notion::IMPORT_LINE);
                to.number(*line).words(": move it below that block");
                to.number(*line);
                to.number(*line);
                to.number(*line);
                to.place(*nearer)
                to.refused_import(refused);
                to.refused_import(refused);
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(
                to.words(" ");
                to.words(" ");
                to.words(" (")
                to.words(" (").list(operators, " / ", ticked).words(
                to.words(" (");
                to.words(" (`")
                to.words(" (`")
                to.words(" (`")
                to.words(" (`");
                to.words(" (`Prim` is the built-in prelude, open in every file; a library cannot have a module of that name — a `src/Prim.antt` is refused)");
                to.words(" (a `Prim.Native.…` module belongs to a native extension, and antt found none by this path: bring it in by a line, as in `use Prim.Native.Nat`, and write its names as `Nat.…`)");
                to.words(" (a later part of an operator takes no module, so write `")
                to.words(" (a pattern is made of constructors, variables and `_`)");
                to.words(" (did you mean `").name(name).words("`?)");
                to.words(" (here ");
                to.words(" (level ").number(u64::from(*level)).words(
                to.words(" (level ").number(u64::from(*level)).words(
                to.words(" (names in it that begin alike: ");
                to.words(" (note: `[ a, b ]` stands for `a ∷ b ∷ []`)");
                to.words(" `unfolding` line");
                to.words(" already has a fixity in the enclosing block");
                to.words(" already has a fixity in this block");
                to.words(" already names module ");
                to.words(" already, and its plug-in gives it a tactic of that name: one name stands for one thing in a module (a bug in the plug-in: ")
                to.words(" also brings a `");
                to.words(" also brings a `");
                to.words(" and ");
                to.words(" and ");
                to.words(" and ");
                to.words(" and ");
                to.words(" and has another meaning here")
                to.words(" and match nothing. Give it another name");
                to.words(" and the modules below it may unfold it; this module may do so without the word, and cannot pass that right on)");
                to.words(" and the modules below it, so `pub use` cannot pass it on: it wants `pub` where ");
                to.words(" application");
                to.words(" are lent as ");
                to.words(" are private to the record's module and the modules below it")
                to.words(" as a term: it is a module. Write `").name(name);
                to.words(" as …` on that line in place of `");
                to.words(" begins an application of ")
                to.words(" begins syntax that is brought in here, so nothing else is called so here, escaped or not; rename it");
                to.words(" by a private name, which `pub use` cannot pass on: remove `pub`, or mark that name's line `pub`");
                to.words(" came from a lower step of the build with no usable checked file, and cannot be checked here without library ");
                to.words(" can be made here with `record { … }`: its field(s) ")
                to.words(" can bring the `");
                to.words(" cannot be named here");
                to.words(" cannot be unfolded from here, so `unfoldable` has nothing to pass on: module ");
                to.words(" cannot be unfolded here: use a lemma about it; or, if you can change where it is declared, mark it `unfoldable` there, or prove what you need of it there (outside its own module and the modules below it, a definition can be unfolded only if it is so marked)");
                to.words(" cannot name syntax: ")
                to.words(" comes through a module that has parameters and is not given them all here: apply it, as in `from a.b {0} t use x` or `use a.b {0} t as N`. A name that such a module only passes on cannot be had unapplied");
                to.words(" could not be loaded: ").not_yet(why);
                to.words(" declares it or brings it in");
                to.words(" does not mark it, so only ");
                to.words(" does not take, so it cannot pass it on: declare a definition here that stands for it, or remove `pub`");
                to.words(" exports no syntax ");
                to.words(" exports no syntax");
                to.words(" exports, not an ordinary name: bring it in as `syntax ")
                to.words(" exports, not syntax: bring it in without the word `syntax`");
                to.words(" for a name or for its levels, and this check has a part of it at most, so antt cannot tell the answer. Hand this check the library, or have a lower step pass on what is named");
                to.words(" has ");
                to.words(" has ");
                to.words(" has a field or constructor of that name, and the front end gives the name another meaning too; rename the field or constructor");
                to.words(" has a number past the end of the name table that came with the term. That happens when a table is used again after a call of `Entry::term` ended in a panic (a bug in the front end)");
                to.words(" has its arguments already on this path: write its whole path with all of them");
                to.words(" has no ");
                to.words(" has no `mod … where` line that binds terms, or that line was refused, so it cannot be given any; to bring in some of its names, write `from a.b use c, d`");
                to.words(" has no field ");
                to.words(" has no field tail helper at position ")
                to.words(" has no parameter that is not given here already, or its first line was refused: take the arguments away, `from a use x`, or mend that line");
                to.words(" has too, write `").import(write).words("`");
                to.words(" here; choose another name (`")
                to.words(" in front of its arguments");
                to.words(" in module ");
                to.words(" in module ");
                to.words(" in the signature of ");
                to.words(" is `pub` and its member ");
                to.words(" is `pub`");
                to.words(" is a cofibration, not an interval variable");
                to.words(" is a constructor, which has no members");
                to.words(" is a constructor, which has no members");
                to.words(" is a function this `where` block stands under; a `where`-bound function needs another name");
                to.words(" is a level parameter here, in scope already: nothing binds it again (a clause does not repeat its signature's level parameters on the left of `=`), and a term variable needs another name");
                to.words(" is a level parameter; levels appear only in `Type ℓ` and in level arguments `{ℓ}`");
                to.words(" is a member of the type ");
                to.words(" is a module here, since `use a.b` brings a module, and only a definition has a body to unfold. For the item ");
                to.words(" is a module").words(NOTHING_TO_PASS_ON);
                to.words(" is a module, and ");
                to.words(" is a module, or a record or data type in one, its whole path can stand in a term only if a `use` line of this file names the module");
                to.words(" is a module, which cannot stand here: name something in it, `")
                to.words(" is a name part of ")
                to.words(" is a parameter of an enclosing `mod _` block, and ")
                to.words(" is a parameter of the enclosing module and cannot be redeclared in it");
                to.words(" is a parameter of this record, and no field's label is spelled like one, with `as` or without: rename one of them");
                to.words(" is a set of instances, which a `use` line brings into scope: it is no entry of this list; name a `ruleset`, or the lemmas");
                to.words(" is a variable in scope here, which would hide the opened name everywhere below; open the field `as` another name");
                to.words(" is a variable that the front end's scope lends, which would hide the opened name (a bug in the front end)");
                to.words(" is already a member of the group being defined; a `where`-bound function needs a fresh name");
                to.words(" is already a name of this module (")
                to.words(" is already a name of this module (it has a child module of that name); bring this name in `as` another");
                to.words(" is already brought in and names something else; bring this one in `as` another name");
                to.words(" is already brought in as ");
                to.words(" is already declared in this block");
                to.words(" is already declared in this group");
                to.words(" is already in scope");
                to.words(" is ambiguous in module ");
                to.words(" is ambiguous: ");
                to.words(" is an `abbrev` with no `unfolding` line, so it unfolds everywhere already and `unfoldable` has nothing to allow: remove the word");
                to.words(" is an axiom, which has no body, so there is nothing for an `unfolding` line to unfold in: remove the line");
                to.words(" is an axiom: it has a type and no clauses. Remove the clauses, or remove `axiom` from its signature");
                to.words(" is an option of ");
                to.words(" is an ordinary name that module ");
                to.words(" is applied to arguments in a pattern, but ");
                to.words(" is both a definition and the way to a module below ");
                to.words(" is both a name and a part of the operator ");
                to.words(" is bound twice in ").words(match in_one {
                to.words(" is declared but not defined");
                to.words(" is declared in this module");
                to.words(" is declared twice in this `mutual` block (its constructors take distinct names)");
                to.words(" is declared twice in this data type");
                to.words(" is given its option ");
                to.words(" is lent with two fixities, or with one and with none, and a name has one fixity (a bug in the front end)");
                to.words(" is marked `pattern`: its call must compute to constructors and tuples that hold each explicit argument; one may stand a second time only where matching forces that place. ");
                to.words(" is marked `unfoldable`, and it unfolds everywhere already: it is not abstract and unfolds nothing itself. Take the mark away, or make it abstract");
                to.words(" is named twice after this `");
                to.words(" is no item that a ")
                to.words(" is no level parameter here. The braces hold numbers and the level parameters of this file's `mod … where` line or of a block around: add it there, as in `mod M {ℓ} where`. Write a term after the braces");
                to.words(" is no row of the session's table (a bug in the front end)");
                to.words(" is not a cofibration in scope");
                to.words(" is not a definition that can be named here: `");
                to.words(" is not a definition").words(NOTHING_TO_PASS_ON);
                to.words(" is not a definition: `unfolding` names definitions");
                to.words(" is not a level; an implicit argument is given by name, `{x = ")
                to.words(" is not an operator name: its argument places are written `◌`, as in `◌+◌`, and alternate with name parts");
                to.words(" is not in scope (an interval variable was expected)");
                to.words(" is not: mark the field `pub` too, or take the mark off");
                to.words(" is open here, so its parameters are given already; to give an item `x` other arguments, write its whole path, `");
                to.words(" is private to ");
                to.words(" is private to its block, so `pub use` cannot pass it on: it wants `pub` where the block declares it or brings it in");
                to.words(" is private to the record's module and the modules below it; to be named from here it wants `pub` in the record's declaration (`pub ")
                to.words(" is read as part of an operator; to use the name ");
                to.words(" is spelled like a member of the type ");
                to.words(" is syntax that module ");
                to.words(" is taken (by a variable, a declaration, a child or another line, here or further down): bring this one in `as` another name");
                to.words(" is the name of a block here: bring this one in `as` another name");
                to.words(" is too large: at most ").number(*most);
                to.words(" is used as an operator but no fixity for it is in scope; ");
                to.words(" is written as an operator here, a name from an `open` line that was refused or skipped, so its fixity is not known. Once that line is accepted, this is checked");
                to.words(" leads to no module that this file can name, or that module has errors");
                to.words(" may fill only its first or last argument place from the context; write a λ for this one");
                to.words(" may not be called here");
                to.words(" mentions the function")
                to.words(" must be parenthesized to be an argument");
                to.words(" names definitions to unfold, and is no term");
                to.words(" names no constructor here, so it would be a variable and catch every case that is left; but the type of a case that it catches has a constructor of that name")
                to.words(" of record ");
                to.words(" off ");
                to.words(" on ");
                to.words(" or the prelude also brings a `");
                to.words(" out: a bound takes no `_`, and no number above 16777216");
                to.words(" share their first name part but not a fixity; give them the same fixity, or apply one of them prefix (`");
                to.words(" share their first name part but not a level; give them one, or apply one prefix");
                to.words(" stands twice in this pattern");
                to.words(" stands twice in this record type");
                to.words(" takes its fixity from the record that its `open` line opens, and antt could not tell that record before it read the text below the line")
                to.words(" that can be named from here");
                to.words(" that is in scope, write `(")
                to.words(" that module ");
                to.words(" twice");
                to.words(" was read as a variable in this pattern, because the constructor `")
                to.words(" with ");
                to.words(" — so the data type and the function")
                to.words(" … = …`");
                to.words(" … = …`");
                to.words(")");
                to.words(", a parameter of an enclosing `mod _` block: a parameter's fixity is declared in the block that binds it, among that block's declarations (a block nested inside may use the operator, not declare its fixity)");
                to.words(", and ");
                to.words(", and a field is one name (a bug in the front end)");
                to.words(", and constructors that share a name share a fixity: take the name off this line, or rename the imported one with `as`");
                to.words(", and each block on the way inside ");
                to.words(", and its names hold from that line on");
                to.words(", and nothing could tell them apart (a bug in the front end)");
                to.words(", and one name has only one fixity");
                to.words(", and they are not both constructors (a bug in the front end)");
                to.words(", or opens it twice (a bug in the front end)");
                to.words(", or take ").words(match shown.marks {
                to.words(", outside this block (a `mutual` block holds data declarations only, or definitions only)");
                to.words(", so other modules would meet ")
                to.words(", so other modules would meet a stuck constant that they cannot write: ");
                to.words(", so the name can't mean the outer one here. Write that one's whole path, or rename one of the two");
                to.words(", which a ")
                to.words(", which comes before the name in the block: take the member from the module that declares the type, or give the block another name first, by a line with `as`");
                to.words(", which is further down, at line ").number(*line);
                to.words(", which is in scope here too. No variable can have such a name: rename it, or keep the operator out of this scope");
                to.words(", which is neither a field of this record nor listed by one of its `open` lines");
                to.words(", which is no name's canonical spelling: make the row with `Import::lent`, from a `Name` (a bug in the front end)");
                to.words(", which is not declared in this block");
                to.words(", which is not declared in this block");
                to.words(", which stands beside this block under its name and whose members come first: rename this, or the block");
                to.words(", which the front end's scope opens (a bug in the front end)");
                to.words(". `")
                to.words(". `");
                to.words(". A ").notion(Notion::IMPORT_LINE);
                to.words(". A ").notion(Notion::IMPORT_LINE);
                to.words(". A ").notion(Notion::IMPORT_LINE);
                to.words(". A file is a module only by a line of the module above it: if there is such a file, `")
                to.words(". Before a dot it means the module, which can't be reached that way. For the field of the definition, write `(")
                to.words(". t` and `λ ");
                to.words(". t`");
                to.words(". This file also has another `");
                to.words(". To mean the constructor `").name(name);
                to.words(".");
                to.words(".x` for an item `x` of it, or bring that item in by a ");
                to.words(": ")
                to.words(": ").not_had(bars);
                to.words(": ").not_yet(why).words(")");
                to.words(": ");
                to.words(": ");
                to.words(": ");
                to.words(": ");
                to.words(": `‹out of reach a.b.f›` is antt's mark for an item that it found no way to write; write `M.f` for a module `M` that passes it on, or declare the library `a` as a dependency of this library, or mark `pub` the `mod` line on the way to `a.b` that is not, or write `pub from a.b use f` in a module that this file can name (antt can miss a module that passes it on, if this file does not import that module)");
                to.words(": `‹private a.b.f›` is how antt prints an item that only the module `a.b` and the modules below it can name, and it cannot be pasted back; to name the item here, mark it `pub` where its module declares it.");
                to.words(": `⟨");
                to.words(": a path begins with a `mod` child of this module, with a module that a `use` line brings, or with the name of this file's library or of a library that it declares as a dependency, and goes down by `mod` lines");
                to.words(": add `")
                to.words(": an `open` or `use` line brings it further down, at line ");
                to.words(": it is a field's label, and the later fields call that field `")
                to.words(": it is not at hand, and the part of it from a lower step of the build cannot be used: ")
                to.words(": it was read as one name; if the ");
                to.words(": its syntax is ").list(has, ", ", ticked);
                to.words(": module ");
                to.words(": one name per module in a file");
                to.words(": remove it, and the `");
                to.words(": take it out, with its number");
                to.words(": the block declares it further down, at line ")
                to.words(": the file declares it further down, at line ");
                to.words(": this ")
                to.words(": this block declares its own further down, at line ");
                to.words(": this file's own `")
                to.words(": this module has a child module `");
                to.words(": too many segments after ");
                to.words("; ")
                to.words("; a `let` has no clauses under its type: write `let f : A → B = λ x. e in t`, or a function of a `where` block");
                to.words("; a comma ends the λ or `let` that binds it: put the tuple in parentheses under that binder, as in `λ x. (a, b)`");
                to.words("; for the operator write ");
                to.words("; or it is one that a pattern or a λ passes over: name it there");
                to.words("; or, if it goes on with an operator begun further left: the λ, `let` or `do` between them reaches as far right as it can, so parenthesize the λ, `let` or `do`");
                to.words("; that part stands below at the block's column, where a new statement begins: indent that line further");
                to.words("; where a constructor has such a name, the definition takes primes until its name is free, as in ");
                to.words("` also names a module here, which is not meant either: bring the module in `as` another name");
                to.words("` and use a lemma about ")
                to.words("` as `");
                to.words("` can't be used here because the program that handed this term to antt refuses it");
                to.words("` has but no ");
                to.words("` has it but is not open — add `");
                to.words("` has it but is not open — add `");
                to.words("` is not in scope: `");
                to.words("` is not in scope: add `");
                to.words("` is not in scope: it was read as one name; to write `");
                to.words("` is not in scope: the built-in module `");
                to.words("` is not in scope: the native extension's module `");
                to.words("` is not in scope; it is a name part of the operator `");
                to.words("` is not in scope; this file brings it in from `");
                to.words("` itself beside a `_`, put a space between them");
                to.words("` means something else there: ");
                to.words("` names definitions");
                to.words("` names definitions");
                to.words("` of module `");
                to.words("` that `").name(function);
                to.words("` that `");
                to.words("` that a nearer one hides: bind the one at ");
                to.words("` too if it names nothing else");
                to.words("` too: to mean it, bring the module in `as` another name and write it qualified by that");
                to.words("` under that name. Write `");
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("`").name(name).words(
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope");
                to.words("`").name(name).words("` is not in scope, and `");
                to.words("`").name(name).words("` is not in scope: ");
                to.words("`").name(name).words("` is not in scope: ");
                to.words("`").name(name).words("` is not in scope: ");
                to.words("`").name(name);
                to.words("`").name(name);
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`");
                to.words("`'s signature binds, but one that a pattern or a λ passes over; name it there, in place of its `_` or by its label, as in `{");
                to.words("`'s signature binds, shown so because `");
                to.words("`(x → h)` names the induction hypothesis of a recursive constructor field, and a part of a tuple or a record is not one — write a name there (and match it with `elim` on the right if needed)");
                to.words("`(← e)` is no term here: to turn an equation round, write `sym e`, from a path library (`←` does that only to an entry of a tactic's list, `rw (← e) t`); to run an action first, write it in a statement of a `do` block. (The name `←` is written `«←»`.)");
                to.words("`(← t)` is a nested action of a `do` statement, and `←` is also a name in scope here, which this text could be meant to apply: for the name write `(«←» t)`; for the action write `x ← t` as a statement of its own, or rename what is called `←`");
                to.words("`, or bring it in `as` another name");
                to.words("`, so no ");
                to.words("`, which is not meant here either, and its module is brought in under `");
                to.words("`, which is not meant here either: rename one of the two");
                to.words("`, which is not meant here either: to mean it, write ");
                to.words("`, which is not meant here either: to mean it, write `");
                to.words("`, which module `");
                to.words("`, write ");
                to.words("`..` stands only in a record's pattern: a value or a type gives every field, and `record r { f = v }` keeps the others of `r`");
                to.words("`..` works only in the header: write the module's arguments");
                to.words("`: write `");
                to.words("`; put a space on each side of it, `(x : A)`");
                to.words("`instances` lists the bare names of definitions that are marked `instance`, and of other such sets, and this entry is none of those");
                to.words("a `mutual` block holds data declarations only (one kernel signature) or definitions only (mutually recursive functions), not both; this block's data declarations mention none of its functions, so move them out, into a block of their own ahead of this one");
                to.words("a `mutual` block unfolds as a whole, so `")
                to.words("a `mutual` block unfolds as a whole, so it has one `unfolding` line, which comes first inside the block, above its first signature: move this line there, and if the block has several, make them one");
                to.words("a `use` line brings a constructor ");
                to.words("a `use` line gives this entry arguments, which a set in a module or block with parameters cannot pass on; declare an instance at those arguments and list that, or declare the set where there is no parameter");
                to.words("a `use` line takes no `_` for a level: write a number, or a level parameter of this file's `mod … where` line");
                to.words("a `where` block holds fixity declarations, `open` lines, signatures and clauses");
                to.words("a `where`-bound function takes its level parameters from the enclosing definition; it declares none");
                to.words("a case's left side must be a constructor applied to patterns, or, after the first case, a name or `_`");
                to.words("a clause of a function cannot name an induction hypothesis: `(r → h)` is for a case of an `elim` expression")
                to.words("a clause's left side is the function applied to patterns");
                to.words("a constructor application was expected here");
                to.words("a constructor was expected at the head of this pattern");
                to.words("a definition has one `unfolding` line: put these names on the first, as in `unfolding a b`");
                to.words("a definition needs its signature first (`g : A` on the line before its clauses)");
                to.words("a dependent pair type `(x : A) × …` extends to the end of the expression it stands in, but something follows its body here; parenthesize the Σ type");
                to.words("a glob brings each name under its own spelling, so it takes no `as`");
                to.words("a glob works only in the header: list the names, `from a.b use x`");
                to.words("a hypothesis pattern `(x → h)` stands directly under a constructor, not as a function's argument");
                to.words("a hypothesis pattern is `(x → h)` with two names");
                to.words("a line further left has ended the `do` block above, and only the next part of an operator that began before the block, such as `else`, goes on behind it: for a new statement, start the line at its block's column; to go on with the term, put the block in parentheses");
                to.words("a module is passed on by the header alone: move this line there. In a block, write an inner `pub mod b where` with the line `pub from a.b use x`, if `a.b` has no arguments");
                to.words("a named block cannot be used in a plug-in's library yet");
                to.words("a nested action `(← t)` runs just before the statement of the `do` block that it stands in, so nothing around it may bind or assume anything. Write `x ← t` as a statement, or a `do` block here. Only these may lie between it and the statement: an application, brackets, a tuple, an implicit argument, a record's value, an arrow `A → B`, and an `elim` whose scrutinee the action stands in. Here something else does: a binder, a case, a face, a probe's `{! !}`, another keyword's argument or a tactic's call. (The name `←` is written `«←»`.)");
                to.words("a numeral cannot stand in a pattern: for a number write its constructors, or bind a name and test it in the body; for a dimension bind a name");
                to.words("a part of a tuple's or a record's pattern is a pattern: a name, `_`, a constructor applied to patterns, a tuple or a record's pattern");
                to.words("a quoted text cannot stand in a pattern: bind a name and test it in the body, a character by `compare (code c) b'a'` (`Prim.Native.Nat`; `code` of `Prim.Native.Char`), a text by `compare s \"a\"` (`Prim.Native.String`)");
                to.words("a record's pattern with no `..` names every field, and the field(s) ")
                to.words("a restriction `[ φ ↦ u ]` follows the type it restricts");
                to.words("a section cannot be a pattern");
                to.words("a section of ");
                to.words("a tactic's list stands in parentheses: write `(a, b)`, not `[ a, b ]`");
                to.words("a tuple pattern or a record's pattern holds names, `_` and nested patterns of those two kinds");
                to.words("a variable already bound cannot be matched against; patterns bind fresh names (use `_` or a new name)");
                to.words("a Σ binder `(x : A) ×` cannot follow an operand; it begins a type");
                to.words("a Σ type `(x : A) × …` in an operand position that binds tighter; parenthesize it");
                to.words("ambiguous operator: ")
                to.words("an `unfold … in` opens ");
                to.words("an `unfolding` line stands directly under the signature of a definition, above its first clause; for several definitions, put one line first in a `mod _ where` block around them");
                to.words("an argument here is one name or stands in parentheses: put them round the whole argument");
                to.words("an argument in braces or in `⦃ ⦄` follows the function it is given to");
                to.words("an axiom stands by itself, and is no member of a `mutual` block: move it above the block");
                to.words("an implicit pattern is `{x}` or `{x = p}`");
                to.words("an instance argument is given by its binder's name: write `⦃x = e⦄`");
                to.words("an operand is missing ");
                to.words("an operand is missing at the end");
                to.words("an operand is missing before ");
                to.words("an operand is missing before `×`");
                to.words("an operator stands among the arguments of this module: put each argument in parentheses");
                to.words("an operator's argument places are written `◌`, as in `");
                to.words("antt cannot tell what a path or a tactic's call in this module means, since it leads into a module that cannot be used here (module ");
                to.words("antt could not tell what this line brings before it read the fields below: write `f.x` for a field behind the opened `f`");
                to.words("antt was asked to read a term into a group that a builder of another entry made, where the ids that it writes would be read as that entry's (a bug in the front end)");
                to.words("asked antt to read from byte ")
                to.words("bind it on the left of the clause, `")
                to.words("bind it on the left of the clause, at its place among the arguments, `")
                to.words("both are constructors of ");
                to.words("bytes ")
                to.words("constructor ");
                to.words("expected ")
                to.words("expected a pattern");
                to.words("for a variable take another name, or `_` (at an implicit place, after its name: `{x = …}`)");
                to.words("has it, but no line brings it in)");
                to.words("if ");
                to.words("if it belongs to the operator in scope, write `");
                to.words("if it is from a goal, it is not the `")
                to.words("if it is from a goal, it may be an outer `")
                to.words("if it is from a goal, it may be the `");
                to.words("in a `do` block ")
                to.words("in a `mod _` inside a named block a set is declared only where no parameters stand: move it out of the `mod _`, into the block");
                to.words("in a named block a `pub` set is declared only where no parameters stand: take `pub` off if the block alone uses it; else bring its members by name where they are wanted, `from X t use f` (a `ruleset` may also move further out, and list `X.f`); or make the block a file, whose sets are applied with it");
                to.words("level arguments cannot appear in a pattern");
                to.words("level parameter ");
                to.words("module ");
                to.words("module ");
                to.words("module ");
                to.words("module ");
                to.words("module ");
                to.words("module ");
                to.words("module ");
                to.words("name ");
                to.words("no module is found by the path ");
                to.words("no operator matches here");
                to.words("no print could be read with this comment in it: ")
                to.words("no value of record ");
                to.words("not checked: ");
                to.words("only constructors and fresh variables may appear in a pattern");
                to.words("other modules see ");
                to.words("record ");
                to.words("rename the block");
                to.words("the `:` was read as a part of `").name(written);
                to.words("the block ");
                to.words("the block");
                to.words("the bundle ");
                to.words("the data declaration ");
                to.words("the expression on the left binds looser than this operator takes; parenthesize it");
                to.words("the field ");
                to.words("the field ");
                to.words("the field ");
                to.words("the front end's scope both opens and lends ");
                to.words("the front end's scope lends a global under the string ");
                to.words("the front end's scope opens ");
                to.words("the front end's scope opens a value that no `open` submitted to this entry has shown to be of that record: submit the `open` first, as a group (`Group::open_record`), with a bare definition as its value (a bug in the front end)");
                to.words("the global lent as ");
                to.words("the module has a name ");
                to.words("the names of a `use` line among declarations end with its block, so it takes no `pub` or `unfoldable`: remove the word, or, unless it names a block of this file, move the line into the header");
                to.words("the number after ");
                to.words("the plug-in put another group in the place of the one that antt lent it, and then asked antt to read a term: a bug in the plug-in (")
                to.words("the plug-in says that it fills module `")
                to.words("the tactic ");
                to.words("these arguments reach no name: the path names no module, or the line goes on to a child module, a glob or syntax. Give them to the path of the module that has the names, as in `from a.b {ℓ} use x`");
                to.words("this `mod _` block has parameters, but it holds no definition, axiom or type to take them; add one, or remove the parameters");
                to.words("this `mutual` block holds only data types, which have no body to unfold: remove `")
                to.words("this `mutual` block is an `abbrev` with no `unfolding` line, so it unfolds everywhere already and `unfoldable` has nothing to allow: remove the word");
                to.words("this `mutual` block is marked `unfoldable`, and it unfolds everywhere already: it is not abstract and unfolds nothing itself. Take the mark away, or make it abstract");
                to.words("this `open` is marked `pub`, and the field ");
                to.words("this block has parameters that ");
                to.words("this cannot continue the expression");
                to.words("this file takes the parameters of ");
                to.words("this fixity names ");
                to.words("this fixity names ");
                to.words("this fixity names ");
                to.words("this fixity names ");
                to.words("this is not a pattern: `(← t)` is a nested action of a `do` statement (a constructor or a variable called `←` is written `«←»` first in a bracket)");
                to.words("this is not a pattern: a pattern is a constructor applied to patterns, a name, `_`, `(x → h)`, a tuple pattern or a record's pattern");
                to.words("this level is larger than a written level may be");
                to.words("this line begins at a block that stands further down, at line ");
                to.words("this module asked ");
                to.words("this module's own path cannot stand in a term: ");
                to.words("this name is being declared here, so it cannot name a variable of the pattern: choose another name");
                to.words("this name means the child module itself: apply the child under another name, with `as`");
                to.words("this name was given terms or level parameters, so a `pub` line below the header cannot pass it on. Declare a definition that applies it, or pass it on from the header of a file: a child `F` with its own line `mod F (…) where` can gather such names");
                to.words("this path comes to ");
                to.words("this path names the file itself, whose names are already in scope below their declarations. Remove the line. For a block's names write `from X use f`. For other arguments, write the item's whole path with all of them");
                to.words("this section of ");
                to.words("this section of ");
                to.words("this was refused in the step of the build that checked its module; that step's output says why");
                to.words("two constructors of ");
                to.words("two things are lent as ");
                to.words("use what the left of the clause writes for that argument");
                to.words("write the bound of ");
                to.words("⟩ t` and `⟨");
                to.words("⟩ t` are how antt's core text format writes an abstraction over dimensions; in a source file they are `λ ");
                to.words(crate::session::AXIOM_MODULE_NAME);
                to.words(if one {
                to.words(if one { " is" } else { " are" })
                to.words(match (&earlier.assoc, &later.assoc) {
                to.words(match (*by_a_form && !of_a_bundle, in_a_block) {
                to.words(match (by_a_form, in_the_signature) {
                to.words(match (in_the_signature, a_bundle) {
                to.words(match *by_a_form && !of_a_bundle {
                to.words(match a_variable {
                to.words(match by_a_form {
                to.words(match given {
                to.words(match of_a_module {
                to.words(match part {
                to.words(match pattern_abbrev {
                to.words(match what {
                to.words(match whose {
                to_mark,
                true => to.words(" — it has no constructors"),
                use FixityCouldBeDeclared as Could;
                use_end,
                use_start,
                variable,
                variable, places, ..
                wanted_by,
                wanted_for,
                wanted_next(to, true, in_signatures);
                wanted_next(to, true, in_signatures);
                whose,
                why,
                why,
                write,
                write,
                written,
                written,
                written,
                written,
                written,
                written,
                written,
                written,
                written,
                written,
                |to, name| behind(to, *name),
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } = &**what;
                } else if group.spelled().is_empty() {
                } else {
                } else {
                } else {
                } else {
                })
                })
                })
                })
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
            "; bring one of them in `as` another name, or leave one out and write it qualified",
            );
            .import(add)
            .name(module)
            .notion(crate::message::Notion::IMPORT_LINE)
            .words(" of this file names, ");
            .words("` (module `")
            .words("`, which a ")
            _ => None,
            Assoc::Left => "`infixl ",
            Assoc::Non => "`infix ",
            Assoc::Right => "`infixr ",
            behind(to);
            behind(to, "tail_c_d");
            constructors,
            false => ". If you unfold them, and then these in turn, you'll meet: ",
            false => _ = to.words("it"),
            false => ticked(to, &self.name),
            false => to.words(" is `").words(marks).words(" pub`"),
            Finding::AlreadyANameOfThisModule {
            Finding::AmbiguousInAModule {
            Finding::AmbiguousOperator { candidates } => {
            Finding::ApplicationAsAnArgument { part, operators } => {
            Finding::ArgumentPlaceOfAnOperatorIsEmpty {
            Finding::ArgumentsOfAModuleAreNoList => {
            Finding::AskedOfAPartThatLacksNames { module } => {
            Finding::AskedToReadFromNoPlaceInTheBody { from } => {
            Finding::AtomicExpressionExpected => {
            Finding::AxiomInAMutualBlock => {
            Finding::AxiomWithClauses { axiom } => {
            Finding::BlankLevelForAModule => {
            Finding::BlockIsAppliedInsideItself { module } => {
            Finding::BlockShowsNothingToApply { module } => {
            Finding::BlockTakesMoreThanItPassesOn { name } => {
            Finding::BlockTakesNoTerms { module } => {
            Finding::BoundOfALevelParameter { name } => {
            Finding::BoundTwice { name, in_one } => {
            Finding::BoundVariableInAPattern => {
            Finding::BracesBeginAnOperand => {
            Finding::BundleAsATerm { bundle } => {
            Finding::CannotBeUnfoldedHere { definitions, after } => {
            Finding::CannotContinueTheExpression => {
            Finding::CannotNameSyntax { leaf: _, local } => {
            Finding::CatchAllNamedLikeAConstructor {
            Finding::CheckedFileOfALowerStepCannotBeUsed {
            Finding::ChildAppliedUnderItsName => {
            Finding::ClauseOfAWhereBlockBeforeItsSignature => {
            Finding::CofibrationWhereADimensionIsRead { name } => {
            Finding::CommentThatNoPrintCouldHold { why } => {
            Finding::ComponentOfATuplePatternIsNoPattern => {
            Finding::ConstructorApplicationExpected => {
            Finding::ConstructorDeclaredTwice { constructor } => {
            Finding::ConstructorExpectedAtTheHead => {
            Finding::ConstructorHasNoMembers {
            Finding::ConstructorWhereNamesAreBound {
            Finding::DeclarationHidesALibrary { what } => {
            Finding::DeclaredAlreadyInThisBlock { name } => {
            Finding::DeclaredAlreadyInThisGroup { name } => {
            Finding::DeclaredButNotDefined {
            Finding::DeclaredTwiceInAMutualBlock { constructor } => {
            Finding::DefinitionIsNoPattern { definition, why } => {
            Finding::EndsAtAModule {
            Finding::EndsAtNoModule { leaf, write } => {
            Finding::EndsInNoItem { leaf, member, why } => {
            Finding::EntryOfInstancesIsGivenArguments => {
            Finding::EntryOfInstancesIsNoInstance => {
            Finding::FieldNamedLikeAParameterOfItsRecord { name } => {
            Finding::FieldStandsTwiceInAPattern { field } => {
            Finding::FieldStandsTwiceInARecordType { field } => {
            Finding::FirstPartSharedButNotAFixity { first, other } => {
            Finding::FirstPartSharedButNotALevel {
            Finding::FixityOfAModuleBlockDeclaredOutside { name } => {
            Finding::FixityOfAParameterOfAnEnclosingBlock { parameter } => {
            Finding::FixityOfASharedConstructor { name, brought } => {
            Finding::FixityOfNoFieldOfTheRecord { name } => {
            Finding::FixityOfNoOperator { name } => {
            Finding::FixityOfWhatIsNotDeclaredHere { name } => {
            Finding::FixityOfWhatTheBlockDoesNotDeclare { name } => {
            Finding::FixityTwiceInABlock { name, .. } => {
            Finding::GlobAmongDeclarations => {
            Finding::GlobWithAnAlias => {
            Finding::GoesOnBehindADoBlock => {
            Finding::HiddenInWhatIsShown {
            Finding::HypothesisPatternAsAnArgument => {
            Finding::HypothesisPatternInATuple => {
            Finding::HypothesisPatternOfAnotherForm => {
            Finding::ImplicitPatternOfAnotherForm => {
            Finding::ImportRefused { refused, by_a_glob } => {
            Finding::ImportsClash { leaf: _, clash } => clash.word(to),
            Finding::InstanceArgumentWithNoValue => {
            Finding::InstancesAroundImplicitBinders { left_out, calls } => match left_out {
            Finding::InstancesInAList { set } => {
            Finding::ItemInAPattern => {
            Finding::LeafIsAMemberBesideABlock { name, of } => {
            Finding::LeftBindsLooser {
            Finding::LeftSideOfACaseIsNoConstructor { name } => {
            Finding::LeftSideOfAClauseOfAnotherForm => {
            Finding::LentBehindNoName { under } => {
            Finding::LentGlobalIsNoRow { under } => {
            Finding::LentNameIsAMemberToo { written, owner } => {
            Finding::LentUnderNoCanonicalSpelling { given } => {
            Finding::LentVariableIsANamePart { variable, operator } => {
            Finding::LentWithTwoFixities { name, .. } => {
            Finding::LevelArgumentsInAPattern => {
            Finding::LevelForAModuleIsTooLarge => {
            Finding::LevelParameterAlreadyInScope { name } => {
            Finding::LevelParameterAsATerm { name } => {
            Finding::LevelParameterBoundAgain { name } => {
            Finding::LevelsReachNoModule => {
            Finding::LineBeginsAtABlockBelow { line } => {
            Finding::ListOfATacticInSquareBrackets => {
            Finding::LooserPrefixAsAnOperand {
            Finding::LooserSectionAsAnOperand {
            Finding::MarkedUnfoldableAndUnfoldsAlready { definition } => {
            Finding::MarkOnAMemberOfAMutualBlock { mark } => {
            Finding::MarkOnAMutualBlockOfDataTypes { word } => {
            Finding::MarkOnAUseAmongDeclarations => {
            Finding::MatchHypothesisNamedInAClause { .. } => {
            Finding::MatchHypothesisOnANestedPattern { named, .. } => {
            Finding::MatchHypothesisOnANestedPattern { of, .. }
            Finding::MatchNameBoundTwice {
            Finding::ModuleBarsAPath { name, bars } => {
            Finding::ModuleBlockDeclaresNothing => {
            Finding::ModuleCouldNotBeLoaded { module, why } => {
            Finding::ModuleHasAnotherName { line, already_as } => {
            Finding::ModuleIsAppliedAlready { module } => {
            Finding::ModuleOfALowerStepCheckedAgain {
            Finding::ModulePassedOnAmongDeclarations => {
            Finding::ModulesNameNamesAnother { line, holds, write } => {
            Finding::ModuleTakesNoTerms { module } => {
            Finding::MoreThanNumbersOnAHostsLine => {
            Finding::MutualBlockMarkedUnfoldableAndUnfoldsAlready => {
            Finding::MutualBlockOfDataAndDefinitions { .. } => {
            Finding::MutualBlockOnlyNeedsSplitting {
            Finding::NameAsSyntax { leaf } => {
            Finding::NameBeginsSyntax { name } => {
            Finding::NameBeingDeclaredInAPattern => {
            Finding::NamedBlockInAPluginsLibrary => {
            Finding::NamedLikeAParameterOfAnEnclosingBlock { name, it_is } => {
            Finding::NamedToUnfoldIsNoDefinition {
            Finding::NamedToUnfoldIsNoDefinitionOfItsModule { name, after } => {
            Finding::NamedToUnfoldIsPrivate {
            Finding::NamedToUnfoldIsWrittenLikeAMember {
            Finding::NamedTwiceToUnfold { name, after } => {
            Finding::NameInABlockIsAMembers { name, of } => {
            Finding::NameIsAModule { written, module: _ } => {
            Finding::NameOfAUseIsABlocks { name } => {
            Finding::NameOfAUseIsBoundHere { name } => {
            Finding::NamePartCannotBeBound { name } => {
            Finding::NamePartIsANameToo {
            Finding::NamePartOfAConstructorReadAsAVariable {
            Finding::NameRefused { why } => {
            Finding::NativeExtensionsOfTheProjectRefused { why }
            Finding::NestedActionCannotBeLifted => {
            Finding::NestedActionInAPattern => {
            Finding::NestedActionWhereTheArrowIsAName => {
            Finding::NestedActionWithNoDoBlock => {
            Finding::NoConnective { name, hidden } => {
            Finding::NoFixityInScope {
            Finding::NoLevelOfTheModuleLine { name } => {
            Finding::NoOperatorForADoBlock {
            Finding::NoOperatorMatches => {
            Finding::NoPlaceToReadATerm {
            Finding::NoSuchCofibration { name } => {
            Finding::NoSuchDimension { name } => {
            Finding::NoSuchMember {
            Finding::NoSuchName {
            Finding::NoSuchNameBehindAModule {
            Finding::NoSuchSyntax { leaf, has } => {
            Finding::NoSyntax { leaf } => {
            Finding::NoTailHelperAtThePosition {
            Finding::NotALevel { name } => {
            Finding::NotAPattern => {
            Finding::NotAUsableName { name } => {
            Finding::NotForAMutualBlock { what } => {
            Finding::NotForAWhereBlock => {
            Finding::NothingBeforeTheDotIsInScope { what } => {
            Finding::NotInScope { what } => what.word(to),
            Finding::NumberOfAnOptionTooLarge { option, most } => {
            Finding::NumeralInAPattern => {
            Finding::OneLevelSideBySide { earlier, later } => {
            Finding::OpenedAndLent { name } => {
            Finding::OpenedFieldIsAPath { given } => {
            Finding::OpenedNameIsALentVariable { name } => {
            Finding::OpenedNameIsAVariable { name } => {
            Finding::OpenedNameIsBeingDeclared { name } => {
            Finding::OpenedTwice { name } => {
            Finding::OperandMissingAtTheEnd => {
            Finding::OperandMissingBeforeAPart { part, awaited: _ } => {
            Finding::OperandMissingBeforeTimes => {
            Finding::OperatorOfARefusedOpen { operator } => {
            Finding::OptionOfATacticTwice { tactic, option } => {
            Finding::OptionOrArgument { tactic, option } => {
            Finding::OutsideTheUseInHand {
            Finding::OwnItemHidesAModule {
            Finding::OwnPathNamesNothingDeclared { written, name, why } => {
            Finding::PartCannotStandHere { part, operators } => {
            Finding::PartExpectedToContinue {
            Finding::PartFromALowerStepCannotBeUsed {
            Finding::PassedOnAtLevelsThatAreNotGiven { name } => {
            Finding::PathBeginsAtABlockBelow {
            Finding::PathGoesOnBehindAMember { written, item } => {
            Finding::PathGoesToAChildThatIsNotInReach {
            Finding::PathOfAUseLeadsToNoModule { path } => {
            Finding::PatternExpected => {
            Finding::PatternOfALambdaOrALetOfAnotherForm => {
            Finding::PatternOfARecordWithPrivateFields { record, private } => {
            Finding::PlugInDoesNotFill { module, plugin } => {
            Finding::PluginGivesATacticOfATakenName { name, plugin } => {
            Finding::PlugInSwappedTheGroup { plugin } => {
            Finding::PrivateField { field, record, .. } => {
            Finding::PrivateInAPublicSignature {
            Finding::PrivateInAShownBody {
            Finding::PrivateIsNotPassedOn {
            Finding::PrivateIsNotPassedOn { leaf, .. } => {
            Finding::PrivateModuleIsNotPassedOn { module } => {
            Finding::PublicOpenOfAPrivateField { field } => {
            Finding::PublicRulesetWithAPrivateMember {
            Finding::PubLineInABlockGivesArguments => {
            Finding::QuotedTextInAPattern => {
            Finding::RecordHasNoFieldThatAHostOpens { record, field } => {
            Finding::RecordOfAnOpenedFieldIsNotTold => {
            Finding::RecordOfAnOpenIsNotTold { operator } => {
            Finding::RecordValueWithPrivateFields { record, private } => {
            Finding::RedeclaresAParameterOfTheModule { name } => {
            Finding::RefusedInALowerStep => {
            Finding::RestInARecordsValue => {
            Finding::RestrictionBeginsAnOperand => {
            Finding::ScopeOpensWhatNoOpenHasShown => {
            Finding::SecondUnfoldingLine => {
            Finding::SectionAsAnArgument { operator } => {
            Finding::SectionAsAPattern => {
            Finding::SectionFillsAnInnerPlace { operator } => {
            Finding::SectionNeedsAnOperandOnItsLeft { operator: _ } => {
            Finding::SetUnderParameters { .. } => {
            Finding::SetUnderParameters { in_a_section: true } => {
            Finding::SigmaBinderAfterAnOperand => {
            Finding::SigmaTypeAsATighterOperand { least_level: _ } => {
            Finding::SignOfLevelsAsALevelParameter { name } => {
            Finding::SomethingAfterTheBodyOfASigmaType => {
            Finding::SyntaxAsAName { leaf } => {
            Finding::SyntaxInAPattern { syntax } => {
            Finding::TacticThatTheFrontEndRefuses { tactic } => {
            Finding::TermIntoAGroupOfAnotherEntry => {
            Finding::ThroughAConstructor { leaf, member: _ } => {
            Finding::TwoConstructorsOfOneTypeLent { data_type, under } => {
            Finding::TwoDotsBelowTheHeader => {
            Finding::TwoDotsForOtherParameters { module, first } => {
            Finding::TwoThingsLentUnderOneName { under } => {
            Finding::UnderAChildsName {
            Finding::UnderATakenName {
            Finding::UnfoldableModule { leaf, module: _ } => {
            Finding::UnfoldableModuleBesideAnItem {
            Finding::UnfoldableNoDefinition { leaf } => {
            Finding::UnfoldableNotFromHere { leaf } => {
            Finding::UnfoldableOnAnAbbreviatedBlock => {
            Finding::UnfoldableOnAnAbbreviationWithNoLine { name } => {
            Finding::UnfoldableOnlyBelow { leaf } => {
            Finding::UnfoldInAShownBodyOpensMoreThanTheLine { opened, shown } => {
            Finding::UnfoldingLineOfAMember => {
            Finding::UnfoldingLineOutOfPlace => {
            Finding::UnfoldingLineUnderAnAxiom { axiom } => {
            Finding::UnfoldingOfItself {
            Finding::UnfoldingOfNoDefinition { item } => {
            Finding::UnfoldingOfWhatDoesNotUnfoldHere { definition } => {
            Finding::UseOfTheFilesOwnPath => {
            Finding::VariableAppliedInAPattern { name, why } => {
            Finding::VariableOfAHostPastTheNameTable { name, given } => {
            Finding::WentOnWithoutAModule { module, why } => {
            Finding::WhereFunctionDeclaresLevels { .. } => {
            Finding::WhereFunctionNamedLikeAMemberOfTheGroup { function } => {
            Finding::WhereFunctionNamedLikeAVariable {
            Finding::WhereFunctionNamedLikeTheFunctionAbove { function } => {
            Finding::WrongNumberOfLevelsForAModule {
            Hint::ALaterPart { part } => {
            Hint::BeginAlike { names } => {
            Hint::BeingDeclared => _ = to.words(": it is being declared here"),
            Hint::BuiltIn { word } => {
            Hint::DidYouMean { name } => {
            Hint::FurtherDownInTheBlock { line } => {
            Hint::KeptByABlock => _ = to.words(KEPT_BY_A_BLOCK),
            Hint::NoModLine { module, name } => {
            Hint::OfPrim { hint } => hint.word(to),
            Hint::PrivateTo { module } => it_is_private_to(to, module),
            HowToBind::AtItsPlaceAmongTheArguments {
            HowToBind::OnTheLeft {
            HowToBind::UseWhatTheLeftWrites => {
            if !like_a_derived_name {
            if let Some(first) = self.begins_at.as_ref().filter(|it| *it != block) {
            if member.spelled().contains('\'') {
            like_a_derived_name,
            MarksThatShow::Abbrev => "abbrev",
            MarksThatShow::Both => "unfoldable abbrev",
            MarksThatShow::Bundle => {
            MarksThatShow::Unfoldable => "unfoldable",
            match constructors.is_empty() {
            None => _ = to.words("no declared fixity"),
            None => {}
            None => {}
            Note::ACommaEndsABinder => {
            Note::ALetHasNoClauses => {
            Note::AListAsksForIt => {
            Note::ATailReachesAsFarRightAsItCan => {
            Note::CutByAnArrow { operators } => {
            Note::ThePartBeginsAStatement => {
            Note::ThePartHidesAName { name } => {
            OwnerKind::DataType => "data type ",
            OwnerKind::Record => "record ",
            PrimHint::AxiomIsBroughtInAs { alias } => {
            PrimHint::AxiomIsNotOpen { add } => {
            PrimHint::BelongsToTheAxiomModule { name, add } => {
            PrimHint::NoSuchExtension => {
            PrimHint::PrimIsThePrelude => {
            return behind(to);
            Some(fixity) => fixity.word(to),
            Some(Guess::DidYouMean {
            Some(Guess::FromAGoal {
            Some(Guess::Hidden { bound, nearer }) => {
            Some(Guess::NamedSoElsewhere) => {
            Some(Guess::PassedOver {
            Some(NotMeantEither::AConstructor { name, write }) => {
            Some(NotMeantEither::AModule { name }) => {
            Some(NotMeantEither::AnotherOfTheFile { name }) => {
            Some(NotMeantEither::Brought { name, write }) => {
            Some(NotMeantEither::BroughtWithItsModuleSoNamed { name }) => {
            Some(NotMeantEither::BroughtWithoutItsModule { name }) => {
            ticked(to, member);
            ticked(to, member);
            ticked(to, member);
            ticked(to, of);
            ticked(to, of);
            ticked(to.words(" below "), first);
            to.in_brackets_of(bound, |to| {
            to.list(
            to.list(&["Below", "below", "rec_below"], ", ", |to, name| {
            to.name(block)
            to.words(" (here it takes the block's parameters first)");
            to.words(" (here it takes the block's parameters first; `from ");
            to.words(" and ");
            to.words(" for each constructor `c`, and ");
            to.words(" is a definition, not a record or data type, so it has no member ");
            to.words(" is neither a record nor a data type, so it has no member ");
            to.words(" where a later field's type mentions constructor `c`'s field `d` (counted from 0) and two or more fields come after it — all for an unindexed type only — and ");
            to.words("'s part at line ").number(line);
            to.words(", and does not show it here; mark its declaration or `use` line `pub`");
            to.words(", and more");
            to.words(", indexed or not");
            to.words(", or ");
            to.words(", then write ");
            to.words(". (As an option of `")
            to.words(". The derived names are ");
            to.words("data type `")
            to.words("each");
            to.words("record `").name(of).words("` has no field ");
            to.words("write ");
            true => ". If you mark them `pub`, these need it too: ",
            true => ticked(to, name),
            true => to
            true => {
            Unbound::ABlockHasIt { in_it } => {
            Unbound::ABlockHidesIt { path } => {
            Unbound::AChildModuleIsSoNamed { of_module } => {
            Unbound::ALabelBeforeAs { binder } => {
            Unbound::AModule => {
            Unbound::AModuleHasIt {
            Unbound::ANativeModuleHasIt { module, add } => {
            Unbound::BoundByTheSignature { function, remedy } => {
            Unbound::BroughtUnderAnotherName { from, alias } => {
            Unbound::ColonSetTight { written } => {
            Unbound::DeclaredFurtherDown { line } => {
            Unbound::GluedPunctuation { written, part } => {
            Unbound::InAWhereBlock {
            Unbound::InItsOwn {
            Unbound::InItsOwnFields { record } => {
            Unbound::MarkOfAPrivateItem => {
            Unbound::MarkOfWhatIsOutOfReach => {
            Unbound::NamePartOfAnOperatorNotBrought {
            Unbound::NoOptionOfThisTactic { tactic, options } => {
            Unbound::NothingMoreIsKnown => {
            Unbound::OpenedFurtherDown { line } => {
            Unbound::ReadAsOneName {
            Unbound::RefusedByTheHost { .. } => {
            Unbound::SetApartFromItsOperator { write } => {
            Unbound::TakenByTheBlockFurtherDown { line } => {
            Unbound::TheAxiomModuleHasIt { add } => {
            Unbound::TheCoreTextsAbstraction { dimension, next } => {
            Unbound::UnderscoresForHoles { meant } => {
            Unbound::UnfoldedInItsOwnDeclaration => {
            Unbound::WrittenSoElsewhere { written } => {
            UnfoldWord::Unfold => "unfold",
            UnfoldWord::Unfolding => "unfolding",
            WholePath::AModuleBarsIt { bars } => {
            WholePath::OfNoModule { path } => {
            WholePath::OfTheModuleAtHand { item, hidden } => {
            WholePath::WantsALine {
            WhyTheyClash::Fixities { was, is } => {
            WhyTheyClash::OneType { data_type } => {
            | Finding::MatchHypothesisNamedInAClause { of, .. }
            | Finding::MatchNameBoundTwice { of, .. } => Some(of),
            | Finding::MountOfTheProjectRefused { why } => {
            |to: &mut Wording| _ = to.words("`").name(block).words(".").name(name).words("`");
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => no_such_member(to, written, (of, of_is), member),
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            }) => {
            }) => {
            }) => {
            });
            });
            },
            };
        );
        .name(&module.0)
        .name(&module.0)
        .name_part(first)
        .words(")` for an existing one, or give a new one another name");
        .words("` and the modules below it; to be named from here it wants `pub` where `")
        .words("` declares it or brings it in");
        /// (`Scope::term` and `antt`, `FmtScope::term`, `plugin::use_tree_at` and its kin): the refusal is made AT those bytes, so that whoever hands it on sees them to be no place.
        /// (`whole()` is `None`: that something has the name is all that is asked.)
        /// `abbrev` that has none)
        /// `declared` is `unfolding K = (f, g)`
        /// `hidden` is
        /// `leaf.stood_in` is a named block
        /// A part that stands there, begins no operand and wants one before it. `None`: a part that ends the place stands there, or the expression ends.
        /// an `unfold … in` opens it
        /// An operator that was begun further left awaits this part next, so that it ends the argument place in which the operand is missing. `false`: it is the first part of an infix or a
        /// another dimension's name, for the example
        /// another thing of that name hides the item where the term stands: a variable, a `where`-bound function, a name that an `open` line brings
        /// as it describes itself
        /// as it describes itself
        /// as the text has it; of a byte string, `b"a"`
        /// each spelling of the line once, in the line's order: a definition that the line names by two spellings stands twice
        /// every operator in scope that has the part, in name order
        /// every operator in scope that has the part, in name order
        /// every place at which it is bound
        /// for each of `begun`, in their order, the part with which it goes on: so one part can stand here twice
        /// how to mean it: each behind its data type
        /// how to mean it: each qualified spelling under which the file can write it
        /// in its canonical spelling, with no escape added
        /// in its canonical spelling, with no escape added
        /// it is a `pattern abbrev`
        /// it is a `where`-bound function, which cannot be an axiom
        /// it is a local variable; else something else that is no definition: an item, a function of a `where` block, a name that an `open` brought
        /// it is cut at more than one part
        /// it is in the type of `declared`, not in its body
        /// it is not `pub`, and stands in a `mod _` in that block
        /// it is spelled like the prelude's, which it hides
        /// it stands in a named block that is not `pub`, or in one inside it
        /// it stands in a pattern, where nothing is called: the advice on how to pass the call is left out
        /// It was asked through `Entry::term` or `Filling::term`: the error stands at no place, and the sentence says whose bug it is. Else through one of the other calls that take a place
        /// nothing but the operators' first part and that argument is read, and their names begin with the part: that part, which may have been meant as a variable
        /// Nothing but the operators' first part is read, their names begin with it, and no part that ends the place stands there: that part, which may have been meant as a variable.
        /// postfix one as left-associative.
        /// postfix operator.
        /// spelled as a text writes it
        /// that constructor, as the file can write it, if it can
        /// that is a named block
        /// that name means something else where the term stands
        /// that name, as a text writes it; with its whole name where it is one item's
        /// that of the row which is refused
        /// that part
        /// the definition in whose body it stands, if that is another one
        /// the expression ends there
        /// the finding's `begun`
        /// the first name of `path` is also its last, as in `a.a`: once the line brings that name in, the path as it stands no longer reads
        /// the first of the others whose fixity is another
        /// the first of the parts
        /// the first of the prefix operators that begin with the part
        /// the first of those that share the part, in the order in which they are tried
        /// The fixity of the earlier one: the operator before this one in the same chain, or the one whose right operand this expression is. A prefix operator counts as right-associative there, a
        /// the fixity that it was lent with first, if with any
        /// the fixity that the `use` line brings
        /// the functions that it mentions, in the order of the mentions
        /// the last name of `path`, under which the line would bring the module in
        /// the least level that an operator may have at the top of this operand
        /// the least level that an operator may have at the top of this operand
        /// the least level that an operator may have at the top of this operand
        /// the level of the loosest operator at the top of what stands on the left
        /// the library that the check was not handed
        /// the line belongs to several functions, those of a `mutual` block; else to one definition, which may be the one function of such a block
        /// the line that would bring it, or its module, if a module has it which a line names
        /// the line under a name of the author's choice
        /// the line's refusal
        /// the line. Where `last_name_is_taken`, it brings the module in as `X`, which stands for a name that is free there
        /// the member is spelled like something that is derived, so the sentence tells the derived names too
        /// the module in which it was found, spelled by the path that led to it; none where the path is that of the file's own module
        /// the module that has it, as a line can write it
        /// the module that has the row
        /// the module, as the file's line names it
        /// the name
        /// the name `h`
        /// the name `h`; none at `(r → _)`
        /// the name is a name part of `function`
        /// the name is a name part of `owner`
        /// the name is being declared here, or is taken further down, so that `(name)` is refused too
        /// the name that it is lent as, or the key that it is handed over under, which is given as it is
        /// the name under which the module is brought in
        /// the names in their canonical spellings, with dots between them
        /// the nested pattern
        /// the number that the front end gave with it
        /// the operators that are begun and may still be meant, in the order in which they are tried
        /// the option's word
        /// the other such modules
        /// the path and arguments of a line whose list can take it; empty if `add` applies the module and no line does so
        /// the plug-in, as it describes itself
        /// the punctuation
        /// the record's module, where whoever finds this knows it. (The elaborator, of a projection, leaves it out: `record`'s own `module` has it there.)
        /// The sentence goes on to say that that step be run again with this build of antt. It does not where an import cannot be had or was stopped, or where the part was made under other options.
        /// The sentence goes on to say that the lower steps be run again. It does not where an import cannot be had or was stopped, or where the file was made under other options.
        /// the sentence offers the `unfolding` line of `shown`, or of its block: each of `private` has a body, and `shown` is `unfoldable` or has a line already (a line would seal an
        /// the sentence offers to mark each of `private` `abbrev`: each is a definition of this file with no `unfolding` line, in no block, and no axiom
        /// the sentence offers to mark each of `private` `abbrev`: each is a definition of this file with no `unfolding` line, in no block, and no axiom
        /// the sentence offers to name it on the `unfolding` line of `declared`
        /// the side, where it is one name, which is no constructor in scope
        /// the string, as the host gave it
        /// the tactic, by the name or the path that the call has, as antt keeps it: with no escape
        /// the term calls a tactic; with neither, the front end asks for the list whatever the term is
        /// the two differ only in a hole for a `_`
        /// the variable is a parameter of an enclosing `mod _` block; else it is bound in an enclosing clause
        /// the whole path of that, if it needs no argument
        /// the words of the options that `tactic` has
        /// the words, with spaces between them
        /// they, and all that they use of the block: what is to be declared before it
        /// this operator's fixity; a postfix operator counts as left-associative
        /// those of their parts that would end the place, each once
        /// what stands before the last dot
        /// what the bodies of `private` lead to that is private too
        /// what the signatures of `private` lead to that is private too
        /// what the term leaves out, if it does
        /// what their signatures lead to
        /// what was read as one name, as the text has it
        /// what would have to be marked `pub`
        /// where it ends
        /// where the first of the two lines names it
        /// where the use begins
        /// which character, and why it is refused
        /// with the rest of its `mutual` block
        [] => {}
        [one] => ticked(to, &one.item),
        _ => {
        a_block: bool,
        a_block: bool,
        a_bundle: bool,
        a_variable: bool,
        add: Box<crate::message::Import>,
        add: Box<crate::message::Import>,
        add: crate::message::Import,
        add: crate::message::Import,
        add: crate::message::Import,
        add: crate::message::Import,
        add: Option<crate::message::Import>,
        after: UnfoldWord,
        after: UnfoldWord,
        after: UnfoldWord,
        after: UnfoldWord,
        after: UnfoldWord,
        alias: NamedItem,
        already_as: NamedItem,
        also: Vec<NamedItem>,
        at_the_end: bool,
        awaited: bool,
        bars: Box<crate::message::NotHad>,
        before: Option<NamePart>,
        before: Vec<NamedItem>,
        begun: Vec<NamedItem>,
        behind: Vec<ShownItem>,
        block: Box<NamedItem>,
        bound: NamedItem,
        bound: NamedItem,
        bound: NamedItem,
        bound: NamedItem,
        brought: Fixity,
        by_a_form: bool,
        by_a_glob: Option<Box<BroughtByAGlobAlone>>,
        calls: bool,
        clash: Box<Clash>,
        const NOTHING_TO_PASS_ON: &str = ": only a definition has a body to unfold, so `unfoldable` has nothing to pass on here; remove the word";
        constructor: NamedItem,
        constructor: NamedItem,
        constructor: NamedItem,
        constructor: NamedItem,
        constructor: Option<NamedItem>,
        constructors: Vec<NamedItem>,
        could_be_declared: FixityCouldBeDeclared,
        data: NamedItem,
        declared: NamedItem,
        declared: NamedItem,
        definitions: Vec<NamedItem>,
        dimension: NamedItem,
        earlier: Fixity,
        end: u32,
        end: u32,
        ended_by: Vec<NamePart>,
        expected: Vec<NamePart>,
        false => " `pub`",
        false => ", which unfolds for them)",
        field: NamedItem,
        first: Box<NamedItem>,
        first: Box<OperatorInScope>,
        first: Option<Fixity>,
        first_at: crate::span::Span,
        first_level: u32,
        first_name_is_the_last: bool,
        fixity: Fixity,
        from: NamedItem,
        function: NamedItem,
        function: NamedItem,
        function: NamedItem,
        function: NamedItem,
        function: NamedItem,
        function: NamedItem,
        function: NamedItem,
        functions: Vec<NamedItem>,
        given: bool,
        given: HowAHostGaveAVariable,
        given: NamedItem,
        given: NamedItem,
        given: usize,
        glob: Option<Box<NamedModule>>,
        group: NamedItem,
        has: Vec<NamedItem>,
        hidden: bool,
        hidden: bool,
        hidden: Box<NamedItem>,
        hint: Option<Box<Hint>>,
        hint: Option<Box<Hint>>,
        holds: NamedModule,
        if !others.is_empty() {
        if !self.by_a_part {
        if let Some(first) = &self.begins_at {
        if let Some(line) = self.part_at {
        if let Some(tactic) = &self.option_of {
        if self.takes_parameters && self.goes_on {
        if shown.len() < items.len() {
        in_a_block: bool,
        in_a_pattern: bool,
        in_a_private_block: bool,
        in_a_section: bool,
        in_a_where_block: bool,
        in_signatures: Vec<ShownItem>,
        in_signatures: Vec<ShownItem>,
        in_the_signature: bool,
        instead: ToBringTheModule,
        is: Option<Fixity>,
        it_is: SharesTheTelescope,
        it_is: WrittenLikeAMember,
        item: NamedItem,
        item: NamedItem,
        last_name: NamedItem,
        last_name_is_taken: bool,
        later: Fixity,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        leaf: Box<Leaf>,
        least_level: u64,
        least_level: u64,
        least_level: u64,
        left_out: Option<NamedItem>,
        let (block, name) = (&self.block, &self.name);
        let axiom = crate::session::AXIOM_MODULE_NAME;
        let behind =
        let declared = |to: &mut Wording, fixity: &Option<Fixity>| match fixity {
        let group = |to: &mut Wording, bound: &NamedItem, written: &NamedItem| {
        let marks = match self.marks {
        let name = &self.name;
        let NotBrought { add, module } = self;
        let shown = &items[..items.len().min(MOST_FURTHER)];
        let Some(add) = &self.add else {
        level: u32,
        level: u32,
        level_on_the_left: u32,
        library: Box<NamedItem>,
        like_a_derived_name: bool,
        line: Box<ModuleBrought>,
        line: Box<ModuleBrought>,
        line: u64,
        local: NamedItem,
        local: NamedItem,
        local: NamedItem,
        made_by: MadeARow,
        marks: Option<WhichHasTheHole>,
        match &self.also {
        match &self.guess {
        match &self.why {
        match &self.why {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.by_a_part {
        match self.in_a_block {
        match self.in_a_block {
        may_be_abbreviations: bool,
        may_be_abbreviations: bool,
        may_go_on_the_line: bool,
        may_go_on_the_line: bool,
        member: Box<NamedItem>,
        member: NamedItem,
        member: NamedItem,
        member: NamedItem,
        module: Box<NamedItem>,
        module: Box<NamedModule>,
        module: Box<NamedModule>,
        module: Box<NamedModule>,
        module: Box<NamedModule>,
        module: Box<NamedModule>,
        module: NamedItem,
        module: NamedItem,
        module: NamedItem,
        module: NamedModule,
        module: NamedModule,
        module: NamedModule,
        module: NamedModule,
        module: Option<Box<NamedModule>>,
        module: Option<NamedModule>,
        more = true;
        name: Box<NamedItem>,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: NamedItem,
        name: Option<NamedItem>,
        name_part: NamePart,
        name_part: NamePart,
        name_part: Option<NamePart>,
        name_part: Option<NamePart>,
        named: Box<NamedItem>,
        named: Option<Box<NamedItem>>,
        next: NamedItem,
        not_brought: Box<NotBrought>,
        of: Box<NamedItem>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Owner>,
        of_a_bundle: bool,
        of_a_module: bool,
        of_a_module_that_is_built: bool,
        of_is: OwnerOfMembers,
        of_module: NamedItem,
        of_module: Option<Box<NamedModule>>,
        one_of_several: bool,
        only_part_read: Option<NamePart>,
        only_part_read: Option<NamePart>,
        opened: Vec<ShownItem>,
        operator: NamedItem,
        operator: NamedItem,
        operator: NamedItem,
        operator: NamedItem,
        operator: NamedItem,
        operator: NamedItem,
        operators: Vec<NamedItem>,
        operators: Vec<NamedItem>,
        operators: Vec<NamedItem>,
        operators: Vec<NamedItem>,
        option: NamedItem,
        options: Vec<NamedItem>,
        other: Box<NamedItem>,
        other: Box<OperatorInScope>,
        other_level: u32,
        own: NamedItem,
        owner: NamedItem,
        OwnerOfMembers::DataType {
        OwnerOfMembers::Definition => {
        OwnerOfMembers::Record => {
        OwnerOfMembers::SomethingElse => {
        part: NamedItem,
        part: NamedItem,
        part: NamePart,
        part: NamePart,
        part: NamePart,
        part: OwnPart,
        path: Box<NamedModule>,
        path: NamedItem,
        path: Option<NamedItem>,
        pattern: Span,
        pattern_abbrev: bool,
        place: OnlyBindsNames,
        places: Vec<Span>,
        plugin: Box<NamedItem>,
        plugin: Box<NamedItem>,
        plugin: Box<NamedItem>,
        position: usize,
        private: Vec<NamedItem>,
        private: Vec<NamedItem>,
        private: Vec<ShownItem>,
        private: Vec<ShownItem>,
        private_to: Box<NamedModule>,
        project: Option<Box<NamedItem>>,
        reason: u64,
        record: Box<NamedItem>,
        record: NamedItem,
        record: NamedItem,
        refusal: HeldMessage,
        refused: Box<crate::message::ImportRefused>,
        refused: Box<crate::message::ImportRefused>,
        remedy: HowToBind,
        remedy: HowToBind,
        return;
        return;
        run_it_again: bool,
        run_them_again: bool,
        self.itself(to);
        set: NamedItem,
        several: bool,
        shown: Box<ShownDefinition>,
        shown: Box<ShownDefinition>,
        start: u32,
        start: u32,
        stood_in: Box<NamedModule>,
        table: Option<Box<NamedModule>>,
        tactic: NamedItem,
        tactic: NamedItem,
        taken_by: NamedItem,
        takes: usize,
        the_name_is_refused_here: bool,
        then: Option<Fixity>,
        through: NamedModule,
        through: Option<Box<NamedItem>>,
        ticked(to, &last.item);
        ticked(to, &self.is);
        ticked(to, &self.item);
        ticked(to, &self.name);
        ticked(to, &self.under);
        ticked(to, &self.under);
        ticked(to, &self.was);
        ticked(to, by);
        ticked(to, item);
        ticked(to, written);
        to.list(others, ", ", |to, other| ticked(to, &other.item));
        to.list(shown, ", ", |to, it| ticked(to, &it.item));
        to.number(self.level.into()).words("`");
        to.words(
        to.words(" cannot be brought in as ");
        to.words(" in that of ");
        to.words(" is already brought in as ");
        to.words(" too: ");
        to.words("'s");
        to.words(", ").words(the);
        to.words(", so ");
        to.words(": ");
        to.words(": add `")
        to.words(": the block `").name(block).words("` has ");
        to.words("; ");
        to.words("`").name(of).words(".").words(name).words("`");
        to.words("add the line `").import(add).words("`");
        to.words(letter);
        to.words(match marked {
        to.words(match self {
        to.words(match self.assoc {
        to.words(match self.kind {
        to_mark: ToMarkPublic,
        true => " `pub` or `abbrev`",
        true => ", and those unfold for them)",
        use_end: u32,
        use_start: u32,
        variable: Box<NamedItem>,
        variable: NamedItem,
        wanted_by: WantsAnOperator,
        wanted_for: WantedFor,
        was: Option<Fixity>,
        whose: WhoseWhere,
        why: Box<NotYet>,
        why: Box<NotYet>,
        why: Box<NotYet>,
        why: NoItem,
        write: Box<crate::message::Import>,
        write: Box<crate::message::Import>,
        write: Box<crate::message::Import>,
        write: NamedItem,
        write: NamedItem,
        write: Option<Box<crate::message::Import>>,
        write: ThroughTheModule,
        write: Vec<NamedItem>,
        write: Vec<NamedItem>,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        written: NamedItem,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } => {
        } else if self.takes_parameters {
        });
        });
        });
        });
        };
        };
        };
        };
        };
    (of, of_is): (&NamedItem, &OwnerOfMembers),
    // (this and the ten that follow: bugs in a front end)
    // found by the core
    // What the operator parser finds (`fixity.rs`), from here to the end. It states an operator by its spelling alone: it knows one by its number in the table of operators.
    /// "`f` is `abbrev pub`", "`f` is `pub` in an `abbrev` `mutual` block"
    /// "`f`", "the block"
    /// "`f`'s", "the block's"
    /// "record `R`"
    /// (`impl From<ImportRefused> for Message`); `ElabError::reclassed` is true of an error of another kind that holds such a message. `by_a_glob`: only a glob brings the path's first name, and
    /// (`s` in `use L.A.N.s`), that member. Where one row that denotes an item answers to it, it is that item, with its whole name and its module. BUT
    /// (`why` in the report), so they have no codes here. WHOEVER MAKES A MESSAGE OF A `message::ImportRefused` ALONE GETS THIS FINDING, a plug-in and a host too
    /// [`crate::names::NameRefused`]), and passed the refusal on as an error. The error's place is the one that the front end gave, or the text's start where that is no place of the text.
    /// `(r → h)` stands in a pattern of a function's clause. It belongs to a case of an `elim` expression; a clause writes the recursive call (the matches specification, 4.1).
    /// `(r → h)` stands on a field of a constructor pattern that is nested in the case's own: only the fields of the case's own constructor have hypotheses (the matches specification, 12.4).
    /// `(x : A) × …` begins an operand of an operator that binds tighter than `×`.
    /// `(x → h)`
    /// `(← t)` stands in no `do` block, and is no entry of a tactic's list.
    /// `[ φ ↦ u ]` begins an operand.
    /// `abbrev`
    /// `abbrev`
    /// `abbrev`
    /// `as …`
    /// `before` is the last name of a module that a `use` line of the file names, and that has `last` as this file sees it
    /// `before` may be meant for the whole path of a module: the sentence advises on that
    /// `before` opens a binder in another language, as `λx` does in `λx.x`: antt's way of it is told (`crate::habits::way_of_an_opener`)
    /// `head` is a data type
    /// `head` is a data type that has such a constructor, which the table does not have under that name
    /// `head` is a data type, and `member` names a definition that antt derives wherever it is written
    /// `head` is a record
    /// `head` is anything else
    /// `infix`
    /// `infixl`
    /// `infixr`
    /// `name-refused`, in the form `outside-the-use-in-hand`, with the same numbers and the same sentence.) What `Plugin::build` returns at that place is
    /// `name` is a row of this module's table already, and a module has one thing under one name (but for constructors that share one). The error's place is where the name is wanted a second time. (An item that a leaf brings
    /// `path` is the path of the module at hand, in a term that a front end hands over: such a term names only the modules that its import lines name
    /// `stood_in` is spelled by the path that led to it.
    /// `table`: the module whose table has the module's row and no item's; `None`: the path is the module's own.
    /// `through`, a module that a `use` line of the file names, has a module `before` in its table, which has `last`: the line `add` brings it
    /// `unfold … in`
    /// `unfoldable abbrev`, which has an `unfolding` line
    /// `unfoldable`
    /// `unfoldable`
    /// `unfoldable`
    /// `unfolding K = (f, g)`
    /// `{x = e}` or `{ℓ}` begins an operand.
    /// A `data` declaration of a `mutual` block mentions functions of the block, and none of them leads back to it. The error's place is the first such mention.
    /// A `do` block needs an operator that is not in scope where it stands.
    /// a `mod _` block
    /// A `mod _` block has parameters, and no definition, axiom, `data` or `record` to take them. The error's place is its first word.
    /// a `mod` line of the text declares a child module of that name
    /// a `mod` line, for the child that it declares
    /// A `mutual` block holds `data` declarations and definitions, and its `data` declarations mention none of its functions. The error's place is the first function's name.
    /// A `mutual` block holds a declaration that cannot stand in one.
    /// A `mutual` block is marked `unfoldable` and `abbrev`, and has no `unfolding` line: it unfolds everywhere already.
    /// A `mutual` block of data types alone has a mark or a line that speaks of bodies.
    /// A `mutual` block of functions is marked `unfoldable`, is not abstract, and unfolds nothing itself. (No text reaches it, as for one definition: `marked-unfoldable-and-unfolds-already`.)
    /// a `pub` line passes on a constructor under it, and the name is wanted for a constructor
    /// a `record` declaration
    /// a `ruleset`
    /// A `ruleset` is `pub` and a member of it is not.
    /// a `ruleset`'s list
    /// a `use` line
    /// A `use` line among declarations brings a name that a variable, a declaration, a child or another line has, here or further down.
    /// A `use` line among declarations brings a name that is a named block's.
    /// A `use` line among declarations has `..`.
    /// A `use` line among declarations is marked `pub` or `unfoldable`. The error's place is the word `use`.
    /// A `use` line among declarations takes `name` from `of`, a named block and a type too, and the type has another member of that name.
    /// A `use` line applies a module that has arguments already, from a row on the path or from another line of the file. The error's place is the module's path.
    /// a `use` line asks for a name of the prelude, or for a symbol of the syntax, as `×` by `◌×◌`
    /// A `use` line begins at a named block that the file has further down. The error's place is its path.
    /// a `use` line brings a module under it
    /// a `use` line brings an item under it
    /// a `use` line brings it under another name
    /// A `use` line gives arguments to a named block in which it stands.
    /// A `use` line gives levels to a path that names no module, or takes a glob or a name of a child module from it. The error's place is the path.
    /// A `use` line gives terms to a module whose `mod … where` line binds none.
    /// A `use` line gives terms to a named block that has no `pub` item.
    /// A `use` line gives terms to a named block that has no parameter but those which the place shares.
    /// A `use` line marked `pub` among declarations gives terms, names a level, or passes on what a line has applied.
    /// A `use` line marked `pub` among declarations, or in a named block, passes on a module.
    /// A `use` line marked `pub` in a named block passes on an item of the file that does not take all the parameters of that block.
    /// A `use` line marked `pub` names a row of `leaf.stood_in`'s table that is not `pub`. `module`: the module that the row denotes, if it denotes one.
    /// A `use` line marked `pub` that is read after the `mod … where` line passes on a module to which it comes by a private name.
    /// A `use` line marked `unfoldable` brings a module, which has no body.
    /// A `use` line marked `unfoldable` names a definition that the importer may unfold only because it stands below the module that declares it: that right is not passed on.
    /// A `use` line marked `unfoldable` names a definition whose row gives the importer no right to unfold it.
    /// A `use` line marked `unfoldable` names something that is no definition: a type, a constructor, a record or a field has no body.
    /// A `use` line takes a child of the file's module at levels, under the child's own name. The error's place is that name.
    /// A `use` line takes a module at another number of levels than the module's `mod … where` line has. The error's place is the module's path.
    /// a `use` line, for the module that it brings
    /// A `use` line, or an import line that a host states as data, is refused for its module, and `refused` says which line, where it stands, and why. The kinds of reason are that datum's own
    /// A `use` path leads to no module that can be had: that of an empty list, or of a line that gives terms or stands among declarations.
    /// A `where` block holds something other than fixity declarations, `open` lines, signatures and clauses. (No text is known to reach it: the parser refuses each such thing.)
    /// A `where`-bound function declares level parameters.
    /// A `where`-bound function has the name of a function that its block stands under.
    /// A `where`-bound function has the name of a member of the group that is being defined.
    /// A `where`-bound function has the name of a variable that would hide it wherever it could be used.
    /// A binder has the name of a level parameter in scope.
    /// A binder has the spelling of a name part of an operator in scope.
    /// A binder is named like a parameter of an enclosing `mod _` block, with which it would share a telescope.
    /// A blank stands among the levels that a `use` line gives to a module.
    /// A block declares a name that it has already: it has declared it, an `open` has brought it, or, of a `mod _` block, the enclosing block has it. (TO COME: what has the name.)
    /// A block has two fixity lines for one name.
    /// A call of a tactic gives one of the tactic's options twice.
    /// A clause of a `where` block stands before any signature of its function.
    /// A clause's left side is no sequence of the function and patterns. (No text is known to reach it: the parser reads none.)
    /// a clause's left-hand side
    /// A cofibration variable stands where a dimension is read.
    /// A component of a tuple pattern in a clause or a case is no pattern.
    /// a component of a tuple pattern or of a record's pattern that only binds: a λ's, a `let`'s, or that on the left of `←`. (The words name the first two.)
    /// a constructor of the data type
    /// a constructor's type
    /// a constructor, or several, of data types that have a name here
    /// A data type declares one constructor twice.
    /// a data type, whose members are its constructors and what antt derives for it
    /// a data type, whose members are its constructors and what is derived for it
    /// A declaration in a `mod _` block has the name of one of the block's parameters.
    /// a declaration of the module's own: at its top, or in a `mod _` block at any depth. (One in a `where` block is not held to this.)
    /// A declaration was refused in the lower step of the build that checked its module. What this check was handed has its name, and not the reason.
    /// A declaration's level parameter has the name of one in scope.
    /// A definition heads a pattern, and its call computes to no pattern over its arguments, or the pattern gives it other arguments.
    /// A definition is marked `unfoldable`, is not abstract, and unfolds nothing itself. (No text reaches it: the scope checker tells a text so, at the word, in its own words. A group
    /// A definition is named twice after one `unfolding` or `unfold`.
    /// a definition with no members
    /// a definition's signature
    /// A dotted name after `unfolding` or `unfold` leads into a module that has a row of that spelling, which this file does not see. The error's place is the name.
    /// A dotted name after `unfolding` or `unfold` leads into a module that has no definition under that name: it has something else, or nothing. The error's place is the name.
    /// A dotted name begins at a named block that the file has further down. `project`: a definition in scope has the block's name, and this is what follows the dot.
    /// A dotted name goes on behind a constructor, or behind a name that several rows of a module's table share.
    /// A dotted name has two names or more behind `item`, and a member has no members.
    /// A dotted name in a term leads into the module `stood_in`, which has no `name` that can be named from where the term stands. `written`: the whole dotted name.
    /// A dotted name leads into `module`, which has several declarations of that name, not all of them constructors.
    /// A dotted name leads to the item `of`, which has no `member`. `written`: the whole dotted name.
    /// A dotted name of a term or of a pattern is the whole path of a module that a `use` line names, and then more; but its first name is a record or a data type of the file's own here, which
    /// A dotted name of a term or of a pattern, `before.last`, and nothing that has members is named `before`: no module, record or data type. The error's place is the name.
    /// A dotted name of the text leads to or through a module that the file cannot have. `name`: the dotted name, as the sentence states it. `bars`: the module, by its whole name, and why: the kinds of
    /// A dotted name, in a term or on a line that wants a thing of one kind (`unfolding`, `unfold … in`, `open`), is all the path of the module `module`. `written`: the whole dotted name.
    /// A field is named that is private to its record's module and the modules below it.
    /// a field of a record
    /// A field of a record is named like a parameter of the record.
    /// A field tail helper of a constructor is named at a position that has none.
    /// a field's projection function
    /// A fixity in a `mod _` block names something that the block does not declare.
    /// A fixity line gives a constructor of the file another fixity than the constructor of that name that a `use` line brings.
    /// A fixity line in a record's body names what is no field of the record, and is listed by none of its `open` lines.
    /// A fixity line names a parameter of an enclosing `mod _` block, whose fixity is declared in the block that binds it.
    /// A fixity line names what is no operator's name.
    /// A fixity line names what its block does not declare.
    /// A form of term that is no pattern stands where a pattern is read.
    /// A front end asked antt to read a term into a group that a builder of another entry made.
    /// A front end asked antt to read something, a term or a `use` line's tree or a stretch of antt text, at bytes that are no range of the text, or that do not start and end between
    /// A front end, a plug-in or a host, handed antt a string that is no name, or asked for a name at a place where it cannot be minted ([`crate::names::NotAName`],
    /// A glob stands below the header.
    /// A group of declarations that are defined together declares a name twice.
    /// A host both opens and lends a name, or opens it twice.
    /// A host lends a global that is no row of the session's table.
    /// A host lends a global under a string that is no name's canonical spelling. (A bug in the front end.)
    /// A host lends a name behind a type that has a member of that name.
    /// A host lends one name with two fixities, or with one and with none.
    /// A host lends something behind names alone, and gives fewer than two names.
    /// A host lends two constructors of one data type under one name.
    /// A host lends two things under one name, and they are not both constructors.
    /// A host's `open` names a field by a path of no names or of several.
    /// A host's `open` names a field that the record has not.
    /// A hypothesis pattern `(x → h)` is an argument of the function that a clause defines.
    /// A hypothesis pattern, `(x → h)`, stands as a component of a tuple pattern.
    /// A leaf that is to bring a module, as that of `use a.b` is, ends at something that is no module. `write`: the line to write instead; `None` of a line that is
    /// A leaf that is to bring an item, as a name in a list is, has a path that ends at a module and at no item. `path`: that module, spelled by the full path that the line names it by.
    /// A level parameter is named `+`, `⊔` or `≥`, which are the signs of level expressions.
    /// A level parameter stands where a term is read.
    /// A level that a `use` line gives to a module is beyond the bound on written levels.
    /// A line `unfoldable use a.b` ends at a module, and the table has a definition of the same spelling, whose body the line `write` would pass on.
    /// A line brings a module in under a name under which an earlier line has brought in another module, `holds`. `write`: the line under a name of the author's choice.
    /// A line brings a module in under a second name: a file has one name for a module.
    /// A line brings a name under `local`, and the module has a child of that name. `given`: the host gives that child, and no `mod` line of the text declares it. (What else wants the name
    /// A line brings a name under `local`, under which an earlier line has brought `taken_by`, which is something else.
    /// A member of a `mutual` block is marked `unfoldable` or `abbrev`: the mark stands on the block.
    /// a module
    /// a module has it, but the file's module has a child module of that name, so that no line can bring it under it
    /// A module is not at hand, and the part of it that a lower step of the build wrote cannot be used.
    /// A module of a lower step of the build came with no checked file that can be used. So it was checked again from its source, and a line of it was refused for what it names in a library
    /// A module passes a name on at arguments over its own parameters, and the path takes that module without them.
    /// a module that a `use` line names has a constructor of that name
    /// a module that a `use` line of the file names has it, and no line brings it
    /// A module that a check was asked for by name could not be loaded. The error has no place in a text.
    /// a module that the file names
    /// A module's plug-in gives it a tactic under a name that the module has already. The error's place is the start of the module's text.
    /// A mount of the project is ill made, or lies where a module is declared too. The error has no place in a text.
    /// A name after `unfolding` or `unfold` is that of something which is no definition.
    /// A name after `unfolding` or `unfold` is written like a member: behind the name of a record or a data type, and a dot. No member has a body that the word
    /// A name among the levels that a `use` line gives to a module is no level parameter in scope.
    /// A name is written as an operator, and needs a fixity for that, and none is in scope.
    /// A name part of a constructor that is not in scope was read as a variable, an argument of another, as `∷` in `x ∷ xs`. The error's place is the part.
    /// A name part stands where no operator that has it is open, and it begins none.
    /// A name stands where a cofibration has `∧`, `∨` or `∀`, and is not the prelude's.
    /// A name stands where a term, a pattern or an `unfolding` line reads one, and nothing binds it. `what`: the name, what antt knows of why nothing binds it, and what it may have been
    /// A name that an `open` line of a `where` block brings is spelled like a function in whose clause, or in whose `mutual` block, the line stands.
    /// A name that catches the cases which the clauses above leave is spelled as a constructor of such a case's type, which is hidden there or not imported.
    /// A name that has a fixity in a `mod _` block has one in the enclosing block already.
    /// A name that is no cofibration variable in scope stands where a cofibration is read.
    /// A name that is no constructor is applied to arguments in a pattern.
    /// A name that is not in scope stands where a dimension is read.
    /// A name that is to be declared or bound begins syntax that a `use` line brought.
    /// A name that means a constructor or a `pattern abbrev` stands where names are only bound.
    /// A name with a hole in it is no operator's name: its holes and name parts do not alternate.
    /// a named block
    /// a named block around declares it below, and something further out has the name too
    /// A named block declares a name that is a member's of the type `of`, which is declared beside the block under the block's name.
    /// a named block has a constructor of that name
    /// a named block has it
    /// a named block has it, or an operator of which it is a name part
    /// A named block stands in a module under a plug-in's root. The error's place is the block's name.
    /// a nested action `(← e)`
    /// A nested action stands where it cannot run before a statement of a `do` block: under a binder, a case, a face, a keyword's argument or a tactic's call.
    /// A nested action, `(← t)`, stands in a pattern.
    /// A nested action, `(← t)`, stands where `←` is also a name in scope.
    /// A numeral stands in a pattern.
    /// a parameter of a `mod _` block inside the other
    /// a parameter of a data declaration
    /// a parameter of a record
    /// A part of a tuple pattern or a record's pattern after a `λ`, before a `←` or in a `let` is neither a name, nor `_`, nor such a pattern.
    /// A path goes on behind a definition that is spelled like a child of its module, in a term that a host hands over; or like the next name of a mount's path, behind a row.
    /// A path in a module's text leads into a module that was stopped, or whose native extension is not enabled, or begins at a root that cannot be had; or a tactic is called whose own set cannot be had. No declaration of the module was refused: a plug-in dropped the
    /// A pattern has the bare name of something that is being declared and is no constructor, such as the function of the clause.
    /// A plug-in asked antt to read a term, or a stretch of antt text, at a place outside the use of syntax that it was called for. The numbers are bytes of the text. (Of a NAME asked for there:
    /// A plug-in put another group in the place of the one that antt lent it, and then asked antt to read a term.
    /// A plug-in says that it fills a module with groups, and does not implement `Plugin::fill`.
    /// A plug-in that says where a use of its syntax ends asked antt to read antt text from a byte that is no place in the body (`LexScope::antt`). This is what the plug-in is handed: the
    /// A prefix operator begins an operand of an operator that binds tighter than it.
    /// A quoted text stands in a pattern.
    /// A record type names a field twice.
    /// A record value is made of a declared record, and the file may not name some of the record's fields.
    /// A record's braces end in `..` where a term stands.
    /// a record's fields
    /// A record's pattern names a field twice.
    /// A record's pattern takes apart a value of a declared record, and the file may not name some of the record's fields.
    /// a record, whose members are its fields
    /// a record, whose members are its fields' projection functions
    /// A section leaves out a hole between two of its operator's parts. (`operator` is spelled with no escape.)
    /// A section of an operator stands as a pattern.
    /// A section that takes an operand on its right alone begins an operand of an operator that binds tighter than it.
    /// A section whose first hole is left out begins an operand.
    /// A set stands in a named block, the file's own line or a block around it has parameters, and it is `pub` or stands in a `mod _` there. The error's place is the first entry.
    /// A set that `instances` declares stands in a `ruleset`, or in the list of a tactic's call.
    /// A signature has no clause after it, and is not marked `axiom`.
    /// a statement that binds, `b ← e`
    /// A tactic's list stands in square brackets.
    /// A term goes on behind a `do` block with a name that is not the next part of an operator begun before the block.
    /// A term is to be read under a front end's list of instances, and has an implicit binder among those that it begins with.
    /// A term that a front end hands over names a tactic that the front end refuses there.
    /// A variable or an item stands where a level is read.
    /// A variable that a host gives has a number past the end of the name table that came with the term. (A bug in the front end.)
    /// A variable that a host lends is spelled like a name part of an operator in scope. (The words are for the author of the host's text, whose parameter the variable is. The operator may have come by an import of theirs, or be lent by the host.)
    /// A variable that is bound already stands in a pattern, under the spelling of a constructor or of an operator's section: any other name in a pattern binds anew.
    /// A word is both a name part of an operator and a name in scope, and the text could be read either way.
    /// After [`Finding::NotInScope`] at a bracket or a comma: a list asks for that name.
    /// After [`Finding::NotInScope`] in a tuple: a λ or `let` that ends an earlier component binds that name.
    /// After [`Finding::NotInScope`] in the type of a `let` that binds that name: a clause under a signature may have been read as a part of the type.
    /// After [`Finding::OperandMissingBeforeAPart`], [`Finding::OperandMissingAtTheEnd`] or [`Finding::BracesBeginAnOperand`]: a name of the part's spelling is in scope.
    /// After [`Finding::PartCannotStandHere`] inside a λ, a `let` or a `do` block that ends an expression: the part may go on with an operator that was begun left of that.
    /// After [`Finding::PartExpectedToContinue`] at the end of an expression behind which an arrow stands: the parser cuts a text at an arrow before the operators are resolved.
    /// After [`Finding::PartExpectedToContinue`] in a statement of a `do` block: the next statement begins with that part.
    /// After a whole expression stands `(x : A) ×`.
    /// After a whole expression stands a section.
    /// After a whole expression stands an item that cannot go on with it and is no name part, section or `(x : A) ×`: a projection behind the application of a postfix operator, say.
    /// After a whole expression stands the first part of a prefix or a closed operator that cannot be an argument as it stands.
    /// After an argument of operators that are begun, none of the parts follows with which one of them goes on. The error's place is what stands there, or the end of the expression.
    /// among the scope's `handed`, under a key
    /// among the scope's `locals`
    /// An `abbrev` with no `unfolding` line is marked `unfoldable`. (A group that a host builds is told the like by the session: [`Finding::MarkedUnfoldableAndUnfoldsAlready`].)
    /// an `e` with statements after it
    /// an `open` line
    /// an `open` line brought the name: in the block in which that line stands
    /// an `open` line further down, in a block that holds this use, brings it
    /// An `open` line gives two fields one name.
    /// An `open` line of a `where` block lists an operator for which the block declares no fixity, and the record was not found ahead of the text below, though the function's own run finds no other fault; or that run finds another record.
    /// An `open` line of a record's body is marked `pub`, and its field is not. The error's place is the mark.
    /// An `unfold … in` in such a body opens definitions that the `unfolding` line of `shown` does not name. antt turns each `unfold … in` into a constant, which other modules would meet
    /// an `unfolding` line
    /// An `unfolding` line names the definition that it belongs to, or a function of the `mutual` block that it belongs to.
    /// An `unfolding` line stands among the members of a `mutual` block, under a signature or loose: the block has one line, which comes first.
    /// An `unfolding` line stands neither directly under a signature nor first in a block.
    /// An `unfolding` line stands under an axiom, which has no body.
    /// An `unfolding` line stands under another.
    /// An `unfolding` line, or an `unfold … in`, names a definition of another module that is not marked `unfoldable`. (The elaborator finds it, in a tree that a front end built: a text
    /// An `unfolding` line, or an `unfold … in`, names what is no definition. (The elaborator finds it, in a tree that a front end built: a text is told so by the scope checker.)
    /// An argument of a tactic's call, a `ruleset`'s list or the last argument of `coe` is no atom.
    /// An argument place inside operators that are begun is empty. The error's place is what stands there, or the end of the expression.
    /// an argument stands in it again, and matching does not force that: written out, it matches this
    /// An arrow in the brackets of a pattern has something else than a name on one of its sides.
    /// An axiom stands in a `mutual` block.
    /// An axiom's signature is followed by clauses.
    /// An entry of `instances` in a module or block with parameters comes from a `use` line that applies its module.
    /// An entry of `instances` is no bare name of a definition that is marked `instance`, nor of such a set.
    /// An import line that a front end hands over gives a module something other than numbers as levels.
    /// an item
    /// an item that a `use` line brings, whose module has no name here
    /// an item that a `use` line brings, whose module is brought in under that spelling too
    /// an item that a `use` line or the prelude brings
    /// An item that is no constructor stands in a pattern.
    /// An option's word behind a call is also a part of an operator in scope, or, if the call states its type, a name there.
    /// another `mutual` block
    /// another item of the file
    /// another module would hold names which that module cannot write. The error's place is the first such name in the text, or the name that led to it. `private`:
    /// antt cannot read the type at which it stands
    /// anything else
    /// at the place it takes parameters of the block
    /// blamed on the plug-in, in a sentence of antt's that quotes this one.
    /// both are constructors of this data type
    /// Braces in a pattern hold neither one name nor `x = p`.
    /// by a name under which a line has brought the module in, and which is not hidden too
    /// by its spelling alone: it is being declared, so it is no item yet
    /// by the module's last name, once this line is added. What stands further down the file is not known, so the line is told with its condition.
    /// by the module's whole path, which needs no new line
    /// by the name under which a line brings the module in
    /// came with a host's term, and this is the module as a glob's line would write it.
    /// characters. (The sentence speaks of a term whatever was to be read.)
    /// constructor that the table does not pass on.)
    /// could open. The error's place is the name.
    /// Definitions of other modules that are named after `unfolding` or `unfold` are not marked `unfoldable`, or did not come with that mark. All such names of the line are told at once.
    /// definitions, each once, private or not; of a `mutual` block, those that count for one `pub` member.
    /// each once. Where a private type of the same `mutual` block is named, that type alone, which is then the place. `declared` is held by its spelling alone: it is being declared,
    /// entry was opened with. There the scope checker is not told which module a file is. So it is with every item that a finding at such a line holds.
    /// error that the text's author sees is `plug-in-says-wrongly-where-a-use-ends`.
    /// FOR ONE CASE, in which both are `None`: the line came with a host's term, and the item is declared in a module that is not among the lines that the host's
    /// From the colon that follows "in scope" to the comma after "names".
    /// From the colon that follows "in scope".
    /// gets this.)
    /// given as data.
    /// hides the library of that name, so that the path is not read as one. The error's place is the name.
    /// how the path is to begin instead, as a line of this file writes it
    /// how the sentence goes on
    /// In a `use` line that a front end has antt read for it, a glob is given another name by `as`. The error's place is that name.
    /// in a text that a front end hands over: a line has to name the module
    /// Instance brackets in a term hold a name and no value.
    /// is told so by the scope checker.)
    /// it begins with `⟨`, as an abstraction over dimensions does in antt's core text format
    /// it can be cut at parts of operators in scope so that each piece between is a numeral or a name in scope, and each end is that or empty; not at a dash between two declared names
    /// it heads a case of `elim`, and comes to a tuple
    /// it is `Axiom`, and a line brings the built-in axiom module in under `alias`, which may be `Axiom` itself
    /// it is `Axiom`, and no line brings the built-in axiom module
    /// it is `Native`
    /// it is a `use` line of the module that a host gives as data (`session::entry::UseLine`): it makes a row of the module's table, as a written one does
    /// it is a `use` line that stands in a text, or a leaf of a `use` tree that a host gives with a term (`session::entry::GuestUse`)
    /// it is a later part of an operator that was begun behind a module
    /// it is a name or keyword of another language: antt's way of it is told (`crate::habits::way_of_a_name`)
    /// it is a name part of one operator that a module has which a `use` line names, and no line brings the operator
    /// it is a part of an operator that is declared above
    /// it is a placeholder with punctuation glued to it
    /// it is a spelling from another language, or `arith`: antt's way of it is told (`crate::habits::way`)
    /// it is abstract, or a member of a `mutual` block
    /// it is an explicit argument, or one whose label the left writes
    /// it is being declared where the path stands
    /// it is implicit, after an explicit argument
    /// it is implicit, before every explicit argument: `f {bound = written} … = …`
    /// it is opened again below, and cannot be applied till then
    /// it is the first word of antt's mark for an item that it found no way to write, pasted back
    /// it is the first word of antt's mark for another module's private item, pasted back
    /// it is the function whose `where` block is being read, or another function of that one's `mutual` block, or a name part of such a function
    /// it is the label of a field above, whose line gives the later fields another name for it, `x as y : A`
    /// it is the record whose fields are being read
    /// it is what is being declared, or a name part of that, and stands in a part of the declaration that comes before the name is in scope
    /// it is.
    /// it looks like a variable as a goal shows it, with a suffix
    /// it looks like an operator's name or a section with `_` for each hole, or like a part of such a name in scope
    /// it looks so, and two variables are named `bound`; `nearer`: where the nearest is bound
    /// it looks so, but is another variable than the argument `bound`
    /// it names a block here, which hides what has the name further out
    /// it names a definition that is not marked `pattern`
    /// it names a module here, and no item
    /// it names something else
    /// it stands after `unfold`, and is being declared there
    /// it stands at another type than it ends in
    /// it stands before a numeral in a call of `tactic`, and is the word of another tactic's option
    /// it stands in a `mutual` block, which carries the marks and the `unfolding` line
    /// it, or a name after it in a bracket that it begins, has a colon against it and is no name in scope: `(w x: A)`, `(x:A)`; or a binder in scope is it with a colon: `λ x: A. x`
    /// its call comes to this literal of a native extension, or holds it
    /// its call comes to this, which is no constructor or tuple, nor beneath one an argument
    /// its first name: the declaration's, and the library's
    /// its fixity there; none, where none is in scope for it
    /// Level arguments stand in a pattern. (No text is known to reach it: braces in a pattern are refused where they are read.)
    /// line that came with a host's term, an item. `None`: whatever the table has under the name
    /// meant to be.
    /// NO ERROR, BUT A NOTE ON A DECLARATION THAT WAS NOT CHECKED (`ScopeErrorKind::NotChecked`). An expression cannot be read, and in it a name is written as an operator
    /// no module is found by it
    /// No operator that begins with the part at the error's place is complete with the parts that follow.
    /// none: it is `pub unfolding K = (f, g)`
    /// nothing in scope has the name
    /// nothing is known of it
    /// nothing more is known
    /// nothing of that name is declared above
    /// nothing: the sentence recalls that a binder's dot is followed by a space
    /// nothing: there is no such member
    /// nowhere: the name is bound by a λ, a Π or `×`, a pattern, a `let`, a case, or a parameter of a `data` or `record` declaration
    /// of a child, or of anything else that is a row of the module's table: `already-a-name-of-this-module`.)
    /// Of a module the session has only a checked file that a lower step of the build wrote, and it cannot be used. There is no text to check in its place.
    /// of the refused definition's own `mutual` block is none.)
    /// once this line is added, which brings the module in as `X`: that stands for a name that is free there
    /// One name is bound at two places of a clause's left-hand side, or of a case's pattern (the matches specification, 4.1).
    /// One name is bound twice where the names are bound together.
    /// one pattern: a case's, or that of a `let`, be it a `do` statement's. (The pattern of a λ is told as [`BindsTogether::Lambda`], and that on the left of `←` as [`BindsTogether::Bind`].)
    /// one telescope
    /// one λ
    /// one Σ binder
    /// reason are that datum's own (`why` in the report), so they have no codes here.
    /// refusal, or none was made. So antt cannot tell what the text means. The error's place is the start of the text.
    /// Several operators are complete with the parts that were read, and what follows fits each. The error's place is their first part.
    /// so it is no item yet.
    /// something else has the spelling of the name that is being declared, and is not meant in silence: one more sentence says whose it is and how to mean it
    /// Something follows the body of `(x : A) × …` in the same expression. The error's place is what follows.
    /// spelled as the text has it
    /// step of the build carried, and that lacks names which the asker could see. So antt cannot tell whether the name is there. The error's place is the start of the text of the module that asked.
    /// stuck, and no text can write its name. It is not refused if each such constant is a field of the body whose type has one element at most. The error's place is the first such definition's name after `unfold`, or the name that led to it. `opened`: the
    /// Syntax that a `use` line brought stands in a pattern.
    /// that a host builds does.)
    /// that an `open` line which was refused would have brought, with its fixity. The place is that name's first part, or the whole section of it. (The session keeps such a note's words alone: a caller of the scope checker
    /// that of another function of its `mutual` block
    /// that this check was not handed. The line may be sound.
    /// the `package.` that a text may have in front.
    /// the block of the file at which that path begins; none: it is another file's
    /// the block's `unfolding` line
    /// the block's path from the place
    /// The body of `shown`, a `pub` definition that other modules can unfold, of another function of its `mutual` block, or of a `pub` definition that its line opens, names private things that do not unfold there. A print of it in
    /// The bound of a level parameter holds a blank, or is larger than a level may be written.
    /// the built-in axiom module exports it
    /// the built-in axiom module has it, and is not open
    /// The check of a module asked another module for a name or for its levels, or went through its table, or looked for a module under a library. Of that module or library this check has at most what a lower
    /// the definition in whose body `item` stands, where the refused text does not name `item` itself: other modules can unfold that definition, so they see its body too. (Another function
    /// the explicit argument of this number, from 1, stands nowhere in it, or in implicit places alone
    /// The expression ends where an operand is to begin. The error's place is its end.
    /// The fields below an `open` line of a record's body cannot be read, since what the line brings was not found ahead of them, though the record's own run gets past the line; or that run finds another record. The error's place is the `*`, or a listed operator.
    /// the file declares it below
    /// the first name is a hole or a blank, which has no type to project from
    /// The first name of a dotted name is an item of this file that has members, and the name of a module that a line brings in too.
    /// the first name of the refused path
    /// the first name, `field`, is a field that a `*` brings, which yields to the library or module of that name; `rest` follows its dot
    /// the first name, `part`, is the last part of an operator in scope; `rest` follows its dot
    /// the front end that handed the term over binds it and refuses its use
    /// the function's own
    /// the glob's path, from a library's name on
    /// The head of an application in a pattern is a name that is no constructor's.
    /// The head of an application in a pattern is neither a name nor a constructor.
    /// the item. (A private type of the `mutual` block that is being declared is held by its spelling alone: it is no item yet.)
    /// the leaf came as data: it is to be given as `LeafForm::Module`
    /// the leaf is marked `syntax`
    /// The leaf is written: this line brings the module. `item`: the line for an item of the same name inside a child module; it is not checked that there is one.
    /// the left side of `←`, where it is a bare name
    /// The left side of a case of an `elim` is no constructor applied to patterns, nor a name or a blank after the first case.
    /// the left side of one `←`
    /// the library has a child module of that name, which no `mod` line of the text declares: the host gives it
    /// The line asks for a name, and the module exports syntax of that spelling and no name.
    /// The line asks for syntax of a module that exports none.
    /// The line asks for syntax that the module does not export. `has`: what it does export, at least one.
    /// The line asks for syntax, and the module exports an ordinary name of that spelling.
    /// the line at which that block was last opened again
    /// the line is marked `pub`
    /// the line is marked `unfoldable`
    /// the line that brings it; none if it, or a block on the way, lacks `pub`
    /// the line that would bring it
    /// the loader found the path in the text, and could not fetch a module on the way, or this file may not name it
    /// The match that this finding refuses, if the finding is a refusal by the compiler of matches ([`super::Matter::of_a_match`]); otherwise `None`.
    /// the member is a constructor
    /// the member itself
    /// the module brings it in
    /// the module has a row of that spelling, which this importer does not see
    /// The module has no such name that the importer can name. `refused`: the sentence's first part, which says so. `glob`: the name is `*`, on a `use` line and not on a line that
    /// the module is `Prim`
    /// the module is a named block that is still open, and declares the name below
    /// the module is a named block that is still open, and the name is being declared
    /// the module is a named block, which has a row of that spelling with no `pub`
    /// the module of a native extension that is enabled has it, and is not open
    /// The module that the line takes the leaf from: the part of the path that the loader found as a module. It was had, so it has a whole name. Spelled as the line names it, without
    /// The module whose table the walk had come to: `taken_from`, or one that it reached from there through rows that denote modules. It has a whole name, and is spelled by it, with any escape that it needs.
    /// the module whose whole path it begins with
    /// the module, as the file names it; of several, the first in the alphabet
    /// the module, which was had: it has a whole name, and is spelled by it, with any escape that it needs
    /// the name as written
    /// The name at which the walk stood: the step of `path` that this table was asked for. Or, once the path has gone on behind an item of the table to a member of it that was found
    /// the name is a field, used inside its record's body: among the fields
    /// the name is a parameter of a `mod _` block: in that block
    /// the name is imported: only in the module that declares it
    /// the name is the word of an option of this tactic's call, and the option wants a numeral after it: a remark says so
    /// the name of a definition that antt derives for a data type, whether or not this type has it
    /// The name that a host's `open` gives a field is that of a variable which the host lends, and which would hide it.
    /// The name that an `open` line gives a field is that of a variable in scope, which would hide it.
    /// the name that is meant
    /// the name that it is to get here
    /// The name that the line gives the syntax here has not the shape of a name of syntax.
    /// the name that the module offers which is spelled most like the one written, or a path into a module below it, `Foo.a` for `Foo-a` or `Foo_a`
    /// the name that they would share
    /// the name, with its escape if it needs one
    /// The native extensions that the project file names cannot be enabled. The error has no place in a text.
    /// The numeral after an option of a tactic is above `most`.
    /// the one name at hand that is strictly nearest (`crate::nearest`), or a path into a module, `Foo.a` for `Foo-a` or `Foo_a`
    /// the one that an earlier line brought, spelled behind a name under which the file can write its module
    /// the one that this line brings, spelled so too
    /// the operator, by its spelling
    /// the parameters and the type of a `data` or `record` declaration
    /// The path ends `head.member`, where `head`, which is `leaf.name`, is a row that denotes no module, and no row can be made for `member`. (`member` has a whole name where it is a
    /// The path goes on behind `leaf.name`, which several constructors of the table share.
    /// the path goes on behind `name`, which may be a file that no `mod` line of `module` declares
    /// The path of a `use` line among declarations begins with the whole path of the file's own module.
    /// the pattern gives it other arguments than its explicit ones, which are so many
    /// The scope that a front end gives with a term opens a value that no `open` submitted to the entry has shown to be of that record.
    /// the sentence goes on with how the path is to begin.
    /// The signature of `declared`, which is `pub`, names private things. The error's place is the first such name, or the name that led to it. `private`: the things,
    /// the signature of a function that is being defined binds it, and a signature's names do not reach the clauses
    /// the text has a part of that name
    /// the things, each once; of a `mutual` block, those that count for one `pub` member. A private constructor is told as its type.
    /// the whole of it
    /// the whole of it
    /// The whole path of the file's own module is followed by `name`, which the module has not declared so far.
    /// the word itself
    /// The words that a front end gives as a comment on a group hold a character that no text of antt's may hold.
    /// they come with two fixities; `None`: with none declared
    /// this file declares the name: in the block that declares it
    /// Two constructors may share a spelling only if the order of the lines decides nothing between them.
    /// Two constructors of a `mutual` block's data types have one name.
    /// Two infix or postfix operators begin with the same part after their first argument, and do not have one fixity. The error's place is the part.
    /// Two lines with `..` name modules that do not take the same parameters. The error's place is the second module's path.
    /// Two operators of one level stand side by side, and their associativity gives no reading. The error's place is the later one's first part, or the whole section of it.
    /// Two prefix operators begin with the same part, and do not have one level. The error's place is the part.
    /// under the name of a child has a code of its own: `import-under-the-name-of-a-child`.)
    /// What `unfolding K = (f, g)` declares is named in a term or in a tactic's list.
    /// What a `use` line gives to a module is read as an operator's application.
    /// What is put after the finding's words, from the blank or the semicolon on.
    /// What other modules see of `declared`, which is `pub`, names `hidden` once antt has filled in what the text leaves out, and they cannot unfold it.
    /// what stands before its last dot
    /// what stands behind that dot
    /// what stands behind that path
    /// What stands in the brackets of a pattern, or after `{x =`, is no sequence of names and brackets: an arrow or a binder, say.
    /// What stands left of an infix or a postfix operator is an application of an operator that binds looser than this one takes on its left. The error's place is this operator's first part, or the whole section of it.
    /// what the leaf is to bring, where its form says so: that of `use a.b` brings a module; one in a list, and an item of a
    /// what the line writes behind that, which may go on through rows: `Nat.add` in `from lib use Nat.add`. It has no whole name: see `name`.
    /// what the name may have been meant to be: advice that may not bear on what was found
    /// Where an operand is to begin stands a name part that wants one before it. The error's place is the part.
    /// Where an operand is to begin stands the built-in `×`.
    /// where none is spelled nearly like it: some of the names that the module offers which begin as the one written does, the most alike first
    /// Where the line names its module. Of a line that a host gave: the place that the host gave for the module's name, or else for the line, by which the host knows which of its lines
    /// with the sign before it, it spells a part of an operator in scope: `≡ ⟨`
    /// written out, it matches this, which is no call of it
    Abbrev,
    Abbrev,
    Abbrev,
    ABlockHasIt { in_it: Box<InABlock> },
    ABlockHasOne { in_it: Box<InABlock> },
    ABlockHidesIt {
    AChildModuleIsSoNamed {
    ACommaEndsABinder,
    AConstructor {
    AConstructor,
    AddALine { add: Box<crate::message::Import> },
    AddALine { add: Box<crate::message::Import> },
    ADeclaration,
    ADefinitionHasTheName,
    ADerivedName,
    AFieldOfAStar { field: NamedItem, rest: NamedItem },
    AHoleOrABlank,
    ALabelBeforeAs { binder: NamedItem },
    ALaterPart { part: NamedItem },
    ALetHasNoClauses,
    AListAsksForIt,
    AlreadyANameOfThisModule = "already-a-name-of-this-module" {
    AmbiguousInAModule = "ambiguous-in-a-module" { written: NamedItem, module: Box<NamedModule>, declarations: usize },
    AmbiguousOperator = "ambiguous-operator" { candidates: Vec<NamedItem> },
    AModLine,
    AModLineDeclaresAChild,
    AModule { name: NamedItem },
    AModule,
    AModule,
    AModuleBarsIt { bars: Box<crate::message::NotHad> },
    AModuleBrought {
    AModuleHasIt {
    AModuleHasOne { not_brought: NotBrought },
    AModuleOfANamedModule {
    AmongTheFields,
    ANamedBlock,
    ANamedBlock,
    ANativeModuleHasIt {
    AnItem,
    AnOpenerOfAnotherLanguage,
    AnotherOfTheFile { name: NamedItem },
    ApplicationAsAnArgument = "application-of-an-operator-as-an-argument" {
    APubUseLinePassesOnAConstructor,
    ArgumentPlaceOfAnOperatorIsEmpty = "argument-place-of-an-operator-is-empty" {
    ArgumentsOfAModuleAreNoList = "arguments-of-a-module-are-no-list",
    AsData,
    AskedOfAPartThatLacksNames = "asked-of-a-part-that-lacks-names" { module: Box<NamedModule> },
    AskedToReadFromNoPlaceInTheBody = "asked-to-read-from-no-place-in-the-body" { from: usize },
    ATailReachesAsFarRightAsItCan,
    AtItsPlaceAmongTheArguments {
    AtomicExpressionExpected = "atomic-expression-expected",
    AUseLineBringsAModuleUnderIt,
    AUseLineBringsIt,
    AxiomInAMutualBlock = "axiom-in-a-mutual-block",
    AxiomIsBroughtInAs { alias: NamedItem },
    AxiomIsNotOpen { add: crate::message::Import },
    AxiomWithClauses = "axiom-with-clauses" { axiom: NamedItem },
    BeginAlike { names: Vec<NamedItem> },
    BeingDeclared,
    BeingDeclared,
    BelongsToTheAxiomModule {
    Bind,
    Binding,
    BlankLevelForAModule = "blank-level-for-a-module",
    BlockIsAppliedInsideItself = "block-is-applied-inside-itself" { module: NamedModule },
    BlockShowsNothingToApply = "block-shows-nothing-to-apply" { module: NamedModule },
    BlockTakesMoreThanItPassesOn = "block-takes-more-than-it-passes-on" { name: NamedItem },
    BlockTakesNoTerms = "block-takes-no-terms" { module: NamedModule },
    Both,
    BoundByTheSignature {
    BoundOfALevelParameter = "bound-of-a-level-parameter" { name: NamedItem },
    BoundTwice = "bound-twice" { name: NamedItem, in_one: BindsTogether },
    BoundVariableInAPattern = "bound-variable-in-a-pattern",
    BracesBeginAnOperand = "argument-in-braces-begins-an-operand",
    Brought {
    BroughtIn,
    BroughtInAs { name: NamedItem },
    BroughtUnderAnotherName {
    BroughtWithItsModuleSoNamed { name: NamedItem },
    BroughtWithoutItsModule { name: NamedItem },
    BuiltIn { word: NamedItem },
    Bundle,
    Bundle,
    BundleAsATerm = "bundle-as-a-term" { bundle: NamedItem },
    ByItsWholePath,
    ByTheNameOfTheModule { name: NamedItem },
    CannotBeHeld,
    CannotBeUnfoldedHere = "cannot-be-unfolded-here" {
    CannotContinueTheExpression = "cannot-continue-the-expression",
    CannotNameSyntax = "cannot-name-syntax" {
    CatchAllNamedLikeAConstructor = "catch-all-named-like-a-constructor" {
    CheckedFileOfALowerStepCannotBeUsed = "checked-file-of-a-lower-step-cannot-be-used" {
    ChildAppliedUnderItsName = "child-applied-under-its-name",
    ClauseOfAWhereBlockBeforeItsSignature = "clause-of-a-where-block-before-its-signature",
    CofibrationWhereADimensionIsRead = "cofibration-where-a-dimension-is-read" { name: NamedItem },
    ColonSetTight { written: NamedItem },
    CommentThatNoPrintCouldHold = "comment-that-no-print-could-hold" {
    ComponentOfATuplePatternIsNoPattern = "component-of-a-tuple-pattern-is-no-pattern",
    const LETTERS: [&str; 6] = [" x", " y", " z", " w", " v", " u"];
    ConstructorApplicationExpected = "constructor-application-expected",
    ConstructorDeclaredTwice = "constructor-declared-twice" { constructor: NamedItem },
    ConstructorExpectedAtTheHead = "constructor-expected-at-the-head-of-a-pattern",
    ConstructorHasNoMembers = "constructor-has-no-members" {
    ConstructorNotPassedOn,
    ConstructorWhereNamesAreBound = "constructor-where-names-are-bound" {
    CutByAnArrow {
    DataType {
    DataType,
    DeclarationHidesALibrary = "declaration-hides-a-library" { what: Box<HidesALibrary> },
    DeclaredAlreadyInThisBlock = "declared-already-in-this-block" { name: NamedItem },
    DeclaredAlreadyInThisGroup = "declared-already-in-this-group" { name: NamedItem },
    DeclaredButNotDefined = "declared-but-not-defined" {
    DeclaredFurtherDown { line: u64 },
    DeclaredTwiceInAMutualBlock = "declared-twice-in-a-mutual-block" { constructor: NamedItem },
    Definition,
    DefinitionIsNoPattern = "definition-is-no-pattern" { definition: NamedItem, why: Box<NoPattern> },
    Derived,
    DidYouMean {
    DidYouMean { name: NamedItem },
    EndsAnOperator { part: NamedItem, rest: NamedItem },
    EndsAtAModule = "use-line-for-an-item-ends-at-a-module" {
    EndsAtNoModule = "use-line-for-a-module-ends-at-no-module" {
    EndsInNoItem = "use-path-ends-in-no-item" {
    EntryOfInstancesIsGivenArguments = "entry-of-instances-is-given-arguments",
    EntryOfInstancesIsNoInstance = "entry-of-instances-is-no-instance",
    FieldNamedLikeAParameterOfItsRecord = "field-named-like-a-parameter-of-its-record" { name: NamedItem },
    FieldOfARecord,
    FieldStandsTwiceInAPattern = "field-stands-twice-in-a-pattern" { field: NamedItem },
    FieldStandsTwiceInARecordType = "field-stands-twice-in-a-record-type" { field: NamedItem },
    FirstPartSharedButNotAFixity = "first-name-part-shared-but-not-a-fixity" {
    FirstPartSharedButNotALevel = "first-name-part-shared-but-not-a-level" {
    Fixities {
    FixityOfAModuleBlockDeclaredOutside = "fixity-of-a-module-block-declared-outside" { name: NamedItem },
    FixityOfAParameterOfAnEnclosingBlock = "fixity-of-a-parameter-of-an-enclosing-block" { parameter: NamedItem },
    FixityOfASharedConstructor = "fixity-of-a-shared-constructor" {
    FixityOfNoFieldOfTheRecord = "fixity-of-no-field-of-the-record" { name: NamedItem },
    FixityOfNoOperator = "fixity-of-no-operator" { name: NamedItem },
    FixityOfWhatIsNotDeclaredHere = "fixity-of-what-is-not-declared-here" { name: NamedItem },
    FixityOfWhatTheBlockDoesNotDeclare = "fixity-of-what-the-block-does-not-declare" { name: NamedItem },
    FixityTwiceInABlock = "fixity-twice-in-a-block" {
    fn add_it(&self, to: &mut Wording) {
    fn is_shown(&self, to: &mut Wording) {
    fn itself(&self, to: &mut Wording) {
    fn say(&self, to: &mut Wording) {
    fn say(&self, to: &mut Wording) {
    fn whose(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    for (item, by) in far {
    for letter in LETTERS.iter().cycle().take(places) {
    FromAGoal {
    FurtherDownInTheBlock { line: u64 },
    Generated,
    GiveItAsAModule,
    GlobAmongDeclarations = "glob-among-declarations",
    GlobWithAnAlias = "glob-with-an-alias",
    GluedPunctuation {
    GoesOnBehindADoBlock = "goes-on-behind-a-do-block",
    HandedOverUnderTheKey,
    Header,
    HeldMessage, NamePart, NamedItem, NamedModule, NotYet, Quoted, ShownTerm, Worded, Wording,
    Hidden { bound: NamedItem, nearer: Place },
    HiddenInWhatIsShown = "hidden-name-in-what-other-modules-see" {
    HypothesisPattern,
    HypothesisPatternAsAnArgument = "hypothesis-pattern-as-an-argument",
    HypothesisPatternInATuple = "hypothesis-pattern-in-a-tuple",
    HypothesisPatternOfAnotherForm = "hypothesis-pattern-of-another-form",
    if !items.is_empty() {
    if !matches!(of_is, OwnerOfMembers::Record) {
    if first.text().contains('.') {
    if let Some((last, others)) = items.split_last() {
    ImplicitPatternOfAnotherForm = "implicit-pattern-of-another-form",
    ImportRefused = "import-refused" {
    ImportsClash = "imports-clash" {
    InAWhereBlock {
    InItsModuleBlock,
    InItsOwn {
    InItsOwnFields { record: NamedItem },
    InstanceArgumentWithNoValue = "instance-argument-with-no-value",
    InstancesAroundImplicitBinders = "instances-around-implicit-binders" {
    InstancesInAList = "instances-in-a-list" { set: NamedItem },
    InTheBlockOfTheOpenLine,
    InTheModuleThatDeclaresIt,
    ItemInAPattern = "item-in-a-pattern",
    items.len() <= 1
    ItsDataType,
    ItsOwn,
    KeptByABlock,
    Lambda,
    LastNameOfAModule {
    LeafIsAMemberBesideABlock = "leaf-is-a-member-beside-a-block" { name: NamedItem, of: Box<NamedItem> },
    Leaves { argument: u32 },
    Left,
    LeftBindsLooser = "expression-on-the-left-binds-looser" {
    LeftHandSide,
    LeftOfABind,
    LeftSideOfACaseIsNoConstructor = "left-side-of-a-case-is-no-constructor" {
    LeftSideOfAClauseOfAnotherForm = "left-side-of-a-clause-of-another-form",
    LentAs,
    LentBehindNoName = "lent-behind-no-name" { under: NamedItem },
    LentGlobalIsNoRow = "lent-global-is-no-row" { under: NamedItem },
    LentNameIsAMemberToo = "lent-name-is-a-member-too" { written: NamedItem, owner: NamedItem },
    LentUnderNoCanonicalSpelling = "lent-under-no-canonical-spelling" {
    LentVariableIsANamePart = "lent-variable-is-a-name-part" { variable: NamedItem, operator: NamedItem },
    LentWithTwoFixities = "lent-with-two-fixities" {
    let behind = |to: &mut Wording, name| {
    let mut far = (items.iter()).filter_map(|it| Some((&it.item, it.through.as_ref()?)));
    let mut more = false;
    let places = antt_text::atoms::holes(operator.spelled());
    let Some((item, by)) = far.next() else {
    let the = if unfolds { "the one for " } else { "" };
    LevelArgumentsInAPattern = "level-arguments-in-a-pattern",
    LevelForAModuleIsTooLarge = "level-for-a-module-is-too-large",
    LevelParameterAlreadyInScope = "level-parameter-already-in-scope" { name: NamedItem },
    LevelParameterAsATerm = "level-parameter-as-a-term" { name: NamedItem },
    LevelParameterBoundAgain = "level-parameter-bound-again" { name: NamedItem },
    LevelsReachNoModule = "levels-reach-no-module",
    LineBeginsAtABlockBelow = "line-begins-at-a-block-below" { line: u64 },
    List,
    ListOfATacticInSquareBrackets = "list-of-a-tactic-in-square-brackets",
    LooserPrefixAsAnOperand = "looser-prefix-operator-as-an-operand" {
    LooserSectionAsAnOperand = "looser-section-as-an-operand" {
    MarkedUnfoldableAndUnfoldsAlready = "marked-unfoldable-and-unfolds-already" { definition: NamedItem },
    MarkOfAPrivateItem,
    MarkOfWhatIsOutOfReach,
    MarkOnAMemberOfAMutualBlock = "mark-on-a-member-of-a-mutual-block" { mark: MarkOfABody },
    MarkOnAMutualBlockOfDataTypes = "mark-on-a-mutual-block-of-data-types" { word: WordOfABody },
    MarkOnAUseAmongDeclarations = "mark-on-a-use-among-declarations",
    match items {
    match of_is {
    MatchesMore { matched: ShownTerm },
    MatchHypothesisNamedInAClause = "match-hypothesis-named-in-a-clause" {
    MatchHypothesisOnANestedPattern = "match-hypothesis-on-a-nested-pattern" {
    MatchNameBoundTwice = "match-name-bound-twice" {
    MayBeAWholePath { path: Box<WholePath> },
    member: &NamedItem,
    Module,
    ModuleBarsAPath = "module-bars-a-path" {
    ModuleBlockDeclaresNothing = "module-block-declares-nothing",
    ModuleCouldNotBeLoaded = "module-could-not-be-loaded" { module: Box<NamedModule>, why: Box<NotYet> },
    ModuleHasAnotherName = "module-is-brought-in-under-another-name" {
    ModuleIsAppliedAlready = "module-is-applied-already" { module: NamedModule },
    ModuleOfALowerStepCheckedAgain = "module-of-a-lower-step-checked-again" {
    ModulePassedOnAmongDeclarations = "module-passed-on-among-declarations",
    ModulesNameNamesAnother = "module-under-the-name-of-another-module" {
    ModuleTakesNoTerms = "module-takes-no-terms" { module: NamedModule },
    MoreThanNumbersOnAHostsLine = "more-than-numbers-on-a-hosts-line",
    MountOfTheProjectRefused = "mount-of-the-project-refused" { why: Box<NotYet> },
    Mutual,
    MutualBlockMarkedUnfoldableAndUnfoldsAlready = "mutual-block-marked-unfoldable-and-unfolds-already",
    MutualBlockOfDataAndDefinitions = "mutual-block-of-data-and-definitions" { first_function: NamedItem },
    MutualBlockOnlyNeedsSplitting = "mutual-block-only-needs-splitting" {
    NameAsSyntax = "name-brought-in-as-syntax" { leaf: Box<Leaf> },
    NameBeginsSyntax = "name-begins-syntax" {
    NameBeingDeclaredInAPattern = "name-being-declared-in-a-pattern",
    NamedBlockInAPluginsLibrary = "named-block-in-a-plugins-library",
    NamedLikeAParameterOfAnEnclosingBlock = "named-like-a-parameter-of-an-enclosing-block" {
    NamedSoElsewhere,
    NamedToUnfoldIsNoDefinition = "named-to-unfold-is-no-definition" {
    NamedToUnfoldIsNoDefinitionOfItsModule = "named-to-unfold-is-no-definition-of-its-module" {
    NamedToUnfoldIsPrivate = "named-to-unfold-is-private" {
    NamedToUnfoldIsWrittenLikeAMember = "named-to-unfold-is-written-like-a-member" {
    NamedTwiceToUnfold = "named-twice-to-unfold" { name: NamedItem, after: UnfoldWord },
    NameInABlockIsAMembers = "name-in-a-block-is-a-members" { name: NamedItem, of: Box<NamedItem> },
    NameIsAModule = "name-is-a-module" {
    NameOfAUseIsABlocks = "name-of-a-use-is-a-blocks" { name: NamedItem },
    NameOfAUseIsBoundHere = "name-of-a-use-is-bound-here" { name: NamedItem },
    NamePartCannotBeBound = "name-part-cannot-be-bound" { name: NamedItem },
    NamePartIsANameToo = "name-part-is-a-name-too" {
    NamePartOfAConstructorReadAsAVariable = "name-part-of-a-constructor-read-as-a-variable" {
    NamePartOfAnOperatorNotBrought {
    NameRefused = "name-refused" { why: Box<WhyNoName> },
    NativeExtensionsOfTheProjectRefused = "native-extensions-of-the-project-refused" { why: Box<NotYet> },
    NestedAction,
    NestedActionCannotBeLifted = "nested-action-cannot-be-lifted",
    NestedActionInAPattern = "nested-action-in-a-pattern",
    NestedActionWhereTheArrowIsAName = "nested-action-where-the-arrow-is-a-name",
    NestedActionWithNoDoBlock = "nested-action-with-no-do-block",
    NoAbbrevByItself,
    NoConnective = "no-connective" {
    NoConstructor,
    NoConstructorForACase,
    NoField,
    NoFixityInScope = "operator-with-no-fixity-in-scope" {
    NoLevelOfTheModuleLine = "no-level-of-the-module-line" { name: NamedItem },
    NoMember,
    NoMember,
    NoModLine { module: NamedModule, name: NamedItem },
    Non,
    NoneInScope,
    NoOperatorForADoBlock = "no-operator-for-a-do-block" {
    NoOperatorMatches = "no-operator-matches",
    NoOptionOfThisTactic {
    NoPlaceToReadATerm = "no-place-to-read-a-term" {
    NoSuchCofibration = "no-such-cofibration" { name: NamedItem },
    NoSuchDimension = "no-such-dimension" { name: NamedItem },
    NoSuchExtension,
    NoSuchMember = "no-such-member" {
    NoSuchName = "module-has-no-such-name" {
    NoSuchNameBehindAModule = "module-has-no-such-name-for-a-term" {
    NoSuchSyntax = "module-has-no-such-syntax" {
    NoSyntax = "module-has-no-syntax" { leaf: Box<Leaf> },
    NoTailHelperAtThePosition = "no-tail-helper-at-the-position" {
    NotALevel = "not-a-level" {
    NotAPattern = "not-a-pattern",
    NotAUsableName = "not-a-usable-name" {
    NotForAMutualBlock = "not-for-a-mutual-block" { what: NotInAMutualBlock },
    NotForAWhereBlock = "not-for-a-where-block",
    NothingAbove,
    NothingBeforeTheDotIsInScope = "nothing-before-the-dot-is-in-scope" { what: Box<NothingBeforeTheDot> },
    NothingMoreIsKnown,
    NotInScope = "not-in-scope" { what: Box<NotInScope> },
    Nowhere,
    NumberOfAnOptionTooLarge = "number-of-an-option-too-large" { option: NamedItem, most: u64 },
    NumeralInAPattern = "numeral-in-a-pattern",
    OfAFunctionOfItsMutualBlock,
    OfAnotherType { its: ShownTerm, matched: ShownTerm },
    OfNoModule { path: NamedItem },
    OfPrim { hint: PrimHint },
    OfTheModuleAtHand {
    OneLevelSideBySide = "operators-of-one-level-side-by-side" {
    OneType { data_type: NamedItem },
    OnTheLeft {
    Open,
    OpenedAndLent = "opened-and-lent" { name: NamedItem },
    OpenedFieldIsAPath = "opened-field-is-a-path" {
    OpenedFurtherDown { line: u64 },
    OpenedNameIsALentVariable = "opened-name-is-a-lent-variable" { name: NamedItem },
    OpenedNameIsAVariable = "opened-name-is-a-variable" { name: NamedItem },
    OpenedNameIsBeingDeclared = "opened-name-is-being-declared" { name: NamedItem },
    OpenedTwice = "opened-twice" { name: NamedItem },
    OperandMissingAtTheEnd = "operand-missing-at-the-end",
    OperandMissingBeforeAPart = "operand-missing-before-a-name-part" {
    OperandMissingBeforeTimes = "operand-missing-before-times",
    OperatorOfARefusedOpen = "not-checked-for-an-operator-of-a-refused-open" { operator: NamedItem },
    OptionOfATacticTwice = "option-of-a-tactic-twice" {
    OptionOrArgument = "option-or-argument" { tactic: NamedItem, option: NamedItem },
    OutsideTheUseInHand = "outside-the-use-in-hand" {
    OwnItemHidesAModule = "own-item-hides-a-module" {
    OwnPathNamesNothingDeclared = "own-path-names-nothing-declared" { written: NamedItem, name: NamedItem, why: NotDeclaredSoFar },
    ParameterOfADataDeclaration,
    ParameterOfAnInnerBlock,
    ParameterOfARecord,
    PartCannotStandHere = "name-part-cannot-stand-here" {
    PartExpectedToContinue = "name-part-expected-to-continue-an-operator" {
    PartFromALowerStepCannotBeUsed = "part-from-a-lower-step-cannot-be-used" {
    PartOf { operator: Box<NamedItem> },
    PassedOnAtLevelsThatAreNotGiven = "passed-on-at-levels-that-are-not-given" { name: NamedItem },
    PassedOver {
    PathBeginsAtABlockBelow = "path-begins-at-a-block-below" {
    PathGoesOnBehindAMember = "path-goes-on-behind-a-member" { written: NamedItem, item: NamedItem },
    PathGoesToAChildThatIsNotInReach = "path-goes-to-a-child-that-is-not-in-reach" { written: NamedItem, definition: NamedItem, labels: Box<NamedItem>, module: Box<NamedModule> },
    PathOfAUseLeadsToNoModule = "path-of-a-use-leads-to-no-module" { path: NamedItem },
    Pattern,
    PatternExpected = "pattern-expected",
    PatternOfALambdaOrALet,
    PatternOfALambdaOrALetOfAnotherForm = "pattern-of-a-lambda-or-a-let-of-another-form",
    PatternOfARecordWithPrivateFields = "pattern-of-a-record-with-private-fields" {
    PerhapsABindersDot,
    PlugInDoesNotFill = "plug-in-does-not-fill" {
    PluginGivesATacticOfATakenName = "plug-in-gives-a-tactic-of-a-taken-name" {
    PlugInSwappedTheGroup = "plug-in-swapped-the-group" {
    PrimIsThePrelude,
    PrivateField = "private-field" {
    PrivateInAPublicSignature = "private-name-in-a-pub-signature" {
    PrivateInAShownBody = "private-name-in-a-body-that-other-modules-can-unfold" {
    PrivateIsNotPassedOn = "pub-use-of-what-is-private" {
    PrivateModuleIsNotPassedOn = "private-module-is-not-passed-on" { module: NamedModule },
    PrivateTo { module: NamedModule },
    pub add: crate::message::Import,
    pub add: Option<crate::message::Import>,
    pub also: Option<NotMeantEither>,
    pub assoc: Assoc,
    pub before: NamedItem,
    pub begin: NamedItem,
    pub begins_at: Option<NamedItem>,
    pub block: NamedItem,
    pub by_a_part: bool,
    pub came: Came,
    pub first: NamedItem,
    pub first: NamedItem,
    pub fixity: Option<Fixity>,
    pub further: FurtherOfADottedName,
    pub glob: NamedItem,
    pub goes_on: bool,
    pub guess: Option<Guess>,
    pub in_a_block: bool,
    pub is: NamedItem,
    pub item: NamedItem,
    pub item: NamedItem,
    pub kind: OwnerKind,
    pub last: NamedItem,
    pub level: u32,
    pub marks: MarksThatShow,
    pub module: NamedItem,
    pub module: NamedModule,
    pub module: NamedModule,
    pub module_at: crate::span::Span,
    pub name: NamedItem,
    pub name: NamedItem,
    pub name: NamedItem,
    pub name: NamedItem,
    pub name: NamedItem,
    pub name: NamedItem,
    pub operator: NamedItem,
    pub option_of: Option<NamedItem>,
    pub part_at: Option<u64>,
    pub path: NamedItem,
    pub public: bool,
    pub renamed: Option<NamedItem>,
    pub rest: NamedItem,
    pub stood_in: NamedModule,
    pub syntax: bool,
    pub taken_from: NamedModule,
    pub takes_parameters: bool,
    pub through: Option<NamedItem>,
    pub to_bring: Option<ToBring>,
    pub under: NamedItem,
    pub under: NamedItem,
    pub unfoldable: bool,
    pub was: NamedItem,
    pub why: Unbound,
    pub why: WhyTheyClash,
    pub write: PastWhatHidesIt,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    PublicOpenOfAPrivateField = "public-open-of-a-private-field" { field: NamedItem },
    PublicRulesetWithAPrivateMember = "public-ruleset-with-a-private-member" {
    PubLineInABlockGivesArguments = "pub-line-in-a-block-gives-arguments",
    QuotedTextInAPattern = "quoted-text-in-a-pattern",
    ReadAsOneName {
    Record,
    Record,
    Record,
    Record,
    RecordHasNoFieldThatAHostOpens = "record-has-no-field-that-a-host-opens" { record: NamedItem, field: NamedItem },
    RecordOfAnOpenedFieldIsNotTold = "record-of-an-opened-field-is-not-told",
    RecordOfAnOpenIsNotTold = "record-of-an-open-is-not-told" { operator: NamedItem },
    RecordValueWithPrivateFields = "record-value-with-private-fields" {
    RedeclaresAParameterOfTheModule = "redeclares-a-parameter-of-the-module" { name: NamedItem },
    RefusedByTheHost {
    RefusedInALowerStep = "refused-in-a-lower-step",
    RestInARecordsValue = "rest-in-a-records-value",
    RestrictionBeginsAnOperand = "restriction-begins-an-operand",
    Right,
    Ruleset,
    ScopeOpensWhatNoOpenHasShown = "scope-opens-what-no-open-has-shown",
    SecondUnfoldingLine = "second-unfolding-line",
    SectionAsAnArgument = "section-as-an-argument" { operator: NamedItem },
    SectionAsAPattern = "section-as-a-pattern",
    SectionFillsAnInnerPlace = "section-fills-an-inner-place" { operator: NamedItem },
    SectionNeedsAnOperandOnItsLeft = "section-needs-an-operand-on-its-left" { operator: NamedItem },
    Sequence,
    SetApartFromItsOperator {
    SetUnderParameters = "set-under-parameters" {
    SigmaBinder,
    SigmaBinderAfterAnOperand = "sigma-binder-after-an-operand",
    SigmaTypeAsATighterOperand = "sigma-type-as-an-operand-that-binds-tighter" {
    Signature,
    SignOfLevelsAsALevelParameter = "sign-of-levels-as-a-level-parameter" { name: Quoted },
    SomethingAfterTheBodyOfASigmaType = "something-after-the-body-of-a-sigma-type",
    SomethingElse,
    SomethingElseHasTheName,
    Stops { at: ShownTerm },
    StopsAtALiteral { at: ShownTerm },
    SyntaxAsAName = "syntax-brought-in-as-a-name" { leaf: Box<Leaf> },
    SyntaxInAPattern = "syntax-in-a-pattern" { syntax: NamedItem },
    TacticThatTheFrontEndRefuses = "tactic-that-the-front-end-refuses" { tactic: NamedItem },
    TakenByTheBlockFurtherDown { line: u64 },
    Takes { arguments: u32 },
    Telescope,
    TermIntoAGroupOfAnotherEntry = "term-into-a-group-of-another-entry",
    ThatName,
    TheAxiomModuleHasIt { add: crate::message::Import },
    TheCoreTextsAbstraction {
    TheLibraryHasAChild,
    TheMember,
    ThePartBeginsAStatement,
    ThePartHidesAName {
    ThisName,
    ThroughAConstructor = "use-path-through-a-constructor" {
    ticked(to, by);
    ticked(to, item);
    ticked_part(to, first);
    to.name(operator);
    to.words(" (").words(the);
    to.words(" stands in the body of ");
    to.words(" was meant, write `(")
    to.words(": it is private to `")
    to.words("; if a variable ");
    to.words("`").name(item).words("`");
    to.words("`").name_part(part).words("`");
    to.words("`)");
    to.words(match may_be_abbreviations {
    to.words(match more {
    to: &mut Wording,
    Twice { matched: ShownTerm },
    TwoConstructorsOfOneTypeLent = "two-constructors-of-one-type-lent" { data_type: NamedItem, under: NamedItem },
    TwoDotsBelowTheHeader = "two-dots-below-the-header",
    TwoDotsForOtherParameters = "two-dots-for-other-parameters" { module: NamedModule, first: NamedModule },
    TwoThingsLentUnderOneName = "two-things-lent-under-one-name" { under: NamedItem },
    Type,
    UnderAChildsName = "import-under-the-name-of-a-child" {
    UnderATakenName = "import-under-a-name-that-is-taken" {
    UnderscoresForHoles { meant: NamedItem },
    Unfold,
    Unfoldable,
    Unfoldable,
    Unfoldable,
    UnfoldableModule = "unfoldable-use-of-a-module" {
    UnfoldableModuleBesideAnItem = "unfoldable-use-of-a-module-that-shares-its-name" {
    UnfoldableNoDefinition = "unfoldable-use-of-no-definition" { leaf: Box<Leaf> },
    UnfoldableNotFromHere = "unfoldable-use-of-what-does-not-unfold-here" { leaf: Box<Leaf> },
    UnfoldableOnAnAbbreviatedBlock = "unfoldable-on-an-abbreviated-block",
    UnfoldableOnAnAbbreviationWithNoLine = "unfoldable-on-an-abbreviation-with-no-line" { name: NamedItem },
    UnfoldableOnlyBelow = "unfoldable-use-of-what-unfolds-only-below" { leaf: Box<Leaf> },
    UnfoldedInItsOwnDeclaration,
    UnfoldInAShownBodyOpensMoreThanTheLine = "unfold-in-a-body-that-other-modules-can-unfold-opens-more-than-its-line" {
    Unfolding,
    Unfolding,
    UnfoldingLineOfAMember = "unfolding-line-of-a-member-of-a-mutual-block",
    UnfoldingLineOutOfPlace = "unfolding-line-out-of-place",
    UnfoldingLineUnderAnAxiom = "unfolding-line-under-an-axiom" { axiom: NamedItem },
    UnfoldingOfItself = "unfolding-of-itself" {
    UnfoldingOfNoDefinition = "unfolding-of-no-definition" { item: NamedItem },
    UnfoldingOfWhatDoesNotUnfoldHere = "unfolding-of-what-does-not-unfold-here" { definition: NamedItem },
    Use,
    UseOfTheFilesOwnPath = "use-of-the-files-own-path",
    UseWhatTheLeftWrites,
    VariableAppliedInAPattern = "variable-applied-in-a-pattern" { name: NamedItem, why: Box<NoConstructor> },
    VariableOfAHostPastTheNameTable = "variable-of-a-host-past-the-name-table" {
    WantsALine {
    WentOnWithoutAModule = "went-on-without-a-module" { module: Box<NamedModule>, why: Box<NotYet> },
    WhereFunctionDeclaresLevels = "where-function-declares-levels" { function: NamedItem },
    WhereFunctionNamedLikeAMemberOfTheGroup = "where-function-named-like-a-member-of-the-group" { function: NamedItem },
    WhereFunctionNamedLikeAVariable = "where-function-named-like-a-variable" {
    WhereFunctionNamedLikeTheFunctionAbove = "where-function-named-like-the-function-above" { function: NamedItem },
    WhereItIsDeclared,
    Write { write: Box<crate::message::Import>, item: Option<Box<crate::message::Import>> },
    Written,
    written: &NamedItem,
    WrittenSoElsewhere {
    WrongNumberOfLevelsForAModule = "wrong-number-of-levels-for-a-module" {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    });
    });
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    };
    };
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (`names.rs`), whose reasons are an enum of their own ([`super::names::WhyNoName`]), what antt finds of a plug-in's own call (`plugin.rs`), and a level parameter that is named by a sign of levels.
//! (`Scoper::import_item`); a dotted name of a term that leads into a module which has no such name; a dotted name that is all a module's path, that a module bars, before whose last dot nothing is in scope, or whose first name a declaration hides; a field that the file may not name; a name that is a row of the module's table already, whoever wants it again; and much of what it refuses of a declaration, a
//! [`Finding::UnfoldableModule`] and no matter.
//! `Scope`: what the scope checker finds. So far: most of what it finds at one leaf of a `use` line
//! `words_of_a_leaf`, `use_decl`): among it "`M` is a module: only a definition has a body to unfold …" of a path that is a module's whole path, which has the words of
//! a `mutual` block of `data` declarations and definitions; a mark `unfoldable` on what unfolds already; and what stops a module before its text is read, in place of a text
//! block, a fixity line, a pattern, a binder, a level, a dimension, a `do` block, a tactic's option, an `open` line or a name after `unfolding`, where the refusal leans on no path; a dotted name after `unfolding` or `unfold` that leads to what the file may not see, to what is no definition, or that is written like a member; and a name that nothing binds ([`NotInScope`]). And what the session finds, of this kind:
//! cannot be one (`check_usable_word`). And whatever is found of the line before its leaves are read (`import_line`,
//! four, in any of the ways that were tried, moved a frame that is paid once for each level of a nest (docs/elaborator/messages-as-data.md, section 6), and "this is not a pattern: …" is not to come both with and without matter. `open` also
//! rewords a refusal of a name that is declared already, "… ; open the field `as` another name", and that message has no matter.
//! STILL IN WORDS ALONE at a leaf: a new name that
//! STILL IN WORDS ALONE elsewhere: most of what else is said of a path, what is made of another file's words (`token::bad_part_message`, `habits::way`), and `not_checked_for`, which takes a piece of its sentence from its callers. So are
//! that there is not, or where its plug-in's tactics are entered after it. And all that the operator parser finds (`fixity.rs`), at the end; and, behind that, a name that a front end is refused
//! those of `seq_item` and `pat_paren`, of what is inlined into them (`tuple_pat_component`, `case`), of `pat_of_expr`, and "this is not a pattern: …" wherever it is said: a finding made in the first
/// ": it is private to `M` …": the end of a refusal of a name that `module` has and this file does not see.
/// "`a`", "`a` and `b`", "`a`, `b` and `c`"; and whether there is one alone.
/// `λx.x` is none.
/// A `pub` definition whose body other modules can come to see.
/// A binder that joins the parameters of the enclosing `mod _` blocks in one telescope.
/// A constructor of a module that a `use` line of the file names, and that no line brings in.
/// A declaration that cannot stand in a `mutual` block.
/// A dotted name `before.last`, where nothing that has members is named `before`. The three names are the author's text as it is written, `«` and `»` and all: it may be no qualified name at all, as
/// A dotted name that begins with a module's whole path, whose first name a declaration of the file hides. `name`, `first` and `rest` are the author's text as it is written.
/// A fixity as it is declared.
/// A line, or a leaf of one, that brings a module in under a name.
/// A mark that says something of a definition's body.
/// A name of a named block that the place does not stand in.
/// A name that nothing binds, and what antt knows of why: the clause "`x` is not in scope …".
/// A part of a declaration that is read before the declared name is in scope.
/// A place that binds names and matches nothing.
/// A word that says something of the bodies of a `mutual` block.
/// about the `unfold … in` that opens each item, and not about the item's name.
/// Advice where a system may have been meant as an argument, and was read as a restriction.
/// An example of `operator` applied in prefix form, and the backtick and the parenthesis that close it: the name, then a letter for each of its places, `◌⊢◌∶◌ x y z`. Past six places the
/// An item that a refusal of the rule on what other modules may see lists, with the definition through which they would meet it.
/// An operator, and the fixity that is in scope for it where it is written.
/// Appends how to write a variable spelled like `first`, an operator's first part. Nothing if `first` has a module before it: no variable has a dot.
/// How a host gave a variable with a term.
/// How an item of a module is written where the first name of the module's whole path is hidden.
/// How an operator associates.
/// How antt came by a line that imports.
/// How far antt had read one leaf of a `use` line when it found something: what the line says, and where the walk down the leaf's path stood.
/// How many names the advice on what comes next lists.
/// In whose body each of `items` stands, for those that the text which the error is about does not write itself: the end of a sentence, in brackets, or nothing. `unfolds`: the sentence is
/// letters begin anew: an argument may stand twice.
/// meant as a section, the note is the parser's `SlipOfForm`.)
/// Of two names that differ only in a hole for a `_`.
/// One way to write an item of a module that a `use` line of the file names, and whose table of exports has that item.
/// The first name of a refused `use` path is no name that such a path can begin with, and a glob of the same header brings it.
/// The kinds of thing that have members.
/// The marks by which other modules can unfold a definition.
/// The one by its name, or "each".
/// The word after which definitions are named that are to unfold.
/// The words of [`Finding::NoSuchMember`].
/// Two constructors that cannot be brought in under one name.
/// What a leaf is to bring, and nothing else.
/// What a name is that is written behind the name of a record or a data type, and a dot.
/// What a name that is not in scope may have been meant to be.
/// What an item is behind which a member was looked for.
/// What antt knows besides of a name that a module does not offer.
/// What else has the spelling of a name that the file is declaring, and is not meant where that name is refused.
/// What else is known of a dotted name `before.last`, where nothing that has members is named `before`.
/// What has made a name a row of a module's table: a line of the module's header, or a child that the library has.
/// What has members: a name can be written behind its name and a dot.
/// What in a `do` block stands for an application of an operator.
/// What is found.
/// What is said of a name that `Prim` does not export.
/// What is told of a dotted name `path.item` where `path` may be meant for the whole path of a module that is not to be had, or is that of the module at hand. It is advice: it stands behind
/// What the scope checker puts after what the operator parser has found: a likely cause. (An entry of the message's additions: [`crate::matter::Added::NotedByTheScopeChecker`]. Where the text may have been
/// What to do about a leaf that is to bring an item and whose path ends at a module.
/// What to do about a name that a signature binds, so that a clause can write it.
/// What wants a name that is a row of the module's table already.
/// what was found.
/// What would have to be marked `pub` for a member of a `pub` set.
/// Where a fixity could be declared for an operator that has none in scope (`fixity::Declarable`).
/// Where names are bound together, so that they must differ.
/// Whose `where` block hides a function.
/// Why `head.member` at the end of a `use` path is no item.
/// Why a definition at the head of a pattern is none.
/// Why a module's own path does not name something.
/// Why a name in a pattern is no constructor.
/// Why nothing binds a name, as far as antt can tell. Each is a fact about what is declared, brought in or at hand, and no guess at a spelling.
/// Why two constructors cannot share a name.
fn applied_prefix(to: &mut Wording, operator: &NamedItem) {
fn each_of(to: &mut Wording, items: &[ShownItem]) {
fn if_a_variable_was_meant(to: &mut Wording, first: &NamePart) {
fn it_is_private_to(to: &mut Wording, module: &NamedModule) {
fn listed(to: &mut Wording, items: &[ShownItem]) -> bool {
fn mark(to: &mut Wording, may_be_abbreviations: bool) {
fn no_such_member(
fn stands_in(to: &mut Wording, items: &[ShownItem], unfolds: bool) {
fn ticked(to: &mut Wording, item: &NamedItem) {
fn ticked_part(to: &mut Wording, part: &NamePart) {
fn wanted_next(to: &mut Wording, marked: bool, items: &[ShownItem]) {
impl Copy for OwnPart {}
impl Finding {
impl InABlock {
impl NotBrought {
impl Owner {
impl ShownDefinition {
impl UnfoldWord {
impl Worded for Clash {
impl Worded for Finding {
impl Worded for Fixity {
impl Worded for Hint {
impl Worded for HowToBind {
impl Worded for Note {
impl Worded for NotInScope {
impl Worded for PrimHint {
impl Worded for WholePath {
pub enum Assoc {
pub enum BindsTogether {
pub enum Came {
pub enum Finding in Scope {
pub enum FixityCouldBeDeclared {
pub enum FurtherOfADottedName {
pub enum Guess {
pub enum Hint {
pub enum HowAHostGaveAVariable {
pub enum HowToBind {
pub enum MadeARow {
pub enum MarkOfABody {
pub enum MarksThatShow {
pub enum NoConstructor {
pub enum NoItem {
pub enum NoPattern {
pub enum NotDeclaredSoFar {
pub enum Note {
pub enum NotInAMutualBlock {
pub enum NotMeantEither {
pub enum OnlyBindsNames {
pub enum OwnerKind {
pub enum OwnerOfMembers {
pub enum OwnPart {
pub enum PastWhatHidesIt {
pub enum PrimHint {
pub enum SharesTheTelescope {
pub enum ThroughTheModule {
pub enum ToBring {
pub enum ToBringTheModule {
pub enum ToMarkPublic {
pub enum Unbound {
pub enum UnfoldWord {
pub enum WantedFor {
pub enum WantsAnOperator {
pub enum WhichHasTheHole {
pub enum WholePath {
pub enum WhoseWhere {
pub enum WhyTheyClash {
pub enum WordOfABody {
pub enum WrittenLikeAMember {
pub struct BroughtByAGlobAlone {
pub struct Clash {
pub struct Fixity {
pub struct HidesALibrary {
pub struct InABlock {
pub struct Leaf {
pub struct ModuleBrought {
pub struct NotBrought {
pub struct NothingBeforeTheDot {
pub struct NotInScope {
pub struct OperatorInScope {
pub struct Owner {
pub struct ShownDefinition {
pub struct ShownItem {
pub(crate) const A_SYSTEM_AS_AN_ARGUMENT: &str = "if the system is an argument, put it in parentheses, `f ([ φ ↦ u ])`: after a term, `A [ φ ↦ u ]` restricts that term and ends the application";
pub(crate) const KEPT_BY_A_BLOCK: &str = ": it is private to its block, or its line there was refused; write `pub` where the block declares it or brings it in, or mend that line";
pub(crate) const MOST_FURTHER: usize = 24;
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
use crate::message::{Notion, Place};
use crate::span::Span;
use super::matches::Of;
use super::names::WhyNoName;
use super::{
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
};
