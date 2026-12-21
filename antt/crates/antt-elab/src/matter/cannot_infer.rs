



















                                .words("write out the type or the argument that is left open");
                            "it is a path constructor: short of its dimensions it is a line, typed only by an expected path (extension) type"
                            "it is not applied to exactly its fields and dimensions here, so it does not stand for an element of its data type"
                            "several data types in scope have a constructor of this name, and only the type it is checked against can choose between them"
                            .meta(&open.undetermined.which.shown_as)
                            .term(&value.value)
                            .term(ty)
                            .words("`")
                            .words("`"),
                            .words("`");
                            .words("`");
                            to.advice()
                            to.clause(&level.reason).advice().not_yet(&level.decided_by);
                            to.words(", a part of ").clause(whole);
                            to.words("; it waits for ").clause(other);
                        " argument"
                        " arguments"
                        (None, None) => to.words("something that is left open"),
                        (None, Some(level)) => to.words("`").meta(&level.shown_as).words("`"),
                        (Some(open), _) => to
                        ..
                        .braced(binder)
                        .name(constructor)
                        .number(*dimensions as u64)
                        .words(" dimensions, which could be given more than one nested path type"),
                        .words("` under a λ for each dimension, and list the lemma");
                        .words("`"),
                        .words("a cube of ")
                        .words("the implicit argument `")
                        // "fill that hole first", "give it as `f {x = …}`", "replace that `_` with the term it stands for"
                        // "put `lu …` where its data type is known", "give `U` its level arguments"
                        // (a term that waits for its type is written already: what is to be written is what it waits for)
                        a_part_of,
                        decided_by,
                        false => " (an implicit binder stands where its `{…}` does in the signature, under the signature's name, or `{x = y}` to rename)",
                        if let Some(other) = &open.undetermined.waits_for {
                        if let Some(whole) = a_part_of {
                        implicit: Some(binder),
                        None => {
                        open.undetermined.decides(to);
                        SectionStatesNoType::PathConstructor => {
                        SectionStatesNoType::SeveralDeclareIt => {
                        shown(to);
                        shown(to);
                        shown(to);
                        shown(to);
                        shown(to);
                        Some(level) => {
                        StatesNoType::NotExactlyApplied => {
                        StatesNoType::SeveralDeclareIt => "several data types declare it",
                        to.advice().not_yet(decided_by);
                        to.clause(&open.reason);
                        to.clause(option);
                        to.clause(which).advice().not_yet(decided_by);
                        to.clause(which).advice().words("fill that hole first");
                        to.clause(which);
                        to.words(" is known");
                        to.words(" is known: it has to look into `")
                        to.words(" is known: it has to look into `")
                        to.words("`").braced(one).words("`");
                        to.words("`elim [ … ]` without a scrutinee is a function of the value it matches, but the type expected here is not yet determined: it waits for ");
                        to.words("the match cannot go on until ");
                        to.words("the match cannot go on until ");
                        to.words("the match cannot go on until ");
                        to.words("the type of what this `elim` matches on here is not yet determined: it waits for ");
                        true => " (an instance binder stands where its `⦃…⦄` does in the signature, under the signature's name, or `⦃x = y⦄` to rename)",
                        undetermined.decides(to);
                        undetermined.which(to);
                        which,
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                    " takes its meaning from the type expected here, which is not yet determined",
                    "` takes its meaning from the type expected here, which is not yet determined",
                    (None, Some(value)) => {
                    (Some(LooksInto::TheExpectedType), _) => {
                    (Some(LooksInto::TheTypeOfAnArgument { ty }), _) => {
                    (Some(LooksInto::TheTypeOfWhatIsMatched), _) => {
                    (Some(LooksInto::WhatIsOpen), _) | (None, None) => {
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .braced(written)
                    .braced(written)
                    .clause(&**mentions)
                    .clause(&**sort)
                    .clause(mentions)
                    .clause(reason)
                    .declared(longest)
                    .list(constructors, " or ", ticked);
                    .list(data_types, " and for one of ", ticked)
                    .list(here, ", ", |to, one| {
                    .name(constructor)
                    .name(constructor)
                    .name(constructor)
                    .name(constructor)
                    .name(constructor)
                    .name(function)
                    .name(function)
                    .name(outer)
                    .name(tactic)
                    .name(tactic)
                    .name(tactic)
                    .name(tactic)
                    .name(tactic)
                    .not_yet(decided_by)
                    .not_yet(decided_by);
                    .number(*took as u64)
                    .quoted(&call.written)
                    .term(&field.ty)
                    .term(actual)
                    .term(expected)
                    .term(term)
                    .term(wanted)
                    .words(" ")
                    .words(" ");
                    .words(" ");
                    .words(" in …`; or, if you meant a set or a function of that name, bring it in by a `use` line");
                    .words(" is not determined")
                    .words(" stands in the signature. If it is the next argument where a `let`, an `elim` or a system begins, write it in front of that form. If another clause has it on its left, or leaves it to its `where` block, name it on the left here too. It cannot stand under an explicit binder that the signature does not have, or for a name that the signature lacks at this point");
                    .words(")")
                    .words("), which is not yet determined");
                    .words(", and this `elim` has cases for both types")
                    .words(", or bind the expression with a typed `let`");
                    .words(". A call takes the items after it for as long as it has a place for them: this one took ")
                    .words(". An option ends its call: nothing after `");
                    .words("` answers no implicit here: an implicit binder stands in the definition's body exactly where its ")
                    .words("` is a tactic, not a term: it cannot be named by itself, passed or applied in part");
                    .words("` is a type is not yet determined here — its sort depends on ")
                    .words("` is a λ whose type cannot be stated here (")
                    .words("` is declared by several data types, so it takes its type from the type expected here, which is not yet determined");
                    .words("` is made a definition of its own before the right-hand side that uses it is read, so nothing there can settle it");
                    .words("` must be determined where it stands (it is lifted to a definition of its own over `")
                    .words("` names a hypothesis that cannot be had: the `elim` opens ");
                    .words("` names no implicit argument of the signature at this position; the implicit(s) here: ")
                    .words("` needs its type here — its data type has parameters or indices (or the name is shared), which only the expected type supplies");
                    .words("` no more than the ");
                    .words("` short of its fields or dimensions is ");
                    .words("` takes its type from the type expected here (")
                    .words("`")
                    .words("`")
                    .words("`'s variables before its body is read) — it still mentions ")
                    .words("`, and it is not yet determined here whether that is where the line begins, `")
                    .words("`, does not decide it in `")
                    .words("annotate the `elim`, `the T (elim …)`, or write its motive, `elim e as (λ x. …) [ … ]`");
                    .words("apply it to all of them, or use it where a path (extension) type into its data type is expected");
                    .words("bind it with a typed `let x : T = ")
                    .words("give `")
                    .words("give that argument, or annotate");
                    .words("if an item after the call belongs to its list, put it inside the list's parentheses, as in `rw (f x, g) t` or `omega (h, f x)`; or ");
                    .words("if something after the options was meant for the call, write it before them, `")
                    .words("if the recursion changes no implicit argument, bind them on the left, as in `f {A} {B} = elim [ … ]`; else write the function by clauses and call it on the field with the implicit argument written, or write the motive: `elim e as (λ k x. …) [ … ]`");
                    .words("use it where a function into its data type is expected, or bind it with a typed `let`");
                    .words("use it where its data type is expected, or under a typed `let`");
                    .words("write `0`, `1` or an interval variable");
                    .words("write `{! e !}` with a candidate term `e`, whose type becomes the goal, or put the hole where a type is expected: bind it by a typed `let`, `let x : A = ? in t`");
                    .words("write it out");
                    .words("write it");
                    .words("write the level");
                    .words("write the one that is meant, ")
                    .words("write the parameters out, in the line and in that type");
                    .words("write the projection at each use");
                    .words(if written.is_instance() { "`⦃…⦄`" } else { "`{…}`" })
                    .words(match why {
                    .words(match why {
                    .words(match written.is_instance() {
                    // (the form's own function type is nobody's text)
                    1 => to.words("a line"),
                    _ => to
                    _ => to.words("implicit argument ").number(u64::from(*column)),
                    FirstOpen::Metavariable { which } => to.clause(&which.stands_for),
                    FirstOpen::Metavariable { which } => to.clause(&which.stands_for),
                    level @ FirstOpen::Level { .. } => to.clause(level),
                    level @ FirstOpen::Level { .. } => to.clause(level),
                    match (open, level) {
                    Mentioned::AHole { which } => {
                    Mentioned::ALevel {
                    Mentioned::AMetavariable { which, decided_by } => {
                    Mentioned::ATermThatWaits { undetermined } => {
                    None => match level {
                    open.decides(to);
                    open.which(to);
                    Some(open) => {
                    Some(SkeletonPlace {
                    to.list(options, " ", |to, option| {
                    to.number(*takes as u64).words(if *takes == 1 {
                    to.words(" here");
                    to.words(": that waits for ");
                    to.words("; to list it for `rw`, `simp` or `search`, declare a lemma whose type is the path that you mean, `p ≡ q` for two opposite sides `p` and `q` of the cube, and whose body is `")
                    to.words("\n").not_yet(line);
                    to.words("`").name(it).words("`");
                    }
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
                    } else {
                    })
                    })
                    })
                    }) => to
                    });
                    });
                    });
                    },
                    };
                );
                );
                ..
                ..
                ..
                ..
                .advice()
                .advice()
                .advice()
                .advice()
                .advice()
                .advice()
                .advice()
                .advice()
                .advice()
                .advice()
                .words("`0` and `1` are the interval's endpoints where a dimension is expected and numerals where the expected type is known, and here neither is")
                .words("`elim` needs its type here — it is checked against the type expected, and inferred only if its scrutinee and its motive are written, `elim e as P [ … ]`")
                .words("`record {}` is the record type with no field and also its one value, and nothing here says which is meant")
                .words("`vin` is checked against a V type, which nothing here supplies")
                .words("a numeral takes its meaning from the type expected where it stands, and none is known here")
                .words("a quoted text takes its meaning from the type expected where it stands, and none is known here")
                .words("a system or `hcom` is checked against a type, which nothing here supplies")
                .words("a tuple or record literal needs a type here")
                .words("a λ needs a type here: it can state its own only if each binder is a name with a type, `λ (x : A). …`, and neither a binder nor the body is a dimension, a cofibration or a proof of one")
                .words("for a numeral, use it as an argument or a definition's body, or under a typed `let`"),
                .words("give the enclosing definition a signature or use a typed `let`"),
                .words("give the enclosing definition a signature"),
                .words("no type is known for this `unfold … in`, and it needs one: it is checked against the type that is expected where it stands, never inferred")
                .words("use a typed `let`"),
                .words("use a typed `let`"),
                .words("use a typed `let`, or give the enclosing definition a signature"),
                .words("use it as an argument or a definition's body, or under a typed `let`"),
                .words("use it as an argument or a definition's body, or under a typed `let`"),
                .words("use it where a type is known (a definition body, an argument, under a typed `let`)"),
                .words("use it where a type is known (a definition's body, an argument, under a typed `let`)"),
                // (a metavariable by what it stands for alone)
                // (its signature does not choose between a square's type and a path of paths)
                // (Which step of the compiler asked is in the data, `asked`: its name tells an author nothing.)
                actual,
                argument: column,
                arguments(to);
                arguments(to);
                behind_its_type(to, each);
                behind_its_type(to, each);
                behind_its_type(to, each);
                bind_it(to, tactic);
                bind_it(to, tactic);
                bind_it(to, tactic);
                call,
                constructor,
                constructor,
                constructor,
                constructors,
                data_types,
                decided_by,
                decided_by,
                digits,
                dimensions,
                each,
                each,
                expected,
                field,
                for line in tried {
                function,
                function,
                given(to);
                given(to);
                given(to);
                has_no_goal(to, tactic);
                has_no_goal(to, tactic);
                has_no_goal(to, tactic);
                has_no_goal(to, tactic);
                has_no_goal(to, tactic);
                if *dimensions != 1 {
                if let Mentioned::AHole { .. } = **mentions {
                if let Some(open) = waits_for {
                in_an_elim,
                let arguments = |to: &mut Wording| {
                let given = |to: &mut Wording| {
                let shown = |to: &mut Wording| {
                let ticked = |to: &mut Wording, it: &NamedItem| {
                level,
                longest,
                match &**mentions {
                match &**open {
                match &**open {
                match (in_an_elim.as_deref(), values.first()) {
                match dimensions {
                match of.label.argument(*column) {
                match open {
                mentions,
                mentions,
                of,
                open,
                open,
                options,
                or_a_type_for_the_variable(to, variable);
                or_a_type_for_the_variable(to, variable);
                outer,
                reason,
                tactic,
                to.advice()
                to.advice().words("write it out");
                to.clause(of);
                to.not_yet(what).words(" is not yet determined");
                to.words(" (as the head of an application — is it given more than the ");
                to.words(" in …`");
                to.words(" is not determined by the `where` block itself. `")
                to.words(" is not determined in the value of this `open` line, which is read where the line stands and not where its names are used")
                to.words(" it takes, or ");
                to.words(" it takes? — or as the value of a `let` with no type, it has none)")
                to.words(" — it mentions ");
                to.words(", and states no type of its own")
                to.words(", and the field's type, `")
                to.words("` belongs to the call")
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("`; or bind the call with a typed `let x : T = ")
                to.words("`_` cannot stand for a dimension, a cofibration or a proof, which are never inferred")
                to.words("`_` cannot stand for a dimension, which is never inferred")
                to.words("a dimension stands only where a dimension is expected");
                to.words("a level cannot be left blank here: antt infers none at this place")
                to.words("an `elim` with no motive needs a type to be checked against, and none is known here")
                to.words("an `unfold … in` is made a constant of its own, so all that it mentions must be determined (what follows `in` decides no blank outside it); ")
                to.words("an empty system cannot stand as a type here: it has no face, so it does not cover the context");
                to.words("constructor `")
                to.words("constructor `")
                to.words("constructor `")
                to.words("nothing here says what type this `_` has: it can stand only where a type is expected of it (an argument, a checked position)");
                to.words("nothing here says what type this hole has")
                to.words("path constructor `")
                to.words("put the numeral under a typed `let`");
                to.words("put the term under a typed `let`");
                to.words("put the term under a typed `let`");
                to.words("put the text under a typed `let`");
                to.words("put the λ under a typed `let` (a `let` pattern: annotate the `let`)");
                to.words("state the type of what it takes apart (for a `let`: `let record { … } : T = e in …`; after a `λ`: `λ (record { … } : T). …`)");
                to.words("the line that brings this name in does not give its module all its arguments, or they can't be checked by themselves: write them all out on that line");
                to.words("the numeral `").quoted(digits).words(
                to.words("the rest of the application made the type of this term depend on the term itself; write out, by name, the implicit argument that gives this term its type");
                to.words("the text ").quoted(written).words(
                to.words("the type of the `where`-bound function `")
                to.words("this case's name stands for a constructor of ")
                to.words("this pattern's parts cannot be bound: its type is not yet determined here, and a record's pattern cannot say it (its labels fit a record type in any order, and a declared record)");
                to.words("this section of the constructor `")
                to.words("this tuple pattern's components cannot be bound: its type is not yet determined here");
                to.words("this value has another record type in each branch of the disjunction that is assumed here, and an `open` line opens one record")
                to.words("what this `tcoe` moves has type `")
                to.words("whether `")
                to.words("whether this face agrees with the type's earlier faces where they overlap cannot be decided yet");
                to.words(WHERE_A_CALL_HAS_NONE)
                to.words(WHERE_A_CALL_HAS_NONE)
                to.words(WHERE_A_CALL_HAS_NONE)
                to.words(WHERE_A_CALL_HAS_NONE).advice();
                tried,
                undetermined,
                undetermined,
                undetermined,
                undetermined,
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.or_else(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                undetermined.which_it_is(to);
                values,
                variable,
                variable,
                wanted,
                why,
                written,
                }
                }
                }
                }
                }
                }
                };
                };
                };
                };
                };
                };
                };
                };
                };
            .list(each, "` or `", |to, it| _ = to.name(it))
            .name(x)
            .name(x)
            .name(x)
            .name(x)
            .words(" : … = ")
            .words(" : …). …` where a λ binds it, or `let ")
            .words(" in …`), or ");
            .words("`, and its arguments after; or ");
            .words("`, whose type is this same undetermined one (`λ (")
            .words("write it with its data type in front, `")
            _ => None,
            CheckedOnly::Elim => to
            CheckedOnly::EmptyRecord => to
            CheckedOnly::Endpoint => to
            CheckedOnly::Lambda => to
            CheckedOnly::Numeral => to
            CheckedOnly::QuotedText => to
            CheckedOnly::System | CheckedOnly::Hcom => to
            CheckedOnly::Tuple | CheckedOnly::RecordValue => to
            CheckedOnly::Unfold => to
            CheckedOnly::Vin => to
            Finding::AgreementOfFacesWaits { waits_for } => {
            Finding::ArgumentsOfAnImportAreNotThere => {
            Finding::BareHoleWhereNoTypeIsKnown => {
            Finding::BlankForABinderSort { .. } => {
            Finding::BlankForADimension => {
            Finding::BlankWhereNoTypeIsKnown => {
            Finding::ConstructorAtAnOpenType {
            Finding::ConstructorNeedsItsType { constructor, each } => {
            Finding::DimensionWhereATermIsRead => {
            Finding::EmptySystemAsAType => {
            Finding::ImplicitBinderAnswersNothing { written } => {
            Finding::LevelLeftBlank => {
            Finding::MatchBlankOfAHypothesisUndecided {
            Finding::MatchBlankOfAHypothesisUndecided { of, .. }
            Finding::MatchConstructorOfTwoTypes {
            Finding::MatchNeedsWhatIsStillOpen {
            Finding::MatchNoExpectedType { .. } => {
            Finding::NamesNoImplicitOfTheSignature { written, here } => {
            Finding::NotDeterminedByTheOpenedValue { open } => {
            Finding::NotDeterminedByTheWhereBlock {
            Finding::NoTypeIsKnownHere { of } => {
            Finding::NumeralAtAnOpenType {
            Finding::OpenOfTwoRecords => {
            Finding::PathConstructorShortOfItsDimensions {
            Finding::PatternOfARecordAtAnOpenType { undetermined } => {
            Finding::QuotedTextAtAnOpenType {
            Finding::SectionOfAConstructorStatesNoType { constructor, why } => {
            Finding::SharedConstructorAtAnOpenType {
            Finding::TacticAsATerm { tactic } => {
            Finding::TacticAtItsFullArityHasNoGoal { tactic, takes } => {
            Finding::TacticCallEndedByAnOptionHasNoGoal {
            Finding::TacticThatCouldTakeFewerHasNoGoal { tactic, took, .. } => {
            Finding::TacticThatCouldTakeMoreHasNoGoal { tactic, .. } => {
            Finding::TacticWithNoArgumentHasNoGoal { tactic } => {
            Finding::TcoeMayBeginElsewhere {
            Finding::TermForTheKernelMentionsSomethingOpen { what, mentions } => {
            Finding::TuplePatternAtAnOpenType { undetermined } => {
            Finding::TypeDependsOnTheTermItself => {
            Finding::TypeOfAWhereFunctionMentionsSomethingOpen {
            Finding::UnfoldInMentionsSomethingOpen {
            Finding::WhetherItIsAType { term, sort } => {
            | Finding::MatchConstructorOfTwoTypes { of, .. }
            | Finding::MatchNeedsWhatIsStillOpen { of, .. } => Some(of),
            | Finding::MatchNoExpectedType { of, .. }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
        "` can only be checked against a known type, and nothing at this position supplies one",
        .name(tactic)
        .words(" … in …`");
        /// as in [`Finding::ConstructorAtAnOpenType`]
        /// as in [`Finding::ConstructorAtAnOpenType`]
        /// how each of those that share the name is written so that it alone is meant; none, if the name is not shared
        /// In an `elim` expression, where `values` holds the form's own function type, which nobody wrote: the part of the written text that the match has to look into. None in a function by clauses, and
        /// its explicit fields
        /// the explicit arguments that are written
        /// the field, with its type
        /// the first comparisons that wait for it
        /// the implicit positions of the run that begins here
        /// the innermost variable that the text can name whose type is the same undetermined one
        /// the innermost variable that the text can name whose type is the same undetermined one
        /// the level metavariable that it needs, where it is one
        /// the metavariable or the hole that it needs; none where it is a level's, or is not found
        /// the metavariable that the level belongs to, if any: a type that was refined, or a hole
        /// the name, as the call that the text lists for it
        /// the text, with its quotation marks
        /// the two constructors, as a pattern can write each
        /// the type that the `elim` gives what it matches on, with the blanks in it
        /// their data types, in the same order
        /// those that the call gives, in the order written
        /// what follows the name in that longest way
        /// what follows the name in the longest way of calling the tactic without a word that takes fewer: empty, if that takes nothing. antt's own message does not show it
        /// what the comparison waits for; none: antt knows of nothing
        /// what the match has to look into
        /// what the term is
        /// where it is not found.
        /// where the line begins, at the indices of what is moved
        /// which argument of the `elim`'s function, from 1, the implicit ones counted: the first of those that the `elim` opens whose blank is still open
        /// which rule of the matches specification was asking, and which of its premises
        a_part_of: Option<Open>,
        actual: ShownTerm,
        argument: u32,
        asked: Box<Asked>,
        call: Box<Call>,
        constructor: NamedItem,
        constructor: NamedItem,
        constructor: NamedItem,
        constructor: NamedItem,
        constructor: NamedItem,
        constructors: Vec<NamedItem>,
        data_types: Vec<NamedItem>,
        decided_by: Box<NotYet>,
        decided_by: NotYet,
        digits: Quoted,
        dimensions: usize,
        each: Vec<NamedItem>,
        each: Vec<NamedItem>,
        each: Vec<NamedItem>,
        expected: ShownTerm,
        explicit_fields: usize,
        field: Box<Valued>,
        function: NamedItem,
        function: NamedItem,
        here: Vec<NamedItem>,
        in_an_elim: Option<Box<LooksInto>>,
        level: Option<Box<WaitedForALevel>>,
        longest: DeclaredSyntax,
        match self {
        match self {
        match self {
        mentions: Box<FirstOpen>,
        mentions: Box<Mentioned>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        open: Box<FirstOpen>,
        open: Option<Box<WaitedFor>>,
        options: Vec<GivenOption>,
        outer: NamedItem,
        reason: Reason,
        shorter: DeclaredSyntax,
        tactic: NamedItem,
        tactic: NamedItem,
        tactic: NamedItem,
        tactic: NamedItem,
        takes: usize,
        to.advice()
        to.declared(&self.word).words(" ").number(self.number);
        to.words("write a type for `")
        took: usize,
        took: usize,
        took: usize,
        tried: Vec<NotYet>,
        undetermined: Box<Undetermined>,
        undetermined: Box<Undetermined>,
        undetermined: Box<Undetermined>,
        undetermined: Box<Undetermined>,
        values: Vec<Valued>,
        variable: Option<NamedItem>,
        variable: Option<NamedItem>,
        waits_for: Option<Box<Undetermined>>,
        wanted: ShownTerm,
        what: Box<NotYet>,
        which: FirstOpen,
        why: SectionStatesNoType,
        why: StatesNoType,
        written: NamedItem,
        written: Quoted,
        written: usize,
        }
        }
        };
    " (as the head of an application, or as the value of a `let` with no type, it has none)";
    );
    /// `(r → h)` in a case of an `elim [ … ]` names the hypothesis of a field, and the field's type does not decide an implicit argument that the `elim` opens: `h` is a call of the `elim`'s own
    /// `0` or `1`
    /// `[ ]` stands where a type is read.
    /// `_` stands where a dimension is read.
    /// `_` stands where a dimension, a cofibration or a proof is wanted.
    /// `_` stands where a type is synthesized.
    /// `elim` without its scrutinee or its motive
    /// `hcom`
    /// `record { … }` with fields
    /// `record {}`
    /// `unfold … in`
    /// `vin`
    /// A bare hole stands where a type is synthesized.
    /// A blank stands in a written level at a place where antt infers none.
    /// A call that is only ever checked stands where nothing supplies a type, and could have taken fewer of the items after it.
    /// A call that is only ever checked stands where nothing supplies a type, and could have taken more of the items after it, and no fewer: so it is not given too many.
    /// A call that is only ever checked stands where nothing supplies a type, and has as many arguments as the tactic's one way of being called without a word.
    /// A call that is only ever checked stands where nothing supplies a type, and has no argument.
    /// A call that is only ever checked stands where nothing supplies a type; it gives an option, which ends it, and has fewer arguments than the longest way of calling the tactic without a word.
    /// A check that waited has been made, and the term that it gave occurs in its own type.
    /// A constructor that cannot state its own type stands where none is expected: several data types declare it, or its data type has parameters, levels or indices.
    /// A constructor that does not state its own type here is checked against a type that is not determined yet.
    /// A constructor that several data types declare is checked against a type that is not determined yet.
    /// A dimension variable stands where a term's type is synthesized.
    /// A form that states no type of its own stands where none is known.
    /// a hole
    /// A level.
    /// A name comes by an import whose arguments a host's `let` lists, and these are too few, or their check waits.
    /// a numeral
    /// A numeral is checked against a type that is not determined yet.
    /// A path constructor stands short of its fields or dimensions where no type is expected, and has no function type to state.
    /// a quoted text
    /// A quoted text is checked against a type that is not determined yet.
    /// A record's pattern binds at a type that is not determined yet.
    /// A section of a constructor stands where no type is expected, and the constructor has no function form to state one by.
    /// a system
    /// A tactic's name stands by itself where a term is read. (antt's scope checker refuses this itself; another front end can build it.)
    /// A term stands where a type is read, and its own type is a metavariable: whether it is a type is not determined yet.
    /// a term whose check waits
    /// a tuple
    /// A tuple pattern binds at a type that is not determined yet, and something may still decide it.
    /// a λ
    /// An `elim` has a motive for each type of a `mutual` block, and the name in a case's pattern stands for constructors of two of them (the matches specification, 12.1).
    /// An `elim` with no written motive stands where no type is expected of it (the matches specification, 12.2, 12.3).
    /// An `unfold … in` is made a constant of its own, and its type, what it mentions of its context or what follows `in` is not determined.
    /// An implicit binder `{x}` of a λ stands where no implicit position of the signature is open: antt has bound it already, or the signature has none there.
    /// An implicit binder `{y}` of a λ stands at a run of the signature's implicit positions, and names none of them, nor any further on.
    /// any other metavariable
    /// definition whose `where` block it stands in, before its body is read.
    /// function, with a blank at every such argument (the matches specification, 12.2, 12.4).
    /// it is a path constructor
    /// it is not applied to exactly its fields and dimensions
    /// it, with what decides it, and, if it stands in for a term that waits for its type, what that waits for
    /// Of which match it is a refusal, if it is one of the compiler of matches' ([`super::Matter::of_a_match`]).
    /// several data types declare it
    /// several data types in scope have a constructor of this name
    /// something else that is stuck on what is open, such as an index
    /// Something in the body of a `where`-bound function is not determined by the `where` block itself. The function is made a definition of its own before the right-hand side that
    /// Something in the term that an `open` line of a `where` block opens is not determined by that term, which is read once, where the line stands.
    /// The kernel is to be asked about a term in the middle of a declaration, and the term mentions something that is not determined yet. A tactic's finding often holds this refusal.
    /// The match has to look into a type or a value that is still a metavariable or a hole, and nothing is left that could decide it (the matches specification, 2.11, 16.5).
    /// The type of a `where`-bound function mentions something that is not determined where the type stands. The function is lifted over the variables of `outer`, the
    /// the type of an argument of the form's own function, the first that names what is open: of what is matched on, or of an implicit argument that the form opens before it
    /// the type of what is matched on, the scrutinee or a part of it: it is stuck on what is open
    /// the type that is expected of an `elim [ … ]` with no scrutinee: it is stuck on what is open
    /// The value of an `open` line in a `where` block is of one record in one branch of a disjunction, and of another in another.
    /// uses it is read.
    /// what decides it: what to write
    /// Whether a face of a type agrees with the earlier faces where they overlap rests on a comparison that still waits when the last face has been read.
    /// Whether what a `tcoe` moves has the type at which the line begins is not determined yet.
    /// whose it is, and where it was introduced: the clause after the sentence
    /// whose it is, and where it was introduced: the clause after the sentence
    AgreementOfFacesWaits = "agreement-of-faces-waits" {
    AHole { which: Open },
    ALevel {
    AMetavariable { which: Open, decided_by: NotYet },
    ArgumentsOfAnImportAreNotThere = "arguments-of-an-import-are-not-there",
    ATermThatWaits { undetermined: Undetermined },
    BareHoleWhereNoTypeIsKnown = "bare-hole-where-no-type-is-known",
    BlankForABinderSort = "blank-for-a-binder-sort" { wanted: BinderSort },
    BlankForADimension = "blank-for-a-dimension",
    BlankWhereNoTypeIsKnown = "blank-where-no-type-is-known",
    ConstructorAtAnOpenType = "constructor-at-an-open-type" {
    ConstructorNeedsItsType = "constructor-needs-its-type" {
    DimensionWhereATermIsRead = "dimension-where-a-term-is-read",
    Elim,
    EmptyRecord,
    EmptySystemAsAType = "empty-system-as-a-type",
    Endpoint,
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    Hcom,
    if !each.is_empty() {
    if let Some(x) = variable {
    ImplicitBinderAnswersNothing = "implicit-binder-answers-nothing" { written: NamedItem },
    Lambda,
    LevelLeftBlank = "level-left-blank",
    MatchBlankOfAHypothesisUndecided = "match-blank-of-a-hypothesis-undecided" {
    MatchConstructorOfTwoTypes = "match-constructor-of-two-types" {
    MatchNeedsWhatIsStillOpen = "match-needs-what-is-still-open" {
    MatchNoExpectedType = "match-no-expected-type" {
    NamesNoImplicitOfTheSignature = "names-no-implicit-of-the-signature" {
    NotDeterminedByTheOpenedValue = "not-determined-by-the-opened-value" { open: Box<FirstOpen> },
    NotDeterminedByTheWhereBlock = "not-determined-by-the-where-block" {
    NotExactlyApplied,
    NoTypeIsKnownHere = "no-type-is-known-here" { of: CheckedOnly },
    Numeral,
    NumeralAtAnOpenType = "numeral-at-an-open-type" {
    OpenOfTwoRecords = "open-of-two-records",
    PathConstructor,
    PathConstructorShortOfItsDimensions = "path-constructor-short-of-its-dimensions" {
    PatternOfARecordAtAnOpenType = "pattern-of-a-record-at-an-open-type" { undetermined: Box<Undetermined> },
    pub decided_by: NotYet,
    pub number: u64,
    pub reason: Reason,
    pub reason: Reason,
    pub shown_as: MetaName,
    pub undetermined: Undetermined,
    pub word: DeclaredSyntax,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    QuotedText,
    QuotedTextAtAnOpenType = "quoted-text-at-an-open-type" {
    RecordValue,
    SectionOfAConstructorStatesNoType = "section-of-a-constructor-states-no-type" {
    SeveralDeclareIt,
    SeveralDeclareIt,
    SharedConstructorAtAnOpenType = "shared-constructor-at-an-open-type" {
    System,
    TacticAsATerm = "tactic-as-a-term" { tactic: NamedItem },
    TacticAtItsFullArityHasNoGoal = "tactic-at-its-full-arity-has-no-goal" {
    TacticCallEndedByAnOptionHasNoGoal = "tactic-call-ended-by-an-option-has-no-goal" {
    TacticThatCouldTakeFewerHasNoGoal = "tactic-that-could-take-fewer-has-no-goal" {
    TacticThatCouldTakeMoreHasNoGoal = "tactic-that-could-take-more-has-no-goal" {
    TacticWithNoArgumentHasNoGoal = "tactic-with-no-argument-has-no-goal" { tactic: NamedItem },
    TcoeMayBeginElsewhere = "tcoe-may-begin-elsewhere" {
    TermForTheKernelMentionsSomethingOpen = "term-for-the-kernel-mentions-something-open" {
    TheExpectedType,
    TheTypeOfAnArgument { ty: ShownTerm },
    TheTypeOfWhatIsMatched,
    to.words("`").name(tactic).words(
    to.words("bind it with a typed `let x : T = ")
    Tuple,
    TuplePatternAtAnOpenType = "tuple-pattern-at-an-open-type" { undetermined: Box<Undetermined> },
    TypeDependsOnTheTermItself = "type-depends-on-the-term-itself",
    TypeOfAWhereFunctionMentionsSomethingOpen = "type-of-a-where-function-mentions-something-open" {
    Unfold,
    UnfoldInMentionsSomethingOpen = "unfold-in-mentions-something-open" { mentions: FirstOpen, decided_by: NotYet },
    Vin,
    WhatIsOpen,
    WhetherItIsAType = "whether-it-is-a-type" { term: ShownTerm, sort: Box<Open> },
    }
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `CannotInfer`: something stands where its type, or what it stands for, cannot be read off what is known there.
/// A form that has no rule of synthesis, or none as it is written.
/// An option as a call of a tactic gives it: `depth 7`.
/// How the five refusals of a call that has no goal begin.
/// Opens the advice on a constructor whose name is shared, if `each` has the ways to write one alone.
/// The advice to bind a call that has arguments in a typed `let`.
/// The first thing that a term mentions and that is not determined yet.
/// The level metavariable that a match needs to know.
/// The metavariable or the hole that a match needs to know.
/// What a literal at an open type advises beside what decides the type, up to what to do with the literal itself.
/// What is found.
/// What of its text an `elim` expression that waits has to look into.
/// Where a call has no type to be checked against.
/// Why a constructor states no type of its own where it stands.
/// Why a section of a constructor states no type of its own.
const WHERE_A_CALL_HAS_NONE: &str =
fn behind_its_type(to: &mut Wording, each: &[NamedItem]) {
fn bind_it(to: &mut Wording, tactic: &NamedItem) {
fn has_no_goal(to: &mut Wording, tactic: &NamedItem) {
fn or_a_type_for_the_variable(to: &mut Wording, variable: &Option<NamedItem>) {
impl Finding {
impl Worded for CheckedOnly {
impl Worded for Finding {
impl Worded for GivenOption {
pub enum CheckedOnly {
pub enum Finding in CannotInfer {
pub enum LooksInto {
pub enum Mentioned {
pub enum SectionStatesNoType {
pub enum StatesNoType {
pub struct GivenOption {
pub struct WaitedFor {
pub struct WaitedForALevel {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
use super::clauses::{BinderSort, FirstOpen, Open, Undetermined};
use super::matches::{Asked, Call, Of, SkeletonPlace, Valued};
use super::reason::Reason;
use super::{DeclaredSyntax, MetaName, NamedItem, NotYet, Quoted, ShownTerm, Worded, Wording};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
