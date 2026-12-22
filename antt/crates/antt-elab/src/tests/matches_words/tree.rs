




                                    constructor: declared("suc"),
                                    operator: false,
                                    parts: 1,
                                "‹out of reach home.A.v1›".to_string(),
                                constructor: declared("◌∷◌"),
                                constructor: declared("◌∷◌"),
                                holds: SkeletonHolds::Con {
                                implicit: Some(name("-n")),
                                None,
                                operator: true,
                                operator: true,
                                parts: 2,
                                parts: 2,
                                Some("home.A.v1"),
                                true,
                                },
                            ),
                            at(SkeletonHolds::Con {
                            at(SkeletonHolds::Con {
                            at(SkeletonHolds::Variable { name: None }),
                            at(SkeletonHolds::Variable { name: None }),
                            con("(x)", 1),
                            con("suc", 1),
                            constructor: declared("cons"),
                            constructor: NamedItem::made(
                            field: 3,
                            hidden_by_a_nearer: false,
                            hidden_by_a_nearer: true,
                            operator: false,
                            parts: 0,
                            shown_as: name("b'"),
                            shown_as: name("b'"),
                            SkeletonPlace {
                            var("a"),
                            var("b"),
                            var("x"),
                            var("y"),
                            var("ys"),
                            written: name("b"),
                            written: name("b"),
                            written: WrittenAs::Nth { nth: 2 },
                            }),
                            }),
                            },
                        1,
                        1,
                        ],
                        ],
                        arguments: 2,
                        arguments: 3,
                        case: of_an_elim().label,
                        case: of_an_elim().label,
                        case: of_f().label,
                        case: of_f().label,
                        case: skeleton(None, 1, vec![con("zero", 0)]),
                        case: skeleton(None, 1, vec![con("zero", 0)]),
                        case: skeleton(Some("f"), 2, vec![var("a"), con("zero", 0)]),
                        case: skeleton(Some("f"), 2, vec![var("a"), con("zero", 0)]),
                        clause: clause(1),
                        clause: clause(2),
                        constructor: declared("cons"),
                        constructor: declared("suc"),
                        constructor: declared("zero"),
                        empty: None,
                        empty: None,
                        empty: None,
                        empty: None,
                        empty: None,
                        empty: Some(name("a")),
                        field: 1,
                        head: Some(declared("◌+◌")),
                        head: Some(declared("◌≤?◌")),
                        None,
                        operator: true,
                        operator: true,
                        PatStep::Con {
                        PatStep::Tuple { component: 1 },
                        patterns: 1,
                        patterns: 2,
                        places: vec![
                        places: vec![
                        Some("f"),
                        split: None,
                        split: None,
                        split: None,
                        split: None,
                        split: None,
                        split: None,
                        variables: vec![reason::Unnamed::WrittenElsewhere {
                        variables: vec![reason::Unnamed::WrittenElsewhere {
                        vec![at(SkeletonHolds::Con {
                        vec![con("suc", 1), at(SkeletonHolds::Variable { name: None })],
                        written: WrittenAs::Named { name: name("n") },
                        })],
                        },
                        }],
                        }],
                    ),
                    ),
                    ],
                    a_trial_unfolds_it: true,
                    a_trial_unfolds_it: true,
                    a_trial_unfolds_it: true,
                    a_trial_unfolds_it: true,
                    argument: 1,
                    argument: 1,
                    argument: 1,
                    argument: 2,
                    belong_to: vec![declared("A"), declared("B")],
                    belong_to: vec![declared("Bool")],
                    belong_to: vec![declared("Bool")],
                    belong_to: vec![declared("Bool")],
                    belong_to: vec![declared("Bool")],
                    belong_to: vec![declared("Dec")],
                    belong_to: Vec::new(),
                    by: Some(s.equation()),
                    by: Some(s.equation()),
                    case: of_an_elim().label,
                    case: of_f().label,
                    case: of_f().label,
                    case: skeleton(
                    case: skeleton(
                    case: skeleton(None, 1, vec![con("nil", 0)]),
                    constructor: declared("nil"),
                    constructor: declared("suc"),
                    constructor: declared("suc"),
                    constructor: name("ℕ.zero"),
                    definition: declared("Nat"),
                    definition: declared("Nat"),
                    definition: declared("Nat"),
                    definition: declared("Nat"),
                    empty: None,
                    empty: None,
                    empty: None,
                    empty: Some(name("a")),
                    head: HeadKind::Data,
                    head: HeadKind::Record,
                    label: Skeleton {
                    label: Skeleton {
                    matched_at: s.t("T b"),
                    matched_at: s.t("T b"),
                    matched_at: s.t("T b"),
                    matched_at: s.t("T b"),
                    matched_at: s.t("ℕ"),
                    matched_at: s.t("ℕ"),
                    matched_at: s.t("ℕ"),
                    Missing {
                    Missing {
                    Missing {
                    Missing {
                    Missing {
                    Missing {
                    missing_cases::LeftOut {
                    missing_cases::LeftOut {
                    not_exact_split::Writes {
                    not_exact_split::Writes {
                    of: reason::Waits::AType,
                    of: reason::Waits::AType,
                    of: reason::Waits::AType,
                    of: reason::Waits::AType,
                    operator: false,
                    parts: 1,
                    path: vec![
                    path: vec![PatStep::Con {
                    path: Vec::new(),
                    path: Vec::new(),
                    quoted: false,
                    quoted: false,
                    quoted: false,
                    quoted: true,
                    quoted: true,
                    quoted: true,
                    quoted: true,
                    reason: Reason(vec![reason::Clause::NotInScope {
                    reason: Reason(vec![reason::Clause::NotInScope {
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    remedy: reason::Remedy::Unfold { in_a_body: true },
                    rest: s.t("ℕ"),
                    sort: crate::matter::clauses::BinderSort::Interval,
                    spelled_alike: false,
                    spelled_alike: false,
                    spelled_alike: false,
                    spelled_alike: false,
                    spelled_alike: false,
                    spelled_alike: false,
                    spelled_alike: true,
                    split: None,
                    split: None,
                    split: None,
                    split: None,
                    ty: s.t("ℕ × ℕ"),
                    value: s.valued("g a", "ℕ"),
                    variable: name("zero"),
                    written_as: Form::Clauses,
                    written_as: Form::Clauses,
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
                    }]),
                    }]),
                    }],
                ],
                ],
                ],
                ],
                ],
                arity: 2,
                asked: asked(Rule::Rec, Premise::Declared),
                asked: asked(Rule::Split, Premise::GoalSort),
                before_the_next_explicit: false,
                candidates: vec![declared("A.c"), declared("B.c")],
                candidates: vec![declared("true")],
                candidates: vec![declared("true")],
                candidates: vec![declared("true")],
                candidates: vec![declared("true")],
                candidates: vec![declared("yes")],
                candidates: Vec::new(),
                case: Box::new(of_an_elim().label),
                case: Box::new(of_f().label),
                case: Box::new(of_f().label),
                case: Box::new(of_f().label),
                cases: vec![
                cases: vec![
                cases: vec![
                cases: vec![Missing {
                cases: vec![Missing {
                cases: vec![Missing {
                cases: vec![Missing {
                cases: Vec::new(),
                cases: Vec::new(),
                cases: Vec::new(),
                cases: Vec::new(),
                cases: Vec::new(),
                cases: Vec::new(),
                clause: Box::new(clause(1)),
                clause: Box::new(clause(2)),
                clause: Box::new(clause(2)),
                clause: Box::new(clause(2)),
                clause: Box::new(clause(2)),
                clause: Box::new(clause(3)),
                clause: Box::new(clause(3)),
                clauses: vec![
                clauses: vec![clause(1), clause(2)],
                clauses: vec![clause(1), clause(2)],
                clauses: vec![clause(2), clause(3)],
                compared: s.either_way(),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("cons")),
                constructor: Box::new(declared("squash")),
                constructor: Box::new(declared("suc")),
                constructor: Box::new(declared("suc")),
                constructor: Box::new(declared("zero")),
                constructors: (1..=10).map(|k| declared(&format!("c{k}"))).collect(),
                constructors: vec![declared("c")],
                constructors: vec![declared("c")],
                constructors: vec![declared("Forest.nil"), declared("Tree.leaf")],
                constructors: vec![declared("yes"), declared("no")],
                constructors: vec![declared("zero"), declared("suc")],
                constructors: vec![declared("zero"), declared("suc")],
                constructors: Vec::new(),
                data_type: Box::new(declared("D")),
                data_type: Box::new(declared("D")),
                data_type: Box::new(declared("Dec")),
                data_type: Box::new(declared("Empty")),
                data_type: Box::new(declared("T")),
                data_type: Box::new(declared("T")),
                data_type: Box::new(declared("Tree")),
                data_type: Box::new(declared("ℕ")),
                data_type: Box::new(declared("ℕ")),
                data_type: Box::new(declared("ℕ")),
                data_type: Box::new(declared("ℕ")),
                data_types: vec![declared("Forest"), declared("Tree")],
                declared: Some(1),
                declared: Some(2),
                declared: Some(2),
                dimensions: 0,
                dimensions: 0,
                dimensions: 0,
                dimensions: 1,
                expected: s.t("ℕ × ℕ"),
                expected: s.t("ℕ → ℕ"),
                expected: s.t("ℕ"),
                expected: s.t("ℕ"),
                expected: s.t("ℕ"),
                field: s.boxed("x"),
                fields: 0,
                fields: 1,
                fields: 2,
                fields: 2,
                goal: s.t("T b"),
                goal: s.t("ℕ → ℕ"),
                goal: s.t("ℕ → ℕ"),
                goal: s.t("ℕ → ℕ"),
                goal: s.t("ℕ → ℕ"),
                goal: s.t("ℕ"),
                head: HeadKind::Data,
                head: HeadKind::Data,
                head: HeadKind::Data,
                head: HeadKind::Pi,
                head: HeadKind::Record,
                head: HeadKind::Stuck,
                head: HeadKind::Stuck,
                head: HeadKind::Stuck,
                head: HeadKind::Stuck,
                head: HeadKind::Stuck,
                head: HeadKind::Subtype,
                head: HeadKind::Universe,
                holds: SkeletonHolds::Con {
                holds: SkeletonHolds::Variable { name: None },
                implicit: name("n"),
                implicit: Some(name("A")),
                implicit: Some(name("n")),
                implicit_fields: vec![name("A"), name("n")],
                implicit_fields: Vec::new(),
                in_the_match: Some(of_f()),
                in_the_match: Some(of_f()),
                in_the_match: Some(of_f()),
                in_the_match: Some(of_f()),
                in_the_match: Some(of_f()),
                in_the_match: Some(of_f()),
                lacks: expected_function_type::NoArgumentToMatchOn::AtNoDataType {
                lacks: expected_function_type::NoArgumentToMatchOn::None {
                lacks: expected_function_type::NoArgumentToMatchOn::OfABinderSort {
                left_out: vec![
                left_out: vec![missing_cases::LeftOut {
                left_out: vec![missing_cases::LeftOut {
                matched: None,
                matched: None,
                matched: None,
                matched: None,
                matched: Some(s.boxed("p")),
                matched: Some(s.boxed("x")),
                matched: Some(s.boxed("x")),
                matched: Some(s.boxed("x")),
                matched: Some(s.boxed("x")),
                matched: Some(s.boxed("x")),
                matched: Some(s.boxed("x")),
                meant: None,
                meant: None,
                meant: Some(Box::new(overlapping_clauses::Meant {
                name: quoted("!n"),
                name: quoted("-n"),
                name: quoted("-o"),
                name: quoted("n!"),
                name: quoted("n"),
                name: quoted("n"),
                name: quoted("n-"),
                name: quoted("z"),
                name: quoted("z"),
                name: Some(name("i")),
                name_at: place(),
                name_at: place(),
                name_at: place(),
                name_at: place(),
                name_at: place(),
                name_at: place(),
                name_at: place(),
                name_at: place(),
                name_at: place(),
                named: Box::new(name("h")),
                named: Box::new(name("h")),
                named: Some(Box::new(name("h"))),
                of: Box::new(Of {
                of: Box::new(Of {
                of: declared("cons"),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_an_elim(),
                of: of_every_place(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of: of_f(),
                of_its_block: false,
                of_its_block: false,
                of_its_block: true,
                over: vec![s.entry("n")],
                pattern: None,
                pattern: None,
                pattern: None,
                pattern: place(),
                place: Box::new(PatPlace {
                place: Box::new(PatPlace {
                place: Box::new(PatPlace {
                place: Box::new(PatPlace {
                places: vec![place(), place()],
                reason: Reason(vec![reason::Clause::WaitsOn {
                reason: Reason(vec![reason::Clause::WaitsOn {
                reason: Reason(vec![reason::Clause::WaitsOn {
                reason: Reason(vec![reason::Clause::WaitsOn {
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                reason: Reason(Vec::new()),
                ruled_out: unreachable_clause::RuledOut::Decided {
                ruled_out: unreachable_clause::RuledOut::Refuted {
                ruled_out: unreachable_clause::RuledOut::Refuted {
                ruled_out: unreachable_clause::RuledOut::Refuted { by: None },
                scrutinee: s.valued("a", "T b"),
                scrutinee: s.valued("a", "T b"),
                scrutinee: s.valued("a", "ℕ × ℕ"),
                scrutinee: s.valued("a", "ℕ → ℕ"),
                scrutinee: s.valued("a", "ℕ"),
                slot: s.valued("a", "T b"),
                slot: s.valued("a", "T b"),
                slot: s.valued("a", "ℕ"),
                slot: s.valued("a", "ℕ"),
                slot: s.valued("a", "ℕ"),
                slot: s.valued("g a", "ℕ"),
                stands: constructor_arity::OutOfOrder::InstanceTooEarly,
                stands: constructor_arity::OutOfOrder::TooEarly,
                stands: constructor_arity::OutOfOrder::TooEarly,
                stands: constructor_arity::OutOfOrder::TooEarly,
                stands: constructor_arity::OutOfOrder::TooLate,
                stands: constructor_arity::OutOfOrder::TooLate,
                stands: constructor_arity::OutOfOrder::TooLate,
                state: vec![s.entry("a"), s.entry("n")],
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                state: Vec::new(),
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                types: Box::new(constructor_of_wrong_type::TheTwoTypes {
                variable: Box::new(name("x")),
                wanted: 2,
                wanted: Derived::Below,
                with_a_constructor: vec![clause(1), clause(3)],
                with_a_constructor: vec![clause(1)],
                with_a_constructor: vec![clause(1)],
                with_a_constructor: vec![clause(1)],
                with_a_tuple: vec![clause(2)],
                with_a_tuple: vec![clause(2)],
                with_a_tuple: vec![clause(2)],
                with_a_tuple: vec![clause(2)],
                with_a_variable: vec![clause(3)],
                with_a_variable: Vec::new(),
                with_a_variable: Vec::new(),
                with_a_variable: Vec::new(),
                writes: 1,
                written: 1,
                written: 1,
                written: 2,
                written: 2,
                written: 3,
                written: Some(2),
                written: Some(3),
                written: Some(3),
                })),
                }),
                }),
                }),
                }),
                }),
                }),
                }),
                }),
                }),
                }),
                }),
                }),
                }),
                },
                },
                },
                },
                },
                },
                },
                }]),
                }]),
                }]),
                }]),
                }],
                }],
                }],
                }],
                }],
                }],
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "a brace is kept from a dash at the name's beginning",
            "a case of an elim expression",
            "a case of an elim expression",
            "a clause",
            "a constructor in one clause and a tuple pattern in another",
            "a constructor of another type of the block",
            "a cubical subtype",
            "a data type",
            "a function type with no explicit argument to match on",
            "a function type",
            "a label with every form of a place",
            "a name that may be meant for a constructor",
            "a path constructor: fields and dimensions",
            "a record type",
            "a type that does not compute",
            "a type that does not compute",
            "a type that is only sealed",
            "a type that is only sealed",
            "a type that is only sealed",
            "a type with no constructor",
            "a universe",
            "an equation rules the case out",
            "an implicit field of a constructor is named again",
            "an instance field",
            "and at its end",
            "and at its end",
            "and from a `!` at its beginning",
            "at an implicit field",
            "by clauses",
            "by clauses, at an absurd clause",
            "by clauses, at an absurd clause, sought: several constructors fit",
            "by clauses, sought: an argument's type is empty there",
            "by clauses, sought: no argument's type is",
            "by clauses, sought: several cases",
            "by clauses, sought: the file cannot write the case's constructor",
            "by clauses: an implicit argument whose name begins with a dash, so that an operator stands by prefix",
            "by clauses: an operator, an operator's constructor in its hole and as an argument, a name that is a part of an operator's",
            "in an elim expression with no case",
            "in an elim expression with no case, sought: one constructor fits",
            "in an elim expression",
            "in an elim expression, sought: several cases",
            "it belongs to another data type that is spelled alike",
            "it has implicit fields",
            "it has none",
            "its first explicit argument is a dimension",
            "its first explicit argument's type is no data type",
            "no candidate: the name's data type was not admitted",
            "no field",
            "one candidate",
            "one case",
            "one field",
            "refuted, and by which equation is not known",
            "several candidates; more constructors than are told",
            "several clauses and one",
            "several fields",
            "some of a square's dimensions",
            "the cases of an elim expression",
            "the clauses differ",
            "the declared type has one argument",
            "the declared type is too short",
            "the declared type is too short, and what is left of it is only sealed",
            "the indices had decided another value",
            "the quoted type names a variable that the text writes elsewhere; no nearer binder was found (a value made by hand: no text is known)",
            "the quoted type names a variable that the text writes further out, and a nearer binder hides",
            "too early",
            "too late",
            "within an argument's pattern",
            at(SkeletonHolds::Decided { value: s.t("g a") }),
            at(SkeletonHolds::Dimension {
            at(SkeletonHolds::Tuple { parts: 2 }),
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            Bears,
            cannot_infer::Finding::MatchConstructorOfTwoTypes {
            clause_not_confirmed::Finding::MatchClauseDoesNotHoldByComputation {
            con("cons", 2),
            con("cons", 2),
            constructor_arity::Finding::MatchConstructorArity {
            constructor_arity::Finding::MatchConstructorArity {
            constructor_arity::Finding::MatchConstructorArity {
            constructor_arity::Finding::MatchConstructorArity {
            constructor_arity::Finding::MatchHypothesisOfNoRecursiveField {
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
            constructor_arity::Finding::MatchImplicitFieldNamedOutOfOrder {
            constructor_arity::Finding::MatchNoSuchImplicitField {
            constructor_arity::Finding::MatchNoSuchImplicitField {
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
            constructor_of_wrong_type::Finding::MatchWrongConstructor {
            depends_on_unadmitted::Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted {
            expected_data_type::Finding::MatchOnNoDataType {
            expected_data_type::Finding::MatchOnNoDataType {
            expected_data_type::Finding::MatchOnNoDataType {
            expected_data_type::Finding::MatchOnNoDataType {
            expected_data_type::Finding::MatchOnNoDataType {
            expected_function_type::Finding::ClauseBindsTooFewDimensions {
            expected_function_type::Finding::MatchGoalHasNoArgumentToMatchOn {
            expected_function_type::Finding::MatchGoalHasNoArgumentToMatchOn {
            expected_function_type::Finding::MatchGoalHasNoArgumentToMatchOn {
            expected_function_type::Finding::MatchGoalIsNoFunction {
            expected_function_type::Finding::MatchGoalIsNoFunction {
            expected_function_type::Finding::PatternAtNoFunctionType {
            expected_function_type::Finding::PatternAtNoFunctionType {
            expected_function_type::Finding::PatternAtNoFunctionType {
            expected_record::Finding::MatchRecordsPatternAtNoRecord {
            expected_record::Finding::MatchTuplePatternAtNoRecord {
            expected_record::Finding::MatchTuplePatternAtNoRecord {
            expected_record::Finding::MatchTuplePatternAtNoRecord {
            expected_record::Finding::MatchTuplePatternAtNoRecord {
            expected_type::Finding::MatchGoalIsAPretype {
            label: every_place.clone(),
            Mismatch::ImplicitNamedAgain {
            Mismatch::MatchConstructorPatternAtADecidedValue {
            Mismatch::TuplePatternOfAnotherLength {
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
            missing_cases::Finding::MatchElimWithNoCasesIsMissingACase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchMissingCase {
            missing_cases::Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
            missing_cases::Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
            missing_cases::Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
            NoAdvice,
            NoAdvice,
            NoAdvice,
            NoAdvice,
            NoAdvice,
            not_exact_split::Finding::MatchClausesDifferInTheirNumberOfPatterns {
            not_exact_split::Finding::MatchNotExactSplit {
            not_exact_split::Finding::MatchNotExactSplit {
            not_exact_split::Finding::MatchNotExactSplit {
            not_exact_split::Finding::MatchNotExactSplit {
            overlapping_clauses::Finding::MatchOverlap {
            overlapping_clauses::Finding::MatchOverlap {
            overlapping_clauses::Finding::MatchOverlap {
            scope::Finding::MatchHypothesisNamedInAClause {
            scope::Finding::MatchHypothesisOnANestedPattern {
            scope::Finding::MatchNameBoundTwice {
            SkeletonPlace {
            SkeletonPlace {
            unreachable_clause::Finding::MatchClauseCoversNothing {
            unreachable_clause::Finding::MatchClauseCoversNothing {
            unreachable_clause::Finding::MatchUnreachableClause {
            unreachable_clause::Finding::MatchUnreachableClause {
            unreachable_clause::Finding::MatchUnreachableClause {
            unreachable_clause::Finding::MatchUnreachableClause {
            var("m"),
            var("p"),
            var("q"),
            var("x"),
            var("y"),
            var("ys"),
            written_as: Form::Clauses,
            }),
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
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        6,
        ],
        Box::new(Of {
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        sample(
        Some("f"),
        vec![
        })
    );
    // every form of a place: an implicit one that is left out, an implicit one that is written, a nested constructor, a tuple, a dimension, what the equations decided
    ]
    Advice, Sample, Terms, asked, at, clause, con, declared, name, of_an_elim, of_f, place, quoted,
    depends_on_unadmitted, expected_data_type, expected_function_type, expected_record,
    Derived, Form, HeadKind, Missing, Of, PatPlace, PatStep, Premise, Rule, Skeleton,
    expected_type, missing_cases, not_exact_split, overlapping_clauses, scope, unreachable_clause,
    held_to_the_form(samples(&Terms::harvested()));
    let every_place = skeleton(
    let of_every_place = || {
    NamedItem, cannot_infer, clause_not_confirmed, constructor_arity, constructor_of_wrong_type,
    pinned("tree", samples(&Terms::harvested()));
    sample, skeleton, var,
    SkeletonHolds, SkeletonPlace, WrittenAs,
    use Advice::{Bears, None as NoAdvice};
    vec![
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The tree, and what a pattern may be (the matches specification, sections 4, 5, 8, 12 and 13): samples of their refusals.
fn each_says_what_to_write_and_says_it_first() {
fn the_words_are_the_goldens() {
pub(super) fn samples(s: &Terms) -> Vec<Sample> {
use crate::matter::matches::{
use crate::matter::reason::{self, Reason};
use crate::matter::type_mismatch::Finding as Mismatch;
use crate::matter::{
use super::{
use super::{held_to_the_form, pinned};
}
}
}
};
};
};
