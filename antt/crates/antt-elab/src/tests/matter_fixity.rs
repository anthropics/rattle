








                "ROW {k} SAYS {:?}\nROW {k} WANTED {:?}",
                .collect();
                .map(|e| code(e).map_or_else(|| e.words().into_owned(), String::from))
                e.words(),
                SAYS[k]
            "L.Main",
            "{text}"
            &mut MemoryModules(files.into_iter().collect()),
            &mut self,
            &mut self,
            (self.session).unscoped(toks, globals, file, group, names, err)
            ));
            CheckOptions::on(stack),
            continue;
            e.kind,
            e.message.matter().expect("it has a code").kind(),
            entry,
            err: &ScopeError,
            file: FileId,
            globals: &mut GlobalTable,
            globals: &mut GlobalTable,
            group: &Scoped,
            group: Option<TokIx>,
            let told: Vec<_> = all()
            names: &[(TokIx, GlobalKind, Option<Span>)],
            None => format!("{NUMBERS}{OPERATORS}{text}"),
            self.session.admit(toks, globals, group)
            self.told.push(err.clone());
            Some(text) => format!("{NUMBERS}{text}"),
            toks: Toks<'_>,
            toks: Toks<'_>,
            wrong.push(format!(
            wrong.push(format!("ROW {k} FOUND {found}\nROW {k} WANTED {wanted}"));
            wrong.push(format!("ROW {k} NOT FOUND AMONG {told:?}"));
        "-- no operators\n+ : ℕ\n+ = zero\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\n◌+◌ a b = a\n\nt : ℕ\nt = +\n",
        "-- no operators\ndata A : Type 0 where\n  ⊕ : A\n\ndata B : Type 0 where\n  ⊕ : B\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ a b = a\n\nt : A\nt = ⊕\n",
        "-- no operators\ndata A : Type 0 where\n  ⊕ : A\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ a b = a\n\nt : A\nt = ⊕\n",
        "`◌⊕◌` is used as an operator but no fixity for it is in scope; it is imported without one, and a fixity can only be declared in the module that declares the name (it travels with the export): declare it there, or apply it prefix here (`◌⊕◌ x y`)"
        "infix 0 if◌so◌\nif◌so◌ : ℕ → ℕ → ℕ\nif◌so◌ a b = b\n\nt : ℕ\nt = if\n",
        "infix 3 √◌\n√◌ : ℕ → ℕ\n√◌ a = a\n\ninfix 4 √◌∶◌\n√◌∶◌ : ℕ → ℕ → ℕ\n√◌∶◌ a b = a\n\nt : ℕ\nt = √ zero\n",
        "infix 3 ◌⊢◌\n◌⊢◌ : ℕ → ℕ → ℕ\n◌⊢◌ a b = a\n\ninfix 3 ◌⊢◌!\n◌⊢◌! : ℕ → ℕ → ℕ\n◌⊢◌! a b = a\n\nt : ℕ\nt = zero ⊢ zero ! !\n",
        "infixl 3 ◌⊢◌\n◌⊢◌ : ℕ → ℕ → ℕ\n◌⊢◌ a b = a\n\ninfixr 3 ◌⊢◌∶◌\n◌⊢◌∶◌ : ℕ → ℕ → ℕ → ℕ\n◌⊢◌∶◌ a b c = a\n\nt : ℕ\nt = zero ⊢ zero\n",
        "infixl 3 ◌⊢◌\n◌⊢◌ : ℕ → ℕ → ℕ\n◌⊢◌ a b = a\n\n◌⊢◌∶◌ : ℕ → ℕ → ℕ → ℕ\n◌⊢◌∶◌ a b c = a\n\nt : ℕ\nt = zero ⊢ zero\n",
        "L.A".to_string(),
        "mod _ (m : record { ◌⊕◌ : ℕ → ℕ → ℕ }) where\n  open m use ◌⊕◌\n\n  t : ℕ\n  t = zero ⊕ zero\n",
        "mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n  t : ℕ\n  t = zero ⊕ zero\n",
        "pub data N : Type 0 where\n  z : N\n\npub ◌⊕◌ : N → N → N\n◌⊕◌ a b = a\n".to_string(),
        "record R : Type 0 where\n  one : ℕ\n\nmod _ (r : R) where\n  open r use one as +\n\n  t : ℕ\n  t = +\n",
        "record R : Type 0 where\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  q : zero ⊕ zero\n",
        "t : (ℕ → ℕ → ℕ) → ℕ\nt = λ ◌⊕◌. zero ⊕ zero\n",
        "t : Type 0\nt = ℕ (x : ℕ) × ℕ\n",
        "t : Type 0\nt = ℕ + (x : ℕ) × ℕ\n",
        "t : Type 0\nt = ℕ × × ℕ\n",
        "t : Type 0\nt = ⟨ (x : ℕ) × ℕ ⟩\n",
        "t : Type 0\nt = ⟨ ℕ → ℕ ⟩\n",
        "t : ℕ\nt = (+ zero)\n",
        "t : ℕ\nt = (zero +)\n",
        "t : ℕ\nt = +◌\n",
        "t : ℕ\nt = if zero then zero + else zero\n",
        "t : ℕ\nt = if zero then zero ⟩\n",
        "t : ℕ\nt = if zero then zero\n",
        "t : ℕ\nt = if zero zero\n",
        "t : ℕ\nt = if λ x. x then zero else zero\n",
        "t : ℕ\nt = if\n",
        "t : ℕ\nt = if◌thenelse◌ zero\n",
        "t : ℕ\nt = suc ~ zero\n",
        "t : ℕ\nt = suc ◌+ zero\n",
        "t : ℕ\nt = zero ! {x = zero}\n",
        "t : ℕ\nt = zero * + zero\n",
        "t : ℕ\nt = zero * ~ zero\n",
        "t : ℕ\nt = zero * ◌+ zero\n",
        "t : ℕ\nt = zero + [ 0 = 0 ↦ zero ]\n",
        "t : ℕ\nt = zero + zero ∸ zero\n",
        "t : ℕ\nt = zero + {x = zero}\n",
        "t : ℕ\nt = zero +\n",
        "t : ℕ\nt = zero then zero\n",
        "t : ℕ\nt = zero ∘ zero\n",
        "t : ℕ\nt = zero ≟ zero ≟ zero\n",
        "t : ℕ\nt = ⟨ + zero ⟩\n",
        "t : ℕ\nt = ⟨ ⟩\n",
        "{NUMBERS}record R : Type 0 where\n  x : ℕ\n\nr : R\nr = record {{ x = zero }}\n\nopen r use ◌*◌\n\nu : ℕ\nu = zero * zero\n"
        "◌‼ : ℕ → ℕ\n◌‼ a = a\n\nt : ℕ\nt = zero ‼\n",
        "◌⟨◌⟩◌ : ℕ → ℕ → ℕ → ℕ\n◌⟨◌⟩◌ a b c = a\n\nt : ℕ\nt = zero ⟨ zero ⟩ zero\n",
        )
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        ) -> Vec<(TokIx, GlobalId)> {
        );
        .expect("a declaration is not checked");
        .expect("it is refused");
        .find(|e| e.kind == ScopeErrorKind::NotChecked)
        .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
        assert_eq!(
        assert_eq!(e.message.since(), Since::Whole, "{text}");
        check_with(
        e.words(),
        fn admit(
        fn unscoped(
        if found != wanted {
        if SAYS.get(k).copied() != Some(&*e.words()) {
        let all = || (c.stopped.iter()).chain(c.decls.iter().flat_map(|d| d.errors.iter()));
        let c = check(src.clone());
        let code = |e: &ElabError| e.message.matter().map(|found| found.code());
        let found = short(e, &src);
        let Some(e) = all().find(|e| code(e) == wanted["code"].as_str()) else {
        let src = match text.strip_prefix("-- no operators\n") {
        let wanted: serde_json::Value = serde_json::from_str(matter).expect(matter);
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"section"}}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"section"}}}],"code":"operand-missing-at-the-end"}"#,
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"a-tail-reaches-as-far-right-as-it-can"}}],"code":"name-part-cannot-stand-here","operators":["if◌then◌else◌"],"part":"then"}"#,
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"cut-by-an-arrow","operators":["⟨◌⟩"]}}],"at_the_end":true,"begun":["⟨◌⟩"],"code":"name-part-expected-to-continue-an-operator","expected":["⟩"],"only_part_read":"⟨"}"#,
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"+ = scratch.T.+"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"+"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"⊕ = scratch.T.⊕"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"⊕"}"#,
        r#"{"added":[{"form":"noted-by-the-scope-checker","note":{"form":"the-part-hides-a-name","name":"⊕"}}],"awaited":false,"code":"operand-missing-before-a-name-part","part":"⊕"}"#,
        r#"{"at_the_end":false,"begun":["if◌then◌else◌"],"code":"name-part-expected-to-continue-an-operator","expected":["else"],"only_part_read":null}"#,
        r#"{"at_the_end":true,"begun":["if◌then◌else◌"],"code":"name-part-expected-to-continue-an-operator","expected":["else"],"only_part_read":null}"#,
        r#"{"at_the_end":true,"begun":["if◌then◌else◌"],"code":"name-part-expected-to-continue-an-operator","expected":["then"],"only_part_read":"if"}"#,
        r#"{"awaited":false,"code":"operand-missing-before-a-name-part","part":"+"}"#,
        r#"{"awaited":true,"code":"operand-missing-before-a-name-part","part":"else"}"#,
        r#"{"before":"+","code":"argument-place-of-an-operator-is-empty","ended_by":["⟩"],"only_part_read":"⟨","operators":["⟨◌⟩"]}"#,
        r#"{"before":null,"code":"argument-place-of-an-operator-is-empty","ended_by":["so","then"],"only_part_read":"if","operators":["if◌so◌","if◌then◌else◌"]}"#,
        r#"{"before":null,"code":"argument-place-of-an-operator-is-empty","ended_by":["then"],"only_part_read":"if","operators":["if◌then◌else◌"]}"#,
        r#"{"before":null,"code":"argument-place-of-an-operator-is-empty","ended_by":["⟩"],"only_part_read":null,"operators":["⟨◌⟩"]}"#,
        r#"{"code":"application-of-an-operator-as-an-argument","operators":["~◌"],"part":"~"}"#,
        r#"{"code":"argument-in-braces-begins-an-operand"}"#,
        r#"{"code":"cannot-continue-the-expression"}"#,
        r#"{"code":"expression-on-the-left-binds-looser","fixity":{"assoc":{"form":"left"},"level":9},"level_on_the_left":3}"#,
        r#"{"code":"first-name-part-shared-but-not-a-fixity","first":{"fixity":{"assoc":{"form":"left"},"level":3},"operator":"◌⊢◌"},"other":{"fixity":null,"operator":"◌⊢◌∶◌"}}"#,
        r#"{"code":"first-name-part-shared-but-not-a-fixity","first":{"fixity":{"assoc":{"form":"left"},"level":3},"operator":"◌⊢◌"},"other":{"fixity":{"assoc":{"form":"right"},"level":3},"operator":"◌⊢◌∶◌"}}"#,
        r#"{"code":"first-name-part-shared-but-not-a-level","first":"√◌","first_level":3,"other":"√◌∶◌","other_level":4}"#,
        r#"{"code":"looser-prefix-operator-as-an-operand","least_level":8,"level":1,"operator":"~◌"}"#,
        r#"{"code":"looser-section-as-an-operand","least_level":8,"level":6,"operator":"◌+◌"}"#,
        r#"{"code":"name-part-cannot-stand-here","operators":["if◌then◌else◌"],"part":"then"}"#,
        r#"{"code":"not-checked-for-an-operator-of-a-refused-open","operator":"◌*◌"}"#,
        r#"{"code":"operand-missing-at-the-end"}"#,
        r#"{"code":"operand-missing-before-times"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"among-the-fields"},"operator":"◌⊕◌"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"in-its-module-block"},"operator":"◌⊕◌"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"in-the-block-of-the-open-line"},"operator":"◌⊕◌"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"in-the-module-that-declares-it"},"operator":"◌⊕◌"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"nowhere"},"operator":"◌⊕◌"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"where-it-is-declared"},"operator":"◌‼"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"where-it-is-declared"},"operator":"◌∘◌"}"#,
        r#"{"code":"operator-with-no-fixity-in-scope","could_be_declared":{"form":"where-it-is-declared"},"operator":"◌⟨◌⟩◌"}"#,
        r#"{"code":"operators-of-one-level-side-by-side","earlier":{"assoc":{"form":"left"},"level":6},"later":{"assoc":{"form":"right"},"level":6}}"#,
        r#"{"code":"operators-of-one-level-side-by-side","earlier":{"assoc":{"form":"non"},"level":4},"later":{"assoc":{"form":"non"},"level":4}}"#,
        r#"{"code":"restriction-begins-an-operand"}"#,
        r#"{"code":"section-as-an-argument","operator":"◌+◌"}"#,
        r#"{"code":"section-fills-an-inner-place","operator":"if◌then◌else◌"}"#,
        r#"{"code":"section-needs-an-operand-on-its-left","operator":"◌+◌"}"#,
        r#"{"code":"sigma-binder-after-an-operand"}"#,
        r#"{"code":"sigma-type-as-an-operand-that-binds-tighter","least_level":7}"#,
        r#"{"code":"something-after-the-body-of-a-sigma-type"}"#,
        session: FakeSession { file },
        session: FakeSession,
        told: Vec::new(),
        told: Vec<ScopeError>,
        }
        }
        }
        }
        };
        };
    "`then` is a name part of `if◌then◌else◌` and cannot stand here; if a variable of that name is meant, rename it or write `(then)`",
    "`then` is a name part of `if◌then◌else◌` and cannot stand here; if a variable of that name is meant, rename it or write `(then)`; or, if it goes on with an operator begun further left: the λ, `let` or `do` between them reaches as far right as it can, so parenthesize the λ, `let` or `do`",
    "`~` begins an application of `~◌` here, which must be parenthesized to be an argument",
    "`~◌` (level 1) begins an operand here that a tighter operator takes; parenthesize the `~◌` application",
    "`√◌` and `√◌∶◌` share their first name part but not a level; give them one, or apply one prefix",
    "`◌‼` is used as an operator but no fixity for it is in scope; declare one where it is declared (`infixl 20 ◌‼`, say) or apply it prefix (`◌‼ x`)",
    "`◌∘◌` is used as an operator but no fixity for it is in scope; declare one where it is declared (`infixl 20 ◌∘◌`, say) or apply it prefix (`◌∘◌ x y`)",
    "`◌⊕◌` is used as an operator but no fixity for it is in scope; an `open` or `use` line brought it without one: declare one among the declarations of that line's block (`infixl 20 ◌⊕◌`, say) or apply it prefix (`◌⊕◌ x y`)",
    "`◌⊕◌` is used as an operator but no fixity for it is in scope; declare one among the record's fields (`infixl 20 ◌⊕◌`, say) or apply it prefix (`◌⊕◌ x y`)",
    "`◌⊕◌` is used as an operator but no fixity for it is in scope; declare one in its `mod _` block (`infixl 20 ◌⊕◌`, say, among the block's declarations) or apply it prefix (`◌⊕◌ x y`)",
    "`◌⊕◌` is used as an operator but no fixity for it is in scope; only a declared name, a `mod _` parameter or a record field can be given one, and this name is bound by another binder (a λ, a Π or `×`, a pattern, a `let`, a case, a `data` or `record` parameter); apply it prefix (`◌⊕◌ x y`)",
    "`◌⊢◌` and `◌⊢◌∶◌` share their first name part but not a fixity; give them the same fixity, or apply one of them prefix (`◌⊢◌∶◌ x y z`)",
    "`◌⊢◌` and `◌⊢◌∶◌` share their first name part but not a fixity; give them the same fixity, or apply one of them prefix (`◌⊢◌∶◌ x y z`)",
    "`◌⟨◌⟩◌` is used as an operator but no fixity for it is in scope; declare one where it is declared (`infixl 20 ◌⟨◌⟩◌`, say) or apply it prefix (`◌⟨◌⟩◌ x y z`)",
    "a dependent pair type `(x : A) × …` extends to the end of the expression it stands in, but something follows its body here; parenthesize the Σ type",
    "a restriction `[ φ ↦ u ]` follows the type it restricts",
    "a section of `if◌then◌else◌` may fill only its first or last argument place from the context; write a λ for this one",
    "a Σ binder `(x : A) ×` cannot follow an operand; it begins a type",
    "a Σ type `(x : A) × …` in an operand position that binds tighter; parenthesize it",
    "an argument in braces or in `⦃ ⦄` follows the function it is given to",
    "an operand is missing at the end (note: a section has a `◌` where an operand is left out, `(a +◌)`, `(◌+ a)`)",
    "an operand is missing at the end",
    "an operand is missing before `+` (here `+` is read as part of an operator; to use the name `+` that is in scope, write `(+)`)",
    "an operand is missing before `+` (here `+` is read as part of an operator; to use the name `+` that is in scope, write `(+)`)",
    "an operand is missing before `+` (note: a section has a `◌` where an operand is left out, `(a +◌)`, `(◌+ a)`)",
    "an operand is missing before `+`",
    "an operand is missing before `+`: `⟨` is the first name part of `⟨◌⟩`, which wants one before `⟩`; if a variable `⟨` was meant, write `(⟨)` for an existing one, or give a new one another name",
    "an operand is missing before `else`",
    "an operand is missing before `×`",
    "an operand is missing before `⊕` (here `⊕` is read as part of an operator; to use the name `⊕` that is in scope, write `(⊕)`)",
    "an operand is missing before `⊕` (here `⊕` is read as part of an operator; to use the name `⊕` that is in scope, write `(⊕)`)",
    "an operand is missing here: `if` is the first name part of `if◌so◌` / `if◌then◌else◌`, which want one before `so` / `then`; if a variable `if` was meant, write `(if)` for an existing one, or give a new one another name",
    "an operand is missing here: `if` is the first name part of `if◌then◌else◌`, which wants one before `then`; if a variable `if` was meant, write `(if)` for an existing one, or give a new one another name",
    "an operand is missing here: `⟨◌⟩` wants one before `⟩`",
    "expected `else` to continue `if◌then◌else◌` begun here",
    "expected `else` to continue `if◌then◌else◌` begun here",
    "expected `then` to continue `if◌then◌else◌` begun here; if a variable `if` was meant, write `(if)` for an existing one, or give a new one another name",
    "expected `⟩` to continue `⟨◌⟩` begun here; if a variable `⟨` was meant, write `(⟨)` for an existing one, or give a new one another name (`⟨◌⟩` cannot hold a bare `→`: put the arrow and its two sides in parentheses)",
    "non-associative operators of one level side by side; parenthesize",
    "operators of one precedence level whose associativity does not let them stand side by side (left with right, either with non; a prefix operator's operand admits only right-associative operators of its level); parenthesize",
    "the expression on the left binds looser than this operator takes; parenthesize it",
    "this cannot continue the expression",
    "this section needs an operand on its left; parenthesize it together with one",
    "this section of `◌+◌` (level 6) begins an operand here that a tighter operator takes; parenthesize it",
    "this section of `◌+◌` must be parenthesized to be an argument",
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (s.file(&cst.file, &mut listening)).expect("the file goes on");
    )
    )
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
    );
    );
    )];
    .expect("it is JSON");
    .expect("it is JSON");
    // (a definition of the part's spelling, declared before the operator: the item)
    // (a name that an `open` line gave: its spelling alone)
    // (it fills a parenthesis: perhaps a section)
    // (one constructor: the item too)
    // (one of the two has none)
    // (the example of a prefix application has a letter for each of the operator's places: one, and three)
    // (the first part of an infix operator)
    // (the part that the `if` awaits next)
    // (two constructors that share the spelling: the spelling alone)
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    assert_eq!(
    assert_eq!(note.message.since(), Since::Whole);
    assert_eq!(note.span.text(&src), "*");
    assert_eq!(SAYS.len(), ROWS.len());
    assert_eq!(short(&ElabError::from(note.clone()), &src), wanted);
    assert_eq!(short(e, entry), wanted, "{}", e.words());
    for (k, (text, matter)) in ROWS.iter().enumerate() {
    impl Admit for Listening {
    let (mut globals, file) = (GlobalTable::default(), FileId(0));
    let (toks, cst) = crate::parse_file(&src, stack).expect("it parses");
    let c = antt_terms::with_large_stack(move |stack| {
    let e = (c.stopped.as_ref())
    let entry = "from L.A use N, z, ◌⊕◌\n\nt : N\nt = z ⊕ z\n";
    let files = [(
    let mut listening = Listening {
    let mut s = Scoper::new(&src, &toks, &cst, file, &mut globals, stack);
    let mut wrong = Vec::new();
    let note = (listening.told.iter())
    let src = format!(
    let stack = antt_terms::StackBudget::UNLIMITED;
    let wanted: serde_json::Value = serde_json::from_str(
    let wanted: serde_json::Value = serde_json::from_str(
    struct Listening {
    use crate::ast::GlobalId;
    use crate::scope::*;
    use crate::session::{CheckOptions, MemoryModules, check_with};
    use crate::span::Span;
    use crate::token::TokIx;
    use super::scope::FakeSession;
    }
    }
    }
    });
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! no word prints. (Two findings that only a table of operators given by hand draws: `super::fixity`. One that nothing is known to draw: `crate::matter::tests`.)
//! What the operator parser finds (`crate::fixity`), each finding on a real text: what a Rust caller gets, field by field. EVERY FIELD OF EACH VARIANT IS ASSERTED: nothing else reads those that
/// (`Checked::decls`, `notes`): so the matter is read where the scope checker tells its session of the group.
/// An operator that is imported with no fixity can be given one only where it is declared.
/// Each row: a text, which stands after the natural numbers and [`OPERATORS`] (after the numbers alone, if its first line says so); the matter of the first error that has the row's code,
/// every field, with what was added to the message since, as the report writes it ([`short`]).
/// The note on a declaration that is not checked for want of the fixity of an operator that a refused `open` would have brought. The session keeps a note's words alone
/// The operators of the rows' texts.
/// What each row's error says, whole, in the rows' order. Only a test that spells a finding's sentence keeps its wording from changing unnoticed.
];
];
const OPERATORS: &str = "infixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\n◌+◌ a b = a\n\ninfixl 7 ◌*◌\n◌*◌ : ℕ → ℕ → ℕ\n◌*◌ a b = a\n\ninfixr 6 ◌∸◌\n◌∸◌ : ℕ → ℕ → ℕ\n◌∸◌ a b = a\n\ninfix 4 ◌≟◌\n◌≟◌ : ℕ → ℕ → ℕ\n◌≟◌ a b = a\n\ninfix 0 if◌then◌else◌\nif◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ a b c = b\n\n⟨◌⟩ : ℕ → ℕ\n⟨◌⟩ a = a\n\ninfix 1 ~◌\n~◌ : ℕ → ℕ\n~◌ a = a\n\ninfixl 9 ◌!\n◌! : ℕ → ℕ\n◌! a = a\n\n◌∘◌ : ℕ → ℕ → ℕ\n◌∘◌ a b = a\n\n";
const ROWS: &[(&str, &str)] = &[
const SAYS: &[&str] = &[
fn an_imported_operator_with_no_fixity() {
fn each_finding_has_its_fields() {
fn the_note_on_an_operator_of_a_refused_open() {
use crate::elab::error::ElabError;
use crate::message::Since;
use super::matter_term::{NUMBERS, check, short};
}
}
}
