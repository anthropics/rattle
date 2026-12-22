





































































































































































































































































































































































































































































































































































































                        Some(definition.rsplit('.').next().unwrap_or(definition))
                    _ => None,
                    crate::elab::error::Related::Abstract { definition } => {
                    }
                "`grw` cannot use `a`: its type ends in no relation applied to two sides, as `R a b` is",
                "`grw` cannot use `any`: both its sides are bare variables, so it would fit everything, and it is no transitivity `R a b → R b c → R a c`",
                "`grw` cannot use `any`: it carries a proof under an argument of its own, as `R (G a) (G b)` does, and an argument applied or eliminated fits no place",
                "`grw` cannot use `zero` as it stands: the kernel infers no type for it (a constructor, a λ, a record value and the like are only checked), and `grw` applies its entries to what it finds. Declare a lemma for it, with a signature, and list that",
                "`grw` needs a rule in its list: a lemma that ends in `R a b` and is no congruence, transitivity or reflexivity",
                "`grw`: `←` turns a rule round, and `← id⊢` is no rule: drop the `←`. It is used whichever way the walk needs it",
                "`grw`: `←` turns a rule round, and `← monoL` is no rule: drop the `←`. It is used whichever way the walk needs it",
                "`grw`: `←` turns a rule round, and `← via` is no rule: drop the `←`. It is used whichever way the walk needs it",
                "`grw`: `←` turns a rule round, and `← via` is no rule: drop the `←`. It is used whichever way the walk needs it",
                "`grw`: after the last rule the goal is `ent (sep d b) (d ∗ b)`, which no reflexivity of the list proves. Give a proof of it as a last argument, `grw L t`",
                "`grw`: after the last rule the goal is `ent (sep d b) (d ∗ c)`, which no reflexivity of the list proves. Give a proof of it as a last argument, `grw L t`",
                "`grw`: no transitivity of the list fits the goal `a ∗ d ⊢ a ∗ d`. List a lemma of the form `R a b → R b c → R a c` for the goal's relation",
                "`grw`: no transitivity of the list fits the goal `Pr → Pr`. If `via` is meant, write the arguments that the goal does not show, such as the structure that its relation comes from. Otherwise list a lemma of the form `R a b → R b c → R a c` for the goal's relation",
                "`grw`: the goal is not yet determined — it mentions ?0 (the implicit argument {Q} of `ignore`). `grw` goes by that, and waits until it is known",
                "`grw`: the goal is not yet determined — it mentions ?0 (the implicit argument {Q} of `ignore`). `grw` walks a side of the goal only once that side is fully determined, and this rule rewrites nothing in the other",
                "`grw`: the goal is not yet determined — it mentions ?0 (the implicit argument {T} of `ignore-all`). `grw` reads the goal's two sides by a listed transitivity, and none fits the goal as far as it is determined",
                "`grw`: this rule rewrites nothing in the goal `a ∗ d ⊢ a ∗ d`. It looks for an instance of the left side of `ab`, and only where a listed congruence reaches. No listed congruence goes into `a ∗ d`",
                "`grw`: this rule rewrites nothing in the goal `a ∗ d ⊢ a ∗ d`. It looks for an instance of the left side of `bc`, and only where a listed congruence reaches",
                "`grw`: this rule rewrites nothing in the goal `a ⊢ b`. It looks for an instance of the left side of `h`, and only where a listed congruence reaches",
                "`grw`: this rule rewrites nothing in the goal `a ⊢ d ∗ a`. It looks for an instance of the left side of `h`, and only where a listed congruence reaches. An instance stands there that does not show all of the rule's arguments: write them. No listed congruence goes into `d ∗ a`",
                "`grw`: this rule rewrites nothing in the goal `b ∗ d ⊢ a ∗ d`. It looks for an instance of the right side of `← ab`, and only where a listed congruence reaches. An instance stands where only a lemma that runs the other way would be sound: `grw` uses no symmetry",
                "`grw`: this rule rewrites nothing in the goal `le (tr 40) (tr 40)`. It looks for an instance of the left side of `down`, and only where a listed congruence reaches. No listed congruence goes into `lf`",
                "`grw`: this rule rewrites nothing in the goal `R (Box (Box U)) (box (box u)) (box (box u))`. It looks for an instance of the left side of `h`, and only where a listed congruence reaches. The left side of `only-trees` fits `box (box u)`, but what that gives for its argument `x` is not of the argument's type, so `grw` did not look inside `box (box u)`",
                "`grw`: what is left of the goal after the last rule is not yet determined — it mentions ?0 (the implicit argument {Q} of `ignore`). `grw L` closes it by a reflexivity only once it is fully determined: give a proof of it as a last argument, `grw L t`",
                "a-constructor",
                "a-level",
                "a-rule",
                "another-relation",
                "at-a-later-stage",
                "closes-open",
                "deep-constructor",
                "fits-all",
                "left-open",
                "no-goal",
                "no-reflexivity",
                "no-relation",
                "no-type",
                "nothing",
                "nothing-there",
                "of-another-type",
                "only-under-a-binder",
                "open-right",
                "other-way",
                "stops-short",
                "The right side of `odd-mono` fits `box u0`, but `grw` could not use it there, and did not look inside `box u0`"
                "this rule rewrites nothing in the goal",
                "two-deep",
                "under-a-projection",
                "under-binders",
                "under-its-own",
                "x0",
                "x1",
                "x2",
                "x3",
                "x4",
                "x5",
                "x6",
                "x7",
                "x8",
                "{m}"
                "{n}: {} steps",
                "{n}: {} steps",
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                .2
                .and_then(Matter::by_a_tactic)
                .and_then(Matter::by_a_tactic)
                .collect();
                .contains("No listed congruence goes into")
                .expect("a tactic's own finding");
                .expect("a tactic's own finding");
                .filter_map(|r| match r {
                1 => leaf.to_string(),
                _ => format!("z{}", i - 1),
                assert_eq!(s, Status::Rejected, "{n}");
                assert_ne!(k, Some(EK::Internal), "{n}: {m}");
                c,
                d.steps.elaboration
                d.steps.elaboration
                d.steps.elaboration < 200_000,
                d.steps.elaboration < 20_000,
                EK::RewriteNoOccurrence,
                let (s, k, m) = verdict(c, n);
                n,
                panic!("{by:?}")
                panic!("{by:?}")
                panic!("{finding:?}")
                })
            !verdict(c, "bare")
            "\
            "\
            "\
            "\
            "\
            "\
            "`grw` cannot use `any`: both its sides are bare variables",
            "`grw` cannot use `zero` as it stands: the kernel infers no type for it",
            "`grw`: this rule rewrites nothing in the goal `Rel (Box U) w (box u0)`. It looks for an instance of the left side of `h`, and only where a listed congruence reaches. The right side of `odd-mono` fits `box u0`, but does not show its argument `B`, so `grw` did not look inside `box u0`: give that argument in the list",
            "an argument applied or eliminated fits no place",
            "another-relation",
            "bare",
            "closes-open",
            "does not show all of the rule's arguments",
            "does not show its argument `P''`",
            "ends in no relation",
            "fits `box u0`, but does not show its argument `B`, so `grw` did not look inside",
            "fits-all",
            "grw (monoL, monoR, ab) (id⊢ (a ∗ d))",
            "grw (via, ab) (id⊢ (a ∗ d))",
            "grw (via, monoL, monoR) (id⊢ (a ∗ d))",
            "grw (via, monoL, monoR, a) (id⊢ (a ∗ d))",
            "grw (via, monoL, monoR, bc) (id⊢ (a ∗ d))",
            "grw (via, monoL, monoR, ← via, ab) (id⊢ (a ∗ d))",
            "is no rule: drop the",
            "is not of the argument's type",
            "left-open",
            "needs a rule in its list",
            "No listed congruence goes into",
            "no transitivity of the list fits the goal",
            "no transitivity of the list fits the goal",
            "no-goal",
            "no-relation",
            "no-type",
            "none fits the goal as far as it is determined",
            "nothing-behind-a-definition",
            "of-another-type",
            "only a lemma that runs the other way would be sound",
            "other-way",
            "over-a-record",
            "over-a-type",
            "rewrites nothing",
            "rewrites nothing",
            "rewrites nothing",
            "rewrites nothing",
            "rewrites nothing",
            "right",
            "right",
            "round-nothing",
            "The right side of `odd-mono` fits `box u0`, but does not show its argument `B`",
            "this rule rewrites nothing",
            "under-its-own",
            "what is left of the goal after the last rule",
            "x",
            "{:?}",
            "{m}"
            "{m}"
            "{m}"
            "{m}"
            "{m}"
            "{m}"
            "{PRE}\n  x : a ∗ d ⊢ a ∗ d\n  x = grw (via, id⊢, monoL, monoR, ← {marked}, ab) (id⊢ (a ∗ d))\n"
            "{said}"
            "{stopped_at:?}"
            "{told}"
            "{unfinished:?}"
            "{}",
            &[
            &[
            &["contra-under", "twice-round", "left-first", "right-first"],
            &["goal-before", "goal-both"],
            &["goal-before-other"],
            &["goal-no-h"],
            &["goal-one-cong-a", "goal-one-cong-b", "goal-one-cong-c", "goal-only-cr"],
            &["goal-phantom"],
            &["goal-read", "goal-written"],
            &["goal-read", "goal-written"],
            &["goal-right", "goal-good", "goal-both-a", "goal-both-b"],
            &[],
            &[],
            &[],
            &[],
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
            ("a ∗ d ⊢ a ∗ d", Some("ab"), false)
            ("hidden", Some("hide")),
            ("nothing", None),
            ("through-a-blank", Some("hide")),
            ("written-twice", None),
            (&*goal.print(), rule.text(), *back),
            (by.tactic().map(|t| t.spelled()), by.class()),
            (s, k),
            (s, k),
            (s, k),
            (s, k),
            (s, k),
            (s, k.clone()),
            (Some("grw"), Class::NotDeterminedYet)
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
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
            );
            );
            ..
            ..
            ..
            .and_then(Matter::by_a_tactic)
            .and_then(Matter::by_a_tactic)
            .and_then(Matter::by_a_tactic)
            .and_then(|by| by.as_a())
            .decls
            .expect("a finding of grw's")
            .expect("a report");
            .expect("a tactic's own finding");
            .expect("a tactic's own finding");
            .find(|d| d.name == "wrong-end")
            .finding();
            .found(elsewhere)
            .iter()
            .message
            // (an entry is quoted as it is written, with its mark)
            ],
            ],
            admitted(c, proved);
            and_more_stopped,
            assert!(
            assert!(
            assert!(m.contains("which no reflexivity of the list proves"), "{m}");
            assert!(m.contains(&why), "{why:?} in {m:?}");
            assert!(matches!(finding, Finding::ListHasNoRule), "{finding:?}");
            assert_eq!(
            assert_eq!((entry.text(), is), (Some(&*format!("← {marked}")), &what));
            assert_eq!((entry.text(), why), (Some("a"), &NoKind::EndsInNoRelation));
            assert_eq!((s, k), (Status::Rejected, Some(EK::TacticRefused)), "{m}");
            assert_eq!((s, k), (Status::Rejected, Some(kind)), "{m}");
            assert_eq!(abstracts, waits_for.into_iter().collect::<Vec<_>>(), "{n}");
            assert_eq!(by.tactic().map(|t| t.spelled()), Some("grw"));
            assert_eq!(class, Class::CallIllFormed);
            assert_eq!(class, Class::EntryUnusable);
            assert_eq!(d.errors[0].kind, EK::RewriteNoOccurrence, "{n}");
            assert_eq!(d.status, Status::Rejected, "{n}");
            back,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            c,
            d.notes
            d.notes.iter().any(|(_, m)| m.starts_with(left)),
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteNoOccurrence,
            EK::RewriteUndetermined,
            EK::RewriteUndetermined,
            EK::TacticRefused,
            EK::TacticRefused,
            EK::TacticRefused,
            EK::TacticRefused,
            EK::TacticRefused,
            EK::TacticRefused,
            EK::TacticRefused,
            EK::TacticRefused,
            Finding::EntryHasNoInferredType { entry } if entry.text() == Some("zero")
            Finding::EntryIsOfNoKind { entry, why: NoKind::FitsEverything } if entry.text() == Some("any")
            for n in refused {
            format!("  abbrev x{n} : Pr\n  x{n} = sep x{m} x{m}\n\n")
            format!("ex Pr (λ x{n}. {body})")
            format!("let z{i} : Pr = sep {half} {half} in ")
            found(c, "fits-all"),
            found(c, "no-type"),
            goal,
            let (s, k, m) = verdict(c, "x");
            let (s, k, m) = verdict(c, n);
            let (s, k, m) = verdict(c, name);
            let abstracts: Vec<&str> = (d.errors[0].related.iter())
            let by = (d.errors[0].message.matter())
            let by = (d.errors[0].message.matter())
            let d = (c.decls.iter().find(|d| d.name == "x")).expect("a report");
            let d = (c.decls.iter().find(|d| d.name == "x")).expect("a report");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            let d = (c.decls.iter().find(|d| d.name.ends_with(n))).expect("reported");
            let Finding::EntryIsOfNoKind { entry, why } = finding else {
            let half = match i {
            let m = n - 1;
            let Some(Failure::Grw(finding)) = failure(by) else {
            let Some(Finding::MarkOnNoRule { entry, is }) = by.as_a() else {
            look(by.class(), finding);
            matches!(&unfinished.fell_at, WhereItFell::ArgumentNotShown { argument } if argument.spelled() == "B"),
            needs: Needs::WhatIsLeft,
            panic!("{:?}", found(c, "right"))
            panic!("{by:?}")
            panic!("{by:?}")
            panic!("{finding:?}")
            refusal,
            refused(
            refused(c, n, EK::RewriteUndetermined, "is not yet determined");
            rule,
            said.contains(
            Some(EK::RewriteUndetermined),
            stopped_at,
            stopped_at.contains(&ShownTerm::NotWritten(NotWritten::TooManySteps)),
            told.contains("`mono` fits `f c x`, but `grw` does not prove its premise `Ok c`"),
            unfinished.fell_at = WhereItFell::Elsewhere;
            unfinished: Some(unfinished),
            unfinished: Some(unfinished),
            verdict(c, "t").1,
            verdict(c, "t").2
            }
            };
            };
            };
            };
        "data Bit : Type 0 where\n  zero : Bit\n\n{PRE}
        "data D : Type 0 where
        "data D : Type 0 where
        "data ℕ : Type 0 where
        "grw (via, monoL, monoR) (id⊢ (a ∗ d))",
        "grw (via, monoL, monoR, a) (id⊢ (a ∗ d))",
        "record Tw (A : Type 0) : Type 0 where
        "{CLASS}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{pre}
        &[
        &[
        &[
        &[
        &[(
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
        ("id⊢", NoRule::Reflexivity),
        ("monoL", NoRule::Congruence),
        ("via", NoRule::Transitivity),
        (0..20).fold(core.to_string(), |body, n| {
        (d.errors[0].message.matter())
        )
        )
        )
        )
        ));
        ));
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
        );
        );
        );
        );
        );
        );
        );
        )],
        + "
        + "
        .collect();
        .collect();
        .map(|i| {
        .map(|n| {
        // (`drop` is a rule, which rewrites nothing here: so says the call, of the set as of the list)
        // (a last argument written for the right side's rewriting, which was accepted until then)
        // (No text is known to draw this case: its words are pinned on this finding, with that put in.)
        // (nothing to rewrite under the λ: but the congruence is used, and goes into the place)
        // (The refusal for a metavariable also stays within the call's count of steps, at thirty doublings.
        // (the words that stand for such a place are whole)
        // So does the application of which the call is an argument.)
        ] {
        ],
        ],
        ],
        ],
        admitted(
        admitted(
        admitted(
        admitted(c, &["both"]);
        admitted(c, &["closes", "among-others"]);
        admitted(c, &["declared", "bound", "written"]);
        admitted(c, &["drops_the_middle"]);
        admitted(c, &["given"]);
        admitted(c, &["goal", "goal-no-idle", "goal-swapped"])
        admitted(c, &["goal-by-a-level-read", "goal-by-a-level-written"])
        admitted(c, &["goal-rel", "goal-rel-swapped", "goal-plain"])
        admitted(c, &["goal-var", "goal-closed", "goal-plain", "goal-sel"])
        admitted(c, &["goal-with-dead", "goal-good-first", "goal-alone"])
        admitted(c, &["it"]);
        admitted(c, &["loops"]);
        admitted(c, &["lost", "moved", "round"]);
        admitted(c, &["on-the-right", "contra", "contra-right"]);
        admitted(c, &["pair", "function"]);
        admitted(c, &["part", "middle"]);
        admitted(c, &["root", "left", "right", "deep", "twice", "bare"])
        admitted(c, &["same-level", "other-level", "by-hand"])
        admitted(c, &["stands-for", "goal-too", "computes"])
        admitted(c, &["the-first"]);
        admitted(c, &["the-first"]);
        admitted(c, &["unfolded", "another", "plain"]);
        admitted(c, &["waits"]);
        admitted(c, &["written"]);
        admitted(c, &["x", "wrong"]);
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!stopped_at.is_empty());
        assert!(!verdict(c, "a-function").2.contains("does not show"));
        assert!(d.steps.elaboration < 2_000, "{}", d.steps.elaboration);
        assert!(error.undetermined().is_some(), "{}", error.words());
        assert!(m.contains(crate::elab::NOT_SHOWN), "{m}");
        assert!(matches!(
        assert!(matches!(
        assert!(said.contains("no transitivity of the list fits"), "{said}");
        assert!(said.contains("write it in the list"), "{said}");
        assert!(unfinished.back && !and_more_stopped);
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((s, k, m), of_the_list);
        assert_eq!(*refusal.kind(), EK::CannotInfer);
        assert_eq!(class, Class::NothingFound);
        assert_eq!(refused, Some(EK::RewriteNoOccurrence));
        assert_eq!(s, Status::Admitted, "{n}: {m}");
        assert_eq!(unfinished.congruence.text(), Some("odd-mono"));
        assert_eq!(verdict(c, "moved-as-it-was").1, Some(EK::TypeMismatch));
        assert_eq!(verdict(c, "wrong-end").0, Status::Rejected);
        assert_eq!(verdict(c, "x").0, Status::Admitted);
        assert_ne!(k, Some(EK::RewriteNoOccurrence), "{m}");
        d.status,
        doubled(30, "(hide a)"),
        doubled(30, "(hide a)"),
        doubled(30, "a"),
        doubled(30, "a"),
        doubled(30, "a"),
        doubled(30, "a"),
        doubled(30, "a"),
        doubled(30, "a"),
        each(&|_| "Pr".into()),
        each(&|i| format!("(A{i} : Type l{i})")),
        else {
        else {
        else {
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
        for (n, waits_for) in [
        for n in ["goal-fails-check", "goal-passes-check"] {
        for n in ["stops-short", "no-reflexivity"] {
        for n in ["unsolved", "unsolved-as-an-argument"] {
        for name in ["open-right", "nothing-there"] {
        if let Finding::RuleRewritesNothing {
        lefts("a"),
        lefts("b")
        let (_, k, m) = verdict(c, "x");
        let (s, _, m) = verdict(c, n);
        let (s, k, m) = verdict(c, "long");
        let (s, k, m) = verdict(c, "none");
        let (s, k, m) = verdict(c, "nothing");
        let (s, k, m) = verdict(c, "odd");
        let (s, k, m) = verdict(c, "unsound");
        let (s, k, m) = verdict(c, "y");
        let by = (d.errors[0].message.matter())
        let by = (error.message.matter())
        let d = (c.decls.iter().find(|d| d.name == "closes-open")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "nothing")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
        let d = c
        let error = &d.errors[0];
        let Finding::RuleRewritesNothing {
        let Finding::RuleRewritesNothing {
        let left = "`grw` rewrote the goal; its last argument is checked against what is left: `";
        let mut elsewhere = found(c, "right").clone();
        let none = c.decls.iter().find(|d| d.name == "none").expect("none");
        let refused = verdict(c, "nothing-stays").1;
        let said = crate::tactic::At(crate::span::Span::default())
        let said = none.errors[0].message.to_string();
        let said = verdict(c, "no_field").2;
        let says = "no transitivity of the list fits";
        let Some(Failure::Grw(Finding::GoesByWhatIsNotDetermined {
        let Some(Finding::RuleRewritesNothing { stopped_at, .. }) = by.as_a() else {
        let src = format!(
        let src = format!("{PRE}\n  x : a ∗ d ⊢ a ∗ d\n  x = {body}\n");
        let src = format!("{PRE}\n  x : a ∗ d ⊢ a ∗ d\n  x = {body}\n");
        let told = verdict(c, "bare").2;
        let why = why.to_string();
        nested("a"),
        nested("b"),
        nested("g ((y : Pr) → Pr)"),
        nested("gr (record { fst = x0; snd = d })"),
        r#"data Bit : Type 0 where
        r#"data U : Type 0 where
        r#"data ℕ : Type 0 where
        r#"mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (upd : Pr → Pr) (wand : Pr → Pr → Pr)
        r#"mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (upd : Pr → Pr) (wand : Pr → Pr → Pr)
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(
        refused(c, "a-function", EK::RewriteNoOccurrence, "rewrites nothing");
        refused(c, "deep", EK::RewriteNoOccurrence, "rewrites nothing")
        refused(c, "k1", EK::RewriteNoOccurrence, "rewrites nothing")
        refused(c, "long-under", EK::RewriteNoOccurrence, "rewrites nothing");
        refused(c, "none", EK::RewriteNoOccurrence, "rewrites nothing");
        refused(c, "nothing", EK::RewriteNoOccurrence, "rewrites nothing")
        refused(c, "nothing", EK::RewriteNoOccurrence, "rewrites nothing");
        refused(c, "nothing", EK::RewriteNoOccurrence, "rewrites nothing");
        refused(c, "turns_on_the_middle", EK::TacticRefused, says);
        refused(c, "x", EK::RewriteNoOccurrence, "rewrites nothing")
        refused(c, "x", EK::RewriteNoOccurrence, "rewrites nothing")
        refused(c, "x", EK::RewriteNoOccurrence, "rewrites nothing")
        refused(c, "x", EK::TacticRefused, "Declare a lemma for it")
        refused(c, "y", EK::RewriteNoOccurrence, "rewrites nothing")
        with(&src, move |c| {
        with(&src, move |c| {
        with(&src, move |c| {
        with(src, move |c| {
        {
        |class, finding| {
        |class, finding| {
        }
        }
        }
        }
        }
        }
        } = &mut elsewhere
        } = finding
        } = found(c, "right")
        })
        })
        })
        })) = failure(by)
        });
        });
        });
        });
        },
        },
        };
        };
        };
        };
        → ent (ex (A → B) K) (ex (A → B) K'))
        → ent (ex (A₀ → B) (λ f. K (λ _. f a0))) (ex (A₀ → B) (λ f. K' (λ _. f a0))))
    (
    (a b c : A) (ab : le a b) where
    (a b c : Pr) (bc : ent b c) (kk : (P : Pr) → ent P c) where
    (a b c : Pr) (bc : ent b c) (kk : (P : Pr) → ent P c) where
    (a b c d : Pr) (ab : ent a b) (bc : ent b c) where
    (a b c d : Pr) (ab : ent a b) (bc : ent b c) where
    (a b c d : Pr) (ab : ent a b) (bc : ent b c) where
    (a b c d : Pr) (ab : ent a b) (bc : ent b c) where
    (assoc : (M : Type 0) (u : M) (P Q R : Pr M u) → ent M u (sep M u (sep M u P Q) R) (sep M u P (sep M u Q R)))
    (assoc : (P Q R : Pr) → ent (sep (sep P Q) R) (sep P (sep Q R)))
    (assoc : (P Q R : Pr) → ent (sep (sep P Q) R) (sep P (sep Q R)))
    (assoc : (P Q R : Pr) → ent (sep (sep P Q) R) (sep P (sep Q R)))
    (assoc : (P Q R : Pr) → ent (sep (sep P Q) R) (sep P (sep Q R)))
    (A₀ B : Type 0) (a0 : A₀)
    (bm : (X : Type 0) (x y : X) → R X x y → R (Box X) (box x) (box y))
    (box-mono : (A : Type 0) (x y : A) → (ord A).le x y → (ord (Box A)).le (box x) (box y))
    (c : Pr) (p : Rr × Rr) (k : ent (two (Rr × Rr) p (Rr × Rr) p) c) where
    (c : Pr) where
    (c d : Pr) (k : ent d c) where
    (c x y z : A) (p : Ok c) (h : R x y) (k : R (f c y) z) where
    (ex : (A : Type 0) → (A → Pr) → Pr)
    (ex : (A : Type 0) → (A → Pr) → Pr)
    (ex : (A : Type 0) → (A → Pr) → Pr)
    (ex : (A : Type 0) → (A → Pr) → Pr)
    (ex : (X : Type 0) → (X → Pr) → Pr)
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (exfun-mono : (A : Type 0) (K K' : (A → B) → Pr) → ((f : A → B) → ent (K f) (K' f))
    (fst-mono : (p q : Two Pr) → le p q → ent p.fst q.fst)
    (h : (A : Type 0) (x : A × A) → ent (two (A × A) x (A × A) x) (two (A × A) x (A × A) x))
    (h : (f : A → Pr) → ent (pk (A → Pr) f) (f a0))
    (h : (ord U).le u0 u1) where
    (h : (P : Pr) → ent (later P) P)
    (h : le (s z) z) (k : le z z) (k' : le (s z) z) where
    (h : R (Box U) (box u) (box u)) where
    (h : R (Box U) (box u) (box u)) where
    (h : R (Maybe B) nothing (just b0)) where
    (h : R (N → N) a b) (k : R (N → N) b c) where
    (h : R U u0 u1) where
    (id⊢ : (P : Pr) → ent P P)
    (id⊢ : (P : Pr) → ent P P)
    (id⊢ : (P : Pr) → ent P P)
    (id⊢ : (P : Pr) → ent P P)
    (le : Two Pr → Two Pr → Type 0) (het : Two Pr → D → Type 0)
    (le-refl : (P : Pr) → le P P) (le-trans : (P Q R : Pr) → le P Q → le Q R → le P R)
    (le-refl : (x : A) → le x x) (le-trans : (x y z : A) → le x y → le y z → le x z)
    (le-refl : (x : Tr) → le x x)
    (le-refl : (x : Tr) → le x x)
    (le-tr : (x y z : Tr) → le x y → le y z → le x z)
    (le-tr : (x y z : Tr) → le x y → le y z → le x z)
    (M : Type 0) (u : M) (a b c d : Pr M u) where
    (mono : (c a b : A) → Ok c → R a b → R (f c a) (f c b))
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (mono∗ : (P P' Q Q' : Pr) → ent P P' → ent Q Q' → ent (sep P Q) (sep P' Q'))
    (mono∗ : (P P' Q Q' : Pr) → ent P P' → ent Q Q' → ent (sep P Q) (sep P' Q'))
    (mono∗ : (P P' Q Q' : Pr) → ent P P' → ent Q Q' → ent (sep P Q) (sep P' Q'))
    (mono∗ : (P P' Q Q' : Pr) → ent P P' → ent Q Q' → ent (sep P Q) (sep P' Q'))
    (ndL : (x x' y : Tr) → le x x' → le (nd x y) (nd x' y))
    (ndL : (x x' y : Tr) → le x x' → le (nd x y) (nd x' y))
    (ndR : (x y y' : Tr) → le y y' → le (nd x y) (nd x y'))
    (ndR : (x y y' : Tr) → le y y' → le (nd x y) (nd x y'))
    (only-trees : (x y : Box Tr) → R (Box Tr) x y → R (Box (Box Tr)) (box x) (box y))
    (only-trees : (x y : Box Tr) → R (Box Tr) x y → R (Box (Box Tr)) (box x) (box y))
    (op-le : (N : Mag A) (x y z : A) → le x y → le (N.op x z) (N.op y z))
    (other : (x y z : N) → R (N → N) x y → R (N → N) y z → R (N → N × N) x z)
    (pk : (T : Type 0) → T → Pr)
    (Q : B → Pr) (later : Pr → Pr)
    (R : (X : Type 0) → X → X → Type 0)
    (r-refl : (A : Type 0) (x : A) → R A x x)
    (r-refl : (A : Type 0) (x : A) → R A x x)
    (r-tr : (A : Type 0) (x y z : A) → R A x y → R A y z → R A x z)
    (r-tr : (A : Type 0) (x y z : A) → R A x y → R A y z → R A x z)
    (rf : (A : Type 0) (x : A) → (ord A).le x x)
    (rf : (X : Type 0) (x : X) → R X x x)
    (rf : (X : Type 0) (x : X) → R X x x)
    (s-le : (a b : N) → le a b → le (s a) (s b))
    (same : (x y z : N) → R (N → N) x y → R (N → N) y z → R (N → N) x z)
    (sep : (M : Type 0) (u : M) → Pr M u → Pr M u → Pr M u)
    (some-le : (A : Type 0) (K K' : A → Pr) → ((x : A) → le (K x) (K' x)) → le (some A K) (some A K')) where
    (star-l : (P P' Q : Pr) → le P P' → le (star P Q) (star P' Q))
    (t0 : Two Pr) (h : het t0 d0) (c : Pr) (k : ent t0.fst c) where
    (tr : (A : Type 0) (x y z : A) → (ord A).le x y → (ord A).le y z → (ord A).le x z)
    (tr : (a b c : A) → R a b → R b c → R a c)
    (tr : (X : Type 0) (x y z : X) → R X x y → R X y z → R X x z)
    (tr : (X : Type 0) (x y z : X) → R X x y → R X y z → R X x z)
    (two : (S : Type 0) → S → (T : Type 0) → T → Pr)
    (two-mono1 : (x x' : Maybe A) (y : Maybe B) → R (Maybe A) x x' → R (Two (Maybe A) (Maybe B)) (two x y) (two x' y))
    (two-mono2 : (x : Maybe A) (y y' : Maybe B) → R (Maybe B) y y' → R (Two (Maybe A) (Maybe B)) (two x y) (two x y'))
    (up : le lf lf2) (down : le lf2 lf) where
    (up : le lf lf2) (down : le lf2 lf) where
    (upd-mono : (P Q : Pr) → ent P Q → ent (upd P) (upd Q))
    (upd-mono : (P Q : Pr) → ent P Q → ent (upd P) (upd Q))
    (upd-mono : (P Q : Pr) → ent P Q → ent (upd P) (upd Q))
    (upd-mono : (P Q : Pr) → ent P Q → ent (upd P) (upd Q))
    (via : (M : Type 0) (u : M) (P R Q : Pr M u) → ent M u P Q → ent M u Q R → ent M u P R)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P Q R : Pr) → ent P Q → ent Q R → ent P R) (a c : Pr) where
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (wand-mono : (P P' Q Q' : Pr) → ent P' P → ent Q Q' → ent (wand P Q) (wand P' Q'))
    (wand-mono : (P P' Q Q' : Pr) → ent P' P → ent Q Q' → ent (wand P Q) (wand P' Q'))
    (wand-mono : (P P' Q Q' : Pr) → ent P' P → ent Q Q' → ent (wand P Q) (wand P' Q'))
    (wand-mono : (P P' Q Q' : Pr) → ent P' P → ent Q Q' → ent (wand P Q) (wand P' Q'))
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
    // (only that the rule is found: what is left is holes)
    // A dead parameter of the relation that the match settles, `Wi T e p q = W T p q`, is a premise that is named and never open.
    // g-constructors
    // g-entries
    // g-more
    // g-refusals
    // g-right
    // What is left of the goal keeps `e`, and a listed reflexivity closes it.
    ] {
    ] {
    ];
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    assert!(m.contains(says), "{n}: {says:?} in {m:?}");
    assert_eq!((s, k), (Status::Rejected, Some(kind)), "{n}: {m}");
    assert_ne!(src, written);
    fn found<'c>(c: &'c Checked, name: &str) -> &'c Finding {
    for (body, kind, why) in [
    for (marked, what) in [
    for (src, proved, refused) in texts {
    for n in names {
    format!(
    format!("{lets}sep z{n} z{n}")
    hold_said(
    hold_said(
    hold_said(
    hold_said(
    hold_said(
    let (levels, names) = (each(&|i| format!("l{i}")), each(&|i| format!("A{i}")));
    let (pi, rec) = (
    let (s, k, m) = verdict(c, n);
    let (types, at) = (
    let a_dead_parameter = "\
    let beside_another = "\
    let by_cases = "\
    let chain = "d ∗ ".repeat(40) + "d";
    let chain = "x ∗ ".repeat(40) + "x";
    let chain: String = (1..=40)
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let each = |of: &dyn Fn(u32) -> String| (0..40).map(of).collect::<Vec<_>>().join(" ");
    let first = d.errors.first();
    let gives_way = "\
    let lefts = |core: &str| (0..20).fold(core.to_string(), |b, _| format!("sep ({b}) d"));
    let lets: String = (1..=n)
    let nested = (0..24).fold("d".to_string(), |body, n| format!("ex Pr (λ x{n}. {body})"));
    let nested = |core: &str| (0..20).fold(core.to_string(), |b, n| format!("ex Pr (λ x{n}. {b})"));
    let nested = |core: &str| {
    let of_the_list = with(&written, |c| verdict(c, "y"));
    let over = "{A : Type 0} ⦃o : Ord A⦄ ⦃l : Lawful A o⦄";
    let pre = "data Pr : Type 0 where
    let read = |body: &str, look: fn(Class, &Finding)| {
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "axiom Pr : Type 0
    let src = "data A : Type 0 where
    let src = "data D : Type 0 where
    let src = "data Maybe (A : Type 0) : Type 0 where
    let src = "data N : Type 0 where
    let src = "data N : Type 0 where
    let src = "data Pr : Type 0 where
    let src = "data U : Type 0 where
    let src = "data U : Type 0 where
    let src = "data U : Type 0 where
    let src = "data U : Type 0 where
    let src = "data U : Type 0 where
    let src = "data U : Type 0 where
    let src = "data U : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "mod _ (Pr : (M : Type 0) → M → Type 0) (ent : (M : Type 0) (u : M) → Pr M u → Pr M u → Type 0)
    let src = "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
    let src = "mod _ (Pr : Type 0) (le : Pr → Pr → Type 0) (star : Pr → Pr → Pr) (some : (A : Type 0) → (A → Pr) → Pr)
    let src = "mod _ (R : Type 0 → Type 0 → Type 0) (tr : (A B C : Type 0) → R A B → R B C → R A C) (X Y Z : Type 0) (h : R X Y) where
    let src = "record Mag (A : Type 0) : Type 0 where
    let src = "record Two (A : Type 0) : Type 0 where
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = of_the_class("Le")
    let src = of_the_class("o.le")
    let src = r#"data N : Type 0 where
    let src = r#"data N : Type 0 where
    let src = r#"mod _ (A : Type 0) (R : A → A → Type 0) (Ok : A → Type 0) (f : A → A → A)
    let src = src.to_string();
    let texts: [(&str, &[&str], &[&str]); 6] = [
    let the_next_entry = "\
    let two_proposals = "\
    let under_a_projection = "\
    let written = src.replace("grw (wrong, h)", "grw (via, drop, h)");
    read(
    read(
    read("grw (via, ab) (id⊢ (a ∗ d))", |class, finding| {
    same : Same x x
    use crate::elab::forms::grw::Finding;
    use crate::elab::forms::grw::{Finding, Needs};
    use crate::elab::forms::grw::{Finding, NoKind, NoRule};
    use crate::elab::forms::grw::{Finding, NoKind, WhereItFell};
    use crate::elab::forms::{Failure, failure};
    use crate::elab::forms::{Failure, failure};
    use crate::matter::Matter;
    use crate::matter::{Class, Matter};
    use crate::matter::{Class, Matter};
    use crate::matter::{Matter, NotWritten, ShownTerm};
    use super::matter_decl::hold_said;
    with(&src, move |c| {
    with(&src, |c| admitted(c, &["deep-eqv", "left-eqv"]));
    with(&src, |c| admitted(c, &["solved"]));
    with(&src, |c| admitted(c, &["twice"]));
    with(&src, |c| admitted(c, &["under"]));
    with(&src, |c| admitted(c, &["x"]));
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(a_dead_parameter, |c| admitted(c, &["goal-e-told"]));
    with(beside_another, |c| {
    with(by_cases, |c| {
    with(gives_way, |c| {
    with(src, |c| admitted(c, &["at-the-second"]));
    with(src, |c| admitted(c, &["by-the-lemma", "by-its-copy"]));
    with(src, |c| admitted(c, &["flag"]));
    with(src, |c| admitted(c, &["it"]));
    with(src, |c| admitted(c, &["it"]));
    with(src, |c| admitted(c, &["it"]));
    with(src, |c| admitted(c, &["sealed", "sealed-under"]));
    with(src, |c| admitted(c, &["through-an-abbreviation"]));
    with(src, |c| admitted(c, &["x", "y"]));
    with(src, |c| admitted(c, &["x"]));
    with(src, |c| admitted(c, &["x"]));
    with(src, |c| admitted(c, &["x"]));
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(the_next_entry, |c| {
    with(two_proposals, |c| admitted(c, &["goal"]));
    with(under_a_projection, |c| admitted(c, &["goal", "goal-told"]));
    }
    }
    }
    }
    }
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
    });
    });
    });
    });
    };
    };
    → ((A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')) → {pi} ⊢ {pi}
    → ((A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')) → {rec} ⊢ {rec}
    → ((A : Type 0) (K K' : A → Pr) → ((x : A) → eqv (K x) (K' x)) → ent (ex A K) (ex A K'))
    → ((P Q Q' : Pr) → Q ⊢ Q' → P ∗ Q ⊢ conj P Q') → conj d (d ∗ b) ⊢ a → d ∗ conj d a ⊢ a
    → ((P Q Q' : Pr) → Q ⊢ Q' → P ∗ Q ⊢ conj P Q') → conj d (d ∗ b) ⊢ d → d ∗ conj d a ⊢ d
    → ((P Q Q' : Pr) → Q ⊢ Q' → P ∗ Q ⊢ conj P Q') → d ∗ conj d a ⊢ b → d ∗ conj d a ⊢ a
    → ((q : T) (P P' : Keep T q Pr) (Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    → ((q : T) (P P' : Keep T q Pr) (Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    → a ∗ d ⊢ b ∗ d
    → ent (ex (A₀ → B) (λ f. Q (f a0))) c → ent (ex (A₀ → B) (λ f. later (Q (f a0)))) c
    → {} ⊢ {}
    → {} ⊢ {}
  -- a level and a blank are open in the goal, and what follows the call decides both: the call waits
  -- a RIGHT goal, a good congruence listed, the phantom one listed FIRST
  -- a right goal: cong rewrites the right part; the left part holds a q2 at which cong is ill typed
  -- control: only the good congruence
  -- no proof of the premise at hand: nothing is to be admitted
  -- rewrite under a pair: the left part is of Q2 (G u1), the right of Q2 (G u0); only the right is to change
  -- so too where the call is an argument of an application
  -- the call is an argument, and its goal is written out a second time
  -- the goal of the call comes through a blank that is solved by then
  -- the goal of the call holds a blank that nothing solves
  -- the phantom one listed SECOND
  -- the same shape, c well typed: a right goal
  a b c : N
  a0 : A
  abbrev copies : ℕ → Pr
  abbrev dup : Maybe A → Two (Maybe A) (Maybe B)
  abbrev flip : Pr → Pr
  abbrev Keep : (T : Type 0) → T → Type 0 → Type 0
  abbrev Leads : Pr → Pr → Pr → Type 0
  abbrev Ph3 : (x y : U) → Rel U x y → Type 0
  abbrev Ph3 : (x y : U) → Rel U x y → Type 0
  abbrev Ph3 : (x y : U) → Rel U x y → Type 0
  abbrev pick : ℕ → Pr → Pr → Pr
  abbrev t : ℕ → Pr
  abbrev tr : ℕ → Tr
  abbrev tr : ℕ → Tr
  abbrev twice : Pr → Pr
  abbrev u : ℕ → Pr
  abbrev w : ℕ → Pr
  abbrev wrap : Pr → Pr
  abbrev x0 : Pr
  abbrev ◌∗◌ : Pr → Pr → Pr
  abbrev ◌∗◌ : Pr → Pr → Pr
  abbrev ◌∗◌ : Pr → Pr → Pr
  abbrev ◌∗◌ : Pr → Pr → Pr
  abbrev ◌⊢◌ : Pr → Pr → Type 0
  abbrev ◌⊢◌ : Pr → Pr → Type 0
  abbrev ◌⊢◌ : Pr → Pr → Type 0
  abbrev ◌⊢◌ : Pr → Pr → Type 0
  among-others : Pr → d ∗ a ⊢ d ∗ b
  among-others x = (grw (via, id⊢, monoL, monoR, ab))
  another-relation : (bi : Pr → Pr → Type 0) → bi a b → a ⊢ b
  another-relation : (bi : Pr → Pr → Type 0) → bi a b → a ⊢ b
  another-relation bi h = grw (via, id⊢, h)
  another-relation bi h = grw (via, id⊢, h)
  at-the-second : R (Two (Maybe A) (Maybe B)) (dup nothing) (two nothing (just b0))
  at-the-second = grw (tr, rf, two-mono1, two-mono2, h)
  atom : Pr
  atom : Pr
  ax : (x y : Pr) → ent x y
  bare : (a ∗ d) ∗ c ⊢ b ∗ (d ∗ c)
  bare : R (f c x) z
  bare = grw (tr, mono, h) k
  bare = grw (via, monoL, monoR, assoc, ab) (id⊢ (b ∗ (d ∗ c)))
  bc : B → B
  both : a ∗ d ⊢ b ∗ d
  both = grw (via, id⊢, mono∗, ab) (id⊢ (b ∗ d))
  box : A → Box A
  box : A → Box A
  box : A → Box A
  box : A → Box A
  box : A → Box A
  box : A → Box A
  box : A → Box A
  box : A → Box A
  box : A → Box A
  box : A → Box A
  bq : U → Type 0 → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  bx : U → B
  cc : C
  cl : (a b : Q2 (G u1)) (p : W (λ z. Q2 (G u1)) a b) (r : Q2 (G u0)) → W (λ z. Pr (Q2 (G u1)) (Q2 (G u0))) (pr a r) (pr b r)
  cl a b p r = wax (pr a r) (pr b r)
  closes : d ∗ a ⊢ d ∗ c
  closes = grw (via, id⊢, monoL, monoR, ab, bc)
  closes-open : Pr
  closes-open : Pr
  closes-open : Pr
  closes-open = ignore (grw (via, id⊢, monoL, monoR, ab))
  closes-open = ignore (grw (via, id⊢, monoL, monoR, ab))
  closes-open = ignore (grw (via, id⊢, monoL, monoR, ab))
  computes : twice a ⊢ c → d ∗ (a ∗ a) ⊢ d ∗ c
  computes h = grw (via, monoL, monoR, h) (id⊢ (d ∗ c))
  cong : (x y : U) (p : Rel U x y) (c : Ph3 x y p → U) → W (λ z. Q2 (G u0)) (q2 x c) (q2 y c)
  cong : (x y : U) (p : Rel U x y) (c : Ph3 x y p → U) → W (λ z. Q2 (G u0)) (q2 x c) (q2 y c)
  cong : (x y : U) (p : Rel U x y) (c : Ph3 x y p → U) → W (λ z. Q2 (G u0)) (q2 x c) (q2 y c)
  cong x y p c = wax (q2 x c) (q2 y c)
  cong x y p c = wax (q2 x c) (q2 y c)
  cong x y p c = wax (q2 x c) (q2 y c)
  cong x y p c = wax (q2 x c) (q2 y c)
  cong {κ} : (x y : U) → Rel U x y → (c : G y → U) → W {κ + 1} (λ z. Q2 {κ} (G y) (G y)) (q2 x c) (q2 y c)
  cong1 : (x y : U) (p : Rel U x y) (c : G u1 → U) → W (λ z. Q2 (G u1)) (q2 x c) (q2 y c)
  cong1 x y p c = wax (q2 x c) (q2 y c)
  contra : wand b d ⊢ wand a d
  contra = grw (via, id⊢, wand-mono, ← ab) (id⊢ (wand a d))
  contra-right : wand b d ⊢ wand a d
  contra-right = grw (via, id⊢, wand-mono, ab) (id⊢ (wand b d))
  contra-under : ex Pr (λ x. wand b x) ⊢ ex Pr (λ x. wand a x)
  contra-under = grw (via, id⊢, wand-mono, ex-mono, ← ab)
  copies (suc n) = sep a (copies n)
  copies zero = emp
  cr : (a b : Q2 (G u0)) (p : W (λ z. Q2 (G u0)) a b) (l : Q2 (G u1)) → W (λ z. Pr (Q2 (G u1)) (Q2 (G u0))) (pr l a) (pr l b)
  cr a b p l = wax (pr l a) (pr l b)
  d : D
  d : D
  d0 : D
  d0 : D
  data Same (x : Pr) : Pr → Type 0 where
  decided : (v w g : Pr) → ent g c → Same v (lv {{0}}) → Same w b → ent a c
  decided v w g x e1 e2 = kk a
  deep : ((A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')) → {nested} ⊢ {nested}
  deep : d ∗ upd (a ∗ d) ⊢ d ∗ upd (b ∗ d)
  deep = grw (via, monoL, monoR, upd-mono, ab) (id⊢ (d ∗ upd (b ∗ d)))
  deep ex-mono2 = grw (via, id⊢, ex-mono, ex-mono2, ab)
  deep-eqv : (eqv : Pr → Pr → Type 0)
  deep-eqv eqv ex-eqv = grw (via, id⊢, ex-eqv, ex-mono, ab)
  dup x = two x (coe 0 1 (i. Maybe (p i)) x)
  ex : (A : Type 0) → (A → Pr) → Pr
  ex : U → E c
  ex A K = some A K
  ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → K x ⊢ K' x) → ex A K ⊢ ex A K'
  ex-mono A K K' h = some-le A K K' h
  ff : Bool
  fits-all : ((P Q : Pr) → P ⊢ Q) → a ∗ d ⊢ b ∗ d
  fits-all : ((P Q : Pr) → P ⊢ Q) → a ∗ d ⊢ b ∗ d
  fits-all any = grw (via, monoL, monoR, any, ab) (id⊢ (b ∗ d))
  fits-all any = grw (via, monoL, monoR, any, ab) (id⊢ (b ∗ d))
  fld : D
  flip P = P
  fn : (U → A) → Fn A
  fn : ℕ → ℕ
  fn : ℕ → ℕ
  fst : A
  fst : A
  function : ((A B C : Type 0) → R A B → R (C → A) (C → B)) → R (Z → Y) Z → R (Z → X) Z
  function mono k = grw (tr, mono, h) k
  given : R (f c x) z
  given = grw (tr, mono _ _ _ p, h) k
  goal-both-a : Rel U u0 u1 → W (λ z. Q2 (G u1)) (q2 u0 (λ q. f q)) (q2 u1 (λ q. f q))
  goal-both-a h = grw (tr, rf, cong, cong1, h)
  goal-both-b : Rel U u0 u1 → W (λ z. Q2 (G u1)) (q2 u0 (λ q. f q)) (q2 u1 (λ q. f q))
  goal-both-b h = grw (tr, rf, cong1, cong, h)
  goal-fails-check : Rel U u0 u1 → W {1} (λ z. Q2 {0} (G u1) (G u0)) (q2 u0 (λ q. f q)) (q2 u1 (λ q. f q))
  goal-fails-check h = grw (tr, rf, cong, h)
  goal-good : Rel U u0 u1 → W (λ z. Q2 (G u1)) (q2 u0 (λ q. f q)) (q2 u1 (λ q. f q))
  goal-good h = grw (tr, rf, cong1, h)
  goal-no-h : W (λ z. Q2 (G u0)) (q2 u0 (λ q. g q)) (q2 u1 (λ q. g q))
  goal-no-h = grw (tr, rf, cong)
  goal-one-cong-a : Rel U u0 u1 → W (λ z. Pr (Q2 (G u1)) (Q2 (G u0))) (pr (q2 u0 (λ q. f q)) (q2 u0 (λ q. g q))) (pr (q2 u0 (λ q. f q)) (q2 u1 (λ q. g q)))
  goal-one-cong-a h = grw (tr, rf, cl, cr, cong, h)
  goal-one-cong-b : Rel U u0 u1 → W (λ z. Pr (Q2 (G u1)) (Q2 (G u0))) (pr (q2 u0 (λ q. f q)) (q2 u0 (λ q. g q))) (pr (q2 u0 (λ q. f q)) (q2 u1 (λ q. g q)))
  goal-one-cong-b h = grw (tr, rf, cr, cl, cong, h)
  goal-one-cong-c : Rel U u0 u1 → W (λ z. Pr (Q2 (G u1)) (Q2 (G u0))) (pr (q2 u0 (λ q. f q)) (q2 u0 (λ q. g q))) (pr (q2 u0 (λ q. f q)) (q2 u1 (λ q. g q)))
  goal-one-cong-c h = grw (tr, rf, cong, cr, cl, h)
  goal-only-cr : Rel U u0 u1 → W (λ z. Pr (Q2 (G u1)) (Q2 (G u0))) (pr (q2 u0 (λ q. f q)) (q2 u0 (λ q. g q))) (pr (q2 u0 (λ q. f q)) (q2 u1 (λ q. g q)))
  goal-only-cr h = grw (tr, rf, cr, cong, h)
  goal-passes-check : Rel U u0 u1 → W {1} (λ z. Q2 {0} (G u1) (G u0)) (q2 u0 (λ q. u0)) (q2 u1 (λ q. u0))
  goal-passes-check h = grw (tr, rf, cong, h)
  goal-phantom : Rel U u0 u1 → W (λ z. Q2 (G u1)) (q2 u0 (λ q. f q)) (q2 u1 (λ q. f q))
  goal-phantom h = grw (tr, rf, cong, h)
  goal-right : Rel U u0 u1 → W (λ z. Q2 (G u0)) (q2 u0 (λ q. g q)) (q2 u1 (λ q. g q))
  goal-right h = grw (tr, rf, cong, h)
  goal-too : a ⊢ b → Leads (a ∗ d) (b ∗ d) c
  goal-too h = grw (via, monoL, monoR, h) (id⊢ (b ∗ d))
  hidden : ent ({}) c
  hidden = grw (via, monoL, monoR, bc) (kk _)
  hide : Pr → Pr
  hide x = sep b x
  id⊢ : (P : Pr) → P ⊢ P
  id⊢ P = le-refl P
  ignore : {Q : Pr} → a ∗ d ⊢ Q → Pr
  ignore : {{Q : Pr}} → a ∗ d ⊢ Q → Pr
  ignore : {{Q : Pr}} → a ∗ d ⊢ Q → Pr
  ignore : {{Q : Pr}} → a ∗ d ⊢ Q → Pr
  ignore h = a
  ignore h = a
  ignore h = a
  ignore h = a
  ignore-all : {T : Type 0} → T → Pr
  ignore-all : {{T : Type 0}} → T → Pr
  ignore-all x = a
  ignore-all x = a
  infix 26 ◌⊢◌
  infix 26 ◌⊢◌
  infix 26 ◌⊢◌
  infix 26 ◌⊢◌
  infix 26 ◌⊢◌
  infixr 35 ◌∗◌
  infixr 35 ◌∗◌
  infixr 35 ◌∗◌
  infixr 35 ◌∗◌
  infixr 35 ◌∗◌
  it : R (N → N × N) a c
  it = grw (same, other, h) k
  just : A → Maybe A
  Keep T q X = X
  lax : (x y : T u0) → Lt T o x y
  le : (p : T u0) → T u0 → T u0 → Type κ
  le : A → A → Type 0
  le : A → A → Type 0
  Leads P Q R = P ⊢ Q
  left : a ∗ d ⊢ b ∗ d
  left = grw (via, monoL, monoR, ab) (id⊢ (b ∗ d))
  left-eqv : (eqv : Pr → Pr → Type 0) → ((P P' Q : Pr) → eqv P P' → ent (sep P Q) (sep P' Q))
  left-eqv eqv monoL-eqv = grw (via, id⊢, monoL-eqv, monoL, ab)
  left-first : a ∗ a ⊢ b ∗ a
  left-first = grw (via, id⊢, monoL, monoR, ab)
  left-open : ((X : Pr) → a ⊢ X ∗ a) → a ⊢ d ∗ a
  left-open : ((X : Pr) → a ⊢ X ∗ a) → a ⊢ d ∗ a
  left-open h = grw (via, id⊢, h)
  left-open h = grw (via, id⊢, h)
  lf : Tr
  lf : Tr
  lf2 : Tr
  lf2 : Tr
  long : {chain} ⊢ {chain}
  long = grw (via, id⊢, monoL, monoR, mono∗, ab) (id⊢ d)
  long-under : ex Pr (λ x. {chain}) ⊢ ex Pr (λ x. {chain})
  long-under = grw (via, id⊢, monoL, monoR, mono∗, ex-mono, ab)
  loops : ((P Q : Pr) → P ⊢ Q → wrap P ⊢ wrap Q) → a ∗ d ⊢ b ∗ d
  loops wrap-mono = grw (via, id⊢, wrap-mono, monoL, ab)
  lost : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (conj : Pr → Pr → Pr)
  lost flip-mono conj sep-conj k = grw (via, flip-mono, sep-conj, mono∗, ab) k
  lv = a
  lv {{ℓ}} : Pr
  many {names} = ab
  many {{{levels}}} : {types} → tagged {names} ⊢ b
  monoL : (P P' Q : Pr) → P ⊢ P' → P ∗ Q ⊢ P' ∗ Q
  monoL P P' Q h = star-l P P' Q h
  moved : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (conj : Pr → Pr → Pr)
  moved flip-mono conj sep-conj k = grw (via, flip-mono, sep-conj, mono∗, ab) k
  moved-as-it-was : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (conj : Pr → Pr → Pr)
  moved-as-it-was flip-mono conj sep-conj k = grw (via, flip-mono, sep-conj, mono∗, ab) k
  n0 : N
  n0 : N
  nd : Tr → Tr → Tr
  nd : Tr → Tr → Tr
  no-goal : Pr
  no-goal : Pr
  no-goal = ignore-all (grw (via, ab) (id⊢ b))
  no-goal = ignore-all (grw (via, ab) (id⊢ b))
  no-reflexivity : d ∗ a ⊢ d ∗ b
  no-reflexivity : d ∗ a ⊢ d ∗ b
  no-reflexivity = grw (via, monoL, monoR, ab)
  no-reflexivity = grw (via, monoL, monoR, ab)
  no-relation : Pr → Pr
  no-relation : Pr → Pr
  no-relation = grw (via, ab) (id⊢ a)
  no-relation = grw (via, ab) (id⊢ a)
  no-type : a ∗ d ⊢ a ∗ d
  no-type : a ∗ d ⊢ a ∗ d
  no-type = grw (via, monoL, monoR, zero, ab) (id⊢ (a ∗ d))
  no-type = grw (via, monoL, monoR, zero, ab) (id⊢ (a ∗ d))
  none : a ∗ d ⊢ b ∗ d
  none = grw (via, mono∗, ab) (id⊢ (b ∗ d))
  nothing : ent ({}) c
  nothing : ent ({}) c
  nothing : le (tr 40) (tr 40)
  nothing : le (tr 40) (tr 40)
  nothing : Maybe A
  nothing : t 40 ⊢ t 40
  nothing = grw (le-tr, le-refl, ndL, ndR, down)
  nothing = grw (le-tr, le-refl, ndL, ndR, down)
  nothing = grw (via, bc) (kk _)
  nothing = grw (via, id⊢, monoL, monoR, ab)
  nothing = grw (via, id⊢, monoL, monoR, ab)
  nothing = grw (via, monoL, monoR, bc) (kk _)
  nothing-behind-a-definition : u 40 ⊢ u 40
  nothing-behind-a-definition = grw (via, id⊢, monoL, monoR, ab)
  nothing-stays : ((A B : Type 0) → R A B → R (A × Z) (B × Z)) → R (Y × Z) Z → R (X × Z) Z
  nothing-stays mono k = grw (tr, mono, h) k
  nothing-there : Pr
  nothing-there : Pr
  nothing-there = ignore (grw (via, monoL, monoR, bc) (id⊢ (b ∗ d)))
  nothing-there = ignore (grw (via, monoL, monoR, bc) (id⊢ (b ∗ d)))
  odd : ((P Q X : Pr) → ent P Q → ent (sep X X) Q → ent (upd P) (upd Q)) → upd a ⊢ upd b
  odd strange = grw (via, id⊢, strange, ab)
  of-another-type : R (Box (Box U)) (box (box u)) (box (box u))
  of-another-type : R (Box (Box U)) (box (box u)) (box (box u))
  of-another-type = grw (r-tr, r-refl, only-trees, h)
  of-another-type = grw (r-tr, r-refl, only-trees, h)
  on-the-right : d ⊢ b → d ⊢ c
  on-the-right h = grw (via, ← bc) h
  onL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q)
  op : A → A → A
  open-right : Pr
  open-right : Pr
  open-right = ignore (grw (via, monoL, monoR, ab) (id⊢ (b ∗ d)))
  open-right = ignore (grw (via, monoL, monoR, ab) (id⊢ (b ∗ d)))
  other-way : b ∗ d ⊢ a ∗ d
  other-way : b ∗ d ⊢ a ∗ d
  other-way = grw (via, id⊢, monoL, monoR, ← ab)
  other-way = grw (via, id⊢, monoL, monoR, ← ab)
  over-a-record : (gr : Tw Pr → Pr)
  over-a-record gr ex-mono2 = grw (via, id⊢, ex-mono, ex-mono2, ab)
  over-a-type : (g : Type 0 → Pr)
  over-a-type g ex-mono2 = grw (via, id⊢, ex-mono, ex-mono2, ab)
  P ∗ Q = sep P Q
  P ∗ Q = sep P Q
  P ∗ Q = sep P Q
  P ∗ Q = sep P Q
  P ∗ Q = star P Q
  P ⊢ Q = ent P Q
  P ⊢ Q = ent P Q
  P ⊢ Q = ent P Q
  P ⊢ Q = ent P Q
  P ⊢ Q = le P Q
  pa : Pr
  pair : ((A B C : Type 0) → R A B → R (A × C) (B × C)) → R (Y × Z) Z → R (X × Z) Z
  pair mono k = grw (tr, mono, h) k
  pass : {{P Q : Pr}} → P ⊢ Q → P ⊢ Q
  pass h = h
  pb : Pr
  Ph3 x y p = G u0
  Ph3 x y p = G u0
  Ph3 x y p = G u0
  pick (suc n) P Q = Q
  pick zero P Q = P
  pr : A → B → Pr A B
  pt : T u0
  q2 : U → (C → U) → Q2 A C
  q2 : U → (C → U) → Q2 C
  q2 : U → (C → U) → Q2 C
  q2 : U → (C → U) → Q2 C
  r : R a b
  r2 : (x y : A) → R2 n A x y
  rax : (x y : A) → R A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  rax : (x y : A) → Rel A x y
  right : d ∗ a ⊢ d ∗ b
  right = grw (via, monoL, monoR, ab) (id⊢ (d ∗ b))
  right-first : a ∗ a ⊢ a ∗ b
  right-first = grw (via, id⊢, monoR, monoL, ab)
  root : a ⊢ b
  root = grw (via, ab) (id⊢ b)
  round : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (a ∗ d) ∗ (a ∗ d) ⊢ (b ∗ d) ∗ (a ∗ d)
  round flip-mono = grw (via, id⊢, flip-mono, monoL, monoR, ab)
  round-nothing : ((P Q : Pr) → Q ⊢ P → flip P ⊢ flip Q) → (d ∗ d) ∗ (d ∗ d) ⊢ (d ∗ d) ∗ (d ∗ d)
  round-nothing flip-mono = grw (via, id⊢, flip-mono, monoL, monoR, ab)
  rr : (x y : U) → R x y
  ruleset table = (via, id⊢, monoL, ex-mono)
  s : N → N
  s : N → N
  s : U → U
  same : (P : Pr) → ent P P
  same : (P : Pr) → ent P P
  sax : (x y : A) → S A x y
  sealed : (a b d : Pr) → a ⊢ b → a ∗ d ⊢ b ∗ d
  sealed a b d h = grw (table, h)
  sealed-under : (A : Type 0) (F G : A → Pr) (d : Pr) → ((x : A) → F x ⊢ G x) → ex A (λ x. F x ∗ d) ⊢ ex A (λ x. G x ∗ d)
  sealed-under A F G d h = grw (table, h)
  sep : Pr → Pr → Pr
  snd : A
  snd : A
  solved : d ∗ a ⊢ d ∗ c
  solved = grw (via, id⊢, monoL, monoR, pass ab, pass bc)
  stands-for : Leads a b d → a ∗ d ⊢ b ∗ d
  stands-for h = grw (via, monoL, monoR, h) (id⊢ (b ∗ d))
  stops-short : d ∗ a ⊢ d ∗ c
  stops-short : d ∗ a ⊢ d ∗ c
  stops-short = grw (via, id⊢, monoL, monoR, ab)
  stops-short = grw (via, id⊢, monoL, monoR, ab)
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  t (suc n) = sep (t n) (t n)
  t zero = d
  tagged {names} = a
  tagged {{{levels}}} : {types} → Pr
  the-first : le (tr 2) (nd (nd lf2 lf) (nd lf lf))
  the-first : le (tr 2) (nd (nd lf2 lf) (nd lf lf))
  the-first : w 2 ⊢ (b ∗ a) ∗ (a ∗ a)
  the-first = grw (le-tr, le-refl, ndL, ndR, up)
  the-first = grw (le-tr, le-refl, ndL, ndR, up)
  the-first = grw (via, id⊢, monoL, monoR, ab)
  then : (P Q R : Pr) → ent P Q → ent Q R → ent P R
  then : (P Q R : Pr) → ent P Q → ent Q R → ent P R
  through-a-blank : ent ({}) c
  through-a-blank = via _ c c (grw (via, monoL, monoR, bc) (kk _)) (kk c)
  tr (suc n) = nd (tr n) (tr n)
  tr (suc n) = nd (tr n) (tr n)
  tr zero = lf
  tr zero = lf
  tt : Bool
  twice : (T : Type 0)
  twice : d ∗ a ⊢ d ∗ c
  twice = grw (via, monoL, monoR, ab, bc) (id⊢ (d ∗ c))
  twice P = P ∗ P
  twice T first second = grw (via, id⊢, first, second, monoL, ab)
  twice-round : wand (wand a d) d ⊢ wand (wand b d) d
  twice-round = grw (via, id⊢, wand-mono, ab)
  two : Box U → Box U → Two
  two : X → Y → Two X Y
  u (suc n) = u n ∗ u n
  u : U
  u : U
  u zero = d
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u0 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  u1 : U
  under : (A : Type 0) (F G : A → Pr) → ((x : A) → F x ⊢ G x) → ex A (λ x. F x ∗ d) ⊢ ex A (λ x. G x ∗ d)
  under A F G h = grw (via, monoL, monoR, ex-mono, h) (id⊢ (ex A (λ x. G x ∗ d)))
  under-a-projection : (ord (Box U)).le (box u0) (box u1)
  under-a-projection = grw (tr, rf, box-mono, h)
  under-its-own : ((G : Pr → Pr) (P Q : Pr) → P ⊢ Q → G P ⊢ G Q) → upd a ⊢ upd b
  under-its-own : ((G : Pr → Pr) (P Q : Pr) → P ⊢ Q → G P ⊢ G Q) → upd a ⊢ upd b
  under-its-own any = grw (via, id⊢, any, ab)
  under-its-own any = grw (via, id⊢, any, ab)
  unfolding tagged
  unfolding ◌⊢◌
  unfolding ◌⊢◌
  unfolding ◌⊢◌ ex
  unfolding ◌⊢◌ ◌∗◌
  unsolved : ent a c
  unsolved = let g : Pr = {} in let q : Pr = _ in let h : ent g q = grw (via, monoL, monoR, bc) (kk _) in kk a
  unsolved-as-an-argument : ent a c
  unsolved-as-an-argument = let g : Pr = {} in let h : ent g c = via g c _ (grw (via, monoL, monoR, bc) (kk _)) (kk _) in kk a
  unsound : b ∗ d ⊢ a ∗ d
  unsound = grw (via, monoL, monoR, ← ab) (id⊢ (a ∗ d))
  via : (P Q R : Pr) → P ⊢ Q → Q ⊢ R → P ⊢ R
  via P Q R h k = le-trans P Q R h k
  w (suc n) = sep (w n) (w n)
  w zero = a
  waits : ent a c
  waits = let p : Pr = _ in let v : Pr = lv in let z : Pr = sep (sep p a) (sep p a) in let g : Pr = sep (sep v a) (sep z z) in decided v p g (grw (via, monoL, monoR, bc) (kk _)) same same
  wax : (p q : A) → W2 A p q
  wax : (p q : T u0) → W S T p q
  wax : (p q : T u0) → W S T p q
  wax : (p q : T u0) → W S T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T p q
  wax : (p q : T u0) → W T S p q
  wax : (p q : T u0) → W2 T p q
  wax : (p q : U) → W S p q
  why : Pr
  wpx : (p q : T u0) → Wpath T a e p q
  wr : B {κ} → Wrap
  wrap P = P
  wrapL : Pr → Pr
  written-twice : ent ({}) c
  written-twice = via ({}) _ c (grw (via, monoL, monoR, bc) (kk _)) (kk _)
  wrong-end : a ∗ d ⊢ b ∗ d
  wrong-end = grw (via, monoL, monoR, ab) (id⊢ (a ∗ d))
  x : ent (ex (A₀ → B) (λ f. Q (f a0))) c → ent (ex (A₀ → B) (λ f. later (Q (f a0)))) c
  x : ent (pick (suc zero) c (copies (suc zero))) c → ent (sep a emp) c
  x : ent (pk ((Pr → Pr) → Pr) (λ g. g d)) c
  x : ent (two (Rr × Rr) p (D × D) (d0 , d0)) c
  x : ent M u (sep M u a (sep M u b c)) d → ent M u (sep M u (sep M u a b) c) d
  x : ent t0.fst c
  x : le (M.op a c) (M.op b c)
  x : le (s z) z
  x : R (Box U) (box u0) (box u1)
  x : tagged {at} ∗ d ⊢ b ∗ d
  x : ℕ
  x = grw (le-trans, le-refl, op-le, ab)
  x = grw (tr, h) k
  x = grw (tr, rf, bm, h)
  x = grw (via, fst-mono, h) k
  x = grw (via, h) k
  x = grw (via, h) k
  x = grw (via, monoL, monoR, many) (id⊢ (b ∗ d))
  x h = grw (via, assoc) h
  x h = grw (via, h) (via c c c (via c c c ?p ?q) ?r)
  x k = grw (via, exfun-mono, h) k
  x0 : a ∗ d ⊢ a ∗ d
  x0 = d
  x0 = grw (via, monoL, monoR) (id⊢ (a ∗ d))
  x1 : a ∗ d ⊢ a ∗ d
  x1 = grw (monoL, monoR, ab) (id⊢ (a ∗ d))
  x2 : a ∗ d ⊢ a ∗ d
  x2 = grw (via, ab) (id⊢ (a ∗ d))
  x3 : a ∗ d ⊢ a ∗ d
  x3 = grw (via, monoL, monoR, bc) (id⊢ (a ∗ d))
  x4 : a ∗ d ⊢ a ∗ d
  x4 = grw (via, monoL, monoR, ← via, ab) (id⊢ (a ∗ d))
  x5 : a ∗ d ⊢ a ∗ d
  x5 = grw (via, monoL, monoR, a) (id⊢ (a ∗ d))
  x6 : a ∗ d ⊢ a ∗ d
  x6 = grw (via, id⊢, monoL, monoR, ← via, ab) (id⊢ (a ∗ d))
  x7 : a ∗ d ⊢ a ∗ d
  x7 = grw (via, id⊢, monoL, monoR, ← monoL, ab) (id⊢ (a ∗ d))
  x8 : a ∗ d ⊢ a ∗ d
  x8 = grw (via, id⊢, monoL, monoR, ← id⊢, ab) (id⊢ (a ∗ d))
  y : ((A : Type 0) (g : (A → B) → A₀ → B) (K K' : (A → B) → Pr) → ((f : A → B) → ent (K f) (K' f))
  y : le (s (s z)) z
  y : ℕ
  y = grw (tr, s-le, h) k'
  y mono k = grw (via, mono, h) k
  z : N
  z : N
  zero : Bit
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  ◌∗◌ : Pr → Pr → Pr
  ◌⊢◌ : Pr → Pr → Type 0
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"#,
"#,
"#,
"#,
"#,
"#;
"#;
"#;
"#;
",
",
",
",
",
",
",
",
",
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
-- a function whose own argument is a premise's sibling: a dead mention under a case on x
-- a transitivity that names a premise in a dead place
-- names its premise in a dead place: no congruence any more
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `grw L t` (spec §4.13, "Rewriting by a relation"), end to end.
/// (status, first error kind, first error message) of declaration `n`.
/// `A × A` may fit two different types, so that a rule's variable is met again at a value of another type.
/// `box u0` does not show the `A` of `box-mono`. It is found in the statement wanted there, `Rel (Box U) …`,
/// `conj d a` on a way that led back to it says nothing of another way: where `sep-conj` asks for it forward, it is rewritten.
/// `flip-mono` gives a place back as its own part with the direction turned. What was not found in
/// `Ge T a b` is `W T b a`, so at the outer stage, which the rule's conclusion and the statement wanted share, the sides stand the other way round.
/// `same` is taken to fit, though it does not end in the goal.
/// `sep leaf leaf` doubled `n` times by `let`s: some `n` nodes in memory, and a tree of 2 ^ (n + 1) leaves.
/// A congruence may carry a proof under an operation that is a field of an argument of its own.
/// a congruence whose RIGHT side fitted a place.
/// A congruence whose side fits, and that has an argument which neither the side nor the relation shows, is named as that, and the
/// A congruence with a side condition is named, and the advice serves.
/// A congruence with an argument that the match leaves open, and that is no premise, does not fit: no part is walked under a
/// A goal that is only an unknown has no sides to speak of.
/// A guessed level serves if the wanted relation computes to the rule's at the sides in hand.
/// A lemma's level may stand only under a binder of an argument of the relation: `κ` of `W {κ + 1} (λ z. B {κ})`. The rule is still found.
/// a level also where it stands only among the level arguments of the relation's own name;
/// A level is guessed at a place whose premise has a type that turns on the new part: `tt` is no `V zero`, and nothing is computed at it.
/// A level that stands under a binder must agree with the rest of the goal. Three texts:
/// A part that shows only under a binder of the congruence's side is entered, if that side is read for an argument that stays.
/// A place in which nothing was found at the first type is walked at the second.
/// A place too large to write out is told as such, and the rule's refusal stays a refusal.
/// A premise counts as a part only if both its sides are arguments of the lemma's own.
/// A relation may have sides of two types. What a place becomes must be of the place's type:
/// A rule is applied at the root, under one congruence, under several, on either side of a star, and several rules in turn.
/// A rule is found at its level parameters, however many it has.
/// A rule that finds nothing says so, however large the goal would be if it were written out. The refusal stays within the call's count of steps.
/// A side is not walked while the statement wanted of it holds an unknown in an argument of the relation's.
/// A side that is a constructor applied is rewritten like any other.
/// A small logic of assertions, abstract: a preorder `⊢`, a star that is monotone in both arguments, a modality, a wand that is
/// A transitivity may name its middle in its conclusion. It serves if that still is the goal at the new middle.
/// A type that only stands for a relation applied is read as that, where the relation has a transitivity in the list. And a side
/// A value that is met again under a binder is walked again if another statement is wanted of it.
/// A value that shares its parts costs what it holds, not what it would print. The two halves of `t (suc n)` are shared, and
/// A written entry may have implicit arguments, which its own elaboration settles.
/// against the conclusion's `Rel (Box A) …`; so are a level, and a rule's parameter.
/// An argument in `⦃ ⦄` that neither the place nor the statement wanted shows is looked up.
/// An argument may be proposed a value of another type, as with two function types or a λ.
/// An argument's type may itself be something applied to two of the lemma's arguments, as `Pr M u` is. That is no premise, since
/// An entry is taken as it is written, not computed: `f x` with `f` defined by cases still fits.
/// An entry stands at the head of an application: a constructor by itself is refused.
/// an entry that misfits under another binder is skipped, and the next is used;
/// An entry with an argument that is still open, and is neither a premise nor related by one, is not used: here the two notes for `y` disagree.
/// An instance whose type names what is rewritten is looked up for the new part.
/// And an entry that names its premise in a dead place is a congruence like any other, whatever stands beside it in the list.
/// and either also where only a later stage of unfolding shows it (`W T p q` stands for `Rel (T u0) p q`);
/// and of two possible values for one level, the one that gives the wanted relation is taken.
/// At a whole side of the goal a rule that takes no argument is used when it equals the side by computation.
/// binder whose type holds it. One that the place shows under a binder is found.
/// contravariant on the left, and a quantifier.
/// Equal parts are paid for once: in `x40 = sep x39 x39` the two `x39` are equal.
/// Guards against a panic. `P'' : F P'` has a type that depends on what the first part becomes.
/// here `d0.fst` would be a projection from no record.
/// Here nothing depends on the premise `p`, but a later type, a side, a constructor's field or a piece before the sides names it,
/// Lemmas declared in the call's own `mod _` block and named bare, over a relation and connectives that are abstract; one of
/// Lemmas of [`CLASS`], with `le` for their relation.
/// No congruence is listed, so the walk stops at the goal's left side.
/// On a chain of 40 stars the refusal must still come within bounded steps, not some 2⁴⁰ of them.
/// One place may be reached under two relations. `two-by-s`
/// One place may stand at two types in one context, as a constructor with no field in a data type with a parameter does.
/// One that is not of the argument's type is still refused: `box u` is no `Box Tr`.
/// One whose side is built from an argument that the match leaves open is a side condition, and is not walked.
/// or where no stage shows it but under a λ (`W2` is declared, and unfolds to nothing).
/// part, which is not entered.
/// place is not said to be one that no congruence goes into.
/// reaches `box u0` wanting `S (Box U) …`, where `box-mono`, which is for `R`, reads that and does not fit: nothing is found. `two-by-r` then
/// reaches the same place wanting `R (Box U) …`: it is walked again, and rewritten.
/// So `any` is not used, and `fixed` is.
/// So too where the innermost body holds a Π type or a record value.
/// So too where the shared parts are constructors.
/// So too with the connective behind a definition. And of equal parts the first is rewritten.
/// Such a value is refused, and antt does not panic.
/// that is the place only once both have computed is found, if the rule has nothing left to be found.
/// The congruence is not used there, and antt does not panic.
/// The copy at fixed levels has no level to find.
/// The first congruence may find an instance and then be unable to use it, its premise being of another relation. The second reaches
/// the last reflexivity, `rf : (T : U → Type κ) (x : T u0) → W T x x`, closes a goal whose side is a call.
/// The mark gives the direction, and the variance says where it is sound.
/// The part is paid for once.
/// The refusal names the abstract definition that the search was stuck on, and no definition that stands only in the type of a `let`.
/// The refusal prints the type of `c` without a panic.
/// The relation may be a field of the lemma's own argument. If that is in `⦃ ⦄` and has unfolded, the type of the sides tells it.
/// The same as data, as a caller of antt's library reads it: whose call, what sort of failure, and the typed enum through the view over antt's own tactics.
/// the same part, and the steps must not double with each level, under binders or not.
/// The same where the relation is a parameter of the module, and the congruence a hypothesis.
/// The side is checked at the first stage of unfolding that is an application of a listed relation.
/// The side must fit too: `g {κ + 1} x` looks like `g {1} u0` whatever `κ` is.
/// The statement wanted shows such a parameter also where a projection stands before the two sides, `(ord (Box A)).le …`;
/// The steps must not double with each definition.
/// the steps must not double with each level.
/// The table may come from a named set, and a rule too: a set is its list.
/// The tests above hold the data and parts of the words; this one holds the sentences whole.
/// them is used under a binder.
/// This text must not make antt panic, through `rw` and `simp` as well.
/// Three refusals that no other text here draws: an entry whose type cannot be inferred; an entry whose two sides are bare variables;
/// through an abbreviation that makes no use of it. Each text guards against a panic.
/// Two congruences may go under one binder. The steps must not double with each level.
/// Two congruences may lead back to a place through a binder that it does not name.
/// Two congruences may reach one part, as `monoR` and `mono∗` do.
/// Two congruences reach one part, and each has a premise `q` that nothing proves, which the part's type names and drops.
/// Under a binder the instance may mention the bound variable.
/// Under a binder too a part is walked once. And a congruence whose side unfolds to its bare argument has the place itself for a
/// Variance under a binder, and turned round twice. Which of two instances is taken goes by the list's order of congruences.
/// What `grw` says where it refuses: of each text, every declaration that has an error, with the whole of what that error says.
/// what follows depends on the argument, so it makes no congruence of a rule.
/// What is left of the goal is not determined: the ninth refusal, which holds the elaborator's own. The error still names the unknown, so that such a call can wait.
/// What is refused, and what it is told.
/// What more is refused, and what it is told.
/// What stands for a variable may have a type that is no pattern: `T u0`, a variable applied. That is no misfit:
/// what stands there may make no use of its level (`Ph {5}`), and the type of an argument tells the right one;
/// Where the last argument is refused, a note shows what `grw` has left of the goal.
/// While a side of the goal holds an unknown the call gives no term, and the refusal tells of the unknown.
/// With `mono∗` alone the part that stays gets the listed reflexivity.
/// With `κ := 5`, which `Ph {5}` suggests, the relation is the one wanted, but the side would be `g {6} u0`.
/// With no last argument, what is left of the goal is closed by a listed reflexivity, or the call is refused.
a-constructor : Rel (Box U) (box u0) (box u1)
a-constructor = grw (tr, rf, box-mono, h)
a-function : Rel (Box (U → U)) (box (λ z. u0)) (box (λ z. u0))
a-function = grw (tr, rf, box-mono, h)
a-level : R {0} u0 u1 → R {0} (s u0) (s u1)
a-level h = grw (r-tr, r-rf, s-mono, h)
a-rule : Rel (Box (Box U)) (box (box u0)) (box (box u0))
a-rule = grw (tr, rf, swap)
abbrev by : (a b c : N) → R a b → R b c → By b a c
abbrev By : N → N → N → Type 0
abbrev Cs : (ℕ → ℕ) → ℕ → ℕ → Type 0
abbrev dead2 {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → Type κ
abbrev El : ℕ → Type 0
abbrev F : Pr → Type 0
abbrev f {κ} : U → B {κ}
abbrev g : (X : Pr) → F X → Pr
abbrev Ge {κ} : (T : U → Type κ) → T u0 → T u0 → Type κ
abbrev ig : (x y : U) → Rel U x y → Type 0
abbrev ig {κ} : (x y : U) → Rel U x y → Type 0 → B {κ} → B {κ}
abbrev ig {κ} : (x y : U) → Rel U x y → Type 0 → B {κ} → B {κ}
abbrev ig {κ} : (x y : U) → Rel U x y → Type 0 → B {κ} → B {κ}
abbrev igT : (x y : U) → Rel U x y → Type 0 → Type 0
abbrev igV {κ} : (x y : U) → Rel U x y → Type 0 → B {κ} → B {κ}
abbrev Le : {{A : Type 0}} ⦃o : Ord A⦄ → A → A → Type 0
abbrev ord {κ} : (T : U → Type κ) → T u0 → Pre {κ} T
abbrev Past : N → N → N → Type 0
abbrev Ph {κ} : Type 0
abbrev Ph {κ} : Type 0
abbrev Ph {κ} : Type 0
abbrev R2 : (X : Pr) → F X → Type 0
abbrev same {κ} : B {κ} → B {κ}
abbrev sel {κ} : U → Rel U u0 u0 → B {κ} → B {κ}
abbrev T : (n : ℕ) → V n → Type 0
abbrev V : ℕ → Type 0
abbrev W : (T : U → Type 0) → T u0 → T u0 → Type 0
abbrev Wi {κ} : (T : U → Type κ) → (𝕀 → U) → T u0 → T u0 → Type κ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
after-it : U
after-it : U
after-it = u0
after-it = u0
another : ⦃o : Ord B⦄ (p : Ord B) ⦃l : Lawful B p⦄ (x : B) → p.le (g (f x)) (g x)
another p x = grw (via, same, mono, below)
any x y p = wax (g x) (g y)
any {κ} : (x y : U) → Rel U x y → W (λ z. Ph {κ}) (g {κ + 1} x) (g {κ + 1} y)
at-a-later-stage : Rel U u0 u1 → W (λ z. Box U) (box u0) (box u1)
at-a-later-stage h = grw (w-tr, w-rf, w-mono, h)
at-any-level x y p = wax (bx x) (bx y)
at-any-level {κ} : (x y : U) → Rel U x y → W {κ + 1} (λ z. B {κ}) (bx x) (bx y)
at-one-level : (x y : U) → Rel U x y → W {1} (λ z. B {0}) (bx x) (bx y)
at-one-level x y p = wax (bx x) (bx y)
axiom a : Pr
axiom any : (a b : ℕ) → a ≤ b
axiom Ax : (ℕ → ℕ) → ℕ → ℕ → Type 0
axiom b : Pr
axiom B : Type 0
axiom below : (a b : ℕ) → le a (h (record { x = a; y = b }))
axiom below : {over} (x : A) → {le} (f x) x
axiom c : Pr
axiom c {ℓ} : ℕ
axiom cc {ℓ} : ℕ
axiom cong : (a b : ℕ) (w : V b) → R (T b w) (λ _. c {0}) a b → K a (λ _. V b) w ≤ g b
axiom ent : Pr → Pr → Type 0
axiom f : {A : Type 0} → A → A
axiom f : ℕ → ℕ
axiom g : {A : Type 0} → A → A
axiom g : ℕ → ℕ
axiom g : ℕ → ℕ
axiom h : Pt → ℕ
axiom into : (f g : ℕ → ℕ) → ((x : ℕ) → le (f x) (g x)) → RW (record { fn = f }) (record { fn = g })
axiom into : (k : ℕ) (f g : ℕ → ℕ) → ((x : ℕ) → L (suc k) (f x) (g x)) → RI k (record { fn = f }) (record { fn = g })
axiom K : ℕ → (F : ℕ → Type 0) → F zero → ℕ
axiom L : ℕ → ℕ → ℕ → Type 0
axiom Lawful : (A : Type 0) → Ord A → Type 0
axiom le : ℕ → ℕ → Type 0
axiom le_b : B → B → Type 0
axiom le_trans : (a b c : ℕ) → a ≤ b → b ≤ c → a ≤ c
axiom mono : (F : ℕ → ℕ) (a b : ℕ) → Cs F a b → Ax F (g a) (g b)
axiom mono : (x y : Pr) ⦃o : Ok y⦄ → ent x y → ent (upd x) (upd y)
axiom mono : {over} (x y : A) → {le} x y → {le} (g x) (g y)
axiom other : B → B → Type 0
axiom out : (k : ℕ) (v w : W) (a : ℕ) → RI k v w → L k (v.fn a) (w.fn a)
axiom out : (v w : W) (a : ℕ) → RW v w → le (v.fn a) (w.fn a)
axiom Px : (ℕ → ℕ) → ℕ → ℕ → Type 0
axiom R : Type 0 → (ℕ → ℕ) → ℕ → ℕ → Type 0
axiom RI : ℕ → W → W → Type 0
axiom rule {ℓ} : (n : ℕ) → R ℕ (λ _. c {ℓ}) (suc n) zero
axiom rule {ℓ} : Px (λ x. cc {ℓ}) zero (f zero)
axiom RW : W → W → Type 0
axiom same : (k a : ℕ) → L k a a
axiom same : {over} (x : A) → {le} x x
axiom upd : Pr → Pr
axiom via : (a b c : ℕ) → le a b → le b c → le a c
axiom via : (F : ℕ → ℕ) (a b c : ℕ) → Ax F a b → Ax F b c → Ax F a c
axiom via : (k a b c : ℕ) → L k a b → L k b c → L k a c
axiom via : (x y z : Pr) → ent x y → ent y z → ent x z
axiom via : {over} (x y z : A) → {le} x y → {le} y z → {le} x z
axiom via_any : (A : Type 0) (o : Ord A) (x y z : A) → o.le x y → o.le y z → o.le x z
axiom via_ok : (x y z : Pr) ⦃o : Ok y⦄ → ent x y → ent y z → ent x z
axiom ◌≤◌ : ℕ → ℕ → Type 0
bare : Rel (Box U) (box u0) (box u1)
bare = grw (tr, rf, odd-mono, h)
bound : (A : Type 0) ⦃o : Ord A⦄ ⦃l : Lawful A o⦄ (x : A) → Le (g (f x)) (g x)
bound A x = grw (via, same, mono, below)
box-mono A x y p = rax (box x) (box y)
box-mono A x y p = rax (box x) (box y)
box-mono {ℓ} : (A : Type ℓ) (x y : A) → R A x y → R (Box A) (box x) (box y)
box-mono {ℓ} : (A : Type ℓ) (x y : A) → Rel A x y → Rel (Box A) (box x) (box y)
box-mono2 : (n : N) (A : Type 0) (x y : A) → R2 n A x y → R2 n (Box A) (box x) (box y)
box-mono2 n A x y p = r2 (box x) (box y)
By (s _) a c = N → R a c
by a (s _) c _ _ = λ _. r
by a z c _ _ = (z, r)
By z a c = N × R a c
by-hand : (c : C {3}) → Rel U u0 u1 → W {4} (λ z. Ph {5}) (λ z. E {3} c) (ex u0) (ex u1)
by-hand c h = cong {3} c u0 u1 h
by-its-copy : Rel U u0 u1 → W {1} (λ z. B {0}) (bx u0) (bx u1)
by-its-copy h = grw (tr, rf, at-one-level, h)
by-the-lemma : Rel U u0 u1 → W {1} (λ z. B {0}) (bx u0) (bx u1)
by-the-lemma h = grw (tr, rf, at-any-level, h)
C : (P P' : Pr) (P'' : F P') → ent P P' → R2 P' P'' → ent (wrapL P) (g P' P'')
C P P' P'' p q = ax (wrapL P) (g P' P'')
cong : (x y : U) → Rel U x y → W {1} (λ z. B {0}) (same (bx x)) (same (bx y))
cong t x y p = wax (ex x) (ex y)
cong x y p = wax (bc (bx x)) (bc (bx y))
cong x y p = wax (bx x) (bx y)
cong x y p = wax (bx x) (bx y)
cong x y p = wax (bx x) (bx y)
cong x y p = wax (f x) (f y)
cong {κ} : (t : C {κ}) (x y : U) → Rel U x y → W {κ + 1} (λ z. Ph {κ}) (λ z. E {κ} t) (ex x) (ex y)
cong {κ} : (x y : U) (p : Rel U x y) → W {κ + 1} (λ z. B {κ}) (bc (ig x y p (U → U) (bx x))) (bc (bx y))
cong {κ} : (x y : U) (p : Rel U x y) → W {κ + 1} (λ z. B {κ}) (ig x y p (U → U) (bx x)) (bx y)
cong {κ} : (x y : U) (p : Rel U x y) → W {κ + 1} (λ z. igT x y p (U → U)) (λ z. B {κ}) (bx x) (bx y)
cong {κ} : (x y : U) (p : Rel U x y) → W2 {κ + 1} (B {κ}) (ig x y p (U → U) (f x)) (f y)
cong2 x y p = wax (bx x) (bx y)
cong2 {κ} : (x y : U) (p : Rel U x y) → W {κ + 1} (λ z. igT x y p (U → U)) (λ z. B {κ}) (igV x y p (U → U) (bx x)) (igV x y p (U → U) (bx y))
cong3 x y p q = wax (sel x p (bx x)) (bx y)
cong3 {κ} : (x y : U) (p : Rel U u0 u0) (q : Rel U x y) → W2 {κ + 1} (B {κ}) (sel x p (bx x)) (bx y)
const CLASS: &str = "record Ord (A : Type 0) : Type 1 where
const PRE: &str = r#"mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (upd : Pr → Pr) (wand : Pr → Pr → Pr)
Cs F (suc a) b = ℕ
Cs F zero b = Px F zero b
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data B {κ} : Type (κ + 1) where
data Bool : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box {ℓ} (A : Type ℓ) : Type ℓ where
data Box {ℓ} (A : Type ℓ) : Type ℓ where
data C {κ} : Type κ where
data D : Type 0 where
data E {κ} (c : C {κ}) : Type (κ + 1) where
data ent : Pr → Pr → Type 0 where
data ent : Pr → Pr → Type 0 where
data ent : Pr → Pr → Type 0 where
data Fn {ℓ} (A : Type ℓ) : Type ℓ where
data Lt {κ} (T : U → Type κ) (o : T u0) : T u0 → T u0 → Type κ where
data N : Type 0 where
data Pr (A : Type 0) (B : Type 0) : Type 0 where
data Pr : Type 0 where
data Q2 (C : Type 0) : Type 0 where
data Q2 (C : Type 0) : Type 0 where
data Q2 (C : Type 0) : Type 0 where
data Q2 {κ} (A C : Type 0) : Type (κ + 1) where
data R (a b : N) : Type 0 where
data R {κ} : U → U → Type κ where
data R {ℓ} (A : Type ℓ) : A → A → Type ℓ where
data R2 (n : N) (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel (A : Type 0) : A → A → Type 0 where
data Rel {ℓ} (A : Type ℓ) : A → A → Type ℓ where
data S {ℓ} (A : Type ℓ) : A → A → Type ℓ where
data Tr : Type 0 where
data Tr : Type 0 where
data Two (X Y : Type 0) : Type 0 where
data Two : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data W (S : U → Type 0) : U → U → Type 0 where
data W (T : U → Type 0) : T u0 → T u0 → Type 0 where
data W (T : U → Type 0) : T u0 → T u0 → Type 0 where
data W (T : U → Type 0) : T u0 → T u0 → Type 0 where
data W {κ} (S : U → Type 0) (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (S : U → Type 0) (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (S : U → Type 0) (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) (S : U → Type 0) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W {κ} (T : U → Type κ) : T u0 → T u0 → Type κ where
data W2 (T : U → Type 0) : T u0 → T u0 → Type 0 where
data W2 {κ} (A : Type κ) : A → A → Type κ where
data Wpath {κ} (T : U → Type κ) (a : T u0) (e : Path (T u0) a a) : T u0 → T u0 → Type κ where
data Wrap {κ} : Type (κ + 1) where
dead : (x y : U) (p : Rel U x y) → W {1} (λ z. B {0}) (bq x (ig x y p)) (bq y (ig x y p))
dead x y p = wax (bq x U) (bq y U)
dead2 T x y z p = W T y z
declared : (x : B) → Le (g (f x)) (g x)
declared x = grw (via, same, mono, below)
deep-constructor : Rel (Box (Box U)) (box (box u0)) (box (box u1))
deep-constructor = grw (tr, rf, box-mono, h)
drop : (P Q : Pr) → ent (sep P Q) (sep P Q)
drop : {n : N} → R2 n (Box U) (box u0) (box u1) → U
drop p = u0
drop P Q = same (sep P Q)
drops_the_middle : (w : N) → R z (s z) → R (s z) w → Past z z w
drops_the_middle w h k = grw (past, h) k
El (suc n) = Bool
El zero = ℕ
F (wrapL p) = Pr
F pa = Pr
F pb = N → Pr
f u0 = bx u0
f u1 = bx u1
fixed : (x y : U) → Rel U x y → W (λ z. Ph {5}) (g {1} x) (g {1} y)
fixed x y p = wax (g x) (g y)
flag : R Two (two (box u0) (box u0)) (two (box u1) (box u0))
flag = grw (tr, rf, box-mono, two-by-s, two-by-r, h)
fn a_conclusion_that_names_the_middle() {
fn a_constructor_is_no_entry() {
fn a_goal_that_is_only_an_unknown() {
fn a_guess_at_a_relation_that_computes_at_its_sides() {
fn a_guess_is_held_against_the_relation_alone() {
fn a_level_read_under_a_binder_is_only_proposed() {
fn a_level_that_stands_only_under_a_binder_of_the_relations_argument() {
fn a_parameter_that_nothing_shows() {
fn a_parameter_that_only_a_relation_variable_shows() {
fn a_parameter_that_only_the_relation_shows() {
fn a_parameter_that_the_relation_shows_less_plainly() {
fn a_part_is_walked_once() {
fn a_part_that_stays_gets_reflexivity() {
fn a_part_that_the_first_congruence_cannot_use() {
fn a_part_under_a_type_former_with_binders() {
fn a_part_whose_type_names_a_premise_that_is_still_open() {
fn a_place_too_large_to_write_out_is_told_as_such() {
fn a_premise_over_an_open_argument_is_no_part() {
fn a_premise_that_is_left_is_told() {
fn a_premise_that_is_named_in_a_dead_place_is_computed_away() {
fn a_proposed_level_is_held_against_the_side_that_was_matched() {
fn a_reflexivity_over_a_family_closes_a_goal_whose_side_is_a_call() {
fn a_refusal_of_the_last_argument_comes_with_the_goal_that_is_left() {
fn a_relation_that_is_a_field_of_an_argument() {
fn a_rule_that_finds_nothing_in_a_goal_whose_parts_are_shared_says_so() {
fn a_side_that_is_a_constructor_applied() {
fn a_side_that_is_not_yet_determined() {
fn a_transitivity_ends_in_the_goal() {
fn a_type_applied_to_two_arguments_is_no_premise() {
fn a_value_that_shares_its_parts_is_not_read_back() {
fn a_variable_met_again_at_another_type() {
fn a_way_back_through_a_binder_is_seen() {
fn a_way_back_under_another_statement_is_no_loop() {
fn a_whole_side_by_conversion() {
fn admitted(c: &Checked, names: &[&str]) {
fn an_answer_that_leans_on_the_way_is_not_remembered() {
fn an_answer_that_read_what_was_wanted_serves_only_there() {
fn an_argument_whose_type_depends_on_what_a_part_becomes() {
fn an_entry_may_have_any_number_of_level_parameters() {
fn an_entry_that_names_a_premise_is_read_as_it_is_written() {
fn an_entry_with_an_argument_still_open_is_not_confirmed() {
fn an_entry_with_implicit_arguments() {
fn an_entry_with_no_type_one_that_fits_all_and_a_congruence_tried_from_the_right() {
fn an_instance_argument_is_looked_up() {
fn an_instance_for_the_new_part() {
fn an_unknown_among_the_relations_arguments() {
fn constructors_that_share_their_parts_are_not_read_back() {
fn declared_lemmas_of_the_calls_own_block() {
fn definitions_are_looked_through() {
fn directions_and_variance() {
fn doubled(n: usize, leaf: &str) -> String {
fn equal_parts_in_nodes_of_their_own_are_walked_once() {
fn more_of_variance_and_order() {
fn more_refusals() {
fn no_part_is_walked_under_an_open_argument() {
fn of_the_class(le: &str) -> String {
fn one_node_at_two_types() {
fn refusals() {
fn refusals_as_data() {
fn refused(c: &Checked, n: &str, kind: EK, says: &str) {
fn rewrites_the_left_side() {
fn the_side_confirmed_is_read_as_the_pattern_was() {
fn the_table_in_a_set() {
fn the_walk_ends() {
fn two_congruences_under_one_binder() {
fn two_congruences_under_one_binder_over_what_is_told_by_its_node() {
fn under_a_binder() {
fn under_a_field_of_a_law_record() {
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
fn what_a_place_becomes_is_held_to_its_type() {
fn what_each_refusal_says() {
fn what_grw_goes_by_is_not_determined_as_data() {
fn what_the_matcher_proposes_is_held_to_its_type() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
fn with_no_last_argument() {
fn-mono A f g p = rax (fn f) (fn g)
fn-mono {ℓ} : (A : Type ℓ) (f g : U → A) → ((z : U) → Rel A (f z) (g z)) → Rel (Fn A) (fn f) (fn g)
for-any x y p = wax (bx x) (bx y)
for-any {κ} : (x y : U) → Rel U x y → W {κ + 1} (λ z. Ph {κ}) (λ z. B {κ}) (bx x) (bx y)
for-fixed : (x y : U) → Rel U x y → W {1} (λ z. Ph {0}) (λ z. B {0}) (bx x) (bx y)
for-fixed x y p = wax (bx x) (bx y)
for-plain x y p = wax (bx x) (bx y)
for-plain {κ} : (x y : U) → Rel U x y → W {κ + 1} (λ z. B {κ}) (λ z. U) (bx x) (bx y)
for-rel : (x y : U) → Rel U x y → W {1} (λ z. B {0}) (λ z. Rel U z z) (bx x) (bx y)
for-rel x y p = wax (bx x) (bx y)
g (wrapL p) y = y
g pa y = y
g pb y = y n0
g x = x
g {κ} : U → U
Ge T a b = W T b a
goal : Rel U u0 u1 → (ord {1} (λ z. B {0}) (bx u0)).le (bx u1) (bx u0) (bx u1)
goal : Rel U u0 u1 → W (λ z. Ph {5}) (g {1} u0) (g {1} u1)
goal : Rel U u0 u1 → W {1} (λ z. Ph {5}) (λ z. B {0}) (bx u0) (bx u1)
goal h = grw (tr, rf, any, fixed, h)
goal h = grw (tr, rf, for-any, for-fixed, h)
goal h = grw (tr, rf, lem, h)
goal-alone : Rel U u0 u1 → W {1} (λ z. B {0}) (bq u0 U) (bq u1 U)
goal-alone h = grw (tr, rf, good, h)
goal-before : Rel U u0 u1 → W {1} (λ z. U) (λ z. B {0}) (bx u0) (bx u1)
goal-before h = grw (tr, rf, cong, h)
goal-before-other : Rel U u0 u1 → W {1} (λ z. Rel U z z) (λ z. B {0}) (bx u0) (bx u1)
goal-before-other h = grw (tr, rf, cong, h)
goal-both : Rel U u0 u1 → W {1} (λ z. U) (λ z. B {0}) (bx u0) (bx u1)
goal-both h = grw (tr, rf, cong2, h)
goal-by-a-level-read : W {1} (λ z. Wrap {0}) (wr (bx u0)) (wr (bx u1))
goal-by-a-level-read = grw (tr, rf, wrap-ge, ← rule-ge2)
goal-by-a-level-written : W {1} (λ z. Wrap {0}) (wr (bx u0)) (wr (bx u1))
goal-by-a-level-written = grw (tr, rf, wrap-ge, ← rule-ge2 {0})
goal-closed : Rel U u0 u1 → W2 {1} (B {0}) (f u0) (f u1)
goal-closed h = grw (tr, rf, cong, h)
goal-e : Rel U u0 u1 → Wi {1} (λ z. B {0}) (λ i. u0) (bx u0) (bx u1)
goal-e h = grw (tre, rfe, leme, h)
goal-e-other : Rel U u0 u1 → Wi {1} (λ z. B {0}) (λ i. u1) (bx u0) (bx u1)
goal-e-other h = grw (tre, rfe, leme, h)
goal-e-told : Rel U u0 u1 → Wi {1} (λ z. B {0}) (λ i. u0) (bx u0) (bx u1)
goal-e-told h = grw (tre, rfe, leme0, h)
goal-good-first : Rel U u0 u1 → W {1} (λ z. B {0}) (bq u0 U) (bq u1 U)
goal-good-first h = grw (tr, rf, good, dead, h)
goal-no-idle : Rel U u0 u1 → W (λ z. Ph {5}) (g {1} u0) (g {1} u1)
goal-no-idle h = grw (tr, rf, fixed, h)
goal-p : (e : Path (B {0}) (bx u0) (bx u0)) → Rel U u0 u1 → Wpath {1} (λ z. B {0}) (bx u0) e (bx u0) (bx u1)
goal-p e h = grw (trp, rfp, lemp, h)
goal-plain : (w v : U) → Rel U w v → W2 {1} (B {0}) (f w) (f v)
goal-plain : Rel U u0 u1 → W {1} (λ z. B {0}) (λ z. U) (bx u0) (bx u1)
goal-plain h = grw (tr, rf, for-plain, for-rel, h)
goal-plain w v h = grw (tr, rf, plain, h)
goal-q : (e : Path (B {0}) (bx u0) (bx u0)) → Rel U u0 u1 → Wpath {1} (λ z. B {0}) (bx u0) e (bx u0) (bx u1)
goal-q e h = grw (trp, rfp, lemq, h)
goal-q-refl : Rel U u0 u1 → Wpath {1} (λ z. B {0}) (bx u0) (λ i. bx u0) (bx u0) (bx u1)
goal-q-refl h = grw (trp, rfp, lemq, h)
goal-read : Rel U u0 u1 → W {1} (λ z. B {0}) (bc (bx u0)) (bc (bx u1))
goal-read : Rel U u0 u1 → W {1} (λ z. B {0}) (bx u0) (bx u1)
goal-read h = grw (tr, rf, cong, h)
goal-read h = grw (tr, rf, cong, h)
goal-refl : Rel U u0 u1 → Wpath {1} (λ z. B {0}) (bx u0) (λ i. bx u0) (bx u0) (bx u1)
goal-refl h = grw (trp, rfp, lemp, h)
goal-rel : Rel U u0 u1 → W {1} (λ z. B {0}) (λ z. Rel U z z) (bx u0) (bx u1)
goal-rel h = grw (tr, rf, for-plain, for-rel, h)
goal-rel-swapped : Rel U u0 u1 → W {1} (λ z. B {0}) (λ z. Rel U z z) (bx u0) (bx u1)
goal-rel-swapped h = grw (tr, rf, for-rel, for-plain, h)
goal-sel : (w v : U) (r : Rel U u0 u0) → Rel U w v → W2 {1} (B {0}) (sel w r (bx w)) (bx v)
goal-sel w v r h = grw (tr, rf, cong3, h)
goal-swapped : Rel U u0 u1 → W (λ z. Ph {5}) (g {1} u0) (g {1} u1)
goal-swapped h = grw (tr, rf, fixed, any, h)
goal-told : Rel U u0 u1 → (ord {1} (λ z. B {0}) (bx u0)).le (bx u1) (bx u0) (bx u1)
goal-told h = grw (tr, rf, lem {0}, h)
goal-tr2 : Rel U u0 u1 → W {1} (λ z. B {0}) (bq u0 U) (bq u1 U)
goal-tr2 h = grw (tr2, rf, good, h)
goal-var : (w v : U) → Rel U w v → W2 {1} (B {0}) (f w) (f v)
goal-var w v h = grw (tr, rf, cong, h)
goal-with-dead : Rel U u0 u1 → W {1} (λ z. B {0}) (bq u0 U) (bq u1 U)
goal-with-dead h = grw (tr, rf, dead, good, h)
goal-written : Rel U u0 u1 → W {1} (λ z. B {0}) (bc (bx u0)) (bc (bx u1))
goal-written : Rel U u0 u1 → W {1} (λ z. B {0}) (bx u0) (bx u1)
goal-written h = grw (tr, rf, cong {0}, h)
goal-written h = grw (tr, rf, cong {0}, h)
good : (x y : U) (A : Type 0) → Rel U x y → W {1} (λ z. B {0}) (bq x A) (bq y A)
good x y A p = wax (bq x A) (bq y A)
h : ent pa pb
h : R U u0 u1
h : Rel U u0 u1
h : Rel U u0 u1
h : Rel U u0 u1
h : Rel U u0 u1
h = ax pa pb
h = rax u0 u1
h = rax u0 u1
h = rax u0 u1
h = rax u0 u1
h = rax u0 u1
h2 : (n : N) → R2 n U u0 u1
h2 n = r2 u0 u1
id⊢ : (P : Pr) → ent P P
id⊢ P = same P
ig x y p = U
ig x y p A b = b
ig x y p A b = b
ig x y p A b = b
igT x y p A = U
igV x y p A b = b
infix 4 ◌≡◌
infix 4 ◌≤◌
instance abbrev ord_b : Ord B
instance axiom lawful_b : Lawful B ord_b
instance axiom ok_a : Ok a
instance axiom ok_b : Ok b
it : (n : ℕ) → Ax (λ x. cc {1}) (g (f zero)) n → Ax (λ x. cc {1}) (g zero) n
it : (v : W) (n : ℕ) (p : Pt) → le (v.fn n) p.x → le (v.fn n) (h p)
it : (v w : W) (n : ℕ) → ((m : ℕ) → RI (suc m) v w) → L zero (v.fn n) (w.fn n)
it n k = grw (via, mono, rule) k
it v n p q = grw (via, into, out, ← below) q
it v w n q = grw (via, same, out, into, q)
k1 : (n : ℕ) → K (suc n) (λ _. V (suc n)) tt ≤ zero
k1 n = grw (le_trans, cong, rule) (any _ _)
Le ⦃o⦄ = o.le
lem o p x y q = lax (bx x) (bx y)
lem {κ} : (o p : B {κ}) (x y : U) → Rel U x y → (ord {κ + 1} (λ z. B {κ}) o).le p (bx x) (bx y)
leme x y p = wax (bx x) (bx y)
leme {κ} : (x y : U) → Rel U x y → Wi {κ + 1} (λ z. B {κ}) (λ i. u0) (bx x) (bx y)
leme0 : (x y : U) → Rel U x y → Wi {1} (λ z. B {0}) (λ i. u0) (bx x) (bx y)
leme0 x y p = wax (bx x) (bx y)
lemp a e x y p = wpx (bx x) (bx y)
lemp {κ} : (a : B {κ}) (e : Path (B {κ}) a a) (x y : U) → Rel U x y → Wpath {κ + 1} (λ z. B {κ}) a e (bx x) (bx y)
lemq x y p = wpx (bx x) (bx y)
lemq {κ} : (x y : U) → Rel U x y → Wpath {κ + 1} (λ z. B {κ}) (bx u0) (λ i. bx u0) (bx x) (bx y)
middle : ent a b → ent b c → ent a c
middle h k = grw (via_ok, h) k
mod _ (A : Type 0) (le : A → A → Type 0) (M : Mag A)
mod _ (A B : Type 0) (p : A ≡ B) (b0 : B)
mod _ (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr)
mod _ (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr)
mod _ (G : U → Type 0) (f : G u0 → U) where
mod _ (G : U → Type 0) (f : G u1 → U) (g : G u0 → U) where
mod _ (G : U → Type 0) (f : G u1 → U) (g : G u0 → U) where
mod _ (G : U → Type 0) (f : G u1 → U) where
mod _ (le : N → N → Type 0) (tr : (a b c : N) → le a b → le b c → le a c)
mod _ (le : Tr → Tr → Type 0)
mod _ (le : Tr → Tr → Type 0)
mod _ (ord : (A : Type 0) → Preorder A)
mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0)
mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (emp : Pr)
mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (upd : Pr → Pr) (wand : Pr → Pr → Pr)
mod _ (R : (A : Type 0) → A → A → Type 0)
mod _ (R : (A : Type 0) → A → A → Type 0)
mod _ (R : (X : Type 0) → X → X → Type 0)
mod _ (R : Type 0 → N → N → Type 0)
monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q)
monoL P P' Q h = onL P P' Q h
no_field : (x y : B) → other x y → other (f x) y
no_field x y t = grw (via, below) t
none : (A : Type 0) ⦃o : Ord A⦄ (x : A) → Le (f x) x
none : ent a c → ent (upd c) c → ent (upd a) c
none A x = grw (via, same, below)
none h k = grw (via, mono, h) k
odd-mono : (B : Type 0) (f : B → B) (x y : U) → Rel U x y → Rel (Box U) (box x) (box y)
odd-mono : (B : Type 0) (f : B → B) (x y : U) → Rel U x y → Rel (Box U) (box x) (box y)
odd-mono : (B : Type 0) (f : B → B) (x y : U) → Rel U x y → Rel (Box U) (box x) (box y)
odd-mono B f x y p = rax (box x) (box y)
odd-mono B f x y p = rax (box x) (box y)
odd-mono B f x y p = rax (box x) (box y)
only-under-a-binder : Rel U u0 u1 → W2 (λ z. Box U) (box u0) (box u1)
only-under-a-binder h = grw (w2-tr, w2-rf, w2-mono, h)
ord T o = record { pt = o; le = Lt T }
ord_b = record { le = le_b }
other-level : (c : C {3}) → Rel U u0 u1 → W {4} (λ z. Ph {5}) (λ z. E {3} c) (ex u0) (ex u1)
other-level c h = grw (tr, rf, cong, h)
part : ent a b → ent (upd b) c → ent (upd a) c
part h k = grw (via, mono, h) k
past : (a b c : N) → R a b → R b c → Past b a c
Past _ a c = R a c
past a b c _ _ = r
Ph = U
Ph = U
Ph = U
plain : (o : Ord B) (x y z : B) → o.le x y → o.le y z → o.le x z
plain o x y z h t = grw (via_any, h) t
plain x y p = wax (f x) (f y)
plain {κ} : (x y : U) (p : Rel U x y) → W2 {κ + 1} (B {κ}) (f x) (f y)
Pr : Type 0
Pr : Type 0
Pr = D
Pr = D
r-rf x = rr x x
r-rf {κ} : (x : U) → R {κ} x x
r-tr x y z p q = rr x z
r-tr {κ} : (x y z : U) → R {κ} x y → R {κ} y z → R {κ} x z
R2 (wrapL p) y = ent y y
R2 pa y = ent y y
R2 pb y = ent (y n0) (y n0)
record Ok (p : Pr) : Type 0 where
record Pre {κ} (T : U → Type κ) : Type (κ + 1) where
record Preorder (A : Type 0) : Type 1 where
record Pt : Type 0 where
record Rr : Type 0 where
record W : Type 0 where
record W : Type 0 where
rf : (A : Type 0) (x : A) → Rel A x x
rf : (A : Type 0) (x : A) → Rel A x x
rf : (A : Type 0) (x : A) → Rel A x x
rf : (S : U → Type 0) (x : U) → W S x x
rf : (T : U → Type 0) (x : T u0) → W T x x
rf : (T : U → Type 0) (x : T u0) → W T x x
rf : (T : U → Type 0) (x : T u0) → W T x x
rf A x = rax x x
rf A x = rax x x
rf A x = rax x x
rf A x = rax x x
rf A x = rax x x
rf A x = wax x x
rf S T x = wax x x
rf S T x = wax x x
rf S T x = wax x x
rf S x = wax x x
rf T o p x = lax x x
rf T S x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf T x = wax x x
rf {κ} : (A : Type κ) (x : A) → W2 A x x
rf {κ} : (S : U → Type 0) (T : U → Type κ) (x : T u0) → W S T x x
rf {κ} : (S : U → Type 0) (T : U → Type κ) (x : T u0) → W S T x x
rf {κ} : (S : U → Type 0) (T : U → Type κ) (x : T u0) → W S T x x
rf {κ} : (T : U → Type κ) (o p : T u0) (x : T u0) → (ord T o).le p x x
rf {κ} : (T : U → Type κ) (S : U → Type 0) (x : T u0) → W T S x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {κ} : (T : U → Type κ) (x : T u0) → W T x x
rf {ℓ} : (A : Type ℓ) (x : A) → R A x x
rf {ℓ} : (A : Type ℓ) (x : A) → Rel A x x
rfe T e x = wax x x
rfe {κ} : (T : U → Type κ) (e : 𝕀 → U) (x : T u0) → Wi T e x x
rfp T a e x = wpx x x
rfp {κ} : (T : U → Type κ) (a : T u0) (e : Path (T u0) a a) (x : T u0) → Wpath T a e x x
right : (w : Box U) → Rel (Box U) w (box u0)
right : (w : Box U) → Rel (Box U) w (box u0)
right w = grw (tr, rf, odd-mono, h)
right w = grw (tr, rf, odd-mono, h)
rule-ge2 x = wax (bx u1) (bx x)
rule-ge2 {κ} : (x : U) → Ge {κ + 1} (λ z. B {κ}) (bx x) (bx u1)
ruleset table = (via, id⊢, monoL)
ruleset wrong = (via, drop)
s-mono x y p = rr (s x) (s y)
s-mono {κ} : (x y : U) → R {κ} x y → R {κ} (s x) (s y)
same b = b
same-level : (c : C {3}) → Rel U u0 u1 → W {4} (λ z. Ph {3}) (λ z. E {3} c) (ex u0) (ex u1)
same-level c h = grw (tr, rf, cong, h)
sel u0 p b = b
sel u1 p b = b
swap A x = rax (box (box x)) (box (box x))
swap {ℓ} : (A : Type ℓ) (x : A) → Rel (Box (Box A)) (box (box x)) (box (box x))
T (suc n) _ = ℕ
t : U
t = drop (grw (tr2, box-mono2, h2) (r2 (box u1) (box u1)))
T zero h = El (h zero)
through-an-abbreviation : Rel U u0 u1 → W {1} (λ z. B {0}) (same (bx u0)) (bx u1)
through-an-abbreviation h = grw (tr, rf, cong, h)
tr : (A : Type 0) (x y z : A) → Rel A x y → Rel A y z → Rel A x z
tr : (A : Type 0) (x y z : A) → Rel A x y → Rel A y z → Rel A x z
tr : (A : Type 0) (x y z : A) → Rel A x y → Rel A y z → Rel A x z
tr : (S : U → Type 0) (x y z : U) → W S x y → W S y z → W S x z
tr : (T : U → Type 0) (x y z : T u0) → W T x y → W T y z → W T x z
tr : (T : U → Type 0) (x y z : T u0) → W T x y → W T y z → W T x z
tr : (T : U → Type 0) (x y z : T u0) → W T x y → W T y z → W T x z
tr A x y z p q = rax x z
tr A x y z p q = rax x z
tr A x y z p q = rax x z
tr A x y z p q = rax x z
tr A x y z p q = rax x z
tr A x y z p q = wax x z
tr S T x y z p q = wax x z
tr S T x y z p q = wax x z
tr S T x y z p q = wax x z
tr S x y z p q = wax x z
tr T o p x y z a b = lax x z
tr T S x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr T x y z p q = wax x z
tr {κ} : (A : Type κ) (x y z : A) → W2 A x y → W2 A y z → W2 A x z
tr {κ} : (S : U → Type 0) (T : U → Type κ) (x y z : T u0) → W S T x y → W S T y z → W S T x z
tr {κ} : (S : U → Type 0) (T : U → Type κ) (x y z : T u0) → W S T x y → W S T y z → W S T x z
tr {κ} : (S : U → Type 0) (T : U → Type κ) (x y z : T u0) → W S T x y → W S T y z → W S T x z
tr {κ} : (T : U → Type κ) (o p : T u0) (x y z : T u0) → (ord T o).le p x y → (ord T o).le p y z → (ord T o).le p x z
tr {κ} : (T : U → Type κ) (S : U → Type 0) (x y z : T u0) → W T S x y → W T S y z → W T S x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {κ} : (T : U → Type κ) (x y z : T u0) → W T x y → W T y z → W T x z
tr {ℓ} : (A : Type ℓ) (x y z : A) → R A x y → R A y z → R A x z
tr {ℓ} : (A : Type ℓ) (x y z : A) → Rel A x y → Rel A y z → Rel A x z
tr2 : (n : N) (A : Type 0) (x y z : A) → R2 n A x y → R2 n A y z → R2 n A x z
tr2 n A x y z p q = r2 x z
tr2 T x y z p q = wax x z
tr2 {κ} : (T : U → Type κ) (x y z : T u0) (p : W T x y) (q : dead2 T x y z p) → W T x z
tre T e x y z p q = wax x z
tre {κ} : (T : U → Type κ) (e : 𝕀 → U) (x y z : T u0) → Wi T e x y → Wi T e y z → Wi T e x z
trp T a e x y z p q = wpx x z
trp {κ} : (T : U → Type κ) (a : T u0) (e : Path (T u0) a a) (x y z : T u0) → Wpath T a e x y → Wpath T a e y z → Wpath T a e x z
turns_on_the_middle : (w : N) → R z (s z) → R (s z) w → By z z w
turns_on_the_middle w h k = grw (by, h) k
two-by-r : (a a' b : Box U) → R (Box U) a a' → R Two (two a b) (two a' b)
two-by-r a a' b p = rax (two a b) (two a' b)
two-by-s : (a a' b : Box U) → S (Box U) a a' → R Two (two a b) (two a' b)
two-by-s a a' b p = rax (two a b) (two a' b)
two-deep : (w : U) → Rel U w u1 → Rel (Box (Box U)) (box (box w)) (box (box u1))
two-deep w hw = grw (tr, rf, box-mono, hw)
under-binders : Rel (Fn (Box U)) (fn (λ z. box u0)) (fn (λ z. box u1))
under-binders = grw (tr, rf, fn-mono, box-mono, h)
unfolded : (x : B) → le_b (g (f x)) (g x)
unfolded x = grw (via, same, mono, below)
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
V (suc n) = Bool
V zero = ℕ → ℕ
via : (P Q R : Pr) → ent P Q → ent Q R → ent P R
via : (P Q R : Pr) → ent P Q → ent Q R → ent P R
via P Q R h k = then P Q R h k
via P Q R p q = ax P R
W T p q = Rel (T u0) p q
w-mono : (A : Type 0) (x y : A) → Rel A x y → W (λ z. Box A) (box x) (box y)
w-mono A x y p = rax (box x) (box y)
w-rf : (T : U → Type 0) (x : T u0) → W T x x
w-rf T x = rax x x
w-tr : (T : U → Type 0) (x y z : T u0) → W T x y → W T y z → W T x z
w-tr T x y z p q = rax x z
w2-mono : (A : Type 0) (x y : A) → Rel A x y → W2 (λ z. Box A) (box x) (box y)
w2-mono A x y p = wax (box x) (box y)
w2-rf : (T : U → Type 0) (x : T u0) → W2 T x x
w2-rf T x = wax x x
w2-tr : (T : U → Type 0) (x y z : T u0) → W2 T x y → W2 T y z → W2 T x z
w2-tr T x y z p q = wax x z
Wi T e p q = W T p q
wrap-ge x y p = wax (wr x) (wr y)
wrap-ge {κ} : (x y : B {κ}) → Ge {κ + 1} (λ z. B {κ}) x y → W {κ + 1} (λ z. Wrap {κ}) (wr x) (wr y)
written : (A : Type 0) ⦃o : Ord A⦄ (l : Lawful A o) (x : A) → Le (f x) x
written : Rel (Box U) (box u0) (box u1)
written = grw (tr, rf, odd-mono U (λ z. z), h)
written A l x = grw (via ⦃l = l⦄, same ⦃l = l⦄, below ⦃l = l⦄)
x : (a b : Pr) → ent a b → ent a b
x : (a b d : Pr) → ent a b → ent (sep a d) (sep b d)
x : ent (wrapL pa) pa
x = grw (via, C, h) (ax pa pa)
x a b d h = grw (table, h) (id⊢ (sep b d))
x a b h = grw (then, h) (same b)
y : (a b d : Pr) → ent a b → ent (sep a d) (sep b d)
y a b d h = grw (wrong, h) (id⊢ (sep b d))
{chain}  nothing : x40 ⊢ x40
{PRE}
{PRE}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
