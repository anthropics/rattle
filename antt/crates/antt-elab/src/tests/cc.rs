





















































































































































































































































































































































































































































                    "did not try again without one of the proof's equations, since an entry leaves an argument open"
                    assert!(d.steps.elaboration < 600_000, "{}", d.steps.elaboration);
                    assert_eq!(verdict(c, &d.name).1, Some(EK::NoProofFound));
                    bound: bound.clone(),
                    most: *most,
                    not_copied("pickL {A = ℕ} (n + 0) 0 0", "pickL {A = ℕ} n 0 0"), not_copied("pickL {A = ℕ} (n + 0) 1 1", "pickL {A = ℕ} n 1 1"),
                    times,
                 1 time(s) a form of a term or a type took more than 50,000 steps to read, and was left out; \
                 2 time(s) after two such types, another took more than 10,000 steps to read, and was left out; \
                 3 time(s) a term's definitions were not opened one at a time, or not to the end, since that had taken its 550,000 steps; \
                 4 time(s) a term was not computed to its normal form, since that had taken its 1,000,000 steps; \
                 5 time(s) putting the constructors that the equations give into the terms was broken off, since that had taken its 250,000 steps; \
                 6 time(s) a term so written was not looked at by the kernel, and so not computed, since that had taken its 1,000,000 steps; \
                 7 time(s) a side of the goal or of an equation was not computed to its normal form, since computing the sides had taken its 500,000 steps; \
                 8 time(s) the use of the laws of constructors was broken off, since that had taken its 250,000 steps. {told}. \
                 `cc` concluded nothing from `(a pretype) ≡ (a pretype)`: the proof of it that was read off is not well typed. \
                 At 2 more constructor(s) or data type(s) it concluded nothing, or not of every field{HOW}"
                 It did not look at every field: to see which of them are records took more than 7 steps of computing. \
                 The fields of the hypotheses that are records were looked through for equations. \
                ")".repeat(19),
                ")".repeat(n)
                "`cc` concluded nothing from {from}: the declaration of `Glued` has a path constructor, for which the function by cases that would prove it has no case"
                "`cc` met a bound of its own before the equations had joined `(a pretype)` to `(a pretype)`{APART}. Not all was computed: \
                "`k ≡ l` (since a constructor is injective and `sized n v k ≡ sized n w l` holds)"
                "a",
                "a-constructor",
                "a-dependent-field",
                "a-long-chain",
                "a-pair",
                "a-pair",
                "a-parameter",
                "a-part-that-only-computes",
                "a-projection-computes-past-the-long-form",
                "a-record",
                "a-record-value-of-another-terms-projections-is-one-like-any",
                "a-step-of-its-own",
                "a-type-too",
                "abbrev double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev idle : ℕ → ℕ → ℕ\nidle zero m = zero\nidle (suc n) m = idle n m\n\nabbrev Ty : ℕ → Type 0\nTy m = elim (idle ({}suc zero{}) m) [ zero ↦ ℕ × ℕ | suc _ ↦ ℕ ]\n\nt : (a b : ℕ) (g : ℕ → ℕ) (h : ℕ{}) → a ≡ b\nt a b g h = cc",
                "after-an-opening",
                "among-arguments",
                "an-entry-waits",
                "an-entry-waits-in-vain" => {
                "an-equation-leaves-a-lambda-at-a-head",
                "an-equation-leaves-a-pair-under-a-projection",
                "and-on",
                "and-the-other-orders-are-still-tried",
                "another-record",
                "arrow",
                "b",
                "backward",
                "bare",
                "bare-the-other-way-round",
                "both-fields",
                "both-places",
                "by-computation",
                "by-two-steps",
                "cc-proof-wants-several-instances-of-an-entry",
                "chain",
                "computed-first",
                "data W : ℕ → Type 0 where\n  wn : W zero\n\n{}t : (x y a b k : ℕ) (v u : W k) {}→ x ≡ y\nt x y a b k v u {}= cc",
                "deep",
                "double (".repeat(19),
                "each-attempt-decides-for-itself",
                "entry-unusable",
                "glued-are-not-apart",
                "glued-is-not-injective",
                "grows" | "runs-on" => {
                "h ({}) ≡ k ({})",
                "hidden-name",
                "in-a-pair",
                "in-another-equation",
                "in-the-goal",
                "in-two-arguments",
                "many",
                "moves",
                "nested",
                "no-function-is-injective",
                "one-by-another",
                "one-constructor",
                "one-equation-taken-both-ways",
                "one-half",
                "one-of-it",
                "one-order",
                "one-order-of-the-binders",
                "other-field",
                "other-order",
                "other-variable",
                "pick ({t}) (long ({}zero{}))",
                "solved-under-a-binder",
                "suc (".repeat(n),
                "tail-of-a-vector",
                "the-heads-later-rounds-keep-their-turns",
                "the-hypotheses",
                "the-long-form-does-not-come-to-stand-as-a-function",
                "the-old-form-holds-the-index",
                "the-other",
                "the-other-half",
                "the-other-order",
                "the-other-order",
                "the-other-way-round",
                "the-same-listed",
                "the-second-place",
                "the-type-written",
                "the-types-bear-the-larger",
                "through-a-normal-form",
                "through-another",
                "through-the-long-form",
                "twice",
                "twice",
                "two-at-two-places",
                "two-binders",
                "two-of-it",
                "two-of-one-kind",
                "under-a-constructor",
                "under-a-function",
                "under-a-path-application",
                "under-a-projection",
                "v",
                "w",
                "which-is-found-without-the-other",
                "whichever-is-bound-last",
                "with-arguments",
                "with-both",
                "with-it",
                "with-it-bound-first",
                "with-no-other-way-at-all",
                "with-one",
                "without-the-idle-one",
                "written-long",
                "written-short",
                "{name}: {said}"
                "{name}: {said}"
                "{name}: {}",
                "{n}: {said}"
                (0..24).map(|n| format!(" × Ty ({}a{})", "g (".repeat(n), ")".repeat(n))).collect::<String>(),
                (status, kind),
                (status, kind),
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
                (Status::Rejected, Some(EK::RewriteNeedsPath)),
                + "\nthese don't unfold here, and an `unfolding` line may name them: `Hid`",
                .any(|n| n.contains("took no step by `w`")),
                .collect(),
                .iter()
                .map(|((bound, most), times)| MetSoOften {
                ] }),
                _ => "tried again without each of the proof's equations in turn",
                above_type_0: None,
                and_more_sealed: false,
                bound: Some(CutAt::Steps { most: 7 }),
                d.steps.elaboration
                d.steps.elaboration < most,
                it
                it["added"] = json!([{ "form": "sealed-here", "definitions": [admitted("Hid")] }]);
                json!({ "entry": CONGR, "instances": [
                json!({ "not_concluded_in_all": 1, "not_concluded": [{ "form": "field-depends-on-an-earlier-one", "from": sides("sized n v k", "sized n w l"), "field": sides("v", "w") }] }),
                json!({ "not_concluded_in_all": 1, "not_concluded": [{ "form": "proof-takes-an-open-entry", "from": sides("suc a", "suc b") }] }),
                let mut it = apart("a", "b", vec![], json!({ "fields": { "bound": null, "above_type_0": null, "sealed": [admitted("Hid")], "and_more_sealed": false } }));
                name => admitted(c, &[name]),
                sealed: Vec::new(),
                seven(&|i| format!("(p{i} : s{i} k v a ≡ s{i} k u b) ")),
                seven(&|i| format!("data S{i} : Type 0 where\n  s{i} : (n : ℕ) → W n → ℕ → S{i}\n\n")),
                seven(&|i| format!("p{i} ")),
                tower("h", i - 1, "c")
                tower("k", i - 1, "d"),
                vec![hypothesis("h"), hypothesis("k"), not_copied("pickL {A = ℕ} (n + 0) 0 0", "pickL {A = ℕ} n 0 0")],
                vec![hypothesis("h"), json!({ "form": "by-a-law", "sides": sides("k", "l"), "law": { "form": "injective" }, "from": sides("sized n v k", "sized n w l") })],
                }
                }
                })
            !told("injective").contains("took no step"),
            "+-zero",
            ". At 1 more constructor(s) or data type(s) it concluded nothing, or not of every field. ",
            ". It did not look at every field: to see which of them are records took more than 1000000 steps of computing. ",
            "2 equation(s) were taken: `(a hypothesis)`, `(a pretype) ≡ (a pretype)` (since two constructors are apart and `(a pretype) ≡ (a pretype)` holds)",
            "`: the proof of it that was read off is not well typed. ",
            "`cc` proves a path `a ≡ b` whose two ends have one type, and the goal `𝔽 → ℕ` is not one".into(),
            "`cc`: the entry `+-zero` is no equation: its type `(n : ℕ) → n + 0 ≡ n` is no path `a ≡ b` whose two ends have one type. `cc` does not fill in a lemma's explicit arguments: write them".into(),
            "abbrev F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc _) = ℕ\n\nt : (s : (g : ℕ → ℕ) → F (g zero)) (f : ℕ → ℕ) (x y : ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ n. suc n) (λ n. suc zero) → f (s (λ n. suc n)) ≡ suc x → f (s (λ n. suc zero)) ≡ suc y → x ≡ y\nt s f x y p h k = cc".to_string(),
            "an-entry-waits-in-vain",
            "beside-a-huge-term",
            "both-halves",
            "cc p",
            "cc zr",
            "cc zr",
            "cc …",
            "cc",
            "cc",
            "cc",
            "cc",
            "cc",
            "cc",
            "cc",
            "cc",
            "cc",
            "cc",
            "cc",
            "data B : Type 0 where\n  box : ℕ → B\n\nt : (a… b c : ℕ) → box a… ≡ box b → b ≡ c\nt a… b c h = cc".into(),
            "data G : Type 0 where\n  g0 : ℕ → G\n  g1 : ℕ → G\n  glue : (n : ℕ) (i : 𝕀) → G [ i = 0 ↦ g0 n | i = 1 ↦ g1 n ]\n\nt : (a b : ℕ) → g0 a ≡ g0 b → a ≡ b\nt a b h = cc".into(),
            "data V (n : ℕ) : Type 0 where\n  v : ℕ → V n\n
            "data W : ℕ → Type 0 where\n  wn : W zero\n\ndata S : Type 0 where\n  sized : (n : ℕ) → W n → ℕ → S\n\nt : (n k l : ℕ) (v w : W n) → sized n v k ≡ sized n w l → v ≡ w\nt n k l v w h = cc".into(),
            "fields": { "bound": null, "above_type_0": null, "sealed": [], "and_more_sealed": false }, "not_concluded": [], "not_concluded_in_all": 0,
            "Hid : Type 0\nHid = ℕ × ℕ\n\nt : (a b : ℕ) (h : Hid) → a ≡ b\nt a b h = cc".into(),
            "left": left, "right": right, "bounds_met": [], "literals": null, "taken_in_all": taken.len(), "taken": taken, "more_instances_fitted": [], "instances_at_most": 16,
            "not-that-pair",
            "not-the-same-function",
            "of-another-record-type",
            "t : (a b : ℕ) (k : ℕ × (a ≡ zero)) → a ≡ b\nt a b k = cc".into(),
            "t : (a b : ℕ) → a ≡ b\nt a b = cc".into(),
            "t : (a b c : ℕ) → a ≡ c → c ≡ c → a ≡ b\nt a b c p q = cc p".into(),
            "t : (k : ℕ) → k + zero ≡ k\nt k = cc +-zero".into(),
            "t : ℕ\nt = cc".into(),
            "t : ℕ\nt = let f : (φ : 𝔽) → ℕ = cc in zero".into(),
            "the-same-after-one-form-was-read",
            "There is no equation: no list, and no hypothesis that the text can name is a path with its ends determined",
            "wants-a-form-that-the-first-attempt-did-not",
            "{:?}",
            "{dependent}"
            "{notes:?}"
            "{n}: {said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{steps} steps: the field was not read off ahead"
            "{}",
            "{}",
            "{}",
            "{}",
            "{}",
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &["a-hypothesis", "in-a-pair", "in-a-record", "bound-by-a-let"],
            &["control", "together", "together-too", "a-constructor"],
            &["pair", "declared", "boxed", "through", "absurd", "first"],
            &c,
            &json!("bound-met"),
            &json!("cc-met-a-bound-before-the-sides-were-joined"),
            &json!([{ "bound": { "form": "steps-of-laws" }, "most": 250_000, "times": 1 }]),
            &matter["class"],
            &matter["code"],
            &what["bounds_met"],
            ("/fields/bound", json!({ "form": "steps", "most": 1_000_000 })),
            ("/not_concluded/0/form", json!("proof-is-not-well-typed")),
            ("/not_concluded_in_all", json!(7)),
            ("glued-are-not-apart", "`g0 a ≡ g1 a`"),
            ("glued-is-not-injective", "`g0 a ≡ g0 b`"),
            ("handed-on", false),
            ("inner", "do not join `x` to `Q`"),
            ("named", false),
            ("no-clash", "the goal: `cc`: the equations do not join"),
            ("searched", true),
            ("unnamed", true),
            (d.status, &kinds[..]),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (Status::Rejected, &[EK::NoProofFound][..])
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            (Status::Rejected, Some(EK::RewriteNeedsPath)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            )
            )
            )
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
            // (the `n` of this refusal is the λ's)
            // (the refusal says what was tried)
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            admitted(c, &["it"]);
            apart(
            apart(
            apart("a + 0", "b", vec![instance("zr {n = a}")], json!({})),
            apart("a", "b", vec![], json!({ "fields": { "bound": { "form": "records", "most": 128, "deep": 64, "first_not_entered": too_deep }, "above_type_0": null, "sealed": [], "and_more_sealed": false } })),
            apart("a", "b", vec![], json!({})),
            apart("a", "b", vec![hypothesis("h")], json!({ "not_concluded_in_all": 1 })),
            apart("a", "b", vec![hypothesis("h")], json!({ "not_concluded_in_all": 1, "not_concluded": [{ "form": "path-constructor", "from": sides("g0 a", "g0 b"), "data_type": "G" }] })),
            apart("a", "b", vec![hypothesis("h")], json!({ "taken_in_all": 2 })),
            apart("a", "b", vec![json!({ "form": "entry", "entry": "p" }), hypothesis("q")], json!({})),
            apart("a", "b", vec![json!({ "form": "field", "field": "k.1" })], json!({})),
            apart("b", "c", vec![hypothesis("h"), json!({ "form": "by-a-law", "sides": sides("a…", "b"), "law": { "form": "injective" }, "from": sides("box a…", "box b") })], json!({})),
            apart(&nest("0"), "b", sixteen.iter().map(|of| instance(of)).collect(), json!({ "more_instances_fitted": ["zr"] })),
            assert!(
            assert!(d.steps.elaboration < 200_000, "{}: {:?}", d.name, d.steps);
            assert!(said(name).contains(&wanted), "{}", said(name));
            assert!(said.contains(tried), "{name}: {said}");
            assert!(said.contains(words), "{said}");
            assert!(steps < 300_000, "{steps} steps");
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(said.contains("is not one"), name == "no-clash", "{said}");
            assert_eq!(status, Status::Rejected, "{name}");
            assert_eq!(times, usize::from(told), "{name}: {said}");
            at.found(finding).message.finding(),
            bound.is_some() && bound < said.find("equation(s) were taken"),
            bounds_met: (every_bound.iter().zip(1..))
            by(
            by("cc-entry-is-no-equation", "entry-unusable", json!({ "entry": "+-zero", "its_type": "(n : ℕ) → n + 0 ≡ n", "a_function": true })),
            by("cc-goal-is-no-equation", "nothing-found", json!({ "goal": "ℕ", "from_the_unit": { "kind": "NoProofFound", "matter": "…" } })),
            by("cc-goal-is-no-equation", "nothing-found", json!({ "goal": "𝔽 → ℕ", "from_the_unit": null })),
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
            CONGR,
            dependent.contains(
            each(&|i| format!("h{i} ")),
            each(&|i| format!("slow (f {i} s) ≡ g {i} s → ")),
            fields: NotLookedInto {
            format!(
            format!(
            format!(
            format!(
            format!(
            format!("`cc` proves a path `a ≡ b` whose two ends have one type, and the goal `ℕ` is not one. It would follow if the equations made two constructors equal. To use a hypothesis `h : a ≢ b`, write `h cc` at `⊥`, `λ e. h cc` at a function into `⊥`, or else `absurd (h cc)`. `cc` looked for a path from `Unit` to the goal: {}", joins("Unit {0}", "ℕ", NONE)),
            format!("`cc`: the proof wants 2 instances of the entry `{CONGR}`: `{CONGR} : pickL {{A = ℕ}} (n + 0) 0 0 ≡ pickL {{A = ℕ}} n 0 0`, `{CONGR} : pickL {{A = ℕ}} (n + 0) 1 1 ≡ pickL {{A = ℕ}} n 1 1`. An argument of the entry is a term whose type waits for what the entry leaves open, so the entry cannot be copied, and `cc` can use it at one place only"),
            format!("data B : Type 0 where\n  box : ℕ → B\n\nt : (g : ℕ → ℕ) (a b : ℕ) → box ({}a{}) ≡ box b → a ≡ b\nt g a b h = cc", "g (".repeat(30), ")".repeat(30)),
            format!("data W : ℕ → Type 0 where\n  wn : W zero\n\ndata S : Type 0 where\n  sized : (n : ℕ) → W n → S\n\nt : (n a b : ℕ) (g : W n → W n) (v w : W n) → sized n ({}v{}) ≡ sized n w → a ≡ b\nt n a b g v w h = cc", "g (".repeat(30), ")".repeat(30)),
            format!("g (a{i} + {zero}) ({inner})")
            format!("t : (a b : ℕ) (r : {}ℕ × ℕ{}) → a ≡ b\nt a b r = cc", "ℕ × (".repeat(66), ")".repeat(66)),
            format!("{PICK}t : (g : ℕ → ℕ → ℕ) (n : ℕ) → g (pickL (n + zero) 0 0) (pickL (n + zero) 1 1) ≡ g (pickL n 0 0) (pickL n 1 1)\nt g n = cc ({CONGR})"),
            format!("{PICK}t : (n a b : ℕ) → pickL (n + zero) 0 0 ≡ suc a → pickL n 0 0 ≡ suc b → a ≡ b\nt n a b h k = cc ({CONGR})"),
            format!("{ZR}t : (a b : ℕ) → a + zero ≡ b\nt a b = cc zr"),
            format!("{ZR}t : (g : ℕ → ℕ → ℕ) ({names} b : ℕ) → {} ≡ b\nt g {names} b = cc zr", nest("zero")),
            instances_at_most: 16,
            joins("a + 0", "b", "; 1 equation(s) were taken: `zr {n = a}`"),
            joins("a", "b", "; 1 equation(s) were taken: `h`. `cc` concluded nothing from `g0 a ≡ g0 b`: the declaration of `G` has a path constructor, for which the function by cases that would prove it has no case (the constructors of a type that has a path constructor need be neither injective nor apart)"),
            joins("a", "b", "; 1 equation(s) were taken: `h`. At 1 constructor(s) or data type(s) it concluded nothing, or not of every field"),
            joins("a", "b", "; 1 equation(s) were taken: `k.1`"),
            joins("a", "b", "; 2 equation(s) were taken: `h`, and 1 more"),
            joins("a", "b", "; 2 equation(s) were taken: `p`, `q`"),
            joins("a", "b", &format!("; 3 equation(s) were taken: `h`, `k`, `{CONGR} : pickL {{A = ℕ}} (n + 0) 0 0 ≡ pickL {{A = ℕ}} n 0 0`. `cc` concluded nothing from `suc a ≡ suc b`: the proof of it takes an entry of the list that leaves an argument open and cannot be copied, and such an entry is settled only once the goal's sides are joined. Write the entry's implicit arguments")),
            joins("a", "b", &format!("{NONE}. The fields of the hypotheses that are records were looked through for equations. It could not look into what is stated by `Hid`, which does not unfold here"))
            joins("a", "b", &format!("{NONE}. The fields of the hypotheses that are records were looked through for equations. It did not look at every field: it enters at most 128 records that have a field, at most 64 deep, and counts those with labels and no name apart. The first that it did not enter is `{too_deep}`")),
            joins("a", "b", NONE),
            joins("b", "c", "; 2 equation(s) were taken: `h`, `a… ≡ b` (since a constructor is injective and `box a… ≡ box b` holds)"),
            joins("v", "w", "; 2 equation(s) were taken: `h`, `k ≡ l` (since a constructor is injective and `sized n v k ≡ sized n w l` holds). `cc` did not conclude `v ≡ w` from `sized n v k ≡ sized n w l`: the type of that field depends on an earlier field, and `cc` concludes only about the others"),
            joins(&nest("0"), "b", &format!("; 16 equation(s) were taken: `{}`. More than 16 instances of `zr` fitted, and the first 16 were taken", sixteen.join("`, `"))),
            left: term(),
            let (status, _, said) = verdict(c, name);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, name);
            let (status, kind, said) = verdict(c, name);
            let d = c.decls.iter().find(|d| d.name == name).expect("a report");
            let d = c.decls.iter().find(|d| d.name == name);
            let said = d.expect("declared").errors[0].message.finding();
            let steps = c.decls.last().expect("a report").steps.elaboration;
            let times = said.matches("`n` is not in scope here").count();
            let tried = match name {
            let wanted = format!(
            literals: None,
            match &*d.name {
            more_instances_fitted: Vec::new(),
            not_concluded: vec![NotConcluded::ProofIsNotWellTyped { from: two() }],
            not_concluded_in_all: 3,
            notes(c, "with-both")
            notes(c, "with-both")
            notes.iter().any(|m| m.contains("`cc` took no step by `q`")),
            right: term(),
            said.contains("10 time(s) after two such types, another took more than 10,000 steps to read, and was left out"),
            said.contains("`cc` concluded nothing from `suc a ≡ suc b`: the proof of it takes an entry of the list that leaves an argument open and cannot be copied"),
            said.contains("and stopped after the 1,000,000 steps that it has for that"),
            said.contains("does not fill in a lemma's explicit arguments"),
            said.contains("is no equation") && !said.contains("explicit arguments"),
            said.contains("none of those is an instance of a side of this entry"),
            Some(1),
            steps < 250_000,
            taken,
            taken_in_all: taken.len(),
            told("apart")
            told("apart").ends_with("It went by 1 step(s): 0 ≡ a, where 0 ≡ a holds since two constructors are apart and `Q ≡ P a` holds by 2 step(s): ← h, k"),
            told("injective")
            told("injective")
            told("injective").ends_with("It went by 1 step(s): a ≡ b, where a ≡ b holds since a constructor is injective and `P a ≡ P b` holds by 2 step(s): ← h, k"),
            told("one-is-idle")
            told("one-is-idle").contains("`cc` took no step by `idle`."),
            told("two-deep")
            told("two-deep").ends_with("It went by 1 step(s): a ≡ b, where a ≡ b holds since a constructor is injective and `suc a ≡ suc b` holds by 1 step(s): suc a ≡ suc b; suc a ≡ suc b holds since a constructor is injective and `P (suc a) ≡ P (suc b)` holds by 1 step(s): h"),
            true,
            vec![],
            vec![Taken::Hypothesis { name: None }, by_apart],
            what["taken"].as_array().map(Vec::len),
            what["taken_in_all"].as_u64() > Some(24)
            what[field] = value.clone();
            {
            }
            },
            },
            };
         it : (s : In) (v : View) (f g : ℕ → In → ℕ) → {}view s ≡ v → (r : ℕ) → r ≡ s.b → r ≡ v.y\nit s v f g {}e r p = cc\n",
         suc (g a (v (s a))) ≡ suc x → suc (g b (v (s b))) ≡ suc y → P x ≡ P y → f x ≡ suc u → f y ≡ suc w → u ≡ w\nt Y s v g f a b x y u w e1 e2 h k q m n = cc\n"
        "  let q = two e in unfold same in cc\n",
        "(f : ℕ → ℕ → ℕ) (a b x y r s : ℕ) → r ≡ among {} {} → s ≡ among {} {} → x ≡ a → y ≡ b → r + s ≡ both a b",
        "`cc` met a bound of its own before the equations had joined `a` to `b`{APART}. Not all was computed: 1 time(s) the use of the laws of constructors was broken off, since that had taken its 250,000 steps. "
        "abbrev idle : ℕ → ℕ → ℕ\nidle zero k = k\nidle (suc n) k = idle n k\n
        "abbrev T : ℕ → Type 0
        "both : (a b : ℕ) → a ≡ b → a ≡ b → (a ≡ b) × (a ≡ b)
        "record In : Type 0 where\n  a : ℕ\n  b : ℕ\n\nrecord View : Type 0 where\n  x : ℕ\n  y : ℕ\n\nabbrev view : In → View\nview i = record {{ x = i.a; y = i.b }}\n\nabbrev idle : ℕ → ℕ → ℕ\nidle zero k = k\nidle (suc n) k = idle n k\n\nabbrev slow : ℕ → ℕ\nslow k = idle 2000 k\n\n\
        "record Rx : Type 0 where\n  x : ℕ\n\nrecord Sx : Type 0 where\n  r : Rx\n
        "within : (a b : ℕ) → {} ≡ {} → a ≡ b\nwithin a b h = cc\n\nbeyond : (a b : ℕ) → {} ≡ {} → a ≡ b\nbeyond a b h = cc\n\n-- (all the numerals come into one class, one after another)\ntwo-numerals : (a b : ℕ) → {} ≡ {} → a ≡ b\ntwo-numerals a b h = cc\n",
        "{BASE}t : (a b : ℕ) → {} ≡ {} → a ≡ b\nt a b h = cc\n",
        "{ENUMS}axiom G : Type 0\n
        "{ENUMS}t : (Y : ℕ → Type 0) (s : ℕ → ℕ) (v : (k : ℕ) → Y k) (g : (n : ℕ) → Y (s n) → ℕ) (f : ℕ → ℕ) (a b x y u w : ℕ) → s a ≡ s b → a ≡ b → \
        "{ENUMS}{}",
        "{ENUMS}{}",
        "{ENUMS}{}",
        "{ENUMS}{}",
        "{ENUMS}{}",
        "{ENUMS}{}",
        "{ENUMS}{}\nthe-fields-and-the-laws : (f : ℕ → ℕ) (c : Known) → f ({}) ≡ f ({})\nthe-fields-and-the-laws f c = cc\n\na-hypothesis : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f ({}) ≡ f ({})\na-hypothesis f a b h = cc\n",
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
        (1..17).fold(format!("g (a0 + {zero}) b"), |inner, i| {
        (from..from + 6).fold(x.to_string(), |t, n| {
        (On::ALaterType, 10_000),
        (On::ConstructorsPutIn, 250_000),
        (On::FormsInBetween, 550_000),
        (On::KernelsLook, 1_000_000),
        (On::NormalForms, 1_000_000),
        (On::OneForm, 50_000),
        (On::Sides, 500_000),
        (On::StepsOfLaws, 250_000),
        )
        )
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
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<Vec<_>>()
        .iter()
        .join(" ");
        .map(|(text, (_, at, matter, _))| (text.as_str(), *at, matter.clone()))
        .map(|(text, ..)| format!("{BASE}{text}\n"))
        .map(|i| format!("a{i}"))
        .map(|i| {
        .map(|k| format!("  let p{k} = both a b p{0}.0 p{0}.1 in\n", k - 1))
        .zip(advised.chain(std::iter::repeat(Some(missing))))
        // (a field whose type depends on an earlier one is advised on first)
        // (a listed entry by which no step goes is told)
        // (before: 605,000 and 1,715,000)
        // (it stands before the list of the equations, which may be long: a long message is cut short where it is shown)
        // (one that is too long to show whole is only counted)
        // (the asker's own shape: three deep, in a record that takes a parameter)
        // (the last: the field is a λ, of which the kernel infers no type)
        // (what was concluded is listed among the equations)
        // (where no equation can be done without, the refusal is the first attempt's)
        // a hypothesis whose type does not unfold
        // no equation; an entry and a hypothesis; a field; an instance; more instances than are taken
        // pairs that lie deeper than the look through the fields goes
        // what the laws of constructors gave, and what they did not
        ] {
        ] {
        ] {
        ] {
        ] {
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(
        admitted(&c, &["ill-typed"]);
        admitted(c, &["a-case-that-is-a-function"]);
        admitted(c, &["a-goal-between-types", "beside-a-dependent-field"]);
        admitted(c, &["a-long-form", "in-a-type", "in-a-function-type"]);
        admitted(c, &["alone", "beside-a-list"]);
        admitted(c, &["an-idle-hypothesis"]);
        admitted(c, &["as-generated"]);
        admitted(c, &["beside-an-absurdity"]);
        admitted(c, &["computes", "no-step", "unfolded"]);
        admitted(c, &["empty", "listed", "any", "goes-on", "over-a-line"]);
        admitted(c, &["every-field", "again", "then-apart"]);
        admitted(c, &["head-of-a-vector", "first-is-no-successor"]);
        admitted(c, &["heads", "tails", "no-list", "listed", "computed"]);
        admitted(c, &["idle"]);
        admitted(c, &["in-a-mutual-block", "leaf-is-no-node"]);
        admitted(c, &["in-a-record"]);
        admitted(c, &["in_a_match", "it"]);
        admitted(c, &["inj", "inj-var", "apart", "apart-var"]);
        admitted(c, &["injective", "apart", "one-is-idle"]);
        admitted(c, &["it"]);
        admitted(c, &["long-types", "the-last-side"]);
        admitted(c, &["right"]);
        admitted(c, &["the-fields-and-the-laws", "a-hypothesis"])
        admitted(c, &["the-goals-sides", "a-side-of-a-fields-equation"]);
        admitted(c, &["the-other-type-first", "the-other-type-last"]);
        admitted(c, &["two", "beside", "a-path", "read-twice"]);
        admitted(c, &["two", "three", "a-part", "by-two", "named", "beneath"]);
        admitted(c, &["under-a-binder", "in-a-type-former", "carried"]);
        admitted(c, &["variable", "boxed", "nested", "both"]);
        admitted(c, &["waits"]);
        admitted(c, &["what-does-not-bear-on-the-goal"]);
        admitted(c, &["within", "two-numerals"]);
        admitted(c, &["within-the-small-shares", "no-more-than-it-takes"]);
        admitted(c, &names);
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(d.steps.elaboration < 200_000, "{}", d.steps.elaboration);
        assert!(d.steps.elaboration < 21_500, "{:?}", d.steps);
        assert!(dependent.contains(wanted), "{dependent}");
        assert!(notes(c, "twice").is_empty(), "{:?}", notes(c, "twice"));
        assert!(said.contains("can use it at one place only"), "{said}");
        assert!(said.contains("do not join"), "{said}");
        assert!(said.contains("is not well typed"), "{said}");
        assert!(said.contains("there is no equation"), "{said}");
        assert!(said.contains(clause), "{said}");
        assert!(said.starts_with("`cc` met a bound of its own"), "{said}");
        assert!(steps < 300_000, "{steps} steps");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((status, kind), (Status::HasHoles, None), "{said}");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(kind, Some(EK::NoProofFound), "{said}");
        assert_eq!(kind, Some(EK::NoProofFound), "{said}");
        assert_eq!(kind, Some(EK::RewriteUndetermined), "{said}");
        assert_eq!(last, wanted, "{text}");
        assert_eq!(matter["code"], "cc-equations-do-not-join-the-sides", "{said}");
        assert_eq!(matter["found"]["what"].pointer(form.0), Some(&form.1), "{said}");
        assert_eq!(status, Status::Admitted, "{n}: {said}");
        assert_eq!(verdict(c, "wrong").0, Status::Rejected);
        at("x", "a"),
        at("x", "s"),
        at("y", "b"),
        at("y", "r"),
        BoundOnComputing as On, Finding, LawOfConstructors, MetSoOften, NotConcluded, ShownSides,
        Box::new(SidesApart {
        by(code, "nothing-found", json!({ "what": what }))
        d.status,
        deep("a"),
        deep("a"),
        deep("b")
        deep("b")
        deep(1000, "a"),
        deep(1000, "b"),
        deep(24, "zero"),
        deep(25, "zero"),
        deep(30, "a"),
        deep(30, "b"),
        each(&|i| format!("h{i} ")),
        each(&|i| format!("slow (f {i} s) ≡ g {i} s → ")),
        each(&|n| format!("(x{n} y{n} : ℕ) → ")),
        each(&|n| format!("P x{n} ≡ P y{n} → ")),
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
        for (field, value) in more.as_object().expect("fields") {
        for (name, from) in [
        for (name, most) in [("long-types", 300_000), ("the-last-side", 900_000)] {
        for (name, told) in [
        for (name, words) in [
        for d in &c.decls {
        for d in c.decls.iter().filter(|d| names.contains(&&*d.name)) {
        for n in ["no-path", "over-a-line"] {
        for name in [
        for name in [
        format!("(p{i} : Tag (big ({at}))) (e{i} : tag ≡ p{i})")
        format!("(state {x} ({parts}{k}{})).0", ")".repeat(40))
        format!("(x{i} : ℕ) (e{i} : k (first (spread x{i}) (burn x{i})) ≡ zero)")
        format!("`cc`: the equations do not join `{left}` to `{right}`{APART}{then}{HOW}")
        format!("{}{x}{}", format!("{f} (").repeat(times), ")".repeat(times))
        from: two(),
        law: LawOfConstructors::Apart,
        left: term(),
        let (_, _, said) = verdict(c, "a-number");
        let (_, _, said) = verdict(c, "refused");
        let (_, kind, said) = verdict(c, "second");
        let (_, kind, said) = verdict(c, "short");
        let (_, kind, said) = verdict(c, "unforced");
        let (status, _, said) = verdict(c, n);
        let (status, kind, said) = verdict(c, "a-lemma");
        let (status, kind, said) = verdict(c, "a-long-chain");
        let (status, kind, said) = verdict(c, "abstract-stays");
        let (status, kind, said) = verdict(c, "and-not-the-smaller");
        let (status, kind, said) = verdict(c, "apart");
        let (status, kind, said) = verdict(c, "at-the-other-type");
        let (status, kind, said) = verdict(c, "doubling");
        let (status, kind, said) = verdict(c, "hidden");
        let (status, kind, said) = verdict(c, "no-constructor");
        let (status, kind, said) = verdict(c, "no-place");
        let (status, kind, said) = verdict(c, "open-goal");
        let (status, kind, said) = verdict(c, "t");
        let (status, kind, said) = verdict(c, "two-of-one-that-cannot-be-copied");
        let (status, kind, said) = verdict(c, n);
        let advice = e.message.advice().map(crate::message::antt_syntax::parts);
        let at = nested("suc", i, "zero");
        let bound = said.find("Not all was computed: 1 time(s) the use of the laws of constructors was broken off, since that had taken its 250,000 steps. ");
        let c = &check_file(src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        let code = "cc-equations-do-not-join-the-sides";
        let d = (c.decls.iter().find(|d| d.name == "to-no-avail")).expect("a report");
        let d = c.decls.iter().find(|d| d.name == "many").unwrap();
        let d = c.decls.last().expect("declared");
        let dependent = said("a-dependent-field");
        let e = first_error(&text).expect("refused");
        let e = first_error(text).expect("refused");
        let finding = Finding::MetABoundBeforeTheSidesWereJoined { what: what(taken) };
        let kinds: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
        let last = advice.as_deref().and_then(|it| it.rsplit("; else ").next());
        let matter = super::matter_decl::in_the_report(&e, &text);
        let mut what = json!({
        let names = ["plain", "matching", "lifted", "open_blank"];
        let notes = notes(c, "idle");
        let parts: String = (0..40).map(|i| format!("f (slow (f {i} {k})) (")).collect();
        let said = e.message.finding();
        let said = verdict(c, "an-entry-still-open").2;
        let said = verdict(c, "beyond").2;
        let said = |n: &str| verdict(c, n).2;
        let src = format!(
        let steps = c.decls.last().expect("a report").steps.elaboration;
        let steps = c.decls.last().expect("a report").steps.elaboration;
        let text = format!("{BASE}{text}\n");
        let told = |n: &str| notes(c, n).join("\n");
        let wanted = "`cc` did not conclude `v ≡ w` from `sized n v k ≡ sized n w l`: the type of that field depends on an earlier field";
        names.join(" "),
        nested("(λ (u : Tree). node u u)", 12, "leaf x"),
        nested("double", 14, "suc zero"),
        nested("double", 15, "suc n"),
        picks("a", 0),
        picks("b", 6),
        picks("c.args.w", 6),
        picks("c.given.0", 0),
        r#"abbrev injective : (x : E) (a b : ℕ) → x ≡ P a → x ≡ P b → a ≡ b
        r#"data Tag (n : ℕ) : Type 0 where
        r#"data V (n : ℕ) : Type 0 where
        r#"data Vec (A : Type 0) : ℕ → Type 0 where
        r#"data Void : Type 0 where
        r#"inj : (a b : ℕ) → P a ≡ P b → a ≡ b
        r#"record Args : Type 0 where
        r#"record Args : Type 0 where
        refused(
        refused(
        refused(c, &["an-entry-still-open"]);
        refused(c, &["another"]);
        refused(c, &["another-number"]);
        refused(c, &["apart"]);
        refused(c, &["beyond"]);
        refused(c, &["through-a-pack"]);
        right: term(),
        sides: two(),
        SidesApart, Taken,
        steps.join(" → "),
        tower("h", levels, "c"),
        tower("k", levels, "d"),
        tower("let q = two p24.0 in cc"),
        tower("let q = two p24.0 in pick (f a ≡ f c) (cc) refl"),
        with(&src, |c| {
        |f: &str, n: usize, x: &str| format!("{}{x}{}", format!("{f} (").repeat(n), ")".repeat(n));
        }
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
        });
        });
    (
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
    // (`more`: the fields that are not as in a call that left nothing out)
    // (seventeen places that `zr` fits)
    // A bound is met: another code, and another class. (Each layer of `suc` is an equation; those that have proofs are too long to name.)
    // Clauses of longer refusals: a law's proof that is ill typed; more that was not concluded than is told; the look through the fields meets its bound on steps.
    // values made by hand
    // what each advises, which `hold_words` leaves out
    ] {
    ] {
    ];
    ];
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    assert!(said.ends_with(&format!(" more{HOW}")), "{said}");
    assert!(said.starts_with(&begins), "{said}");
    assert_eq!(
    const APART: &str = ", by congruence, computation and the laws of constructors";
    const CONGR: &str = "sel-congr (n + zero) n (+-zero n) refl n";
    const HOW: &str = ". `cc` uses each equation as it stands. It looks for what a listed entry leaves open, and for no other instance of a lemma (`rw` and `simp` do). After an equation has been used it computes again only where a part has been joined to a constructor's application, a numeral, a record value or, if it is applied, a λ. Where two applications of constructors have been joined it takes the constructor for injective, or the two for apart";
    const NONE: &str = "; there is no equation: no list, and no hypothesis that the text can name is a path with its ends determined";
    const PICK: &str = "abbrev pickL {ℓ} : {A : Type ℓ} → ℕ → A → A → A\npickL zero x y = x\npickL (suc _) x y = y\n\nabbrev Sel : ℕ → Type 0\nSel zero = ℕ\nSel (suc _) = ℕ\n\nabbrev sel-congr : (n m : ℕ) {k : ℕ} → n ≡ m → k ≡ k → Sel k → pickL n k k ≡ pickL m k k\nsel-congr n m {k} p q s = λ i. pickL (p i) k k\n\n";
    const ZR: &str = "abbrev zr : {n : ℕ} → n + zero ≡ n\nzr {n} = +-zero n\n\n";
    d.notes.iter().map(|(_, m)| m.to_string()).collect()
    for (from, to) in [("s.b.0", "u.y.0"), ("get s.w", "get u.z"), ("s.a", "u.t.1")] {
    for (taken, told) in [
    for (text, form, clause) in [
    for (text, wanted) in texts
    for n in names {
    for n in names {
    given : (v : ℕ × (ℕ × ℕ)) × (before·.start.args.g ≡ Pair v.0 v.1.0)
    hold(&held);
    hold_words(&held, &said);
    leaf : ℕ → Tree
    let (binders, others) = (
    let advised = [None, None, None, Some(several)].into_iter();
    let apart = "R zero Q zero ≡ R zero (P zero) zero";
    let apart = |left: &str, right: &str, taken: Vec<Value>, more: Value| {
    let at = crate::tactic::At(crate::span::Span::default());
    let at = |x: &str, k: &str| {
    let begins = format!(
    let by = |code: &str, class: &str, found: Value| json!({ "code": code, "class": class, "tactic": bare("cc"), "found": found });
    let by_apart = Taken::ByALaw {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let dear = each(40, &|i| {
    let deep = |inner: &str| format!("{}{inner}{}", "suc (".repeat(1000), ")".repeat(1000));
    let deep = |n: usize, inner: &str| format!("{}{inner}{}", "suc (".repeat(n), ")".repeat(n));
    let deep = |x: &str| format!("(g {}{x}{}).r.x", "(f ".repeat(300), ")".repeat(300));
    let e = first_error(&text).expect("refused");
    let each = |f: &dyn Fn(usize) -> String| (0..40).map(f).collect::<String>();
    let each = |f: &dyn Fn(usize) -> String| (0..40).map(f).collect::<String>();
    let each = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(" ");
    let each = |one: &dyn Fn(usize) -> String| (0..200).map(one).collect::<String>();
    let every_bound = [
    let first = d.errors.first();
    let goal = format!(
    let held: Vec<(&str, &str, Value)> = (texts.iter().zip(&rows))
    let hypothesis = |name: &str| json!({ "form": "hypothesis", "name": bare(name) });
    let instance = |of: &str| json!({ "form": "instance", "instance": of });
    let joins = |left: &str, right: &str, then: &str| {
    let lets: String = (1..=24)
    let levels = 20;
    let matter = super::matter_decl::in_the_report(&e, &text);
    let missing = "list the missing equation with its arguments, or rewrite by `rw` or `simp`";
    let names = (0..17)
    let names = each(&|n| format!("x{n} y{n} ")) + &each(&|n| format!("h{n} "));
    let names: Vec<String> = (1..=levels).map(|i| format!("e{i}")).collect();
    let nest = |zero: &str| {
    let nested = |f: &str, times: usize, x: &str| {
    let not_copied = |left: &str, right: &str| json!({ "form": "instance-not-copied", "entry": CONGR, "sides": sides(left, right) });
    let picks = |x: &str, from: usize| {
    let rows: Vec<(String, &str, Value, String)> = vec![
    let said = e.message.finding();
    let said: Vec<&str> = rows.iter().map(|(.., said)| said.as_str()).collect();
    let seven = |each: &dyn Fn(usize) -> String| (0..7).map(each).collect::<String>();
    let several = "list the entry once for each instance, with its implicit arguments written";
    let sides = |left: &str, right: &str| json!({ "left": left, "right": right });
    let sixteen: Vec<String> = (1..17).rev().map(|i| format!("zr {{n = a{i}}}")).collect();
    let src = "
    let src = "\
    let src = "\
    let src = "data B : Type 0 where\n  tt : B\n  ff : B\n
    let src = "mod _ (a b c d : ℕ) (g : ℕ → ℕ) where
    let src = "mod _ (a b x y : ℕ) (h : ℕ → ℕ → ℕ) (u : ℕ × ℕ) (e : (a, b) ≡ u) (p : x ≡ y) where
    let src = "record One : Type 0 where\n
    let src = "record To : Type 0 where
    let src = "t : (f : ℕ → ℕ) (e : (a : ℕ) → f a ≡ a) (y : ℕ) → f y ≡ y\nt f e = cc (e ?)\n";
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
    let src = format!("{BASE}{src}");
    let src = r#"-- 'suc a + b' computes to 'suc (a + b)', in which 'a + b' shows
    let src = r#"-- (the path constructor: without it `l` and `r` are apart, and `cc` proves anything from `l ≡ r`)
    let src = r#"a-lemma : (f : ℕ → ℕ) (a : ℕ) → f (a + zero) ≡ f a
    let src = r#"abbrev both : ℕ → ℕ → ℕ × ℕ
    let src = r#"abbrev double : ℕ → ℕ
    let src = r#"abbrev F : ℕ → ℕ
    let src = r#"abbrev g : ℕ → ℕ
    let src = r#"abbrev id' : ℕ → ℕ
    let src = r#"abbrev inner : ℕ → ℕ → ℕ
    let src = r#"abbrev pick : ℕ → ℕ → ℕ → ℕ
    let src = r#"abbrev T : ℕ → Type 0
    let src = r#"abbrev zero-right : {n : ℕ} → n + zero ≡ n
    let src = r#"alone : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → c ≡ b → f a ≡ f c
    let src = r#"data D1 : Type 0 where
    let src = r#"data Opt (A : Type 0) : Type 0 where
    let src = r#"data Opt (A : Type 0) : Type 0 where
    let src = r#"data Opt {ℓ} (A : Type ℓ) : Type ℓ where
    let src = r#"data P {ℓ} : Type 0 where
    let src = r#"idle : (f : ℕ → ℕ) (a b c d : ℕ) (p : a ≡ b) (q : c ≡ d) → f a ≡ f b
    let src = r#"ign : {n : ℕ} {X : Type 0} → suc n ≡ suc n → X → X
    let src = r#"in-a-pair : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ c → ◌≡◌ {A = ℕ × ℕ} (f a, b) (f c, b)
    let src = r#"mod _ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (a b c d : ℕ) (p : a ≡ b) (q : c ≡ b) (r : c ≡ d) where
    let src = r#"mod _ (K : Type 0) (h : (a : ℕ) → (a ≡ a) ≡ K) where
    let src = r#"mod _ (P : ℕ → Type 0) (φ : (ℕ → ℕ) → ℕ → ℕ) (c : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (φ c n) → ℕ) (a b : ℕ) where
    let src = r#"moves : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (a b c : ℕ) (v : (n : ℕ) → W n) → a ≡ b → c ≡ b → h a (v a) ≡ h c (v c)
    let src = r#"no-path : (a : ℕ) → ℕ
    let src = r#"record Box : Type 0 where
    let src = r#"record Pt : Type 1 where
    let src = r#"record Two : Type 0 where
    let src = r#"record Two : Type 0 where
    let src = r#"three-and-five : (f : ℕ → ℕ) (a : ℕ) → f (f (f a)) ≡ a → f (f (f (f (f a)))) ≡ a → f a ≡ a
    let steps: Vec<String> = (1..=levels)
    let tags = each(12, &|i| {
    let term = || ShownTerm::NotWritten(NotWritten::APretype);
    let text = format!(
    let texts: Vec<String> = (rows.iter())
    let too_deep = format!("(r{0}){0}", ".1".repeat(32));
    let tower =
    let tower = |last: &str| format!("  let p0 : (a ≡ b) × (a ≡ b) = (e, e) in\n{lets}  {last}\n");
    let two = || ShownSides {
    let what = &matter["found"]["what"];
    let what = |taken: Vec<Taken>| {
    more : Tree → Forest → Forest
    node : Forest → Tree
    none : Forest
    use crate::elab::forms::cc::{
    use crate::elab::forms::fields::{CutAt, NotLookedInto};
    use crate::matter::{NotWritten, ShownTerm};
    use serde_json::{Value, json};
    use super::matter_decl::{admitted, bare, first_error, hold, hold_words};
    with(&src, |c| admitted(c, &["last", "first", "field"]));
    with(&src, |c| admitted(c, &["t"]));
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
    with(src, |c| admitted(c, &["found"]));
    with(src, |c| admitted(c, &["it"]));
    with(src, |c| admitted(c, &["left-first", "right-first"]));
    with(src, |c| admitted(c, &["left-to-be-inferred", "written"]));
    with(src, |c| admitted(c, &["little"]));
    with(src, |c| admitted(c, &["once", "twice", "a-part"]));
    with(src, |c| admitted(c, &["t", "not-too-soon"]));
    with(src, |c| admitted(c, &["three-and-five"]));
    with(src, |c| admitted(c, &["to", "from"]));
    with(src, |c| refused(c, &["it"]));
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
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    {
    }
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
  a : ℕ
  a-long-chain : (c1 c2 c3 c4 c5 c6 c7 : ℕ) → s a ≡ s b → a ≡ c1 → c1 ≡ c2 → c2 ≡ c3 → c3 ≡ c4 → c4 ≡ c5 → c5 ≡ c6 → c6 ≡ c7 → c7 ≡ b → g a (v (s a)) ≡ g b (v (s b))
  a-long-chain c1 c2 c3 c4 c5 c6 c7 w p1 p2 p3 p4 p5 p6 p7 p8 = cc
  a-pair : (p : ℕ × ℕ) → F p ≡ G p.0 p.1
  a-pair p = cc ((lemp p.0 p.1))
  a-part : (u : (ℕ × ℕ) × ℕ) → ((a, b), c) ≡ u → g u.0.1 ≡ g b
  a-part u e = cc
  a-path : e ≡ (λ i. e i)
  a-path = cc
  a-projection-computes-past-the-long-form : p ≡ q → q ≡ (x, y) → F (p.0, p.1) ≡ c → p.0 ≡ x
  a-projection-computes-past-the-long-form e1 e2 e3 = cc
  a-record : (b : Box) → F (record { fst = b.fst; snd = b.snd }) ≡ c → F b ≡ c
  a-record b e = cc
  a-record-value-of-another-terms-projections-is-one-like-any : q ≡ record { fst = b.fst } → q.fst ≡ b.fst
  a-record-value-of-another-terms-projections-is-one-like-any e = cc
  an-entry-waits : s a ≡ s b → a ≡ b → g3 a (v (s a)) (v (u a)) ≡ g3 b (v (s b)) (v (u b))
  an-entry-waits w p = cc (lem u)
  an-entry-waits-in-vain : suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  an-entry-waits-in-vain p = cc (lem f)
  an-equation-leaves-a-lambda-at-a-head : f (k f) ≡ f3 (m f3)
  an-equation-leaves-a-lambda-at-a-head = cc
  an-equation-leaves-a-pair-under-a-projection : G p.0 (k p) ≡ G z (r z)
  an-equation-leaves-a-pair-under-a-projection = cc
  and-not-the-smaller : suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  and-not-the-smaller p = cc
  and-the-other-orders-are-still-tried : H B (w2 B ys) ≡ L A none
  and-the-other-orders-are-still-tried = cc
  another : (u : (ℕ × ℕ) × ℕ) → ((a, b), c) ≡ u → u.0.1 ≡ a
  another u e = cc
  apart : h n u ≡ n
  apart = cc
  applied : g ≡ up → g a ≡ suc a
  applied e = cc
  applied-by-congruence : o a ≡ (λ y. g (f y)) → a ≡ c → o c b ≡ g (f b)
  applied-by-congruence e p = cc
  args : Args
  args : Args
  args : Args
  args : Args
  at : (k : ℕ) → At k
  at-a-head-in-a-line : f ≡ (λ x. x) → (λ x. x) ≡ g → k (λ x. x) ≡ m (λ x. x) → f (k f) ≡ g (m g)
  at-a-head-in-a-line e e' h = cc
  b : ℕ
  backward : d ≡ a
  backward = cc (p, q, r)
  bare : s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  bare w p = cc
  bare-the-other-way-round : a ≡ b → s a ≡ s b → g a (v (s a)) ≡ g b (v (s b))
  bare-the-other-way-round p w = cc
  before : Args
  before : AtArm
  beneath : (u : (ℕ × ℕ) × ℕ) (f : ℕ → ℕ × ℕ) → ((a, b), c) ≡ u → (f u.0.1).0 ≡ (f b).0
  beneath u f e = cc
  beside : h n u ≡ h m w
  beside = cc
  beside-a-huge-term : suc m ≡ suc n → F (t (suc m)) (even (pow2 thirty-two)) ≡ F (t (suc n)) (even (pow2 thirty-two))
  beside-a-huge-term p = cc
  beside-one-that-runs-on : g ≡ up → f ≡ (λ x. tower x) → f (suc (suc (suc (suc (suc zero))))) ≡ c → g a ≡ suc a
  beside-one-that-runs-on e e' h = cc
  both-halves : t (suc m) ≡ t (suc n) → suc m ≡ suc n → H (f (t (suc m))) (G (suc m) (r (suc m) (t (suc m)))) ≡ H (f (t (suc n))) (G (suc n) (r (suc n) (t (suc n))))
  both-halves w p = cc
  box : A → Box A
  box : A → Box A
  box : ℕ → Box
  by-computation : s a ≡ s b → id' a ≡ id' b → g a (v (s a)) ≡ g b (v (s b))
  by-computation w p = cc
  by-two : (u : (ℕ × ℕ) × ℕ) (w : ℕ × ℕ) → (w, c) ≡ u → w ≡ (a, b) → u.0.1 ≡ b
  by-two u w e e' = cc
  by-two-steps : (c : ℕ) → s a ≡ s b → a ≡ s (s c) → s (s c) ≡ b → g a (v (s a)) ≡ g b (v (s b))
  by-two-steps c w p q = cc
  C : F s.t.n → A s
  c1 : D1
  c2 : D2
  car : Type 0
  chain : a ≡ d
  chain = cc (r, p, q)
  cons : A → L A → L A
  cons : A → List A → List A
  data Forest : Type 0 where
  data Tree : Type 0 where
  doubles : f ≡ (λ x. o x x) → (λ x. o x x) ≡ g → a ≡ b → f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (g (g b))))))))))))))))))))))) ≡ g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (f a)))))))))))))))))))))))
  doubles e e' h = cc
  doubling : c ≡ d → {} → t (suc m) ≡ {} → t (suc n) ≡ {} → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  doubling e0 {} ea ed p = cc
  e : a ≡ b
  each-attempt-decides-for-itself : (λ x. m b x) ≡ h → m a ≡ h → a ≡ b → m a z ≡ m b z → g a (v (m a z)) ≡ g b (v (m b z))
  each-attempt-decides-for-itself long short p w = cc
  each-function : f ≡ up → f ≡ (λ x. x) → f a ≡ b → suc a ≡ a
  each-function e e' h = cc
  ff : B
  ff : B
  ff : Bool
  ff : Bool
  followed : g ≡ up → g a ≡ suc a
  followed e = first_of (cc, assumption)
  found : (F : zero ≡ zero → ℕ) (c : ℕ) (q : F (λ i. zero) ≡ c) → F (λ i. zero) ≡ c
  found F c q = cc (lem, q)
  from : h u.0 x ≡ h a y
  from = cc
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fst : ℕ
  fst : ℕ
  fst : ℕ
  fst : ℕ
  fz : {n : ℕ} → Fin (suc n)
  g : Got
  g0 : ℕ → Glued
  g1 : ℕ → Glued
  given : (v : ℕ × ℕ) × (before.g ≡ Pair v.0 v.1)
  given : (y : ℕ) × (args.p ≡ P y)
  given : (y : ℕ) × (args.p ≡ P y)
  given : ℕ × (args.p ≡ pickE Q endless)
  glue : (n : ℕ) (i : 𝕀) → Glued [ i = 0 ↦ g0 n | i = 1 ↦ g1 n ]
  grows : f ≡ (λ x. f (f x)) → f a ≡ b
  grows e = cc
  idle-call : up ≡ g → up a ≡ b → up' ≡ g
  idle-call e h = cc
  idle-projection : both a b ≡ (c, b) → (both a b).1 ≡ c → a ≡ c
  idle-projection e h = cc
  in-two-arguments : g a c ≡ g b d
  in-two-arguments = cc (p, r)
  k : ℕ
  known : Known·own before
  l : Two A
  leaf : ℕ → Tree
  left-first : len B none ≡ len A ys
  left-first = cc (h, p)
  lem : {a : ℕ} → (a ≡ a) ≡ K
  lem : {f : ℕ → ℕ} → ((a : ℕ) → P (f a)) → (a : ℕ) → k f a ≡ a
  lem {a} = h a
  lem {f} h a = lem' f h a
  long-types : a ≡ b → b ≡ a
  long-types e = cc
  m : ℕ
  mk : (b : B) → Bk b
  mk : (n : ℕ) → Box n
  mk : (T : Type 0) → T → Pack
  mkv : ℕ → V n
  n : ℕ
  named : (u : (ℕ × ℕ) × ℕ) (w : ℕ × ℕ) → ((a, b), c) ≡ u → u.0 ≡ w → w.1 ≡ b
  named u w e e' = cc
  nested : f (g a (f c)) ≡ f (g b (f d))
  nested = cc (r, p)
  nil : L A
  nil : List A
  node : Tree → Tree → Tree
  none : Opt A
  none : Opt A
  none : Opt A
  none : Opt A
  not-that-pair : (p : ℕ × ℕ) → F (p.1, p.0) ≡ zero → F p ≡ zero
  not-that-pair p e = cc
  not-the-same-function : K (λ x y. m y x) ≡ c → K m ≡ c
  not-the-same-function e = cc
  not-too-soon : ◌≡◌ {A = S} (record { t = record { n = p.t.n; k = p.t.k }; m = p.m }) q → L p o ≡ L q (made q)
  not-too-soon h = cc
  Nothing : Got
  o : O s
  of-another-record-type : (T : (A : Type 0) → A → ℕ) (h : ◌≡◌ {A = Type 0} Box Other) (o : Other) (x : ℕ) → T Box (record { fst = o.fst; snd = o.snd }) ≡ x → T Other o ≡ x
  of-another-record-type T h o x e = cc
  one-equation-taken-both-ways : f (k h) ≡ h (k (λ x. f x))
  one-equation-taken-both-ways = cc
  one-half : t (suc m) ≡ t (suc n) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  one-half w p = cc
  one-order : ◌≡◌ {A = Two (Two ℕ)} l r
  one-order = cc (p, q)
  one-order-of-the-binders : s a ≡ s b → a ≡ b → H (g (id' a) (v (s a))) (even (pow2 thirty-two)) ≡ H (g b (v (s b))) (even (pow2 thirty-two))
  one-order-of-the-binders w p = cc
  other-order : a ≡ d
  other-order = cc (q, r, p)
  p : E
  p : E
  p : P
  P : ℕ → E
  Pair : ℕ → ℕ → Got
  past-its-own-form : (p : ℕ × ℕ) → both b c ≡ swap p → b ≡ (swap p).0
  past-its-own-form p e = search
  pre : args.p ≡ P args.w
  pre : args.p ≡ P args.w
  pre : args.p ≡ P args.w
  projected : both a b ≡ (c, (both a b).1) → a ≡ c
  projected e = cc
  pt : car
  Q : E
  r : Two A
  R : ℕ → E → ℕ → E
  read-twice (suc _) = cc
  read-twice : ℕ → h n u ≡ h m w
  read-twice zero = let k : ℕ = unfold shut in shut in cc
  record Known·own : Type 0 where
  refused : b ≡ a
  refused = cc
  right : r ≡ (x, y) → s ≡ (z, y) → r.1 ≡ s.1
  right h k = cc (ign (refl {a = up {16777211}}) e)
  right-first : len A ys ≡ len B none
  right-first = cc (h, p)
  runs-on : f ≡ (λ x. tower x) → f (suc (suc (suc (suc (suc zero))))) ≡ b
  runs-on e = cc
  seg : (i : 𝕀) → Two A [ i = 0 ↦ l | i = 1 ↦ r ]
  shut : ℕ
  shut = zero
  sized : (n : ℕ) → Vec ℕ n → ℕ → Sized
  snd : ℕ
  snd : ℕ
  snd : ℕ
  solved-under-a-binder : (a : ℕ) → k g a ≡ a
  solved-under-a-binder a = cc ((lem hg a))
  some : A → Opt A
  some : A → Opt A
  some : A → Opt A
  start : Start
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  t : a ≡ C c' → a ≡ C c → f s c' ≡ o → f (record { t = record { n = s.t.n; k = s.t.k }; m = s.m }) c ≡ o
  t : To
  t e h k = cc
  tag : Tag n
  the-heads-later-rounds-keep-their-turns : len p.0 (c2 p.0) ≡ len q.0 none
  the-heads-later-rounds-keep-their-turns = cc
  the-hypotheses : ◌≡◌ {A = Two ℕ} l r
  the-hypotheses = cc
  the-last-side : g (same a) ≡ b → g a ≡ b
  the-last-side e = cc
  the-long-form-does-not-come-to-stand-as-a-function : (λ x. f x) ≡ h → f ≡ h → g a ≡ b → f (g a) ≡ h b
  the-long-form-does-not-come-to-stand-as-a-function long short arg = cc
  the-other : ◌≡◌ {A = Two (Two ℕ)} l r
  the-other = cc (q, p)
  the-other-half : t (suc m) ≡ t (suc n) → suc m ≡ suc n → G (suc m) (r (suc m) (t (suc m))) ≡ G (suc n) (r (suc n) (t (suc n)))
  the-other-half w p = cc
  the-other-order : a ≡ b → s a ≡ s b → H (g (id' a) (v (s a))) (even (pow2 thirty-two)) ≡ H (g b (v (s b))) (even (pow2 thirty-two))
  the-other-order p w = cc
  the-other-way-round : s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  the-other-way-round w p = cc (p, w)
  the-same-after-one-form-was-read : suc m ≡ suc n → F (t (id' (suc m))) (even (pow2 thirty-two)) ≡ F (t (suc n)) (even (pow2 thirty-two))
  the-same-after-one-form-was-read p = cc
  the-same-listed : t (suc m) ≡ t (suc n) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  the-same-listed w p = cc (p, w)
  the-types-bear-the-larger : t (suc m) ≡ t (suc n) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))
  the-types-bear-the-larger w p = cc
  three : (u : ((ℕ × ℕ) × ℕ) × ℕ) → (((a, b), c), d) ≡ u → u.0.0.1 ≡ b
  three u e = cc
  through-the-long-form : f (g a) ≡ h b
  through-the-long-form = cc
  to : h a x ≡ h u.0 y
  to = cc
  tt : B
  tt : B
  tt : Bool
  tt : Bool
  two : (u : (ℕ × ℕ) × ℕ) → ((a, b), c) ≡ u → u.0.1 ≡ b
  two : u ≡ w
  two = cc
  two u e = cc
  two-at-two-places : s a ≡ s b → u a ≡ u b → a ≡ b → g3 a (v (s a)) (v (u a)) ≡ g3 b (v (s b)) (v (u b))
  two-at-two-places w x p = cc
  two-binders : K (λ x y. m x y) ≡ c → K m ≡ c
  two-binders e = cc
  two-of-one-kind : s a ≡ s b → s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  two-of-one-kind w w' p = cc
  u0 : U
  u1 : U
  under-a-constructor : suc (f a) ≡ suc (f b)
  under-a-constructor = cc p
  under-a-function : f a ≡ f d
  under-a-function = cc (p, q, r)
  under-a-projection : G' p.0 (g a) ≡ G' q.0 b
  under-a-projection = cc
  v : ℕ
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  w : ℕ
  w : ℕ
  wants-a-form-that-the-first-attempt-did-not : suc m ≡ suc n → t (id' (suc m)) ≡ t (suc n) → f (t (suc m)) ≡ f (t (suc n))
  wants-a-form-that-the-first-attempt-did-not p w = cc
  which-is-found-without-the-other : t (id' (suc m)) ≡ t (suc n) → f (t (suc m)) ≡ f (t (suc n))
  which-is-found-without-the-other w = cc
  whichever-is-bound-last : (λ x. m b x) ≡ h → m a ≡ h → m a z ≡ m b z → a ≡ b → g a (v (m a z)) ≡ g b (v (m b z))
  whichever-is-bound-last long short w p = cc
  with-both : s a ≡ s b → a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  with-both w p = cc (w, p)
  with-it : a ≡ b → φ (λ x. c x) a ≡ φ c b → g a (v (φ (λ x. c x) a)) ≡ g b (v (φ c b))
  with-it p w = cc
  with-it-bound-first : φ (λ x. c x) a ≡ φ c b → a ≡ b → g a (v (φ (λ x. c x) a)) ≡ g b (v (φ c b))
  with-it-bound-first w p = cc
  with-no-other-way-at-all : f (g a) ≡ h b
  with-no-other-way-at-all = cc
  with-one : a ≡ b → g a (v (s a)) ≡ g b (v (s b))
  with-one p = cc p
  without-the-idle-one : a ≡ b → g a (v (φ (λ x. c x) a)) ≡ g b (v (φ c b))
  without-the-idle-one p = cc
  written-long : (a : ℕ) → k g a ≡ a
  written-long a = cc ((lem {f = λ x. g x} hg a))
  written-short : (a : ℕ) → k g a ≡ a
  written-short a = cc ((lem {f = g} hg a))
  wrong : r ≡ (x, y) → s ≡ (z, y) → r.1 ≡ s.1
  wrong h k = cc (ign (refl {a = up {16777212}}) e)
  x : ℕ
  x : ℕ
  y : ℕ
  y : ℕ
  zero : ℕ
  zero : ℕ
"
"#
"#
"#
"#
"#
"#
"#,
"#,
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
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
+-zero (suc n) = ap suc (+-zero n)
+-zero zero = refl
-- 'nil' at 'L A' and at 'L B' are of one class; whichever comes first, 'nil' and 'cons b l' at 'L A' are held against one another
-- a part of an opened form is opened in its turn
-- a path over a line of types that varies
-- a projection of a record value is not written into a bigger term, where a later line would hold it
-- a projection of what has been joined to a pair
-- abstract: it computes only under an 'unfolding' line
-- an abstract definition does not compute
-- an argument of the entry has solved one open argument by another: 'refl' makes '?u' '?x'
-- an open type argument, and a level, show only in the type of what stands for another argument
-- as it computes, 'a' stands at 256 places
-- at a parameter and a level
-- both are wanted
-- bound as '_', it cannot be written, and is none
-- but under its 'unfolding' line
-- by computation alone
-- by its right side there is nothing to go by: a bare open argument fits everything, and is not tried
-- by listed equations; and after a term has computed
-- deep in the term
-- each field, a recursive one too, and what follows from them by congruence
-- each of the laws' equations is explained once, after the steps
-- each side throws 'endless' away
-- it counts down from 2^17 and something
-- it is long to compute
-- joined to what is no constructor's application, it stays stuck
-- likewise where the argument is first written anew as it computes
-- nothing decides this one
-- opened once, it is long to read
-- such an entry cannot be copied (its last argument waits for its type), so the proof may take one instance of it only
-- the argument takes a step of its own first, and the index waits for it
-- the call waits for the rest of the application, which decides the blanks (spec §4.5, "A check waits for its type")
-- the class has another record value, which is reached only by a step inside the first: that one is not put under the projection
-- the entry's last argument is checked at a type that waits for what it leaves open, so it cannot be copied
-- the equations are fields of a hypothesis that is a record
-- the goal is of another type, in another universe
-- the goal's heads are stuck on 'x'; 'h' shares no variable with the goal, so its sides are left to the stages, which are done before they come to them
-- the goal's two sides come first, and no more sides are computed than it takes
-- the head of the application is a path application, which tells its type as a name does
-- the index goes from 'a' to 'b' by e1 and e3, while 'v a' and 'v b' are joined through 'v d': the two still move together
-- the place shows only once a definition has been opened
-- the right side of the second equation only computes to 'Q'
-- the same goals with something false in them
-- the type's parameter is what is rewritten: 'none' at 'Opt A' and at 'Opt B' are built alike once 'A' and 'B' are of one class
-- two places fit, and it is the second that serves
-- what a law joins brings two more applications into one class
-- what it computes to is stuck in its turn, on a part that another equation has joined
-- what the small shares prove is proved as ever: 'pick a zero' is opened before anything comes to 'endless', in the goal or in 'h', which bears on the goal
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `cc`, congruence closure over ground equations (spec §4.13, "`cc`"), end to end.
/// (status, first error kind, first error message) of declaration `n`.
/// `cc` reads a projection's type off its record's, and does not type the projected term again.
/// `cc` takes the fields of the hypotheses that are records for equations, in a late attempt. (A text of Rattle's borrow checker, cut loose from the
/// `q.pt` is a `Box`, and the field of the equal record is a number.
/// `short` at all. The fourth is the second under a projection, with a pair. In the fifth `long` is taken forward at one place
/// `λ x. g x` for `g`, and the goal has it short; a lemma about `(x, y)` is cited at `(p.0, p.1)`, and the goal has `p`. The kernel's conversion
/// A constructor is injective, and two constructors are apart. (The first four come from Rattle's borrow checker: an arm of a match on `p` has `p ≡ P y`,
/// A field of a `let` is written from the `let`'s variable. Its value, here a proof that names the one before it twice, was written out as a tree. So too in a clause that matches
/// A field of an equal record is read from the outside in: one under another projection, one whose type names an earlier field, and a part of one that is a pair, beside forty equations that take long to compute.
/// A hole does not keep an entry from being copied: the copy serves at a variable that the goal binds, and the hole stays.
/// A level that an entry leaves to be inferred does not keep a constructor's application in the entry apart from the same term in the goal.
/// A level that the match does not force gets no value, so the term gives no instance.
/// A line of the proof may hold a projection of a record value beside the place at which it steps.
/// A projection computes through a record value that is equal to what it is taken of, also where no dear equation sends `cc` from the outside in.
/// A projection that was written anew and is ill typed is not taken of a record value, which need not have the field.
/// A tactic's refusal says which of the variables that it shows the text cannot name there, as a mismatch does.
/// A term and its η-long form are one. An implicit argument that unification solves under a binder comes out long,
/// A term may compute to little though a part of it computes to much: the part's normal form is too long to read and is left out, and
/// A term of a record type is the record of its fields.
/// A type that is read only as the type of a term is a place at which an entry may have its instance.
/// After a step: a term that is stuck on a part computes once the equations have joined that part to a constructor's application, a numeral
/// After two types that are too long to read, the others are read for less; and where the openings spend their whole share, the sides' normal forms come at once.
/// An entry that did nothing is told.
/// An η pair that still waited when the first attempt's sides were joined is joined in a further attempt, if the sides are
/// and an idle hypothesis's chain does not starve the goal's normal forms.
/// and backward at another.
/// and beside a blank that is still open; an `unfold … in` takes the `let` along.
/// and so does a type at which two like terms stand.
/// apart without it. Here `w` joins the sides at once, ill typed; without `w` they are joined by `p` only once `λ x. c x` and `c` are one. The
/// argument that its type depends on, and a term that stands at many places is rewritten at all of them in one step.
/// block, with `p` bound last, the attempt without `p` comes first, takes the pair and fails; the attempt without `w` must not have it,
/// by hand: all the bounds at once, of which some take a long text to meet, and two forms that no text is known to draw.
/// Congruence does not reach under a binder, into a type former or a coercion. A call that hides an argument there gets its constructor all the same,
/// direction gets there.
/// Each goal has a twin that converts with it, or that lacks an idle hypothesis, and was proved before.
/// Equations that make two constructors equal prove any goal that lies in a universe.
/// goal's sides are apart: so where the equations alone join the sides, no way goes by it.
/// has both rules, so no line of the proof is made for it. The two are joined after all else that there is to merge, and only while the
/// Here the entry IS the goal.
/// libraries: an arm of a match is given that the matched value is the constructor at the variant's values, as a field of a record of what is at hand.)
/// line of a sibling's is made between the two. In the first text the way from `f` to `g` goes through `λ x. x`,
/// No equation has a direction, and their order does not matter.
/// not concluded about: the refusal says so of the very terms.
/// Only the kernel refuses the level in the value of `{n}`. The step by the entry lies in a field that the proof drops.
/// or `v (m a z)` moves by `short` and `long` and not by `p`. With `w` bound last the attempt without `w` comes first: a control.)
/// or a record value. It is written anew with that in the part's place.
/// pairs stay waiting: an attempt whose sides are joined without them does not take them because an earlier one did. (In the second
/// says where `cc` stopped.
/// speaks, while `g a` moves beside it: the equations join the sides by `long` before `W h` is opened. The third is the second with no
/// Terms that fetch a value out of a structure are read from the outside in: the equations are used under the calls of `among`, beside forty parts that take long to compute. So too in a match.
/// the contract gives `p ≡ P w`, and the goal is `y ≡ w`; in the other arm `p ≡ Q`, and the goal is `zero ≡ w`.)
/// The forms in between have a share of steps of their own. A long chain of openings ends there and not at the declaration's limit,
/// The goal is a path, fully determined.
/// The goal is proved however many other hypotheses give equations by the laws, and wherever they stand.
/// The hypotheses that are paths are equations too; with no list they are the only ones.
/// The kernel refuses the law that would first join `x` and `y`; another pair of constructors joins them as well.
/// The laws have a bound of their own, and a refusal that met it says so. (A unary numeral is so many constructors deep, and each layer's proof holds the one before.)
/// the normal form of `F` and of `G`, while `k f` moves beside it. In the second it goes through the η-long form, of which `long`
/// The parts of a pair or a record value are places. A `←` says nothing. An entry may stand twice. A name `cc` of one's own hides `Prim`'s.
/// The parts of two terms that are one by congruence are turned into one another side by side. So an argument moves together with the
/// The reading-off of a further proof is given up past the bound of steps. Here the short proof, by `p`, is ill typed, and
/// The steps are told in words. An equation that only the proof of a law's equation takes has been taken: it is not told as idle.
/// the term's is read all the same.
/// The textbook's example: from `f (f (f a)) ≡ a` and `f (f (f (f (f a)))) ≡ a` follows `f a ≡ a`. No rewriting by either equation in one
/// Two record values that the equations join have equal fields, but for one whose type names an earlier field.
/// What converts by η alone is joined: the values of a type with one value, and the goal's own sides.
/// What it does not do: find an instance of a lemma. And equations that do not join the sides are told.
/// What the code of `cc.rs` finds, as data: of each row's text the place of the refusal, its whole matter as `antt report` writes it, and its sentence whole. Then values made
/// What the tests of the laws of constructors declare.
/// Where a step writes a λ or a record value at a head, where the kernel must infer a type, and a further step of the head's follows, no
/// Where the head forms of many equations have spent their steps, a field is still read off the record that its term is equal to.
/// Where the laws hold and where they do not. An index does no harm. At a data type with a path constructor there is no law, and a field whose type depends on an earlier field is
/// without `p` the sides are joined by a chain whose way doubles at each level. The refusal stays a refusal, and
a-case-that-is-a-function : (f g : ℕ → ℕ) (x a b : ℕ) → a ≡ b → W g (λ w. f w) x a ≡ elim x as (λ _. ℕ → ℕ) [ zero ↦ f | suc _ ↦ g ] b
a-case-that-is-a-function f g x a b e = cc
a-constructor : (n x y : ℕ) → n ≡ zero → pick n x y ≡ x
a-constructor : (z : B) (r : z ≡ tt) → kk (hk z (mk z)) ≡ kk tt
a-constructor n x y p = cc p
a-constructor z r = cc r
a-dependent-field : (n k l : ℕ) (v w : Vec ℕ n) → sized n v k ≡ sized n w l → v ≡ w
a-dependent-field n k l v w h = cc
a-goal-between-types : (a : ℕ) (X Y : Type 0) → Q ≡ P a → X ≡ Y
a-goal-between-types a X Y h = cc
a-hypothesis : (g : Got) (v : ℕ × ℕ) → g ≡ Pair v.0 v.1 → v.0 ≡ weighOf g
a-hypothesis g v e = cc
a-lemma f a = cc +-zero
a-long-chain : (x : ℕ) → iter many x ≡ suc x
a-long-chain x = cc
a-long-form : (p q : Two) → p ≡ swap q → swap p ≡ q
a-long-form p q e = search
a-number : (a : ℕ) → a ≡ a
a-number a = cc a
a-pair : (A : Type 0) (w : A × A) (a b : A) → w ≡ (a, b) → w.0 ≡ a
a-pair A w a b p = cc p
a-parameter : (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) → A ≡ B → len A none ≡ len B none
a-parameter len A B e = cc e
a-part : (a b c : ℕ) → a + b ≡ c → by-sum a b ≡ inner c
a-part a b c p = cc p
a-part-that-only-computes : (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) → B ≡ A → len B (emp1 B) ≡ len A (emp2 A)
a-part-that-only-computes len A B h = cc
a-side-of-a-fields-equation : (c : Told) → zero ≡ c.args.w
a-side-of-a-fields-equation c = cc
a-step-of-its-own : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (u v : (n : ℕ) → W n) (a b : ℕ) (e : a ≡ b) (q : v a ≡ u a) → h a (v a) ≡ h b (u b)
a-step-of-its-own W h u v a b e q = cc (e, q)
a-type-too : (n k : ℕ) → pickL (n + zero) zero k ≡ pickL n zero k
a-type-too n k = cc (pickL-congr (n + zero) n (+-zero n) refl refl)
abbrev +-zero : (n : ℕ) → n + zero ≡ n
abbrev all : (ℕ → ℕ) → ℕ → ℕ\nall p zero = zero\nall p (suc n) = p n + all p n\n
abbrev among : ℕ → ℕ → ℕ\namong x y = all (λ z. y + z) x\n
abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
abbrev apart : (x : E) (a : ℕ) → x ≡ Q → x ≡ P a → zero ≡ a
abbrev big : ℕ → ℕ
abbrev both : ℕ → ℕ → ℕ\nboth x y = among x y + among y x\n
abbrev burn : ℕ → ℕ
abbrev by-sum : ℕ → ℕ → ℕ → ℕ
abbrev c1 : (A : Type 0) → Opt A
abbrev c2 : (A : Type 0) → Opt A
abbrev carry : {A C : Type 0} → A ≡ C → List A → List C
abbrev d : (ℕ → ℕ → ℕ) → ℕ → ℕ
abbrev dbl : ℕ → ℕ
abbrev double : ℕ → ℕ
abbrev double : ℕ → ℕ
abbrev double : ℕ → ℕ
abbrev double : ℕ → ℕ
abbrev emp1 : (A : Type 0) → Opt A
abbrev emp2 : (A : Type 0) → Opt A
abbrev endless : ℕ
abbrev even : ℕ → Bool
abbrev even : ℕ → Bool
abbrev f : (b : B) → F b
abbrev F : B → Type 0
abbrev Fam : B → Type 0\nFam tt = Ra\nFam ff = Rb\n
abbrev Fam2 : B → Type 0
abbrev fd : (b : B) → Fam2 b
abbrev first : ℕ → ℕ → ℕ
abbrev first-if-zero : ℕ → ℕ → ℕ
abbrev FnTy : ℕ → Type 0
abbrev G : ℕ → ℕ
abbrev get : {{n : ℕ}} → V n → ℕ\nget (v k) = k\n
abbrev hk : (b : B) → Bk b → B
abbrev id' : ℕ → ℕ
abbrev idle : ℕ → ℕ
abbrev idle : ℕ → ℕ
abbrev idle : ℕ → ℕ → ℕ
abbrev idle : ℕ → ℕ → ℕ\nidle zero k = k\nidle (suc n) k = idle n k\n
abbrev iter : ℕ → ℕ → ℕ
abbrev K : ℕ → ℕ → ℕ
abbrev lem : (u : ℕ → ℕ) → {x : ℕ} → u x ≡ u x
abbrev long : ℕ → ℕ
abbrev made : (x : S) → O x
abbrev many : ℕ
abbrev one-is-idle : (x : E) (a b : ℕ) → x ≡ P a → x ≡ P b → b ≡ b → a ≡ b
abbrev outer : ℕ → ℕ → ℕ → ℕ
abbrev outermost : ℕ → ℕ → ℕ → ℕ
abbrev pick : ℕ → Tree → ℕ
abbrev pick : ℕ → ℕ → ℕ
abbrev pick : ℕ → ℕ → ℕ
abbrev pick : ℕ → ℕ → ℕ → ℕ
abbrev pick-congr : (n m : ℕ) {x y u v : ℕ} → n ≡ m → x ≡ u → y ≡ v → pick n x y ≡ pick m u v
abbrev pickE : E → ℕ → E
abbrev pickL {ℓ} : {A : Type ℓ} → ℕ → A → A → A
abbrev pickL {ℓ} : {A : Type ℓ} → ℕ → A → A → A
abbrev pickL-congr {ℓ} : {A : Type ℓ} (n m : ℕ) {x y u v : A} → n ≡ m → x ≡ u → y ≡ v → pickL n x y ≡ pickL m u v
abbrev pow2 : ℕ → ℕ
abbrev pow2 : ℕ → ℕ
abbrev power : ℕ → ℕ
abbrev q : Pt
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev same : ℕ → ℕ
abbrev sel : (b : B) → Fam2 b → B
abbrev sel : (p : Pack) → tyOf p
abbrev Sel : ℕ → Type 0
abbrev Sel : ℕ → Type 0
abbrev sel-congr : (n m : ℕ) {k : ℕ} → n ≡ m → k ≡ k → Sel k → pickL n k k ≡ pickL m k k
abbrev sel-congr : (n m : ℕ) {k : ℕ} → n ≡ m → k ≡ k → Sel k → pickL n k k ≡ pickL m k k
abbrev sel2 : (b : B) (z : B) → Fam2 b → B
abbrev seq : ℕ → ℕ → ℕ
abbrev slow : ℕ → ℕ\nslow k = idle 4000 k\n
abbrev slow : ℕ → ℕ\nslow k = idle 4000 k\n
abbrev spread : ℕ → ℕ
abbrev state : ℕ → ℕ → ℕ × ℕ\nstate k rest = (k, rest)\n
abbrev sum : ℕ → ℕ → ℕ
abbrev swap : Two → Two
abbrev swap : ℕ × ℕ → ℕ × ℕ
abbrev T : ℕ → Type 0
abbrev thirty-two : ℕ
abbrev tower : ℕ → ℕ
abbrev two-deep : (a b : ℕ) → P (suc a) ≡ P (suc b) → a ≡ b
abbrev tyOf : Pack → Type 0
abbrev up : ℕ → ℕ
abbrev up {ℓ} : ℕ
abbrev up' : ℕ → ℕ
abbrev view : In → View\nview i = record {{ x = i.a; y = i.b; z = i.w; t = (zero, i.a) }}\n
abbrev vv : (n : ℕ) → Box n
abbrev W : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ
abbrev W : (ℕ → ℕ) → ℕ → ℕ
abbrev w1 : (X : Type 0) → Opt X → Opt X
abbrev w2 : (X : Type 0) → Opt X → Opt X
abbrev Wb : ℕ → Type 0\nWb _ = B\n
abbrev weigh : E → ℕ
abbrev weighOf : Got → ℕ
abbrev Wp : ℕ × ℕ → ℕ × ℕ
abbrev wrap : ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abstract-stays : (f : ℕ → ℕ) (a b c : ℕ) → a ⊕ b ≡ c → f (suc a ⊕ b) ≡ f (suc c)
abstract-stays f a b c p = cc p
absurd : (a b : ℕ) → Path (ℕ × ℕ) (zero, a) (suc b, b) → a ≡ suc a
absurd a b e = cc
after-an-opening : (f : ℕ → ℕ) (k : ℕ) → f (wrap k) ≡ f k
after-an-opening f k = cc zero-right
again : (a b : ℕ) → P (suc (suc a)) ≡ P (suc (suc b)) → a ≡ b
again a b h = cc
alone f a b c p q = cc
among-arguments : (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (a b c : ℕ) (p : a ≡ b) (q : b ≡ c) → a ≡ c
among-arguments tr a b c p q = tr a b c (cc) (cc)
an-entry-still-open : (n a b : ℕ) → pickL (n + zero) 0 0 ≡ suc a → pickL n 0 0 ≡ suc b → a ≡ b
an-entry-still-open n a b h k = cc (sel-congr (n + zero) n (+-zero n) refl n)
an-idle-hypothesis : (k : (ℕ → ℕ) → ℕ) (x : ℕ) → iter many x ≡ iter many x → k (λ z. g z) ≡ k (λ z. z)
an-idle-hypothesis k x h = cc
and-on : (w : ℕ × ℕ) (a a' b : ℕ) (g : ℕ × ℕ → ℕ) → g (a', b) ≡ g (a', b) → a ≡ a' → w ≡ (a, b) → w.0 ≡ a'
and-on w a a' b g u s p = cc (u, s, p)
another-number : (n : ℕ) → n ≡ zero → K n ≡ (λ _. suc zero)
another-number n e = cc
another-record : (w : ℕ × ℕ) (a a' b : ℕ) (g : ℕ × ℕ → ℕ) → g (a', b) ≡ g (a', b) → a ≡ a' → w ≡ (a, b) → w.0 ≡ a
another-record w a a' b g u s p = cc (u, s, p)
any A B x a h k = cc
any {ℓ} : (A : Type ℓ) (B : A → Type ℓ) (x : E) (a : ℕ) → x ≡ Q → x ≡ P a → (y : A) → B y
ap f p = λ i. f (p i)
apart : (a : ℕ) → Q ≡ P a → zero ≡ a
apart : (a b c : ℕ) → a ≡ b → a ≡ c
apart a b c p = cc p
apart a h = cc
apart x a h k = cc (h, k)
apart-var : (x : E) (a : ℕ) → x ≡ Q → x ≡ P a → zero ≡ a
apart-var x a h k = cc
arrow : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) → f a ≡ f b
arrow f a b p = cc (← p)
as-generated : (c : Deep) → c.known.given.0.0 ≡ weighOf c.before.start.args.g
as-generated c = cc
at-the-other-type : ◌≡◌ {A = Two ℕ} l r → ◌≡◌ {A = Two (Two ℕ)} l r
at-the-other-type p = cc p
axiom fa : ℕ → ℕ
axiom ga : ℕ → ℕ
axiom kk : B → B
axiom kw : B → B
axiom lem : {x : B} → kw x ≡ x
axiom qa : (n : ℕ) → fa n ≡ ga n
beside-a-dependent-field : (n m k l : ℕ) (v : Vec ℕ n) (w : Vec ℕ m) → sized n v k ≡ sized m w l → k + n ≡ l + m
beside-a-dependent-field n m k l v w h = cc
beside-a-list : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f (a + zero) ≡ f b
beside-a-list f a b p = cc (+-zero a)
beside-an-absurdity : (a b : ℕ) → c1 ≡ c1 → c2 ≡ c2 → f tt ≡ f tt → f ff ≡ f ff → tt ≡ ff → a ≡ b
beside-an-absurdity a b q r s t h = cc
big n = {}
both : (t u : Two) → t.x ≡ u.x → t.y ≡ u.y → Path Two t u
both a b = (a, b)
both a b p q = (p, q)
both t u p q = cc
both-fields : (w : ℕ × ℕ) (a b : ℕ) → w ≡ (a, b) → b ≡ zero → first-if-zero w.0 w.1 ≡ a
both-fields w a b p q = cc (p, q)
both-places : (g : ℕ → ℕ → ℕ) (a b : ℕ) → g (a + zero) (b + zero) ≡ g a b
both-places g a b = cc zero-right
bound-by-a-let : fa zero ≡ ga zero
bound-by-a-let = let k : ℕ × (fa zero ≡ ga zero) = (zero, λ i. qa zero i) in cc
boxed : (f : ℕ → Two) (a b : ℕ) → (f a).x ≡ a → b ≡ (f a).y → Path (Box Two) (box (record { x = a; y = b })) (box (f a))
boxed : (u v a b : ℕ) → Path (Box (ℕ × ℕ)) (box (u, a)) (box (v, b)) → suc u ≡ suc v
boxed f a b p q = cc
boxed u v a b e = cc
burn x = idle ({}) x
by-sum a b = inner (sum a b)
c1 A = none
c2 A = c1 A
carried : (A C : Type 0) (e : A ≡ C) (l : List A) → l ≡ nil → carry e l ≡ nil
carried A C e l p = search
carry e l = coe 0 1 (i. List (e i)) l
computed : (a b : ℕ) → suc a + zero ≡ suc (b + zero) → a + zero ≡ b + zero
computed a b h = cc
computed-first : (h : (n : ℕ) → Box n → ℕ) (a c : ℕ) (e : a ≡ c) → h a (vv a) ≡ h c (mk c)
computed-first h a c e = cc e
computes : (f : ℕ → ℕ) (a b c : ℕ) → a + b ≡ c → f (suc a + b) ≡ f (suc c)
computes f a b c p = cc p
const BASE: &str = r#"data ℕ : Type 0 where
const ENUMS: &str = r#"data E : Type 0 where
control : (z : B) (r : z ≡ tt) (q : ff ≡ tt) → kk (sel2 tt z u0) ≡ kk ff
control z r q = cc (r, q)
d g x = g x x
data A (s : S) : Type 0 where
data At : ℕ → Type 0 where
data B : Type 0 where
data B : Type 0 where
data Bk : B → Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box : Type 0 where
data Box : ℕ → Type 0 where
data D2 : Type 0 where
data Fin : ℕ → Type 0 where
data Glued : Type 0 where
data Got : Type 0 where
data L (A : Type 0) : Type 0 where
data List {ℓ} (A : Type ℓ) : Type ℓ where
data O (s : S) : Type 0 where
data Opt (A : Type 0) : Type 0 where
data Pack : Type 1 where
data Sized : Type 0 where
data Tree : Type 0 where
data Two (A : Type 0) : Type 0 where
data U : Type 0 where
data ℕ : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
declared : (u v a b : ℕ) → Path Two (record { x = u; y = a }) (record { x = v; y = b }) → b ≡ a
declared u v a b e = cc
deep : (f : ℕ → ℕ) (n x y : ℕ) → n ≡ zero → f (pick n x y) ≡ f x
deep f n x y p = cc p
double (suc n) = suc (suc (double n))
double (suc n) = suc (suc (double n))
double (suc n) = suc (suc (double n))
double (suc n) = suc (suc (double n))
double (suc n) = suc (suc (double n))
double zero = zero
double zero = zero
double zero = zero
double zero = zero
double zero = zero
emp1 A = none
emp2 A = none
empty : (x : E) (a : ℕ) → x ≡ Q → x ≡ P a → Void
empty x a h k = cc
endless = idle (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (suc zero)))))))))))))))))))))))
even (suc (suc n)) = even n
even (suc (suc n)) = even n
even (suc zero) = ff
even (suc zero) = ff
even zero = tt
even zero = tt
every-field : (f : ℕ → E → ℕ → ℕ) (a b c d : ℕ) (x y : E) → R a x b ≡ R c y d → f a x b ≡ f c y d
every-field f a b c d x y h = cc
F = λ x. x
f ff = c2
F ff = D2
f tt = c1
F tt = D1
Fam2 ff = B
Fam2 tt = U
fd ff = ff
fd tt = u0
field : {binders}{others}x199 ≡ y199\nfield {names}= cc\n"
first : (F : ℕ → Type 0) (u v : ℕ) (a : F u) (b : F v) → Path ((n : ℕ) × F n) (u, a) (v, b) → u ≡ v
first : {apart} → {binders}{others}G\nfirst q {names}= cc\n
first F u v a b e = cc
first x _ = x
first-if-zero x (suc _) = zero
first-if-zero x zero = x
first-is-no-successor : {n : ℕ} (i : Fin n) (x y : ℕ) → fz ≡ fs i → x ≡ y
first-is-no-successor i x y h = cc
fn a_class_may_hold_constructors_of_two_data_types() {
fn a_constructor_is_injective_and_two_are_apart() {
fn a_field_is_not_read_at_the_type_of_another_records() {
fn a_field_is_read_beside_another_step() {
fn a_field_is_read_off_when_the_steps_ahead_are_spent() {
fn a_field_of_a_let_is_written_from_its_variable() {
fn a_field_of_an_equal_record_is_read_from_the_outside_in() {
fn a_further_attempt_has_the_eta_pairs_that_waited() {
fn a_hole_in_an_entry_stays_open_under_the_goals_binders() {
fn a_large_context_costs_less() {
fn a_law_that_is_refused_hides_no_other() {
fn a_level_that_an_entry_leaves_to_be_inferred() {
fn a_part_of_a_field_of_an_equal_record_is_read() {
fn a_projected_term_is_not_typed_again() {
fn a_record_that_is_long_in_a_field_too_is_its_short_form() {
fn a_refusal_tells_of_a_variable_that_the_clause_does_not_name() {
fn a_step_by_a_law_of_constructors_is_told() {
fn a_term_and_its_eta_long_form_are_one() {
fn a_term_and_what_it_computes_to_are_one() {
fn a_term_may_compute_to_little() {
fn a_term_of_a_record_type_is_the_record_of_its_fields() {
fn a_term_that_stands_whole_has_all_its_forms_though_it_is_also_a_head() {
fn a_term_written_anew_is_seen_by_the_kernel_before_it_is_evaluated() {
fn a_type_former_gives_an_instance() {
fn admitted(c: &Checked, names: &[&str]) {
fn an_entry_that_the_proof_drops_is_put_to_the_kernel() {
fn an_idle_entry_is_told() {
fn an_ill_typed_projection_is_taken_of_no_record() {
fn an_open_implicit_argument_is_found_in_the_terms() {
fn constructors_are_put_where_congruence_does_not_reach() {
fn equal_records_have_equal_fields() {
fn every_other_step_goes_as_it_comes() {
fn how_far_the_further_attempts_reach() {
fn in_any_order_and_either_way_round() {
fn it_computes_again_after_a_step() {
fn laws_that_the_goal_does_not_take_are_not_in_its_way() {
fn no_level_is_chosen() {
fn no_siblings_line_between_a_lambda_written_at_a_head_and_the_heads_next_step() {
fn notes(c: &Checked, n: &str) -> Vec<String> {
fn one_spelling_at_two_types_is_two_terms() {
fn past_a_bound_the_sides_are_computed_whole_at_the_last() {
fn past_the_small_shares_what_computes_little_comes_first() {
fn refusals_as_data() {
fn refused(c: &Checked, names: &[&str]) {
fn small_things() {
fn the_fields_of_a_hypothesis_are_equations_too() {
fn the_forms_in_between() {
fn the_forms_in_between_have_their_own_share() {
fn the_goal_is_a_determined_path() {
fn the_hypotheses_are_equations() {
fn the_laws_of_constructors_are_bounded() {
fn the_order_of_the_parts_is_tried() {
fn the_parts_move_side_by_side() {
fn the_reading_off_of_a_further_proof_is_bounded() {
fn two_constructors_made_equal_prove_any_goal() {
fn two_proofs_of_one_equation() {
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
fn what_converts_by_eta_alone_is_joined() {
fn what_it_does_not_do() {
fn what_only_closure_finds() {
fn what_only_fetches_a_value_is_computed_from_the_outside_in() {
fn where_the_laws_of_constructors_hold() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
FnTy n = V n → ℕ
G = λ x. x
G x = zero
g y = y
G {a} : P {a} → ℕ
glued-are-not-apart : (a x y : ℕ) → g0 a ≡ g1 a → x ≡ y
glued-are-not-apart a x y h = cc
glued-is-not-injective : (a b : ℕ) → g0 a ≡ g0 b → a ≡ b
glued-is-not-injective a b h = cc
goes-on : (x : E) (v : Void) → Void
goes-on x v = first_of (cc, search)
handed-on : {n : ℕ} (m : ℕ) → At n → m + m ≡ m
handed-on m p = cc ((λ (n : ℕ). (let q : At (suc n) = at n in n)) m)
head-of-a-vector : {A : Type 0} {n : ℕ} (a b : A) (v w : Vec A n) → vcons a v ≡ vcons b w → a ≡ b
head-of-a-vector a b v w h = cc
heads a b l m h = cc
heads {ℓ} : {A : Type ℓ} (a b : A) (l m : List A) → cons a l ≡ cons b m → a ≡ b
hid x = refl
hid {a} : (x : P {a ⊔ 3}) → G {a ⊔ 3} x ≡ zero
hidden : (f : ℕ → ℕ) (a b : ℕ) → a ≡ b → f a ≡ f b
hidden f a b _ = cc
hidden-name : (cc : ℕ) → ℕ
hidden-name cc = cc
hk ff _ = ff
hk tt _ = tt
id' n = n
id' n = n
idl n = n
idl {ℓ} : ℕ → ℕ
idle (suc n) = idle n
idle (suc n) = idle n
idle (suc n) x = idle n x
idle f a b c d p q = cc (p, q)
idle zero = zero
idle zero = zero
idle zero x = x
ign p x = x
ill-typed : (z : B) (r : z ≡ ff) (q : tt ≡ ff) → kk (sel2 tt z u0) ≡ kk ff
ill-typed z r q = cc (r, q)
in-a-function-type : (g : (n : ℕ) → (V n → V n) → ℕ) (n : ℕ) → n ≡ zero → g n (λ x. x) ≡ g zero (λ x. x)
in-a-function-type g n e = cc
in-a-mutual-block : (t u : Tree) (f g : Forest) → node (more t f) ≡ node (more u g) → t ≡ u
in-a-mutual-block t u f g h = cc
in-a-pair : (g : Got) (k : (v : ℕ × ℕ) × (g ≡ Pair v.0 v.1)) → k.0.0 ≡ weighOf g
in-a-pair f a b c p = cc p
in-a-pair g k = cc
in-a-record : (c : Known) → c.given.0.0 ≡ weighOf c.before.g
in-a-record : (k : (x : E) × (a : ℕ) × (b : ℕ) × (x ≡ P a) × (x ≡ P b)) → k.1 ≡ k.2
in-a-record c = cc
in-a-record k = cc
in-a-type : (g : (p : E) → V (weigh p) → ℕ) (p : E) (a : ℕ) (x : V a) → p ≡ P a → x ≡ mkv zero → g p (mkv zero) ≡ g (P a) x
in-a-type g p a x e e' = cc
in-a-type-former : (n : ℕ) → n ≡ zero → FnTy n ≡ (V zero → ℕ)
in-a-type-former n e = cc
in-another-equation : (f : ℕ → ℕ) (k m : ℕ) → m ≡ k + zero → f m ≡ f k
in-another-equation f k m p = cc (zero-right, p)
in-the-goal : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
in-the-goal f k = cc zero-right
in_a_match (suc n) f a b x y r s h1 h2 h3 h4 = cc\n
in_a_match : ℕ → {goal}
in_a_match zero f a b x y r s h1 h2 h3 h4 = unfold shut in cc
infix 4 ◌≡◌
infix 4 ◌≡◌
infix 4 ◌≡◌
infixl 6 ◌+◌
infixl 6 ◌⊕◌
inj a b h = cc
inj-var : (x : E) (a b : ℕ) → x ≡ P a → x ≡ P b → a ≡ b
inj-var x a b h k = cc
injective x a b h k = cc (h, k)
inner : (x : E) (g : x ≡ Q → x ≡ Q) → Void
inner c = λ x. x + c
inner x g = cc (g (cc))
it : (f : ℕ → ℕ) (g : ℕ → Sx) (a b : ℕ) → a ≡ b → {} ≡ {}\nit f g a b e = cc\n",
it : (k : Box → ℕ) (x : ℕ) → q ≡ record { car = ℕ; pt = zero } → box (k (box zero)) ≡ box x → k q.pt ≡ x
it : (s : In) (u : View) (f g : ℕ → In → ℕ) → {}view s ≡ u → (r : ℕ) → r ≡ {from} → r ≡ {to}
it : (y k : ℕ) (F : (s : Tg) → Fam s.t) → (let s : Tg = record { x = zero; t = tt } in s ≡ record { x = zero; t = ff }) → F (record { x = zero; t = ff }) ≡ record { h = y } → (F (record { x = zero; t = tt })).g ≡ k
it : {goal}
it f a b x y r s h1 h2 h3 h4 = cc
it k x e d = cc
it s u f g {}e r p = cc
it y k F e e' = cc
iter (suc n) x = g (iter n x)
iter zero x = x
K a = λ _. a
last : {binders}{others}{apart} → G\nlast {names}q = cc\n
leaf-is-no-node : (n : ℕ) (f : Forest) (x y : ℕ) → leaf n ≡ node f → x ≡ y
leaf-is-no-node n f x y h = cc
left-to-be-inferred x = cc ((wrap-eq x))
left-to-be-inferred {ℓ} : {A : Type ℓ} (x : A) → wrap x ≡ some x
lem u = refl
lifted : (f : ℕ → ℕ) (a b c : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f (same a) ≡ f c
lifted f a b c two e =
listed : (x : E) (a : ℕ) (f : ℕ → x ≡ Q) → x ≡ P a → Void
listed : (x : E) (a b : ℕ) → x ≡ P a → x ≡ P b → a ≡ b
listed x a b h k = cc (k, h)
listed x a f k = cc (f a)
little : (f : Bool → ℕ) → f (even (pow2 (double (double (double (double (suc zero))))))) ≡ f tt
little f = cc
long n = idle (n + double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (suc zero))))))))))))))))))
made x = o
many : (g : ℕ → ℕ → ℕ) (a b : ℕ) → a ≡ b → d g (d g (d g (d g (d g (d g (d g (d g a))))))) ≡ d g (d g (d g (d g (d g (d g (d g (g b b)))))))
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))
many g a b p = cc p
matching : (f : ℕ → ℕ) (a b c n : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f a ≡ f c
matching f a b c zero two e =
mod _ (a b : ℕ) {tags} where
mod _ (a b c : ℕ) (f g : ℕ → ℕ) (k m : (ℕ → ℕ) → ℕ) (o : ℕ → ℕ → ℕ) where
mod _ (before· : AtArm) where
mod _ (f : (s : S) → F s.t.n → O s) (s : S) (a : A s) (c c' : F s.t.n) where
mod _ (F : Box → ℕ) (c : ℕ) where
mod _ (F : ℕ × ℕ → ℕ) (c x y : ℕ) (p q : ℕ × ℕ) where
mod _ (F : ℕ × ℕ → ℕ) (G : ℕ → ℕ → ℕ) (lemp : (x y : ℕ) → F (x, y) ≡ G x y) where
mod _ (f f2 f3 : ℕ → ℕ) (k m : (ℕ → ℕ) → ℕ) (e1 : ◌≡◌ {A = ℕ → ℕ} f (λ x. f2 x)) (e3 : f2 ≡ f3) (a2 : k (λ x. f2 x) ≡ m f2) where
mod _ (f h : ℕ → ℕ) (k : (ℕ → ℕ) → ℕ) (long : ◌≡◌ {A = ℕ → ℕ} h (λ x. f x)) where
mod _ (f h g : ℕ → ℕ) (a b : ℕ) (long : ◌≡◌ {A = ℕ → ℕ} (λ x. f x) h) (arg : g a ≡ b) where
mod _ (f h g : ℕ → ℕ) (a b : ℕ) (long : ◌≡◌ {A = ℕ → ℕ} (λ x. f x) h) (short : f ≡ W h) (arg : g a ≡ b) where
mod _ (f h g : ℕ → ℕ) (a b : ℕ) where
mod _ (G : ℕ → ℕ → ℕ) (x y z : ℕ) (p : ℕ × ℕ) (k m : ℕ × ℕ → ℕ) (r : ℕ → ℕ) (e1 : ◌≡◌ {A = ℕ × ℕ} p (x, y)) (e3 : x ≡ z) (a2 : k (x, y) ≡ r x) where
mod _ (g k : ℕ → ℕ) (a b : ℕ) {dear} where
mod _ (G' : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (a b : ℕ) (p q : ℕ × ℕ) (long : ◌≡◌ {A = ℕ × ℕ} (p.0, p.1) q) (short : p ≡ Wp q) (arg : g a ≡ b) where
mod _ (H L : (X : Type 0) → Opt X → ℕ) (A B : Type 0) (ys : Opt B) (h : B ≡ A) (long : ◌≡◌ {A = Opt B → ℕ} (λ o. H B o) (L B)) (q : ys ≡ none) where
mod _ (K : (ℕ → ℕ → ℕ) → ℕ) (m : ℕ → ℕ → ℕ) (c : ℕ) where
mod _ (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) (ys : Opt A) (h : B ≡ A) (p : none ≡ ys) where
mod _ (len : (X : Type 0) → Opt X → ℕ) (p q : Type 0 × ℕ) (long : ◌≡◌ {A = Type 0 × ℕ} (p.0, p.1) q) where
mod _ (P : ℕ → Type 0) (k : (ℕ → ℕ) → ℕ → ℕ) (lem' : (f : ℕ → ℕ) → ((a : ℕ) → P (f a)) → (a : ℕ) → k f a ≡ a) (g : ℕ → ℕ) (hg : (a : ℕ) → P (g a)) where
mod _ (P : ℕ → Type 0) (m : ℕ → ℕ → ℕ) (z : ℕ) (h : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (m n z) → ℕ) (a b : ℕ) where
mod _ (P : ℕ → Type 0) (s : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (s n) → ℕ) (a b : ℕ) where
mod _ (P : ℕ → Type 0) (s : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (s n) → ℕ) (H : ℕ → Bool → ℕ) (a b : ℕ) where
mod _ (P : ℕ → Type 0) (s u : ℕ → ℕ) (v : (k : ℕ) → P k) (g : (n : ℕ) → P (s n) → ℕ) (g3 : (n : ℕ) → P (s n) → P (u n) → ℕ) (a b : ℕ) where
mod _ (p : ◌≡◌ {A = Two ℕ} l r) (q : ◌≡◌ {A = Two (Two ℕ)} l r) where
mod _ (p q : S) (L : (x : S) → O x → ℕ) where
mod _ (q : Small) (b : Box) where
mod _ (R : (k : ℕ) → T k → Type 0) (t : (n : ℕ) → T n) (r : (k : ℕ) → (x : T k) → R k x) (G : (k : ℕ) → R k (t k) → ℕ) (H : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (m n : ℕ) where
mod _ (r s : ℕ × ℕ) (x z y : ℕ) (e : x ≡ z) where
mod _ (t : (n : ℕ) → T n) (F : ℕ → Bool → ℕ) (m n : ℕ) where
mod _ (t : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) where
mod _ (t : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) where
mod _ (t : (n : ℕ) → T n) (f h k : ℕ → ℕ) (m n c d : ℕ) where
mod _ (u w : One) (n m : ℕ) (h : ℕ → One → ℕ) (e : n ≡ m) where
moves W h a b c v p q = cc (p, q)
mutual
named : {n : ℕ} (m : ℕ) → At n → n + m ≡ m
named {n = n} m p = cc
nested : (t : ℕ × Two) (a b c : ℕ) → t.0 ≡ a → t.1.x ≡ b → t.1.y ≡ c → Path (ℕ × Two) t (a, record { x = b; y = c })
nested t a b c p q r = cc
no-clash : (x : E) (a b : ℕ) → x ≡ P b → x ≡ P a → Void
no-clash x a b h k = cc
no-constructor : (n m x y : ℕ) → n ≡ m → pick n x y ≡ x
no-constructor n m x y p = cc p
no-function-is-injective : (f : ℕ → E) (a b : ℕ) → f a ≡ f b → a ≡ b
no-function-is-injective f a b h = cc
no-list a b c l h = cc
no-list {ℓ} : {A : Type ℓ} (a b c : A) (l : List A) → nil ≡ cons a l → b ≡ c
no-more-than-it-takes : (c : Eq) → seq endless c.a ≡ c.a → pick c.a zero ≡ pick c.b (suc zero)
no-more-than-it-takes c h = cc
no-path a = cc
no-place : (f : ℕ → ℕ) (k m : ℕ) → k ≡ m → f k ≡ f m
no-place f k m p = cc (p, zero-right)
no-step : (a : ℕ) → suc zero + a ≡ suc a
no-step a = cc
once : (a b c : ℕ) → a + b ≡ c → outer a b ≡ inner c
once a b c p = cc p
one-by-another : (n k : ℕ) → pick (n + zero) zero k ≡ pick n zero k
one-by-another n k = cc (pick-congr (n + zero) n (+-zero n) refl refl)
one-constructor : (a b : ℕ) → P a ≡ P b → zero ≡ a
one-constructor a b h = cc
one-is-idle x a b h k idle = cc (h, k, idle)
one-of-it : (n : ℕ) → pickL (n + zero) zero zero ≡ pickL n zero zero
one-of-it n = cc (sel-congr (n + zero) n (+-zero n) refl n)
open-goal : (tk : (b : ℕ) → zero ≡ b → ℕ) → ℕ
open-goal tk = tk _ cc
open_blank : (f : ℕ → ℕ) (a b c : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f a ≡ f c
open_blank f a b c two e =
other-field : (a b c d : ℕ) (x y : E) → R a x b ≡ R c y d → a ≡ d
other-field a b c d x y h = cc
other-variable : (a b c : ℕ) → P a ≡ P b → a ≡ c
other-variable a b c h = cc
outer a b = inner (a + b)
outermost a b = outer a b
over-a-line : (A : 𝕀 → Type 0) (a : A 0) (b : A 1) (x : E) → x ≡ Q → x ≡ P zero → (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]
over-a-line : (A : 𝕀 → Type 0) (a : A 0) (b : A 1) → ((i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]) → (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]
over-a-line A a b p = cc
over-a-line A a b x h k = cc
pair : (u v a b : ℕ) → Path (ℕ × ℕ) (u, a) (v, b) → u ≡ v
pair u v a b e = cc
pick (suc _) x y = y
pick (suc _) x y = y
pick : {{n : ℕ}} → (P : Type 0) → P → n ≡ zero → P
pick P p e = p
pick x _ = x
pick x _ = x
pick x _ = x
pick zero x y = x
pick zero x y = x
pick-congr n m p q r = λ i. pick (p i) (q i) (r i)
pickE x _ = x
pickL (suc _) x y = y
pickL (suc _) x y = y
pickL zero x y = x
pickL zero x y = x
pickL-congr n m p q r = λ i. pickL (p i) (q i) (r i)
plain : (f : ℕ → ℕ) (a b c : ℕ) (two : (a ≡ b → (a ≡ c) × ℕ)) (e : a ≡ b) → f a ≡ f c
plain f a b c two e =
pow2 (suc n) = double (pow2 n)
pow2 (suc n) = double (pow2 n)
pow2 zero = suc zero
pow2 zero = suc zero
power (suc n) = power n + power n
power zero = suc zero
q = record { car = Box; pt = box zero }
reached-before-what-holds-it : (z : B) (r : z ≡ tt) → kk (hk z (mk z)) ≡ kk (kw tt)
reached-before-what-holds-it z r = cc (r, lem)
record Args : Type 0 where
record AtArm : Type 0 where
record Deep : Type 0 where
record Eq : Type 0 where
record F (n : ℕ) : Type 0 where
record In : Type 0 where\n  a : ℕ\n  b : ℕ × ℕ\n  w : V a\n
record Known : Type 0 where
record Known : Type 0 where
record Known : Type 0 where
record Other : Type 0 where
record Ra : Type 0 where\n  g : ℕ\n
record Rb : Type 0 where\n  h : ℕ\n
record S : Type 0 where
record Small : Type 0 where
record Start : Type 0 where
record Tg : Type 0 where\n  x : ℕ\n  t : Wb x\n
record Told : Type 0 where
record Two : Type 0 where
record View : Type 0 where\n  x : ℕ\n  y : ℕ × ℕ\n  z : V x\n  t : ℕ × ℕ\n
refl {a = a} = λ _. a
same n = n
same x = x
searched : {n : ℕ} (m : ℕ) → At n → n + m ≡ m
searched m p = search
second : (F : ℕ → Type 0) (u : ℕ) (a b : F u) → Path ((n : ℕ) × F n) (u, a) (u, b) → a ≡ b
second F u a b e = cc
sel (mk T x) = x
Sel (suc _) = ℕ
Sel (suc _) = ℕ
sel ff ff = ff
sel ff tt = tt
sel tt u0 = tt
sel tt u1 = ff
Sel zero = ℕ
Sel zero = ℕ
sel-congr n m {k} p q s = λ i. pickL (p i) k k
sel-congr n m {k} p q s = λ i. pickL (p i) k k
sel2 b ff x = sel b x
sel2 b tt x = sel b x
seq (suc _) x = x
seq zero x = x
short : (t : Two) (a b : ℕ) → t.x ≡ a → Path Two t (record { x = a; y = b })
short t a b p = cc
shut : ℕ\nshut = zero\n
spread x = (λ (t : Tree). pick x t) ({})
suc m + n = suc (m + n)
suc m ⊕ n = suc (m ⊕ n)
sum a b = a + b
swap p = (p.1, p.0)
swap t = record { fst = t.snd; snd = t.fst }
T (suc _) = ℕ
T (suc _) = ℕ
T (suc _) = ℕ
T zero = ℕ → ℕ
T zero = ℕ → ℕ
T zero = ℕ → ℕ
tail-of-a-vector : {A : Type 0} {n : ℕ} (a b : A) (v w : Vec A n) → vcons a v ≡ vcons b w → v ≡ w
tail-of-a-vector a b v w h = cc
tails a b l m h = cc
tails {ℓ} : {A : Type ℓ} (a b : A) (l m : List A) → cons a l ≡ cons b m → l ≡ m
the-goals-sides : (c : Known) → pick c.given.0 endless ≡ pick c.args.w (suc endless)
the-goals-sides c = cc
the-old-form-holds-the-index : (len : (X : Type 0) → Opt X → ℕ) (A B : Type 0) (ys : Opt A) → B ≡ A → ◌≡◌ {A = Opt A} none ys → len B (emp1 B) ≡ len A ys
the-old-form-holds-the-index len A B ys h p = cc
the-other-order : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (v : (n : ℕ) → W n) (a b c d y : ℕ) (w : W d) (e1 : a ≡ c) (e2 : c ≡ d) (e3 : c ≡ b) (k1 : v d ≡ w) (k2 : suc d ≡ y) → h a (v a) ≡ h b (v b)
the-other-order W h v a b c d y w e1 e2 e3 k1 k2 = cc (e3, e1, e2, k1, k2)
the-other-type-first : (A B : Type 0) (b : A) (l : L A) (x y : ℕ) → A ≡ B → ◌≡◌ {A = L B} nil nil → nil ≡ cons b l → x ≡ y
the-other-type-first A B b l x y e s h = cc
the-other-type-last : (A B : Type 0) (b : A) (l : L A) (x y : ℕ) → A ≡ B → nil ≡ cons b l → ◌≡◌ {A = L B} nil nil → x ≡ y
the-other-type-last A B b l x y e h s = cc
the-second-place : (g : ℕ → ℕ → ℕ) (a b : ℕ) → g (a + zero) b ≡ g (a + zero) (b + zero)
the-second-place g a b = cc zero-right
the-type-written : (n k : ℕ) → pickL (n + zero) zero k ≡ pickL n zero k
the-type-written n k = cc (pickL-congr {A = ℕ} (n + zero) n (+-zero n) refl refl)
then-apart : (a : ℕ) (x y : E) → R a Q a ≡ R a (P a) a → x ≡ y
then-apart a x y h = cc
thirty-two = double (double (double (double (double (suc zero)))))
three-and-five f a p q = cc (p, q)
through : (p : ℕ × ℕ × ℕ) (u v a b c : ℕ) → Path (ℕ × ℕ × ℕ) p (u, a, c) → Path (ℕ × ℕ × ℕ) p (v, b, c) → a ≡ b
through p u v a b c e e' = cc
through-a-normal-form : (f g : ℕ → ℕ) (k : (ℕ → ℕ) → ℕ) (d : ℕ) → f ≡ F → g ≡ G → k F ≡ d → f (k f) ≡ g d
through-a-normal-form f g k d e1 e2 e5 = cc
through-a-pack : (a b : ℕ) → sel (mk D1 c1) ≡ sel (mk D1 c1) → sel (mk D2 c2) ≡ sel (mk D2 c2) → mk D1 c1 ≡ mk D2 c2 → a ≡ b
through-a-pack a b s t h = cc
through-another : (W : ℕ → Type 0) (h : (n : ℕ) → W n → ℕ) (v : (n : ℕ) → W n) (a b c d y : ℕ) (w : W d) (e1 : a ≡ c) (e2 : c ≡ d) (e3 : c ≡ b) (k1 : v d ≡ w) (k2 : suc d ≡ y) → h a (v a) ≡ h b (v b)
through-another W h v a b c d y w e1 e2 e3 k1 k2 = cc (e1, e2, e3, k1, k2)
to-no-avail : (g : Got) (k : (v : ℕ × ℕ) × (g ≡ Pair v.0 v.1)) → k.0.1 ≡ weighOf g
to-no-avail g k = cc
together : (z : B) (r : z ≡ tt) → kk (sel z (fd z)) ≡ kk tt
together z r = cc r
together-too : (z : B) (r : z ≡ ff) → kk (sel z (fd z)) ≡ kk ff
together-too z r = cc r
tower (suc n) = power (tower n)
tower zero = suc zero
twice : (a b c : ℕ) → a + b ≡ c → outermost a b ≡ inner c
twice : (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) → f a ≡ f b
twice : (n m x y : ℕ) → n ≡ zero → m ≡ zero → pick n (pick m x y) y ≡ x
twice a b c p = cc p
twice f a b p = cc (p, p)
twice n m x y p q = cc (p, q)
two-deep a b h = cc
two-of-it : (g : ℕ → ℕ → ℕ) (n k : ℕ) → g (pickL (n + zero) zero k) (pickL (n + zero) k zero) ≡ g (pickL n zero k) (pickL n k zero)
two-of-it g n k = cc (pickL-congr (n + zero) n (+-zero n) refl refl)
two-of-one-that-cannot-be-copied : (g : ℕ → ℕ → ℕ) (n : ℕ) → g (pickL (n + zero) 0 0) (pickL (n + zero) 1 1) ≡ g (pickL n 0 0) (pickL n 1 1)
two-of-one-that-cannot-be-copied g n = cc (sel-congr (n + zero) n (+-zero n) refl n)
tyOf (mk T x) = T
under-a-binder : (n : ℕ) → n ≡ zero → K n ≡ (λ _. zero)
under-a-binder n e = cc
under-a-path-application : (f g : Two ℕ → ℕ) (p : f ≡ g) (x : Two ℕ) → l ≡ x → (i : 𝕀) → p i l ≡ p i x
under-a-path-application f g p x h i = cc h
unfoldable same : ℕ → ℕ
unfolded : (f : ℕ → ℕ) (a b c : ℕ) → a ⊕ b ≡ c → f (suc a ⊕ b) ≡ f (suc c)
unfolded f a b c p = cc p
unfolding G
unfolding wrap
unfolding ◌⊕◌
unforced : (x : P {3}) → G {3} x ≡ zero
unforced x = cc (hid _)
unnamed : {n : ℕ} (m : ℕ) → At n → n + m ≡ m
unnamed m p = cc
up = suc (idl {ℓ + 5} zero)
up = λ x. suc x
up' x = suc x
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
variable : (t : Two) (a b : ℕ) → t.x ≡ a → t.y ≡ b → Path Two t (record { x = a; y = b })
variable t a b p q = cc
vv n = mk n
W g s x = elim x as (λ _. ℕ → ℕ) [ zero ↦ s | suc _ ↦ g ]
W k = k
w1 X o = o
w2 X o = w1 X o
waits : (tr : (a b c : ℕ) → a ≡ b → b ≡ c → a ≡ c) (a b : ℕ) → a ≡ b → a ≡ b
waits tr a b p = tr _ _ _ (cc p) refl
weigh (P n) = n
weigh (R a _ b) = b
weigh Q = zero
weighOf (Pair n c) = n
weighOf Nothing = zero
what-does-not-bear-on-the-goal : (c : Eq) (x : ℕ) → seq endless zero ≡ zero → seq x (pick c.a zero) ≡ seq x (pick c.b (suc zero))
what-does-not-bear-on-the-goal c x h = cc
with-arguments : (n m x y : ℕ) → n ≡ suc m → pick n x y ≡ y
with-arguments n m x y p = cc p
within-the-small-shares : (f : ℕ → ℕ → ℕ) (a : ℕ) → a ≡ endless → f (pick a zero) endless ≡ f a endless
within-the-small-shares f a h = cc
Wp r = r
wrap k = k + zero
wrap x = some x
wrap {ℓ} : {A : Type ℓ} → A → Opt A
wrap-eq x = refl
wrap-eq {ℓ} : {A : Type ℓ} (x : A) → wrap x ≡ some x
written x = cc ((wrap-eq {ℓ} x))
written {ℓ} : {A : Type ℓ} (x : A) → wrap x ≡ some x
zero + n = n
zero ⊕ n = n
zero-right {n} = +-zero n
{0}
{0}
{0}matching f a b c (suc n) two e =
{1}
{2}",
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
◌⊕◌ : ℕ → ℕ → ℕ
