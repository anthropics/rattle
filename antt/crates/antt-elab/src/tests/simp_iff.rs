



























































































































































































































































































































































































































































































                        !d.notes.iter().any(|(_, m)| m.contains("made no use of")),
                        "write that term in place of the call of `search` (`_` is an argument that cannot be written here, and that antt finds by itself). "
                        "{n}: {:?}",
                        "{n}: {note}"
                        .find(|m| m.contains("part of what others read"))
                        .rfind(|m| m.contains("part of what others read"))
                        .unwrap_or_else(|| panic!("{n}: {:?}", d.notes));
                        .unwrap_or_else(|| panic!("{n}: {:?}", d.notes));
                        d.notes
                        note.contains("write that term in place of the call of `search`"),
                    "`search` tries a listed term, then `refl`, then, of hypotheses that fit alike, the one that is bound last in the text, which need not be the last that a goal lists. Where all that finds nothing, it tries the fields of a hypothesis that is a record"
                    && !note.contains("write that term"),
                    && note.contains("write a term in place of the call of `search` (antt does not know that the one shown can be written here")
                    && said(
                    (note[from..from + to].to_string(), offered)
                    ),
                    );
                    );
                    // (a `search` inside an entry has a note of its own, before that of the call)
                    // (an entry that served, as a rule or as a given, is not said to be idle)
                    assert!(
                    assert!(
                    let d = c.decls.iter().find(|d| d.name == *n).expect("a report");
                    let d = c.decls.iter().find(|d| d.name == *n).expect("a report");
                    let from = note.find(": `").expect("the proof begins") + 3;
                    let from = note.find(": `").expect("the proof begins") + 3;
                    let note = (d.notes.iter().map(|(_, m)| m))
                    let note = (d.notes.iter().map(|(_, m)| m))
                    let offered = note.contains("write that term in place of the call of `search`");
                    let to = note[from..].find('`').expect("the proof ends");
                    let to = note[from..].find('`').expect("the proof ends");
                    note[from..from + to].to_string()
                    || said.contains("contains that same term"),
                 abbrev pub At : (A : Type 0) → (A → Type 0) → R A → Type 0\nAt A P r = P r.shut\n\n\
                 abbrev pub On : (A : Type 0) → (R A → Type 0) → A → Type 0\nOn A S a = S (record { shut = a; seen = a })\n";
                "`rw` rewrote the goal; its last argument is checked against what is left: `IP (suc m) × P m`"
                "`simp` rewrote the goal; its last argument is checked against what is left: `Unit {0} × Q m`"
                "a-codomain",
                "a-domain",
                "a-domain",
                "a-field",
                "a-given",
                "a-hypothesis",
                "a-hypothesis",
                "a-negation",
                "a-premise",
                "a-shared-name",
                "a-shared-name-with-no-argument",
                "a-side",
                "a-side",
                "a-side-condition",
                "a-stream",
                "against-a-type-not-yet-determined",
                "applied to what that part becomes is ill typed",
                "as-it-advises-in-rw",
                "as-it-advises-in-simp",
                "as-the-refusal-advises",
                "at-a-level",
                "at-a-variable-of-the-context",
                "at-another-level",
                "at-another-level",
                "at-two-instances",
                "back",
                "bare",
                "bare-in-rw",
                "beside-a-flat-tower",
                "beside-a-tower",
                "between",
                "both",
                "both-forth",
                "both-summands",
                "bound-in-the-goal",
                "carried",
                "codomain",
                "computes",
                "conditional",
                "counts-up",
                "decided",
                "deep",
                "deep-forth",
                "dependent",
                "dependent-forth",
                "dependent-of-four",
                "dependent-spliced",
                "dependent-spliced-forth",
                "domain",
                "exists",
                "exists",
                "fields",
                "fields-forth",
                "first",
                "first",
                "first-forth",
                "forth",
                "forth",
                "forth",
                "forth",
                "from lib.Rules use T, all\n\nabbrev it : (A : Type 0) → T (A × A)\nit A = {proof}\n"
                "guarded",
                "higher",
                "higher",
                "in-a-let",
                "in-its-block",
                "in-its-block",
                "in-rw",
                "in-search",
                "in-simp",
                "inside-its-block",
                "it-is-suc",
                "its-own",
                "itself",
                "last",
                "last",
                "left",
                "level-moves",
                "listed",
                "local",
                "middle",
                "middle-forth",
                "nested",
                "nested-forth",
                "no-field",
                "of-an-indexed-family-with-an-implicit-field",
                "of-four",
                "of-four-forth",
                "of-the-prelude",
                "one-summand",
                "one-value-two-binders",
                "or",
                "or-forth",
                "outside-its-block",
                "outside-its-block",
                "outside-its-block",
                "over-a-list",
                "pairs-in-pairs",
                "plain", "forth", "compound", "constant", "nested", "turned", "again", "a-path",
                "rewrites",
                "several",
                "short-of-a-field",
                "six",
                "stays",
                "the-goal",
                "the-goal",
                "the-implicit-field-written",
                "the-other-way",
                "the-same-with-no-field",
                "then-at-a-dimension",
                "truncated",
                "turned",
                "turned-round",
                "twice",
                "two-contexts",
                "under-a-binder",
                "under-a-binder",
                "under-a-field",
                "under-a-field-forth",
                "unfolded",
                "with-a-parameter",
                "with-a-parameter-in-rw",
                "with-a-parameter-it-waits-for-that-type",
                "with-no-argument",
                "with-no-field",
                "{:?}",
                "{name}: {note}"
                "{name}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {said}"
                "{n}: {} steps",
                && !cut.contains("write that term"),
                && cut.contains("write a term in place of the call of `search` (the one that is shown is cut short). ")
                && first.contains("To choose the proof yourself, write that term in place of the call of `search`. "),
                && m.ends_with(
                && said("write that term in place of the call of `search`. "),
                && second.contains("write that term in place of the call of `search`. "),
                (d.notes.iter().map(|(_, m)| m)).find(|m| m.contains("part of what others read"));
                (status, kind),
                (status, kind),
                (status, kind),
                (status, kind),
                (status, kind),
                (status, kind),
                (status, kind),
                (status, kind),
                (status, kind),
                (Status::Rejected, Some(EK::CannotInfer)),
                (Status::Rejected, Some(EK::RewriteNeedsPath)),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                (verdict(c, constructor), verdict(c, lemma));
                )),
                .any(|m| m.contains("what is left")),
                .clone()
                .collect()
                .collect::<Vec<(String, bool)>>()
                .collect::<Vec<String>>()
                .filter(|m| m.contains("part of what others read"))
                .iter()
                .map(|n| {
                .map(|n| {
                d.notes
                d.steps.elaboration
                d.steps.elaboration < 5_000,
                note.contains(&format!("part of what others read: `{shown}`."))
                note.contains(&format!("read: `{shown}`.")) && note.contains("write that term")
                panic!("{name}: {:?}", notes(name))
                said(&format!("part of what others read: `{shown}`."))
                said.contains("fits its own result again")
                said.contains("only if the list holds a congruence"),
                })
                })
             {name} f g s a step gone stop by = simp (by, stop, step, gone)\n\n"
             → (f a ≡ zero → (b ≡ b) ↔ (zero ≡ zero)) → b ≡ b\n\
            !d.notes.iter().any(|(_, m)| m.contains("pq")),
            !notes("as-it-is-left")
            " | suc m ↦ mk zero tz ]",
            ""
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "(n : ℕ) → T n → E",
            "(p : ℕ) → ℕ → W (inl p)",
            "(q : ℕ × ℕ) → T q.0 → T (suc q.0)",
            "= ",
            "= λ (x, y) t. ",
            "a = ",
            "a-projection",
            "a-search-inside",
            "a-search-is-all",
            "a-search-is-the-body",
            "a-tactic-entered",
            "a-text-carried",
            "a-text-entered",
            "abbrev a-projection : (n : ℕ) (r : T n × ℕ) → T (suc n)\na-projection n r = CALL\n",
            "abbrev a-search-inside : (n : ℕ) → T n → T (suc n)\na-search-inside n t = CALL\n",
            "abbrev a-search-is-all : (n : ℕ) → T n → T n\na-search-is-all n t = CALL\n",
            "abbrev a-search-is-the-body : (n : ℕ) → T n → ℕ → T n\na-search-is-the-body n t = CALL\n",
            "abbrev a-tactic-entered : (n : ℕ) → (t : T n) → T (suc n)\na-tactic-entered zero = λ _. ts zero tz\na-tactic-entered (suc k) = let g : T (suc k) = a-tactic-entered k (sample k) in CALL\n",
            "abbrev a-text-carried : (f : ℕ → ℕ) (a : ℕ) → ℕ → n0 ≡ s0\na-text-carried f a k = let u : ℕ = a in let a : ℕ = k in CALL\n",
            "abbrev a-text-entered : (n : ℕ) → (a-text-entered : ℕ) → T n\na-text-entered zero = λ _. tz\na-text-entered (suc k) = CALL\n",
            "abbrev as-it-reads-back : (n : ℕ) (f : ℕ → T n) (k : ℕ) → T (suc n)\nas-it-reads-back n f k = let g : ℕ → T n = f in CALL\n",
            "abbrev by-rw : (a b : ℕ) → a ≡ b → T a → T (suc b)\nby-rw a b e t = CALL\n",
            "abbrev carried-under-a-binder : (f : ℕ → ℕ) (k : ℕ) → n0 ≡ s0\ncarried-under-a-binder f k = CALL\n",
            "abbrev entered : (n : ℕ) (f : ℕ → T n) (x : ℕ) → (f : ℕ) → T (suc n)\nentered n f x = CALL\n",
            "abbrev escaped : (n : ℕ) → (escaped : ℕ) → T n\nescaped zero = λ _. tz\nescaped (suc k) = CALL\n",
            "abbrev long : (a-long-name-for-an-argument another-long-name-for-one : ℕ) → ℕ → T zero → T zero\nlong a-long-name-for-an-argument another-long-name-for-one zero t = t\nlong a-long-name-for-an-argument another-long-name-for-one (suc k) t = CALL\n",
            "abbrev settles-an-unknown : (tr : (a b c : ℕ) → R a b → R b c → R a c) (a b c : ℕ) → R a b → R b c → ℕ → R a c\nsettles-an-unknown tr a b c p q k = let u : R a b = p in let p : ℕ = k in CALL\n",
            "abbrev under-a-rule : (n : ℕ) → T n\nunder-a-rule zero = tz\nunder-a-rule (suc k) = CALL\n",
            "abbrev whole : ℕ → T zero → T zero\nwhole zero t = t\nwhole (suc k) t = CALL\n",
            "and-is-refused-if-nothing-determines-it",
            "another-term",
            "applied : (n : ℕ) (f : T n → T (suc n)) → T n → T (suc n)",
            "applied n f t = let u : T n = t in ",
            "as-it-reads-back",
            "by-a-lemma : (n : ℕ) → T n → T (suc n)",
            "by-a-lemma n t = let u : T n = t in ",
            "by-a-let : (n : ℕ) → T n → T (suc n)",
            "by-a-let n t = let f : T n → T (suc n) = ts n in let u : T n = t in ",
            "by-rw : (a b : ℕ) → a ≡ b → T a → T b",
            "by-rw a b e t = let u : T b = rw e at t in ",
            "by-rw",
            "c-by-rw : (a b : ℕ) → a ≡ b → T a → T (suc b)",
            "c-by-rw a b e t = let u : T b = rw e at t in ",
            "c-entered : (n : ℕ) → T n → ℕ → ℕ → T (suc n)",
            "c-entered n p k = let u : T n = p in let p : ℕ = k in ",
            "c-hidden : (n : ℕ) → T n → ℕ → T (suc n)",
            "c-hidden n p k = let u : T n = p in let p : ℕ = k in ",
            "c-of-a-pair : (n : ℕ) → T n × ℕ → T (suc n)",
            "c-of-a-pair n = λ (x, y). ",
            "carried-under-a-binder",
            "entered : (n : ℕ) → T n → ℕ → T n",
            "entered n t = let u : T n = t in ",
            "entered",
            "escaped",
            "f t",
            "f u",
            "f u",
            "g u w",
            "hidden : (a : ℕ) → T a → ℕ → T a",
            "hidden a p k = let u : T a = p in let p : ℕ = k in ",
            "in-a-codomain",
            "keep _ a",
            "listed : (a b : ℕ) → a ≡ b → T a → T b",
            "listed a b e t = let u : T b = rw e at t in ",
            "long a-long-name-for-an-argument another-long-name-for-one k t",
            "long",
            "mk _ t",
            "mod _ (P : Type 0) (e : P ↔ {it}) where\n  idle{it} : {it}\n  idle{it} = simp e\n\n  left{it} : P\n  left{it} = simp e\n\n  deep{it} : Unit {{0}} × (ℕ → {it})\n  deep{it} = simp e\n\n"
            "n t = elim n [ zero ↦ ",
            "of-a-pair : T zero × ℕ → ℕ",
            "of-a-pair = λ (x, y). ",
            "of-constructors : T (suc zero)",
            "of-constructors = ",
            "of-two-dimensions",
            "one-value : (g : L ℕ → L (T zero) → T zero) → T zero",
            "one-value g = let u : L ℕ = nil in let w : L (T zero) = nil in ",
            "p k = let a : Sum ℕ (T zero) = inl p in let b : Sum ℕ ℕ = inl p in let p : ℕ = k in ",
            "r.0 n u",
            "renamed : (n : ℕ) (g : T n → T (suc n)) → T n → T (suc n)",
            "renamed n g t = let f : T n → T (suc n) = g in ",
            "search (let h : T n = search in h)",
            "search (let h : T n = search in h)",
            "search (long a-long-name-for-an-argument another-long-name-for-one k t)",
            "search (m0, f k)",
            "search (m0, f u)",
            "search (same a b u)",
            "search (ts, a-text-entered k zero)",
            "search (ts, f x)",
            "search (ts, g k)",
            "search (ts, let h : T (suc k) = search in h)",
            "search (ts, let h : T n = search in h)",
            "search (ts, r.0)",
            "search (ts, rw e at t)",
            "search (ts, tz)",
            "search (ts, under-a-rule k)",
            "search (ts, «escaped» k zero)",
            "search (whole k t)",
            "search keep",
            "search mk",
            "search r.0",
            "search step",
            "search step",
            "search ts",
            "search ts",
            "search ts",
            "search ts",
            "search ts",
            "search ts",
            "search ts",
            "search ts",
            "search u",
            "search wk",
            "search wk",
            "search",
            "search",
            "search",
            "search",
            "search",
            "search",
            "search",
            "search",
            "settles-an-unknown",
            "step _ (step _ t)",
            "step n u",
            "t = ",
            "t = ",
            "t two = ",
            "T two → ℕ → T (suc two)",
            "t",
            "the-next",
            "tr a b c (same a b u) q",
            "ts 0 tz",
            "ts 0 u",
            "ts _ (ts _ t)",
            "ts _ t",
            "ts _ t",
            "ts b (rw e at t)",
            "ts b u",
            "ts k (under-a-rule k)",
            "ts n (f k)",
            "ts n r.0",
            "ts n t",
            "ts n u",
            "ts n x",
            "two-dimensions-in-rw",
            "two-dimensions-listed",
            "u",
            "u",
            "u",
            "under-a-binder",
            "under-a-constructor : T (suc zero)",
            "under-a-constructor = let u : T zero = tz in ",
            "under-a-rule",
            "under-a-term : (r : ((m : ℕ) → T m → T (suc m)) × ℕ) (n : ℕ) → T n → ℕ → T (suc n)",
            "under-a-term r n p k = let u : T n = p in let p : ℕ = k in ",
            "whole k t",
            "whole",
            "wk _",
            "y",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{A : Type 0} → A → Sum A A",
            "{first}"
            "{head}\nabbrev a : (A : Type 0) (x : A) → T (Path A x x)\na A x = {a}\n
            "{n : ℕ} → T n → T (suc (suc n))",
            "{n : ℕ} → T n → T (suc (suc n))",
            "{n : ℕ} → ℕ → W (inl n)",
            "{name} : (f g s : ℕ → ℕ) (a : ℕ) → ((x : ℕ) → f x ≡ g (f (s x))) → g zero ≡ zero → f {at} ≡ zero\n    \
            "{notes:?}"
            "{said} | {}",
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
            "{second}"
            "{}",
            "{}",
            "λ a-text-entered'. ts k (a-text-entered k zero)",
            "λ escaped'. ts k («escaped» k zero)",
            "λ f'. ts n (f x)",
            "λ i. m0 (f k) i",
            "λ i. m0 (f u) i",
            "λ t. ts (suc k) g",
            "λ x. t",
            "λ x. ts n u",
            "λ x. u",
            "λ x. wk _",
            && as_written.contains("write that term in place of the call of `search`"),
            && primed.contains("write that term in place of the call of `search`"),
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
            &["again", "computes", "too-late", "a-hypothesis", "cut-short"],
            &cut[cut.len() - 700..]
            (
            ("a-condition", "proves no side condition for a congruence"),
            ("a-hypothesis", "h n t"),
            ("a-hypothesis", EK::RewriteNoOccurrence, false),
            ("alone", "e"),
            ("alone-by-name", "shut"),
            ("apart", EK::RewriteNoOccurrence, false),
            ("applied", "e b"),
            ("at-a-blank", by_refl),
            ("at-a-term", "shut"),
            ("before-a-term", "shut"),
            ("by-refl", by_refl),
            ("by-rw", EK::NoProofFound, false),
            ("computes", "same n'"),
            ("followed", by_refl),
            ("glue-in-simp", "sq-in-simp"),
            ("idle", "e b"),
            ("last-in-a-row", by_refl),
            ("loop-in-simp", "lp-in-simp"),
            ("more-is-left", EK::NoProofFound, false),
            ("no-equation", "shut"),
            ("no-occurrence", "shut"),
            ("not-closed", "e"),
            ("one", "used no entry of its list: this goal has just one"),
            ("too-late", "between n f t"),
            ("under-a-binder", "never applied `true-imp`"),
            ("unit", ""),
            ("with-a-term", EK::RewriteNoOccurrence, true),
            (c.decls.iter().find(|d| d.name == "two-dimensions-listed")).expect("its report");
            (d.notes.iter().map(|(_, m)| m))
            (d.notes.iter().map(|(_, m)| m.clone())).collect::<Vec<String>>()
            (function.0, function.1),
            (names.iter())
            (names.iter())
            (notes("a-short-type").iter()).any(|m| m.ends_with("what is left: `Q m`")),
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
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (status, kind),
            (Status::Rejected, Some(EK::ConstructorOfWrongType)),
            (Status::Rejected, Some(EK::ExpectedFunctionType)),
            (Status::Rejected, Some(EK::RewriteIntoPretype)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence))
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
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
            .collect();
            .collect();
            .collect();
            .collect();
            .count();
            .decls
            .expect("a report");
            .filter(|m| m.contains("what is left"))
            .filter(|m| m.contains("what is left"))
            .filter(|m| m.contains("what is left"))
            .filter(|m| m.contains("what is left"))
            .find(|d| d.name == "listed")
            .iter()
            .map(|e| e.name.as_str())
            2,
            [
            [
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
            admitted(c, &[n]);
            admitted(c, &[n]);
            admitted(c, &[n]);
            admitted(c, &names);
            admitted(c, &names);
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(!said.contains("unfolding"), "{n}: {said}");
            assert!(d.notes.iter().any(told), "{n}: {:?}", d.notes);
            assert!(d.notes.iter().any(|it| offered(&it.1)), "{:?}", d.notes);
            assert!(said.contains("by a rule of thumb"), "{n}: {said}");
            assert!(said.contains("by a rule of thumb"), "{n}: {said}");
            assert!(said.contains("does not unfold here"), "{n}: {said}");
            assert!(said.contains("is tried at the goal itself"), "{said}");
            assert!(said.contains(words), "{n}: {said}");
            assert!(told, "{n}: {said}");
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!((status, kind), (its_status, its_kind), "{said}\n{it_said}");
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
            assert_eq!(said.contains("`refl` proves"), refl, "{n}: {said}");
            assert_eq!(said.matches(&told).count(), 1, "{n}: {said}");
            assert_eq!(said_of(c, n), "", "{n}");
            assert_eq!(stands, n == "idle", "{n}: {said}");
            assert_eq!(status, Status::Rejected, "{n}: {said}");
            assert_eq!(status, Status::Rejected, "{n}: {said}");
            assert_eq!(verdict(&c, n).0, Status::Rejected, "{n}");
            assert_eq!(verdict(c, n).1, Some(EK::RewriteNoOccurrence), "{n}");
            assert_eq!(verdict(c, n).1, Some(kind), "{n}: {said}");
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
            cut.contains("… [100 more characters]`. ")
            d.notes
            d.notes
            d.notes
            d.notes.iter().any(|(_, m)| m.ends_with(&whole)),
            d.notes.iter().any(|it| it.1.contains("write that term"))
            d.notes.iter().map(|it| it.1.clone()).collect::<String>()
            false,
            false,
            false,
            first.contains("part of what others read: `t`.")
            function.2
            let ((status, kind, said), (its_status, its_kind, it_said)) =
            let (said, told) = (said_of(c, n), format!("`{entry}` states an `↔`"));
            let (status, _, said) = verdict(c, n);
            let (status, _, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, n);
            let (status, kind, said) = verdict(c, name);
            let [note] = notes(name)[..] else {
            let c = check_with(&src, "lib.App", &mut files, CheckOptions::on(stack));
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            let d = c.decls.iter().find(|d| d.name == "it").expect("a report");
            let d = c.decls.iter().find(|d| d.name == n).expect("a report");
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("a report");
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let files = [("lib.Rules".to_string(), rules.to_string())];
            let mut files = MemoryModules(files.into_iter().collect());
            let note =
            let offered = |note: &String| {
            let said = said_of(c, n);
            let said = said_of(c, n);
            let said = |words: &str| d.notes.iter().any(|(_, note)| note.contains(words));
            let src = format!(
            let stands = verdict(c, n).0 == Status::Admitted;
            let told = said.contains(note) && said.is_empty() == note.is_empty();
            let told = |(_, note): &(_, String)| note.contains("does not unfold here");
            note.unwrap_or_else(|| panic!("{name}: {:?}", d.notes))
            notes("a-short-type")
            notes("as-it-is-left")
            notes("by-rw")
            notes("by-rw").iter().any(|m| m == left),
            notes("made-unit")
            notes("made-unit").iter().any(|m| m == left),
            notes("one-refusal-in-the-inner-form-and-one-beside-it")
            notes("said-once")
            notes("said-once").iter().any(|m| m == left),
            notes.iter().any(|(_, m)| m.contains("part of what others read: `p`.")
            of_the_kind,
            of_the_kind,
            of_the_kind,
            panic!("{:?}", notes("again"))
            panic!("{:?}", notes("cut-short"))
            said("others read: `implicitly t`.")
            said.contains("`ss` short of its fields or dimensions is a cube of 2 dimensions"),
            said.contains("side condition") || said.contains("nothing supplies"),
            said_of(c, "by-the-closed") + &said_of(c, "by-the-other"),
            second.contains("part of what others read: `again k t`.")
            src += &declaration.replace("CALL", &call(k));
            src += &format!("abbrev {signature}\n{clause}{}\n\n", call(k));
            src.push('\n');
            Status::Rejected
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            use crate::session::{CheckOptions, MemoryModules, check_with};
            verdict(c, "one-refusal-in-the-inner-form-and-one-beside-it").0,
            verdict(c, "said-once").2
            verdict(c, "said-once").2.contains(what_is_left),
            };
            };
         abbrev b : B\nb = record { it = base }\n\n",
        "abbrev it : (q : ℕ × ℕ) → T q.0 → T (suc q.0)\nit = λ (x, y) t. search implicitly\n";
        "abbrev One : Type 0\nOne = Unit\n\nabbrev Below : ℕ → ℕ → Type 0\nBelow m zero = ℕ\nBelow zero (suc n) = One\nBelow (suc m) (suc n) = Below m n\n
        "axiom a-name-of-some-thirty-letters-or-so : ℕ → ℕ
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\nrecord B : Type 0 where\n  it : S\n\n\
        "mod _ (A C D : Type 0) (P Q : A → Type 0) (e : C → (n : A) → P n ↔ Q n) (cd : C ↔ D) where
        "One → ".repeat(10),
        "{as_written}"
        "{CONGRUENCES}{UNIT_LAWS}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{CONGRUENCES}{}",
        "{primed}"
        "{said}"
        "{UNIT_LAWS}{}",
        "{UNIT_LAWS}{}",
        "{UNIT_LAWS}{}",
        "{UNIT_LAWS}{}",
        "{UNIT_LAWS}{}",
        "{UNIT_LAWS}{}",
        "{UNIT_LAWS}{}",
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
        );
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .map(|(.., proof, offered)| (proof.to_string(), *offered))
        .map(|(signature, ..)| signature.split(' ').next().expect("a name"))
        .replace("CHAIN-P", &chain("P a"))
        .replace("CHAIN-Q", &chain("Q a"))
        .replace("DEEP-R", &deep("R"))
        .replace("DEEP-R'", &deep("R'"))
        .unwrap_or_else(|| panic!("no report for {n}: {:?}", c.stopped));
        // (`rw` wants the path's type determined before it searches: bare, the parameter is not, as a function's implicit argument is not)
        // (a member counts to its set)
        // (a recursive call that is written in the list)
        // (and no note advises to take it out of the list)
        // (the constructor waits for its type, which the application asks for first)
        // (told by the goal alone. `a` and `b` have one value at two types, and the proof names neither.)
        // a `let` that gives a function another name
        // a `let` whose value is a `rw … at`
        // a `let` whose value names a variable that a later binder hides
        // a component of a variable that the text does not name
        // A listed path constructor's head is a λ over its field and then over its dimension, so it carries the field's proof under a binder.
        // a premise that settles an unknown of its rule
        // a proof in which no hypothesis stands is shown as it reads back
        // a recursive call: the whole proof,
        // A refusal in a nest of such forms gets the innermost's note alone.
        // a rule that a `let` bound to a λ
        // a square is not called a line, and the refusal says what to list
        // A text there is not offered. The λ's name keeps off its words,
        // a tuple pattern of a λ
        // A type that is shorter than the words for it is printed.
        // a variable that a later binder hides,
        // an entry in which a `search` stands, which is the proof that that one found: as a premise's proof,
        // an entry that a message would cut short is shown whole
        // an escaped one too
        // and a premise's
        // and a text stays as it is
        // and as the whole body of a goal that was entered
        // as the whole proof,
        // No type twice: the error itself shows this one whole, as the one expected, and it is longer than the words for it.
        // such a hypothesis written in the list
        // two hypotheses of two types and one value
        // Two refusals in one pair. The first lies in the inner form's last argument, and has that form's note. The second lies in the outer form's alone: so the outer form notes too.
        // under a declared lemma
        // under a listed constructor
        // under a listed constructor and a λ that the search itself makes
        // under a listed constructor, the three kinds of value that cannot be written: the kernel's syntax,
        // under a listed term that is no variable and no definition
        // under a rule: the premise's proof is written so too
        // under a λ that the search itself makes
        // under a λ that the search makes, what reads back stands at its depth
        // What can be written is shown as it reads back: a projection; a `let`'s variable applied, which is its value applied;
        // What reads back is moved as it goes,
        // Where the inner form is refused itself (the first `rw` has left it nothing to rewrite), it has checked no last argument and noted nothing: the form around it shows the goal in
        // which the inner one found no occurrence.
        // Written under `λ t`, the inner `search` would take `t`, and the search took `g`
        ["primed", "as-written"].map(|name| {
        ["projected", "built", "public"].map(|name| {
        ] {
        ] {
        ] {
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
        admitted(&c, &["idleSeen", "leftSeen", "deepSeen"]);
        admitted(c, &["a-domain"]);
        admitted(c, &["a-side-condition", "by-search", "with-a-premise"])
        admitted(c, &["as-it-is-left"]);
        admitted(c, &["beside-a-path", "turned"]);
        admitted(c, &["both-shown"]);
        admitted(c, &["by-a-set", "turned", "by-the-closed", "by-the-other"]);
        admitted(c, &["comm"]);
        admitted(c, &["listed"]);
        admitted(c, &["near"]);
        admitted(c, &["no-iff", "opened", "negation", "plain", "variable"])
        admitted(c, &["one", "is-the-loop", "truncated"]);
        admitted(c, &["one-type", "last", "first"]);
        admitted(c, &["one-type"]);
        admitted(c, &["pq", "sealed-lemma", "as-a-fact"]);
        admitted(c, &["takes"]);
        admitted(c, &["the-last"]);
        admitted(c, &["up", "down", "wrap-iff", "declared"])
        admitted(c, &["up", "down"]);
        admitted(c, &["with-the-lemma", "by-search", "written"]);
        admitted(c, &["written-out"]);
        admitted(c, &names)
        antt_terms::with_large_stack(move |stack| {
        as_written.contains("part of what others read: `ts n t`.")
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
        assert!(!crate::report::is_quoted_whole(&format!("T {deep}")));
        assert!(!said.contains("fits a part"), "{said}");
        assert!(!said.contains("write its level arguments"), "{said}");
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(d.notes.is_empty(), "{:?}", d.notes);
        assert!(d.notes.iter().any(|(_, m)| cut(m)), "{:?}", d.notes);
        assert!(said.contains("3 rounds in a row"), "{said}");
        assert!(said.contains("`pair` fits a part"), "{said}");
        assert!(said.contains("is a bare variable"), "{said}");
        assert!(said.contains("never applied `not`"), "{said}");
        assert!(said.contains("nothing supplies that argument"), "{said}");
        assert!(said.contains("read as a pair"), "{said}");
        assert!(said.contains("undo one another"), "{said}");
        assert!(said.contains("undo one another"), "{said}");
        assert!(said.contains("write its level arguments"), "{said}");
        assert!(whole.contains("and list the lemma"), "{whole}");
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
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(listed, ["a", "b", "q", "p"]);
        assert_eq!(of_the_kind.len(), 1, "{:?}", d.notes);
        assert_eq!(status, Status::Admitted, "{n}: {said}");
        assert_eq!(status, Status::Rejected, "{said}");
        assert_eq!(verdict(c, "a-nest").0, Status::Rejected);
        assert_eq!(verdict(c, "a-short-type").0, Status::Rejected);
        assert_eq!(verdict(c, "by-rw").0, Status::Rejected);
        assert_eq!(verdict(c, "dropped").0, Status::Rejected);
        assert_eq!(verdict(c, "far").1, Some(EK::RewriteNoOccurrence));
        assert_eq!(verdict(c, "long").0, Status::Rejected);
        assert_eq!(verdict(c, "said-once").0, Status::Rejected);
        axiom fold : (a : ℕ) → P a ↔ H zero a\naxiom not : (e a : ℕ) → (H e a → ⊥) ↔ Never e a\n\n\
        axiom pair : (e a : ℕ) → P e → (H e a → H e (suc a)) ↔ Never e a\n\n\
        d.status,
        false => cases[k].2.to_string(),
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
        for (constructor, lemma) in [
        for (k, (_, declaration, ..)) in cases.iter().enumerate() {
        for (k, (signature, clause, ..)) in cases.iter().enumerate() {
        for (n, entry) in [
        for (n, kind, refl) in [
        for (n, note) in [
        for (n, words) in [
        for (name, shown) in [
        for (name, shown) in ["a", "b", "c"].into_iter().zip(shown) {
        for n in [
        for n in ["a-domain", "a-field", "a-family"] {
        for n in ["alone", "nothing-beneath", "not-listed", "the-wrong-one"] {
        for n in ["beside-a-tower", "beside-a-flat-tower"] {
        for n in ["curried", "in-a-pair", "bare"] {
        for n in ["grows", "grows-beneath-itself"] {
        for n in ["grows", "grows-in-a-later-field", "grows-in-a-domain"] {
        for n in ["idleShut", "leftShut", "deepShut"] {
        for n in ["not-converse", "three-fields"] {
        for n in ["repeated", "a-call", "a-constant", "escaping"] {
        for n in ["serves", "serves-applied"] {
        for n in ["shut", "does-nothing"] {
        for n in ["two", "in-the-match", "below", "idle", "not-made"] {
        for n in ["whole", "a-call"] {
        for name in [
        format!(
        format!("(a-name-of-some-thirty-letters-or-so {inner})")
        let (_, _, said) = verdict(c, "two-dimensions-listed");
        let (status, _, said) = verdict(c, n);
        let (status, kind, _) = verdict(c, "the-inner-form-is-refused-itself");
        let (status, kind, said) = verdict(c, "a-ring");
        let (status, kind, said) = verdict(c, "a-ring");
        let (status, kind, said) = verdict(c, "alone");
        let (status, kind, said) = verdict(c, "asked");
        let (status, kind, said) = verdict(c, "at-one-level");
        let (status, kind, said) = verdict(c, "bare");
        let (status, kind, said) = verdict(c, "bare-with-a-parameter-in-rw");
        let (status, kind, said) = verdict(c, "interval");
        let (status, kind, said) = verdict(c, "made-unit");
        let (status, kind, said) = verdict(c, "no-unit");
        let (status, kind, said) = verdict(c, "not-proved");
        let (status, kind, said) = verdict(c, "not-the-same");
        let (status, kind, said) = verdict(c, "same");
        let (status, kind, said) = verdict(c, "two-dimensions-against-a-type-not-yet-determined");
        let (status, kind, said) = verdict(c, "two-types");
        let (status, kind, said) = verdict(c, "two-types");
        let (status, kind, said) = verdict(c, "unproved");
        let (status, kind, said) = verdict(c, "with-a-path");
        let [a, b, c] = proofs;
        let [cut] = notes("cut-short")[..] else {
        let [first, second] = notes("again")[..] else {
        let at = format!("{}a{}", "(s ".repeat(rounds), ")".repeat(rounds));
        let by_refl = "used no entry of its list: `refl` proves this goal as it stands";
        let c = check_with(&src, "lib.App", &mut files, CheckOptions::on(stack));
        let c = check_with(src, "lib.App", &mut files, CheckOptions::on(stack));
        let c = check_with(src, "lib.App", &mut none, CheckOptions::on(stack));
        let cut = |m: &String| m.len() < 500 && m.ends_with("shows it as a goal, computed)");
        let d = (c.decls.iter().find(|d| d.name == "as-a-fact")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "dropped")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == "longer")).expect("a report");
        let d = c
        let d = c.decls.iter().find(|d| d.name == "long").expect("a report");
        let d = |n: &str| c.decls.iter().find(|d| d.name == n).expect("a report");
        let files = [("lib.Other".to_string(), other.to_string())];
        let function = verdict(c, "a-function-of-that-signature-in-rw");
        let left = "`rw` rewrote the goal; its last argument is checked against what is left: `f m ≡ f (suc m)`";
        let left = "`rw` rewrote the goal; its last argument is checked against what is left: the type that the error shows as expected";
        let left = "`simp` rewrote the goal; its last argument is checked against what is left: `Unit {0} × Q m`";
        let listed =
        let listed: Vec<&str> = (d("lists").goals[0].context.iter())
        let mut files = MemoryModules([("lib.Other".into(), other.into())].into_iter().collect());
        let mut files = MemoryModules(files.into_iter().collect());
        let mut none = MemoryModules(Default::default());
        let mut src = pre.to_string();
        let mut src = pre.to_string();
        let names = names.clone();
        let names = names.clone();
        let notes = &d("takes").notes;
        let notes = |n: &str| {
        let notes = |name: &str| -> Vec<&String> {
        let of_the_kind = (notes("one-refusal-in-the-inner-form-and-one-beside-it").iter())
        let of_the_kind: Vec<&String> = (d.notes.iter().map(|(_, m)| m))
        let of_the_kind: Vec<String> = (notes("a-nest").into_iter())
        let of_the_kind: Vec<String> = (notes("the-inner-form-is-refused-itself").into_iter())
        let said = format!("{:?}", t.notes);
        let said = format!("{:?}", u.notes);
        let said = said_of(c, "t");
        let said = |words: &str| d.notes.iter().any(|(_, note)| note.contains(words));
        let t = c.decls.last().expect("t");
        let text = |body: &str| format!("{pre}abbrev it : {signature}\nit {before}{body}{after}\n");
        let u = c.decls.iter().find(|d| d.name == "u").expect("u");
        let what_is_left = "`Path ℕ (f m + f m + f m) (f (suc m) + f (suc m) + f (suc m))`";
        let whole = format!("what is left: `T {deep}`");
        let whole = listed.errors[0].words();
        numeral(10),
        numeral(11)
        primed.contains("part of what others read: `ts lib t`.")
        r#"abbrev t : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Dec (Q a) → Dec (P a)
        r#"abbrev twice : ℕ → ℕ
        r#"mod _ (P : ℕ → Type 0) (B : Type 1) (a : ℕ) where
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (P' : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (e' : (n : ℕ) → P n ↔ P' n) (a : ℕ) where
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a b : ℕ) (c : (X Z Y : Type 0) → (X ↔ Y) → (Z ↔ Y) → ((X ⊎ Z) ↔ (Y ⊎ Y))) where
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a : ℕ) where
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a : ℕ) where
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a b : ℕ) where
        r#"mod _ (P U : ℕ → Type 0) (R : Type 0) (f : ℕ → ℕ) (a : ℕ) (u : (n : ℕ) → U n) (e : (n : ℕ) → f (suc n) ≡ n) where
        r#"mod _ (P U : ℕ → Type 0) (R S : Type 0) (a : ℕ) (u : (n : ℕ) → U n) where
        r#"mod _ (P U : ℕ → Type 0) (W : ℕ → ℕ → Type 0) (R : Type 0) (a : ℕ) (u : (n : ℕ) → U n) (w : (m n : ℕ) → U m → W m n) where
        r#"no-unit : (R S : Type 0) → S → S × R
        r#"phantom {ℓ ℓ''} : {X : Type ℓ} → (Unit {0} × X) ↔ X
        r#"Q : ℕ → Type 0
        r#"t1 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
        said.contains("read: `lib.Rules.any (A × A)`.") && said.contains("write that term"),
        src
        src
        src += &format!(
        src += &format!(
        t : P zero → P (suc zero)\nt = simp (fold, not) tt\n";
        true => format!("({})", shown[k].0),
        u : P zero → P (suc zero)\nu = simp (fold, pair) tt\n\n\
        use crate::session::{CheckOptions, MemoryModules, check_with};
        use crate::session::{CheckOptions, MemoryModules, check_with};
        use crate::session::{CheckOptions, MemoryModules, check_with};
        with(&text(&format!("({shown})")), |c| admitted(c, &["it"]));
        with(&text(&|k| cases[k].2.to_string()), move |c| {
        with(&text(&|k| cases[k].2.to_string()), move |c| {
        with(&text(call), move |c| {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
    (
    (all-and : (p q : A → Type 0) → ((x : A) → p x × q x) ↔ (((x : A) → p x) × ((x : A) → q x)))
    (all-and : (p q : A → Type 0) → ((x : A) → p x × q x) ↔ (((x : A) → p x) × ((x : A) → q x))) where
    (alone-first : (p : A → Type 0) → ((p ≡ p) × ((x : A) → p x)) ↔ S) where
    (alone-last : (p : A → Type 0) → (((x : A) → p x) × (p ≡ p)) ↔ S)
    (at-a-call : (p : A → Type 0) → ((x : A) → p (g x)) ↔ S)
    (at-a-constant : (p : A → Type 0) → ((x : A) → p a) ↔ S)
    (at-nil : len nil ≡ zero) (at-cons : (x : ℕ) (xs : L) → len (cons x xs) ≡ suc (len xs))
    (by-a-path : (f : A → A) → T (λ x. g (f x)) ≡ g (T f)) where
    (diagonal : (r : A → A → Type 0) → ((x : A) → r x x) ↔ S)
    (escapes : (p : A → Type 0) → ((x y : A) → p x) ↔ S) where
    (ex-eq : (f : A → A) (p : A → Type 0) → ((b : A) × ((a : A) × (f a ≡ b)) × p b) ↔ ((a : A) × p (f a)))
    (law : (X : Type 0) (p : A → X) → ((x : A) → Q X X (p x) (p x)) ↔ S)
    (turn : (r : A → A → Type 0) → ((x y : A) → r y x) ↔ S)
    (twice : (p : A → Type 0) → ((x : A) → p x × p x) ↔ ((x : A) → p x))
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
    // (a blank that the print leaves out is not explained)
    // (a name, its declaration with `CALL` for the call, the call, the proof as it is to be shown, and whether it is offered)
    // (a signature, the clause before the call and after it, the call, and the proof as it is shown)
    // (a signature, the clause up to the call, the call, and the proof as it is to be printed)
    ] {
    ];
    ];
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert_eq!(offered, [false, false, true]);
    assert_eq!(printed, wanted);
    assert_eq!(shown, wanted);
    at : B → Glued
    back : (Neg a → Q a) → Pos a → P a
    back h = simp (c, d) h
    box : X → Box
    for (name, rounds) in [("near", 7), ("far", 8)] {
    for (signature, before, after, call, shown) in [
    for it in ["Shut", "Seen"] {
    for n in names {
    forth : (Pos a → P a) → Neg a → Q a
    forth h = simp (c, d) at h
    glued : (x y : B) → at x ≡ at y
    in' : X → Glued
    let [primed, as_written] = antt_terms::with_large_stack(move |stack| {
    let all = errors.chain(d.notes.iter().map(|it| it.1.clone()));
    let cases = [
    let cases = [
    let chain = |t: &str| format!("{}{t}", "R ∨₁ ".repeat(16));
    let d = (c.decls.iter().find(|d| d.name == n))
    let d = c.decls.iter().find(|d| d.name == n).expect("declared");
    let deep = (0..40).fold("x".to_string(), |inner, _| {
    let deep = |t: &str| format!("{}{t}{}", "∥ ".repeat(10), " ∥₁".repeat(10));
    let errors = d.errors.iter().map(|e| e.message.to_string());
    let first = d.errors.first();
    let head = "data Empty : Type 0 where\n\ndata Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\naxiom T : Type 0 → Type 0\naxiom t : (A : Type 0) → T A\n";
    let left_out =
    let long = "x".repeat(4_100);
    let mut src = format!("from lib.Other use Shut, Seen\n{BASE}");
    let mut src = String::from(
    let names: Vec<&str> = (cases.iter())
    let names: Vec<&str> = cases.iter().map(|(name, ..)| *name).collect();
    let note = move |proof: &'static str| {
    let numeral = |n| (0..n).fold("zero".to_string(), |t, _| format!("suc ({t})"));
    let offered = antt_terms::with_large_stack(move |stack| {
    let other = "pub record R (A : Type 0) : Type 0 where\n  shut : A\n  pub seen : A\n\n\
    let other = "pub record Shut : Type 0 where\n  it : Unit {0}\n\npub record Seen : Type 0 where\n  pub it : Unit {0}\n";
    let pre = r#"data T : ℕ → Type 0 where
    let pre = r#"data T : ℕ → Type 0 where
    let pre = r#"data T : ℕ → Type 0 where
    let printed = {
    let rules = "pub data T (A : Type 0) : Type 0 where\n  t : T A\n\npub any : (A : Type 0) → T A\nany A = t\n\npub ruleset all = (any)\n";
    let said = note("search all");
    let shown = ["t (Path A x x)", "λ i. box (p i)", "elim e as (λ x. A) [ ]"];
    let shown = {
    let src =
    let src = "axiom P : ℕ → Type 0\naxiom H : ℕ → ℕ → Type 0\naxiom Never : ℕ → ℕ → Type 0\n\
    let src = "axiom T : ℕ → Type 0
    let src = "data C : Type 0 where
    let src = "from lib.Other use R, At, On\n
    let src = "mod _ (k : ℕ → ℕ → ℕ → ℕ) (i : 𝕀) (p q : zero ≡ zero) (e : (x y : ℕ) → k (p i) x y ≡ k (q i) y x) (T : ℕ → ℕ → Type 0) (a b : ℕ) where
    let src = "record R {ℓ} : Type ℓ where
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
    let src = format!("{BASE}{src}");
    let src = format!("{src}\nabbrev cut-short : T zero → T zero\ncut-short {long} = search\n");
    let src = r#"abbrev imp-unit : (A : Type 0) → A ↔ (Unit {0} → A)
    let src = r#"abbrev pred : ℕ → ℕ
    let src = r#"abbrev pred : ℕ → ℕ
    let src = r#"abbrev pred : ℕ → ℕ
    let src = r#"abbrev Same : Type 0 → Type 0
    let src = r#"abbrev Sub : (ℕ → Type 0) → (ℕ → Type 0) → Type 0
    let src = r#"abbrev t : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → P a
    let src = r#"all-and {ℓ ℓ' κ} : {A : Type ℓ} {p : A → Type ℓ'} {q : A → Type κ} → ((x : A) → p x × q x) ↔ (((x : A) → p x) × ((x : A) → q x))
    let src = r#"and-unit : (A : Type 0) → (A × Unit {0}) ↔ A
    let src = r#"curry : {A B C : Type 0} → (A × B → C) ↔ (A → B → C)
    let src = r#"data H : Type 0 where
    let src = r#"data IP : ℕ → Type 0 where
    let src = r#"data Pt : ℕ → Type 0 where
    let src = r#"data Q {ℓ} (A : Type ℓ) : Type ℓ where
    let src = r#"data S : Type 0 where
    let src = r#"data T : ℕ → Type 0 where
    let src = r#"data T : ℕ → Type 0 where
    let src = r#"data T : ℕ → Type 0 where
    let src = r#"data Wrap {ℓ} (A : Type ℓ) : Type ℓ where
    let src = r#"data ℕ : Type 0 where
    let src = r#"dbl : ℕ → ℕ
    let src = r#"infixr 2 ◌⊎◌
    let src = r#"interval : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → (i : 𝕀) → P a
    let src = r#"mod _ (A S : Type 0) (P : A → Type 0) (Q : (X Y : Type 0) → X → Y → Type 0) (h : A → A × A)
    let src = r#"mod _ (A S : Type 0) (P : A → Type 0) (R : A → A → Type 0) (g : A → A) (a : A)
    let src = r#"mod _ (A S : Type 0) (P Q : A → Type 0) (R : A → A → Type 0) (B : A → Type 1) (g : A → A) (T : (A → A) → A) (W : A → Type 0)
    let src = r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (g : ℕ → ℕ) (a b : ℕ) (q : g a ≡ b) where
    let src = r#"mod _ (P : ℕ → Type 0) (R S : Type 0) (h s : ℕ → ℕ) (a : ℕ) where
    let src = r#"mod _ (P Q : Type 0) (R R' : Type 0) (p : P) (s : R → (P ↔ Q)) (t : R ↔ R') (c : (X Y : Type 0) (x : X) → (h : X ↔ Y) → ((x ≡ x) ↔ (h.0 x ≡ h.0 x))) where
    let src = r#"mod _ (P Q : ℕ → Type 0) (a : ℕ) (F G : Type 0 → Type 0 → Type 0) where
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a b : ℕ) where
    let src = r#"mod _ (P Q Pos : ℕ → Type 0) (c : (n : ℕ) → Pos n → (P n ↔ Q n)) (a : ℕ) where
    let src = r#"mod _ (P Q S : ℕ → Type 0) (a : ℕ) where
    let src = r#"mod _ (U : ℕ → Type 0) (a : ℕ) (u : (n : ℕ) → U n) (same : (X : Type 0) → X ↔ X) where
    let src = r#"Pz : ℕ → Type 0
    let src = r#"shut : (P : ℕ → Type 0) (n : ℕ) → P n ↔ P (zero + n)
    let src = r#"under-a-let : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → (ℕ → P a) → Q a
    let src = r#"up : (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) → ((n : ℕ) → Q n) → (n : ℕ) → P n
    let text = |call: &dyn Fn(usize) -> String| {
    let text = |call: &dyn Fn(usize) -> String| {
    let text = |proofs: [&str; 3]| {
    let wanted: Vec<&str> = cases.iter().map(|(.., proof)| *proof).collect();
    let wanted: Vec<(String, bool)> = (cases.iter())
    let written = |k: usize| match shown[k].1 {
    note("lib.Rules.any (A × A)");
    same : (x y : Glued) → x ≡ y
    Vec::from_iter(all).join("\n")
    with(&format!("{pre}{left_out}"), |c| {
    with(&src, move |c| {
    with(&src, |c| admitted(c, &["after-it", "before-it", "nested"]));
    with(&src, |c| admitted(c, &["back", "forth", "turned"]));
    with(&src, |c| admitted(c, &["by-a-path"]));
    with(&src, |c| admitted(c, &["t", "computes"]));
    with(&src, |c| admitted(c, &["ten"]));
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
    with(&text(&written), move |c| admitted(c, &names));
    with(&text(&|k| format!("({})", printed[k])), move |c| {
    with(&text(["search t", "search", "search"]), move |c| {
    with(&text(shown), |c| admitted(c, &["a", "b", "c"]));
    with(src, |c| admitted(c, &["clean", "twice", "both"]));
    with(src, |c| admitted(c, &["first", "last"]));
    with(src, |c| admitted(c, &["kept", "both", "there"]));
    with(src, |c| admitted(c, &["levels"]));
    with(src, |c| admitted(c, &["one", "three", "forth"]));
    with(src, |c| admitted(c, &["path-then-iff", "iff-then-path"]));
    with(src, |c| admitted(c, &["shown"]));
    with(src, |c| admitted(c, &["t", "computes"]));
    with(src, |c| admitted(c, &["t"]));
    with(src, |c| admitted(c, &["under-a-let"]));
    with(src, |c| admitted(c, &["up", "down"]));
    with(src, |c| admitted(c, &["whole", "opened"]));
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
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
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
  -- "there is an n with U n and P n", where a fact proves U n
  -- `ℕ` stays, though `twice` ends in it
  -- a hypothesis is not rewritten by the fact that it is itself
  -- a hypothesis of the context is a congruence too
  -- a last field that is a record type in the text stays one field
  -- a plain function is no lemma: `S` stays
  -- an argument of a family is no type place
  -- at the level of what the fact proves
  -- beneath and above what needs no lemma
  -- each side of the goal stands at a domain and at a codomain
  -- in a round by paths
  -- in another order than they are bound in
  -- its own premise is a side condition, which the other fact proves
  -- met again, it must stand for the same
  -- nor mention it
  -- one congruence beneath another, through a call that stands for the two formers
  -- the `↔` first: only what it leaves holds `_ + zero`
  -- the domain is rewritten too, and the proof of the side condition is the variable at the domain AS IT STOOD
  -- the instance names the bound variable
  -- the instance names the variable that the record type binds
  -- the last field is one all the same
  -- the path first: `P (a + zero)` is `P a` before `e` fits... and `e` fits it as it is too
  -- the proof names the variable that the goal binds
  -- the rounds by paths are all that there are
  -- the variable that the walk has gone under proves it
  -- this one has a single level for both sides
  -- turned round, it is the same congruence
  -- under a field that the tail mentions
  -- under two binders, of which each variable is applied to one
  -- what stands there need not be a call at the variable
  -- what the tail becomes is a record type, whose fields take the tail's place
  -- where nothing is rewritten under a hypothesis, its two sides are one
  -- with no lemma about the call, it is opened
  -- without a law that takes `Unit` away it stays
  [] : List
  [] : List A
  a : S
  a-call : S → (x : A) → P (g x)
  a-call h = simp at-a-call h
  a-codomain : ((n : ℕ) → Q n) → (n : ℕ) → P n
  a-codomain h = simp e h
  a-condition : (d : Dec (P a)) → ∥ P' a ∥₁ → ∥ P a ∥₁
  a-condition d h = simp (e', decided, d) h
  a-constant : S → (x : A) → P a
  a-constant h = simp at-a-constant h
  a-domain : (D : P a → Type 0) → ((p : P a) → D p) → (p : P a) → D p
  a-domain : (Q a → R) → P a → R
  a-domain : R → U a → R
  a-domain D h = simp e h
  a-domain h = simp (u, true-imp) h
  a-domain h = simp e h
  a-family : (F : Type 0 → Type 0) → F (Q a) → F (P a)
  a-family F h = simp e h
  a-field : (D : P a → Type 0) → (p : P a) × D p → (p : P a) × D p
  a-field : P a → U a × P a
  a-field D h = simp e h
  a-field h = simp (u, true-and) h
  a-hypothesis : P a → Q a
  a-hypothesis : Pos a → Q a → P a
  a-hypothesis : zero + f a ≡ f a → zero + f a ≡ f a
  a-hypothesis h = simp e at h
  a-hypothesis p = simp e at p
  a-hypothesis p q = simp c q
  a-negation : ¬ Q a → ¬ P a
  a-negation h = simp e h
  a-nest : (m : ℕ) → Q m → IP (suc (m + zero)) × P (m + zero)
  a-nest m q = rw +-zero (simp (e, ip) (ip m, q))
  a-path : W (g (g (T (λ x. x)))) → W (T (λ x. g (g x)))
  a-path h = simp by-a-path h
  a-premise : (step : a ≡ b → f zero ≡ g zero) → f zero ≡ g zero
  a-premise step = search glue
  a-ring : Q a → P a
  a-ring : ∥ Q a ∥₁ → ∥ P a ∥₁
  a-ring q = simp (e, ← e) q
  a-ring q = simp (e, ← e, trunc) q
  a-short-type : (m : ℕ) → Q zero → Q (m + zero)
  a-short-type m q = rw +-zero q
  a-side : P a ↔ Q a
  a-side : ∥ P a ∥₁ ↔ ∥ Q a ∥₁
  a-side = simp (e, trunc) ↔-refl
  a-side = simp e ↔-refl
  a-side-condition : f (suc (suc zero)) ≡ g (g (f zero))
  a-side-condition : f zero ≡ g zero
  a-side-condition = simp (step, inr, even-zero) refl
  a-side-condition = simp (step, pos) refl
  a0 : ℕ → H
  ab : (n : ℕ) → a0 n ≡ b0 n
  abbrev built : On A S a
  abbrev projected : At A P (f a)
  abbrev public : P (f a).seen
  after-it : ∥ Q a ∥₁ → ∥ P a ∥₁
  after-it h = simp (e, trunc, low) h
  again : ((x : A) → P x) → (x : A) → P x × P x
  again h = simp twice h
  all-cons : (x : A) (xs : List A) → P x → All P xs → All P (x ∷ xs)
  all-nil : All P []
  alone : Q a → P a
  alone : ∥ P a ∥₁ → ∥ P a ∥₁
  alone h = simp trunc h
  alone q = rw e q
  alone-by-name : Q a → P a
  alone-by-name q = rw shut q
  another-term : (e : (n k : ℕ) → h (n + k) ≡ h (s n + k)) → h (a + a) ≡ h (a + a)
  another-term e = simp e refl
  apart : f a ≡ a
  apart = simp e
  applied : P a → Q b
  applied h = rw (e b, p) at h
  as-a-fact : (W : ℕ → Type 0) → W (g a) → W (f a)
  as-a-fact W h = simp (c, pq) h
  as-it-is-left : (m : ℕ) → Q m → IP (suc m) × P m
  as-it-is-left m q = simp (e, ip) (tt, q)
  at-a-blank : zero + f a ≡ f a
  at-a-blank = simp (e _)
  at-a-term : P a → Q b
  at-a-term h = rw (shut, p) at h
  at-another-level : c ≡ d
  at-another-level : S ⊎ T
  at-another-level = search glue
  at-another-level = search inr
  at-one-level : ∥ Q a ∥₁ → ∥ P a ∥₁
  at-one-level h = simp (e, level) h
  at-two-instances : (S ⊎ R) ⊎ T
  at-two-instances = search (inl, inr)
  b0 : ℕ → H
  back : CHAIN-Q → CHAIN-P
  back h = simp (e, trunc, sum) h
  bare : Some ((x : ℕ) × f x ≡ f a)
  bare : Unit {0} → U a
  bare = simp (hit, curry) tt
  bare h = simp (same, u) h
  base : C
  base : Circle
  base : Circle
  base : S
  before-a-term : Q b → P a
  before-a-term q = rw (p, shut) q
  before-it : ∥ Q a ∥₁ → ∥ P a ∥₁
  before-it h = simp (e, low, trunc) h
  between : ((n : ℕ) → ¬ ∥ (Q n → R) × Dec (Q a) ∥₁) → (n : ℕ) → ¬ ∥ (P n → R) × Dec (P a) ∥₁
  between h = simp (e, trunc, dec) h
  both : (Q a → Q b) → P a → P b
  both : D × (n : A) × Q n → C × (n : A) × P n
  both h = simp (e, cd) h
  both h = simp e h
  both-forth : (P a → P b) → Q a → Q b
  both-forth h = simp e at h
  both-shown : (c : (X Y : Type 0) → (X ↔ Y) → (F X Y ↔ G X Y)) (pq : P a ↔ Q a) → G (P a) (Q a) → F (P a) (Q a)
  both-shown c pq h = simp (c, pq) h
  both-summands : Q a ⊎ Q b → P a ⊎ P b
  both-summands h = simp (e, sum) h
  bound-in-the-goal : (Pos a → Q a) → Pos a → P a
  bound-in-the-goal h = simp c h
  built = search
  by-refl : zero + f a ≡ f a
  by-refl = simp e
  by-rw : (m : ℕ) → f (m + zero) ≡ f (suc m)
  by-rw : R ≡ Unit {0} → R
  by-rw m = rw +-zero refl
  by-rw q = rw q
  by-search : A × (B × C → P) ↔ A × (B → C → P)
  by-search = simp (itself, curry) search
  codomain : P a → Unit {0}
  codomain = simp imp-true tt
  compound : ((x : A) → P (g x)) × ((x : A) → R x x) → (x : A) → P (g x) × R x x
  compound h = simp all-and h
  conditional : P a → W a a × P a
  conditional h = simp (u, w, true-and) h
  constant : ((x : A) → S) × ((x : A) → Q x) → (x : A) → S × Q x
  constant h = simp all-and h
  corner : Sheet
  curried : P ↔ A × B
  curried = simp (e, curry) (λ x. x, λ x. x)
  d : (base ≡ base) → D
  data Box : Type 0 where
  data Glued : Type 0 where
  data Glued : Type 0 where
  decided : Dec (Q a) → Dec (P a)
  decided : {X Y : Type 0} → Dec X → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  decided _ = trunc
  decided h = simp (e, dec) h
  deep : ((n : ℕ) → (Q n → R) × ((m : ℕ) × ¬ Q m)) → (n : ℕ) → (P n → R) × ((m : ℕ) × ¬ P m)
  deep h = simp e h
  deep-forth : ((n : ℕ) → (P n → R) × ((m : ℕ) × ¬ P m)) → (n : ℕ) → (Q n → R) × ((m : ℕ) × ¬ Q m)
  deep-forth h = simp e at h
  dependent : (n : ℕ) × P n → (n : ℕ) × Unit {0} × P n
  dependent h = simp true-and h
  dependent-forth : (n : ℕ) × Unit {0} × P n → (n : ℕ) × P n
  dependent-forth h = simp true-and at h
  dependent-of-four : (n : ℕ) × R × P n → (n : ℕ) × R × Unit {0} × P n
  dependent-of-four h = simp true-and h
  dependent-spliced : (n : ℕ) × R × P n → (n : ℕ) × Unit {0} × R × P n
  dependent-spliced h = simp true-and h
  dependent-spliced-forth : (n : ℕ) × Unit {0} × R × P n → (n : ℕ) × R × P n
  dependent-spliced-forth h = simp true-and at h
  does-nothing : Q a → P a
  does-nothing h = simp (idle, e) h
  domain : P a → Unit {0} → P a
  domain h = simp true-imp h
  down : ((n : ℕ) → Q n ↔ P (g n)) → P b → Q a
  down : ∥ P a ∥₁ → ∥ Q a ∥₁
  down e h = simp (e, q) h
  down h = simp (← e, trunc) h
  e : ℕ
  eq : (n : ℕ) (i : 𝕀) → Q [ i = 0 ↦ mk n | i = 1 ↦ mk zero ]
  escaping : S → (x y : A) → R x y
  escaping h = simp escapes h
  even-step : (n : ℕ) → Even n → Even (suc (suc n))
  even-step : (n : ℕ) → Even n → Even (suc (suc n))
  even-zero : Even zero
  even-zero : Even zero
  exists : ∥ ((n : ℕ) × P n) ∥₁ → ∥ ((n : ℕ) × U n × P n) ∥₁
  exists : ∥ ((n : ℕ) × R × Q n) ∥₁ → ∥ ((n : ℕ) × R × P n) ∥₁
  exists h = simp (e, trunc) h
  exists h = simp (u, true-and, trunc) h
  fields : Q a × R × Q b → P a × R × P b
  fields h = simp e h
  fields-forth : P a × R × P b → Q a × R × Q b
  fields-forth h = simp e at h
  first : P a → Unit {0} × P a
  first : R × P a → Unit {0} × R × P a
  first : S → (P ≡ P) × ((x : A) → P x)
  first : T (k (q i) b a) (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ]) → T (k (p i) a b) (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ])
  first h = simp true-and h
  first h = simp true-and h
  first s = simp alone-first s
  first t = simp e t
  first-forth : Unit {0} × R × P a → R × P a
  first-forth h = simp true-and at h
  fold : (i j : 𝕀) → Sheet [ i = 0 ↦ corner | i = 1 ↦ corner | j = 0 ↦ corner | j = 1 ↦ corner ]
  followed : zero + f a ≡ f a
  followed = first_of (simp e, assumption)
  forth : ((x : A) → P x × Q x) → ((x : A) → P x) × ((x : A) → Q x)
  forth : CHAIN-P → CHAIN-Q
  forth : U a × P a → P a
  forth : Unit {0} × P a → P a
  forth : ∥ P a ∥₁ → ∥ Q a ∥₁
  forth h = simp (e, trunc) at h
  forth h = simp (e, trunc, sum) at h
  forth h = simp (u, true-and) at h
  forth h = simp all-and at h
  forth h = simp true-and at h
  glue : (x y : Q A) → x ≡ y
  glue : (x y : Q A) → x ≡ y
  grows : (g : (n : ℕ) → P n ↔ (P n × Q n)) → Q a → P a
  grows : (g : (n : ℕ) → P n ↔ (P n × Q n)) → ∥ Q a ∥₁ → ∥ P a ∥₁
  grows g q = simp (g, trunc) q
  grows g q = simp g q
  grows-beneath-itself : (g : (n : ℕ) → P n ↔ ∥ P n ∥₁) → ∥ Q a ∥₁ → ∥ P a ∥₁
  grows-beneath-itself g q = simp (g, trunc) q
  grows-in-a-domain : (g : (n : ℕ) → P n ↔ (P n → Q n)) → Q a → P a
  grows-in-a-domain g q = simp g q
  grows-in-a-later-field : (g : (n : ℕ) → P n ↔ (Q n × P n)) → Q a → P a
  grows-in-a-later-field g q = simp g q
  guarded : f (suc (suc (suc (suc zero)))) ≡ g (g (g (g (f zero))))
  guarded = simp (step, pos) refl
  half : ℕ → Halves
  higher : (B : ℕ → Type 2) (b : (n : ℕ) → B n) → Unit {2} × P a → B a × P a
  higher : B → Unit {2} × B
  higher B b h = simp (b, true-imp) h
  higher h = simp true-and h
  hub : (S → Q) → Q
  idle : P b → P a
  idle h = rw (p, e b) h
  iff-then-path : (f : (n : ℕ) → P n ↔ Q (n + zero)) → Q a → P a
  iff-then-path f q = simp (f, +-zero) q
  in-a-codomain : (e : (n : ℕ) → P n ↔ (R → P n)) → R → P a
  in-a-codomain e r = simp e r
  in-a-pair : A × (B × C → P) ↔ A × (B → C → P)
  in-a-pair = simp (itself, curry)
  in-its-block : (x y : Glued) → x ≡ y
  in-its-block : X → Box
  in-its-block x = search box
  in-its-block x y = search same
  inl : A → A ⊎ B
  inl : A → A ⊎ B
  inl : A → Sum A B
  inr : B → A ⊎ B
  inr : B → A ⊎ B
  inr : B → Sum A B
  inside-its-block : (x y : B) → at x ≡ at y
  inside-its-block x y = let p = glued x y in p
  ip : (n : ℕ) → IP (suc n)
  its-own : a ≡ b
  its-own = search glue
  itself : (e : (n : ℕ) → U n ↔ P n) → (n : ℕ) → P n
  itself e = simp (u, e) at u
  kept : C × (n : A) × Q n → C × (n : A) × P n
  kept h = simp e h
  l : a ≡ a
  last : P a → P a × Unit {0}
  last : R × P a → R × P a × Unit {0}
  last : S → ((x : A) → P x) × (P ≡ P)
  last : T (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ]) (k (q i) b a) → T (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ]) (k (p i) a b)
  last h = simp and-true h
  last h = simp and-true h
  last s = simp alone-last s
  last t = simp e t
  last-in-a-row : zero + f a ≡ f a
  last-in-a-row = first_of (rw e, simp e)
  left : R ⊎ S
  left = search inl
  level = trunc
  level {ℓ} : {X Y : Type ℓ} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  level-moves : ∥ Q a ∥₁ → ∥ P a ∥₁
  level-moves h = simp (e, one-level) h
  listed : Pos a → Q a → P a
  listed p q = simp (c, p) q
  local : (F : Type 0 → Type 0) (c : (X Y : Type 0) → (X ↔ Y) → (F X ↔ F Y)) → F (Q a) → F (P a)
  local F c h = simp (e, c) h
  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : base ≡ base
  loop : base ≡ base
  loop : base ≡ base
  low : {X Y : Type 0} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  low = trunc
  m0 : ℕ → n0 ≡ s0
  made-unit : (m : ℕ) → Q m → IP (suc m) × P m
  made-unit m q = simp (e, ip) (ip m, q)
  middle : R × P a → R × Unit {0} × P a
  middle h = simp true-and h
  middle-forth : R × Unit {0} × P a → R × P a
  middle-forth h = simp true-and at h
  mk : (n : ℕ) → T n → E
  mk : One
  mk : ℕ → Blue
  mk : ℕ → Q
  mk : ℕ → Red
  mod _ (Neg : ℕ → Type 0) (d : (n : ℕ) → Pos n ↔ Neg n) where
  more-is-left : U a × P a
  more-is-left = simp (u, true-imp)
  n0 : S
  negation : (n : ¬ R) → (⊥ → P a) → ⊥ → U a
  negation n h = simp (n, ← e) h
  nested : (a : A) × P (g a) → (b : A) × ((a : A) × (g a ≡ b)) × P b
  nested : R × (S × P a) → R × Unit {0} × (S × P a)
  nested : ∥ ∥ ∥ Q a ∥₁ ∥₁ ∥₁ → ∥ ∥ ∥ P a ∥₁ ∥₁ ∥₁
  nested h = simp (e, low, trunc) h
  nested h = simp ex-eq h
  nested h = simp true-and h
  nested-forth : (n : ℕ) × Unit {0} × (S × P n) → (n : ℕ) × (S × P n)
  nested-forth h = simp true-and at h
  nil : L A
  no-equation : Q a → P a
  no-equation q = rw (shut, e) q
  no-field : All Even []
  no-field = search all-nil
  no-iff : U (a + zero) → U a
  no-iff h = simp (+-zero, u) at h
  no-occurrence : P b → Q b
  no-occurrence h = rw (shut, p) at h
  not-closed : P a
  not-closed = rw (p, e)
  not-converse : (e : (n : ℕ) → (P n → Q n) × (S n → P n)) → Q a → P a
  not-converse e q = simp e q
  not-listed : ∥ Q a ∥₁ → ∥ P a ∥₁
  not-listed h = simp e h
  not-proved : (c : (X Y : Type 0) → (X ↔ Y) → (F X Y ↔ G X Y)) → G (P a) (Q a) → F (P a) (Q a)
  not-proved c h = simp c h
  not-the-same : ((x : A) → P x) → (x : A) → P x × Q x
  not-the-same h = simp twice h
  nothing-beneath : ∥ R ∥₁ → ∥ R ∥₁
  nothing-beneath h = simp (e, trunc) h
  of-four : R × S × P a → R × Unit {0} × S × P a
  of-four h = simp true-and h
  of-four-forth : R × Unit {0} × S × P a → R × S × P a
  of-four-forth h = simp true-and at h
  of-the-prelude : (x y : ∥ A ∥₁) → x ≡ y
  of-the-prelude x y = search squash₁
  one : A → One A
  one : Unit {0} × (R → Unit {0})
  one = simp e
  one-end : Seg
  one-level = trunc
  one-level {ℓ} : {X Y : Type ℓ} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  one-refusal-in-the-inner-form-and-one-beside-it : (m : ℕ) → Q m → (IP (suc m) × P m) × Q (m + zero)
  one-refusal-in-the-inner-form-and-one-beside-it m q = rw +-zero (simp (e, ip) (ip m, q), ip m)
  one-summand : R ⊎ Q a → R ⊎ P a
  one-summand h = simp (e, sum) h
  one-type : Q a ⊎ Q a → P a ⊎ P a
  one-type : S → (x : A) → Q (A × A) (A × A) (h x) (h x)
  one-type h = simp (e, c) h
  one-type s = simp law s
  opened : (a : ℕ) (t : ℕ → Type 0) → ((x : ℕ) → E x a → t x) → Sub (single a) t
  opened : (ℕ → P (a + a)) → ℕ → U (twice a)
  opened a t h = simp mem-single h
  opened h = simp (twice, ← e) h
  or : Q a ∨₁ (R ∨₁ Q b) → P a ∨₁ (R ∨₁ P b)
  or h = simp (e, trunc, sum) h
  or-forth : P a ∨₁ (R ∨₁ P b) → Q a ∨₁ (R ∨₁ Q b)
  or-forth h = simp (e, trunc, sum) at h
  other-end : Seg
  over-a-list : All Even (zero ∷ [])
  over-a-list = search (all-cons, all-nil, even-zero)
  p : base ≡ base
  pairs-in-pairs : (((((x : A) → P x) × ((x : A) → Q x)) × ((x : A) → P x)) × ((x : A) → Q x)) × ((x : A) → P x) → (x : A) → (((P x × Q x) × P x) × Q x) × P x
  pairs-in-pairs h = simp all-and h
  path-then-iff : Q a → P (a + zero)
  path-then-iff q = simp (+-zero, e) q
  plain : ((x : A) → P x) × ((x : A) → Q x) → (x : A) → P x × Q x
  plain : (S : Type 0) (f : R → S) → (S → P a) → S → U a
  plain h = simp all-and h
  plain S f h = simp (f, ← e) h
  pos : (n : ℕ) → IsPos (suc n)
  pos : (n : ℕ) → Pos (suc n)
  projected = search
  pt : (n : ℕ) → Pt n
  pt : A → Q A
  pt : A → Q A
  pub it : Unit {ℓ}
  public = search
  qt : (n : ℕ) → Qt n
  r0 : (a : ℕ) → R a a
  repeated : S → (x : A) → R x x
  repeated h = simp diagonal h
  rt : Rt
  s0 : S
  sa : Sq
  said-once : (m : ℕ) → f (m + zero) + f (m + zero) + f (m + zero) ≡ f (suc m) + f (suc m) + f (suc m)
  said-once m = rw +-zero refl
  same : ∥ Q a ∥₁ → ∥ P a ∥₁
  same h = simp (e, c) h
  same-half : (n : ℕ) → half (n + n) ≡ half n
  sb : Sq
  seg : one-end ≡ other-end
  serves : (l : (n : ℕ) → (P n ↔ Q n) → f n ≡ n) → f a ≡ a
  serves l = rw (l, e)
  serves-applied : (l : (n : ℕ) → (P n ↔ Q n) → f n ≡ n) → f a ≡ a
  serves-applied l = rw (l, e a)
  several : R × P a → Unit {0} × R × Unit {0} × P a × Unit {0}
  several h = simp (true-and, and-true) h
  shown : ((v : R) → ((s v).0 p ≡ (s v).0 p)) → (v : R) → (p ≡ p)
  shown h = simp (s, t, c) h
  shut : ℕ × Q (dbl a) → ℕ × P (dbl a)
  shut h = simp (dbl, e) h
  six : len (cons a (cons a (cons a (cons a (cons a (cons a nil)))))) ≡ suc (suc (suc (suc (suc (suc zero)))))
  six = simp (at-cons, at-nil) refl
  some : A → Some A
  sp : sa ≡ sb
  spoke : (s : S) (f : S → Q) (i : 𝕀) → Q [ i = 0 ↦ hub f | i = 1 ↦ f s ]
  sq : sa ≡ sb
  ss : (i j : 𝕀) → Sq [ i = 0 ↦ sp j | i = 1 ↦ sq j | j = 0 ↦ sa | j = 1 ↦ sb ]
  stays : Unit {0} × P a → U a × P a
  stays h = simp (u, true-imp) h
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  the-goal : (n : ℕ) → R → U n
  the-goal : Q a → P a
  the-goal = simp (u, imp-true) tt
  the-goal q = simp e q
  the-inner-form-is-refused-itself : (m : ℕ) → Q m → IP (suc (m + zero)) × P (m + zero)
  the-inner-form-is-refused-itself m q = rw +-zero (rw +-zero (simp (e, ip) (tt, q)))
  the-last : (D : P a → Type 0) → (p : P a) × D p × Q a → (p : P a) × D p × P a
  the-last D h = simp e h
  the-next : (e : (n : ℕ) → P n ↔ P (suc n)) → R → P a
  the-next e r = simp e r
  the-other-way : P a → Q a
  the-other-way p = simp (← e) p
  the-wrong-one : ∥ Q a ∥₁ → ∥ P a ∥₁
  the-wrong-one h = simp (e, dec) h
  there : C × (n : A) × P n → D × (n : A) × Q n
  there h = simp (e, cd) at h
  three-fields : (e : (n : ℕ) → (P n → Q n) × (Q n → P n) × ℕ) → Q a → P a
  three-fields e q = simp e q
  truncated : ∥ Q a ∥₁ → ∥ P a ∥₁
  truncated h = simp (e, trunc) h
  ts : (n : ℕ) → T n → T (suc n)
  ts : (n : ℕ) → T n → T (suc n)
  ts : (n : ℕ) → T n → T (suc n)
  ts : (n : ℕ) → T n → T (suc n)
  ts : (n : ℕ) → T n → T (suc n)
  ts : (n : ℕ) → T n → T (suc n)
  turned : CHAIN-P → CHAIN-Q
  turned : S → (x y : A) → R y x
  turned : ∥ Q a ∥₁ → ∥ P a ∥₁
  turned h = simp (e, ← trunc) h
  turned h = simp (← e, ← trunc, ← sum) h
  turned h = simp turn h
  twice : Unit {0} → (n : ℕ) → P n → Unit {0}
  twice h = simp imp-true h
  two-types : Q a ⊎ Q a → P a ⊎ P b
  two-types : S → (x : A) → Q (A → A) (A × A) (λ y. y) (h x)
  two-types h = simp (e, c) h
  two-types s = simp law s
  tz : T zero
  tz : T zero
  tz : T zero
  tz : T zero
  tz : T zero
  tz : T zero
  tz : T zero
  under-a-binder : ((n : ℕ) → P n) → (n : ℕ) → P n × U n
  under-a-binder : ((n : ℕ) → P n) → (n : ℕ) → Unit {0} × P n
  under-a-binder : (e : (n : ℕ) → P n ↔ ((m : ℕ) → P n)) → R → P a
  under-a-binder : (n : ℕ) → U n × U a
  under-a-binder = simp (u, true-imp)
  under-a-binder e r = simp e r
  under-a-binder h = simp (u, and-true) h
  under-a-binder h = simp true-and h
  under-a-field : (n : ℕ) × Q n → (n : ℕ) × P n
  under-a-field h = simp e h
  under-a-field-forth : (n : ℕ) × R × P n → (n : ℕ) × R × Q n
  under-a-field-forth h = simp e at h
  unfolded : it (suc (suc (suc (suc zero)))) ≡ suc (suc (suc (suc zero)))
  unfolded = simp it-def refl
  unit : (n : ℕ) → R → U n
  unit = simp (u, imp-true)
  unproved : Q a → P a
  unproved q = simp c q
  up : ((n : ℕ) → P n ↔ Q (g n)) → Q b → P a
  up : ∥ Q a ∥₁ → ∥ P a ∥₁
  up e h = simp (e, q) h
  up h = simp (e, trunc) h
  variable : (ex : (A : Type 0) → ⊥ → A) → (R → P a) → R → U a
  variable ex h = simp (ex, ← e) h
  vcons : {n : ℕ} → A → Vq A n → Vq A (suc n)
  vnil : Vq A zero
  vswap : {n : ℕ} (a b : A) (v : Vq A n) → (i : 𝕀) → Vq A (suc (suc n)) [ i = 0 ↦ vcons {n = suc n} a (vcons {n = n} b v) | i = 1 ↦ vcons {n = suc n} b (vcons {n = n} a v) ]
  whole : (a : ℕ) (t : ℕ → Type 0) → t a → Sub (single a) t
  whole a t h = simp (mem-single, single-sub) h
  with-a-term : zero + f a ≡ f a
  with-a-term = simp e refl
  with-no-argument : base ≡ base
  with-no-argument = search loop
  with-the-lemma : P ↔ A × B
  with-the-lemma = simp (e, curry, itself)
  wk : (s : Sum ℕ (T zero)) → W s
  wrap : A → Wrap A
  wrap : A → Wrap A
  written : Some ((x : ℕ) × f x ≡ f a)
  written = simp (hit f, curry) tt
  written-out : (e : (n : ℕ) → (P n → Q n) × (Q n → P n)) → Q a → P a
  written-out e q = simp e q
  zero : ℕ
  zero : ℕ
  ◌∷◌ : A → List A → List A
  ◌∷◌ : ℕ → List → List
"
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
"#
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
+-zero (suc n) = ap suc (+-zero n)
+-zero zero = refl
-- `pq` does not unfold here, and is not listed to be opened
-- a declared lemma by its bare name: its level parameter is found anew for each instance
-- a pretype with a type place
-- a side condition asks for it
-- a truncation is no such type
-- an equation of `simp`, either way round, and at a level that is to be found though it takes no argument
-- in the first the same text, under binders of its own, is rewritten.
-- it computes: the map is the lemma's half applied
-- it is a given too: it fills an argument of exactly its type
-- nothing fits, and the path may be a loop
-- one of those that share the name takes no argument
-- One text in two contexts. The fields are walked last first. In the second field nothing proves `Pos n`, so `Box n` holds nothing there;
-- ONE value, `A`, under two binders: under `Rt` nothing proves `Pos n`, so `Pt n` holds nothing there; under `H` the binder proves it.
-- the look-up is not made under a dimension that its type names
-- the other side is the side with its variables permuted: applied only where that makes the type smaller
-- the other way its side is no bare variable
-- the side names the instance
-- to `simp` it is what a declared lemma of its type is
-- what is around the places uses the layers up
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The `↔` steps of `simp` (spec §4.13, "`↔` steps"), end to end.
/// (status, first error kind, first error message) of declaration `n`.
/// 4¹⁰ walks.)
/// `rw` names the `↔` entry that it cannot rewrite by, and does not ask to unfold it.
/// `simp L at h` states its own type after an `↔` step too.
/// A call that stands for a function type is tried whole before it is opened. Were its parts tried first, `mem-single` would rewrite
/// A check that is put off drops its try, and the try's notes with it; the refusal that is kept of the try is told at the end. It then counts as having no note, and
/// A congruence rewrites nothing by itself, and leads nowhere where the list has no equation for what stands beneath it. Without it
/// A congruence that does not take what its part has become is passed over, and the next one of the list is tried, wherever it stands.
/// A constructor that is listed is a rule like a lemma with its type: for a side condition of `simp`, and for `search`.
/// A field that is private to another module cannot be written, wherever it stands in the proof.
/// A function that a `let` bound to a λ, written in the list, serves as the hypothesis that it is, which comes before the list's facts.
/// A given at another level than the place's does not settle a congruence there.
/// A goal lists its context in the order in which the compiled term binds it, and `search` goes by the text's: of two
/// A hypothesis `X ↔ Y` both of whose sides the side to be found shows leads nowhere: it is a side condition like any other, and the
/// A lemma that a set brings from another module is shown by its whole path, which can be written.
/// A lemma that fits its own result only as long as two numerals last is not taken to loop.
/// A lemma whose levels the second reading has found, and which does not fit after all, is not said to want its levels written.
/// A lemma's variable that stands applied to variables which the lemma's own side binds, no two alike, is found by the second reading:
/// A level parameter of a lemma may stand only under a binder of its side, or in the type of what stands there for an argument. The
/// A level that nothing can show is asked for, though another place, read under its binders, is no instance of the lemma. And the refusal
/// A line that follows a round of `↔` steps is coerced along at the level of what that round has left.
/// A listed congruence that is not applied is named in the refusal, with the reason.
/// A listed constructor of a data type with parameters and level parameters is a rule too. It is taken as a lemma over those, and they
/// A listed path constructor of one dimension is a lemma too: it proves the path that it is.
/// A loop beneath a congruence is seen as it is elsewhere.
/// A note tells of a declared function that does not unfold where the form stands, and of a lemma that does nothing.
/// A path constructor of one dimension that is short of its fields or of its dimension states its own type, as a function of its
/// A proof that its reader cannot write in the call's place is shown, and the note does not tell them to write it. Here an argument names what the text
/// A record type of three fields or more is flat, and has no pair in it for a law about pairs to fit. Each tail of it is tried as the
/// a recursion, down from a numeral or up to a bound, whose own side comes back under a call that computes; and one with a side condition
/// a recursive call is the clause compiler's induction hypothesis, and a `rw … at` is a coercion in the kernel's syntax. What
/// A side may be a path type: the goal of most proofs is one.
/// A side that computes to a bare variable fits every place, and what stands for the variable is the place again: such a lemma leads
/// A side that is itself a record type or a function type shows its variables only under that former, which the matcher's
/// A term that is put back under a dimension, and also under a call that takes a variable apart, is refused as a loop.
/// A term that is written in the list, and that stands in the proof, is shown as it is written there, if what it reads back to cannot be written:
/// a tower of types costs its height and not its leaves, whether its height is written out or by names. Under
/// A type in which a round has found nothing to rewrite is not walked again where the same value is met again in the same context:
/// A variable that is spelled like the file's library is printed as it is written, so a proof that holds it is offered
/// admitted.
/// All that is said of declaration `n`: its errors, then its notes.
/// alone besides, before or after.
/// An `↔` entry whose side is a bare variable is no equation, so a fact beside it alone is none either, and the list is refused as it
/// An `↔` lemma still proves a side condition that is an instance of it, as any lemma that ends in no path does; and one that
/// An argument that cannot be written where the call stands is shown as `_`, if the rule's declared type tells it: by a later argument, or by the goal.
/// An equation that is applied to its own result only as long as the goal's own terms let it comes to rest, and is not refused: a
/// An equation that permutes its variables under a face alone is no permutation, whichever place is met first.
/// An equation whose other side holds an instance of the side that it rewrites fits its own result, whatever its arguments are. Applied so
/// An equation whose side differs from a part of the goal under a binder is not said to fit. One that fits there is.
/// and a listed term's too. Each printed proof is then written in the call's place, as the note advises, and is
/// another binder the same text is another place.
/// are found anew for each instance, as a declared lemma's arguments and levels are.
/// Beside them, a proof that can be written is offered as ever. And a proof that is cut short, here a hypothesis whose name is longer than what a note shows.
/// can be written is shown as it reads back, which says more: of a `search` inside an entry it shows the proof. A text under a binder of the proof's
/// cannot, and nothing tells it: the rule's result is no data type, a type that mentions it stands before the one that would tell it, or the rule is a hypothesis.
/// Congruences for the truncation, `Dec` and a sum, each at levels of its own; and a disjunction that stands for a truncated sum.
/// Congruences that stand right beneath one another double nothing: the inner instance is the outer hypothesis's proof. (A chain of
/// does not unfold here is not refused for that.
/// Each of `names` is admitted.
/// Each proof is offered, and is admitted in the call's place.
/// eight rounds running, it is refused by name, and not at the step limit: at another term in each round, under a binder of what
/// first reading does not read: the round with the second reading finds them.
/// hypotheses that fit alike it takes the one that is bound last in the text. Its note says so. (Here the two orders are one.)
/// In a list that holds an `↔` equation, a fact is one too: what it proves is equivalent to `Unit`.
/// In a record in which a field is named, each field is a hypothesis for those after it, also one that the same round rewrites.
/// in which a variable that can be written is printed by another name.)
/// inside `Sub (single a) t`, which would then be a call no more, and `single-sub` would never fit.
/// is a variable which the goal binds, the variable's domain is no type place.
/// It builds no record with a field that is private to another module, however deep.
/// it has put, and at the place itself.
/// It is known by its shape, under whatever name, and a pair of functions that are not converse is none.
/// Its level is read off the type of what stands there.
/// lemma is an equation, as it was before there were congruences.
/// like any other. (A proof that holds a variable printed by another name is not offered. No text is known
/// long is still printed in the note: else it would stand whole nowhere. Of one that the note would cut too, it shows the beginning.
/// Met again where another type stands, the variable is given up: nothing is compared at a type that it does not have. And it may stand
/// negation; a family of types; a lemma that ends in one of its own variables.
/// No line of types is coerced along, so nothing is asked of the goal's sort. A Π over the interval is no type place.
/// No path lies between two types at two levels. The goal that is left stands at another level than the goal.
/// Nor is a declared lemma rewritten by the fact that it is itself, whole or applied.
/// Nor where a count has ended the rounds of a side condition.
/// nowhere.
/// of `rw`, `simp` or `search`. Checked against a type that is not yet determined, one of a plain data type says its own type, as every
/// Outside that fragment a variable applied is no pattern, as before: applied twice to one variable, to something that is no bound
/// own is shown and not offered: a tactic in it may find something else there. Each proof that is offered is then written in the call's
/// pair of its first field and the rest, and what that becomes takes the tail's place.
/// place, and is admitted.
/// place.
/// plain constructor does; any other goes by that type once it is determined. One of two dimensions states none.
/// recursion over a list that is written out; a law that splits a function into a pair, over pairs in pairs; an equation that unfolds
/// refusal speaks of that goal, and the writer has seen it nowhere. Where the argument is taken there is no such note.
/// says where an `↔` lemma is tried.
/// second reading of the place finds it.
/// seventeen disjuncts is 32 congruences deep. With both functions written out at each, the term would have 2³² parts.)
/// Several congruences for one former do not walk again what the first has walked in vain. (Four of them over ten levels would make
/// signature does. So it can stand where a type is synthesized: in a `let` with no type, and applied in a list
/// So is a proof that holds a path type, a path applied to a dimension, or an `elim`.
/// that a `let` or a pattern bound evaluates to its value, and the proof read back shows that value: a term in the kernel's syntax, a
/// that ceases to hold.
/// The congruence's other side may mention the hypothesis, and so the proof of a side condition that was used beneath it. If that
/// The entry has been of use all the same.
/// the form around it gives one. Here `z`'s type is open when `z.0` is first read. (Guards against no note at all when the mark is left on the refusal.)
/// The halves of an `↔` are places, and a fact that applies an argument under a binder is no rule: the primer's ways round pass.
/// The laws by which `Unit` leaves a pair or a function type, each at levels of its own: ordinary lemmas.
/// the lemma is left what it was before there were `↔` steps.
/// the place is not reached, and the refusal says what is missing.
/// The proof that a note of `search`'s prints keeps a hypothesis as the variable that one writes. A hypothesis
/// The rule "no type twice" holds only where the error shows the type whole. `antt check` takes the middle out of a long quoted span (`report::is_quoted_whole`), so a goal that
/// The term is the congruence at the two functions, so it computes as the congruence does.
/// Through a former that is neither `→` nor `×` a function is carried by a congruence of the list: what stands for its `X` is a type
/// Two hypotheses may share the side that the place does not show. The congruence is applied only if their shown sides become one type.
/// variable that a later binder hides, a component of a variable that the text does not name. It is kept under every head, a listed constructor's
/// variable, or where what stands there mentions a bound variable that it is not applied to.
/// was.
/// What a place becomes may stand at another level than the place: the congruence's level for it is read off what it has become.
/// What is no such equation: a fact in a list with no `↔` equation as it is written; a definition that is listed to be opened; a
/// where `p x` stands under `(x : A) → …`, `p` is what stands there in the place, under `λ x`.
/// Where its no would stand, a call with no last argument closes a goal that holds as it stands, and takes the one element of what is left.
/// Where something later mentions the variable or the field, a function cannot be carried through.
/// Where the last argument of `simp` or `rw` is refused, a note shows what the form has left of the goal: the
/// Where two instances fit, the constant path does not take the place of the refusal.
/// With a bare variable for the side to be found, which everything fits, an `↔` lemma is no equation. The list is not refused for it:
A ↔ B = (A → B) × (B → A)
A ∨₁ B = ∥ A ⊎ B ∥₁
a-call : Unit {0}
a-call = simp (qq, true-and) at (qq zero)
a-domain : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → (Q a → (i : 𝕀) → ℕ) → P a → (i : 𝕀) → ℕ
a-domain P Q e a h = simp e h
a-function-of-that-signature-in-rw : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
a-function-of-that-signature-in-rw a b h = rw glue' refl
a-given : (f : ℕ → ℕ) (k : ((n : ℕ) → Even n → Even (suc (suc n))) → ℕ) (e : (h : (n : ℕ) → Even n → Even (suc (suc n))) → f zero ≡ k h) → f zero ≡ k even-step
a-given f k e = simp (e, even-step) refl
a-hypothesis h t = search
a-shared-name : ℕ → Red × Blue
a-shared-name n = (search mk, search mk)
a-shared-name-with-no-argument : One
a-shared-name-with-no-argument = search mk
a-stream : (S : ℕ → List) (from : (n : ℕ) → S n ≡ n ∷ S (suc n)) → take (suc (suc (suc (suc (suc zero))))) (S zero) ≡ zero ∷ (suc zero ∷ (suc (suc zero) ∷ (suc (suc (suc zero)) ∷ (suc (suc (suc (suc zero))) ∷ []))))
a-stream S from = simp from refl
abbrev +-zero : (n : ℕ) → n + zero ≡ n
abbrev a-hypothesis : {n : ℕ} → ((m : ℕ) → T m → T (suc m)) → T n → T (suc n)
abbrev again : ℕ → T zero → T zero
abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
abbrev as-written : (n : ℕ) → T n → T (suc n)
abbrev at : ℕ → S
abbrev b : (A : Type 0) (x y : A) → Path A x y → Path (Box A) (box x) (box y)\nb A x y p = {b}\n
abbrev below4 : ℕ → ℕ → ℕ → ℕ
abbrev Both : Type 0 → Type 0 → Type 0
abbrev Box : ℕ → Type 0
abbrev by-d : D → (base ≡ base) ↔ (zero ≡ zero)
abbrev by-the-side : ⦃m : M⦄ → (m.a ≡ m.a) ↔ (zero ≡ zero)
abbrev c : (A : Type 0) → Empty → A\nc A e = {c}\n"
abbrev carried : (R S : Type 0) → R × Unit {0} × S → R × S
abbrev computes : (n : ℕ) → ℕ → Same zero n
abbrev eight : ℕ
abbrev f : ℕ → ℕ → ℕ
abbrev flat : ℕ
abbrev found-whole : ℕ → ℕ
abbrev high : ℕ
abbrev natcase : ℕ → ℕ → ℕ → ℕ
abbrev of-k : ⦃k : K⦄ → D
abbrev one : base ≡ base
abbrev primed : (lib : ℕ) → T lib → T (suc lib)
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev round : (n : ℕ) ⦃x : E n⦄ → at n ≡ base
abbrev Same : ℕ → ℕ → Type 0
abbrev single : ℕ → ℕ → Type 0
abbrev take : ℕ → List → List
abbrev takes : (a b : ℕ) → T a → One (T a) → T a
abbrev too-late : {n : ℕ} → (Same n n → T zero) → T n → T (suc n)
abbrev Tower : ℕ → Type 0
abbrev turn : (A : Type 0) → ⦃c : K⦄ → (base ≡ base) ↔ (zero ≡ zero)
abbrev two : ℕ
abbrev unwrap {ℓ} : {A : Type ℓ} → Wrap A → A
abbrev unwrap {ℓ} : {A : Type ℓ} → Wrap A → A
abbrev ↔-refl {ℓ} : {A : Type ℓ} → A ↔ A
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
abbrev ◌∨₁◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
again (suc k) t = search (again k t)
again zero t = search
against-a-type-not-yet-determined : (n : ℕ) → a0 n ≡ b0 n
against-a-type-not-yet-determined n = same (ab n)
all = record { e = zero }
all-and = (λ h. (λ x. (h x).0, λ x. (h x).1), λ h x. (h.0 x, h.1 x))
alone : (P : ℕ → Type 0) (a : ℕ) → P a → P a
alone P a p = simp imp-unit p
and-is-refused-if-nothing-determines-it : (a b : Q ℕ) → a ≡ b
and-is-refused-if-nothing-determines-it a b = let p = same (glue a b) in glue a b
and-true = (λ p. p.0, λ x. (x, tt))
and-true {ℓ ℓ'} : {X : Type ℓ} → (X × Unit {ℓ'}) ↔ X
and-unit A = (λ p. p.0, λ a. (a, tt))
ap f p = λ i. f (p i)
as-it-advises-in-rw : (P : sa ≡ sb → Type 0) → P sq → P sp
as-it-advises-in-rw P t = rw between-two-sides t
as-it-advises-in-simp : (P : sa ≡ sb → Type 0) → P sq → P sp
as-it-advises-in-simp P t = simp between-two-sides t
as-the-refusal-advises : sp ≡ sq
as-the-refusal-advises = search between-two-sides
as-written n t = search ts
asked : (R S P : Type 0) → (R × S → P) → R × S → Unit {0} × P
asked R S P h = simp phantom h
at n = base
at-a-level : (h : Seg {1} → ℕ) → h one-end ≡ h other-end
at-a-level h = simp seg refl
at-a-variable-of-the-context : (A : Type 0) (a b : Q A) → a ≡ b
at-a-variable-of-the-context A a b = let p = glue a b in p
axiom ap8 : {A : Type 0} → (A → T (f1 zero)) → T zero
axiom cg {ℓ} : (r : R {ℓ}) (X Y : Type ℓ) → (X ↔ Y) → (F {ℓ} X ↔ F {ℓ} Y)
axiom e1 : (n : ℕ) → f1 n ≡ n
axiom e2 : (n : ℕ) → f2 n ≡ n
axiom F {ℓ} : Type ℓ → Type ℓ
axiom f1 : ℕ → ℕ
axiom f2 : ℕ → ℕ
axiom T : ℕ → Type 0
axiom U : Type 0
bare : (n : ℕ) → a0 n ≡ b0 n
bare n = let f = ab in f n
bare-in-rw : (n : ℕ) (h : H → ℕ) → h (a0 n) ≡ h (b0 n)
bare-in-rw n h = rw ab refl
bare-with-a-parameter-in-rw : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
bare-with-a-parameter-in-rw a b h = rw glue refl
below : base ≡ base
below = simp (by-d, of-k)
below4 i z s = natcase i s (natcase (pred i) s (natcase (pred (pred i)) s (natcase (pred (pred (pred i))) s z)))
beside-a-flat-tower : Tower flat × Pt zero → Tower flat × Qt zero
beside-a-flat-tower x = simp pq at x
beside-a-path : (P : ℕ → Type 0) (a : ℕ) → P a → P (a + zero)
beside-a-path P a p = simp (+-zero, imp-unit) p
beside-a-tower : Tower high × Pt zero → Tower high × Qt zero
beside-a-tower x = simp pq at x
between : (n : ℕ) → (Same n n → T zero) → T n → T (suc n)
between n f t = ts n t
between-two-sides : sp ≡ sq
between-two-sides = λ i j. ss i j
both : (P : ℕ → Type 0) (a : ℕ) → P a → Unit {0} → P a × Unit {0}
Both H A = (H → A) × (Rt → A)
both P a p = simp (and-unit, unit-imp) p
Box n = Pt n
by-a-path : (R R' : Type 0) (p : R ≡ R') → DEEP-R' → DEEP-R
by-a-path R R' p h = simp (p, trunc, t1, t2, t3) h
by-a-set : (P : ℕ → Type 0) (a : ℕ) → P a → Wrap (P (a + zero))
by-a-set P a p = simp Both p
by-d (d q) = (λ _. refl, λ _. q)
by-search : IsPos (suc (suc zero))
by-search = search pos
by-the-closed : ℕ → Wrap (Wrap ℕ)
by-the-closed n = simp Closed n
by-the-other : (P : ℕ → Type 0) (a : ℕ) → P a → P (a + zero)
by-the-other P a p = simp Closed p
by-the-side ⦃m = m⦄ = (λ _. refl, λ _. m.l)
carried R S h = simp true-and at h
clean : (P : ℕ → Type 0) (a : ℕ) → P a → P a × Unit {0}
clean P a p = simp and-unit p
closed-iff : Wrap (Wrap ℕ) ↔ ℕ
closed-iff = (λ w. unwrap (unwrap w), λ n. wrap (wrap n))
comm : (R : ℕ → ℕ → Type 0) (s : (m n : ℕ) → R m n ↔ R n m) (a b : ℕ) → R a b ↔ R b a
comm R s a b = simp s ↔-refl
computes : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (q : Q a) → t P Q e a (yes q) ≡ yes ((e a).1 q)
computes : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (q : Q a) → t P Q e a q ≡ (e a).1 q
computes : (R S : Type 0) (r : R) (s : S) → carried R S (r, tt, s) ≡ (r, s)
computes n k = let n : ℕ = k in search same
computes P Q e a q = refl
computes P Q e a q = refl
computes R S r s = refl
const BASE: &str = r#"data ℕ : Type 0 where
const CONGRUENCES: &str = r#"trunc {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
const UNIT_LAWS: &str = r#"true-and {ℓ ℓ'} : {X : Type ℓ} → (Unit {ℓ'} × X) ↔ X
counts-up : (up : ℕ → ℕ) (up-def : (i : ℕ) → up i ≡ below4 i zero (suc (up (suc i)))) → up zero ≡ suc (suc (suc (suc zero)))
counts-up up up-def = simp up-def refl
curry = (λ f x y. f (x, y), λ f h. f h.0 h.1)
data All {ℓ} {A : Type ℓ} (P : A → Type 0) : List A → Type ℓ where
data Blue : Type 0 where
data Circle : Type 0 where
data Circle : Type 0 where
data D : Type 0 where
data E : Type 0 where
data Even : ℕ → Type 0 where
data Even : ℕ → Type 0 where
data Halves : Type 0 where
data IsPos : ℕ → Type 0 where
data L (A : Type 0) : Type 0 where
data List : Type 0 where
data List {ℓ} (A : Type ℓ) : Type ℓ where
data One (A : Type 0) : Type 0 where
data One : Type 0 where
data Pos : ℕ → Type 0 where
data Q : Type 0 where
data Q {ℓ} (A : Type ℓ) : Type ℓ where
data Qt : ℕ → Type 0 where
data R : ℕ → ℕ → Type 0 where
data Red : Type 0 where
data Rt : Type 0 where
data S : Type 0 where
data Seg {ℓ} : Type ℓ where
data Sheet : Type 0 where
data Some (A : Type 0) : Type 0 where
data Sq : Type 0 where
data Sum (A B : Type 0) : Type 0 where
data T : ℕ → Type 0 where
data Vq (A : Type 0) : ℕ → Type 0 where
data W : Sum ℕ (T zero) → Type 0 where
data Wrap {ℓ} (A : Type ℓ) : Type ℓ where
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
dbl n = n + n
dec e = (elim [ yes x ↦ yes (e.0 x) | no n ↦ no (λ y. n (e.1 y)) ], elim [ yes y ↦ yes (e.1 y) | no n ↦ no (λ x. n (e.0 x)) ])
dec {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (Dec X ↔ Dec Y)
declared : (A : Type 0) (B : Type 1) → A × B → Wrap A × Wrap (Wrap B)
declared A B h = simp wrap-iff h
down : (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) → ((n : ℕ) → P n) → (n : ℕ) → Q n
down P Q e h = simp e at h
dropped : T (f2 zero)
dropped = rw e2 (ap8 (λ z. rw e1 z.0))
eight = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
f (suc n) l = l + zero
f zero l = l + zero
flat = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))
fn a_call_is_tried_before_what_it_stands_for() {
fn a_closing_call_passes_over_no_ambiguity() {
fn a_closing_call_takes_at_last_what_holds_as_it_stands() {
fn a_closing_call_takes_no_value_by_a_count() {
fn a_closing_call_writes_no_private_field() {
fn a_congruence_alone_rewrites_nothing() {
fn a_congruence_is_taken_at_the_level_of_what_is_left() {
fn a_congruence_takes_the_given_of_the_level_of_the_place() {
fn a_congruence_that_is_not_applied_is_told() {
fn a_declared_lemma_is_not_rewritten_by_itself() {
fn a_face_makes_no_permutation() {
fn a_fact_beside_no_equation_is_none() {
fn a_fact_is_an_equation_with_unit() {
fn a_function_that_cannot_be_opened_is_noted() {
fn a_goal_that_the_error_does_not_show_whole_is_printed_in_the_note() {
fn a_hypothesis_with_both_sides_shown_is_a_side_condition() {
fn a_law_about_pairs_fits_a_tail_of_a_flat_record_type() {
fn a_lemma_that_peels_two_numerals_comes_to_rest() {
fn a_level_is_found_under_a_binder_of_the_side() {
fn a_level_that_nothing_shows_is_asked_for() {
fn a_level_that_was_found_is_not_asked_for() {
fn a_line_after_a_step_to_another_level() {
fn a_listed_congruence_leads_through_another_former() {
fn a_listed_constructor_is_a_lemma_at_its_types_parameters() {
fn a_listed_constructor_is_a_rule() {
fn a_listed_function_that_a_let_bound_is_not_said_to_be_idle() {
fn a_listed_path_constructor_is_a_lemma() {
fn a_listed_term_in_the_proof_is_shown_as_it_is_written() {
fn a_path_constructor_short_of_its_dimension_states_its_type() {
fn a_proof_that_cannot_be_written_is_shown_and_not_offered() {
fn a_proof_that_names_a_lemma_by_its_whole_path_is_offered() {
fn a_proof_with_a_private_field_is_not_offered() {
fn a_proof_with_a_variable_that_is_spelled_like_the_library_is_offered() {
fn a_proof_with_paths_or_an_elim_is_offered() {
fn a_refusal_of_the_last_argument_comes_with_the_goal_that_is_left() {
fn a_refusal_that_is_kept_of_a_dropped_try_gets_its_note_from_the_form_around() {
fn a_set_may_hold_iff_lemmas() {
fn a_side_may_be_a_path_type() {
fn a_side_that_computes_to_a_variable_leads_nowhere() {
fn a_side_that_is_a_former_is_read_by_the_second_reading() {
fn a_term_that_is_put_back_under_two_kinds_of_binder_is_seen() {
fn a_type_that_holds_nothing_is_walked_once() {
fn a_variable_applied_to_bound_variables_is_found() {
fn admitted(c: &Checked, names: &[&str]) {
fn an_applied_variable_met_again() {
fn an_argument_that_cannot_be_written_and_is_told_is_a_blank() {
fn an_equation_that_differs_under_a_binder_is_not_said_to_fit() {
fn an_equation_that_nests_its_own_side_is_refused_early() {
fn an_equation_that_uses_the_goal_up_is_not_refused() {
fn an_iff_is_applied_at_each_kind_of_type_place() {
fn an_iff_is_known_by_its_shape() {
fn an_iff_lemma_is_a_fact_too() {
fn congruences_right_beneath_one_another_double_nothing() {
fn iff_steps_and_path_steps_take_turns() {
fn nothing_is_asked_of_the_goals_sort() {
fn on_a_hypothesis_it_synthesizes() {
fn outside_the_pattern_fragment_nothing_is_found() {
fn rw_names_the_iff_that_it_cannot_use() {
fn said_of(c: &Checked, n: &str) -> String {
fn search_goes_by_the_texts_order_and_says_so() {
fn side_conditions_are_proved_as_for_a_path() {
fn the_fields_of_a_dependent_record_are_hypotheses() {
fn the_level_of_an_applied_variable_is_found() {
fn the_next_congruence_is_tried() {
fn the_proof_that_search_prints_keeps_a_hypothesis_as_its_variable() {
fn the_term_is_made_of_the_lemmas_halves() {
fn the_term_is_the_congruence_at_the_two_functions() {
fn the_two_sides_may_stand_at_two_levels() {
fn the_ways_round_the_halves_and_an_applied_argument() {
fn two_hypotheses_that_share_a_side() {
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
fn what_a_congruence_leaves_may_show_a_bound_variable() {
fn what_goes_on_for_ever_beneath_a_congruence_is_seen() {
fn what_goes_on_for_ever_is_seen() {
fn what_is_no_equation_with_unit() {
fn what_something_later_depends_on_is_no_place() {
fn what_was_walked_in_vain_is_not_walked_again() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
fn with_a_bare_side_it_is_no_equation() {
forth : (m n : ℕ) → suc (suc m) ≡ suc (suc n) → m ≡ n
forth m n h = simp suc-inj-iff at h
found-whole = search suc
glue' : {A : Type 0} (x y : Q A) → x ≡ y
glue' x y = glue x y
glue-in-simp : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
glue-in-simp a b h = simp glue refl
high = eight + (eight + eight)
hit : (f : ℕ → ℕ) (a : ℕ) → Some ((x : ℕ) × f x ≡ f a)
hit f a = some (a, refl)
idle : (f : ℕ → S) → ((n : ℕ) → f n ≡ base) → base ≡ base
idle : (n : ℕ) → n ≡ n → ℕ × (n ≡ n)
idle f e = simp e
idle n p = (n, p)
imp-true = (λ _. tt, λ _ _. tt)
imp-true {ℓ ℓ'} : {X : Type ℓ} → (X → Unit {ℓ'}) ↔ Unit {ℓ'}
imp-unit A = (λ a _. a, λ f. f tt)
implicitly : {n : ℕ} → T n → T (suc n)
implicitly {n} t = ts n t
in-a-let : (n : ℕ) → a0 n ≡ b0 n
in-a-let n = let p = ab n in p
in-rw : (n : ℕ) (h : H → ℕ) → h (a0 n) ≡ h (b0 n)
in-rw n h = rw (ab n) refl
in-search : (n : ℕ) (P : H → Type 0) (f : a0 n ≡ b0 n → P (a0 n)) → P (a0 n)
in-search n P f = search (ab n)
in-simp : (n : ℕ) (h : H → ℕ) → h (a0 n) ≡ h (b0 n)
in-simp n h = simp (ab n) refl
in-the-match : base ≡ base
in-the-match = simp by-the-side
infix 1 ◌↔◌
infix 4 ◌≡◌
infixl 6 ◌+◌
infixr 2 ◌⊎◌ ◌∨₁◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
instance abbrev k1 : K
instance abbrev k2 : K
instance abbrev m1 : M
instance abbrev m2 : M
instance all : {n : ℕ} → E n
interval P Q e a q = simp e (λ _. q)
is-the-loop : one ≡ (λ i. loop i)
is-the-loop = refl
it-is-suc : found-whole zero ≡ suc zero
it-is-suc = refl
itself : {A : Type 0} → (A ↔ A) ↔ Unit {0}
itself = (λ _. tt, λ _. (λ a. a, λ a. a))
k1 = record { p = λ i. loop i }
k2 = record { p = λ i. hcom 0 1 base [ i = 0 ↦ j. loop j | i = 1 ↦ j. base ] }
keep : (A : Type 0) → A → Sum A A
keep A a = inl a
levels : (A : Type 0) (P : A → Type 0) (B : A → Type 1) → ((x : A) → P x) × ((x : A) → B x) → (x : A) → P x × B x
levels A P B h = simp all-and h
listed : (n : ℕ) → T n → T (suc n)
listed n t = let f : T n → T (suc n) = λ x. ts n x in search f
lists : (a b : ℕ) → T a → One (T a) → T a
lists a b q (one p) = ?
long : (x : ℕ) → U → T ({deep} + zero)
long x u = rw +-zero u
longer : (x : ℕ) → U → T (({deep} + {deep}) + ({deep} + zero))
longer x u = rw +-zero u
loop-in-simp : (h : Circle → ℕ) → h base ≡ h base
loop-in-simp h = simp loop refl
lp : base ≡ base
lp = λ i. loop i
lp-in-simp : (h : Circle → ℕ) → h base ≡ h base
lp-in-simp h = simp lp refl
m1 = record { a = base; l = k1.p }
m2 = record { a = base; l = k2.p }
mod _ (A : Type 0) (B : Type 1) (a b : Q A) (c d : Q B) (f g : ℕ → ℕ) where
mod _ (A : Type 0) (P : A → Type 0) (S : R A → Type 0) (p : (a : A) → P a) (s : (r : R A) → S r) (f : A → R A) (a : A) where
mod _ (B : Type 0) where
mod _ (E : ℕ → ℕ → Type 0) (mem-single : (a x : ℕ) → single a x ↔ E x a) (single-sub : (a : ℕ) (t : ℕ → Type 0) → Sub (single a) t ↔ t a) where
mod _ (f g : ℕ → ℕ) (c : (n : ℕ) → (Pz n ↔ Qz n) → f n ≡ g n) (a : ℕ) where
mod _ (f g : ℕ → ℕ) (step : (n : ℕ) → IsPos n → f n ≡ g (f (pred n))) where
mod _ (it f g : ℕ → ℕ) (IsPos : ℕ → Type 0) (pos : (n : ℕ) → IsPos (suc n)) (it-def : (n : ℕ) → it n ≡ natcase n zero (suc (it (pred n)))) (step : (n : ℕ) → IsPos n → f n ≡ g (f (pred n))) where
mod _ (L A : Type 0) (nil : L) (cons : ℕ → L → L) (len : L → ℕ) (a : ℕ) (P Q : A → Type 0)
mod _ (P A B C : Type 0) (e : P ↔ A × B) (f : ℕ → ℕ) (a : ℕ) where
mod _ (P Q : ℕ → Type 0) (a : ℕ) (e : (n : ℕ) → P n ↔ Q n) where
mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (c : (X Y : Type 0) → (X ↔ Y) → (Same X ↔ Same Y)) where
mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) where
mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (f : ℕ → ℕ) where
mod _ (P U : ℕ → Type 0) (R : Type 0) (a : ℕ) (u : (n : ℕ) → U n) (e : (n : ℕ) → P n ↔ U n) where
mod _ (R S : Type 0) (T : Type 1) (r : R) (t : T) (f g : ℕ → ℕ) (step : (n : ℕ) → S ⊎ Even n → f n ≡ g n) where
mod _ (X : Type 0) where
mod _ (X : Type 0) where
natcase (suc n) z s = s
natcase zero z s = z
no-unit R S h = simp and-true h
not-made : (p : zero ≡ zero) → Path ((i : 𝕀) → S [ ]) (λ i. at (p i)) (λ i. base)
not-made p = simp round
of-an-indexed-family-with-an-implicit-field : (n : ℕ) (a b : ℕ) (v : Vq ℕ n) → vcons a (vcons b v) ≡ vcons b (vcons a v)
of-an-indexed-family-with-an-implicit-field n a b v = let p = vswap a b v in p
of-k ⦃k = k⦄ = d k.p
of-two-dimensions : 𝕀 → 𝕀 → Sheet
of-two-dimensions i j = let s = fold in s i j
one : (m n : ℕ) → m ≡ n → suc m ≡ suc n
one = simp (turn K)
one m n h = simp suc-inj-iff h
one-value-two-binders : (n : ℕ) → Both (Pos n) (Pt n) → (Pos n → Qt n) × (Rt → Pt n)
one-value-two-binders n x = simp pq-if at x
outside-its-block : (x y : Glued ℕ) → x ≡ y
outside-its-block : (x y : ℕ) → ◌≡◌ {A = Glued ℕ} (at x) (at y)
outside-its-block : ℕ → Box ℕ
outside-its-block n = search box
outside-its-block x y = let p = glued x y in p
outside-its-block x y = search same
phantom = true-and
pq : (n : ℕ) → Pt n ↔ Qt n
pq : (n : ℕ) → Pz n ↔ Qz n
pq n = (λ _. qt n, λ _. pt n)
pq n = (λ p. (p, tt), λ q. q.0)
pq-if : (n : ℕ) → Pos n → Pt n ↔ Qt n
pq-if n _ = (λ _. qt n, λ _. pt n)
pred (suc n) = n
pred (suc n) = n
pred (suc n) = n
pred zero = zero
pred zero = zero
pred zero = zero
primed lib t = search ts
Pz n = n ≡ zero
Q n = n ≡ n
qq : (n : ℕ) → Q n
qq n = refl
Qz : ℕ → Type 0
Qz n = Pz n × Unit {0}
record E (n : ℕ) : Type 0 where
record K : Type 0 where
record M : Type 0 where
refl {a = a} = λ _. a
rewrites : (h : Halves → ℕ) (n : ℕ) → h (half (n + n)) ≡ h (half n)
rewrites h n = simp same-half refl
round n = λ i. loop i
ruleset Both = (wrap-iff, +-zero)
ruleset Closed = (closed-iff, +-zero)
Same (suc m) n = Same m n
same : (a b : ℕ) → R a b → R a b
same : (n : ℕ) → Same zero n
same : {A : Type 0} → A → A
same a b r = r
same n = tz
Same X = X
same x = x
Same zero n = T zero
sample (suc n) = ts n (sample n)
sample : (n : ℕ) → T n
sample zero = tz
sealed-lemma : (a : ℕ) → Qz a → Pz a
sealed-lemma a q = simp pq q
short-of-a-field : (a b : Q ℕ) → a ≡ b
short-of-a-field a b = let g = glue a in g b
shut P n = ↔-refl
single a x = x ≡ a
sq x y = λ i. glue x y i
sq {ℓ} : {A : Type ℓ} (x y : Q A) → x ≡ y
sq-in-simp : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
sq-in-simp a b h = simp sq refl
step : (m n : ℕ) → Below (suc m) (suc n) ↔ (One → Below m n)\nstep m n = ((λ h _. h), (λ h. h tt))\n
step : (n : ℕ) → T n → T (suc n)
step : (n : ℕ) → T n → T (suc n)
step n t = ts n t
step n t = ts n t
Sub s t = (x : ℕ) → s x → t x
suc m + n = suc (m + n)
suc-inj-iff : (m n : ℕ) → (suc m ≡ suc n) ↔ (m ≡ n)
suc-inj-iff m n = (λ p. ap pred p, λ p. ap suc p)
sum e f = (elim [ inl x ↦ inl (e.0 x) | inr z ↦ inr (f.0 z) ], elim [ inl y ↦ inl (e.1 y) | inr w ↦ inr (f.1 w) ])
sum {ℓ ℓ' κ κ'} : {X : Type ℓ} {Y : Type ℓ'} {Z : Type κ} {W : Type κ'} → (X ↔ Y) → (Z ↔ W) → ((X ⊎ Z) ↔ (Y ⊎ W))
t : (P Q : Type 1) (e : P ↔ Q) (g : R {0}) (h : R {1}) → F Q → F P
t : (T : Type 0 → Type 0 → Type 0) (S : ℕ) (g : ℕ → ℕ) (e : S ≡ g S) (P : ℕ → Type 0) (u : C → ℕ → Type 0) → T ((y : ℕ) → P (f y S)) ((i : 𝕀) → u (loop i) S [ ])
t P Q e a h = simp (e, dec) h
t P Q e a q = simp e q
t P Q e g h q = simp (e, cg, g, h) q
t T S g e P u = simp e ?
t1 = trunc
t2 = trunc
t2 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
t3 = trunc
t3 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
take (suc n) (x ∷ xs) = x ∷ take n xs
take (suc n) [] = []
take zero xs = []
takes a b q (one p) = search
ten : ({}One) → Below ({}) ({})\nten q = simp step q\n",
the-implicit-field-written : (n : ℕ) (a b : ℕ) (v : Vq ℕ n) → vcons a (vcons b v) ≡ vcons b (vcons a v)
the-implicit-field-written n a b v = let p = vswap {n = n} a b in p v
the-same-with-no-field : base ≡ base
the-same-with-no-field = same loop
then-at-a-dimension : (n : ℕ) → 𝕀 → H
then-at-a-dimension n i = let p = ab n in p i
three : (m n : ℕ) → m ≡ n → suc (suc (suc m)) ≡ suc (suc (suc n))
three m n h = simp suc-inj-iff h
too-late f t = search between
Tower (suc n) = Tower n × Tower n
Tower zero = Rt
true-and = (λ p. p.1, λ x. (tt, x))
true-imp = (λ f. f tt, λ x _. x)
true-imp {ℓ ℓ'} : {X : Type ℓ} → (Unit {ℓ'} → X) ↔ X
trunc e = (∥∥₁_rec squash₁ (λ x. ∣ e.0 x ∣₁), ∥∥₁_rec squash₁ (λ y. ∣ e.1 y ∣₁))
truncated : (f : ℕ → Q) → ((n : ℕ) → f n ≡ mk n) → mk zero ≡ mk (zero + zero)
truncated f e = simp e
turn A ⦃c = c⦄ = (λ _. refl, λ _. c.p)
turned : (P : ℕ → Type 0) (a : ℕ) → P a → Unit {0} → P a
turned : (P : ℕ → Type 0) (a : ℕ) → Wrap (P a) → P a
turned P a p = simp (← imp-unit) p
turned P a w = simp (← (wrap-iff (P a))) w
turned-round : (h : Seg {0} → ℕ) → h other-end ≡ h one-end
turned-round h = simp (← seg) refl
twice : (P : ℕ → Type 0) (a : ℕ) → P a → (P a × Unit {0}) × Unit {0}
twice n = n + n
twice P a p = simp and-unit p
two : base ≡ base
two = simp (turn K)
two = suc (suc zero)
two-contexts : (((n : ℕ) → Pos n → Box n) × ((n : ℕ) → Rt → Box n)) → (((n : ℕ) → Pos n → Qt n) × ((n : ℕ) → Rt → Pt n))
two-contexts x = simp pq-if at x
two-dimensions-against-a-type-not-yet-determined : 𝕀 → 𝕀 → Sheet
two-dimensions-against-a-type-not-yet-determined i j = same fold i j
two-dimensions-in-rw : (P : sa ≡ sb → Type 0) → P sq → P sp
two-dimensions-in-rw P t = rw ss t
two-dimensions-listed : sp ≡ sq
two-dimensions-listed = search ss
under-a-let P Q e a h = let k = simp e at h in k zero
unfolding dec
unfolding dec
unfolding Q
unfolding Qz
unfolding true-and
unfolding true-and
unit-imp : (A : Type 0) → (Unit {0} → A) ↔ A
unit-imp A = (λ f. f tt, λ a _. a)
unwrap (wrap a) = a
unwrap (wrap a) = a
up P Q e h = simp e h
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
whole : (n : ℕ) → Unit {0}
whole = simp (qq, true-and) at qq
with-a-parameter : (a b : Q ℕ) → a ≡ b
with-a-parameter a b = let p = glue a b in p
with-a-parameter-in-rw : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
with-a-parameter-in-rw a b h = rw (glue a b) refl
with-a-parameter-it-waits-for-that-type : (a b : Q ℕ) → a ≡ b
with-a-parameter-it-waits-for-that-type a b = same (glue a b)
with-a-path : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → (i : 𝕀) → P a
with-a-path P Q e a q = simp (e, +-zero) (λ _. q)
with-a-premise : Even (suc (suc (suc (suc zero))))
with-a-premise = search (even-step, even-zero)
with-no-field : base ≡ base
with-no-field = let l = loop in l
wrap-iff A = (unwrap, wrap)
wrap-iff A = (unwrap, wrap)
wrap-iff {ℓ} : (A : Type ℓ) → Wrap A ↔ A
wrap-iff {ℓ} : (A : Type ℓ) → Wrap A ↔ A
zero + n = n
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
↔-refl = (λ a. a, λ a. a)
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
