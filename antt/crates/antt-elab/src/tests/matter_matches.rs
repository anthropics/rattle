



























































































                continue;
                wrong.push(format!("{code}: {why}\n{text}"));
            "{code}\n{}  --\n  {:?}, at `{}`\n{}\n",
            continue;
            continue;
            e.kind,
            e.span.text(text),
            Err(why) => {
            indented(&data),
            indented(text.trim_end()),
            Ok(e) => e,
            wrong.push(format!("{code}: it is {}: {words}\n{text}", matter.code()));
            wrong.push(format!("{code}: no matter: {words}\n{text}"));
            }
        "/src/tests/matter_matches.golden.txt"
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "a fault of antt's: no text is meant to draw it",
        "clause-binds-too-few-dimensions",
        "implicit-named-again",
        "it takes two modules: a test in `modules.rs` draws it",
        "match-argument-at-a-pretype-depends-on-what-is-matched-on",
        "match-argument-of-a-call-is-at-no-record-type",
        "match-blank-of-a-hypothesis-undecided",
        "match-call-beside-a-dimension-or-an-argument-at-a-pretype",
        "match-call-changes-an-argument-that-the-recursion-keeps",
        "match-call-lacks-the-constructor-of-the-pattern",
        "match-call-leaves-to-a-tactic-an-argument-that-the-recursion-keeps",
        "match-call-too-deep-for-its-type",
        "match-clause-covers-nothing",
        "match-clause-does-not-hold-by-computation",
        "match-clauses-differ-in-their-number-of-patterns",
        "match-constructor-arity",
        "match-constructor-of-two-types",
        "match-constructor-pattern-at-a-decided-value",
        "match-elim-with-no-cases-is-missing-a-case",
        "match-equation-changes-the-type-of-an-argument-at-a-pretype",
        "match-equation-of-a-call-fails",
        "match-equation-sides-are-the-same",
        "match-equation-solves-a-field-by-what-stands-after-it",
        "match-equation-solves-a-variable-by-what-stands-after-it",
        "match-equation-solves-across-a-dimension-with-faces",
        "match-face-not-met",
        "match-goal-has-no-argument-to-match-on",
        "match-goal-is-a-pretype",
        "match-goal-is-no-function",
        "match-hypothesis-named-in-a-clause",
        "match-hypothesis-of-no-recursive-field",
        "match-hypothesis-on-a-nested-pattern",
        "match-hypothesis-where-no-motive-is-written",
        "match-implicit-field-named-out-of-order",
        "match-index-of-the-recursion-is-neither-fixed-nor-a-variable",
        "match-internal-derived-definition-wanting",
        "match-internal-first-stop-asked-for-with-none",
        "match-internal-no-witness-found",
        "match-internal-rejected-by-the-kernel",
        "match-internal-state-breaks-an-invariant",
        "match-internal-statement-and-term-differ-at-a-clauses-body",
        "match-internal-statement-and-tree-differ-on-a-case",
        "match-internal-value-ill-typed-at-a-judgment",
        "match-internal-witness-differs-from-its-value",
        "match-internal-witness-names-what-it-avoids",
        "match-missing-case",
        "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
        "match-mutual-function-has-no-argument-to-recurse-on",
        "match-mutual-functions-differ-in-level-arguments",
        "match-mutual-functions-differ-in-parameters",
        "match-mutual-functions-differ-in-the-kind-of-a-parameter",
        "match-mutual-functions-recurse-on-unrelated-types",
        "match-name-bound-twice",
        "match-needs-derived-definitions-that-were-not-admitted",
        "match-needs-what-is-still-open",
        "match-no-case-for-a-constructor-under-a-written-motive",
        "match-no-choice-of-arguments-serves-the-calls",
        "match-no-expected-type",
        "match-no-step-solves-the-equation",
        "match-no-such-implicit-field",
        "match-not-exact-split",
        "match-not-structural",
        "match-on-no-data-type",
        "match-overlap",
        "match-parameter-depends-on-what-the-recursion-generalizes",
        "match-pattern-at-a-dimension",
        "match-pattern-at-a-pretype",
        "match-proof-among-the-arguments",
        "match-records-pattern-at-no-record",
        "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype",
        "match-side-of-an-equation-at-a-record-type-may-become-a-variable",
        "match-solving-an-equation-leaves-behind-what-depends-on-it",
        "match-split-inside-a-cube",
        "match-tuple-pattern-at-no-record",
        "match-type-of-an-equation-depends-on-what-it-solves",
        "match-unreachable-clause",
        "match-wrong-constructor",
        "mutual-functions-in-different-universes",
        "no run states a clause today (the matches specification, 13.9)",
        "no text is known that draws it",
        "pattern-at-no-function-type",
        "the data of a match's findings are not what src/tests/matter_matches.golden.txt has: make it anew (this file's head says how), and read the difference"
        "the elaborator refuses such a text first (`no-type-is-known-here`)",
        "the scope checker refuses such a text first (`bound-twice`)",
        "tuple-pattern-of-another-length",
        "{:?}",
        ));
        assert_eq!(matter.kind(), e.kind, "{words}");
        drawn.intersection(&not_drawn)
        drawn.is_disjoint(&not_drawn),
        drawn.push_str(&format!(
        env!("CARGO_MANIFEST_DIR"),
        if matter.code() != *code {
        let data = serde_json::to_string_pretty(&in_the_report(&e, text)).expect("it is JSON");
        let e = match first_error(text) {
        let indented = |s: &str| s.lines().map(|l| format!("  {l}\n")).collect::<String>();
        let Some(matter) = e.message.matter() else {
        let words = e.words().into_owned();
        pinned == drawn,
        r#"abbrev pub sym : (A : Type 0) (a b : A) → Id A a b → Id A b a
        r#"data Big : Type 16777216 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"pub data Bool : Type 0 where
        r#"pub data L (A : Type 0) : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        r#"pub data ℕ : Type 0 where
        return;
        std::fs::write(path, &drawn).expect("the golden text is written");
        }
        };
        };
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
    );
    );
    );
    // (`search` binds the blank, so 11.2a reads nothing)
    // (as fixtures/matches/R.21.2.5-blank-that-varies, through a definition that does not unfold: 11.2a reads nothing)
    // (fixtures/matches/R.18.3-Arity-two-numbers-of-patterns)
    // (fixtures/matches/R.18.3-CallHasNoHead-call-with-another-constructor)
    // (fixtures/matches/R.18.3-CallsEquationFails-a-name-whose-field-is-no-instance)
    // (fixtures/matches/R.18.3-CaseLeftOut-written-motive-leaves-a-case-out)
    // (fixtures/matches/R.18.3-ExpectedRecord-tuple-at-a-data-type)
    // (fixtures/matches/R.18.3-FaceNotMet-at-a-copy)
    // (fixtures/matches/R.18.3-GoalIsAPretype-a-subtype-goal)
    // (fixtures/matches/R.18.3-GoalIsNoFunction-goal-is-a-number)
    // (fixtures/matches/R.18.3-GoalIsNoFunction-goal-over-a-function-domain)
    // (fixtures/matches/R.18.3-HypothesisBlank-a-blank-that-the-field-does-not-decide)
    // (fixtures/matches/R.18.3-HypothesisOfNoRecursiveField-on-a-field-that-is-not-recursive)
    // (fixtures/matches/R.18.3-HypothesisOnANestedPattern-on-a-nested-pattern)
    // (fixtures/matches/R.18.3-Inaccessible-at-a-neutral)
    // (fixtures/matches/R.18.3-MissingCase-absurd-clause-at-a-case-that-stands)
    // (fixtures/matches/R.18.3-MissingCase-local-elim-leaves-a-case-out)
    // (fixtures/matches/R.18.3-NoBelow-depth-two-at-a-path-type)
    // (fixtures/matches/R.18.3-NotData-head-a-record)
    // (fixtures/matches/R.18.3-NotDesigned-a-proof-in-the-telescope)
    // (fixtures/matches/R.18.3-NotExactSplit-no-column-qualifies)
    // (fixtures/matches/R.18.3-Overlap-two-clauses-at-a-leaf)
    // (fixtures/matches/R.18.3-PatternAtAPretype-constructor-at-a-subtype)
    // (fixtures/matches/R.18.3-Scope-a-clause-names-a-hypothesis)
    // (fixtures/matches/R.18.3-StaysOver-at-an-opening)
    // (fixtures/matches/R.18.3-Stuck-LeftOut-block-typed-over-a-later-argument)
    // (fixtures/matches/R.18.3-TupleArity-three-parts-at-a-pair)
    // (fixtures/matches/R.18.3-Unreachable-clause-for-a-refuted-case)
    // (fixtures/matches/R.18.3-WaitsOn-a-hole-as-scrutinee)
    // (fixtures/matches/R.18.3-WrongConstructor-a-constructor-of-another-type)
    // (fixtures/matches/R.21.2.1-crossing-at-a-function-type)
    // (fixtures/matches/R.21.2.11-call-in-a-case-of-elim)
    // (fixtures/matches/R.21.2.15-index-a-variable-in-scope)
    // (fixtures/matches/R.21.2.18-direction-fixed-by-a-pretype)
    // (fixtures/matches/R.21.2.22-neutral-index-no-parameter)
    // (fixtures/matches/R.21.2.23-solved-from-inside-a-cube)
    // (fixtures/matches/R.21.2.3-sides-convert-refl)
    // (fixtures/matches/R.21.2.72-a-side-may-become-a-variable)
    // (fixtures/matches/R.21.2.8-parameter-in-the-reach)
    // (fixtures/surface/reject/clauses/ElimWithOneMotiveStillCannotNameAHypothesisOfAnotherSort.antt)
    // (fixtures/surface/reject/clauses/MutualInModuleParamDiffers.antt)
    // (fixtures/surface/reject/clauses/MutualInModuleParamMixed.antt)
    // (fixtures/surface/reject/clauses/SeveralFunctionsOfAMutualBlockOnOneTypeInTwoUniverses.antt)
    // (tests::matches_words_of_texts::a_tuple_pattern_is_advised_at_a_product_alone, at a declared record)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test)
    // (written for this test: at so high a level nothing is derived)
    // (written for this test: each of the two calls gets smaller between either of two pairs of arguments)
    assert!(
    assert!(
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    assert_eq!(drawn.len(), ROWS.len(), "a code has two rows");
    assert_eq!(told, listed);
    cons : Tree → Forest → Forest
    fcons : Tree A → Forest A → Forest A
    fcons : Tree A → Forest A → Forest A
    fnil  : Forest A
    fnil  : Forest A
    for (code, text) in ROWS {
    if std::env::var_os("ANTT_BLESS_MATTER_MATCHES").is_some() {
    knot : Ring
    leaf : ℕ → Tree
    let (mut wrong, mut drawn) = (Vec::new(), String::new());
    let drawn: BTreeSet<&str> = ROWS.iter().map(|(code, _)| *code).collect();
    let listed: BTreeSet<&str> = CODES.iter().copied().collect();
    let not_drawn: BTreeSet<&str> = NOT_DRAWN.iter().map(|(code, _)| *code).collect();
    let path = concat!(
    let pinned = std::fs::read_to_string(path).unwrap_or_default();
    let told: BTreeSet<&str> = drawn.union(&not_drawn).copied().collect();
    nil : Forest
    node : A → Forest A → Tree A
    node : A → Forest A → Tree A
    node : Forest → Tree
    round : (i : 𝕀) → Ring [ i = 0 ↦ knot | i = 1 ↦ knot ]
    sizeF (fcons t f) = sizeT t
    sizeF (fcons t f) = sizeT t
    sizeF : Forest A → ℕ
    sizeF : Forest B → ℕ
    sizeF fnil        = zero
    sizeF fnil        = zero
    sizeT (node a f) = suc (sizeF f)
    sizeT (node a f) = suc (sizeF f)
    sizeT : Tree A → ℕ
    sizeT : {X : Type 0} → Tree X → ℕ
    t0 : T1
    t1 : T2 → T1
    u1 : T1 → T2
    }
    }
  a : T1 → ℕ
  a t0 = zero
  a y = zero
  abbrev mutual
  abbrev mutual
  abbrev pub f : (p : ℕ × ℕ) → E2 (h p.0 , p.1) → ℕ
  abbrev pub gd : (x : ℕ) → D2 (k x) → ℕ
  abbrev pub t : (n p : ℕ) → G B k p n → ℕ
  b (u1 x) = a x
  b : T2 → ℕ
  b0 : Big
  b1 : Big → Big
  c : (f : B p) → G B k p (k p f)
  c : L → L
  c0 : Cq
  c1 : (l : Cq) → Cq
  c2 : (c d : ℕ) → E2 (c , d)
  cons : A → L A → L A
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
  cons : ℕ → L → L
  cons : ℕ → L → L
  d : D s
  d0 : (m : ℕ) → D2 m
  d1 : (m : ℕ) → D2 m → D2 m
  data Forest (A : Type 0) : Type 0 where
  data Forest (A : Type 0) : Type 0 where
  data Forest : Type 0 where
  data Ring : Type 0 where
  data T1 : Type 0 where
  data T2 : Type 0 where
  data Tree (A : Type 0) : Type 0 where
  data Tree (A : Type 0) : Type 0 where
  data Tree : Type 0 where
  ep : (c d : ℕ) → EP (record { x = d ; y = c }) c
  f (c t) = f t
  f (suc a) (suc b) = g a b
  f (suc a) zero = zero
  f (suc n) = f n
  f (suc n) = λ k s. g n k s
  f : (p : XY) → EP p (k p.x) → ℕ
  f : L {0} → ℕ
  f : ℕ → (k : 𝕀) → (s : ℕ [ k = 0 ↦ zero ]) → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f n0 = zero
  f p (c2 c d) = c
  f p (ep c d) = c
  f x (cons a l) = search (f _ l)
  f x nil = p
  f zero = zero
  f zero = λ k s. zero
  f zero b = zero
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  fs : (n : ℕ) → Fin n → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)
  fz : (n : ℕ) → Fin (suc n)
  fz : (n : ℕ) → Fin (suc n)
  g (c t) = g t
  g (suc a) (suc b) = f b a
  g (suc a) zero = zero
  g (suc n) = λ k s. f n k s
  g : L {1} → ℕ
  g : ℕ → (k : 𝕀) → (s : ℕ [ k = 0 ↦ zero ]) → ℕ
  g : ℕ → ℕ → ℕ
  g n0 = zero
  g zero = λ k s. zero
  g zero b = zero
  gd x (d0 m) = zero
  gd x (d1 m t) = suc (gd x t)
  holds : (n : ℕ) → Holds n
  k : Bool → ℕ
  k false = zero
  k true = zero
  l0 : L b
  l1 : L b → L b
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ pt | i = 1 ↦ pt ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ pt | i = 1 ↦ pt ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ pt | i = 1 ↦ pt ]
  n0 : L
  nil : L
  nil : L
  nil : L A
  nil : Vec zero
  nil : Vec zero
  nil : Vec zero
  p : (i : 𝕀) → W [ i = 0 ↦ w0 | i = 1 ↦ w0 ]
  pt : S¹
  pt : S¹
  pt : S¹
  pub f : A → L A → P
  pub x : ℕ
  pub y : ℕ
  q : Q x
  rf : Eq x x
  Shape (suc n) = ℕ → Shape n
  Shape : ℕ → Type 0
  Shape zero    = ℕ
  size (suc n) = suc (size n)
  size : ℕ → ℕ
  size zero    = zero
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  sw : (l : Cq) (i : 𝕀) → Cq [ i = 0 ↦ c1 l | i = 1 ↦ c1 l ]
  t n p (c f) = zero
  true : Bool
  true : Bool
  true : Bool
  true : Bool
  true false : Bool
  true false : Bool
  w0 : W
  w0 : W zero
  w1 : W → W
  ws : (m k : ℕ) → W k → W (suc m)
  z0 : Z0 zero
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`matter_matches.golden.txt`). Nothing else reads the fields that no word prints. WHAT IT DOES NOT PIN: a term that no word of the message prints, which the report writes as `{"term": null}`
//! difference: each datum is to be true of its text. (The words of these findings are pinned on samples built by hand, in `matches_words`, and on texts in `matches_words_of_texts`.)
//! The findings of the compiler of matches, each on a real text: its kind, its place, and its data as the report's `matter` has them, pinned in the golden text beside this file
//! whatever the term is; the fields of the codes in [`NOT_DRAWN`]; what a field holds elsewhere, where it is absent in its row; and a form of a small enum that no row reaches. To make it anew: `ANTT_BLESS_MATTER_MATCHES=1 cargo test -p antt-elab --lib tests::matter_matches::`; then READ its
/// A code, and a text whose last refused declaration is first refused under it.
/// Each row's text is refused under the row's code, by a finding of the compiler of matches; and its place and its data are what the golden text has.
/// Every code of a match's refusal has a row, or is said to have none: so a code that is added must be drawn too.
/// The codes that no row draws, each with why.
];
];
a : Tree → ℕ
a t = elim t as (λ _. ℕ) [ leaf n ↦ n | node (f → h) ↦ zero ]
abbrev n1 : ℕ
abbrev n10 : ℕ
abbrev n2 : ℕ
abbrev n3 : ℕ
abbrev pub ap6 : (m : ℕ) → (Fin (suc m) → ℕ) → ℕ
abbrev pub f : (a b : ℕ) → L b → ℕ
abbrev pub f : (g : ℕ → ℕ) (a : ℕ) → Holds (g a) → ℕ
abbrev pub f : (i : 𝕀) (c n : ℕ) (e : Id ℕ c n) (y : ℕ [ i = 0 ↦ n ]) → ℕ
abbrev pub f : (i : 𝕀) (p : ℕ × ℕ) (y : ℕ [ i = 0 ↦ p.0 ]) → ℕ
abbrev pub f : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) → ℕ
abbrev pub f : (i : 𝕀) → Bool → (ℕ [ i = 0 ↦ zero ])
abbrev pub f : (ℕ → ℕ) → ℕ
abbrev pub f : Bool → (k : 𝕀) → [ k = 0 ] → ℕ
abbrev pub f : L → ℕ
abbrev pub f : {n : ℕ} → W (suc n) → ℕ
abbrev pub f : ℕ
abbrev pub f : ℕ
abbrev pub f : ℕ × ℕ → ℕ
abbrev pub f : ℕ × ℕ → ℕ
abbrev pub f : ℕ → ℕ
abbrev pub f : ℕ → ℕ
abbrev pub f : ℕ → ℕ
abbrev pub f : ℕ → ℕ
abbrev pub f : ℕ → ℕ
abbrev pub f : ℕ → ℕ
abbrev pub f : ℕ → ℕ
abbrev pub f : ℕ → ℕ → ℕ
abbrev pub f : ℕ → ℕ → ℕ
abbrev pub f : ℕ → ℕ → ℕ
abbrev pub f3 : (w : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (y : ℕ) → Eq w (k y) → ℕ
abbrev pub fz0 : (n : ℕ) → S¹ → Z0 n → ℕ
abbrev pub g : (A : Type 0) (a : A) → Id A a a → ℕ
abbrev pub g : Fin zero → ℕ
abbrev pub g : W → ℕ
abbrev pub g : ℕ → ℕ
abbrev pub g : ℕ → ℕ
abbrev pub h6 : ℕ → ℕ
abbrev pub idt : {A : Type 0} → A → A
abbrev pub r : {a : ℕ} → Q a → L → ℕ
abbrev pub r : ℕ → Cq → ℕ
abbrev pub sw3 : Bool → S¹ → Bool
abbrev pub up : {a : ℕ} → Q a → Q (next a)
abbrev U : Bool → Type 0
abbrev ◌*◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
ap6 m f = zero
const NOT_DRAWN: &[(&str, &str)] = &[
const ROWS: &[(&str, &str)] = &[
data Bool : Type 0 where
data Bool : Type 0 where
data D (s : S¹) : Type 0 where
data EP : XY → ℕ → Type 0 where
data L {ℓ} : Type ℓ where
data S¹ : Type 0 where
data Vec : ℕ → Type 0 where
data Vec : ℕ → Type 0 where
data Vec : ℕ → Type 0 where
f (a , b , c) = a
f (a , b) = a
f (b1 (b1 x)) = b1 (f x)
f (b1 b0) = b0
f (n , k) zero = n
f (suc (n → h)) = h
f (suc k) j = k
f (suc n m) = n
f (suc n) (i , j) = n
f (suc n) = n
f (suc n) = λ i x. f n i x
f (suc n) m = m
f (suc n) m = m
f (suc n) m = m
f : (c : Bool) → U c → ℕ
f : (i : 𝕀) → (D (loop i) → ℕ) [ i = 0 ↦ λ _. zero ]
f : (i : 𝕀) → ℕ → (s : ℕ [ i = 0 ↦ zero ]) → ℕ
f : Big → Big
f : ℕ → (i : 𝕀) → ℕ
f : ℕ → (i : 𝕀) → ℕ [ i = 0 ↦ zero ] → ℕ
f : ℕ → ℕ
f : ℕ → ℕ → ℕ
f = elim (idt ?) [ zero ↦ zero | suc k ↦ k ]
f = elim [ nil ↦ zero | cons (a → h) t ↦ h ]
f = elim [ ws m k (r → h) ↦ h ]
f = elim [ zero ↦ zero | suc n ↦ n ]
f = elim [ zero ↦ zero | suc n ↦ n ]
f = elim [ zero ↦ zero | suc zero ↦ zero | suc (suc (m → h)) ↦ h ]
f a b (l1 t) = f (suc a) b t
f a b l0 = a
f b0 = b0
f false k = zero
f false r = zero
f g a (holds (suc m)) = m
f g a (holds zero) = zero
f i (a , b) y = a
f i (suc n) = n
f i (suc n) s = f 0 n zero
f i c n refl y = zero
f i d = zero
f i false = zero
f i true = zero
f i zero = zero
f i zero s = s
f n (suc m) = m
f n = elim n as (λ _. ℕ) [ zero ↦ zero ]
f n = suc (elim n [ zero ↦ zero ])
f true (k, suc n, m) = f false (k, n)
f true (k, zero, m) = zero
f true = zero
f true k = zero
f x = elim x [ ]
f zero = zero
f zero = zero
f zero = zero
f zero = λ i x. zero
f zero = λ m. m
f zero i = zero
f zero m = zero
f zero m = zero
f zero record { x = a } = a
f3 _ k y rf = y
fn each_finding_has_its_data() {
fn every_code_is_drawn_or_said_not_to_be() {
fz0 n (loop i) z0 = zero
fz0 n pt z0 = zero
g (fs k i) = zero
g (fz k) = zero
g (p i) = zero
g (suc n) = n
g (w1 (p i)) = zero
g (w1 (w1 t)) = suc (g t)
g (w1 w0) = zero
g = elim [ zero ↦ zero | suc m ↦ suc (g m) ]
g A a refl = zero
g n = n
g w0 = zero
g zero = zero
h (cons x {n = m} xs) = m
h (cons {n} {n = m} x xs) = m
h (cons {z = m} x xs) = m
h : {k : ℕ} → Vec k → ℕ
h : {k : ℕ} → Vec k → ℕ
h : {k : ℕ} → Vec k → ℕ
h nil = zero
h nil = zero
h nil = zero
h6 m = ap6 m (elim [ fz k ↦ zero | fs k (i → h) ↦ suc h ])
idt x = x
infixl 6 ◌+◌
infixl 7 ◌*◌
mod _ (A : Type 0) (P : Type 0) (p : P) where
mod _ (A : Type 0) where
mod _ (A B : Type 0) where
mod _ (B : ℕ → Type 0) (k : (p : ℕ) → B p → ℕ) where
mod _ (h : ℕ → ℕ) where
mod _ (k : ℕ → ℕ) where
mod _ (k : ℕ → ℕ) where
more (suc a) b = a
more : ℕ → ℕ
more zero b = b
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
n1 = suc zero
n10 = (n2 + n3) + (n2 + n3)
n2 = suc n1
n3 = suc n2
next a = suc a
pub data Bool : Type 0 where
pub data Bool : Type 0 where
pub data Bool : Type 0 where
pub data Cq : Type 0 where
pub data D2 : ℕ → Type 0 where
pub data E2 : ℕ × ℕ → Type 0 where
pub data Eq (x : ℕ → ℕ) : (ℕ → ℕ) → Type 0 where
pub data Fin : ℕ → Type 0 where
pub data Fin : ℕ → Type 0 where
pub data G (B : ℕ → Type 0) (k : (p : ℕ) → B p → ℕ) (p : ℕ) : ℕ → Type 0 where
pub data Holds : ℕ → Type 0 where
pub data L (b : ℕ) : Type 0 where
pub data L : Type 0 where
pub data L : Type 0 where
pub data Q (x : ℕ) : Type 0 where
pub data S¹ : Type 0 where
pub data S¹ : Type 0 where
pub data W : Type 0 where
pub data W : ℕ → Type 0 where
pub data Z0 : ℕ → Type 0 where
pub next : ℕ → ℕ
r (suc k) (c1 l) = r zero l
r (suc k) (sw l i) = r zero l
r (suc k) c0 = zero
r v (cons x l) = r (up v) l
r v nil = zero
r zero (c1 l) = zero
r zero (sw l i) = zero
r zero c0 = zero
record XY : Type 0 where
sq (suc n) i = λ j. n
sq : ℕ → (i j : 𝕀) → ℕ [ ]
sq zero i = λ j. zero
suc m * n = n + m * n
suc m + n = suc (m + n)
sw3 b pt = b
sw3 false (loop i) = false
sw3 true (loop i) = false
sym A a b p = elim p [ refl ↦ refl ]
U false = ℕ × ℕ
U true = ℕ × ℕ × ℕ
up v = q
use crate::matter::matches::CODES;
use std::collections::BTreeSet;
use super::matter_decl::{first_error, in_the_report};
zero * n = zero
zero + n = n
}
}
