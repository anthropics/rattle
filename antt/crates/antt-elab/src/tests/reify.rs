


























































































            "",
            "",
            "(a b : E) × (vs : List R.C) × Path R.C (run R vs b) y × Path R.C (run R vs a) (R.add x y)",
            "(a b : E) × Path ℕ (run nat nil a) x × Path ℕ (run alike nil b) (plus 1 1)",
            "(b : Box) × Path ℕ (elim b as (λ _. ℕ) [ box l ↦ nth 0 l 0 ]) x",
            "(by pairs (reify var) (no, no), 0)",
            "(e : E) × Path R.C (run R (cons x (cons (R.neg y) nil)) e) (R.add x (R.neg y))",
            "(e : E) × Path ℕ (by_function (λ i. g (i, n)) e) (plus (g (3, n)) 1)",
            "(e : E) × Path ℕ (deeper 0 vs e) (plus (plus 1 (minus x)) x)",
            "(e : E) × Path ℕ (last (f (laws s r) 0 (of_top (to_top e))) nil e) x",
            "(e : E) × Path ℕ (last (of_top (to_top e)) nil e) x",
            "(e : E) × Path ℕ (last n (cons 1 nil) e) (plus n 1)",
            "(e : E) × Path ℕ (run nat nil e) (minus x)",
            "(e : E) × Path ℕ (run nat nil e) (of_top (to_top e))",
            "(e : E) × Path ℕ (run nat nil e) 1 × Path ℕ (run nat nil e) 1",
            "(e : E) × Path ℕ (run nat nil e) x",
            "(e : E) × Path ℕ (shut nil e) x",
            "(e : E) × Path ℕ x (run nat nil e)",
            "(e : Op) × Path (ℕ × ℕ) ((by_op p nil e).0, (by_op p nil e).1) (any p p)",
            "(e : Op) × Path (ℕ → ℕ) (λ n. by_op f nil e n) (any f f)",
            "(e : Op) × Path Square (λ i j. by_op s nil e i j) (λ i j. any s s i j)",
            "(e : Op) × Path ℕ (by_number (cons x (cons y nil)) e) (plus y 0)",
            "(e : Op) × Path ℕ (with_top (cons x nil) e) (beside (erased y) x x)",
            "(e : Two) × Path ℕ (at_ends e (λ p. p 0)) 0",
            "(h : Le x x) → Le (first y (size h)) x",
            "(l : List ℕ) × Path ℕ (nth 0 l 0) x",
            "(let q : One each (each.add x y) × One each (each.add x y) = (reify var, reify var) in by each q.0 no, 0)",
            "(let q : One pairs (pairs.add x y) = reify var in by pairs q no, 0)",
            "(let q : One pairs (pairs.add x y) = reify var in λ _. pairs.add x y, x)",
            "(p : Path (Type 0) ℕ E) → (e : E) × ((i : 𝕀) → p i [ i = 0 ↦ run nat nil e | i = 1 ↦ con x ])",
            "(r : ℕ → ℕ) × (e : E) × Path ℕ (by_function r e) x",
            "(s : S) × Path (Type 0) (says_so vs s) (Path ℕ x 1 → Path ℕ 1 x)",
            "(t : Tree) × (e : E) × Path ℕ (at_the_root t e) x",
            "(vs : List (ℕ → ℕ)) × (e : Op) × Path (ℕ → ℕ) (pointwise vs e) (any f f)",
            "(vs : List R.C) × (es : E × E) × Path R.C (run R vs es.1) y × Path R.C (run R vs es.0) x",
            "(vs : List ℕ) × (e : E) × Path (List ℕ) (of_numbers vs e) (cons x nil)",
            "(vs : List ℕ) × (e : Op) × Path ℕ (by_grown l h vs e) (h l.law x x)",
            "(vs : List ℕ) × (e : Op) × Path ℕ (by_shut vs e) x",
            "(vs : List ℕ) × (s : S) × Path (Type 0) (says_shut vs s) (Le x 1)",
            "(vs : List ℕ) × Path (List ℕ) vs vs",
            "(vs : Snoc (Type 0)) × (e : Op) × Path (Type 0) (arrows ℕ vs e) (E → Two)",
            "(vs : Snoc (Type ℓ)) × (e : Op) × Path (Type ℓ) (arrows P vs e) (E → P)",
            "(vs : Snoc ℕ) × (e : Op) × Path ℕ (from_the_start vs e) x",
            "0",
            "0",
            "0",
            "0",
            "0",
            "0",
            "0",
            "0",
            "0",
            "1",
            "1",
            "1",
            "1",
            "1",
            "1",
            "1",
            "1",
            "1",
            "1.0",
            "`add` and `sub` both read `plus x x`",
            "`add` and `sub` both read",
            "`box` is no name of",
            "`le` hands an expression to no evaluator that unfolds here",
            "`Path ℕ x 1` does not hold by `refl`",
            "`reify` read `{t}` as one atom; if an operation computes there, first rewrite it to a copy that does not unfold, as in `simp L (reify …)`"
            "`Tree`, which is no type of lists",
            "a line of types that varies",
            "abbrev q : (x : ℕ) → (vs : List ℕ) × {goal}\nq x = reify var\n\nis : (x : ℕ) → Path {of} (q x).1 ({found})\nis x = λ _. {found}"
            "abbrev q : {goal}\nq p = reify\n\nis : (p : (ℕ × ℕ) × ℕ) → Path Two (q p).0 ({is})\nis p = λ _. {is}"
            "add (con 3) (var 0)",
            "add (neg (var 0)) (var 0)",
            "add (neg (var 0)) (var 1)",
            "add (var 0) (var 1)",
            "add (var 1) (var 0)",
            "add (var 1) (var 0)",
            "add (var 3) (con 1)",
            "box",
            "does not give atom 0 the outermost element",
            "E",
            "each",
            "each.add x y",
            "given (le (var 0) (con 1)) (le (con 1) (var 0))",
            "given (le (var 0) (var 0)) (le (var 1) (var 0))",
            "given (le (var 0) (var 1)) (both (le (add (var 1) (con 1)) (var 0)) (le (con 0) (var 1)))",
            "is stuck on the field of type `E`",
            "Le x y → Le (plus y 1) x × Le 0 y",
            "mod _ (x y : ℕ) (size : Le x x → ℕ) where\n  abbrev q : Said ({goal})\n  q = reify var\n  is : Path S q.1 ({found})\n  is = λ _. {found}"
            "mod _ {binders} where\n  abbrev q : {goal}\n  q = reify (ov, var, atom)\n  is : Path {of} q.{field} ({found})\n  is = λ _. {found}"
            "mod _ {binders} where\n  abbrev q : {goal}\n  q = reify var\n  is : Path E q.{field} ({found})\n  is = λ _. {found}"
            "name the look-up in the `unfolding` line",
            "names another field",
            "names another field",
            "names its expression more than once",
            "names its expression more than once",
            "names its expression more than once",
            "names no constructor of `List ℕ`",
            "neg (var 0)",
            "no type of lists of the evaluator's values",
            "not used: `same`",
            "OfU (At (ℕ × ℕ) ((some (ℕ × ℕ)).0, (some (ℕ × ℕ)).1))",
            "OfW (lines (cons (λ i j. minus y) nil) (cons (λ i j. minus y) nil))",
            "OfW (pairs (nil, minus y) (nil, minus y))",
            "One (over f (laws s r)) (f (laws s r) x (g (laws s r)))",
            "One alike (plus x x)",
            "One functions (any (any (λ m. m) minus) (plus n))",
            "One functions (λ m. any minus minus m)",
            "One nat 1 × Path ℕ x 1",
            "One R (R.add (R.lit 3) (R.lit n))",
            "One R (R.add (sum (λ i. f i)) (sum f))",
            "One R (R.add y (R.neg (R.neg x)))",
            "One R (run R (cons x (cons y nil)) (neg (var 1)))",
            "ov",
            "ov",
            "pairs",
            "pairs",
            "pairs",
            "pairs.add x y",
            "pairs.add x y",
            "pairs.add x y",
            "pt (uv 0)".to_string(),
            "reads `x`, and it is not among the values",
            "reads `ℕ`, and the list names no constructor of `S`",
            "S",
            "Said ((n : ℕ) → Le n x)",
            "sub (var 0) (neg (var 1))",
            "the right end of a path",
            "twice (var 0)",
            "twice (var 0)",
            "two paths",
            "U",
            "var 1",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "var",
            "W",
            "W",
            "which is no type of lists",
            "{rings}it : (x y : {ring}.C) → Path {ring}.C ({t}) ({t}) × ℕ\nit x y = {body}"
            "{text}mod _ (y : ℕ) where\n  abbrev q : {goal}\n  q = reify (uv, wv)\n  is : Path {of} q.1 ({found})\n  is = λ _. {found}"
            ("Op", "oo (ov 0) (ov 1)"),
            ("Op", "oo (ov 1) (ov 2)"),
            ("Op", "ov 0"),
            0,
            0,
            1,
            1,
            assert!(d.steps.elaboration < 45_000, "{}", d.steps.elaboration);
            assert!(it.steps.elaboration < 60_000, "{}", it.steps.elaboration);
            assert!(said.contains(says), "{goal}: {said}");
            assert_eq!(d.status, Status::Admitted);
            assert_eq!(said.is_empty(), says.is_empty(), "{goal}: {said}");
            format!("wl {both}"),
            format!("wp i1 i2 {both}"),
            let c = check_file(&src, stack);
            let it = c.decls.last().expect("declared");
            let said = String::from_iter(it.errors.iter().map(|e| e.message.to_string()));
            return String::new();
            twice,
            twice,
            twice,
            twice,
            twice,
        "abbrev D : Type 0 → Type 0\nD A = A × A\n\nit : {goal}\nit = reify"
        "axiom too : Unit {0} × ℕ → Unit {0} × ℕ → Unit {0} × ℕ\naxiom pick : Unit {0} × ℕ → ℕ → ℕ\n\
        "Le x 1 → ".repeat(12),
        "{PRE}\nabbrev dup : ℕ → ℕ\ndup x = plus x x\n\nabbrev up : Ring\nup = record {{ C = ℕ; lit = λ n. n; add = plus; neg = suc }}\n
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
        ("(e : E) × Path ℕ (run nat vs e) 1", "E", "con 1"),
        ("(e : Two) × Path ℕ (two_ways e) x", "", "not used: `under`"),
        ("each", "each.add x y", "(by each (reify var) cc, 0)", 1),
        ("everywhere (λ n. plus n (on_pairs (p.0, n)))", None),
        ("everywhere (λ n. plus n (on_pairs p))", Some("under two")),
        ("Held ((h : Le x x) → D (laws s r) h)", ""),
        ("Held ((n : ℕ) → N (grown 24 l h n n))", ""),
        ("Held ((n : ℕ) → N (preds 400 n))", ""),
        ("Held (Path ℕ (plus x x) x)", "2", ("C", "atom 0")),
        ("OfU (Map (λ B. Prod E B))", "U", "mp (uv 0)".to_string()),
        ("OfW (of_two minus minus)", "W", "wv 0".to_string()),
        ("OfW (times 2 y)", "W", "ws 2 (wv 0)".to_string()),
        ("on_functions (λ a b. plus a b)", Some("one")),
        ("on_pairs ((p.0.0, p.0.1), p.1)", Some("two")),
        ("One doubled (swap (n, 0))", "1", "neg (var 0)"),
        ("One doubled (swap p)", "1", "var 0"),
        ("One nat (plus (g p) (g (p.0, p.1)))", "1", "twice (var 0)"),
        ("One nat (plus (suc n) (suc 1))", "1", "add (var 0) (con 2)"),
        ("One nat x", "(var, con)", "`con` is no name of"),
        ("One nat x", "(← var)", "`← var` is no name of"),
        ("One nat x", "add", "`add` is no name of"),
        ("One nat x", "zero", "`zero` is no name of"),
        ("One R (R.add x x)", "1", "twice (var 0)"),
        ("pairs", "(y.1, x.0)", "(by pairs (reify var) no, 0)", 0),
        ("pairs", "any x y", "(by pairs (reify var) no, 0)", 0),
        ("pairs", "pairs.add x y", "(by pairs (reify var) no, 0)", 1),
        ));
        ));
        ));
        ));
        ));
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
        // (it is written so; no operation is there; the refusal is of another term, or of another kind)
        abbrev mutual\n  ev : G → ℕ\n  ev leaf = n0\n  ev (guard x y) = pick (test x) (ev y)\n  \
        antt_terms::with_large_stack(move |stack| {
        assert!(said.contains("took as atoms 0"), "{said}");
        assert!(said.contains(says), "{goal}: {said}");
        assert_eq!((last.status, last.notes.len()), (Status::Admitted, 0));
        assert_eq!(both, [times; 2], "{said}");
        assert_eq!(said, "", "{goal}");
        assert_eq!(said, "", "{goal}");
        assert_eq!(said, "", "{goal}");
        assert_eq!(said, "", "{goal}");
        assert_eq!(said, "", "{goal}");
        assert_eq!(said.is_empty(), found.is_some(), "{term}: {said}");
        axiom p : Unit {0} × ℕ\naxiom n0 : ℕ\ndata G : Type 0 where\n  leaf : G\n  guard : G → G → G\n\
        for d in &c.decls[c.decls.len() - 7..] {
        format!("{by}it : (x : ℕ) → Path ℕ ({t}) ({t})\nit x = by (reify var) (λ _. neg (var 0))")
        format!("{}: {}", d.name, errors.chain(notes).collect::<String>())
        let both = [&*told, "as one atom"].map(|it| said.matches(it).count());
        let c = check_file(&src, stack);
        let c = check_file(&src, stack);
        let c = check_file(&src, stack);
        let errors = d.errors.iter().map(|e| e.message.to_string());
        let goal = format!("(p : (ℕ × ℕ) × ℕ) → (e : Two) × Path ℕ (closed p e) ({term})");
        let is = found.unwrap_or("one");
        let last = c.decls.last().expect("declared");
        let notes = d.notes.iter().map(|it| it.1.clone());
        let open = |s: &Status| !matches!(s, Status::Admitted | Status::Axiom);
        let p = if goal.starts_with("(p ") { "p" } else { "" };
        let said = told(&format!(
        let said = told(&format!(
        let said = told(&format!(
        let said = told(&format!(
        let said = told(&format!(
        let said = told(&format!(
        let said = told(&format!(
        let said = told(&format!("it : (x : ℕ) → {goal}\nit x {p} = reify {list}"));
        let Some(d) = c.decls.iter().find(|d| open(&d.status)) else {
        let src = format!("{PRE}\n{text}  it : {goal}\n  it = reify (var, atom, ov)\n");
        let told = format!(
        nest("dup", 12),
        nest("suc", 400),
        q : (e : G) × Path ℕ (ev e) (pick p n0)\nq = reify",
        String::from_iter((0..30).map(|n| format!("let y{} : ℕ = plus y{n} y{n} in ", n + 1)))
        test : G → Unit {0} × ℕ\n  test leaf = p\n  test (guard x y) = too (test x) (test y)\n\
        }
        });
        };
    ));
    );
    );
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(!told(text).contains("was called while"));
    assert!(said.contains("more than 1000000 fields"), "{said}");
    assert!(said.contains("not used: `same`"), "{said}");
    assert!(said.contains("took as atoms 0: `suc x`, 1: `x`."), "{said}");
    assert!(said.contains("waits until that is known"), "{said}");
    assert_eq!(said, "");
    assert_eq!(said, "");
    assert_eq!(told(text), "");
    assert_eq!(told(text), "");
    assert_eq!(told(text), "");
    assert_eq!(told(text), "");
    assert_eq!(told(text), "");
    assert_eq!(told(text), "");
    assert_eq!(told(text), "");
    for (goal, field, (of, found)) in [
    for (goal, field, found) in [
    for (goal, found) in [
    for (goal, list, says) in [
    for (goal, of, found) in [
    for (goal, of, found) in [
    for (goal, says) in [
    for (ring, t, body, times) in [
    for (term, found) in [
    let binders = "(R : Ring) (x y : R.C) (n : ℕ) (sum : (ℕ → R.C) → R.C) (f : ℕ → R.C) (p : ℕ × ℕ) (g : ℕ × ℕ → ℕ)";
    let binders = "{ℓ} (P : Type ℓ) (x y : ℕ) (f : ℕ → ℕ) (p : ℕ × ℕ) (s : Square)";
    let both = "(wv 0) (wv 0)";
    let by = "axiom by : {t : ℕ} (q : One nat t) → Path E q.1 (neg (var 0)) → Path ℕ t t\n\n";
    let by = "axiom by : {t : ℕ} → One nat t → Path ℕ t t\n\n";
    let goal = format!("{}ℕ{}", "D (".repeat(20), ")".repeat(20));
    let it = |t: &str| {
    let nest = |with: &str, deep| (0..deep).fold("x".to_string(), |t, _| format!("{with} ({t})"));
    let rings = "abbrev pairs : Ring\npairs = record { C = ℕ × ℕ; lit = λ n. (n, n); add = λ a b. (plus a.0 b.0, plus a.1 b.1); neg = λ a. a }\n
    let said = told(
    let said = told(&format!(
    let said = told(&format!("{by}it : Path ℕ 1 1\nit = by (reify var)"));
    let said = told(&format!("{by}it : ℕ\nit = by (reify var) 0"));
    let said = told(&it("plus (suc x) x"));
    let src = format!(
    let src = format!("{PRE}\n{text}\n");
    let src = format!("{PRE}\n{}\n", it("minus x"));
    let text = "abbrev big : {A : Type 0} → ℕ → (A → A) → A → A
    let text = "abbrev level : (e : Two) × Path (Type 0) (at_levels e) (K {1})\nlevel = reify\n
    let text = "axiom later : {A : Type 0} → ((A → ℕ) → A → A → ℕ) → A → ℕ\n
    let text = "axiom later : {A : Type 0} → (A → One nat 1) → ℕ\n\nit : ℕ\nit = later {A = _} (λ h. reify var)";
    let text = "axiom later {ℓ} : (Type ℓ → ℕ) → Type ℓ → ℕ\n
    let text = "data H : Type 0 where
    let text = "data Low : Type 0 where
    let text = "data Prod (A B : Type 0) : Type 0 where
    let text = "data Z : Type 0 where
    let text = "it : (x : ℕ) (h : One nat 1 × Path ℕ x 1) → One nat 1 × Path ℕ x 1\nit x h = first_of (reify var, assumption)";
    let twice = ("Op", "oo (ov 0) (ov 0)");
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
    });
    });
    };
  abbrev ez : List ℕ → Z → ℕ
  abbrev high : List R.C → High → Type 1
  abbrev line : (e : Two) × Path ℕ (on_a_line along p i e) (along (λ j. plus (p j) (p i)))\n  line = reify
  abbrev low : List R.C → Low → Type 0
  abbrev rh : H → V i A B eq
  abbrev rp : (e : Two) → Path (V i A B eq) (g e) (g e)
  add : C → C → C
  add : E → E → E
  atom : ℕ → C
  both : S → S → S
  box : List ℕ → Box
  C : Type 0
  cle : E → E → C
  con : ℕ → E
  cons : A → List A → List A
  eq : E → E → High
  ez vs (zl a) = along (λ j. plus (p j) (ez vs a))
  ez vs (zv n) = nth 0 vs n
  given : S → S → S
  guard : E → E → C → C
  high ρ (eq a b) = Eq (run R ρ a) (run R ρ b)
  high ρ (high_high p q) = high ρ p → high ρ q
  high ρ (low_high p q) = low ρ p → high ρ q
  high_high : High → High → High
  hp : Two → Two → H
  i1 : I1
  i2 : I2
  imp : C → C → C
  is_under : Path Two line.0 (under one)\n  is_under = λ _. under one\n
  it : (e : H) × Path (V i A B eq) (rh e) (any (lp (g two) i) (lp (g two) i))
  it : (vs : List ℕ) × (e : Z) × Path ℕ (ez vs e) (along (λ j. plus (p j) (hcom 0 1 x [ ])))
  it = reify zv";
  it = reify";
  law : Path ℕ zero zero
  le : E → E → Low
  le : E → E → S
  leaf : Tree
  lin : Snoc A
  lit : ℕ → C
  low ρ (le a b) = Le (run R ρ a) (run R ρ b)
  low_high : Low → High → High
  mixed : E → Two → C
  mp pt : U → U
  neg : C → C
  neg : E → E
  nil : List A
  node : ℕ → (ℕ → Tree) → Tree
  one two : Two
  oo : Op → Op → Op
  ov : ℕ → Op
  rh (hp a b) = any (rp a i) (rp b i)
  rp (under a) = lp (g (under a))
  rp one = lp (g one)
  rp two = lp (g two)
  same : E → E
  snoc : Snoc A → A → Snoc A
  step : ℕ → ℕ
  sub : E → E → E
  suc : ℕ → ℕ
  t : (x y : R.C) → (ρ : List R.C) × (s : High) × Path (Type 1) (high ρ s) (Le x y → Eq x y → Eq y x)
  t x y = reify var
  twice : E → E
  under : Two → Two
  uv : ℕ → U
  var : ℕ → E
  w1 : W → W
  w2 : W → W → W
  wl wm : W → W → W
  wp : I1 → I2 → W → W → W
  ws : ℕ → W → W
  wv wc : ℕ → W
  zero : ℕ
  zl : Z → Z
  zv : ℕ → Z
"#;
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `reify L` finds the expressions for a proof by reflection (spec §4.13), end to end.
/// A clause and a term are held together up to η, and under binders that the parts do not name. With no atoms there is no list.
/// A clause may hand a field to another evaluator, or to the same at other parameters, and may be a function type or a pair of types.
/// A function can name a variable by its type alone.
/// a look-up that goes by the number first; clauses that meet in one field while nothing reads the next; η at a square.
/// A part is read once, however often it stands in the term or in a clause and however many clauses go under a binder to it, and is asked once whether it is a constant.
/// An argument with a large normal form is not computed: in a record with a path, beside a bound variable, in a call that is refused. Nor is one that a call drops. A nest of stuck matches is read once.
/// In turn: a part at a type with one element; a left end, and an evaluator's clauses, written η-expanded; a list whose rest comes first; a part of a lower universe;
/// In turn: a type former that is applied in part; η where the clause's type waits for a field; one tuple at two types; one line at two numbers of dimensions; a field alone beside a call; one function at two places.
/// The ends of `rp e` name `e`, and at a `V` type conversion looks at them. An atom that is met under a dimension is made anew outside it.
/// The evaluators of a `mutual` block are fields of one value, and each is read.
/// What is said of the first declaration of `text` that is not admitted: its errors and its notes. Nothing if all are admitted.
abbrev alike : Ring
abbrev arrows {ℓ} : Type ℓ → Snoc (Type ℓ) → Op → Type ℓ
abbrev at_ends : (e : Two) → (Path ℕ (weigh e) (weigh e) → ℕ) → ℕ
abbrev at_levels : Two → Type 0
abbrev at_the_root : Tree → E → ℕ
abbrev by_function : (ℕ → ℕ) → E → ℕ
abbrev by_grown : Laws → (Path ℕ zero zero → ℕ → ℕ → ℕ) → List ℕ → Op → ℕ
abbrev by_number : List ℕ → Op → ℕ
abbrev by_op : {A : Type 0} → A → List A → Op → A
abbrev by_shut : List ℕ → Op → ℕ
abbrev closed : (ℕ × ℕ) × ℕ → Two → ℕ
abbrev deeper : ℕ → List ℕ → E → ℕ
abbrev doubled : Ring
abbrev each : Ring\neach = record { C = ℕ → ℕ; lit = λ n m. n; add = λ a b m. plus (a m) (b m); neg = λ a. a }\n
abbrev el : Snoc (Type 0) → U → Type 0
abbrev ew : List ℕ → W → ℕ
abbrev first : ℕ → ℕ → ℕ
abbrev forward : Snoc ℕ → List ℕ → List ℕ
abbrev from_the_end {ℓ} : {A : Type ℓ} → A → Snoc A → ℕ → A
abbrev from_the_start : Snoc ℕ → Op → ℕ
abbrev functions : Ring
abbrev grown : ℕ → Laws → (Path ℕ zero zero → ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
abbrev Held : Type 0 → Type 1
abbrev holds : List ℕ → Snoc (Type 0) → C → Type 0
abbrev keep : {A : Type 0} → Type 0 → A → Type 0
abbrev l1 : I1 → List ℕ
abbrev l2 : I2 → List E
abbrev last : ℕ → List ℕ → E → ℕ
abbrev law : Laws → Path ℕ zero zero
abbrev laws : (ℕ → ℕ) → (Path ℕ zero zero → Path ℕ zero zero) → Laws
abbrev nat : Ring
abbrev nth : {A : Type 0} → A → List A → ℕ → A
abbrev number_first : ℕ → List ℕ → ℕ
abbrev of_numbers : List ℕ → E → List ℕ
abbrev OfU : Type 0 → Type 1
abbrev OfW : ℕ → Type 0
abbrev on_a_line : ((𝕀 → ℕ) → ℕ) → {n : ℕ} → Path ℕ n n → 𝕀 → Two → ℕ
abbrev One : (R : Ring) → R.C → Type 0
abbrev over : (Laws → ℕ → ℕ → ℕ) → Laws → Ring
abbrev pointwise : List (ℕ → ℕ) → Op → ℕ → ℕ
abbrev pred : ℕ → ℕ
abbrev preds : ℕ → ℕ → ℕ
abbrev rest : List ℕ → List ℕ
abbrev run : (R : Ring) → List R.C → E → R.C
abbrev Said : Type 0 → Type 1
abbrev says : List ℕ → S → Type 0
abbrev says_shut : List ℕ → S → Type 0
abbrev says_so : List ℕ → S → Type 0
abbrev Square : Type 0
abbrev to_one : Two → ℕ\nto_one one = of_top (to_top (con 0))\nto_one two = 0\nto_one (under a) = 1\n
abbrev two_ways : Two → ℕ
abbrev wide : Ring\nwide = record {{ C = ℕ; lit = λ n. n; add = λ a b. any (any (plus a b) 300) 300; neg = minus }}\n
abbrev with_top : List ℕ → Op → ℕ
alike = record { C = ℕ; lit = λ n. n; add = plus; neg = λ x. x }
arrows D env (oo a b) = arrows D env a → arrows D env b
arrows D env (ov i) = from_the_end D env i
at_ends (under a) k = 0
at_ends one k = k (λ _. weigh one)
at_ends two k = 0
at_levels (under a) = at_levels a
at_levels one = K {0}
at_levels two = K {1}
at_the_root t e = elim e as (λ _. ℕ) [ con n ↦ n | add _ _ ↦ 0 | sub _ _ ↦ 0 | twice _ ↦ 0 | same _ ↦ 0 | neg _ ↦ 0 | var i ↦ elim t as (λ _. ℕ) [ leaf ↦ 0 | node x _ ↦ x ] ]
axiom any : {A : Type 0} → A → A → A
axiom At : (A : Type 0) → A → Type 0
axiom beside : Top → ℕ → ℕ → ℕ
axiom by : (R : Ring) {t : R.C} (q : One R t) → Path E q.1 (con 0) → Path R.C t t\n\naxiom no : Path E (con 1) (con 1)\n\n";
axiom erased : ℕ → Top
axiom everywhere : (ℕ → ℕ) → ℕ
axiom Le : ℕ → ℕ → Type 0
axiom lines : List ((i : 𝕀) → ((j : 𝕀) → ℕ [ ]) [ ]) → List ((i j : 𝕀) → ℕ [ ]) → ℕ
axiom Map : (Type 0 → Type 0) → Type 0
axiom minus : ℕ → ℕ
axiom of_top : Top → ℕ
axiom of_two : (ℕ → ℕ) → (ℕ → ℕ) → ℕ
axiom on_functions : (ℕ → ℕ → ℕ) → ℕ
axiom on_pairs : (ℕ × ℕ) × ℕ → ℕ
axiom pairs : List ℕ × ℕ → List E × ℕ → ℕ
axiom plus : ℕ → ℕ → ℕ
axiom some : (A : Type 0) → A
axiom swap : ℕ × ℕ → ℕ
axiom times : ℕ → ℕ → ℕ
axiom to_top : E → Top
axiom weigh : Two → ℕ
big (suc n) s = big n (λ x. s (s x))
big zero s = s
bound : (x : ℕ) (D : Le x x → Type 0) → Held ((h : Le x x) → {2}D h)\nbound x D = reify (var, atom)\n
by_function ρ e = elim e as (λ _. ℕ) [ con n ↦ n | add (_ → a) (_ → b) ↦ plus a b | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ minus a | var i ↦ ρ i ]
by_grown l h env (oo a b) = grown 24 l h (by_grown l h env a) (by_grown l h env b)
by_grown l h env (ov i) = nth 0 env i
by_number env (oo a b) = plus (by_number env a) (by_number env b)
by_number env (ov i) = number_first i env
by_op d env (oo a b) = any (by_op d env a) (by_op d env b)
by_op d env (ov i) = nth d env i
by_shut env (oo a b) = plus (by_shut env a) (by_shut env b)
by_shut env (ov i) = shut_nth env i
closed p (under a) = everywhere (λ n. plus n (closed p a))
closed p one = on_functions plus
closed p two = on_pairs p
const PRE: &str = r#"data ℕ : Type 0 where
data Box : Type 0 where
data C : Type 0 where
data E : Type 0 where
data High : Type 0 where
data I1 : Type 0 where
data I2 : Type 0 where
data K {ℓ} : Type 0 where
data List (A : Type 0) : Type 0 where
data Op : Type 0 where
data S : Type 0 where
data Snoc {ℓ} (A : Type ℓ) : Type ℓ where
data Tree : Type 0 where
data Two : Type 0 where
data U : Type 0 where
data W : Type 0 where
deeper d env (add a b) = plus (deeper (suc d) env a) (deeper d env b)
deeper d env (con n) = n
deeper d env (neg a) = plus d (minus (deeper d env a))
deeper d env (same a) = 0
deeper d env (sub a b) = 0
deeper d env (twice a) = 0
deeper d env (var i) = nth 0 env i
doubled = record { C = ℕ; lit = λ n. n; add = plus; neg = λ x. swap (x, 0) }
el ts (mp a) = Map (Prod (el ts a))
el ts (pt a) = At (el ts a) (some (el ts a))
el ts (uv i) = from_the_end ℕ ts i
ew vs (w1 c) = of_two (λ n. ew vs c) (λ n. ew vs c)
ew vs (w2 c d) = of_two (λ n. ew vs c) (λ n. minus (ew vs d))
ew vs (wc n) = n
ew vs (wl c d) = lines (cons (λ i j. ew vs c) nil) (cons (λ i j. ew vs d) nil)
ew vs (wm c d) = times (ew vs c) (ew vs d)
ew vs (wp a b c d) = pairs (l1 a, ew vs c) (l2 b, ew vs d)
ew vs (ws n d) = times n (ew vs d)
ew vs (wv i) = nth 0 vs i
first a b = a
fn a_goal_that_is_too_wide_says_so() {
fn a_universe_tells_two_clauses_apart() {
fn an_evaluator_may_end_in_a_path_at_a_dimension() {
fn an_operation_that_has_computed_is_told_beside_the_refusal() {
fn goals_that_convert_get_one_expression() {
fn it_waits_for_its_goal() {
fn levels_dimensions_and_a_type_with_one_element() {
fn statements_are_read_over_terms() {
fn the_atoms_are_told_unless_all_goes_well() {
fn the_cost_follows_the_nodes_of_the_term() {
fn the_expression_that_is_found() {
fn the_verdict_goes_by_neither_spelling_nor_order() {
fn told(text: &str) -> String {
fn two_evaluators_of_one_block_are_read() {
fn up_to_eta_and_under_binders() {
fn what_is_refused_says_why() {
fn what_names_no_variable_in_question_is_not_normalized() {
forward (snoc ys y) xs = forward ys (cons y xs)
forward lin xs = xs
from_the_end d (snoc xs x) (suc i) = from_the_end d xs i
from_the_end d (snoc xs x) zero = x
from_the_end d lin i = d
from_the_start env (oo a b) = plus (from_the_start env a) (from_the_start env b)
from_the_start env (ov i) = nth 0 (forward env nil) i
functions = record { C = ℕ → ℕ; lit = λ n m. n; add = any; neg = any (λ m. m) }
grown (suc n) l h a b = grown n (record { step = λ x. l.step (l.step x); law = l.law }) h a b
grown zero l h a b = h (law l) a b
Held G = (vs : List ℕ) × (ts : Snoc (Type 0)) × (c : C) × Path (Type 0) (holds vs ts c) G
holds env ts (atom i) = from_the_end ℕ ts i
holds env ts (cle a b) = Le (run nat env a) (run nat env b)
holds env ts (guard a b q) = Le (run nat env a) (run nat env b) → holds env ts q
holds env ts (imp p q) = holds env ts p → holds env ts q
holds env ts (mixed a b) = Path ℕ (run alike env a) (closed ((0, 0), 0) b)
is_two : Path Two level.0 two\nis_two = λ _. two\n
it : Top → ℕ\nit a = later (λ h y z. let q : (e : E) × Path ℕ (run nat (cons (h y) nil) e) (h z) = reify var in 0) a";
it : Type 1 → ℕ\nit P = later (λ Q. let q : (vs : Snoc (Type 1)) × (e : Op) × Path (Type 1) (arrows P vs e) (Q → P) = reify ov in 0) ℕ";
keep T a = T
l1 i1 = nil
l2 i2 = nil
last d env e = elim e as (λ _. ℕ) [ con n ↦ n | add (_ → a) (_ → b) ↦ plus a b | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ minus a | var i ↦ nth d env i ]
law l = l.law
laws s r = record { step = big 24 s; law = λ i. big 24 r (λ _. zero) i }
lets : (y0 : ℕ) → E\nlets y0 = {3}let q : One nat (plus (any y0 y30) y30) = reify var in q.1\n",
mod _ (A B : Type 0) (eq : Equiv A B) (i : 𝕀) (g : Two → V i A B eq) (lp : (x : V i A B eq) → Path (V i A B eq) x x) where
mod _ (along : (𝕀 → ℕ) → ℕ) (n : ℕ) (p : Path ℕ n n) (i : 𝕀) where
mod _ (along : (𝕀 → ℕ) → ℕ) (p : Path ℕ 0 0) (x : ℕ) where
mod _ (f : Laws → ℕ → ℕ → ℕ) (g : Laws → ℕ) (s : ℕ → ℕ) (r : Path ℕ zero zero → Path ℕ zero zero) (x : ℕ) (D : Laws → Le x x → Type 0) (N : ℕ → Type 0) (l : Laws) (h : Path ℕ zero zero → ℕ → ℕ → ℕ) where
mod _ (R : Ring) (Le : R.C → R.C → Type 0) (Eq : R.C → R.C → Type 1) where
nat = record { C = ℕ; lit = λ n. n; add = plus; neg = minus }
nest : (x : ℕ) → One wide (any (any (plus x (minus x)) 300) 300)\nnest x = reify var\n
nth d (cons x xs) (suc i) = nth d xs i
nth d (cons x xs) zero = x
nth d nil i = d
number_first (suc i) xs = number_first i (rest xs)
number_first zero xs = nth 0 xs 0
of_numbers env e = elim e as (λ _. List ℕ) [ con n ↦ nil | add (_ → a) _ ↦ a | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ a | var i ↦ elim (nth 0 env i) as (λ _. List ℕ) [ zero ↦ nil | suc _ ↦ nil ] ]
OfU T = (ts : Snoc (Type 0)) × (e : U) × Path (Type 0) (el ts e) T
OfW t = (vs : List ℕ) × (e : W) × Path ℕ (ew vs e) t
on_a_line along p i (under a) = along (λ j. plus (p j) (on_a_line along p i a))
on_a_line along p i one = p i
on_a_line along p i two = 0
One R t = (vs : List R.C) × (e : E) × Path R.C (run R vs e) t
over f l = record { C = ℕ; lit = λ n. n; add = f (record { step = l.step; law = λ i. l.law i }); neg = minus }
parameter : (x : ℕ) → (vs : List ℕ) × (e : E) × Path ℕ (deeper ({0}) vs e) x\nparameter x = reify var\n
pointwise env (oo a b) n = any (pointwise env a) (pointwise env b) n
pointwise env (ov i) n = nth minus env i n
pred (suc n) = n
pred zero = zero
preds (suc n) x = preds n (pred x)
preds zero x = x
record Laws : Type 0 where
record Ring : Type 1 where
record Top : Type 0 where
rest (cons x xs) = xs
rest nil = nil
run R env (add a b) = R.add (run R env a) (run R env b)
run R env (con n) = R.lit n
run R env (neg a) = R.neg (run R env a)
run R env (same a) = run R env a
run R env (sub a b) = R.add (run R env a) (R.neg (run R env b))
run R env (twice a) = R.add (run R env a) (run R env a)
run R env (var i) = nth (R.lit 0) env i
Said G = (vs : List ℕ) × (s : S) × Path (Type 0) (says vs s) G
says env (both p q) = says env p × says env q
says env (given p q) = says env p → says env q
says env (le a b) = Le (run nat env a) (run nat env b)
says_shut env (both p q) = says_shut env p × says_shut env q
says_shut env (given p q) = says_shut env p → says_shut env q
says_shut env (le a b) = Le (shut env a) (shut env b)
says_so env (both p q) = Top
says_so env (given p q) = (h : says_so env p) → keep (says_so env q) h
says_so env (le a b) = Path ℕ (run nat env a) (run nat env b)
shared : (x : ℕ) → One nat ({0})\nshared x = reify var\n\nlong : (x : ℕ) → One up ({1})\nlong x = reify var\n
shut : List ℕ → E → ℕ
shut env e = run nat env e
shut_nth : List ℕ → ℕ → ℕ
shut_nth = nth 0
Square = (i j : 𝕀) → ℕ [ ]
two_ways (under a) = plus (two_ways a) (closed ((0, 0), 0) a)
two_ways one = 0
two_ways two = 1
unit : (e : Two) × Path ℕ (to_one e) (of_top (to_top (con 1)))\nunit = reify";
use crate::session::{Status, check_file};
with_top env (oo a b) = beside (erased (with_top env a)) (with_top env a) (with_top env b)
with_top env (ov i) = nth 0 env i
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
