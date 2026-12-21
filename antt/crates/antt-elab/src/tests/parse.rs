































            "(sig f A) (unfolding g ◌+◌ M.h) (def f a)",
            "(sig f A) (unfolding g) (def f a)",
            "(unfoldable (abbreviation (pub (sig f A)))) (unfolding g) (def f a)",
            "(unfoldable (mutual",
            "(unfoldable (pub (sig f A)))",
            "1:10:",
            "1:12: Parse: expected the name",
            "1:13:",
            "1:16:",
            "1:16:",
            "1:17: Parse: expected the name",
            "1:17:",
            "1:18: Parse: expected `↦`, found `as`",
            "1:1:",
            "1:1:",
            "1:20:",
            "1:21:",
            "1:25:",
            "1:27:",
            "1:5:",
            "1:6: Parse: `as` is a reserved word and cannot name a binder",
            "1:8: Parse: expected an expression, found `as`",
            "1:8:",
            "1:8:",
            "1:8:",
            "2:15:",
            "2:1: Parse: this is neither a signature",
            "2:3:",
            "2:8:",
            "2:9:",
            "3:1:",
            "3:3:",
            "4:5:",
            "`abbrev` is written once",
            "`unfolding` takes only names, on a line of its own between a definition's signature and its clauses",
            "`→` cannot follow a `do` block",
            "`→` cannot follow a `do` block",
            "`↦` cannot continue the statement",
            "a `where`-bound function takes no mark",
            "abbrev : A\nabbrev = a",
            "abbrev abbrev f : A\nf = a",
            "abbrev data B : Type 0 where\n  t : B",
            "abbrev unfolding g\nf : A\nf = a",
            "cannot be declared as a name; rename the definition, or write it escaped wherever it is a name: `«abbrev»`",
            "cannot be declared as a name; rename the definition, or write it escaped wherever it is a name: `«unfolding»`",
            "cannot continue the declaration",
            "cannot go on",
            "data W {ℓ} (A : Type ℓ) : ℕ → Type ℓ where\n  infixr 5 ◌∷◌\n  nil : W A zero\n  ◌∷◌ : {n : ℕ} → A → W A n → W A (suc n)"
            "do a ; after (λ r. do b ; c) ; d",
            "do a ; b\n       c ; d\n         e\n         ; f ;\n         g",
            "do a ← g x ; after λ r. claim r a",
            "do let w = h ; let (u , v) : T = i ; let y = w in k y ; l",
            "do p ← q ; v ← regain p ; after λ r. do claim r v ; hold p",
            "do x ← record { y = a ; z = b } ; c",
            "do\n  a ← g x\n  after λ r. claim r a",
            "do\n  a\n  after (λ r. do\n    b\n    c)\n  d",
            "do\n  a\n  b\n  c\n  d e\n  f\n  g",
            "do\n  let w = h\n  let (u , v) : T = i\n  let y = w in k y\n  l",
            "do\n  p ← q\n  v ← regain p\n  after λ r. do\n    claim r v\n    hold p",
            "do\n  x ← a b\n  _ ← c\n  (y : A) ← d\n  (p , q) ← e\n  {z} ← f\n  g x\n  let w = h\n  let (u , v) : T = i\n  k w"
            "do\n  x ← record { y = a ; z = b }\n  c",
            "elim [ z ↦ do a ; b | s n ↦ do c ; d ]",
            "elim [ z ↦ do\n  a\n  b | s n ↦ do\n  c\n  d ]",
            "expected `=`, found `;` (note: the `;` at 1:23 is the record's",
            "expected a field name, found `(` (note: the `;` at 1:23 is the record's",
            "f (λ as. as) = z",
            "f : A\nunfolding g h = a",
            "f : A\nunfolding g ◌+◌ M.h\nf = a",
            "f : A\nunfolding\nf = a",
            "f : in_s do\n      A\n    → B",
            "f : W do\n      A\n    → B",
            "f = [ φ ↦ a ; ψ ↦ b ]",
            "f = [ φ ↦ do a ; ψ ↦ b ]",
            "f = a where\n  abbrev g : A\n  g = a",
            "f = a where\n  b : T ; c : T",
            "f = a where\n  g : A\n  unfolding h\n  g = a",
            "f = do a ;\n       b",
            "f = do a\n       ; b",
            "f = do\n  let x = b\n  in x",
            "f = g coe 0 1 (i. A) coe 1 0 (j. A) λ x. do\n      a\n    b",
            "f = record { x = do a ; (b) }",
            "f = record { x = do a ; b ; y = c }",
            "f = record { x = do v ← a ; b v }",
            "f = record {\n  x = do\n    a ; b\n    c;\n}",
            "f = λ (as , b). b",
            "f n = elim n [ s as ↦ as ]",
            "from a use b as com\nfrom c use d",
            "from B use syntax q {◌}\n\nf = q { a..b }\n",
            "from B use z\n",
            "h_1 = z\nf as bs = as",
            "indent it past the statements' column",
            "mod _ (x : A) where\n  f : A\n  unfolding g\n  f = a",
            "not needed, and not allowed",
            "not needed, and not allowed",
            "only a definition has a body",
            "only a definition has a body",
            "pub abbrev f : A\nf = a",
            "put the `unfolding` line under the enclosing definition's signature",
            "record { x = (do a ; b) ; y = do c ; }",
            "record { x = (do\n  a\n  b) ; y = do c }",
            "rw e ((Prim.omega)) steps 3000",
            "rw e (Prim.omega) steps 3000",
            "separated by `|`, not `;`",
            "several names go in parentheses, with commas",
            "the `;` after it is the record's",
            "the `;` at 3:7 is the record's",
            "the `unfolding` line stands on a line of its own under the signature",
            "the marks are written in the order `pattern unfoldable abbrev pub`",
            "the names of the definitions to unfold",
            "the names of the definitions to unfold",
            "unfoldable abbrev pub f : A\nunfolding g\nf = a",
            "unfoldable mutual\n  unfolding g\n  f : A\n  f = a",
            "unfoldable pub f : A\nf = a",
            "unfoldable pub unfolding k = f",
            "unfolding : A\nunfolding = a",
            "unfolding k = ()",
            "unfolding k = f g",
            "use a.b as com\nfrom c use d",
            "use Data.Nat\nuse Lib as L\nfrom Lib use a, b as c,\npub from A use B.x, syntax ⟦◌⟧ as ⟪◌⟫\npub mod N\nmod P"
            "{e}"
            "{ok}"
            "{src}"
            "{src}\n{e}"
            "{src}\n{e}"
            "{text}"
            "{}",
            .contains("cannot appear in a `where` block")
            .contains("cannot appear in a `where` block")
            assert!(e.starts_with(at), "{slip}: {e}");
            assert_eq!(e.kind, SyntaxErrorKind::Parse, "{}", e.render(src));
            crate::fmt::format(&apart, stack).expect("it parses"),
            e.contains("a hole cannot stand in the value that an `open` opens"),
            e.contains("is a reserved word and cannot name a binder"),
            e.render(src)
            e.starts_with(said) && e.matches('«').count() == 1,
            expected
            false => apart.clone(),
            let e = perr(&format!("{slip}\n{below}"));
            parse_file(ok, antt_terms::StackBudget::UNLIMITED).is_ok(),
            parse_file(src, antt_terms::StackBudget::UNLIMITED).is_ok(),
            perr(src)
            perr(src).contains("here needs parentheses"),
            perr(text).contains("the list of the fields to open"),
            true => format!("{head}h : (a c : {ty}) → A\n"),
            wrong.push(format!("{src}\n{e}"));
        "(.g)",
        "(a.{b})",
        "(abbreviation (sig f (levels ℓ) (→ (Type ℓ) (Type ℓ))))"
        "(coe 0 1 (i. A) (coe 1 0 (j. B) (λ x . x)))"
        "(coe r s (_. A) (paren (seq f x)))"
        "(data W (levels ℓ) ( A : (Type ℓ)) (→ ℕ (Type ℓ)) (where (infixr 5 ◌∷◌) (con nil (seq W A zero)) (con ◌∷◌ (Π (implicit n : ℕ) (→ A (→ (seq W A n) (seq W A (paren (seq suc n)))))))))"
        "(def (seq f x) y (where (sig y A) (def y x)))"
        "(def f (seq rw p (coe 0 1 (i. A) (λ x . x))))"
        "(do (let w = h in (seq k w)) l)"
        "(do (← v (seq f x)) (seq claim v))"
        "(do (← x (seq a b)) (← _ c) (← ( y : A) d) (← (tuple p q) e) (← (implicit z) f) (seq g x) (let w = h) (let (tuple u v) : T = i) (seq k w))"
        "(do (← x (seq f (tail (λ y . (seq y z))))) b)"
        "(elim (case zero a) (case (seq suc (paren (→ n h))) h))"
        "(elim (paren (seq p x)) (as P Q) (case c d))"
        "(elim m (case zero (λ n . refl)) (case (seq suc (paren (→ k h))) (elim n (case t h))))"
        "(f x (g y)).mon",
        "(fcoe 0 1 (i. (seq X p (paren (seq e i)))) a)"
        "(hcom 0 1 (paren (seq p i)) (tubes ((= i 0) ↦ j. a) ((= i 1) ↦ j. (seq q j))))"
        "(infixl 6 ◌+◌ ◌-◌) (infix 4 ◌≡◌) (infixr 5 ◌∷◌)"
        "(let (record (a x)) : T = e in x)"
        "(let (tuple a b) = p in (let c : T = a in c))"
        "(let y = (seq f (tail (λ x . x))) in y)"
        "(module (levels ℓ) ( A : (Type ℓ)) ([φ]) (where (pub (sig f A)) (def f a)))"
        "(mutual (sig f A) (def f g))"
        "(open (seq (paren P) .mon) (use ε a.(b c) a.0.(1 d) e))"
        "(open M (use a.b a.0.(c d) a.b.e a.b.f.g))"
        "(open M (use ◌·◌ (ε unit)))"
        "(p , q)",
        "(paren (do (let x : A = a) (← ( y : B) b) c))"
        "(paren (seq φ ∧ (cof (= i 1)) ∨ ψ))"
        "(pub (use (A.B.*))) (use (group A (B.*) (*)))"
        "(record (a x) (b (λ y . y)))"
        "(record (x (do a)) (y (seq k (tail (λ r . (do b))))) (z c))"
        "(record R ( A : T) T (where (field x A) (field y (seq B x))))"
        "(seq (paren (let y : (→ (cof (= i 0)) A) = a in y)) b)"
        "(seq (paren (seq f (tail (λ x . x)))) b)"
        "(seq ({! (seq f ?) !}) ?g ({! !}))"
        "(seq (Σ a : A) f (tail (λ x . x)))"
        "(seq after (tail (λ r . (do (← x a) b))))"
        "(seq c (paren (→ x h)) (levels n) (named k p))"
        "(seq f (named A ℕ) (instance o e) (instance p))"
        "(seq f (named A ℕ) (levels 0 (⊔ ℓ (+ ℓ' 1))))"
        "(seq f (paren (record-type (0 A) (12 B))) (paren (record (0 a))))"
        "(seq g rw (tuple p (seq ← q)) (tail (λ x . x)))"
        "(seq if c then (tail (do a b)) else if d then (tail (do a)) else (tail (λ x . x)))"
        "(seq m >>= (tail (λ a . (seq g a >>= (tail (λ b . h))))))"
        "(sig f (levels ℓ ℓ') (Π (implicit A : (Type ℓ)) ( x : A) A))"
        "(sig f (levels ℓ) (→ (Type ℓ) (Type ℓ)))"
        "(sys ((= i 0) ↦ a) ((= i 1) ↦ b))"
        "(tcoe r s (i. (seq X (paren (seq p i)))) a)"
        "(tuple (seq f (tail (λ x . x))) (seq g (tail (let y = a in y))))"
        "(use (Data.Nat)) (use (Lib L)) (use (group Lib (a) (b c))) (pub (use (group A (B.x) (syntax ⟦◌⟧ ⟪◌⟫)))) (pub (mod N)) (mod P)"
        "(x) .0",
        "(x){- c -}.g",
        "(λ (annotated (tuple x y) : (seq A × B)) (annotated (record (a z)) : T) w . x)"
        "(λ (instance x) (instance y = z) . e)"
        "(λ (record (a x) (b (tuple y _))) z . x)"
        "(λ x _ (implicit y) (implicit z = w) ( a b : T) (tuple p q) . e)"
        "(Π ( f : (→ A B)) (implicit x y : A) P)"
        "(Π ( i j : 𝕀) (seq A i (sys ((= i 0) ↦ a) ((= j 1) ↦ b))))"
        "(Π ( o : ([(∨ φ ψ)])) (seq A o))"
        "(Π (implicit A : T) (instance x y : A) B)"
        "(← .f)",
        "(→ (record-type (a A) (b (seq B a))) C)"
        "(→ (seq (Σ a : A) (Σ b : B) C) D)"
        "(→ (Type 0) (Type (paren (⊔ ℓ 1))))"
        "A [ ∀ i.{a} ]",
        "abbrev pub f : A → A",
        "abbrev t : (x : A) → V r A B x",
        "c = coe 0 1 (i. A) a",
        "c = f (tcoe r s (i. X (p i)) (g a)) b",
        "c = fcoe 0 1 (i. X p (e i)) a",
        "c = tcoe 0 1 (_. X) λ x. x",
        "coe 0 1 (i. A) x .f",
        "coe 0 1 (i.{a}) x",
        "data D (com : Type 0) : Type 0 where\n  d : D com",
        "data D : Type 0 where\n  rw : D",
        "data D ⦃ℓ⦄ : Type ℓ where",
        "data deriving : Type 0",
        "data N : Type 0 where\n  z : N\n  ◌∷◌ : N → N → N\n  infixr 5 ◌∷◌",
        "f (A : Type) x = x",
        "f (i : 𝕀) = z",
        "f : (deriving : N) → N",
        "f : (fcoe : Type 0) → fcoe",
        "f : (rw : A) → A",
        "f : {coe : Type 0} → coe",
        "f = coe 0 1 (λ i. N) z",
        "f = elim coe 0 1 (i. A) λ x. x [ ]",
        "f = hcom 0 1 coe 0 1 (i. A) λ x. x [ ]",
        "f = let A = Type in A",
        "f = λ deriving. z",
        "f n := coe 0 1 (i. N) n",
        "f n = elim n [ z => Type 0 | s m => m ]",
        "f rw⁻¹ = rw⁻¹",
        "f x := coe r s A x",
        "f x := elim x [ z ↦ z | s n ↦ n ]",
        "f x := out_s x",
        "f x := 𝔽",
        "f x = elim x [ z => out_s x ]",
        "f x = y\n  where\n    y : A\n    y = z\n      where\n        open r use z",
        "f x where\n  y = z",
        "f x λ y. y",
        "f ⦃ℓ⦄ : A",
        "f\n  let x = z in x",
        "g : (x in : A) → A",
        "g n = suc (rw)",
        "h = λ (as : A). as",
        "h = λ com. com",
        "h = λ tcoe. tcoe",
        "hcom 0 1 A [ i = 0 ↦ j.{a} ]",
        "id (A : Type 0) (x : A) : A",
        "idV : (com : Type 0) → com",
        "infixl 5 in",
        "infixl 5 ◌rw◌",
        "infixl 6 ◌+◌",
        "j p t = rw p t",
        "k = let hcom = a in hcom",
        "k = let simp = a in simp",
        "k = λ rw. rw",
        "l = λ x. let y = x in y",
        "mod _ (Type : T) where\n  f : T",
        "mod _ (x : A) where\n  axiom k : A",
        "mutual\n  a : A\n  a = b",
        "open import M",
        "open r use ⦃a⦄",
        "p = (let n : A = a in n)",
        "p.0",
        "pub data E : Type 0 where",
        "pub f x := z",
        "pub from a use b, c",
        "pub mod B",
        "pub\n  variable\n    A : Type 0",
        "q = (x : A) → (let B : T = A in B)",
        "r .f",
        "r = (let y : (i = 0) → A = a in y) b",
        "r\n  .f",
        "record R : Type 0 where\n  pub x : A",
        "record R : Type 0 where\n  rw : A",
        "record { a = b }",
        "record {}.g",
        "ruleset S = (f, g)",
        "rw : A → A\nrw n = n",
        "structure Foo (A : Type 0) where\n  x : A",
        "structure Foo where\n  x : N",
        "T := Type 0",
        "T := Type",
        "T := 𝕀",
        "Type (0).f",
        "unfolding g h",
        "use M.⦃a⦄",
        "v = V r A B e",
        "x = f ⦃0⦄",
        "x = f ⦃ℓ, κ⦄",
        "x = record ⦃a = b⦄",
        "x = ⦃_ : A⦄ → B",
        "x = ⦃o _ : A⦄ → B",
        "{e}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "λ x. x",
        "λ x.{! a !}",
        "λ x.{a}",
        "◌in◌ : N → N → N\na in b = a",
        &src[toks.span(first).start as usize..toks.span(last).end as usize]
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
        ("([ a ]) → C", 1),
        ("(do a ; b , do c ; d)", "(do\n  a\n  b , do\n  c\n  d)"),
        ("(p : [ φ ]) → C", 0),
        ("(x : A) [ φ ] → C", 0),
        ("(x : A) [ φ M.∨ ψ ] → C", 0),
        ("[ (φ) ] [ ψ ] (x : A) → C", 0),
        ("[ [ a ], [] ]", 2),
        ("[ ]", 0),
        ("[ a ] ≡ b → C", 1),
        ("[ a ]", 1),
        ("[ a, ]", 1),
        ("[ a, b ]", 1),
        ("[ f a ] → C", 1),
        ("[ f x y ] → C", 1),
        ("[ let x = a in x ]", 1),
        ("[ λ i. [ i = 0 ↦ a ] ]", 1),
        ("[ φ ] → C", 0),
        ("[ φ ∨ ψ ] → C", 0),
        ("A [ φ ↦ a ]", 0),
        ("abbrev f : A\nf = a", "(abbreviation (sig f A))"),
        ("do : A", "no declaration begins with `do`"),
        ("do a ; λ r. b ; c", "do\n  a\n  λ r. b\n  c"),
        ("do a;b", "do\n  a\n  b"),
        ("do v ← f x ; claim v", "do\n  v ← f x\n  claim v"),
        ("do x ← (do a ; b) ; c", "do\n  x ← (do\n    a\n    b)\n  c"),
        ("elim [ a ] [ [ x ] ↦ x ]", 2),
        ("elim [ a ] as P [ ]", 1),
        ("f (do a ; b) c", "f (do\n  a\n  b) c"),
        ("f (s as) = as", "1:6: Parse: expected `)` to close the `(`"),
        ("f : A\nf = a", "(sig f A) (def f a)"),
        ("f : do\n      A\n    → B", "cannot go on"),
        ("f = (do ; a)", "1:9:", "no statement before it"),
        ("f = (do a ; b ;)", "1:15:", "no statement after it"),
        ("f = (do)", "has no statement"),
        ("f = a ; b", "1:7:", "cannot continue the declaration"),
        ("f = coe 0 1 (i. A) do\n      a\n    - b", "cannot go on"),
        ("f = coe 0 1 (i. A) do\n      a\n    λ x. x", "cannot go on"),
        ("f = do ; a", "1:8:", "no statement before it"),
        ("f = do a ; b ;", "1:14:", "no statement after it"),
        ("f = do a ; b where\n  c = d", "1:14:", "a clause's `where`"),
        ("f = do a ; c x ← b ; d", "1:16:", "has one thing before it"),
        ("f = do a ; let x = b", "1:12:", "the last statement"),
        ("f = do a ; x ← b", "1:12:", "the last statement"),
        ("f = do a ;; b", "1:10:", "no statement after it"),
        ("f = do g (a ; b)", "1:13:", "expected `)`"),
        ("f = do", "has no statement"),
        ("f = do\n  (c x) ← a\n  b", "a λ binder"),
        ("f = do\n  (x y : A) ← a\n  b", "binds one name"),
        ("f = do\n  a ;\n  b", "2:5:", "not needed, and not allowed"),
        ("f = do\n  a\n    where\n  b", "a clause's `where`"),
        ("f = do\n  a\n  let x = b", "the last statement"),
        ("f = do\n  c x ← a\n  b", "has one thing before it"),
        ("f = do\n  g do\n      a\n    y ← b\n  c", "cannot go on"),
        ("f = do\n  in ← a\n  b", "cannot name a binder"),
        ("f = do\n  x ← a", "the last statement"),
        ("f = do\n  x ← y ← a\n  b", "has one thing before it"),
        ("f = do\n  x ←\n  b", "expected an expression"),
        ("f = do\n  ← a\n  b", "has one thing before it"),
        ("f = do\ng = a", "has no statement"),
        ("f = let x = do a ; b in x", "1:22:", "parenthesize it"),
        ("f = let x = do a in x", "parenthesize it"),
        ("f = n com\n\ng = z", "1:7: Parse: `com` is a reserved word"),
        ("f = λ do. a", "cannot name a binder"),
        ("f [ a ] [ (b) ]", 2),
        ("f [ i = 0 ]", 0),
        ("f [ φ ∨ ψ ]", 1),
        ("f as bs = as", "1:1: Parse: this is neither a signature"),
        ("f com = com", "1:3: Parse: `com` is a reserved word"),
        ("f com _ = z", "1:3: Parse: `com` is a reserved word"),
        ("f com W = W", "1:3: Parse: `com` is a reserved word"),
        ("f do = a", "«do»"),
        ("from A use x y", "1:14"),
        ("from A use x; y", "1:13"),
        ("from A use x;", "1:13"),
        ("g {x = do a ; b}", "g {x = do\n  a\n  b}"),
        ("hcom 0 1 [ a ] [ ]", 1),
        ("Is (one x)", true),
        ("Is (x + x)", true),
        ("Is (x +◌)", false),
        ("Is (x ⊗◌)", false),
        ("Is (◌+ x)", false),
        ("Is (◌+◌ x x)", false),
        ("Is lib.none", false),
        ("Is none", true),
        ("Is one", true),
        ("mod A;", "1:6"),
        ("mod com\nfrom c use d", "1:5: Parse: expected the child"),
        ("R a [ b ] → C", 1),
        ("record { f : [ a ] }", 1),
        ("record { g : A; f : [ a ] }", 1),
        ("rw (omega) e steps 3000", "rw (omega) e steps 3000"),
        ("rw e (omega) steps 3000", "rw e (omega) steps 3000"),
        ("rw e (omega)", "rw e omega"),
        ("rw e (x) steps 3000", "rw e x steps 3000"),
        ("use A as B {x}", "1:12"),
        ("use A x.{y}", "1:8"),
        ("use A.{x y}", "1:10"),
        ("use A\n  : x", "2:3"),
        ("x + one x", true),
        ("{p q : [ φ ]} → C", 0),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        .and_then(|s| s.strip_suffix(')'))
        .and_then(|s| s.strip_suffix(')'))
        .map(str::to_string)
        .map(str::to_string)
        .unwrap_or(s)
        .unwrap_or(s)
        .unwrap_or_else(|e| panic!("{}\n--- in:\n{src}", e.render(src)));
        // (in the second, neither the syntax's name nor the body of its use can be read as antt's own text)
        // (nor after a coercion that ends in one)
        // a parenthesized annotated `let` is no binder group
        // a record in a block, and a block in parentheses in a record
        // a λ and a `let … in` reach as far as their statement does
        // an inner block takes the rest of the line
        // beside new lines, before one and after one
        // it is no separator anywhere else
        // it stands between two statements
        // no escape is taken: a fixity line; `deriving` anywhere
        // the `=` or the `↦` is missing or misspelled, or a typed binder stands on the left
        // the clash: what follows a record's `;` is a field
        // the error has dealt with the word: a part of an operator's name
        // the rules of a block hold on one line
        // the word heads what follows
        // these say it themselves
        // …and not beside a new line at the column, which has parted the two already
        // …up to the closer of a bracket around it
        ] {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!e.contains('«'), "{src}\n{e}");
        assert!(e.contains("a dot with a brace right after it"), "{e}");
        assert!(e.contains(says), "{src}\n{e}");
        assert!(e.starts_with(at) && e.contains(says), "{src}\n{e}");
        assert!(s.contains(read_as), "{src}\n{s}");
        assert!(said.contains("expected a field name"), "{label}: {said}");
        assert!(said.contains("no space before the dot"), "{term}: {said}");
        assert!(sx(&format!("open {value} use ε")).ends_with(" (use ε))"));
        assert_eq!(
        assert_eq!(e.matches('«').count(), 1, "{src}\n{e}");
        assert_eq!(ex(one), ex(several), "{one}");
        assert_eq!(ex(text).matches("(list ").count(), lists, "{}", ex(text));
        assert_eq!(format(&formatted), formatted);
        assert_eq!(formatted, format!("x = {word} 0 1 (i. A i) (f a)\n"));
        assert_eq!(made, format!("t = {left}\n"));
        e.contains("stands only where the path of a `use` line begins"),
        Err(e) => {
        ex(
        ex("(a : A) × (b : B) × C → D"),
        ex("(a : A) × f λ x. x"),
        ex("(do\n  let x : A = a\n  (y : B) ← b\n  c)"),
        ex("(f : A → B) {x y : A} → P"),
        ex("(f λ x. x , g let y = a in y)"),
        ex("(f λ x. x) b"),
        ex("(i j : 𝕀) → A i [ i = 0 ↦ a | j = 1 ↦ b ]"),
        ex("(let y : (i = 0) → A = a in y) b"),
        ex("(o : [ φ ∨ ψ ]) → A o"),
        ex("(φ ∧ (i = 1) ∨ ψ)"),
        ex("[ i = 0 ↦ a | i = 1 ↦ b ]"),
        ex("after λ r. do\n  x ← a\n  b"),
        ex("c (x → h) {n} {k = p}"),
        ex("coe 0 1 (i. A) coe 1 0 (j. B) λ x. x"),
        ex("coe r s (_. A) (f x)"),
        ex("do
        ex("do
        ex("do ((x , y) : A) ← e ; x"),
        ex("do record { a = x } ← e ; x"),
        ex("do v ← f x ; claim v"),
        ex("do\n  let w = h in k w\n  l"),
        ex("do\n  x ← f λ y. y\n    z\n  b"),
        ex("elim (p x) as P Q [ | c ↦ d ]"),
        ex("elim [ zero ↦ a | suc (n → h) ↦ h ]"),
        ex("elim m [ zero ↦ λ n. refl | suc (k → h) ↦ elim n [ t ↦ h ] ]"),
        ex("f (record { 0 : A ; 12 : B }) (record { 0 = a })"),
        ex("f {A = ℕ} {0, ℓ ⊔ ℓ' + 1}"),
        ex("f {A = ℕ} ⦃o = e⦄ ⦃p⦄"),
        ex("fcoe 0 1 (i. X p (e i)) a"),
        ex("g rw (p , ← q) λ x. x"),
        ex("hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]"),
        ex("if c\n  then do\n    a\n    b\n  else if d\n  then do a\n  else λ x. x"),
        ex("let (a , b) = p in let c : T = a in c"),
        ex("let record { a = x } : T = e in x"),
        ex("let y = f λ x. x in y"),
        ex("m >>= λ a. g a >>= λ b. h"),
        ex("record { a : A; b : B a; } → C"),
        ex("record { a = x; b = λ y. y; }"),
        ex("record { x = do a ; y = k λ r. do b ; z = c }"),
        ex("tcoe r s (i. X (p i)) a"),
        ex("Type 0 → Type (ℓ ⊔ 1)"),
        ex("{! f ? !} ?g {! !}"),
        ex("{A : T} ⦃x y : A⦄ → B"),
        ex("λ ((x , y) : A × B) (record { a = z } : T) w. x"),
        ex("λ record { a = x; b = (y , _) } z. x"),
        ex("λ x _ {y} {z = w} (a b : T) (p , q). e"),
        ex("λ ⦃x⦄ ⦃y = z⦄. e"),
        for below in [
        if !(e.starts_with(at) && e.contains(says)) {
        let (first, last) = (cst.first_of_a_decl(*d), cst.last_of_a_decl(*d));
        let apart = format!("{head}h : (a : {ty}) (c : {ty}) → A\n");
        let e = perr(&format!("f = {elsewhere}"));
        let e = perr(&format!("open {held} use ε"));
        let e = perr(src);
        let e = perr(src);
        let e = perr(src);
        let e = perr(src);
        let e = perr(src);
        let e = perr(src);
        let e = perr(src);
        let expected = match joined {
        let formatted = format(&format!("x = {word}   0  1 (i.  A  i)   (f  a)\n"));
        let made = crate::fmt::format(&format!("t = {body}\n"), stack).expect("it parses");
        let s = sx(src);
        let said = perr(&format!("x = record {{ {label} : A }}"));
        let said = perr(&format!("x = {term}"));
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stack = antt_terms::StackBudget::UNLIMITED;
        Ok((t, c)) => panic!("expected a parse error, got {}", sexp::file(src, &t, &c)),
        perr("f : A b c\n  = e")
        perr("f : A b c\n  = e").contains("read as a continuation"),
        perr("f : A\n= x")
        perr("f : A\n= x").contains("a declaration"),
        perr("f = (a b")
        perr("f = (a b").contains("reached end of file"),
        perr("f = a\n b = c")
        perr("f = a\n b = c").starts_with("2:2:"),
        perr("f = coe λ x. x")
        perr("f = coe λ x. x").contains("an atomic expression"),
        perr("f = elim x [ c λ y. y ↦ a ]")
        perr("f = elim x [ c λ y. y ↦ a ]").contains("expected `↦`"),
        perr("f = elim λ x. x [ ]")
        perr("f = elim λ x. x [ ]").contains("an atomic expression"),
        perr("f = g (x where y = z)")
        perr("f = g (x where y = z)").contains("expected `)` to close"),
        perr("f = x where\n  data D : T where\n    c : D")
        perr("f = x where\n  pub data D : T where\n    c : D")
        perr("f = {!")
        perr("f = {!").contains("never closed"),
        perr("f = λ. x")
        perr("f = λ. x").ends_with("found `.`"),
        perr("f λ x. x = a")
        perr("f λ x. x = a").contains("is neither"),
        perr("g : A\nf x y\nh : B")
        perr("g : A\nf x y\nh : B").starts_with("2:1:"),
        perr("idV : (com : Type 0) → com")
        perr("idV : (com : Type 0) → com").starts_with("1:8:"),
        perr("infixl 5 ◌+◌ λ x. x")
        perr("infixl 5 ◌+◌ λ x. x").contains("cannot continue the declaration"),
        perr("pub open M use ε")
        perr("pub open M use ε").contains("`pub` stands in front of a declaration"),
        perr("Type{ e zero = zero")
        perr("Type{ e zero = zero").contains("expected a universe level"),
        perr(text);
        sx(
        sx(
        sx("abbrev f {ℓ} : Type ℓ → Type ℓ"),
        sx("f = rw p coe 0 1 (i. A) λ x. x"),
        sx("f x = y where\n  y : A\n  y = x"),
        sx("f {A = ℕ} x = y")
        sx("f {A = ℕ} x = y").starts_with("(def "),
        sx("f {ℓ ℓ'} : {A : Type ℓ} (x : A) → A"),
        sx("f {ℓ} : Type ℓ → Type ℓ"),
        sx("infixl 6 ◌+◌ ◌-◌\ninfix 4 ◌≡◌\ninfixr 5 ◌∷◌"),
        sx("mod _ {ℓ} (A : Type ℓ) [ φ ] where\n  pub f : A\n  f = a"),
        sx("mutual\n  f : A\n  f = g"),
        sx("open (P).mon use ε, a.{\n  b as c, 0.{1 as d},\n  }, e,"),
        sx("open M use a.b, a.0.c as d, a.b.{e, f.g}"),
        sx("open M use ◌·◌, ε as unit"),
        sx("pub from A.B use *\nfrom A use B.*, «*»"),
        sx("record R (A : T) : T where\n  x : A\n  y : B x"),
        |src: &str| crate::fmt::format(src, antt_terms::StackBudget::UNLIMITED).expect("formats");
        }
        }
        }
        };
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
    ); // a clause, not a signature
    // (`cst::UseLeaf::glob`)
    // (a slip that is a use of syntax is cut off with its body, so the lexer's refusal stands)
    // (a tactic's call is items of a sequence: the parser does not know the name)
    // (names of `Prim`: the parser does not know them)
    // (one line, the same over several)
    // (the name that a `use` line brings an item in as is a name like any other: the escape is advised, and taken)
    // (what is no pattern with a `:` after it is read as before: a tuple pattern whose first part is a tuple)
    // `where` inside brackets opens no block, so the bracket's own error is the one reported
    // `←` is a name everywhere else, inside a statement's brackets too
    // a `;` of the block around, after an inner block that a new line has ended, is no record's
    // a `let` with its `in` is an expression; one statement is a block
    // a `let`'s `=` inside parentheses is not a cofibration's
    // a cofibration binder may begin a telescope (then it is a Π binder, not an item)
    // a definition's level parameters stand after its name, before the colon (as on data,
    // a field that no block stands before gets no note
    // a group is read in the list alone
    // a list, with no glob and no empty braces
    // a name on a line further left goes on behind it
    // a pattern with its type, after a λ and before a `←`
    // a pattern's sequence takes none
    // a record type with no name: the first field's sign tells, and the others follow it
    // a record's pattern: after a λ, before a `←`, in a `let`
    // a statement's right side reaches as far as the statement does
    // after a path a group of such trees; a `mod` line declares a child; no hiding. A glob is a path like any other to the parser
    // alone it is no sequence, as before
    // any expression
    // as far right as it can: an arrow, a later operator and a later argument are the body's
    // directly in a record's braces a `;` is the record's, as it was
    // each pairs only with the other, and two braces are two braces
    // it ends a sequence, as a λ and a `let` do, and stands wherever an expression does
    // no `_`, no levels, no record's fields, no `use` list
    // no hole in it
    // pointed at the word itself
    // Q8's pointed note when a system is written tight
    // record and module heads); the old spelling first after the colon is refused by name
    // the header (docs/packaging.md §1): a `use` line brings one name, under another if it says `as`, or
    // the hypothesis namer and the implicit pun are ordinary expressions here
    // the last argument of a keyword form
    // the words keep their meaning everywhere else (these parse)
    // what a block holds does not classify the bracket around it
    // what it brings is named in this module and below it alone: no mark
    // where no term can go on, the word is only misplaced
    // …and no argument before the last
    // …and no further than the bracket, the `in` or the comma that it stands before
    // …but names made of brackets draw no note
    // …but not of a form that is itself an earlier argument of another: refused at the λ
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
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
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!e.contains("read as one name"), "{e}");
    assert!(!parses("«pattern» abbrev one : N\n"));
    assert!(!perr("f = [[ a ]] , a").contains("one name"));
    assert!(!perr("f = record { x = a ; b }").contains("note"));
    assert!(!perr("instance t : A = a").contains("marks one definition"));
    assert!(e.contains("`[i` was read as one name"), "{e}");
    assert!(e.contains("move this line there"), "{e}");
    assert!(e.starts_with("2:13:") && !e.contains("record"), "{e}");
    assert!(e.starts_with("2:6"), "{e}");
    assert!(parses("pattern abbrev one : N\n"));
    assert!(perr("data D {ℓ} : Type ℓ where\n  c {κ} : D").contains("takes the data type's"));
    assert!(perr("data X : T where\n  : X").contains("constructor name"));
    assert!(perr("f = (a ]").contains("expected `)` here"));
    assert!(perr("f = (a b").contains("is never closed"));
    assert!(perr("f = (a in b)").contains("this `in` belongs to no `let` and no `unfold`"));
    assert!(perr("f = [ [ a ]]").contains("`]]` was read as one name"));
    assert!(perr("f = [ []]").contains("`[]]` was read as one name"));
    assert!(perr("f = g {h x}").contains("brace group"));
    assert!(perr("f = x where").contains("at least one declaration"));
    assert!(perr("f = λ x.t").contains("qualified name"));
    assert!(perr("f [a, b] = a").contains("`[a` was read as one name"));
    assert!(perr("f x y").contains("no `:` right after `f`"));
    assert!(perr("f {ℓ} {κ} : Type ℓ").contains("one group of levels"));
    assert!(perr("from M use 0\n").contains("written in marks"));
    assert!(perr("infixl x ◌+◌").contains("precedence level"));
    assert!(perr("M.f : A").contains("plain name"));
    assert!(perr("M.f {ℓ} : Type ℓ").contains("plain name"));
    assert!(perr("module M where\n  f : A").contains("A block is `mod _"));
    assert!(perr("mutual\nf : A").contains("at least one declaration"));
    assert!(perr("open M use a .{b}").contains("no space round the dot"));
    assert!(perr("open M use a. b").contains("no space round the dot"));
    assert!(perr("open M use a.").contains("a field of the record"));
    assert!(perr("open M use a.{}").contains("has no field to open"));
    assert!(perr("open M use a\nf = a.{b}").contains("a dot with a brace right after it"));
    assert!(perr("open M use {}").contains("has no field to open"));
    assert!(perr("open use ε").contains("an expression"));
    assert!(perr("record R {ℓ} : Type ℓ where\n  fld {κ} : R").contains("takes the record's"));
    assert!(perr("use M as").contains("the name to bring it in as"));
    assert!(perr("x = (a : A) (b : B) × C").contains("cannot continue a Π telescope"));
    assert!(perr("x = (a : A) b").contains("`→` after the binders"));
    assert!(perr("x = (a : A)").contains("`→` after the binders"));
    assert!(perr("x = coe 0 1 A a").contains("a line `(i. A)`"));
    assert!(perr("x = com 0 1 (i. A) [ i = 0 ↦ j. u ] a").contains("com r s (i. A) a"));
    assert!(perr("x = elim [ a ]").contains("expected `↦`"));
    assert!(perr("x = elim [ c d ]").contains("`↦`"));
    assert!(perr("x = elim []").contains("`[]` is a name"));
    assert!(perr("x = elim e [ c ↦ d , e ↦ f ]").contains("separated by `|`"));
    assert!(perr("x = elim e as [ c ↦ d ]").contains("motive after"));
    assert!(perr("x = elim e as P []").contains("`[]` is a name"));
    assert!(perr("x = f (a : A) b").contains("`×` after the Σ binder"));
    assert!(perr("x = f {o = e⦄").contains("expected `}` here, found `⦄`"));
    assert!(perr("x = f {y : A}").contains("implicit binder"));
    assert!(perr("x = f ⦃o = e}").contains("expected `⦄` here, found `}`"));
    assert!(perr("x = hcom 0 1 [ i = 0 ↦ j. u ]").contains("cap before the tubes"));
    assert!(perr("x = hcom 0 1 a [ i = 0 ↦ (u) ]").contains("tube's dimension binder"));
    assert!(perr("x = hcom 0 1 a [ i = 0 ↦ u ]").contains("tube's dimension binder"));
    assert!(perr("x = let a = b c = d in a").contains("expected `in`, found `=`"));
    assert!(perr("x = let record { a : A } = e in a").contains("this is a record TYPE"));
    assert!(perr("x = record { a : A ; b = c }").contains("expected `:`, found `=`"));
    assert!(perr("x = record { a = c ; b : A }").contains("expected `=`, found `:`"));
    assert!(perr("x = Type").contains("universe level"));
    assert!(perr("x = {{o : A}} → B").contains("stands in `⦃ ⦄`"));
    assert!(perr("x = λ (record { a : A } : T). a").contains("this is a record TYPE"));
    assert!(perr("x = λ record { a : A }. a").contains("this is a record TYPE"));
    assert!(perr("x = λ y e").contains("λ binder"));
    assert!(perr("x = λ {}. y").contains("expected the implicit's name"));
    assert!(perr("x = λ. y").contains("λ binder"));
    assert!(sx("f {n} = y").starts_with("(def "), "{}", sx("f {n} = y")); // a clause binding an implicit, not a signature
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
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
    assert_eq!(cst.file.iter().map(text).collect::<Vec<_>>(), decls);
    assert_eq!(ex("(a , b , c)"), "(tuple a b c)");
    assert_eq!(ex("(a : A) × B a"), "(seq (Σ a : A) B a)");
    assert_eq!(ex("(a b)"), "(paren (seq a b))");
    assert_eq!(ex("(a, b,)"), "(tuple a b)");
    assert_eq!(ex("(do a , do b)"), "(tuple (do a) (do b))");
    assert_eq!(ex("(e.1 b).0.f"), "(seq (paren (seq e.1 b)) .0 .f)");
    assert_eq!(ex("(i : 𝕀) [ i = 0 ] → A"), "(Π ( i : 𝕀) ([(= i 0)]) A)");
    assert_eq!(ex("(i = 0)"), "(cof (= i 0))");
    assert_eq!(ex("(let y = a in y)"), "(paren (let y = a in y))");
    assert_eq!(ex("(W do\n  a) → B"), "(→ (paren (seq W (tail (do a)))) B)");
    assert_eq!(ex("(x y : A) (z : B) → C"), "(Π ( x y : A) ( z : B) C)");
    assert_eq!(ex("(φ ∧ i = 1 M.∨ ψ)"), "(cof (∧ φ (M.∨ (= i 1) ψ)))");
    assert_eq!(ex("(∀ i. i = 0 ∨ φ)"), "(cof (∀ i (∨ (= i 0) φ)))");
    assert_eq!(ex("[ ]"), "(sys)");
    assert_eq!(ex("[ i = 0 ] [ ψ ] x"), "(seq ([(= i 0)]) ([ψ]) x)");
    assert_eq!(ex("[ | i = 0 ↦ a ]"), "(sys ((= i 0) ↦ a))");
    assert_eq!(ex("[ φ ] (x : A) → B"), "(Π ([φ]) ( x : A) B)");
    assert_eq!(ex("[ φ ] [ ψ ] → B"), "(Π ([φ]) ([ψ]) B)");
    assert_eq!(ex("[ φ ] {x : A} → B"), "(Π ([φ]) (implicit x : A) B)");
    assert_eq!(ex("[ φ ] → A"), "(Π ([φ]) A)");
    assert_eq!(ex("A [ φ ↦ u ]"), "(seq A (sys (φ ↦ u)))");
    assert_eq!(ex("A × B → C × D"), "(→ (seq A × B) (seq C × D))");
    assert_eq!(ex("a ← b"), "(seq a ← b)");
    assert_eq!(ex("A → (x : B) → C"), "(→ A (Π ( x : B) C))");
    assert_eq!(ex("A → do\n  a"), "(→ A (do a))");
    assert_eq!(ex("A → f λ x. x"), "(→ A (seq f (tail (λ x . x))))");
    assert_eq!(ex("coe 0 1 (i. A i) a"), "(coe 0 1 (i. (seq A i)) a)");
    assert_eq!(ex("coe 0 1 (i. A) λ x. x"), "(coe 0 1 (i. A) (λ x . x))");
    assert_eq!(ex("com 0 1 (i. A) a [ ]"), "(com 0 1 (i. A) a (tubes))");
    assert_eq!(ex("do a"), "(do a)");
    assert_eq!(ex("do\n  f (a ← b)"), "(do (seq f (paren (seq a ← b))))");
    assert_eq!(ex("do\n  x ← «←»\n  «←» x"), "(do (← x ←) (seq ← x))");
    assert_eq!(ex("elim [] [ ]"), "(elim [])");
    assert_eq!(ex("elim e [ ]"), "(elim e)");
    assert_eq!(ex("f (do\n  a\n  b) c"), "(seq f (paren (do a b)) c)");
    assert_eq!(ex("f x λ y. y"), "(seq f x (tail (λ y . y)))");
    assert_eq!(ex("f λ x. A → B"), "(seq f (tail (λ x . (→ A B))))");
    assert_eq!(ex("f λ x. x + y z"), "(seq f (tail (λ x . (seq x + y z))))");
    assert_eq!(ex("g let y = a in y"), "(seq g (tail (let y = a in y)))");
    assert_eq!(ex("m >>= k do\n  a"), "(seq m >>= k (tail (do a)))");
    assert_eq!(ex("M.f Data.Nat.◌+◌ x"), "(seq M.f Data.Nat.◌+◌ x)");
    assert_eq!(ex("record { }"), "(record)");
    assert_eq!(ex("rw p do\n  a"), "(seq rw p (tail (do a)))");
    assert_eq!(ex("rw p λ x. x"), "(seq rw p (tail (λ x . x)))");
    assert_eq!(ex("vproj r v e x"), "(seq vproj r v e x)");
    assert_eq!(ex("{x : A} → B"), "(Π (implicit x : A) B)");
    assert_eq!(ex("λ ((x , y) , z). x"), "(λ (tuple (tuple x y) z) . x)");
    assert_eq!(ex("λ x. x"), "(λ x . x)");
    assert_eq!(ex("𝕀 → 𝔽"), "(→ 𝕀 𝔽)");
    assert_eq!(sx("f : {A = ℕ} x"), "(sig f (seq (named A ℕ) x))"); // not level parameters
    assert_eq!(sx("from M use f as «in»"), "(use (group M (f in)))");
    assert_eq!(sx("zero + n = n"), "(def (seq zero + n) n)");
    for (body, left) in [
    for (one, several) in [
    for (slip, at) in [
    for (src, at, says) in [
    for (src, at, says) in [
    for (src, read_as) in [
    for (src, said) in [
    for (src, says) in [
    for (text, lists) in [
    for (ty, joined) in [
    for elsewhere in [
    for held in ["f ?", "f ?later", "f {! x !}"] {
    for label in ["07", "0x1", "1_0", "_", "99999999999999999999"] {
    for ok in [
    for src in [
    for src in [
    for src in [
    for src in [
    for src in ["from M use f as in", "from M use f as do"] {
    for term in [
    for text in [
    for text in ["open M\ne : A", "open M use *", "open M use"] {
    for value in [
    for word in ["coe", "fcoe", "tcoe"] {
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("it parses");
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED)
    let decls = [
    let e = perr("f = do k do a\n            x ← b\n         ; c");
    let e = perr("f = x\nfrom B use z\n");
    let e = perr("mod package.a\n");
    let e = perr("p = [] [[◌]] )");
    let e = perr("p = A [i = 0 ↦ a]");
    let e = perr("use B.{syntax ⟦◌⟧} ⟦ x ⟧\nf = a..b\n");
    let file = format!("x = {src}");
    let format =
    let head = "data L : Type 0 where\n  one : A → L\n  none : L\n\ninfixl 6 ◌+◌\n◌+◌ : A\n\ninfix 9 +◌\n+◌ : A\n\n";
    let mut wrong = Vec::new();
    let parses = |src| parse_file(src, antt_terms::StackBudget::UNLIMITED).is_ok();
    let s = sexp::file(src, &toks, &cst);
    let s = sx(&file);
    let src = decls.join("\n");
    let text = |d: &crate::cst::DeclId| {
    match parse_file(src, antt_terms::StackBudget::UNLIMITED) {
    s.strip_prefix("(def x ")
    s.strip_prefix("(file ")
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
  ((x , y) : A) ← e
  record { a = x } ← e
  x")
  x")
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! classification, the keyword forms, and the pointed errors.
//! Parser tests (spec §2.3 and Appendix A, docs/elaborator/): the bracket-group
/// (the declared-name check looks past a brace group for a colon).
/// (What the scope checker makes of it: `tests/tactics.rs`.)
/// (Where the escape is advised, and that it is then taken: `tests/elab.rs`
/// `a_reserved_word_meant_as_a_name_is_told_the_escape_and_the_escape_is_taken`.)
/// `open t use …` (docs/surface-syntax.md §2.2 "record", open): the forms the parser
/// A reserved word starting a declaration with a BROKEN brace group after it keeps the word's own error, not the group's
/// A reserved word where a binder's name must stand is reported as that, at the word — not as
/// A slip on a line of the header is told where it stands, and not at the group of a later line.
/// A tactic's name is a name to the parser: declared, bound, used, a field, a constructor, a part of an operator's name.
/// accepts and the refusals that are its own (the scope checker's are surface fixtures).
/// as a name is told that it is reserved, and how to write it escaped.
/// last argument of a keyword form, reaching as far right as it can.
/// No escape is mentioned where none is taken, nor where the reserved word is rightly used and
/// something else is at fault.
/// The body of `x = ‹src›` as an S-expression.
/// The formatter lays the three coercions out alike.
/// the line a declaration of its own with its names. What is wrong is said at the place; a text that declares one of the words
/// The marks and the `unfolding` line (spec §4.14) as the parser reads them: the marks in front of a declaration, in one order,
/// The note on a pattern only adds to the error that was made, and the escape is shown once.
/// What square brackets hold says what they are, and of `[ x ]` the place does.
/// whatever the word's own grammar makes of the rest (`(com : Type 0) → …` does not fail at the colon
/// with "expected an atomic expression", `com` being a form).
/// §2.3 "`do`": a `;` between two statements is a new line at the block's column.
/// §2.3 "`do`": the block's statements, and where a block may stand.
/// §2.3 "What may end a sequence": a λ or a `let` after the items of a term's sequence, or as the
fn a_declarations_first_and_last_tokens_take_in_its_marks_and_its_blocks() {
fn a_lambda_or_a_let_ends_a_sequence() {
fn a_reserved_word_as_a_binder_name_says_so() {
fn a_reserved_word_before_a_broken_brace_group_keeps_its_own_error() {
fn a_semicolon_parts_the_statements_of_a_do_block() {
fn a_slip_in_the_header_is_told_on_its_own_line() {
fn a_tactics_name_is_a_name_to_the_parser() {
fn binders_lets_projections() {
fn braces() {
fn brackets_systems_cofibrations() {
fn declaration_errors() {
fn declarations() {
fn do_blocks() {
fn elim_forms() {
fn ex(src: &str) -> String {
fn instance_brackets() {
fn keyword_forms() {
fn lists_systems_and_cofibrations_are_told_apart() {
fn no_escape_is_advised_where_it_would_not_help() {
fn open_declarations() {
fn parentheses_are_classified_by_their_punctuation() {
fn perr(src: &str) -> String {
fn sigma_and_arrows() {
fn sx(src: &str) -> String {
fn the_formatter_joins_no_binders_whose_type_holds_a_section() {
fn the_formatter_keeps_a_tactics_name_from_the_option_of_another() {
fn the_formatter_lays_the_three_coercions_out_alike() {
fn the_marks_and_the_unfolding_line_as_the_parser_reads_them() {
fn the_note_on_a_reserved_word_in_a_pattern_only_adds_to_the_error() {
fn the_word_pattern_in_marks_is_a_name() {
use crate::error::SyntaxErrorKind;
use crate::parse_file;
use super::sexp;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
