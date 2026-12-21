// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parser tests (spec §2.3 and Appendix A, docs/elaborator/): the bracket-group
//! classification, the keyword forms, and the pointed errors.

use super::sexp;
use crate::error::SyntaxErrorKind;
use crate::parse_file;

fn sx(src: &str) -> String {
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("{}\n--- in:\n{src}", e.render(src)));
    let s = sexp::file(src, &toks, &cst);
    s.strip_prefix("(file ")
        .and_then(|s| s.strip_suffix(')'))
        .map(str::to_string)
        .unwrap_or(s)
}

/// The body of `x = ‹src›` as an S-expression.
fn ex(src: &str) -> String {
    let file = format!("x = {src}");
    let s = sx(&file);
    s.strip_prefix("(def x ")
        .and_then(|s| s.strip_suffix(')'))
        .map(str::to_string)
        .unwrap_or(s)
}

fn perr(src: &str) -> String {
    match parse_file(src, antt_terms::StackBudget::UNLIMITED) {
        Ok((t, c)) => panic!("expected a parse error, got {}", sexp::file(src, &t, &c)),
        Err(e) => {
            assert_eq!(e.kind, SyntaxErrorKind::Parse, "{}", e.render(src));
            e.render(src)
        }
    }
}

/// A slip on a line of the header is told where it stands, and not at the group of a later line.
#[test]
fn a_slip_in_the_header_is_told_on_its_own_line() {
    for (slip, at) in [
        ("use A.{x y}", "1:10"),
        ("from A use x; y", "1:13"),
        ("from A use x;", "1:13"),
        ("use A as B {x}", "1:12"),
        ("use A x.{y}", "1:8"),
        ("from A use x y", "1:14"),
        ("mod A;", "1:6"),
        ("use A\n  : x", "2:3"),
    ] {
        // (in the second, neither the syntax's name nor the body of its use can be read as antt's own text)
        for below in [
            "from B use z\n",
            "from B use syntax q {◌}\n\nf = q { a..b }\n",
        ] {
            let e = perr(&format!("{slip}\n{below}"));
            assert!(e.starts_with(at), "{slip}: {e}");
        }
    }
    // (a slip that is a use of syntax is cut off with its body, so the lexer's refusal stands)
    let e = perr("use B.{syntax ⟦◌⟧} ⟦ x ⟧\nf = a..b\n");
    assert!(e.starts_with("2:6"), "{e}");
    let e = perr("f = x\nfrom B use z\n");
    assert!(e.contains("move this line there"), "{e}");
    assert!(perr("from M use 0\n").contains("written in marks"));
    let e = perr("mod package.a\n");
    assert!(
        e.contains("stands only where the path of a `use` line begins"),
        "{e}"
    );
}

#[test]
fn parentheses_are_classified_by_their_punctuation() {
    assert_eq!(ex("(a b)"), "(paren (seq a b))");
    assert_eq!(ex("(a , b , c)"), "(tuple a b c)");
    assert_eq!(ex("(a, b,)"), "(tuple a b)");
    assert_eq!(ex("(i = 0)"), "(cof (= i 0))");
    assert_eq!(
        ex("(φ ∧ (i = 1) ∨ ψ)"),
        "(paren (seq φ ∧ (cof (= i 1)) ∨ ψ))"
    );
    assert_eq!(ex("(φ ∧ i = 1 M.∨ ψ)"), "(cof (∧ φ (M.∨ (= i 1) ψ)))");
    assert_eq!(ex("(∀ i. i = 0 ∨ φ)"), "(cof (∀ i (∨ (= i 0) φ)))");
    // a `let`'s `=` inside parentheses is not a cofibration's
    assert_eq!(ex("(let y = a in y)"), "(paren (let y = a in y))");
    assert_eq!(
        ex("(let y : (i = 0) → A = a in y) b"),
        "(seq (paren (let y : (→ (cof (= i 0)) A) = a in y)) b)"
    );
    // the hypothesis namer and the implicit pun are ordinary expressions here
    assert_eq!(
        ex("c (x → h) {n} {k = p}"),
        "(seq c (paren (→ x h)) (levels n) (named k p))"
    );
}

/// §2.3 "What may end a sequence": a λ or a `let` after the items of a term's sequence, or as the
/// last argument of a keyword form, reaching as far right as it can.
#[test]
fn a_lambda_or_a_let_ends_a_sequence() {
    assert_eq!(ex("f x λ y. y"), "(seq f x (tail (λ y . y)))");
    assert_eq!(ex("g let y = a in y"), "(seq g (tail (let y = a in y)))");
    assert_eq!(
        ex("m >>= λ a. g a >>= λ b. h"),
        "(seq m >>= (tail (λ a . (seq g a >>= (tail (λ b . h))))))"
    );
    // as far right as it can: an arrow, a later operator and a later argument are the body's
    assert_eq!(ex("f λ x. A → B"), "(seq f (tail (λ x . (→ A B))))");
    assert_eq!(ex("f λ x. x + y z"), "(seq f (tail (λ x . (seq x + y z))))");
    // …and no further than the bracket, the `in` or the comma that it stands before
    assert_eq!(
        ex("(f λ x. x) b"),
        "(seq (paren (seq f (tail (λ x . x)))) b)"
    );
    assert_eq!(
        ex("let y = f λ x. x in y"),
        "(let y = (seq f (tail (λ x . x))) in y)"
    );
    assert_eq!(
        ex("(f λ x. x , g let y = a in y)"),
        "(tuple (seq f (tail (λ x . x))) (seq g (tail (let y = a in y))))"
    );
    assert_eq!(ex("A → f λ x. x"), "(→ A (seq f (tail (λ x . x))))");
    assert_eq!(
        ex("(a : A) × f λ x. x"),
        "(seq (Σ a : A) f (tail (λ x . x)))"
    );
    // alone it is no sequence, as before
    assert_eq!(ex("λ x. x"), "(λ x . x)");
    // the last argument of a keyword form
    assert_eq!(ex("coe 0 1 (i. A) λ x. x"), "(coe 0 1 (i. A) (λ x . x))");
    // (a tactic's call is items of a sequence: the parser does not know the name)
    assert_eq!(ex("rw p λ x. x"), "(seq rw p (tail (λ x . x)))");
    assert_eq!(
        ex("g rw (p , ← q) λ x. x"),
        "(seq g rw (tuple p (seq ← q)) (tail (λ x . x)))"
    );
    assert_eq!(
        ex("coe 0 1 (i. A) coe 1 0 (j. B) λ x. x"),
        "(coe 0 1 (i. A) (coe 1 0 (j. B) (λ x . x)))"
    );
    // …but not of a form that is itself an earlier argument of another: refused at the λ
    for src in [
        "f = elim coe 0 1 (i. A) λ x. x [ ]",
        "f = hcom 0 1 coe 0 1 (i. A) λ x. x [ ]",
    ] {
        assert!(
            perr(src).contains("here needs parentheses"),
            "{}",
            perr(src)
        );
    }
    assert_eq!(
        sx("f = rw p coe 0 1 (i. A) λ x. x"),
        "(def f (seq rw p (coe 0 1 (i. A) (λ x . x))))"
    );
    // …and no argument before the last
    assert!(
        perr("f = coe λ x. x").contains("an atomic expression"),
        "{}",
        perr("f = coe λ x. x")
    );
    assert!(
        perr("f = elim λ x. x [ ]").contains("an atomic expression"),
        "{}",
        perr("f = elim λ x. x [ ]")
    );
    // a pattern's sequence takes none
    assert!(
        perr("f λ x. x = a").contains("is neither"),
        "{}",
        perr("f λ x. x = a")
    );
    assert!(
        perr("f = elim x [ c λ y. y ↦ a ]").contains("expected `↦`"),
        "{}",
        perr("f = elim x [ c λ y. y ↦ a ]")
    );
    // where no term can go on, the word is only misplaced
    assert!(
        perr("infixl 5 ◌+◌ λ x. x").contains("cannot continue the declaration"),
        "{}",
        perr("infixl 5 ◌+◌ λ x. x")
    );
}

/// §2.3 "`do`": the block's statements, and where a block may stand.
#[test]
fn do_blocks() {
    assert_eq!(
        ex(
            "do\n  x ← a b\n  _ ← c\n  (y : A) ← d\n  (p , q) ← e\n  {z} ← f\n  g x\n  let w = h\n  let (u , v) : T = i\n  k w"
        ),
        "(do (← x (seq a b)) (← _ c) (← ( y : A) d) (← (tuple p q) e) (← (implicit z) f) (seq g x) (let w = h) (let (tuple u v) : T = i) (seq k w))"
    );
    // a `let` with its `in` is an expression; one statement is a block
    assert_eq!(
        ex("do\n  let w = h in k w\n  l"),
        "(do (let w = h in (seq k w)) l)"
    );
    assert_eq!(ex("do a"), "(do a)");
    // it ends a sequence, as a λ and a `let` do, and stands wherever an expression does
    assert_eq!(
        ex("after λ r. do\n  x ← a\n  b"),
        "(seq after (tail (λ r . (do (← x a) b))))"
    );
    assert_eq!(ex("m >>= k do\n  a"), "(seq m >>= k (tail (do a)))");
    assert_eq!(ex("f (do\n  a\n  b) c"), "(seq f (paren (do a b)) c)");
    // a name on a line further left goes on behind it
    assert_eq!(
        ex("if c\n  then do\n    a\n    b\n  else if d\n  then do a\n  else λ x. x"),
        "(seq if c then (tail (do a b)) else if d then (tail (do a)) else (tail (λ x . x)))"
    );
    assert_eq!(ex("(do a , do b)"), "(tuple (do a) (do b))");
    assert_eq!(ex("rw p do\n  a"), "(seq rw p (tail (do a)))");
    assert_eq!(ex("A → do\n  a"), "(→ A (do a))");
    assert_eq!(ex("(W do\n  a) → B"), "(→ (paren (seq W (tail (do a)))) B)");
    // what a block holds does not classify the bracket around it
    assert_eq!(
        ex("(do\n  let x : A = a\n  (y : B) ← b\n  c)"),
        "(paren (do (let x : A = a) (← ( y : B) b) c))"
    );
    // a statement's right side reaches as far as the statement does
    assert_eq!(
        ex("do\n  x ← f λ y. y\n    z\n  b"),
        "(do (← x (seq f (tail (λ y . (seq y z))))) b)"
    );
    // `←` is a name everywhere else, inside a statement's brackets too
    assert_eq!(ex("a ← b"), "(seq a ← b)");
    assert_eq!(ex("do\n  f (a ← b)"), "(do (seq f (paren (seq a ← b))))");
    assert_eq!(ex("do\n  x ← «←»\n  «←» x"), "(do (← x ←) (seq ← x))");
    for (src, says) in [
        ("f = do", "has no statement"),
        ("f = do\ng = a", "has no statement"),
        ("f = (do)", "has no statement"),
        ("f = do\n  x ← a", "the last statement"),
        ("f = do\n  a\n  let x = b", "the last statement"),
        (
            "f = do\n  let x = b\n  in x",
            "indent it past the statements' column",
        ),
        ("f = do\n  c x ← a\n  b", "has one thing before it"),
        ("f = do\n  x ← y ← a\n  b", "has one thing before it"),
        ("f = do\n  (c x) ← a\n  b", "a λ binder"),
        ("f = do\n  (x y : A) ← a\n  b", "binds one name"),
        ("f = do\n  in ← a\n  b", "cannot name a binder"),
        ("f = do\n  ← a\n  b", "has one thing before it"),
        ("f = do\n  x ←\n  b", "expected an expression"),
        ("f = let x = do a in x", "parenthesize it"),
        (
            "f : W do\n      A\n    → B",
            "`→` cannot follow a `do` block",
        ),
        (
            "f : in_s do\n      A\n    → B",
            "`→` cannot follow a `do` block",
        ),
        ("f : do\n      A\n    → B", "cannot go on"),
        ("f = do\n  g do\n      a\n    y ← b\n  c", "cannot go on"),
        // (nor after a coercion that ends in one)
        ("f = coe 0 1 (i. A) do\n      a\n    - b", "cannot go on"),
        ("f = coe 0 1 (i. A) do\n      a\n    λ x. x", "cannot go on"),
        (
            "f = g coe 0 1 (i. A) coe 1 0 (j. A) λ x. do\n      a\n    b",
            "cannot go on",
        ),
        ("f = do\n  a\n    where\n  b", "a clause's `where`"),
        ("do : A", "no declaration begins with `do`"),
        ("f do = a", "«do»"),
        ("f = λ do. a", "cannot name a binder"),
    ] {
        let e = perr(src);
        assert!(e.contains(says), "{src}\n{e}");
    }
}

/// §2.3 "`do`": a `;` between two statements is a new line at the block's column.
#[test]
fn a_semicolon_parts_the_statements_of_a_do_block() {
    // (one line, the same over several)
    for (one, several) in [
        ("do v ← f x ; claim v", "do\n  v ← f x\n  claim v"),
        ("do a;b", "do\n  a\n  b"),
        (
            "do a ← g x ; after λ r. claim r a",
            "do\n  a ← g x\n  after λ r. claim r a",
        ),
        // an inner block takes the rest of the line
        (
            "do p ← q ; v ← regain p ; after λ r. do claim r v ; hold p",
            "do\n  p ← q\n  v ← regain p\n  after λ r. do\n    claim r v\n    hold p",
        ),
        // …up to the closer of a bracket around it
        (
            "do a ; after (λ r. do b ; c) ; d",
            "do\n  a\n  after (λ r. do\n    b\n    c)\n  d",
        ),
        ("do x ← (do a ; b) ; c", "do\n  x ← (do\n    a\n    b)\n  c"),
        // a λ and a `let … in` reach as far as their statement does
        ("do a ; λ r. b ; c", "do\n  a\n  λ r. b\n  c"),
        (
            "do let w = h ; let (u , v) : T = i ; let y = w in k y ; l",
            "do\n  let w = h\n  let (u , v) : T = i\n  let y = w in k y\n  l",
        ),
        // beside new lines, before one and after one
        (
            "do a ; b\n       c ; d\n         e\n         ; f ;\n         g",
            "do\n  a\n  b\n  c\n  d e\n  f\n  g",
        ),
        ("f (do a ; b) c", "f (do\n  a\n  b) c"),
        ("(do a ; b , do c ; d)", "(do\n  a\n  b , do\n  c\n  d)"),
        (
            "elim [ z ↦ do a ; b | s n ↦ do c ; d ]",
            "elim [ z ↦ do\n  a\n  b | s n ↦ do\n  c\n  d ]",
        ),
        ("g {x = do a ; b}", "g {x = do\n  a\n  b}"),
        // a record in a block, and a block in parentheses in a record
        (
            "do x ← record { y = a ; z = b } ; c",
            "do\n  x ← record { y = a ; z = b }\n  c",
        ),
        (
            "record { x = (do a ; b) ; y = do c ; }",
            "record { x = (do\n  a\n  b) ; y = do c }",
        ),
    ] {
        assert_eq!(ex(one), ex(several), "{one}");
    }
    assert_eq!(
        ex("do v ← f x ; claim v"),
        "(do (← v (seq f x)) (seq claim v))"
    );
    // directly in a record's braces a `;` is the record's, as it was
    assert_eq!(
        ex("record { x = do a ; y = k λ r. do b ; z = c }"),
        "(record (x (do a)) (y (seq k (tail (λ r . (do b))))) (z c))"
    );
    for (src, at, says) in [
        // it stands between two statements
        ("f = do a ; b ;", "1:14:", "no statement after it"),
        ("f = (do a ; b ;)", "1:15:", "no statement after it"),
        ("f = do a ;; b", "1:10:", "no statement after it"),
        // …and not beside a new line at the column, which has parted the two already
        (
            "f = do a ;\n       b",
            "1:10:",
            "not needed, and not allowed",
        ),
        ("f = do\n  a ;\n  b", "2:5:", "not needed, and not allowed"),
        (
            "f = do a\n       ; b",
            "2:8:",
            "not needed, and not allowed",
        ),
        ("f = do ; a", "1:8:", "no statement before it"),
        ("f = (do ; a)", "1:9:", "no statement before it"),
        // the rules of a block hold on one line
        ("f = do a ; x ← b", "1:12:", "the last statement"),
        ("f = do a ; let x = b", "1:12:", "the last statement"),
        ("f = do a ; c x ← b ; d", "1:16:", "has one thing before it"),
        ("f = let x = do a ; b in x", "1:22:", "parenthesize it"),
        ("f = do a ; b where\n  c = d", "1:14:", "a clause's `where`"),
        // the clash: what follows a record's `;` is a field
        (
            "f = record { x = do a ; b ; y = c }",
            "1:27:",
            "expected `=`, found `;` (note: the `;` at 1:23 is the record's",
        ),
        (
            "f = record { x = do a ; (b) }",
            "1:25:",
            "expected a field name, found `(` (note: the `;` at 1:23 is the record's",
        ),
        (
            "f = record { x = do v ← a ; b v }",
            "1:21:",
            "the `;` after it is the record's",
        ),
        (
            "f = record {\n  x = do\n    a ; b\n    c;\n}",
            "4:5:",
            "the `;` at 3:7 is the record's",
        ),
        // it is no separator anywhere else
        ("f = a ; b", "1:7:", "cannot continue the declaration"),
        ("f = do g (a ; b)", "1:13:", "expected `)`"),
        (
            "f = a where\n  b : T ; c : T",
            "2:9:",
            "cannot continue the declaration",
        ),
        (
            "f = [ φ ↦ a ; ψ ↦ b ]",
            "1:13:",
            "separated by `|`, not `;`",
        ),
        (
            "f = [ φ ↦ do a ; ψ ↦ b ]",
            "1:20:",
            "`↦` cannot continue the statement",
        ),
    ] {
        let e = perr(src);
        assert!(e.starts_with(at) && e.contains(says), "{src}\n{e}");
    }
    // a `;` of the block around, after an inner block that a new line has ended, is no record's
    let e = perr("f = do k do a\n            x ← b\n         ; c");
    assert!(e.starts_with("2:13:") && !e.contains("record"), "{e}");
    // a field that no block stands before gets no note
    assert!(!perr("f = record { x = a ; b }").contains("note"));
}

#[test]
fn brackets_systems_cofibrations() {
    assert_eq!(
        ex("[ i = 0 ↦ a | i = 1 ↦ b ]"),
        "(sys ((= i 0) ↦ a) ((= i 1) ↦ b))"
    );
    assert_eq!(ex("[ | i = 0 ↦ a ]"), "(sys ((= i 0) ↦ a))");
    assert_eq!(ex("[ ]"), "(sys)");
    assert_eq!(ex("A [ φ ↦ u ]"), "(seq A (sys (φ ↦ u)))");
    assert_eq!(ex("[ φ ] → A"), "(Π ([φ]) A)");
    assert_eq!(ex("[ i = 0 ] [ ψ ] x"), "(seq ([(= i 0)]) ([ψ]) x)");
    assert_eq!(
        ex("(o : [ φ ∨ ψ ]) → A o"),
        "(Π ( o : ([(∨ φ ψ)])) (seq A o))"
    );
    assert_eq!(ex("(i : 𝕀) [ i = 0 ] → A"), "(Π ( i : 𝕀) ([(= i 0)]) A)");
    // a cofibration binder may begin a telescope (then it is a Π binder, not an item)
    assert_eq!(ex("[ φ ] (x : A) → B"), "(Π ([φ]) ( x : A) B)");
    assert_eq!(ex("[ φ ] {x : A} → B"), "(Π ([φ]) (implicit x : A) B)");
    assert_eq!(ex("[ φ ] [ ψ ] → B"), "(Π ([φ]) ([ψ]) B)");
    assert_eq!(
        ex("(i j : 𝕀) → A i [ i = 0 ↦ a | j = 1 ↦ b ]"),
        "(Π ( i j : 𝕀) (seq A i (sys ((= i 0) ↦ a) ((= j 1) ↦ b))))"
    );
}

#[test]
fn braces() {
    assert_eq!(
        ex("f {A = ℕ} {0, ℓ ⊔ ℓ' + 1}"),
        "(seq f (named A ℕ) (levels 0 (⊔ ℓ (+ ℓ' 1))))"
    );
    assert_eq!(ex("{x : A} → B"), "(Π (implicit x : A) B)");
    assert_eq!(
        ex("(f : A → B) {x y : A} → P"),
        "(Π ( f : (→ A B)) (implicit x y : A) P)"
    );
    assert!(perr("x = f {y : A}").contains("implicit binder"));
}

#[test]
fn instance_brackets() {
    assert_eq!(
        ex("f {A = ℕ} ⦃o = e⦄ ⦃p⦄"),
        "(seq f (named A ℕ) (instance o e) (instance p))"
    );
    assert_eq!(
        ex("{A : T} ⦃x y : A⦄ → B"),
        "(Π (implicit A : T) (instance x y : A) B)"
    );
    assert_eq!(
        ex("λ ⦃x⦄ ⦃y = z⦄. e"),
        "(λ (instance x) (instance y = z) . e)"
    );
    // each pairs only with the other, and two braces are two braces
    assert!(perr("x = f ⦃o = e}").contains("expected `⦄` here, found `}`"));
    assert!(perr("x = f {o = e⦄").contains("expected `}` here, found `⦄`"));
    assert!(perr("x = {{o : A}} → B").contains("stands in `⦃ ⦄`"));
    assert!(!perr("instance t : A = a").contains("marks one definition"));
    // no `_`, no levels, no record's fields, no `use` list
    for text in [
        "x = ⦃_ : A⦄ → B",
        "x = ⦃o _ : A⦄ → B",
        "x = f ⦃0⦄",
        "x = f ⦃ℓ, κ⦄",
        "f ⦃ℓ⦄ : A",
        "data D ⦃ℓ⦄ : Type ℓ where",
        "x = record ⦃a = b⦄",
        "use M.⦃a⦄",
        "open r use ⦃a⦄",
    ] {
        perr(text);
    }
}

#[test]
fn sigma_and_arrows() {
    assert_eq!(ex("(a : A) × B a"), "(seq (Σ a : A) B a)");
    assert_eq!(
        ex("(a : A) × (b : B) × C → D"),
        "(→ (seq (Σ a : A) (Σ b : B) C) D)"
    );
    assert_eq!(ex("A × B → C × D"), "(→ (seq A × B) (seq C × D))");
    assert_eq!(ex("(x y : A) (z : B) → C"), "(Π ( x y : A) ( z : B) C)");
    assert_eq!(ex("A → (x : B) → C"), "(→ A (Π ( x : B) C))");
    assert!(perr("x = f (a : A) b").contains("`×` after the Σ binder"));
    assert!(perr("x = (a : A) b").contains("`→` after the binders"));
    assert!(perr("x = (a : A)").contains("`→` after the binders"));
    assert!(perr("x = (a : A) (b : B) × C").contains("cannot continue a Π telescope"));
}

#[test]
fn binders_lets_projections() {
    assert_eq!(
        ex("λ x _ {y} {z = w} (a b : T) (p , q). e"),
        "(λ x _ (implicit y) (implicit z = w) ( a b : T) (tuple p q) . e)"
    );
    assert_eq!(
        ex("let (a , b) = p in let c : T = a in c"),
        "(let (tuple a b) = p in (let c : T = a in c))"
    );
    assert_eq!(ex("(e.1 b).0.f"), "(seq (paren (seq e.1 b)) .0 .f)");
    assert_eq!(ex("M.f Data.Nat.◌+◌ x"), "(seq M.f Data.Nat.◌+◌ x)");
    for term in [
        "r .f",
        "(x) .0",
        "(.g)",
        "record {}.g",
        "(x){- c -}.g",
        "r\n  .f",
        "Type (0).f",
        "coe 0 1 (i. A) x .f",
        "(← .f)",
    ] {
        let said = perr(&format!("x = {term}"));
        assert!(said.contains("no space before the dot"), "{term}: {said}");
    }
    assert!(perr("x = λ. y").contains("λ binder"));
    assert!(perr("x = λ y e").contains("λ binder"));
    assert!(perr("x = λ {}. y").contains("expected the implicit's name"));
    assert!(perr("x = let a = b c = d in a").contains("expected `in`, found `=`"));
}

#[test]
fn keyword_forms() {
    assert_eq!(
        ex("Type 0 → Type (ℓ ⊔ 1)"),
        "(→ (Type 0) (Type (paren (⊔ ℓ 1))))"
    );
    assert_eq!(ex("coe 0 1 (i. A i) a"), "(coe 0 1 (i. (seq A i)) a)");
    assert_eq!(
        ex("coe r s (_. A) (f x)"),
        "(coe r s (_. A) (paren (seq f x)))"
    );
    assert_eq!(
        ex("fcoe 0 1 (i. X p (e i)) a"),
        "(fcoe 0 1 (i. (seq X p (paren (seq e i)))) a)"
    );
    assert_eq!(
        ex("tcoe r s (i. X (p i)) a"),
        "(tcoe r s (i. (seq X (paren (seq p i)))) a)"
    );
    assert_eq!(
        ex("hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]"),
        "(hcom 0 1 (paren (seq p i)) (tubes ((= i 0) ↦ j. a) ((= i 1) ↦ j. (seq q j))))"
    );
    assert_eq!(ex("com 0 1 (i. A) a [ ]"), "(com 0 1 (i. A) a (tubes))");
    // (names of `Prim`: the parser does not know them)
    assert_eq!(ex("vproj r v e x"), "(seq vproj r v e x)");
    assert_eq!(ex("𝕀 → 𝔽"), "(→ 𝕀 𝔽)");
    assert_eq!(
        ex("record { a = x; b = λ y. y; }"),
        "(record (a x) (b (λ y . y)))"
    );
    assert_eq!(
        ex("{! f ? !} ?g {! !}"),
        "(seq ({! (seq f ?) !}) ?g ({! !}))"
    );
    assert!(perr("x = coe 0 1 A a").contains("a line `(i. A)`"));
    assert!(perr("x = hcom 0 1 a [ i = 0 ↦ u ]").contains("tube's dimension binder"));
    assert!(perr("x = hcom 0 1 a [ i = 0 ↦ (u) ]").contains("tube's dimension binder"));
    assert!(perr("x = hcom 0 1 [ i = 0 ↦ j. u ]").contains("cap before the tubes"));
    assert_eq!(ex("record { }"), "(record)");
    // a record type with no name: the first field's sign tells, and the others follow it
    assert_eq!(
        ex("record { a : A; b : B a; } → C"),
        "(→ (record-type (a A) (b (seq B a))) C)"
    );
    assert_eq!(
        ex("f (record { 0 : A ; 12 : B }) (record { 0 = a })"),
        "(seq f (paren (record-type (0 A) (12 B))) (paren (record (0 a))))"
    );
    // a record's pattern: after a λ, before a `←`, in a `let`
    assert_eq!(
        ex("λ record { a = x; b = (y , _) } z. x"),
        "(λ (record (a x) (b (tuple y _))) z . x)"
    );
    assert_eq!(
        ex("let record { a = x } : T = e in x"),
        "(let (record (a x)) : T = e in x)"
    );
    assert_eq!(
        ex("do record { a = x } ← e ; x"),
        ex("do
  record { a = x } ← e
  x")
    );
    // a pattern with its type, after a λ and before a `←`
    assert_eq!(
        ex("λ ((x , y) : A × B) (record { a = z } : T) w. x"),
        "(λ (annotated (tuple x y) : (seq A × B)) (annotated (record (a z)) : T) w . x)"
    );
    assert_eq!(
        ex("do ((x , y) : A) ← e ; x"),
        ex("do
  ((x , y) : A) ← e
  x")
    );
    // (what is no pattern with a `:` after it is read as before: a tuple pattern whose first part is a tuple)
    assert_eq!(ex("λ ((x , y) , z). x"), "(λ (tuple (tuple x y) z) . x)");
    assert!(perr("x = λ (record { a : A } : T). a").contains("this is a record TYPE"));
    assert!(perr("x = λ record { a : A }. a").contains("this is a record TYPE"));
    assert!(perr("x = let record { a : A } = e in a").contains("this is a record TYPE"));
    assert!(perr("x = record { a : A ; b = c }").contains("expected `:`, found `=`"));
    assert!(perr("x = record { a = c ; b : A }").contains("expected `=`, found `:`"));
    for label in ["07", "0x1", "1_0", "_", "99999999999999999999"] {
        let said = perr(&format!("x = record {{ {label} : A }}"));
        assert!(said.contains("expected a field name"), "{label}: {said}");
    }
    assert!(perr("x = Type").contains("universe level"));
}

#[test]
fn elim_forms() {
    assert_eq!(
        ex("elim [ zero ↦ a | suc (n → h) ↦ h ]"),
        "(elim (case zero a) (case (seq suc (paren (→ n h))) h))"
    );
    assert_eq!(ex("elim e [ ]"), "(elim e)");
    assert_eq!(
        ex("elim (p x) as P Q [ | c ↦ d ]"),
        "(elim (paren (seq p x)) (as P Q) (case c d))"
    );
    assert_eq!(
