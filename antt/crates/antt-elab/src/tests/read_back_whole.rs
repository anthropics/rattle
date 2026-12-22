































                 abbrev Pn : ℕ → Type 0\nPn n = ℕ\n\nG : ℕ → ℕ\nG n = n\n\nR3 : ℕ → ℕ → ℕ → Type 0\nR3 a b c = ℕ\n\nTwo : ℕ → (A : Type 0) → A → Type 0\nTwo a A b = ℕ\n\n";
                "{PRELUDE}{LOGIC}{decls}t : (y : ℕ) → Keep y {part} → Keep (zero + y) {part}\nt y e = {proof}\n"
                &format!("E (λ y. wp q{n} y Q) → E (λ y. wp p{n} y Q)"),
                &format!("wp q{n} x Q → wp p{n} x Q"),
             abbrev Cube : Type 0\nCube = (u v : 𝕀) → ℕ [ ]\n\n\
             data Bx (p : ℕ → Type 0) : Type 0 where\n  bx : Bx p\n\nmkb : ℕ → Bx (λ v. ℕ)\nmkb n = bx\n\ng : ℕ → ℕ\ng n = n\n\n\
             data R : Type 0 where\n  r : R\n\nQ : R → R → Type 0\nQ a b = ℕ\n\n\
             data T (A : Type 0) : Type 0 where\n  leaf : T A\n\nmk : (n : ℕ) → T (F n) → ℕ\nmk n t = zero\n\n\
             Keep : ℕ → R → Type 0\nKeep a b = ℕ\n\n\
             P (f (λ u. let s : T (F {n}) = u zero zero zero zero zero zero zero zero zero in node s s))"
             P : ℕ → ℕ → Type 0\nP a b = ℕ\n\nP2 : ℕ → ℕ → ℕ\nP2 a b = a\n\n\
             P2 : ℕ → ℕ → Type 0\nP2 a b = ℕ\n\n\
             R2 : ℕ → ℕ → Type 0\nR2 a b = ℕ\n\n\
             t : (x y : ℕ) → P2 y (hd {0}) → P2 (zero + y) (hd {0})\nt x y h = simp zero-add h\n",
             t : (y : ℕ) (l : (i : 𝕀) → ℕ [ ]) (pr : (b : Cube) → IsContr (Fiber ℕ Cube {f} b)) → Keep y {part} → Keep (zero + y) {part}\n\
             t : (y : ℕ) → ({}) → {}\nt y h = {proof}\n",
             t : (y : ℕ) → Keep y {part} → Keep (zero + y) {part}\nt y e = rw (zero-add y) e\n"
             t : (y : ℕ) → Keep y {part} → Keep (zero + y) {part}\nt y e = rw (zero-add y) e\n"
             t : (y : ℕ) → P y {part} → P (zero + y) {part}\nt y e = rw (zero-add y) e\n"
             t : (y : ℕ) → R2 y {part} → R2 (zero + y) {part}\nt y e = rw (zero-add y) e\n"
             t y h = {proof}\n"
             t y l pr e = {proof}\n"
            !shown.cut && shown.glued.starts_with("let s : ℕ → Type 0 = "),
            "(f : (({nine} → T (F {n})) → T (F {n})) → R) → \
            "(z1 z2 : {b}) (g : {b} → ℕ) → Q (h1 (g z1) (wc {tree} {tree})) (h1 (g z2) (wc {tree} {tree}))"
            "{laid:#?}"
            "{laid:#?}"
            "{PRELUDE}abbrev Pn : ℕ → Type 0\nPn n = ℕ\n\nc : (n : ℕ) → Pn n\nc n = zero\n\nh : ℕ → ℕ → ℕ\nh a b = a\n\n\
            "{PRELUDE}data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nhd : L → ℕ\nhd l = zero\n\n\
            "{PRELUDE}data U (n : ℕ) : Type 0 where\n  u : U n\n\nabbrev D : (n : ℕ) → U n → ℕ → Type 0\nD n w v = ℕ\n\n\
            "{PRELUDE}g : ℕ → ℕ\ng n = n\n\ng2 : ℕ → ℕ → ℕ\ng2 a b = a\n\nKeep : ℕ → Type 0 → Type 0\nKeep a b = ℕ\n\n\
            "{PRELUDE}g : ℕ → ℕ\ng n = n\n\nh : ℕ → ℕ\nh n = n\n\nF : ℕ → Type 0\nF n = ℕ\n\n\
            "{PRELUDE}R2t : Type 0 → Type 0 → Type 0\nR2t a b = ℕ\n\nKeep : ℕ → Type 0 → Type 0\nKeep a b = ℕ\n\n\
            "{PRELUDE}{TREES}g : ℕ → ℕ\ng n = n\n\nh : ℕ → ℕ\nh n = n\n\nboth : R → R → R\nboth a b = a\n\n\
            "{PRELUDE}{TREES}t : (y : ℕ) → ((f : T (F y) → R) → P (f {big})) → (f : T (F (zero + y)) → R) → P (f {big})\n\
            "{PRELUDE}{TREES}t : (y : ℕ) → ({from}) → {to}\nt y h = {proof}\n"
            "{PRELUDE}{TREES}t : (y : ℕ) → P (mk y {big}) → P (mk (zero + y) {big})\nt y h = {proof}\n"
            "{} bytes: {:.200}",
            )
            ));
            .replace(
            .replace("t : (Q", "E : (ℕ → Type 0) → Type 0\nE f = ℕ\n\nt : (Q")
            assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
            assert_eq!(d.status, Status::HasHoles, "{d:?}");
            d.steps.elaboration
            format!("(both (mk {} {tree}) {c})", code(i))
            format!("(P2 (mk {} leaf) {c})", code(i))
            format!("(R2t {x} {x} → ℕ)")
            i /= 2;
            i /= 2;
            laid.lines[1].trim().starts_with("× Q (suc (suc "),
            laid.whole && laid.out_of_scope.is_empty() && laid.in_marks.is_empty(),
            let checked = check_file(&src, stack);
            let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
            list(n)
            panic!("{} goals", d.goals.len())
            panic!("{} goals", d.goals.len())
            s = format!("({} {s})", if i % 2 == 1 { "g" } else { "h" });
            s = format!("({} {s})", if i % 2 == 1 { "g" } else { "h" });
            shown.glued
            shown.glued.len(),
            side("(zero + y)")
            side("y"),
            src += &format!("abbrev {p}{k} : Body\n{p}{k} = seq {p}{} tick\n\n", k - 1);
            steps_of_t(format!(
            text(n, "Q s", "").replace("t Q x h = simp zero-add h", "t Q x h = simp zero-add ?");
         abbrev p0 : Body\np0 = test\n\nabbrev q0 : Body\nq0 = tested\n\n"
         data R : Type 0 where\n  r : R\n\nh1 : (n : ℕ) → T n → R\nh1 n t = r\n\nQ : R → R → Type 0\nQ a b = ℕ\n\n\
         data R : Type 0 where\n  r : R\n\nh1 : (n : ℕ) → W (T n) → R\nh1 n t = r\n\nQ : R → R → Type 0\nQ a b = ℕ\n\n\
         data R : Type 0 where\n  r : R\n\nh3 : (m n : ℕ) → W2 (T m) (T n) → R\nh3 m n t = r\n\nQ : R → R → Type 0\nQ a b = ℕ\n\n\
         data W (A : Type 0) : Type 0 where\n  wc : A → A → W A\n\n\
         data W2 (A B : Type 0) : Type 0 where\n  mk3 : A → B → A → W2 A B\n\n\
         t : (B : Type 0) (e : Top ≡ B) → ({}) → {}\nt B e k = rw (e) k\n",
         t : (B : Type 0) (e : Top ≡ B) → ({}) → {}\nt B e k = rw (e) k\n",
         t : (B : Type 0) (e : Top ≡ B) → ({}) → {}\nt B e k = rw (e) k\n",
         wp (seq a b) s Q = wp a s (after (λ s'. {more}wp b s' Q) Q)\n\n\
         wp test s Q = (zero + s ≡ s) × {rest}\n\
         wp tested s Q = (s ≡ s) × {rest}\n\
         wp tick s Q = step s (λ s'. Q s')\n\
        "a tree 16 times as large costs {at_5} -> {at_9} steps"
        "four more levels cost {at_8} -> {at_12} steps"
        "four more levels cost {at_8} -> {at_12} steps"
        "four more levels cost {at_8} -> {at_12} steps"
        "four more levels cost {at_8} -> {at_12} steps"
        "four more levels cost {at_8} -> {at_12} steps"
        "four more levels cost {at_8} -> {at_12} steps"
        "four more levels cost {at_8} -> {at_12} steps"
        "four more levels cost {at_8} -> {at_12} steps. Written as a tree the continuation is 16 times as large"
        "six more levels cost {at_18} -> {at_24} steps. Written as a tree the goal is 64 times as large"
        "t : (Q : ℕ → Type 0) (x : ℕ) → wp q{n} x Q → wp p{n} x Q\nt Q x h = simp zero-add h\n"
        "twice as many types cost {at_200} -> {at_400} steps"
        "twice the length costs {at_200} -> {at_400} steps"
        "{PRELUDE}record Top : Type 0 where\n\ndata T (n : ℕ) : Type 0 where\n  leaf : T n\n  node : T n → T n → T n\n\n\
        "{PRELUDE}record Top : Type 0 where\n\ndata T (n : ℕ) : Type 0 where\n  leaf : T n\n  node : T n → T n → T n\n\n\
        "{PRELUDE}record Top : Type 0 where\n\ndata T (n : ℕ) : Type 0 where\n  leaf : T n\n  node : T n → T n → T n\n\n\
        "{PRELUDE}{LOGIC}abbrev wp : Body → ℕ → (ℕ → Type 0) → Type 0\n\
        )
        )
        )
        )
        )
        )
        )
        ));
        ));
        ));
        );
        );
        );
        );
        );
        .map(|depth| all_steps_of_t(src(depth)))
        .map(|it| it.elaboration - it.largest_task.elaboration);
        // (the hypotheses are listed: this context has no written `let`, and until rule 3 each of them then counted as too large)
        // (the stated form is the reader's term)
        // (what there is to prove first, and how the rest begins)
        0 => "leaf".to_string(),
        _ => format!("(node {0} {0})", tree(depth - 1)),
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!((goal.context_text()).starts_with("Q : ℕ → Type 0\nx : ℕ\nh : wp q12 x Q  ("));
        assert!((goal.context_text()).starts_with("Q : ℕ → Type 0\nx : ℕ\nh : wp q18 x Q  ("));
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(goal.by_shape.is_some());
        assert!(said.starts_with("let s : ℕ → Type 0 = "), "{said}");
        assert_eq!(d.status, Status::Admitted, "`t` is well typed: {d:?}");
        assert_eq!(d.status, Status::HasHoles, "{d:?}");
        assert_eq!(laid.lines[0].trim(), "x ≡ x");
        assert_ne!(said, crate::elab::GOAL_NOT_SHOWN);
        at_12 < 2 * at_8,
        at_12 < 2 * at_8,
        at_12 < 2 * at_8,
        at_12 < 2 * at_8,
        at_12 < 3 * at_8,
        at_12 < 3 * at_8,
        at_12 < 3 * at_8,
        at_12 < 3 * at_8,
        at_24 < 2 * at_18,
        at_400 < 3 * at_200,
        at_400 < 3 * at_200,
        at_9 < 3 * at_5,
        d.steps
        for p in ["p", "q"] {
        for proof in ["rw (zero-add y) e", "simp zero-add e"] {
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("(z : U {n}) (f : Bx (D {n} z) → ℕ → R) → Q (f {big} zero) (f {big} (suc zero))")
        format!("(z1 z2 : {b}) (g : {b} → ℕ) → Q (h3 (g z1) (g z2) (mk3 {tree} {tree} {tree})) r")
        let (from, to) = (side("y"), side("(zero + y)"));
        let [goal] = &d.goals[..] else {
        let [goal] = &d.goals[..] else {
        let big = tree(5);
        let big = tree(5);
        let checked = check_file(&src, stack);
        let checked = check_file(&src, stack);
        let checked = check_file(&src, stack);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        let laid = goal.by_shape.as_ref().expect("laid out");
        let mut s = "zero".to_string();
        let mut s = "zero".to_string();
        let part = (1..=40).fold("r".to_string(), |c, i| {
        let part = (1..=n).fold("zero".to_string(), |c, i| {
        let part = chain(n, "Type 0", "(R2t ℕ ℕ → ℕ)", |x| {
        let part = chain(n, "ℕ", "c (h zero zero)", |x| format!("c (h {x} {x})"));
        let said = &goal.goal.as_ref().expect("a type").glued;
        let shown = goal.goal.as_ref().expect("a type");
        let src =
        let src = format!(
        let src = format!(
        let tree = tree(depth);
        s
        s
        side("B"),
        side("B"),
        side("Top")
        side("Top")
        steps_of_t(format!(
        steps_of_t(format!(
        steps_of_t(format!(
        steps_of_t(src);
        steps_of_t(src);
        text += &format!("let x{i} : {ty} = {} in ", step(&format!("x{}", i - 1)));
        text(n, "Q s", "")
        three("B"),
        three("Top")
        while i > 0 {
        while i > 0 {
        |b: &str| format!("(z1 z2 : {b}) (g : {b} → ℕ) → Q (h1 (g z1) {tree}) (h1 (g z2) {tree})");
        }
        }
        }
        }
        })
        });
        });
        });
        };
        };
    )
    ));
    ));
    ));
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
    // (here `h …` is served within reach, in `G (h …)`, which must then know that it holds the placeholder too)
    // (here the term is closed, and only its type mentions the binder `w`)
    // (the signature's text is a tree: the steps of the call's task are what the largest task leaves)
    // (The tree stands at `T (g z1)`, then at `T (g z2)`, then at the first type again, where it is bound. What stands at the second must not be
    // the term that is bound, or the variable would come to stand there.)
    abbrev after : (ℕ → Type 0) → (ℕ → Type 0) → ℕ → Type 0\nafter K Q s = K s\n\n\
    abbrev step : ℕ → (ℕ → Type 0) → Type 0\nstep s K = K (suc s)\n\n\
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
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
    F : ℕ → Type 0\nF n = ℕ\n\ndata R : Type 0 where\n  r : R\n\nmk : (n : ℕ) → T (F n) → R\nmk n t = r\n\nP : R → Type 0\nP r = ℕ\n\n";
    for i in 2..=n {
    for k in 1..=n {
    for part in [fields, by_the_type, handed_on] {
    for proof in ["rw (zero-add y) e", "simp zero-add e"] {
    for proof in ["rw (zero-add y) h", "simp zero-add h"] {
    for proof in ["rw (zero-add y) h", "simp zero-add h"] {
    for proof in ["rw (zero-add y) h", "simp zero-add h"] {
    for proof in ["rw (zero-add y) h", "simp zero-add h"] {
    format!("({text}x{n})")
    g : ℕ → ℕ\ng n = n\n\nR2 : ℕ → ℕ → Type 0\nR2 a b = ℕ\n\n";
    infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
    infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nm + zero = m\nm + suc n = suc (m + n)\n\n\
    let (at_18, at_24) = (steps(18), steps(24));
    let (at_200, at_400) = (steps_of_t(src(200)), steps_of_t(src(400)));
    let (at_200, at_400) = (steps_of_t(src(200)), steps_of_t(src(400)));
    let (at_8, at_12) = (steps_of_t(src(8)), steps_of_t(src(12)));
    let (at_8, at_12) = (steps_of_t(src(8)), steps_of_t(src(12)));
    let [at_5, at_9] = [5, 9]
    let at_12 = steps_of_t(src(12));
    let at_12 = steps_of_t(text(12, "((y : ℕ) → Q y → Q s)", ""));
    let at_12 = steps_of_t(text(12, "(Q s → Q s)", ""));
    let at_12 = steps_of_t(text(12, "Q s", ""));
    let at_12 = steps_of_t(text(12, "Q s", &more));
    let at_12 = steps_of_t(text(12, rest, ""));
    let at_8 = steps_of_t(src(8));
    let at_8 = steps_of_t(text(8, "((y : ℕ) → Q y → Q s)", ""));
    let at_8 = steps_of_t(text(8, "(Q s → Q s)", ""));
    let at_8 = steps_of_t(text(8, "Q s", ""));
    let at_8 = steps_of_t(text(8, "Q s", &more));
    let at_8 = steps_of_t(text(8, rest, ""));
    let big = "(mkb (g (g (g (g (g (g (g (g zero)))))))))";
    let by_the_type = format!("(((w : ℕ) → Two (h {closed}) (Pn w) {closed}) → One (h {closed}))");
    let closed = s.replace('x', "zero");
    let code = |mut i: usize| {
    let code = |mut i: usize| {
    let decls = "h : ℕ → ℕ\nh n = n\n\nOne : ℕ → Type 0\nOne a = ℕ\n\nKeep : ℕ → Type 0 → Type 0\nKeep a b = ℕ\n\n\
    let f = format!("(λ a u v. g2 {g8} {g8})");
    let fields = format!("((x : ℕ) × ((u : ℕ) → R2 (h {s}) {s}) × One (h {s}))");
    let g8 = "(g (g (g (g (g (g (g (g (l u)))))))))";
    let g8 = "(g (g (g (g (g (g (g (g s'))))))))";
    let handed_on = format!("((x : ℕ) × ((u : ℕ) → R3 (G (h {s})) (h {s}) {s}) × One (G (h {s})))");
    let list = |n: usize| format!("{}nil{}", "(cons x ".repeat(n), ")".repeat(n));
    let more = format!("R2 {g8} {g8} × ");
    let mut src = format!(
    let mut text = format!("let x1 : {ty} = {first} in ");
    let nine = "ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ";
    let part = format!("((i : 𝕀) → V i ℕ Cube ({f} , pr) [ ])");
    let rest = "(((i : 𝕀) → (Q s → Q s) [ i = 0 ↦ λ e. e | i = 1 ↦ λ e. e ]) × Q s)";
    let s = "(g (g (g (g (g (g (g (g x))))))))";
    let side =
    let side = |b: &str| {
    let side = |n: &str| {
    let side = |n: &str| {
    let src = text(12, "Q s", "").replace("t Q x h = simp zero-add h", "t Q x h = simp zero-add ?");
    let src = text(18, "Q s", "").replace("t Q x h = simp zero-add h", "t Q x h = simp zero-add ?");
    let src = |depth: usize| {
    let src = |n: usize| {
    let src = |n: usize| {
    let src = |n: usize| {
    let src = |n: usize| {
    let src = |n: usize| {
    let steps = all_steps_of_t(src);
    let steps = |n: usize| {
    let three = |b: &str| {
    let tree = tree(5);
    let tree = tree(5);
    match depth {
    src + &format!(
    steps.elaboration + steps.kernel
    steps_of_t(format!(
    steps_of_t(format!(
    steps_of_t(format!(
    zero-add : (n : ℕ) → zero + n ≡ n\nzero-add zero = λ i. zero\nzero-add (suc n) = λ i. suc (zero-add n i)\n\n";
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
    };
    };
    };
    ◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
 {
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
//!
//! changes the first field of a record type. The second field's type, which it leaves alone, holds that continuation.
//! continuation `Q` twice, so the continuation of a program nested N deep to the left is a graph of N nodes and a tree of 2ᴺ. `simp`
//! The texts are a small generator of verification conditions in continuation-passing style. `wp (seq a b) s Q` names its
//! What `rw` and `simp` leave unchanged keeps its sharing, also under binders.
//! Where it stands under binders it is written once for each depth, so four levels more cost twice as much, and not sixteen times.
/// `Bx (λ v. ℕ)`, as the kernel works it out.
/// `let x1 : {ty} = {first} in let x2 : {ty} = … in … xn`, each `step` of the one before.
/// `seq`'s continuation holds a term of 17 nodes twice that mentions its own variable `s'`. That term is bound under `s'`. The continuation
/// `simp zero-add ?` is what an author writes first, to see what is left of a long body. The hole's placeholder is a metavariable whose type is
/// `wp`, with `{rest}` for what `test` and `tested` say of the continuation `Q` and the state `s`, and `{more}` for what `seq`'s continuation says of
/// A call is settled wherever it stands, but its place need not be. `BIG` stands twice as an argument of `f`, whose type changes, and with it the
/// A full tree of `node`s, `depth` deep. Equal closed data is one node of the store, so its two halves are one value.
/// A function type that names the one before twice, as an argument at `Type 0`. No type is worked out for a type former, and it is bound at its
/// A list of one variable `n` times, beside a change. The kernel's read-back is linear in it, and so is this one: nothing is kept for the
/// all the same.
/// And that goal is SHOWN. Its own type is too large to write out as a tree, and the context above it is not. So the type is read for the report
/// around it mentions no `s'`, and is bound above.
/// as it is for the placeholder, with each part that stands at several places bound once by a `let`. The author is not told "this goal is not shown", and sees
/// At 12 levels the goal's tree has fewer nodes than its read-back is granted steps, and takes more steps than that to write. Its plain text would be cut. So the graph, which
/// Conversion goes by types. In the goal as it stands `g z1` and `g z2` convert, since `Top` has one element, so the tree's two places have
/// does not, and is bound above.
/// is read back with its sharing kept. But the tree is an argument of `f`, so its place is not settled, and no part of it is shared.
/// is tried next, is not taken, and the goal is shown as at 18 levels: whole, with its sharing kept, and laid out.
/// its `let` would stand between the layers.
/// its state `s'` before it goes on; the programs `p0` … `p{n}`, which begin
/// One closed constructor, `leaf`, is one node of the store, and stands here at `n` types, no two of which convert, in a closed part that `rw` passes
/// over and has read back. A row of the memo for each type would be a comparison of types at each later place: `n`² of them.
/// place's, a universe, which does not move.
/// rows that are kept for a node are the latest: were they the first four, then from the fifth type on no half would be met again, and
/// same depth: there it is out of the `let`'s reach, and is rebuilt.
/// second field, and is bound there. `h` of it is written in the second field with a placeholder, and stands in the third field too, at the
/// stands in both is bound, at `T (g z1)`. The walk's memo has `wc … …` with that `let` in it, and must not serve it at `W (T (g z2))`.
/// The call's own type, `Pn (h a a)`, is as large as the call. Its place's type is `ℕ`, and is settled: it is bound at that.
/// The continuation stands in a function type's domain and in its codomain, which is one binder deeper. It is written once for each depth, so the cost is a square.
/// The continuation stands under a dimension, in a path type written out, and beside it.
/// The fields of a record type stand side by side under the first field's variable `x`. A term of 17 nodes that mentions `x` stands twice in the
/// the goal and the hypotheses.
/// The goal stands under a λ, so the walk cannot tell whether the type of `y` has moved. The condition that `simp` leaves unchanged mentions `y`, as
/// the goal. A goal that was too large to write out for the report is not written out for the placeholder either.
/// The kernel checks `⟨u⟩ ⟨v⟩ t` at a 2-ary extension type by its two layers as they are written. A `V` type's equivalence is walked at no known
/// The same one step further in: `f`'s type changes, so the type of the variable `u` of the λ that `f` is given does. `u zero … zero` is a stuck
/// The same where the `let` lies INSIDE the term that is met again. Both fields of `wc` are of the parameter's type, one value, so the tree that
/// The same where the type comes from a variable: `f`'s type changes, so the type that `f` gives its argument does. `P (f …)` does not change, and
/// The same with a closed tree for `leaf`. Its halves are one node, so at each type the walk need go down one spine of it only. It does if the
/// the state that it begins from. Its calls and its continuations take their types from definitions, which do not move, so they are shared
/// The steps of `t`, which is admitted: the elaboration's, its calls' among them, and the kernel's.
/// The tree does not change, but its type does: `T (F (zero + y))` becomes `T (F y)`. Written out, it checks at either. A `let` for a half of it
/// the whole tree would be walked at each.
/// type of `z`. The type that `f` gave the place, `Bx (D (zero + y) z)`, is not even well formed in what is built. The `let` has the call's own type,
/// type, so the walk does not know the arity of the cube in it. The term that stands twice mentions `u` and not `v`: bound as high as can be,
/// types that convert. In what `rw` builds, `z1` and `z2` are of a type that is a variable, and they do not. The tree checks at each.
/// Under `y` the continuation is applied to `y`, so what is built from that mentions the binder and stays below it; the continuation itself
/// value of 19 nodes that stands at two places. Its head is `u`, so its type may have moved, and it is not shared either.
/// variable, which is too small to be named, and each tail of the list is met once.
/// with `test`, and `q0` … `q{n}`, which begin with `tested`; and `t`, which proves `wp p{n}` from `wp q{n}` by `simp zero-add`.
/// would fix the old type, and the kernel would refuse a right proof. An introduction that is typed by its place is written out.
const LOGIC: &str = "data Body : Type 0 where\n  tick : Body\n  test : Body\n  tested : Body\n  seq : Body → Body → Body\n\n\
const PRELUDE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
const TREES: &str = "data T (A : Type 0) : Type 0 where\n  leaf : T A\n  node : T A → T A → T A\n\n\
fn a_call_is_bound_at_its_own_type_and_not_at_its_places() {
fn a_call_whose_own_type_is_too_large_is_bound_at_its_places_if_that_is_settled() {
fn a_closed_tree_at_many_types_costs_as_its_depth_at_each() {
fn a_goal_whose_plain_text_would_be_cut_is_shown_with_its_sharing_kept() {
fn a_hole_for_all_that_simp_leaves_costs_as_the_graph() {
fn a_long_list_of_one_variable_costs_as_its_length() {
fn a_stuck_value_on_a_variable_that_a_lambda_binds_under_a_variable_whose_type_changes_is_written_out()
fn a_term_is_shared_between_two_depths() {
fn a_term_is_shared_under_a_dimension() {
fn a_term_that_binds_what_a_part_of_it_mentions_is_shared_all_the_same() {
fn a_term_that_holds_a_placeholder_is_not_served_out_of_reach_of_the_let() {
fn a_term_with_a_let_in_it_is_not_served_at_a_type_that_converts_by_a_variables_old_type() {
fn a_type_former_at_a_terms_place_is_bound_at_the_universe() {
fn all_steps_of_t(src: String) -> crate::session::DeclSteps {
fn an_introduction_under_a_variable_whose_type_changes_is_written_out() {
fn an_introduction_whose_places_type_changes_is_written_out() {
fn chain(n: usize, ty: &str, first: &str, step: impl Fn(&str) -> String) -> String {
fn no_let_comes_between_the_layers_of_a_cube() {
fn one_constructor_at_many_types_costs_as_their_number() {
fn steps_of_t(src: String) -> u64 {
fn text(n: usize, rest: &str, more: &str) -> String {
fn the_goal_that_simp_leaves_is_shown_with_its_sharing_kept() {
fn the_steps_of_simp_grow_with_the_graph_and_not_with_the_tree() {
fn tree(depth: usize) -> String {
fn two_places_whose_types_convert_by_a_variables_old_type_share_no_introduction() {
fn what_mentions_a_binder_stays_below_it() {
fn what_only_mentions_a_variable_whose_type_may_have_moved_is_shared() {
use crate::session::{Status, check_file};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
