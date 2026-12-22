
































































































                 later (λ y. app (λ (z : P (drop y (f q))). zero)) zero\n"
                "{head}\ngoal : ℕ → ℕ\ngoal k = {chain} let f : ({ty}) → ℕ = λ _. zero in let q : {ty} = {q} in \
             at : (n : ℕ) (x : P n) → Q n x\nat n x = q\n\ngoal : ℕ\ngoal = let f : ℕ → ℕ = _ in let g : ℕ → P {w} → ℕ = λ j x. \
             data P (n : ℕ) : Type 0 where\n  p : P n\n\nrecord U (A : Type 0) : Type 0 where\n\n\
             data P (n : ℕ) : Type 0 where\n  p : P n\n\nrecord U (A B : Type 0) : Type 0 where\n\n\
             goal : ℕ → ℕ\ngoal k = let w1 : ℕ = k in {lets}{}k\n",
             goal : ℕ → ℕ\ngoal k = let w1 : ℕ = k in {lets}{}k\n",
             let t : P {w} = _ in let e : Is f = is in let s : Q {w} t = at {w} x in c in c\n"
            "(i : 𝕀) → ℕ [ i = 0 ↦ w | i = 1 ↦ w ]",
            "+",
            "\
            "abbrev Φ : ℕ",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
            "goal : (n m : ℕ) → Φ n",
            "goal : (n m : ℕ) →",
            "k",
            "let b : Bool = _ in let C : {family} = _ in let y : sel b ({ty}) = {h} in let p : Is b = istrue in refl {{A = Cell}} {{a = (n , zero)}}"
            "let b : Bool = _ in let C : ℕ → Type 0 = _ in let y : sel b ({ty}) = succ2 in let p : Is b = istrue in refl {{A = Cell}} {{a = (n , zero)}}"
            "let b : Bool = {b} in let C : Type 0 = _ in let y : sel b ((z : ℕ) → C) = succ in let p : Is b = istrue in refl {{A = Cell}} {{a = (n , zero)}}"
            "let C : {family} = _ in let y : {ty} = {h} in refl {{A = Cell}} {{a = (n , zero)}}"
            "let w1 : {ty} = {first} in {}let w : {ty} = w{n} in",
            "two (λ y. (k, k)) (λ y. (k, k))",
            "Two (ℕ → Φ w8) (ℕ → Φ (w8 + k))",
            "{head}\ndata Is : (ℕ → ℕ) → Type 0 where\n  is : Is (λ x. x + x)\n\ndata Q (n : ℕ) (x : P n) : Type 0 where\n  q : Q n x\n\n\
            "{head}\ngoal : ℕ\ngoal = {chain} let f : P w → ℕ = λ _. zero in f p\n"
            "{ty}: {e10}, {e20}, {e40}"
            "λ i. w",
            "ℕ",
            &format!("{by_cases}abbrev Φ : (St → Cq zero)"),
            &format!("{keep}goal : (n m : ℕ) (i : 𝕀) → [ i = 0 ] →"),
            &format!("{keep}goal : (S : St → Cq zero) (x : (u : St) → (S u).C) (n m : ℕ) → Φ S"),
            (1..n).map(next).collect::<String>()
            ))
            .0
            .collect();
            .collect();
            .collect();
            .collect();
            .expect("the text declares it");
            .expect("the text declares it");
            .expect("the text declares it");
            .find(|d| d.name == "goal")
            .find(|d| d.name == "goal")
            .find(|d| d.name == "goal")
            .map(|i| format!("(x{i} : ℕ) → P (w12 + x{i}) → "))
            .map(|i| format!("let w{} : ℕ = w{i} + w{i} in ", i + 1))
            .map(|i| format!("let w{} : ℕ = w{i} + w{i} in ", i + 1))
            .map(|i| format!("let w{} : ℕ = w{i} + w{i} in ", i + 1))
            .replace("goal n m =", "goal S x n m =");
            .replace("Φ n =", "Φ S =")
            blank.repeat(blanks)
            e20 < most * e10 && e40 < most * e20,
            format!("let b : U ({nest}ℕ) = _ in ").repeat(5)
            format!("let b : U (ℕ → P w200) (ℕ → P {second}) = _ in ").repeat(20)
            let (chain, ty) = (lets(n, of, first, op), ty.replace("OWN", &lets(n, of, "x + k", op)));
            steps(format!(
         goal : (n m : ℕ) → Φ n ((zero , zero) ∷ (n , zero) ∷ (m , zero) ∷ [])\n\
         goal n m = {}{end}\n",
        "\
        "\
        "\
        "goal : (n m : ℕ) → ℕ\ngoal n m = let C : Type 0 = _ in let v : (z u q : ℕ) → C = h4 n m in zero",
        "goal : ℕ\ngoal = let g : (a w : ℕ) → R a = _ in let A : Type _ = _ in let L : Tt = λ y z. g (const y z) in let M : Tt = λ y z. f y in let d : Dp Tt M = dp in let p : Dp Tt L = d in let n : A = zero in zero",
        "let b : Bool = _ in let c : Bool = _ in let y : sel b (sel c _) = zero in let p : Is b = istrue in let r : Is c = istrue in refl {A = Cell} {a = (n , zero)}",
        "let b : Bool = _ in let y : sel b _ = zero in let p : Is b = istrue in ".repeat(groups)
        "let b : Bool = _ in let y : sel b _ = zero in let p : Is b = istrue in refl {A = Cell} {a = (n , zero)}",
        "{at_20}, {at_40}, {at_80}"
        "{HEAD}abbrev Φ : ℕ → St → Type 0\nΦ n = {goal}\n\n\
        "{short} bytes at 2,000 groups, {long} at 8,000"
        "λ _. ".repeat(depth)
        (
        (
        ("(ℕ → ℕ) → Type 0", "(z : ℕ) (w : K z → ℕ) → C w", "h5"),
        ("Type 0", "(z : ℕ) (w : Fin z) → C", "h1"),
        ("Type 0", "(z : ℕ) (w : z ≡ z) → C", "h3"),
        ("Type 0", "(z : ℕ) (w : ℕ × ℕ) → C", "h2"),
        ("Type 0", "P k", "×", "w → ℕ", "λ _. c"),
        ("Type 0", "P k", "→", "w", "λ x. x"),
        ("Φ w8", "k, k"),
        ("ℕ × ℕ → Type 0", "(z : ℕ) (w : ℕ × ℕ) → C w", "h2"),
        ("ℕ → Type 0", "(u z : ℕ) (w : Fin z) → C u", "h4"),
        ("ℕ → Type 0", "(u z : ℕ) → C (const u z)", "succ2"),
        ("ℕ → Φ w8", "λ y. (k, k)"),
        ("ℕ", "k", "+", "(x : ℕ) → OWN P w", "λ _. p"),
        ("ℕ", "k", "+", "(x : ℕ) → P (w + x)", "λ _. p"),
        ("ℕ", "k", "+", "P w", "p"),
        (goal.status, format!("{:?}", goal.errors))
        (goal.steps.elaboration, goal.steps.kernel)
        )
        )
        )
        ))
        ))
        ))
        ))
        ));
        ));
        ));
        ));
        ),
        ),
        );
        );
        );
        .0
        .0
        .0
        // (a type that binds is read at each depth, so those two go by the square)
        assert!(
        assert!(e16 < 5 * e8 && e32 < 5 * e16, "b = {b}: {e8}, {e16}, {e32}");
        assert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
        assert!(e16 < 5 * e8 && e32 < 5 * e16, "{ty}: {e8}, {e16}, {e32}");
        assert!(e16 < 5 * e8 && e32 < 5 * e16, "{ty}: {e8}, {e16}, {e32}");
        assert!(e16 < 5 * e8 && e32 < 5 * e16, "{ty}: {e8}, {e16}, {e32}");
        assert!(e40 - e10 < 30 * 600, "{ty}: {e10}, {e40}");
        assert!(e8 < 60_000, "b = {b}: {e8}");
        assert!(e8 < 60_000, "{e8}");
        assert!(e8 < 60_000, "{ty}: {e8}");
        assert!(e8 < 60_000, "{ty}: {e8}");
        assert!(e8 < 60_000, "{ty}: {e8}");
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        assert_eq!(goal.status, Status::Admitted, "{:?}", goal.errors);
        at_40 < 3 * at_20 && at_80 < 3 * at_40,
        elaboration + kernel
        format!(
        format!(
        goal = format!("(φop {p} (φif {p} {goal}))", p = place(k));
        goal.memory.elaboration_peak_bytes
        let (elaboration, kernel) = cost(depth);
        let [e10, e20, e40] = [10, 20, 40].map(|n| {
        let [e10, e40] = [10, 40].map(|blanks| steps(text(blanks, ty, value)).0);
        let [e8, e16, e32] = [8, 16, 32].map(|n| steps(text(n)).0);
        let [e8, e16, e32] = steps_ending_in(&format!(
        let [e8, e16, e32] = steps_ending_in(&format!(
        let [e8, e16, e32] = steps_ending_in(&format!(
        let [e8, e16, e32] = steps_ending_in(&format!(
        let blank = format!("let x : {ty} = _ in let e : Eq ({ty}) ({value}) x = same in ");
        let by_cases = "abbrev Sel : ℕ → Type 1\nSel zero = Type 0\nSel (suc b) = Type 0\n\nrecord Cq (b : ℕ) : Type 1 where\n  C : Sel b\n\n";
        let chain = lets(n, "ℕ", "c", "+");
        let checked = check_file(&src, stack);
        let checked = check_file(&text, stack);
        let checked = check_file(&text, stack);
        let goal = (checked.decls.iter())
        let goal = (checked.decls.iter())
        let goal = (checked.decls.iter())
        let lets: String = (1..12)
        let lets: String = (1..200)
        let lets: String = (1..8)
        let most = if of == "ℕ" { 2 } else { 4 };
        let nest: String = (0..depth)
        let next = |i| format!("let w{} : {ty} = w{i} {op} w{i} in ", i + 1);
        let text = at_type_0(chain(n, "keep zero (x _)")).replace("(End n)", "(λ u. (S u).C)");
        let text = at_type_0(chain(n, "keep zero refl ]"));
        let text = text
        let text = text.replace(
        let text = text.replace(
        let w = format!("({}c{})", "f (".repeat(n), ")".repeat(n));
        long < 6 * short,
        steps(format!(
        steps(format!(
        steps(format!(
        steps(format!(
        text.replace(
        text.replace("goal n m =", "goal n m i = [ i = 0 ↦")
        });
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
    // (both tasks' steps: with nothing left out the comparisons are the kernel's alone)
    // (each hypothesis's type is about as long as it is deep, so the sum goes by the square)
    // (tables are weighed from time to time, so a short text shows none)
    // (the chain's type, start and step; the binder's type, and an element of it)
    // A type that becomes a graph when `f` is put in, as `t`'s solution is recorded over its support: 132,417 steps at 16.
    // With no binder above the chain, the type is evaluated as the blank is made.
    [8, 16, 32].map(|n| steps(at_type_0(chain(n, end)).replacen("abbrev Φ ", more, 1)).0)
    ] {
    ] {
    ] {
    ] {
    a_spine_that_unfolds_to_a_variable("", "(id x)");
    a_spine_that_unfolds_to_a_variable("let c : ℕ = _ in let e : c ≡ x = refl in ", "c");
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(!plain.contains('ℓ'), "a level is left");
    assert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
    assert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
    assert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
    assert!(e16 < 5 * e8 && e32 < 5 * e16, "{e8}, {e16}, {e32}");
    assert!(e20 < 2 * e10 && e40 < 2 * e20, "{e10}, {e20}, {e40}");
    assert!(e20 < 2 * e10 && e40 < 2 * e20, "{e10}, {e20}, {e40}");
    assert!(e32 < MENTIONS.pow(12), "{e32}");
    assert!(e8 < 60_000, "{e8}");
    assert!(e8 < 60_000, "{e8}");
    assert!(e8 < 60_000, "{e8}");
    assert!(e8 < 60_000, "{e8}");
    assert!(k16 < 5 * k8 && k32 < 5 * k16, "{k8}, {k16}, {k32}");
    assert!(left_out < 12 * written, "{left_out}, {written}");
    assert!(short < 20_000_000, "{short} bytes");
    assert!(two < one + 1_000, "{two}, {one}");
    assert_eq!(status, Status::Admitted, "{errors}");
    assert_eq!(status, Status::Admitted, "{errors}");
    for (family, ty, h) in [
    for (family, ty, h) in [
    for (of, first, op, ty, q) in [
    for (ty, value) in [
    for b in ["true", "_"] {
    for k in (0..depth).rev() {
    for text in texts {
    for ty in ["(z : ℕ) (w : ℕ) → C w", "(u z : ℕ) → C (idf u)"] {
    format!(
    let (status, errors) = goal_under_binders(
    let (status, errors) = goal_under_binders(
    let (two, one) = (cost("w200"), cost("k"));
    let [(e8, k8), (e16, k16), (e32, k32)] = [8, 16, 32].map(|n| steps(chain(n, "refl")));
    let [at_20, at_40, at_80] = [20, 40, 80].map(|depth| {
    let [e10, e20, e40] = [10, 20, 40].map(closed);
    let [e10, e20, e40] = [10, 20, 40].map(put_in);
    let [e8, e16, e32] = [8, 16, 32].map(|n| steps(at_type_0(chain(n, "refl"))).0);
    let [e8, e16, e32] = steps_ending_in(
    let [e8, e16, e32] = steps_ending_in(
    let [left_out, written] = ["refl", written].map(|end| both(steps(chain(16, end))));
    let [short, long] = [2_000, 8_000].map(peak_of_waiting_constraints);
    let both = |(elaboration, kernel)| elaboration + kernel;
    let closed = |n| {
    let cost = |depth: usize| {
    let cost = |second: &str| {
    let for_a_universe = |n| {
    let head = "\
    let keep = "keep : {A B : Type 0} → A → B → B\nkeep a b = b\n\n";
    let lets = |n: usize, ty: &str, first: &str, op: &str| {
    let more = "\
    let mut goal = "(End n)".to_string();
    let place = |k: usize| format!("({}zero{})", "suc (".repeat(k + 2), ")".repeat(k + 2));
    let plain = plain.replace("A → A → Type ℓ", "A → A → Type 0");
    let plain = src.replace(" {ℓ} : {A : Type ℓ}", " : {A : Type 0}");
    let put_in = |n| {
    let src = "\
    let text = format!(
    let text = format!(
    let text = format!(
    let text = |blanks: usize, ty: &str, value: &str| {
    let texts: [&dyn Fn(usize) -> String; 2] = [&under_a_face, &for_a_universe];
    let under_a_face = |n| {
    let written = "refl {A = Cell} {a = (n , zero)}";
    plain
    steps(src.to_string());
    steps(text);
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
    });
    };
    };
    };
    };
    };
    };
    };
    };
  [] : List A
  dp : Dp T a
  fz : (n : ℕ) → Fin (suc n)
  fz : (n : ℕ) → Fin (suc n)
  good : (n : ℕ) → (p : Fin n) → Good n p
  istrue : Is true
  istrue : Is true
  istrue : Is true
  p : P n
  pr : (a b : ℕ) → Pr a b
  r : (a : ℕ) → R a
  same : Eq A a a
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  true false : Bool
  true false : Bool
  true false : Bool
  two : A → B → Two A B
  zero : {u : Prim.Unit {0}} → ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  ◌∷◌ : A → List A → List A
"
"
",
",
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! `refl` takes a level, as a library's does. With `A : Type 0` ([`at_type_0`]) no level is open when `A` is solved, so the kernel is asked
//! A metavariable's type is read back as a graph.
//! A state is a list of cells, read by `rd` and written by `wr`. A goal is a chain of
//! about the solution.
//! asks for a function from a hypothesis about the new state. In memory each state holds the one before it as one node. Written as a
//! hypotheses.
//! state transformers applied to a literal state. Each level updates the state by a term that mentions it `MENTIONS` times, and then
//! tree, the state at depth n has `MENTIONS`ⁿ copies of the first. A `refl` at the end makes metavariables, whose types are closed over the
/// 250 and 122 MB at 1,000, for 2.2 MB before it.
/// `(z : ℕ) → ?C ≡ ℕ → ℕ`: conversion goes under the binder, and `?C`, which was made outside it, is not applied to `z`. So `z` cannot be
/// `?C w` under `z` and `w`: `w` is laid, above a `z` that is in no frame. And `?C (idf u)` under `u` and `z`: the frame is a call, which
/// `?F`'s candidate names `x`, which stands in `?F`'s spine as `spine_x`: a call, or a solved metavariable, that unfolds to `x`. The
/// `?g (const y z)`: the frame unfolds to `y`, so `z` is in no position. But the type of `?g (const y z)` holds the frame as it stands,
/// `groups` times three `let`s, each group with a constraint that waits and is run again. The elaboration's peak, in bytes.
/// `src` with `◌≡◌` and `refl` at `Type 0` alone.
/// `succ2`, `idf`, `Fin`, `K`, `const` and `h1` to `h5`.
/// `ℕ ≡ sel ?b ?A` waits for `?b`, which the next `let` solves. So `?A` is solved when the constraint is run again, from another place,
/// A blank under a binder whose type holds the last of `n` `let`s, each twice the one before. `f q` stands in an annotation that is kept for the
/// a graph, as a tree: 176,309 steps at depth 8 and 1,555,527 at depth 10. Asked
/// about `Cell` where it stands: 4,085 at 8, 10,546 at 16, 31,210 at 32.
/// and `z` with it. It is admitted. (That no other variable stands for `z` here cannot be seen from outside. The open level of `A` is what
/// and the kernel was asked the closed question: 174,624 steps at depth 8 and 1,553,321 at depth 10. With `b = true` written nothing waits: 2,275 and 3,139.
/// As a tree the hypotheses' types took `MENTIONS` times the steps with each level: 425,779 at depth 8 and 3,812,002 at depth 10, where the kernel's check of the finished proof takes 2,229 and 2,783. Now: 4,083 at 8, 10,544 at 16, 31,208 at 32.
/// Blanks at a type in which two binders side by side name the last of 200 doubling `let`s, and nothing goes under them: the steps are those of one such binder.
/// Blanks at a type that takes a thousand steps to compute, over a state that is shared. It is computed once: what the blank's type shares is bound so that the call is
/// Blanks at a type with a nest of `depth` binders, under each of which stands the last of twelve doubling `let`s. They cost by the depth.
/// constraint that is run again.
/// constraint that was run, and its context goes with it. (1,553,439 steps at depth 10 if it does not.)
/// constraint waits for `?b` and is run again. In the context in which the kernel is then asked, `x` has to be the variable that `p`'s
/// declaration's end, so the kernel types the blank's call by the blank's type: 527,122 steps at 20 for the first text, and the step limit at 30.
/// deep as conversion has come.
/// each question, in a store that frees nothing until the task ends. So the peak grew as the square of the number of groups: 8 MB at
/// has the kernel asked: while one is open, nothing vouches for a candidate's type.)
/// it assumes, binds no such variable.
/// laid in the context for the kernel's question, and the closed question was put: 1,553,354 steps at depth 10. Nothing of the question names `z`, so another variable is bound in its stead. On a first run, and at a
/// not look into (a record type, a path type). Nothing names the second binder, so nothing reaches its type.
/// Run again once `?b` is solved, `ℕ ≡ sel ?c ?A` waits once more, for `?c`. What a run leaves to wait stands at the place of the
/// The chain `depth` levels deep, with `end` for its proof's last term.
/// The elaboration steps and the kernel's of `goal`, which is admitted.
/// The elaboration steps at depths 8, 16 and 32 of the chain at `Type 0` whose proof ends in `end`, which may use `sel`, `Is`, `succ`,
/// The kernel was asked about `λ Δ. Cell` at `Π Δ. Type 0`. It went under Δ's binders, and evaluated each hypothesis's type from its term,
/// the node that the store has for it. (Over a thunk, each blank would compute it.) A level is open, so the kernel is asked about each solution.
/// The place's context is kept with the constraint, which adds nothing to the store. A first cure laid the place's every entry anew for
/// The same under a face, and where the kernel is asked for a universe: 3,117,039 and 4,390,776 steps at depth 10.
/// The status of `goal`, and what its errors say, in a text that declares `ℕ`, `const`, `R`, `f`, `Pr`, `h4`, `Tt` and `Dp` before it.
/// Three binders are in no frame, and the candidate `Pr n m` names two variables of the place beneath them: the context has to be as
/// Two binders that are in no frame, the second at a type that names the first, or at one that the question of what a value names does
/// type names. (A first form laid a context anew, looked for bare variables alone, laid a new one for `x`, and refused both texts.)
/// unfolds to `u` and names no `z`. At each the closed question was put: 1,553,406 and 1,553,421 steps at depth 10.
/// Where the closed question is still put, the kernel evaluates each hypothesis's type, and did so as a tree: 1,552,816 steps at depth 10.
/// Where the place assumes a cofibration variable, the closed question is put, as before the decision: the top theory, which is asked what
/// With nothing left to be filled in, no type is closed over the hypotheses: what the graph is held against.
abbrev app : (P zero → ℕ) → ℕ
abbrev Cell : Type 0
abbrev const : ℕ → ℕ → ℕ
abbrev const : ℕ → ℕ → ℕ
abbrev drop : {A : Type 0} → A → ℕ → ℕ
abbrev End : ℕ → St → Type 0
abbrev h1 : (z : ℕ) → Fin z → ℕ
abbrev h2 : (z : ℕ) → ℕ × ℕ → ℕ
abbrev h3 : (z : ℕ) → z ≡ z → ℕ
abbrev h4 : (u z : ℕ) → Fin z → ℕ
abbrev h5 : (z : ℕ) → (K z → ℕ) → ℕ
abbrev hd : St → Cell
abbrev id : ℕ → ℕ
abbrev id0 : {A : Type 0} → A → A
abbrev idf : ℕ → ℕ
abbrev K : ℕ → Type 0
abbrev later : {A R : Type 0} → (A → R) → A → R
abbrev rd : ℕ → St → Cell
abbrev refl : {{A : Type 0}} {{a : A}} → a ≡ a
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev sel : Bool → Type 0 → Type 0
abbrev sel : Bool → Type 0 → Type 0
abbrev sel : Bool → Type 0 → Type 0
abbrev setV : ℕ → Cell → Cell
abbrev spin : ℕ → ℕ → ℕ
abbrev St : Type 0
abbrev succ : ℕ → ℕ
abbrev succ2 : ℕ → ℕ → ℕ
abbrev T : ℕ → Type 0
abbrev tl : St → St
abbrev Tt : Type 0
abbrev wr : ℕ → Cell → St → St
abbrev Φ ";
abbrev Φ : ℕ → Type 0
abbrev φif : ℕ → (St → Type 0) → St → Type 0
abbrev φop : ℕ → (St → Type 0) → St → Type 0
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
app f = f p
c : ℕ
c = zero
Cell = ℕ × ℕ
const a b = a
const a b = a
const HEAD: &str = "\
const MENTIONS: u64 = 3;
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Dp (T : Type 0) (a : T) : Type 0 where
data Eq (A : Type 0) (a : A) : A → Type 0 where
data Fin : ℕ → Type 0 where
data Fin : ℕ → Type 0 where
data Good : (n : ℕ) → Fin n → Type 0 where
data Is : Bool → Type 0 where
data Is : Bool → Type 0 where
data Is : Bool → Type 0 where
data List (A : Type 0) : Type 0 where
data P (n : ℕ) : Type 0 where
data Pr : ℕ → ℕ → Type 0 where
data R : ℕ → Type 0 where
data Two (A B : Type 0) : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
drop y n = zero
End n u = rd (suc zero) u ≡ (n , zero)
f : (a w : ℕ) → R (const a w)
f a w = r a
fn a_blank_under_a_chain_of_lets_costs_by_their_number() {
fn a_call_in_the_spine_that_unfolds_to_a_variable_is_that_variable() {
fn a_candidate_names_the_place_beneath_binders_that_are_in_no_frame() {
fn a_dear_type_over_a_shared_state_is_computed_once() {
fn a_frame_that_names_a_binder_which_is_in_no_position_is_admitted() {
fn a_metavariable_beneath_hypotheses_that_share_a_state_costs_no_power_of_the_depth() {
fn a_solved_metavariable_in_the_spine_is_the_variable_that_solved_it() {
fn a_spine_that_unfolds_to_a_variable(before_w: &str, spine_x: &str) {
fn at_type_0(src: String) -> String {
fn chain(depth: usize, end: &str) -> String {
fn constraints_that_are_run_again_hold_memory_by_their_number_and_not_its_square() {
fn goal_under_binders(goal: &str) -> (Status, String) {
fn it_costs_a_small_multiple_of_the_same_proof_with_nothing_left_out() {
fn nor_under_a_binder_that_the_metavariable_is_not_applied_to() {
fn nor_under_a_face_or_for_a_universe() {
fn nor_where_it_waits_a_second_time() {
fn nor_where_such_a_binder_lies_beneath_one_that_is_laid_or_beside_a_call() {
fn nor_where_the_closed_question_is_put() {
fn nor_where_the_constraint_is_run_again() {
fn nor_where_the_type_of_a_binder_that_is_in_no_frame_names_another() {
fn peak_of_waiting_constraints(groups: usize) -> u64 {
fn steps(src: String) -> (u64, u64) {
fn steps_ending_in(end: &str) -> [u64; 3] {
fn the_kernels_word_on_a_solution_does_not_multiply_with_each_level() {
fn under_an_assumed_cofibration_variable_the_closed_question_is_put() {
fn what_a_nest_of_binders_shares_costs_by_its_depth() {
fn what_two_binders_share_is_not_evaluated_unread() {
goal : (n m : ℕ) → ℕ
goal : (x : ℕ) → (p : Fin x) → Good x p → ℕ
goal : (φ : 𝔽) → [ φ ] → ℕ
goal : ℕ → ℕ
goal = let F : (y : ℕ) → Fin y → Type 0 = _ in let b : Bool = _ in λ x p g. {before_w}let w : sel b (F {spine_x} p) = g in let q : Is b = istrue in zero
goal k = let L : Type _ = _ in let w1 : ℕ = k in {lets}{}let z : L = k in z
goal n m = {}zero
goal φ = id0 zero
h1 z w = zero
h2 z w = zero
h3 z w = zero
h4 : (n m z u q : ℕ) → Pr n m
h4 n m z u q = pr n m
h4 u z w = u
h5 z w = zero
hd (x ∷ xs) = x
hd [] = (zero , zero)
id x = x
id0 x = x
idf x = x
infix 4 ◌≡◌
infix 4 ◌≡◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixr 5 ◌∷◌
K a = ℕ
later f a = f a
rd (suc n) u = rd n (tl u)
rd zero u = hd u
refl {a = a} = λ i. a
refl {{a = a}} = λ i. a
sel false X = ℕ
sel false X = ℕ
sel false X = ℕ
sel true X = X
sel true X = X
sel true X = X
setV v c = (v , c.1)
spin (suc n) g = spin n g
spin zero g = zero
St = List Cell
suc m + n = suc (m + n)
suc m + n = suc (m + n)
succ n = suc n
succ2 a b = suc b
T (suc n) = ℕ
T zero = ℕ × ℕ
tl (x ∷ xs) = xs
tl [] = []
Tt = (y z w : ℕ) → R y
use antt_elab::session::{Status, check_file};
wr (suc n) c u = hd u ∷ wr n c (tl u)
wr zero c u = c ∷ tl u
zero + n = n
zero + n = n
{goal}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
Φ g = T (spin 1000 g)
φif c R u = (rd c u).0 ≡ zero → R u
φop d Ψ u = Ψ (wr d (setV (rd zero u).0 (rd d u)) u)
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
◌≡◌ {{A = A}} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
