// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call of a tactic as a task of its own.

use crate::session::{Blame, CheckOptions, Checked, DeclReport, Status, check_file_with};

const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P (n : ℕ) : Type 0 where\n  ok : P n\n\n\
    data Q (n : ℕ) : Type 0 where\n\nabbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
    abbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\n\
    abbrev big : ℕ\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))\n\n";

fn under(max_steps: u64, text: &str) -> Checked {
    let text = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(max_steps);
        check_file_with(&text, CheckOptions::under(limits))
    })
}

fn the_last(c: &Checked) -> &DeclReport {
    c.decls.last().expect("a declaration")
}

/// A `search` beside it computes `m`, and `h` does not.
#[test]
fn a_call_ends_alike_whatever_stands_beside_it() {
    for (first, beside) in [("Q m", "search"), ("Q big", "h")] {
        for (steps, status) in [(3_000, Status::Rejected), (30_000, Status::Admitted)] {
            let text = format!(
                "t : Q big → let m : ℕ = add big zero in {first} × Q m\nt h = ({beside}, search steps {steps})\n"
            );
            let c = under(50_000_000, &text);
            assert_eq!(the_last(&c).status, status, "{beside}, {steps}");
        }
    }
}

/// Sixteen calls take more than the limit together. The report counts them all the same.
#[test]
fn calls_do_not_spend_their_declarations_limit() {
    let text = format!(
        "t : Q big → {}P zero\nt h = ({}ok)\n",
        "Q (add big zero) × ".repeat(16),
        "search, ".repeat(16)
    );
    let most = the_last(&under(50_000_000, &text)).steps.largest_task;
    let limit = 2 * most.elaboration.max(most.kernel);
    let c = under(limit, &text);
    let d = the_last(&c);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert!(d.steps.elaboration > 2 * limit, "{limit}: {:?}", d.steps);
}

/// Each text is proved after a first refusal. A limit that cuts the way there is told, and the text is not blamed.
#[test]
fn a_try_that_a_limit_cuts_blames_no_text() {
    let path = "abbrev Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";
    let around = "mod _ (M : (ℕ → ℕ) → ℕ) (k : ℕ → ℕ → ℕ) (L : (c : ℕ) → Eq (M (λ x. k x c)) c) (a b : ℕ) where\n  abbrev G : Type 0\n  G = Eq (k (M (λ x. k x a)) (M (λ x. k x b))) (k a (M (λ x. k x b)))\n\n";
    let many = "a b c d e f g h i j k l o p q r s u v w x y z";
    let tuple = "abbrev plus : ℕ → ℕ → ℕ\nplus n zero = n\nplus n (suc m) = suc (plus n m)\n\nat : {B G : Type 0} → (B → G) → B → G\nat f b = f b\n\nt : (two : ℕ → ℕ → ℕ) (a b n u v : ℕ) → Eq a b → Eq u v → Q big → Eq (two (plus a (suc n)) a) (two (plus b (suc n)) b)";
    for (text, from, by) in [
        // (the next call of a list, where the calls stand)
        ("t : (a b c : ℕ) → Eq (add a b) (add c c) → Eq (add b a) c → Eq (add b a) c\nt a b c p q = first_of (rw (let e : Eq (add a b) (add c c) = elim a [ zero ↦ p | suc k ↦ p ] in e), assumption)\n".to_string(), 200, 20),
        // (the reading of a recursive call's blank)
        (format!("t : ({many} m n : ℕ) → Eq (add n (suc m)) (suc (add n m))\nt {many} m zero = λ _. suc m\nt {many} m (suc n) = rw (t {many} _ n)\n"), 2_200, 25),
        // (a reading under binders)
        (format!("{around}  t : G\n  t = rw (L _, b)\n"), 700, 40),
        ("abbrev plus : ℕ → ℕ → ℕ\nplus n zero = n\nplus n (suc m) = suc (plus n m)\n\nt : (a b m : ℕ) → Eq a b → Eq (plus a (suc m)) (plus b (suc m))\nt a b m p = first_of (rw p, assumption)\n".to_string(), 300, 400),
        // (a call that waits for a blank which its list names, while the tuple's next part is read)
        (format!("{tuple} × Q (plus zero big) × Eq u v\nt two a b n u v p e q = at (λ z. rw e (simp (z, p), q, λ _. v)) e\n"), 1_500, 250),
        // (the same, where the kernel has met the limit in the last comparison)
        (format!("{around}  t : (G → Q (add big big)) → Q (dbl big)\n  t f = f (rw (L _, b))\n"), 2_000, 500),
    ] {
        let text = format!("{path}{text}");
        assert_eq!(the_last(&under(50_000_000, &text)).errors, [], "{text}");
        let blames = |steps: &u64| the_last(&under(*steps, &text)).blame() == Blame::User;
        let blamed: Vec<u64> = (0..30).map(|k| from + k * by).filter(blames).collect();
        assert_eq!(blamed, [0; 0], "{text}");
    }
    // (another part's fault is told all the same)
    let wrong = format!(
        "{path}{tuple} × Q zero × Q (plus zero big)\nt two a b n u v p e q = at (λ z. (first_of (simp (z, p), simp p), q, q)) e\n"
    );
    assert_eq!(the_last(&under(6_000, &wrong)).blame(), Blame::User);
}

#[test]
fn what_follows_a_call_that_broke_off_is_read() {
    let text = "t : Q big → Q (add big zero) × Q zero × Q (suc zero)\nt h = (search steps 3000, search, search)\n";
    assert_eq!(the_last(&under(50_000_000, text)).errors.len(), 3);
}

#[test]
fn the_editor_shows_types_beside_a_call_that_broke_off() {
    let text =
        format!("{PRE}t : Q big → Q (add big zero) × P zero\nt h = (search steps 3000, ok)\n");
    let c = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            record_info: true,
            ..CheckOptions::on(stack)
        };
        check_file_with(&text, options)
    });
    let d = the_last(&c);
    let lost = crate::report::NoteKind::NoTypesRecorded;
    assert!(d.errors.len() == 1 && d.noted.iter().all(|note| note.kind != lost));
    assert!((c.info.iter()).any(|it| it.span.start > d.errors[0].span.end));
}

/// What is read only to tell more makes each call once.
#[test]
fn after_a_refusal_each_call_is_made_once() {
    let text = |first: &str| {
        format!(
            "t : Q big → {first} × {}P zero\nt h = (search ok, {}ok)\n",
            "Q (add big zero) × ".repeat(16),
            "search, ".repeat(16)
        )
    };
    let (right, wrong) = (
        under(40_000, &text("P zero")),
        under(40_000, &text("Q zero")),
    );
    let (right, d) = (the_last(&right), the_last(&wrong));
    assert_eq!(right.status, Status::Admitted, "{:?}", right.errors);
    assert_eq!((d.errors.len(), d.errors[0].limit.is_some()), (1, false));
    assert!(
        d.steps.elaboration < right.steps.elaboration * 5 / 4,
        "{:?}",
        d.steps
    );
}

/// The states stand in the type alone, and each names the one before twice: as a tree the last goal has 2⁴⁰ nodes.
#[test]
fn a_context_that_shares_is_handed_over_as_a_graph() {
    let level = |k: u32| {
        let next = k + 1;
        format!("P u{k} × ((x{k} : P u{k}) → let u{next} : ℕ = two u{k} u{k} in ")
    };
    let levels: String = (0..40).map(level).collect();
    let calls: String = (0..40).map(|k| format!("(search ok, λ x{k}. ")).collect();
    let close = ")".repeat(40);
    let text = format!(
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nt : (u0 : ℕ) → {levels}P u40{close}\nt u = {calls}search ok{close}\n"
    );
    let c = under(50_000_000, &text);
    let d = the_last(&c);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert!(
        d.steps.elaboration + d.steps.kernel < 200_000,
        "{:?}",
        d.steps
    );
}

#[test]
fn a_call_may_name_a_where_function() {
    let text = "t : Q big → Q (add (dbl big) zero) → Q (dbl big)\nt h k = search again\n  where\n    again : Q big\n    again = h\n";
    let c = under(50_000_000, text);
    let d = the_last(&c);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
}

/// Two fields of the blank are solved from one reading of a long term.
#[test]
fn a_call_solves_two_fields_of_a_blank_from_one_term() {
    let long = format!("(h (idi {}a{}))", "(suc ".repeat(500), ")".repeat(500));
    let text = format!(
        "data Of (A : Type 0) (a : A) : Type 0 where\n\nabbrev Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        record T3 : Type 0 where\n  a : ℕ\n  b : ℕ\n  c : ℕ\n\nidi : {{A : Type 0}} → A → A\nidi x = x\n\n\
        t : (a b : ℕ) (h : ℕ → T3) → ((A : Type 0) (x : A) → Of A x) → ((p : T3) → Of ℕ p.a → Of T3 p → Eq a b) → Eq (suc a) (suc b)\n\
        t a b h o L = rw (L _ (o ℕ {long}.a) (o T3 {long}))\n"
    );
    let c = under(50_000_000, &text);
    let d = the_last(&c);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
}

const SHARES: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
    dup : {A : Type 0} → A → A × A\ndup x = (x, x)\n\nkeep : {A G : Type 0} → A → G → G\nkeep _ g = g\n\n\
    app : {A G : Type 0} → (A → G) → A → G\napp f a = f a\n\nN : Type 0\nN = ℕ\n\nM : Type 0\nM = ℕ\n\n\
    data R {a b : ℕ} (e : a ≡ b) : Type 0 where\n  mk : R e\n\nr : {a b : ℕ} (e : a ≡ b) → R e\nr e = mk\n\ndata S {A : Type 0} (x : A) : Type 0 where\n  ms : S x\n\ns : {A : Type 0} (x : A) → S x\ns x = ms\n\nt : (n a b : ℕ) → N → M → Q big → a ≡ b → a ≡ b\n";

/// `clauses`, after [`SHARES`], are admitted cheaply. `PAIRS x.` is a nest of `dup`, whose implicit types double, and `⋅` is the dot of a λ.
fn cheap(clauses: &str) {
    let (open, close) = ("dup (".repeat(30), ")".repeat(30));
    let clauses = (clauses.replace("PAIRS", &open).replace('.', &close))
        .replace('⋅', ".")
        .replace("DEAR", "let w : Q (add big zero) = search in");
    let c = under(1_000_000, &format!("{SHARES}{clauses}\n"));
    let d = the_last(&c);
    assert_eq!(d.status, Status::Admitted, "{clauses}{:?}", d.errors);
    assert!(d.steps.elaboration < 400_000, "{clauses}{:?}", d.steps);
    assert!(d.steps.kernel < 100_000, "{clauses}{:?}", d.steps);
}

#[test]
fn a_call_hands_back_what_its_term_shares() {
    let nest = format!(
        "t n a b c d k e = DEAR {}rw e (keep (PAIRS a.) (λ _⋅ b)){}",
        "rw e (keep (let x : a ≡ b = ".repeat(12),
        " in x) (λ _⋅ b))".repeat(12)
    );
    let dups = |n, of: &str| format!("{}{of}{}", "(dup ".repeat(n), ")".repeat(n));
    let under = |q: String, listed: String| {
        format!(
            "t n a b c d k e = DEAR let f = λ (q : {q})⋅ let x : a ≡ b = rw e (keep {listed} (λ _⋅ b)) in x in e"
        )
    };
    let large = format!("P {}a{}", "(add a ".repeat(300), ")".repeat(300));
    for clauses in [
        "t n a b c d k e = DEAR rw e (keep (PAIRS a.) (λ _⋅ b))",
        &nest,
        // (under symbols that a blank's telescope leaves out, in either order)
        "unfolding N M\nt n a b c d k e = DEAR rw e (keep (PAIRS app {A = N} {G = M} (λ x⋅ x) d.) (λ _⋅ b))",
        "unfolding M N\nt n a b c d k e = DEAR rw e (keep (PAIRS app {A = M} {G = N} (λ x⋅ x) c.) (λ _⋅ b))",
        // (beside what the call was handed by name)
        "t n a b c d k e = DEAR rw e (keep (PAIRS h.) (λ _⋅ b))\n  where\n    h : P b\n    h = ok",
        "t n a b c d k e = DEAR let p = PAIRS n. in rw e (keep (PAIRS p.) (λ _⋅ b))",
        // (under a variable whose type holds such a nest, or is large)
        &under(format!("S {}", dups(14, "a")), dups(30, "q")),
        &under(format!("S {}", dups(24, "a")), dups(4, "(s q)")),
        &under(large, dups(30, "q")),
        // (the check of the written clauses takes the term)
        "t zero a b c d k e = DEAR e\nt (suc n) a b c d k e = rw e (keep (PAIRS n.) (λ _⋅ b))",
    ] {
        cheap(clauses);
    }
}

/// Definitions are numbered in the order in which they come in, and threads and the cache change that order.
#[test]
fn what_a_call_hands_back_does_not_turn_on_how_definitions_are_numbered() {
    let (n, m) = ("N : Type 0\nN = ℕ\n\n", "M : Type 0\nM = ℕ\n\n");
    let clause = format!(
        "unfolding N M\nt n a b c d k e = rw e (keep ({}app {{A = N}} {{G = M}} (λ x. x) d{}) (λ _. b))\n",
        "dup (".repeat(12),
        ")".repeat(12)
    );
    let terms = |first: &str, second: &str| {
        let before = SHARES.replace(&format!("{n}{m}"), &format!("{first}{second}"));
        let c = under(1_000_000, &format!("{before}{clause}"));
        assert_eq!(the_last(&c).status, Status::Admitted);
        let printer = antt_text::print::Printer::of(&c.globals, antt_terms::StackBudget::UNLIMITED);
        let ours = (c.globals.defs().iter().flatten()).filter(|def| def.name.contains("t.@"));
        let whole = |def: &antt_terms::globals::Def| {
            [Some(def.ty), def.body.term()].map(|t| t.map(|t| printer.term(&[], t)))
        };
        Vec::from_iter(ours.map(|def| (def.name.clone(), whole(def))))
    };
    assert!(!terms(n, m).is_empty());
    assert_eq!(terms(n, m), terms(m, n));
}

#[test]
fn what_a_call_shares_may_stand_under_a_binder_or_beside_a_recursive_call() {
    for clauses in [
        "t n a b c d k e = DEAR app (λ _⋅ rw e (keep (app (λ y⋅ PAIRS y.) a) (λ _⋅ b))) n",
        "t zero a b c d k e = DEAR e\nt (suc n) a b c d k e = let ih : a ≡ b = t n a b c d k e in rw ih (keep (PAIRS r ih.) (λ _⋅ b))",
    ] {
        cheap(clauses);
    }
}

/// Also under `unfold … in`, and after a call inside a listed term; the terms that the call lists are read all the same.
#[test]
fn first_of_goes_on_after_a_call_that_broke_off() {
    let dear = "search steps 3000";
    for (call, told) in [
        (
            format!("first_of ({dear}, {dear}, {dear}, {dear}, {dear}, search)"),
            "",
        ),
        (
            format!("unfold big in first_of ({dear}, {dear}, {dear}, {dear}, search)"),
            "",
        ),
        (format!("first_of (first_of ({dear}, {dear}), search)"), ""),
        (
            format!("first_of ({dear}, search steps 2000)"),
            "more than 3000 steps",
        ),
        (format!("first_of (search (same ({dear})), search)"), ""),
        (
            "first_of (search (h, same ok) steps 3000, search)".into(),
            "is not a constructor",
        ),
    ] {
        let text = format!(
            "same : Q (add big zero) → Q (add big zero)\nsame q = q\n\nt : Q big → Q (add big zero)\nt h = {call}\n"
        );
        let c = under(50_000_000, &text);
        let said = the_last(&c)
            .errors
            .first()
            .map_or(String::new(), |e| e.words().into());
        assert!(
            said.contains(told) && said.is_empty() == told.is_empty(),
            "{call}: {said}"
        );
    }
}

/// One text may be tried at two goals: in each case of a catch-all, and before and after a blank is solved.
#[test]
fn a_call_that_broke_off_is_made_at_another_goal() {
    let by_cases = "data B : Type 0 where\n  t1 : B\n  t2 : B\n  t3 : B\n
abbrev G : B → Type 0\nG t1 = P zero\nG t2 = P zero\nG t3 = Q (add big zero)\n
t : Q big → (b : B) → G b\nt h t1 = ok\nt h _ = unfold big in first_of (search ok steps 3000, search)\n";
    let a_blank = "abbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = P n\n
axiom W : ℕ → Type 0 → Type 0\naxiom mk : (y : ℕ) → W (add big zero) (T y)\n
t : (y : ℕ) → W big (T y) → W (add big zero) (T y)
t y h = let x : W (add big zero) (T _) = mk y in unfold big in first_of (search steps 3000, search steps 2000)\n";
    for (limit, text) in [
        (50_000_000, by_cases),
        (50_000_000, a_blank),
        (4_500, a_blank),
    ] {
        let c = under(limit, text);
        assert_eq!(the_last(&c).status, Status::Admitted, "{limit}: {text}");
    }
}

/// A call that breaks off has nothing read again.
#[test]
fn calls_that_break_off_cost_their_own_steps_alone() {
    let text = format!(
        "t : Q big → {}P zero\nt h = unfold big in ({}ok)\n",
        "Q (add big zero) × ".repeat(16),
        "first_of (search steps 1, search), ".repeat(16)
    );
    let steps = |text: &str| {
        let c = under(50_000_000, text);
        assert_eq!(the_last(&c).status, Status::Admitted);
        the_last(&c).steps.elaboration
    };
    let (twice, once) = (steps(&text), steps(&text.replace("search steps 1, ", "")));
    assert!(twice < 2 * once, "{twice}, {once}");
}

/// Beside a recursive call, each call of the list is made once, and once more for the words.
#[test]
fn a_call_that_broke_off_is_not_made_again_and_again() {
    let steps = |calls: usize| {
        let text = format!(
            "abbrev E : ℕ → ℕ → Type 0\nE a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n
abbrev huge : ℕ\nhuge = dbl (dbl (dbl (dbl (dbl (dbl big)))))\n
t : (n x y : ℕ) → Q huge → (Q (add huge zero) → E (suc x) y) → P n\nt zero x y k f = ok
t (suc n) x y k f = let r = t n x y k f in let s : E (suc x) y = first_of (cc{}) in ok\n",
            ", search steps 1000".repeat(calls)
        );
        let c = under(50_000_000, &text);
        assert_eq!(the_last(&c).status, Status::Rejected);
        the_last(&c).steps.elaboration
    };
