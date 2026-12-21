// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition's last comparison is left to the kernel (spec §4.1, "The last comparison"): where, where not, and what a
//! refusal then reads and costs.

use crate::elab::error::ElabErrorKind;
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};

/// An identity type as a data family, Booleans, unary numbers, and `even big`, which takes some 50,000 steps to compute.
const PRE: &str = "data Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\n\ndata Bool : Type 0 where\n  false true : Bool\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\nabbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\nabbrev even : ℕ → Bool\neven zero = true\neven (suc zero) = false\neven (suc (suc n)) = even n\n\nabbrev big : ℕ\nbig = mul 180 180\n\nabbrev idN : ℕ → ℕ\nidN n = n\n\nabbrev fz : Bool\nfz = false\n\n";

/// What `even big` takes at the least, and what a declaration that does not compute it takes at the most.
const LONG: u64 = 20_000;
const SHORT: u64 = 1_000;

fn run(text: &str) -> Checked {
    let text = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| check_file_with(&text, CheckOptions::on(stack)))
}

fn run_within(text: &str, steps: u64) -> Checked {
    let text = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
        check_file_with(&text, CheckOptions::under(limits))
    })
}

/// With the kernel handed `liar` for `honest`.
fn lied_to_within(text: &str, steps: u64) -> Checked {
    let text = format!("{PRE}{}{text}", super::HONEST_AND_LIAR);
    antt_terms::with_large_stack(move |stack| {
        let _lies = super::TheDoorLies::here();
        check_file_with(
            &text,
            CheckOptions::under(antt_terms::store::Limits::on(stack).with_max_steps(steps)),
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
}

/// `d` was refused by the elaborator's own comparison, in one run: the kernel was not asked.
fn refused_at_once(d: &DeclReport) {
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(
        d.errors[0].kind,
        ElabErrorKind::TypeMismatch,
        "{:?}",
        d.errors
    );
    assert_eq!(d.steps.kernel, 0, "{:?}", d.steps);
}

/// The computation is run by the kernel and not by the elaborator: with no argument, and under arguments that are variables.
#[test]
fn a_proof_by_computation_is_run_once() {
    let c = run(
        "p : Id Bool (even big) true\np = refl\n\nq : (n : ℕ) → Id Bool (even big) true\nq n = refl\n",
    );
    for name in ["p", "q"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(
            d.steps.elaboration < SHORT && d.steps.kernel > LONG,
            "{name}: {:?}",
            d.steps
        );
    }
}

/// One that fails reads as it did when the elaborator made the comparison, and is run twice: by the kernel, and then by the elaboration that
/// makes the words.
#[test]
fn one_that_fails_is_told_in_the_elaborators_words_and_is_run_twice() {
    let c = run("p : Id Bool (even big) false\np = refl\n");
    let d = decl(&c, "p");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(
        d.errors[0].kind,
        ElabErrorKind::TypeMismatch,
        "{:?}",
        d.errors
    );
    let said = d.errors[0].words();
    assert!(
        said.contains("this `refl` lands at index `even big`"),
        "{said}"
    );
    assert!(
        d.steps.elaboration > LONG && d.steps.kernel > LONG,
        "{:?}",
        d.steps
    );
}

/// The times hold every run that the steps hold: the kernel's check before the run that makes the words, and that of a probe's run.
#[test]
fn the_times_add_up_as_the_steps_do() {
    let c = run(
        "p : Id Bool (even big) false\np = refl\n\nq : Id Bool (even big) true\nq = {! refl !}\n\n\
         mutual\n  r : ℕ → Id Bool (even big) true\n  r zero = {! refl !}\n  r (suc n) = s n\n  s : ℕ → Id Bool (even big) true\n  s zero = refl\n  s (suc n) = r n\n",
    );
    for name in ["p", "q", "r"] {
        let d = decl(&c, name);
        assert!(d.steps.kernel > LONG, "{name}: {:?}", d.steps);
        // (no machine takes a step in under a nanosecond)
        assert!(
            d.counters.kernel_micros >= d.steps.kernel / 1_000,
            "{name}: {:?}",
            d.counters
        );
    }
}

/// A block with holes in two members reports what it took once.
#[test]
fn a_block_with_two_holes_reports_its_figures_once() {
    let c = run(
        "mutual\n  r : ℕ → ℕ\n  r zero = ?\n  r (suc n) = s n\n  s : ℕ → ℕ\n  s zero = ?\n  s (suc n) = r n\n",
    );
    assert!(decl(&c, "r").steps.elaboration > 0);
    let s = decl(&c, "s");
    assert_eq!(s.status, Status::HasHoles);
    assert_eq!((s.steps.elaboration, s.counters.elab_micros), (0, 0));
}

/// `same`, a path from a value to itself, with the value implicit.
const SAME: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ : {A : Type 0} → A → A → Type 0\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
                    abbrev same : {A : Type 0} {a : A} → a ≡ a\nsame {a = a} = λ _. a\n\n";

/// A comparison that begins with blanks open is left from where the last of them is solved; not if a type mentions the term.
#[test]
fn what_remains_after_the_last_blank_is_left() {
    let c = run(&format!(
        "{SAME}p : even big ≡ true\np = same\n\nabbrev k : {{n : ℕ}} → even big ≡ true → n ≡ zero → ℕ\nk e f = zero\n\nq : ℕ\nq = k same same\n\n\
         abbrev m : (e : even big ≡ true) → e ≡ e → ℕ\nm e f = zero\n\nr : ℕ\nr = m same same\n"
    ));
    admitted(decl(&c, "p"), false);
    admitted(decl(&c, "q"), false);
    admitted(decl(&c, "r"), true);
}

/// An argument's comparison waits for a blank that the goal or a later argument decides, and is left then; not if a type mentions the argument.
/// A wrong one is told as if nothing were left.
#[test]
fn what_waited_for_a_blank_is_left_when_it_is_woken() {
    let pre = format!(
        "{SAME}data Ok (n : ℕ) : Type 0 where\n  ok : Ok n\n\naxiom k : {{n : ℕ}} → even n ≡ true → Id Bool (even n) true → Ok n\n\
         axiom l : {{n : ℕ}} → even n ≡ true → Ok n → ℕ\naxiom m : {{n : ℕ}} (e : even n ≡ true) → e ≡ e → Ok n\naxiom of_big : Ok big\n\n\
         abbrev F : Bool → Type 0\nF true = Bool\nF false = ℕ → ℕ\n\naxiom w : {{n : ℕ}} → F (even n) × ℕ → Ok n\naxiom u : (n : ℕ) → Ok n → ℕ\n\n"
    );
    let c = run(&format!(
        "{pre}p : Ok big\np = k same refl\n\nq : ℕ → ℕ × ℕ\nq x = (x, l same of_big)\n\nr : Ok big\nr = m same same\n\n\
         s : Ok (suc zero)\ns = w (fz, zero)\n\nt : ℕ\nt = u _ (k same refl)\n\n\
         axiom late : {{n : ℕ}} → even n ≡ true → (ℕ → Ok n) → ℕ\n\nv : (even big ≡ true) × ℕ\nv = (same, late same λ _. of_big)\n"
    ));
    admitted(decl(&c, "p"), false);
    admitted(decl(&c, "q"), false);
    admitted(decl(&c, "r"), true);
    admitted(decl(&c, "v"), false);
    assert_eq!(decl(&c, "s").errors[0].kind, ElabErrorKind::TypeMismatch);
    assert_ne!(decl(&c, "t").status, Status::Admitted);
    let text = |given| format!("{pre}p : Ok (suc big)\np = {given}\n");
    let (left, read) = (
        run(&text("k same refl")),
        run(&text("let e : Ok (suc big) = k same refl in e")),
    );
    assert!(decl(&left, "p").steps.kernel > LONG);
    for no in [&left, &read].map(|c| &decl(c, "p").errors[0]) {
        assert_eq!(no.kind, ElabErrorKind::TypeMismatch);
        assert!(
            no.words().contains("even (suc big)` ≟ `")
                && no.words().contains("true`: does not hold"),
            "{no:?}"
        );
    }
}

/// After a look-ahead whose comparison has held since, a part that still waits does not have the result type compared again.
#[test]
fn a_part_that_waits_costs_no_second_comparison() {
    let steps = |n: &str| {
        let c = run(&format!(
            "data Ok (n : ℕ) : Type 0 where\n\nabbrev F : Bool → Type 0\nF true = Bool\nF false = ℕ → ℕ\n\nabbrev H : Bool → Type 0\nH true = Ok 2\nH false = Ok 1\n\n\
             record Box (A : Type 0) : Type 0 where\n  out : A\n\ndata Tri (A B : Type 0) (b : Bool) : Type 0 where\n\n\
             abbrev box : Box Bool\nbox = record {{ out = true }}\n\naxiom of2 : Ok 2\naxiom bt : Id Bool true true\n\
             axiom s : (j n : ℕ) {{A : Type 0}} {{b : Bool}} → Box (F (even n)) → A → Id Bool b true → Tri A (H b) (even (mul j 60))\n\n\
             p : Tri ℕ (Ok 2) true × ℕ\np = let n : ℕ = _ in (s 60 {n} box 3 bt, let o : Ok n = of2 in zero)\n"
        ));
        assert_eq!(decl(&c, "p").status, Status::Admitted);
        decl(&c, "p").steps.elaboration
    };
    assert!(steps("n") < steps("2") + SHORT);
}

/// A wrong one goes to the kernel, and is then told in the words of the elaborator's own comparison.
#[test]
fn a_wrong_one_is_told_as_if_nothing_were_left() {
    let text = |given| format!("{SAME}p : even big ≡ false\np = {given}\n");
    let (left, read) = (
        run(&text("same")),
        run(&text("let e : even big ≡ false = same in e")),
    );
    assert!(decl(&left, "p").steps.kernel > LONG);
    let (left, read) = (&decl(&left, "p").errors[0], &decl(&read, "p").errors[0]);
    assert_eq!((&left.kind, left.words()), (&read.kind, read.words()));
    assert_eq!(left.kind, ElabErrorKind::TypeMismatch);
}

/// `T`, which turns a Boolean into a type.
const T: &str =
    "data Never : Type 0 where\n\nabbrev T : Bool → Type 0\nT true = Unit {0}\nT false = Never\n\n";

/// `tt`'s level is read off the universe of the type expected, so the check is run once; a wrong one is told as if nothing were left.
#[test]
fn a_level_that_the_universes_give_is_not_computed_for() {
    let c = run(&format!(
        "{T}p : T (even big)\np = tt\n\nabbrev m : (e : T (even big)) → Id (T (even big)) e e → ℕ\nm e f = zero\n\nr : ℕ\nr = m tt refl\n"
    ));
    admitted(decl(&c, "p"), false);
    admitted(decl(&c, "r"), true);
    let c = run(
        "abbrev U {ℓ} : Bool → Type ℓ\nU true = Unit {ℓ}\nU false = Unit {ℓ} × Unit {ℓ}\n\nq {ℓ} : U {ℓ} (even big)\nq = tt\n\n\
         record R : Type 1 where\n  at : Type 0\n\nabbrev pick : Bool → R\npick true = record { at = Unit {0} }\npick false = record { at = ℕ }\n\n\
         f : (pick (even big)).at\nf = tt\n",
    );
    admitted(decl(&c, "q"), false);
    admitted(decl(&c, "f"), false);
    let text = |given| format!("{T}p : T (even (suc big))\np = {given}\n");
    let (left, read) = (
        run(&text("tt")),
        run(&text("let e : T (even (suc big)) = tt in e")),
    );
    assert!(decl(&left, "p").steps.kernel > LONG);
    let said = |c| {
        let words = decl(c, "p").errors[0].words();
        words.split(" (introduced at").next().map(str::to_string)
    };
    assert_eq!(said(&left), said(&read));
}

/// `P` must wait at its first place and is solved at a later one, when the parts are compared one by one: nothing is left there.
#[test]
fn nothing_is_left_after_a_wait() {
    let c = run(
        "abbrev W : Type 0 → Type 0 → Type 0\nW A B = A × B\n\nabbrev both : {P : ℕ → Type 0} (a : ℕ) → W (P a → P a) ((b : ℕ) → P b → P b)\n\
         both a = (λ x. x, λ b x. x)\n\np : (Q : ℕ → Type 0) (a : ℕ) → W (Q a → Q a) ((b : ℕ) → Q b → Q b)\np Q a = both a\n",
    );
    assert_eq!(decl(&c, "p").status, Status::Admitted);
}

/// At the step limit the refusal says first that the kernel's check met it, then where in the text the second run stood; that run stops at an eighth of the limit.
#[test]
fn at_the_step_limit_the_second_run_stops_at_an_eighth() {
    let limit = LONG / 2;
    let c = run_within("p : Id Bool (even big) true\np = refl\n", limit);
    let d = decl(&c, "p");
    assert!(d.errors[0].at_a_limit(), "{:?}", d.errors);
    let said = d.errors[0].words();
    let named = format!("({limit} steps a task");
    assert!(
        said.starts_with("in the kernel's check of it (a second elaboration, cut short, found no fault: it was elaborating the text at ")
            && said.contains(&named)
            && said.contains(" — of that elaboration's "),
        "{said}"
    );
    let told =
        |(_, note): &(_, String)| note.starts_with("the kernel's check of this declaration met");
    assert!(d.notes.iter().any(told), "{:?}", d.notes);
    assert!(d.steps.elaboration < limit / 2, "{:?}", d.steps);
}

/// At a limit that the kernel's check met, the definitions that it had unfolded and that hold a recursion are named; not one that only goes by cases, or passes on.
/// Of a `mutual` block it is the member that was called, and a text's own `below` is no data type's.
#[test]
fn at_a_limit_the_kernel_met_its_recursions_are_named() {
    let text = "abbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\nabbrev up : ℕ → ℕ → ℕ\nup zero k = suc (pred (suc k))\nup (suc n) k = up n (up n k)\n\n\
         p : Id Bool (even (idN big)) true\np = refl\n\nq : Id ℕ (up 20 (idN 1)) (suc (up 20 zero))\nq = refl\n\n\
         abbrev mutual\n  one : ℕ → ℕ\n  one zero = zero\n  one (suc n) = two n\n  two : ℕ → ℕ\n  two zero = zero\n  two (suc n) = two n\n\n\
         r : Id ℕ (two big) zero\nr = refl\n\n\
         abbrev below : ℕ → ℕ\nbelow zero = zero\nbelow (suc n) = below n\n\nabbrev rec_below : ℕ → ℕ\nrec_below n = n\n\n\
         abbrev plain : ℕ → ℕ\nplain n = rec_below n\n\ns : Id ℕ (plain (below big)) zero\ns = refl\n";
    let c = run_within(text, LONG / 2);
    let said = |name| decl(&c, name).errors[0].words();
    let of_p = " — the kernel had unfolded `even`, `mul` and `add`, whose bodies as compiled hold a recursion — ";
    assert!(said("p").contains(of_p), "{}", said("p"));
    let of_q = " — the kernel had unfolded `up`, whose body as compiled holds a recursion — ";
    assert!(said("q").contains(of_q), "{}", said("q"));
    let of_r = " — the kernel had unfolded `two`, `mul` and `add`, whose bodies ";
    assert!(said("r").contains(of_r), "{}", said("r"));
    let of_s = " — the kernel had unfolded `below`, `mul` and `add`, whose bodies ";
    assert!(said("s").contains(of_s), "{}", said("s"));
}

/// A fault after what was left is told, though the limit stops the run that leaves nothing.
#[test]
fn a_fault_after_what_was_left_is_told_under_a_limit() {
    let text = "abbrev takes : Id Bool (even big) true → ℕ → ℕ\ntakes p n = n\n\no : ℕ\no = takes refl (zero zero)\n";
    let c = run_within(text, LONG / 2);
    let said = decl(&c, "o").errors[0].words();
    assert!(
        said.contains("too many arguments for this constructor"),
        "{said}"
    );
}

/// The elaboration meets the limit after it has left a comparison. If that one is right the stop stands, and if it is wrong it is told.
#[test]
fn a_stop_after_a_left_comparison_stands_unless_that_is_wrong() {
    let limit = LONG / 2;
    let c = run_within(
        "abbrev k : Id ℕ zero zero → (p : Id Bool (even big) true) → Id (Id Bool (even big) true) p p → ℕ\nk a p e = zero\n\n\
         r : ℕ\nr = k refl refl refl\n\nw : ℕ\nw = k fz refl refl\n",
        limit,
    );
    let (right, wrong) = (decl(&c, "r"), decl(&c, "w"));
    assert!(
        right.errors[0].words().contains("in its elaboration"),
        "{right:#?}"
    );
    assert!(
        right.steps.elaboration < limit + limit / 2,
        "{:?}",
        right.steps
    );
    assert_eq!(wrong.errors[0].kind, ElabErrorKind::TypeMismatch);
}

/// The kernel refuses in fewer steps than the comparison takes in the elaboration that makes the words. Under a limit between the two, the refusal stands,
/// with the two types of that comparison. The limit's own refusal would say that nothing was found wrong.
#[test]
fn where_a_limit_stops_the_run_that_makes_the_words_the_kernels_refusal_stands() {
    // (the kernel is handed `true` for the computation)
    let c = lied_to_within(
        "t : Id Bool (honest (even big) true) false\nt = refl\n",
        LONG / 2,
    );
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
