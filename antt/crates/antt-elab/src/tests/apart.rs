// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A comparison stops where it must wait, and is taken apart (spec §5.3). The verdicts are held by fixtures
//! (`NoSolutionIsGivenPastAPlaceThatWaits` and its kin); here, what it costs, and one verdict that needs a part to wait twice.

use crate::session::{Status, check_file};

/// `d` blanks under one index, `T (and c1 (and c2 (… cd)))`, and `d` terms whose type check waits for that index. The blanks are then
/// decided in the order 1 … d. Each decision unsticks the index by one step and sticks it on the next blank, so all `d` comparisons
/// are run again, compute one step and wait again.
fn storm(d: usize) -> String {
    let each = |f: &dyn Fn(usize) -> String| (1..=d).map(f).collect::<String>();
    let index = (1..d)
        .rev()
        .fold(format!("c{d}"), |rest, k| format!("and c{k} ({rest})"));
    format!(
        "data B : Type 0 where\n  tt ff : B\n\ndata N : Type 0 where\n  ze : N\n  su : N → N\n\n\
         data W : B → Type 0 where\n  wtt : W tt\n  wff : W ff\n\n\
         abbrev T : B → Type 0\nT tt = N → N\nT ff = N\n\nabbrev and : B → B → B\nand tt x = x\nand ff x = ff\n\n\
         abbrev test : (k : (b : B) → T b) → N\ntest k =\n{}    let i : B = {index} in\n{}{}    f1 ze\n",
        each(&|k| format!("    let c{k} : B = _ in\n")),
        each(&|k| format!("    let f{k} : N → N = k i in\n")),
        each(&|k| format!("    let w{k} : W c{k} = wtt in\n")),
    )
}

/// The elaboration steps of `test` in [`storm`], which is admitted.
fn steps_of_a_storm(d: usize) -> u64 {
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&storm(d), antt_terms::StackBudget::UNLIMITED);
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        assert_eq!(test.status, Status::Admitted, "{d}: {:?}", test.errors);
        test.steps.elaboration
    })
}

/// Four times the blanks and the waits are sixteen times the re-runs, and about that in steps. A pair that has no parts is posted as far
/// as it was unfolded. Were it posted as the caller wrote it, each re-run would compute the index from its
/// beginning, which is another factor of four.
#[test]
fn a_pair_that_waits_again_is_not_run_from_its_beginning() {
    let (small, large) = (steps_of_a_storm(32), steps_of_a_storm(128));
    assert!(
        large < small * 24,
        "32 blanks and waits took {small} elaboration steps, 128 took {large}: more than 24 times"
    );
}

/// `pz : Pair ℕ ℕ` is wanted at `Pair ℕ (F (plus ?k ?j))`. The comparison of the two types is taken apart: the first place holds, and
/// `ℕ ≟ F (plus ?k ?j)` is posted by itself. `e1` decides `k`, and that part is run again and waits again, for `j`. The argument `j` is the term that `e2` sets the blank `j` to.
fn a_part_waits_twice(j: &str) -> String {
    format!(
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         pub data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
         abbrev pub F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc n) = ℕ\n\n\
         abbrev pub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
         abbrev pub «use» : (n : ℕ) → F n → ℕ\n«use» zero g = g zero\n«use» (suc n) y = y\n\n\
         pub data Pair (A B : Type 0) : Type 0 where\n  mkp : A → B → Pair A B\n\n\
         abbrev pub sndp : {{A B : Type 0}} → Pair A B → B\nsndp (mkp a b) = b\n\n\
         abbrev pub pz : Pair ℕ ℕ\npz = mkp zero zero\n\n\
         abbrev pub test : ℕ\ntest = let k : ℕ = _ in let j : ℕ = _ in let t : Pair ℕ (F (plus k j)) = pz in \
         let r : ℕ = «use» (plus k j) (sndp t) in let e1 : Eq ℕ k zero = rfl in let e2 : Eq ℕ j ({j}) = rfl in \
         let e3 : Eq ℕ r zero = rfl in r\n"
    )
}

/// The run of check whose comparison was taken apart waits for every part, and for a part that waits again: `t` is stood for until the
/// whole has held. With `j` decided as `zero` the type is `Pair ℕ (ℕ → ℕ)`, and the part fails. Were `t` let through before that, `r` would be
/// `sndp pz zero`, a number applied, and the evaluator would break.
#[test]
fn a_term_is_stood_for_until_every_part_of_its_comparison_has_held() {
    antt_terms::with_large_stack(|_| {
        let c = check_file(
            &a_part_waits_twice("zero"),
            antt_terms::StackBudget::UNLIMITED,
        );
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        assert_eq!(test.status, Status::Rejected, "{:?}", test.errors);
        let told = format!("{:?} {:?}", test.errors, test.notes);
        assert!(
            told.contains("TypeMismatch") && !told.contains("internal"),
            "{told}"
        );
        let c = check_file(
            &a_part_waits_twice("suc zero"),
            antt_terms::StackBudget::UNLIMITED,
        );
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
    });
}

/// What a chain is made of ([`chain`]).
struct Chain {
    links: usize,
    /// `→` or `×`
    former: &'static str,
    /// the annotation's domains take some 2 to this power steps each to compute
    dear: usize,
    /// the chain ends in a closed type, written out, of some 2 to this power nodes
    tail: usize,
    first_to_last: bool,
}

/// A λ's annotation, a chain of Πs or of Σs, meets the domain that `pick` gives it. Each domain in `pick`'s waits for a blank of its own, and
/// each codomain mentions its variable, through the chain of `K`s. The blanks are then decided first to last, or last to first.
fn chain(c: &Chain) -> String {
    let (n, former) = (c.links, c.former);
    let each = |f: &dyn Fn(usize) -> String| (1..=n).map(f).collect::<String>();
    let tail = (0..c.tail).fold("ℕ".to_string(), |t, _| format!("P ({t}) ({t})"));
    let end = format!("{}{tail}{}", each(&|k| format!("K x{k} (")), ")".repeat(n));
    let dear = format!("{}zero{}", "suc (".repeat(c.dear), ")".repeat(c.dear));
    let decided = |k: usize| format!("let e{k} : Eq ℕ k{k} zero = rfl in ");
    let decisions: String = if c.first_to_last {
        (1..=n).map(decided).collect()
    } else {
        (1..=n).rev().map(decided).collect()
    };
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
         abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev L : ℕ → Type 0\nL zero = ℕ\nL (suc n) = ℕ\n\nabbrev K : {{A : Type 0}} → A → Type 0 → Type 0\nK a B = B\n\n\
         abbrev P : Type 0 → Type 0 → Type 0\nP A B = A\n\n\
         abbrev p2 : ℕ → ℕ\np2 zero = suc zero\np2 (suc n) = dbl (p2 n)\n\n\
         abbrev slowN : ℕ → ℕ → ℕ\nslowN zero a = a\nslowN (suc n) a = slowN n a\n\n\
         abbrev pick : {}(({}{end}) → ℕ) → ℕ\npick {}f = zero\n\n\
         abbrev test : ℕ\ntest = {}let r : ℕ = pick {}(λ (f : {}{end}). zero) in {decisions}r\n",
        each(&|k| format!("(a{k} : ℕ) → ")),
        each(&|k| format!("(x{k} : L a{k}) {former} ")),
        each(&|k| format!("a{k} ")),
        each(&|k| format!("let k{k} : ℕ = _ in ")),
        each(&|k| format!("(dbl k{k}) ")),
        each(&|k| format!("(x{k} : L (slowN (p2 ({dear})) zero)) {former} ")),
    )
}

/// The elaboration steps of `test` in [`chain`], which is admitted.
fn steps_of_a_chain(c: Chain) -> u64 {
    antt_terms::with_large_stack(move |_| {
        let checked = check_file(&chain(&c), antt_terms::StackBudget::UNLIMITED);
        let test = (checked.decls.iter())
            .find(|x| x.name == "test")
            .expect("test");
        assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
        test.steps.elaboration
    })
}

/// Decided last to first, nothing moves until the last decision, and the comparison is run again once. Decided first to last, each decision
/// lets one domain hold, and what was left of that layer, the codomains, is run from there: some two and a half
/// times the steps of the other order. Were it run from the top of the comparison at each decision, every domain that had held would
/// be computed again under a fresh variable: at 40 that took over seven times the steps of the other order.
#[test]
fn what_a_layer_left_is_run_from_that_layer() {
    let steps = |first_to_last| {
        steps_of_a_chain(Chain {
            links: 40,
            former: "→",
            dear: 9,
            tail: 0,
            first_to_last,
        })
    };
    let (forward, backward) = (steps(true), steps(false));
    assert!(
        forward < backward * 4,
        "decided first to last: {forward} elaboration steps; last to first: {backward}: more than 4 times"
    );
}

/// A chain of Σs costs more than one of Πs: each field type is computed some eleven times. But four times the chain is about five
/// times the steps, not sixteen.
#[test]
fn a_chain_of_sigmas_costs_about_its_length() {
    let steps = |links| {
        steps_of_a_chain(Chain {
            links,
            former: "×",
            dear: 9,
            tail: 0,
            first_to_last: true,
        })
    };
    let (small, large) = (steps(10), steps(40));
    assert!(
        large < small * 8,
        "a chain of 10 took {small} elaboration steps, one of 40 took {large}: more than 8 times"
    );
}

/// Whether the rest of a layer mentions a place is read off the text as it is written where that settles it, and
/// no further than the first mention. Here each `K xᵢ` shows its variable outright, before the tail of 2¹² nodes. Were the
/// solutions put in place first, each layer would walk that tail: that took 4.6 times the steps of the last-to-first order.
#[test]
fn to_ask_whether_the_rest_mentions_a_place_does_not_walk_the_rest() {
    let steps = |first_to_last| {
        steps_of_a_chain(Chain {
            links: 60,
            former: "→",
            dear: 0,
            tail: 12,
            first_to_last,
        })
    };
    let (forward, backward) = (steps(true), steps(false));
    assert!(
        forward < backward * 2,
        "decided first to last: {forward} elaboration steps; last to first: {backward}: more than twice"
    );
}

/// A chain of `n` Πs in which every domain holds at once and each codomain stands under `wrapper`: `K`, a definition that throws its first
/// argument away, or `KD`, a data type. The one wait, `2 ≟ dbl ?k`, is at the chain's end.
fn wrapped_chain(n: usize, wrapper: &str) -> String {
    let chain = |end: &str| {
        (1..=n).rev().fold(end.to_string(), |t, k| {
            format!("(x{k} : L zero) → {wrapper} x{k} ({t})")
        })
    };
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
         abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev L : ℕ → Type 0\nL zero = ℕ\nL (suc n) = ℕ\n\n\
         data E3 : ℕ → ℕ → Type 0 where\n  mk3 : (a b : ℕ) → E3 a b\n\n\
         abbrev K : {{A : Type 0}} → A → Type 0 → Type 0\nK a B = B\n\n\
         data KD {{A : Type 0}} (a : A) (B : Type 0) : Type 0 where\n  mkKD : B → KD a B\n\n\
         abbrev pick : (m : ℕ) → (b : ℕ) → (({}) → ℕ) → ℕ\npick m b f = zero\n\n\
         abbrev test : ℕ\ntest = let k : ℕ = _ in let b : ℕ = _ in let r : ℕ = pick (dbl k) b (λ (f : {}). zero) in \
         let e : Eq ℕ k (suc zero) = rfl in zero\n",
        chain("E3 m b"),
        chain("E3 (suc (suc zero)) (suc zero)"),
    )
}

/// A part in which conversion is known to stop is taken apart without conversion being run on it first, through a folded call too.
/// Were conversion run on each codomain under `K`, each run would walk the rest of the chain down to the
/// one wait: at 100 links that took seventeen times the steps of the chain under a data type.
#[test]
fn a_chain_of_folded_calls_is_not_walked_once_for_each_link() {
    let steps = |wrapper: &'static str| {
        antt_terms::with_large_stack(move |_| {
            let c = check_file(
                &wrapped_chain(100, wrapper),
                antt_terms::StackBudget::UNLIMITED,
            );
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
            test.steps.elaboration
        })
    };
    let (folded, data) = (steps("K"), steps("KD"));
    assert!(
        folded < data * 3,
        "under a definition: {folded} elaboration steps; under a data type: {data}: more than 3 times"
    );
}

/// The domains `E3 2 1` and `E3 (dbl ?k) ?k` hold once the second place has decided `k`. The codomains are one folded call, written twice, whose
/// argument takes some 2¹² steps to compute. `first` is what is written for `dbl k`.
fn a_dear_codomain(first: &str) -> String {
    let dear = format!("{}zero{}", "suc (".repeat(12), ")".repeat(12));
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev p2 : ℕ → ℕ\np2 zero = suc zero\np2 (suc n) = dbl (p2 n)\n\n\
         abbrev slowN : ℕ → ℕ → ℕ\nslowN zero a = a\nslowN (suc n) a = slowN n a\n\n\
         abbrev L : ℕ → Type 0\nL zero = ℕ\nL (suc n) = ℕ\n\n\
         data E3 : ℕ → ℕ → Type 0 where\n  mk3 : (a b : ℕ) → E3 a b\n\n\
         abbrev pick : (m : ℕ) → (n : ℕ) → (((e : E3 m n) → L (slowN (p2 ({dear})) zero)) → ℕ) → ℕ\npick m n f = zero\n\n\
         abbrev test : ℕ\ntest = let k : ℕ = _ in let r : ℕ = pick ({first}) k \
         (λ (f : (e : E3 (suc (suc zero)) (suc zero)) → L (slowN (p2 ({dear})) zero)). zero) in zero\n"
    )
}

/// Conversion stopped in the domains and never came to the codomains, so these are not marked as a pair in which it stops.
/// They go to conversion, which finds the two spines equal and unfolds nothing. Were they marked because the
/// domains hold by now, both calls would be unfolded to their head forms. The other text has no wait at all.
#[test]
fn a_place_that_conversion_never_came_to_is_not_unfolded() {
    let steps = |first: &'static str| {
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&a_dear_codomain(first), antt_terms::StackBudget::UNLIMITED);
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
            test.steps.elaboration
        })
    };
    let (waits, plain) = (steps("dbl k"), steps("suc (suc zero)"));
    assert!(
        waits < plain + 2_000,
        "with a wait in the domains: {waits} elaboration steps; without: {plain}: over 2,000 more"
    );
}

/// The definitions that the two texts below share.
const PLAIN: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
     pub data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
     abbrev pub dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
     pub data E3 : ℕ → ℕ → Type 0 where\n  mk3 : (a b : ℕ) → E3 a b\n\n";

/// The elaboration steps of `test` in `text`, which is admitted.
fn steps_of(text: String) -> u64 {
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        assert_eq!(test.status, Status::Admitted, "{:?}", test.errors);
        test.steps.elaboration
    })
}

/// `n` blanks, a call of `pick` at `dbl` of each, with a λ whose annotation is `wanted`, and then a line that decides each blank, first to last:
/// as `suc zero`, whose double is the 2 of the annotations below, but for the blank at `wrong` (if there is one), as `zero`.
fn blanks_then_decisions(n: usize, wanted: &str, wrong: usize) -> String {
