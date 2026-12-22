


























































































































        "decides whether the goal follows from the hypotheses and the facts of `L` alone, by equality, constructors, cases and linear arithmetic; it looks for no instance of a lemma"
        "finds the expressions `e` for a record of paths `run … e ≡ t`; `L` names the constructor for atoms"
        "makes the calls of its list in turn, until one finds a proof"
        "proves `IsProp T`, `IsSet T` or `Discrete T` from the parts of `T`, the hypotheses and the lemmas of `L`"
        "proves a goal of linear arithmetic, equality, cases of data types and what the lemmas of `L` say of other operations, or gives values at which it fails"
        "proves an order or an equation between natural numbers, or `⊥`, from the hypotheses and the facts of `L` by linear arithmetic, and a record, a pair or a function of such part by part"
        "proves the goal `a ≡ b` from the equations of `L`, each with its arguments written, and the hypotheses that are paths, by congruence closure: in any order, either way round; and any goal, if they make two constructors equal"
        "proves the goal by applying the hypotheses and the lemmas of `L` backward; with no list, by the hypotheses alone"
        "proves the goal by its parts from the terms of `L`, the hypotheses and their fields"
        "rewrites the goal (`rw L t`; `rw L` when what is left holds by reflexivity) or the type of `h` (`rw L at h`) by the equations of `L` in order, each at one instance, left side to right"
        "rewrites the goal (`simp L t`; `simp L` when what is left holds by reflexivity) or the type of `h` (`simp L at h`) by the equations of `L`, all together, until none applies"
        "rewrites the goal `R a b` by the rules of `L` in order, each at one instance, for a relation `R` that need be no path: `L` also lists the congruences that it may go under, and `R`'s transitivity and reflexivity; `t` proves what is left, or the reflexivity does"
        "rewrites the goal by the equations of `L` in order, each at one instance, right side to left (`rw⁻¹ L t`; `rw⁻¹ L` when what is left holds by reflexivity)"
        "the cap of `u`, an element of a composite type `hcom r s A [ φ ↦ z. B ]`: an element of `A`"
        &A_LIST_OR_NOTHING
        &A_LIST_OR_NOTHING
        &A_LIST_OR_NOTHING
        &A_LIST_OR_NOTHING
        &A_LIST_OR_NOTHING
        &A_LIST_OR_NOTHING
        &A_LIST_OR_NOTHING
        &A_LIST_OR_NOTHING[..2]
        &AN_ELEMENT
        &BOUND_OF_GRIND
        &BOUND_OF_GRIND
        &BOUNDS_OF_SEARCH
        &CALLS
        &ON_A_HYPOTHESIS_THE_GOAL_OR_TO_ITS_END
        &ON_A_HYPOTHESIS_THE_GOAL_OR_TO_ITS_END
        &ON_THE_GOAL_OR_TO_ITS_END
        &ON_THE_GOAL_OR_TO_ITS_END
        &STEPS_ALONE
        &STEPS_ALONE
        &STEPS_ALONE
        &STEPS_ALONE
        &STEPS_ALONE
        &STEPS_ALONE
        &STEPS_ALONE
        ("assumption", std::sync::Arc::new(Assumption)),
        ("cap", std::sync::Arc::new(Cap)),
        ("cc", std::sync::Arc::new(Cc)),
        ("first_of", std::sync::Arc::new(FirstOf)),
        ("grind", std::sync::Arc::new(Grind)),
        ("grind_qf", std::sync::Arc::new(GroundFacts)),
        ("grw", std::sync::Arc::new(Grw)),
        ("hlevel", std::sync::Arc::new(Hlevel)),
        ("omega", std::sync::Arc::new(Omega)),
        ("reify", std::sync::Arc::new(Reify)),
        ("rw", std::sync::Arc::new(Rw)),
        ("rw⁻¹", std::sync::Arc::new(RwInv)),
        ("search", std::sync::Arc::new(Search)),
        ("simp", std::sync::Arc::new(Simp)),
        .or_else(|| by.as_a().map(Failure::Cc))
        .or_else(|| by.as_a().map(Failure::Grind))
        .or_else(|| by.as_a().map(Failure::Grw))
        .or_else(|| by.as_a().map(Failure::OfSeveral))
        .or_else(|| by.as_a().map(Failure::Omega))
        .or_else(|| by.as_a().map(Failure::Rw))
        .or_else(|| by.as_a().map(Failure::Simp))
        code(&[], Reads::Applied, false)
        code(&[], Reads::Applied, false)
        code(&[], Reads::Applied, true)
        code(&[], Reads::Applied, true)
        code(&[], Reads::OfTheRest, false)
        code(&[], Reads::OfTheRest, false)
        code(&[], Reads::OfTheRest, false)
        code(&[], Reads::OfTheRest, false)
        code(&[], Reads::OfTheRest, false)
        code(&[], Reads::OfTheRest, false)
        code(ON_A_HYPOTHESIS, Reads::Applied, true)
        code(ON_A_HYPOTHESIS, Reads::OfTheRest, false)
        default: ours::OF_SEARCH[0],
        default: ours::OF_SEARCH[1],
        default: ours::OF_SEARCH[2],
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        false
        leaves_unread: false,
        matches,
        mode: Mode::Check,
        mode: Mode::Check,
        mode: Mode::Check,
        mode: Mode::Check,
        mode: Mode::Synth,
        ours::assumption(tc, given)
        ours::cc(tc, given)
        ours::grind(tc.hands_the_call_on(), given, false)
        ours::grind(tc.hands_the_call_on(), given, true)
        ours::grw(tc, given)
        ours::hlevel(tc, given)
        ours::omega(tc, given)
        ours::reify(tc, given)
        ours::rw(tc, given, false)
        ours::rw(tc, given, true)
        ours::search(tc, given)
        ours::simp(tc, given)
        places: &[],
        places: &[antt_elab::tactic::ONLY, Place::List],
        places: &[antt_elab::tactic::ONLY],
        places: &[Place::List, Place::Word("at"), Place::Term],
        places: &[Place::List],
        reads,
        says: "how many lemmas deep a branch of the search may go",
        says: "how many lemmas may fit before the search stops",
        says: "how many levels of a record's or a pair's parts are searched for by themselves",
        shown: "",
        shown: "L at h",
        shown: "L",
        shown: "only L",
        shown: "only",
        Some(ARITH)
        Some(ARITH)
        Some(ARITH)
        Some(Runs::Cap)
        Some(Runs::FirstOf)
        subjects,
        true
        true
        true
        true
        true
        true
        true
        true
        true
        true
        true
        true
        word: "depth",
        word: "fits",
        word: "parts",
    (BOUNDS_OF_SEARCH.iter().chain(&BOUND_OF_GRIND)).any(|o| o.word == word)
    ..STEPS
    /// found by the code of `cc.rs`
    /// found by the code of `elab/forms/mod.rs`, which several tactics share
    /// found by the code of `grind/`
    /// found by the code of `grw.rs`
    /// found by the code of `omega.rs`
    /// found by the code of `rw.rs`, which is `rw`'s and `rw⁻¹`'s
    /// found by the code of `simp.rs`, which is `simp`'s and `search`'s
    /// of any tactic's call: what antt itself finds while a tactic runs
    [
    ]
    A_LIST_OR_NOTHING[0],
    Box::new(Import::of(module, set))
    Cc(&'a cc::Finding),
    default: ours::OF_GRIND[0],
    fn always_ends(&self) -> bool {
    fn always_ends(&self) -> bool {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
    fn asks_for_its_goal(&self) -> bool {
    fn asks_for_its_goal(&self) -> bool {
    fn asks_for_its_goal(&self) -> bool {
    fn chooses_nothing(&self) -> bool {
    fn its_own_set(&self) -> Option<&'static str> {
    fn its_own_set(&self) -> Option<&'static str> {
    fn its_own_set(&self) -> Option<&'static str> {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn options(&self) -> &'static [Opt] {
    fn passes_over_what_is_open(&self) -> bool {
    fn passes_over_what_is_open(&self) -> bool {
    fn passes_over_what_is_open(&self) -> bool {
    fn passes_over_what_is_open(&self) -> bool {
    fn passes_over_what_is_open(&self) -> bool {
    fn passes_over_what_is_open(&self) -> bool {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn sees_all(&self) -> bool {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn takes_constructors(&self) -> bool {
    fn takes_constructors(&self) -> bool {
    fn takes_constructors(&self) -> bool {
    fn takes_constructors(&self) -> bool {
    fn takes_constructors(&self) -> bool {
    fn takes_constructors(&self) -> bool {
    fn takes_constructors(&self) -> bool {
    fn takes_constructors(&self) -> bool {
    Grind(&'a grind::told::Finding),
    Grw(&'a grw::Finding),
    let (module, set) = ARITH.rsplit_once('.').expect("a whole name");
    mode: Mode::Check,
    mode: Mode::Check,
    mode: Mode::Synth,
    None.or_else(|| by.as_a().map(Failure::OfAnyCall))
    OfAnyCall(&'a antt_elab::matter::any_tactic::Finding),
    OfSeveral(&'a Finding),
    Omega(&'a omega::Finding),
    ON_THE_GOAL[0],
    Opt {
    Opt {
    Opt {
    places: &[Place::List, Place::Term],
    places: &[Place::List],
    places: &[Place::Term],
    Rw(&'a rw::Finding),
    Shape {
    Shape {
    Shape {
    Shape {
    Shape {
    shown: "(c₁, …, cₙ)",
    shown: "L t",
    shown: "u",
    Simp(&'a simp::Finding),
    Some(Runs::Code {
    STEPS,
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
    },
    },
    },
    },
    },
    },
    },
    },
#[non_exhaustive]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt's own tactics (spec §4.13): `rw`, `rw⁻¹`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of` and `cap`, which `Prim` exports ([`prim`]):
//! their shapes, options and words. What they do is `antt_tactics::ours`. They are rows like a plug-in's, and name only what is public: `tests/our_tactics_from_outside.rs` compiles these files as another crate.
/// `by` as one of antt's own enums, whichever it is of. `None`: what a plug-in's tactic found.
/// `grind`'s bound
/// `L at h`, which states its own type; `L t` and `L` alone, which are checked against the goal
/// `L t`
/// `L t`, and `L` alone
/// `L` or nothing, with or without `only` before it
/// `search`'s bounds
/// `u`, which states its own type
/// a list of calls
/// A tactic that has every text read: what it does not ask for goes to the kernel.
/// antt's tactics share code, so the file need not be that of the tactic which was called ([`antt_elab::matter::ByATactic::tactic`]).
/// In `L at h`, `h` states its type.
/// The `use` line that brings [`ARITH`].
/// The bound of a tactic that has no other.
/// The set that lists the kit.
/// The tactics that `Prim` exports, each under its name there.
/// What the code of one of antt's own tactics found, by the file that found it: a view over [`antt_elab::matter::ByATactic::as_a`], which a plug-in's author can write for its own enums just so.
/// Whether `word` is an option of one of the prelude's tactics.
];
];
];
const ARITH: &str = "Prim.Native.Nat.Arith.arith";
const ON_A_HYPOTHESIS: &[&[bool]] = &[&[true]];
fn code(subjects: &'static [&'static [bool]], reads: Reads, matches: bool) -> Option<Runs> {
impl Tactic for Assumption {
impl Tactic for Cap {
impl Tactic for Cc {
impl Tactic for FirstOf {
impl Tactic for Grind {
impl Tactic for GroundFacts {
impl Tactic for Grw {
impl Tactic for Hlevel {
impl Tactic for Omega {
impl Tactic for Reify {
impl Tactic for Rw {
impl Tactic for RwInv {
impl Tactic for Search {
impl Tactic for Simp {
mod several;
pub enum Failure<'a> {
pub fn failure(by: &antt_elab::matter::ByATactic) -> Option<Failure<'_>> {
pub mod cc;
pub mod fields;
pub mod grind;
pub mod grw;
pub mod omega;
pub mod rw;
pub mod simp;
pub use several::{Finding, GoesBy, Rewritten, StuckForm, TypeOrValue};
pub(crate) fn is_an_options_word(word: &str) -> bool {
pub(crate) fn prim() -> [(&'static str, std::sync::Arc<dyn Tactic>); 14] {
pub(crate) fn the_kits_line() -> Box<Import> {
static A_LIST_OR_NOTHING: [Shape; 4] = [
static AN_ELEMENT: [Shape; 1] = [Shape {
static BOUND_OF_GRIND: [Opt; 1] = [Opt {
static BOUNDS_OF_SEARCH: [Opt; 4] = [
static CALLS: [Shape; 1] = [Shape {
static ON_A_HYPOTHESIS_THE_GOAL_OR_TO_ITS_END: [Shape; 3] = [
static ON_THE_GOAL: [Shape; 1] = [Shape {
static ON_THE_GOAL_OR_TO_ITS_END: [Shape; 2] = [ON_THE_GOAL[0], A_LIST_OR_NOTHING[0]];
static STEPS_ALONE: [Opt; 1] = [STEPS];
struct Assumption;
struct Cap;
struct Cc;
struct FirstOf;
struct Grind;
struct GroundFacts;
struct Grw;
struct Hlevel;
struct Omega;
struct Reify;
struct Rw;
struct RwInv;
struct Search;
struct Simp;
use antt_elab::matter::clauses::{KernelsRefusal, OnlyLines, Undetermined};
use antt_elab::matter::reason::Reason;
use antt_elab::matter::{HeldMessage, NamedItem, NotYet, Quoted, ShownTerm, Worded, Wording};
use antt_elab::message::Import;
use antt_elab::tactic::on_values::{Given, Made, Res, Tc, ours};
use antt_elab::tactic::{Mode, Opt, Place, Reads, Runs, STEPS, Shape, Tactic};
use fields::{NotLookedInto, Shut};
use rw::LeftOpen;
use simp::BoundMet;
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
}];
}];
}];
}];
