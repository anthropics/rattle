



















                    $($field: Default::default(),)*
                    began_at: antt_values::limit::stack_address(),
                    call,
                    ceiling: tc.ceiling(),
                    cx: call.cx,
                    ground: call.ground,
                    how,
                    kit: call.kit.clone(),
                    round: (0, u64::MAX, 0),
                    tc,
                    until: tc.steps() + how.steps,
                Search {
                }
            ($($field:ident)*) => {
            met held ends allowed tries stages changes spent_late lost_whole used broken ran_on hurries toiled spellings chain checked_early
            of_propositions of_numbers of_products of_lemmas of_instances of_matching of_sought
            of_splits lessons distances way cuts equal computed lines sought facts premises
            propositions witnesses numbers products lemmas instances splits
            uses first_no terms statements proofs of_lines whole of_premises of_witnesses
            };
        let goal = self.stated(self.call.goal);
        let proof = self.prove(goal)?;
        macro_rules! with_the_default_for {
        matches!(self, Stop::Open(Some(it)) if it.0.goal_fails)
        Ok((proof, self.written(proof)?))
        self.cx = self.call.cx;
        self.hurries = self.where_nothing_waits();
        self.know_the_text()?;
        self.terms.brought.by_the_text = true;
        with_the_default_for! {
        }
        }
    // What a case changes.
    // What lasts for the search.
    /// `tries` inside the innermost try of a late stage, and the steps that each stage has taken in vain
    /// `until` outside all tries, and by how much tries were let run longer
    /// `where_nothing_waits`
    /// A case is left open. There is no refusal where none would be told, as in a try.
    /// a proof in the given context, which `search` may use unchecked
    /// a proof of an equation whose parts are being proved, by the place at which that began
    /// a single computation ran far past the steps, and was broken off
    /// A term of the goal, not yet checked.
    /// a try was broken off inside one computation, which ends the search
    /// a value was tried after work on an earlier one had been broken off, of which a note tells
    /// bookkeeping that is not yet paid for, in looks
    /// how many tries stand around the work in hand
    /// how often the classes of terms that are alike may have changed
    /// in a probe, the instances that were concluded
    /// it had closed when `gets_on` last asked
    /// it is a call of `grind_qf`
    /// no search was made: the goal is data such as ℕ or a list and no statement, or members of `arith` are missing
    /// the address of the stack when the search began
    /// the answer of `takes_any_term`, once it is asked
    /// the bytes of its tables of which the machine has been told
    /// the count of steps at which the call ends, and at which the work in hand ends
    /// the counts of steps at which the order of splits in hand began, and past which no split is made in it (`begun_anew`); how much
    /// the refusal for a case that was closed by more means, which stands if the search fails after all
    /// the refusal, for `search` to quote; `goal_fails` marks a false goal, and `Class::BoundMet` a search that ended at a limit
    /// the same of `is_plain`
    /// the steps of one search, which a refusal at that count names
    /// the steps of the turns at a whole equation that failed
    /// the steps that checks of values ahead of the late means have taken; `MAX` once they are given up
    /// the value by which a refusal shows a term
    /// Values have been checked at which the goal fails, so nothing more is tried.
    allowed: u64,
    any_term: std::cell::OnceCell<bool>,
    at: (Cx, Val),
    began_at: usize,
    bounds: Bounds,
    broken: told::Broken,
    call: &'c Call,
    ceiling: u64,
    chain: facts::Chain,
    changes: u64,
    checked_early: u64,
    chose_past_a_cut: std::cell::Cell<bool>,
    computed: compute::Computed,
    Count(told::Count),
    courses::for_a_search(tc, at, given, switches, bounds)
    cuts: told::Cuts,
    cx: Cx,
    cx: Cx,
    distances: near::Distances,
    done.unwrap_or_else(|it| std::panic::resume_unwind(it))
    ends: u64,
    equal: equal::Equal,
    facts: facts::Facts,
    first_no: Option<Box<No>>,
    fn is_final(&self) -> bool {
    fn new(tc: &'c mut Tc<'a, 'h>, call: &'c Call, how: How) -> Self {
    fn run(&mut self) -> Try<(proof::P, Tm)> {
    for_search: bool,
    given: (&[Piece], &[ForASearch]),
    goal: Val,
    ground: bool,
    ground: bool,
    held: usize,
    how: How,
    hurries: [bool; 3],
    instances: instances::Instances,
    kit: Kit,
    kit: Kit,
    lemmas: keys::InUse,
    lessons: learn::Lessons,
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
    let outer = std::mem::replace(&mut tc.m.comparisons_nest, true);
    let work = || courses::of_the_text(tc, given, ground);
    lines: lines::Lines,
    list: Vec<list::Listed>,
    lost_whole: u64,
    met: Met,
    NotRead,
    numbers: numbers::Numbers,
    of_instances: instances::Kept,
    of_lemmas: keys::Kept,
    of_lines: lines::Kept,
    of_matching: matching::Kept,
    of_numbers: numbers::Kept,
    of_premises: premises::Kept,
    of_products: products::Kept,
    of_propositions: propositions::Kept,
    of_sought: sought::Kept,
    of_splits: splits::Kept,
    of_witnesses: witness::Kept,
    Open(Option<Box<told::Left>>),
    Outside(told::Outside),
    pieces: Vec<Piece>,
    plain: std::cell::OnceCell<bool>,
    premises: premises::Premises,
    products: products::Products,
    Proof(Tm),
    proofs: proof::Proofs,
    propositions: propositions::Propositions,
    ran_on: bool,
    RanOn,
    Refused(Box<No>),
    round: (u64, u64, u64),
    sought: sought::Sought,
    spellings: antt_values::Map<terms::N, Val>,
    spent_late: [u64; 5],
    splits: splits::Splits,
    stages: u32,
    statements: says::Statements,
    steps: u64,
    switches: [&HeldBack; 2],
    tc.m.comparisons_nest = outer;
    tc: &'c mut Tc<'a, 'h>,
    tc: &mut Tc,
    terms: terms::Terms,
    toiled: std::cell::Cell<u64>,
    tries: u32,
    until: u64,
    used: search::Used,
    uses: Vec<probe::Use>,
    way: search::Way,
    whole: Option<(proof::Under, proof::P)>,
    witnesses: witness::Witnesses,
    }
    }
    }
) -> Res<Closed> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (write.rs).
//! *The text* is what the author wrote: the goal, the list and the hypotheses. A proof is *at hand* if it is among the facts of the
//! `grind` and `grind_qf` (s4 §4.13): one search over equality, arithmetic on ℕ, cases and instances of lemmas.
//! A *call* (courses.rs) makes searches. A *search* reads values as terms (terms.rs) and types as statements (says.rs), takes the
//! case. A term is *in sight* once the case counts it among those that lemmas, splits and arithmetic may use. *The values* are
//! goal apart (goal.rs), and in each *case* goes through its *means*, its ways of making progress, in a fixed order (search.rs).
//! numbers that satisfy all constraints known in the case. A *try* is work on a share of the steps whose failure does not end the
//! search. A *count* is a limit, of steps, splits, instances and the like (told.rs).
//! What a case adds is undone when it is left (trail.rs). A proof is noted as a graph (proof.rs), and written as a term at the end
/// `search` passes its own depth instead if that is less.
/// An entry of `search`'s list that is a function: the lemma; for each argument, whether it stands in `⦃ ⦄`; the type, with pattern
/// Answers a question of `search`'s: a proof of the type in its context (`at`), from the hypotheses in `tc.reach` and the listed
/// binder. `wanted` is set on a switch whose means might serve.
/// functions. The first switch turns on `Means::more` from the start, the second the reading of code up to the parts that name no
/// How long a chain of instances may grow, where each lemma is taken at a term that the instance before it has brought.
/// How many steps a search has if the call names none. A question of `search`'s never has more.
/// if the module has the set in scope, in `given.own`.
/// levels (`Tc::pattern_level`) for the lemma's own; the number of those levels; the text of the entry, if it has no mark `←`.
/// One search.
/// Runs a call written in the text: of `grind_qf` if `ground`, else of `grind`. The members of `arith` come in `given.list` or,
/// The limits of a question: its steps, the longest chain of instances, and the thousandths of every other count that it has.
/// The prelude's lemmas that a proof may use without their being listed. `Tc::built_in` finds them by these names.
/// What `closes` answers.
/// What a call's options are when left out. There is one, `steps`, which is read from `tc.options[0]`.
/// What all searches of a call start from.
/// Why work ended short of a proof.
enum Stop {
impl Stop {
impl<'c, 'a, 'h> Search<'c, 'a, 'h> {
mod anew;
mod asked;
mod cases;
mod check;
mod chosen;
mod closed;
mod code;
mod compute;
mod courses;
mod equal;
mod factors;
mod facts;
mod forced;
mod goal;
mod instances;
mod keys;
mod learn;
mod levels;
mod lines;
mod list;
mod matching;
mod near;
mod numbers;
mod plain;
mod powers;
mod premises;
mod probe;
mod products;
mod proof;
mod propositions;
mod read;
mod returns;
mod says;
mod search;
mod sets;
mod shown;
mod sought;
mod splits;
mod sums;
mod terms;
mod told;
mod trail;
mod witness;
mod write;
pub const GENERATIONS: u8 = 5;
pub const OPTIONS: [u64; 1] = [STEPS];
pub const STEPS: u64 = 4_000_000;
pub enum Closed {
pub fn closes(
pub fn grind(tc: &mut Tc, given: Given, ground: bool) -> Res<Made> {
pub type Bounds = (u64, u8, u64);
pub type ForASearch = (Lemma, Rc<[bool]>, Val, usize, Option<TmId>);
pub use plain::{asks_for_no_value, is_plainly_a_proposition};
pub use told::nested_too_deep;
pub(crate) const FOR_PROPOSITIONS: [&str; 2] = ["Prim.∥∥₁_rec", "Prim.Derive.is_prop→PathP"];
struct Call {
struct Search<'c, 'a, 'h> {
type Try<T = ()> = Result<T, Stop>;
use antt_tree::syntax::TmId;
use antt_values::{Cx, Tm, Val};
use courses::{How, Met};
use crate::lemma::Lemma;
use crate::matcher::HeldBack;
use crate::omega::kit::{Kit, Piece};
use crate::{Given, Made, No, Res, Tc};
use std::rc::Rc;
}
}
}
}
}
}
}
}
