// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `grind` and `grind_qf` (s4 §4.13): one search over equality, arithmetic on ℕ, cases and instances of lemmas.
//!
//! A *call* (courses.rs) makes searches. A *search* reads values as terms (terms.rs) and types as statements (says.rs), takes the
//! goal apart (goal.rs), and in each *case* goes through its *means*, its ways of making progress, in a fixed order (search.rs).
//! What a case adds is undone when it is left (trail.rs). A proof is noted as a graph (proof.rs), and written as a term at the end
//! (write.rs).
//!
//! *The text* is what the author wrote: the goal, the list and the hypotheses. A proof is *at hand* if it is among the facts of the
//! case. A term is *in sight* once the case counts it among those that lemmas, splits and arithmetic may use. *The values* are
//! numbers that satisfy all constraints known in the case. A *try* is work on a share of the steps whose failure does not end the
//! search. A *count* is a limit, of steps, splits, instances and the like (told.rs).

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

use crate::lemma::Lemma;
use crate::matcher::HeldBack;
use crate::omega::kit::{Kit, Piece};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::syntax::TmId;
use antt_values::{Cx, Tm, Val};
use courses::{How, Met};
use std::rc::Rc;

pub use plain::{asks_for_no_value, is_plainly_a_proposition};
pub use told::nested_too_deep;

/// How many steps a search has if the call names none. A question of `search`'s never has more.
pub const STEPS: u64 = 4_000_000;

/// What a call's options are when left out. There is one, `steps`, which is read from `tc.options[0]`.
pub const OPTIONS: [u64; 1] = [STEPS];

/// How long a chain of instances may grow, where each lemma is taken at a term that the instance before it has brought.
/// `search` passes its own depth instead if that is less.
pub const GENERATIONS: u8 = 5;

/// The prelude's lemmas that a proof may use without their being listed. `Tc::built_in` finds them by these names.
pub(crate) const FOR_PROPOSITIONS: [&str; 2] = ["Prim.∥∥₁_rec", "Prim.Derive.is_prop→PathP"];

/// What all searches of a call start from.
struct Call {
    kit: Kit,
    pieces: Vec<Piece>,
    cx: Cx,
    goal: Val,
    /// it is a call of `grind_qf`
    ground: bool,
    for_search: bool,
    /// the steps of one search, which a refusal at that count names
    steps: u64,
    list: Vec<list::Listed>,
    /// the answer of `takes_any_term`, once it is asked
    any_term: std::cell::OnceCell<bool>,
    /// the same of `is_plain`
    plain: std::cell::OnceCell<bool>,
    /// a value was tried after work on an earlier one had been broken off, of which a note tells
    chose_past_a_cut: std::cell::Cell<bool>,
}

/// Why work ended short of a proof.
enum Stop {
    Count(told::Count),
    Outside(told::Outside),
    /// A case is left open. There is no refusal where none would be told, as in a try.
    Open(Option<Box<told::Left>>),
}

impl Stop {
    /// Values have been checked at which the goal fails, so nothing more is tried.
    fn is_final(&self) -> bool {
        matches!(self, Stop::Open(Some(it)) if it.0.goal_fails)
    }
}

type Try<T = ()> = Result<T, Stop>;

/// One search.
struct Search<'c, 'a, 'h> {
    tc: &'c mut Tc<'a, 'h>,
    call: &'c Call,
    kit: Kit,
    ground: bool,
    how: How,
    met: Met,
    /// the count of steps at which the call ends, and at which the work in hand ends
    ceiling: u64,
    until: u64,
    /// the counts of steps at which the order of splits in hand began, and past which no split is made in it (`begun_anew`); how much
    /// it had closed when `gets_on` last asked
    round: (u64, u64, u64),
    /// `until` outside all tries, and by how much tries were let run longer
    ends: u64,
    allowed: u64,
    /// the address of the stack when the search began
    began_at: usize,
    /// the bytes of its tables of which the machine has been told
    held: usize,
    /// how many tries stand around the work in hand
