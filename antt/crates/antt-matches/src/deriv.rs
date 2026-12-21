// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The derivation as data: the seam between the code that decides and the code that emits.
//!
//! "A step of a derivation is a struct whose only constructor takes the tokens of its premises, and
//! takes its data out of them … The emitting code takes derivation steps and nothing else" (19.3).
//! So the deciding code ([`crate::unify`], [`crate::tree`], [`crate::split`], [`crate::rec`],
//! [`crate::elim`]) makes these records, and [`crate::lower`] reads them and picks nothing.
//!
//! **The form of every record.** A record `X` is a sealed wrapper round a plain struct `XParts` whose
//! fields are public. Anyone can make an `XParts`; only `X`'s constructor, here, makes an `X`, and it
//! wants the tokens. The emitting code takes `&X` and reads `x.parts()`: a shared loan, so what was
//! asked about cannot be changed afterward either.
//!
//! **How it is used.** A variable ends with the [`crate::sem::Sem::scope`] in which it was made, so
//! nothing is emitted after the fact from a finished tree. The driver recurses. Inside one scope for
//! a case, [`crate::unify::equations`] takes the equations one by one and gives back the new state
//! with the steps; the subtree beneath is built to a term; then [`crate::lower::steps()`] wraps the
//! steps round that term, the last step innermost. So a step is enough, with the term *rest* of the
//! state that it leaves, to build its own term while its variables are alive. A refuted case has the
//! steps taken so far and the refuting one last, and no *rest*.
//!
//! Each record holds what its rule's term needs (7.1 to 7.9, 8.1, 5.1, 11.6, 11.7, 9.7). What a
//! motive binds for itself (w' and q' of 7.9, α of 7.2 and 7.7, the ȳ and x' of 5.1) is made by the
//! emitting code in a scope of its own, and stands in no record.

use std::rc::Rc;

use crate::judge::{AllStay, HangsPast, LivesBefore, OneElement, Shut, Witnessed};
use crate::sem::{Bound, Side, Subject, Tele, Typed, Types};
use crate::state::{Cube, Entry, EquationAt, Member, NodeId, Served, State};
use crate::text::ClauseId;

/// Declares a record: the sealed wrapper round its parts, with the one reader.
macro_rules! sealed {
    ($(#[$doc:meta])* $name:ident($parts:ident)) => {
        $(#[$doc])*
        pub struct $name<T: Types>($parts<T>);

        impl<T: Types> $name<T> {
            /// What the emitting code reads.
            pub fn parts(&self) -> &$parts<T> {
                &self.0
            }
        }
    };
}

/// What every rule that binds again has in hand (7.0, 9.3, 9.5): Ξ as it stood, and the goal.
pub struct Frame<T: Types> {
    /// Ξ as it stood before the rule, in order: every movable entry after the variable in hand,
    /// less what the step leaves out (6.3). The rule's term has the type `Π Ξ. G` and is applied to
    /// Ξ.
    pub xi: Vec<Entry<T>>,
    /// G, before the rule.
    pub goal: T::V,
    /// κ₀, where `G : Type κ₀`: that there is one is the premise "G is a Kan type" (15.4).
    pub goal_level: T::Lv,
}

/// A term that the deciding code needed as a value: the state goes through `[ap(…)/q]` (7.2, 7.7),
/// so the `ap` is emitted before its step is made, and the step's term uses the same one.
pub struct Emitted<T: Types> {
    /// The term.
    pub tm: T::Tm,
    /// Its value.
    pub value: T::V,
}

/// The head form of a data type, with the type's own level (2.2, 9.5).
pub struct DataHead<T: Types> {
    /// Y.
    pub sort: T::Sort,
    /// ℓ̄.
    pub levels: Vec<T::Lv>,
    /// ps_Y, each with its type.
    pub ps: Vec<Typed<T::V>>,
    /// ℓ_Y, where the type stands in `Type ℓ_Y` (9.5).
    pub level: T::Lv,
}

// ---------------------------------------------------------------------------------------------
// Section 7: the steps
// ---------------------------------------------------------------------------------------------

/// A step of a case's equations (7.0), or an opening among them (8.2).
pub enum Step<T: Types> {
    /// 7.1.
    OneElement(OneElementStep<T>),
    /// 7.2.
    Record(RecordStep<T>),
    /// 7.4, conflict. It refutes: it is the last step, and has no *rest*.
    Conflict(Conflict<T>),
    /// 7.4, cycle. It refutes likewise.
    Cycle(Cycle<T>),
    /// 7.5 and 7.6, by 7.9.
    Solution(Solution<T>),
    /// 7.7.
    Heads(Heads<T>),
    /// 8.2.
    Opening(Opening<T>),
}

impl<T: Types> Step<T> {
    /// Whether the step refutes the case (5.3).
    pub fn refutes(&self) -> bool {
        matches!(self, Step::Conflict(_) | Step::Cycle(_))
    }

    /// Ξ as it stood, and G, before the step.
    pub fn frame(&self) -> &Frame<T> {
        match self {
            Step::OneElement(x) => &x.parts().frame,
            Step::Record(x) => &x.parts().frame,
            Step::Conflict(x) => &x.parts().frame,
            Step::Cycle(x) => &x.parts().frame,
            Step::Solution(x) => &x.parts().frame,
            Step::Heads(x) => &x.parts().frame,
            Step::Opening(x) => &x.parts().frame,
        }
    }

    /// Ξ under its new binders; nothing at a step that refutes.
    pub fn rebound(&self) -> &[Entry<T>] {
        match self {
            Step::OneElement(x) => &x.parts().rebound,
            Step::Record(x) => &x.parts().rebound,
            Step::Conflict(_) | Step::Cycle(_) => &[],
            Step::Solution(x) => &x.parts().rebound,
            Step::Heads(x) => &x.parts().rebound,
            Step::Opening(x) => &x.parts().rebound,
        }
    }
}

/// Which step it is ([`Outcome::taken`]): the number of its section, and at a solution by what and on which side.
pub type Taken = (u8, Option<(SolvedBy, Side)>);

impl<T: Types> Outcome<T> {
    /// Which steps were taken.
    pub fn taken(&self) -> Vec<Taken> {
        let (Outcome::Yes { steps, .. } | Outcome::Refuted { steps }) = self;
        (steps.iter())
            .map(|step| match step {
                Step::OneElement(_) => (71, None),
                Step::Record(_) => (72, None),
                Step::Conflict(_) => (73, None),
                Step::Cycle(_) => (74, None),
                Step::Solution(it) => (79, Some((it.parts().by, it.parts().side))),
                Step::Heads(_) => (77, None),
                Step::Opening(_) => (82, None),
            })
            .collect()
    }
}

/// The outcome of a case's equations (5.3). *Stuck* is a refusal, and no outcome.
pub enum Outcome<T: Types> {
    /// No equation is left.
    Yes {
        /// The state that section 7 leaves: the subtree's.
        state: Box<State<T>>,
        /// The steps, in the order in which they were taken.
        steps: Vec<Step<T>>,
    },
    /// The case is closed by 7.4's term. (Whoever wants the label at the case, for 4.9's
    /// `Unreachable`, clones it before it hands the state to [`crate::unify::equations`].)
    Refuted {
        /// The steps taken, the refuting one last.
        steps: Vec<Step<T>>,
    },
}

sealed! {
    /// One element (7.1): `J T v (λ _ q'. Π Ξ[q'/q]. G[q'/q]) (λ Ξ. rest) u q Ξ`.
    OneElementStep(OneElementParts)
}

/// What 7.1's term needs.
pub struct OneElementParts<T: Types> {
    /// The equation in hand. Its T is the type that has one element.
    pub q: EquationAt<T>,
    /// Ξ and G.
    pub frame: Frame<T>,
    /// Ξ under its new binders: what `λ Ξ. rest` binds.
    pub rebound: Vec<Entry<T>>,
}

impl<T: Types> OneElementStep<T> {
    /// Premises: T has one element (the guard); the type of what stays lives before q (15.2).
    pub fn new(
        mut q: EquationAt<T>,
        one: OneElement<T>,
        stays: AllStay<T>,
        frame: Frame<T>,
        rebound: Vec<Entry<T>>,
    ) -> Self {
        let _ = stays;
        q.equation.ty = one.ty();
        OneElementStep(OneElementParts { q, frame, rebound })
    }
}

sealed! {
    /// Record (7.2): one field and the rest.
    RecordStep(RecordParts)
}

/// What 7.2's term needs.
pub struct RecordParts<T: Types> {
    /// The equation in hand, at a record type.
    pub q: EquationAt<T>,
    /// The fields of T's OWN head form: at a q₂ of an earlier Record step, L's own.
    pub fields: Vec<T::Field>,
    /// Their types.
    pub tele: Tele<T>,
    /// The fields of the head form of this step's own L, the later fields as one type: `⟨b , r⟩` wants
    /// r's projections, and the emitting code asks no head form. Empty with two fields or fewer.
    pub later: Vec<T::Field>,
    /// q₁, and q₂ unless one field was left: they stand where q stood.
    pub parts: Vec<EquationAt<T>>,
    /// `ap(u, q₁, q₂)`, which the state has for q.
    pub ap: Emitted<T>,
    /// Ξ and G.
    pub frame: Frame<T>,
    /// Ξ under its new binders.
    pub rebound: Vec<Entry<T>>,
}

/// Why an equation at a record type is taken apart, and not solved whole (7.0): the second half of Record's guard. The first
/// two are matters of the derivation so far and of a declaration, and have no token.
pub enum Apart<T: Types> {
    /// It is the q₂ of a Record step at three fields or more, the rest of the later fields: its parent chose (7.0).
    TheRestOfARecord,
    /// 7.2a: its place is bare, and the field that the place holds has been opened. Neither side is read.
    AtAnOpenedPlace,
    /// 7.5 and 7.6 at a record type: a premise "x lives before w" said no, and that no holds at every instance.
    PassedOn {
        /// x hangs past w.
        hangs: HangsPast<T>,
        /// The other side is shut: w stays the variable in question.
        shut: Shut<T>,
    },
    /// 7.2b: no step above has fired, and each side is shut.
    BySides {
        /// The target's side; none where it IS a field of this case, which 7.6 never makes a candidate.
        target: Option<Shut<T>>,
        /// The scrutinee's side.
        scrutinee: Shut<T>,
    },
}

impl<T: Types> RecordStep<T> {
    /// Premise: the type of what stays lives before q (15.2). The guard is T's head form, whose
    /// parts are `fields` and `tele`, and `by`.
    pub fn new(by: Apart<T>, stays: AllStay<T>, parts: RecordParts<T>) -> Self {
        let _ = (by, stays);
        RecordStep(parts)
    }
}

sealed! {
    /// Refute by conflict (7.4): `Y.no_confusion ps_Y (Π Ξ. G) v u q Ξ`.
    Conflict(ConflictParts)
}

/// What the conflict's term needs.
pub struct ConflictParts<T: Types> {
    /// The equation in hand.
    pub q: EquationAt<T>,
    /// T's head form.
    pub data: DataHead<T>,
    /// The head constructor of the target's side, then of the scrutinee's: two different ones.
    pub heads: (T::Con, T::Con),
    /// ī, where T is an indexed family or `no_confusion` is not derived for it (7.3).
    pub indices: Option<Vec<T::V>>,
    /// Ξ and G.
    pub frame: Frame<T>,
}

impl<T: Types> Conflict<T> {
    /// Premise: the type of what stays lives before q (15.2). The guard is three head forms.
    pub fn new(stays: AllStay<T>, parts: ConflictParts<T>) -> Self {
        let _ = stays;
        Conflict(parts)
    }
}

sealed! {
    /// Refute by cycle (7.4): `Y.rec_below {ℓ̄ κ'} ps_Y P F x q Ξ`.
    Cycle(CycleParts)
}

/// What the cycle's term needs.
pub struct CycleParts<T: Types> {
    /// The equation in hand.
    pub q: EquationAt<T>,
    /// T's head form.
    pub data: DataHead<T>,
    /// The side that IS the live variable x.
    pub side: Side,
    /// x.
    pub x: T::Var,
    /// The way from the other side t down to x, outermost layer first: what the search saw.
    pub path: Vec<CycleLayer<T>>,
    /// Ξ and G.
    pub frame: Frame<T>,
}

/// A layer of 7.4's `C[z]`, which is t with z at the position that the search found, and there alone:
/// so every layer brings all its fields.
pub struct CycleLayer<T: Types> {
    /// The layer's head constructor.
    pub con: T::Con,
    /// All its fields, as the head form gave them.
    pub fields: Vec<Typed<T::V>>,
    /// The declared position of the field through which the way goes on.
    pub position: usize,
    /// r: that field's number among the recursive fields, for `.(2r+1)` and `.(2r)` (9.6).
    pub nth: usize,
}
