// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether each written clause holds by `refl` of the compiled function (section 13; 20.7): **two checks of antt's own
//! work, and no rule of the language.**
//!
//! A clause `f p̄ = e` is an equation that the compiled function must satisfy. The tree is built so that it does: it
//! refuses a split that is not exact, a clause that is not reached and a face that is not met. That what it admits
//! computes as its clauses say is argued rule by rule and tested, not proved: Goguen, McBride and McKinna's Theorem 24 is of
//! their design, and no theorem covers antt's. The verdict on a text is the tree's; what stands here looks for a fault in
//! the compiler. **Nothing here ever refuses the text.** Each check ends, for each clause, in one of three ways:
//!
//! - *confirmed*: the kernel, asked once the function is admitted, says that the equation holds ([`Sem::to_confirm`]);
//! - *not confirmed*: the kernel says no, or two things that antt made apart do not agree: antt's own fault;
//! - *silent*: the check could not be made. That is the check's own inability, and is counted ([`Sem::silent`]).
//!
//! | check | when | the equation's left side | over |
//! |---|---|---|---|
//! | 20.7's test ([`Check::TheLeaf`]) | a debug build | `f p̄`, read off the STATE's label at the clause's leaf | the leaf's own Δ |
//! | the oracle ([`Check::TheClause`]) | a run that asks for it | `f p̄σ`, made from the TEXT and the declared type | a telescope Λ of its own |
//!
//! Both read the body once more with the function opaque ([`Sem::read_opaque`]), so that a call stands as `f r̄` and no
//! hypothesis needs a value, and both make the question by the same code (`question`). The oracle has a walk of its own:
//!
//! | | rule | where |
//! |---|---|---|
//! | Λ, its live and dead binders, places, σ̂ | 13.2; 13.4, 2 to 6 | `lambda` |
//! | the walk, in the tree's order; its outcomes | 13.3, 13.5 | `walk` |
//! | section 7's steps | 13.4 | [`crate::unify`], as it stands, on a state whose form is a statement's |
//! | δ̂, where Λ meets the leaf | 13.8 | `bridge` |
//!
//! **When.** The tree has no finished form: a leaf is filled as the recursion comes to it. So a clause is checked at its
//! own leaf, and an absurd clause at its absurd split; a clause comes to exactly one of the two
//! ([`crate::tree::every_clause_has_its_leaf`]). There the path from the root is known, which gives the walk its order, and Λ
//! and the leaf's Δ are in scope together, which 13.8 wants.
//!
//! **A local `elim`** (13.11). The cases of the λ form and of the form with no motive (12.2, 12.3) are the clauses of the
//! function N that the form defines, with Γ⁺ as Γ. A flat case under a written motive (12.1) is the kernel's own rule. Of
//! such a case with a nested pattern c's method is stated, when the method has been made ([`of_a_method`]).

use crate::elim;
use crate::lower;
use crate::sem::{
    Asked, At, Check, ConDecl, Leaf, LeafName, Premise, Reading, Rule, Sem, Silent, Stage, Tm,
    Typed, Types, V,
};
use crate::state::{Entry, Label, State};
use crate::stop::{Asking, finish, settle};
use crate::text::{Body, Clause, ClauseId, Form, Function, Named, Pat, PatPlace, Plicity};
use crate::tree::{self, Alive};
use crate::why::{ClauseAt, Ended, FailedOf, Fault, Made, Why};

mod bridge;
pub(crate) mod lambda;
mod question;
#[cfg(test)]
mod tests;
mod walk;

use walk::{ClauseOver, End};

/// How a check ends, if it does not hand a question over.
enum Unmade<S: Sem> {
    /// A refusal, or a stop, was met on the way.
    Met(Ended<S::T, S::Here>),
    /// The walk's Λ grew too long.
    TooLong(usize),
}

impl<S: Sem, E: Into<Ended<S::T, S::Here>>> From<E> for Unmade<S> {
    fn from(ended: E) -> Self {
        Unmade::Met(ended.into())
    }
}

/// Runs a check of a clause **apart**: in a scope of its own, whose binders end with it, and with a stop state of its own
/// ([`Sem::apart`]), so that what stops or refuses in it neither stops nor refuses the match. Nothing comes back from it. What
/// it met is told to the implementation, which counts it, or tells it as antt's own fault where it is one.
fn heard<S: Sem>(
    s: &mut S,
    check: Check,
    clause: ClauseId,
    at: At<S>,
    made: impl FnOnce(&mut S) -> Result<(), Unmade<S>>,
) {
    s.apart(|s| {
        let said: Result<(), Silent<FailedOf<S>>> = s.scope(|s| match made(s) {
            Ok(()) => Ok(()),
            Err(Unmade::TooLong(binders)) => Err(Silent::TooLong(binders)),
            Err(Unmade::Met(Ended::Refused(failed))) => Err(Silent::Met(failed)),
            // (what stopped is read while the stop still stands)
            Err(Unmade::Met(Ended::Stopped(stop))) => {
                let asking = Asking::of(Asked::new(Rule::Statement, Premise::Carrying), Vec::new());
                let label = Label::empty(Form::Statement);
                Err(Silent::Met(finish(s, stop, asking, label, at)))
            }
        });
        if let Err(why) = said {
            s.silent(check, clause, why);
        }
    });
}

/// Whether a clause's whole body is `elim y [ ]` (4.8), by the text. Such a clause states nothing (13.3, 6), also where y's
/// slot is indirect and the clause comes to a leaf; beneath a cube that leaf's goal is not the function's (14.6).
fn is_absurd<T: Types>(f: &Function<T>, clause: ClauseId) -> bool {
    matches!(tree::clause(f, clause).body, Body::ElimOfNoCase(_))
}

/// The body of the one clause alive at a leaf (9.7), for [`crate::tree`]'s leaf; and the two checks of the clause. `st` is
/// the leaf's state, `one` the clause as the tree has it there, `leaf` what the elaborator is handed.
pub fn body<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    one: &Alive<S::T>,
    leaf: Leaf<S::T>,
) -> Made<S, Tm<S>> {
    let at = tree::clause(f, one.clause).at;
    let body = s.body(leaf);
    let at_the_leaf = Asked::new(Rule::Leaf, Premise::Body);
    let body = st.asked(body, s, at_the_leaf, &[Typed::a_type(st.goal)], at)?;
    // 13.11: flat, a case under a written motive is the kernel's own rule. With a nested pattern its method is stated, once
    // that is made ([`of_a_method`]): here the case notes the tree's order. (Which of the two it is, the text says: whether
    // the tree has taken a pattern of the case's.)
    if let Some(orders) = &one.under_a_motive {
        if !one.met.is_empty() && !one.is_a_copy() {
            orders.borrow_mut().push((one.clause, one.met.clone()));
        }
        return Ok(body);
    }
    if is_absurd(f, one.clause) {
        return Ok(body);
    }
    // 20.7. The clause over its own leaf: no walk, so nothing can be stuck.
    if cfg!(debug_assertions) && s.tests_leaves() {
        heard(s, Check::TheLeaf, one.clause, at, |s| {
            let stated = ClauseOver {
                state: st.clone(),
                clause: one.clone(),
            };
            let function = s.the_function(f.id);
            asked_of_the_kernel(s, f, &stated, Check::TheLeaf, function)
        });
    }
    // Section 13. (It states a clause as it is written.)
    if s.states_clauses() && !one.is_a_copy() {
        heard(s, Check::TheClause, one.clause, at, |s| {
            let stated = walked(s, f, one.clause, &one.met, st)?;
            let function = s.the_function(f.id);
            asked_of_the_kernel(s, f, &stated, Check::TheClause, function)?;
            Ok(bridge::to_the_leaf(s, f, &stated, st, one)?)
        });
    }
    Ok(body)
}

/// An absurd clause (4.8) at its absurd split. `st` is the state there, `alive` the clauses alive: the absurd clause alone.
///
/// **Of the language:** its `where` block is read, over that state ([`Sem::read_the_block`]): what is refused there refuses
/// the text. **Of the oracle** (13.3, 6): the clause is walked to its empty split, and states nothing; the walk is the
/// check that its left-hand side is well typed (13.5).
pub fn absurd<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
) -> Made<S, ()> {
    // (under a written motive a case's columns are not the form's)
    for one in alive.iter().filter(|one| one.under_a_motive.is_none()) {
        let at = tree::clause(f, one.clause).at;
        // A case of a local `elim` has no `where` block. And what a reading is handed of such a case's names is made for a
        // check ([`elim::names_in_a_statement`]: the form's function, opaque), which reading the block for the language does not ask for.
        if st.label.form == Form::Clauses {
            let here = ClauseOver {
                state: st.clone(),
                clause: one.clone(),
            };
            let reading = reading(s, f, &here)?;
            let read = s.read_the_block(reading);
            st.asked(
                read,
                s,
                Asked::new(Rule::AbsurdSplit, Premise::Body),
                &[],
                at,
            )?;
        }
        if s.states_clauses() && !one.is_a_copy() {
            heard(s, Check::TheClause, one.clause, at, |s| {
                walked(s, f, one.clause, &one.met, st).map(|_| ())
            });
        }
    }
    Ok(())
}

/// 13.6 and 13.7: the clause's body is read over the state with the function opaque, and the question is handed over.
fn asked_of_the_kernel<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    stated: &ClauseOver<S::T>,
    check: Check,
    function: Tm<S>,
) -> Result<(), Unmade<S>> {
    let at = tree::clause(f, stated.clause.clause).at;
    let reading = reading(s, f, stated)?;
    let e = s.read_opaque(reading);
    let e = asked_at(e, s, stated, Stage::Reading, Premise::Body, at)?;
    let (question, if_not) = question::the_question(s, f, stated, check, function, &e)?;
    let handed_over = s.to_confirm(question, if_not);
    Ok(asked_at(
        handed_over,
        s,
        stated,
        Stage::Question,
        Premise::Emission,
        at,
