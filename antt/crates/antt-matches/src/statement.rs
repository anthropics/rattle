
















                    after: explicit.len(),
                    at,
                    field,
                    hypothesis,
                    name_at: n.name_at,
                    None => Pat::blank(case.at),
                    passed_over: n.passed_over,
                    pat,
                    positions: vec![Some(column_of[k])],
                    Some((name, at)) => Pat::Variable { name, at },
                &[],
                &stated,
                (None, _) => {}
                (Some(pat), _) => explicit.push(pat),
                (Some(pat), Some(n)) if field.implicit => named.push(Named {
                Asked::new(Rule::AbsurdSplit, Premise::Body),
                at,
                at,
                case: Box::new(st.label_now(s, at)?),
                clause: ClauseAt { id: clause, at },
                clause: one.clone(),
                clause: one.clone(),
                column: column_of[place.column],
                Err(Silent::Met(finish(s, stop, asking, label, at)))
                explicit.push(match hypothesis {
                false => written.next(),
                let asking = Asking::of(Asked::new(Rule::Statement, Premise::Carrying), Vec::new());
                let label = Label::empty(Form::Statement);
                other => (other.cloned(), None),
                path: place.path.clone(),
                Premise::Emission,
                read,
                s,
                s,
                Some(Pat::WithHypothesis {
                Stage::Question,
                state: st.clone(),
                state: st.clone(),
                stated_at,
                tree_refutes: false,
                true => by_name.map(|n| &n.pat),
                walked(s, f, one.clause, &one.met, st).map(|_| ())
                }) => (Some((**field).clone()), hypothesis.map(|h| (h, *at))),
                }),
                });
            )?;
            )?;
            ..case.clone()
            .collect();
            .map(|place| PatPlace {
            // (a λ is checked and not inferred, so the head of the application states its type)
            // (what stopped is read while the stop still stands)
            asked_of_the_kernel(s, &of_the_method, &stated, Check::TheClause, function)
            asked_of_the_kernel(s, f, &stated, Check::TheClause, function)?;
            asked_of_the_kernel(s, f, &stated, Check::TheLeaf, function)
            binders.push(Plicity::Explicit);
            catches: one.catches(&st.label, slot),
            continue;
            Err(st.refused(s, Why::Internal(fault), at).into())
            Err(Unmade::Met(Ended::Refused(failed))) => Err(Silent::Met(failed)),
            Err(Unmade::Met(Ended::Stopped(stop))) => {
            Err(Unmade::TooLong(binders)) => Err(Silent::TooLong(binders)),
            explicit,
            false => Plicity::Explicit,
            heard(s, Check::TheClause, one.clause, at, |s| {
            hypothesis: false,
            if field.recursive.is_some() {
            let (pattern, hypothesis) = match pattern {
            let by_name = (case.named.iter()).find(|n| n.positions.first() == Some(&Some(k)));
            let fault = Fault::WalkAndTreeDiffer {
            let function = s.ascribe(stated_at, method.clone());
            let function = s.the_function(f.id);
            let function = s.the_function(f.id);
            let here = ClauseOver {
            let nowhere = State::empty(Form::Statement, method_type);
            let pattern = match field.implicit {
            let read = s.read_the_block(reading);
            let reading = reading(s, f, &here)?;
            let stated = ClauseOver {
            let stated = walked(s, &of_the_method, *case, &met, &nowhere)?;
            let stated = walked(s, f, one.clause, &one.met, st)?;
            let stated_at = asked_at(
            let stated_at = s.quote(method_type);
            let value = s.eval(&ty);
            match (pattern, by_name) {
            name,
            named,
            Ok(()) => Ok(()),
            Ok(bridge::to_the_leaf(s, f, &stated, st, one)?)
            orders.borrow_mut().push((one.clause, one.met.clone()));
            own: st.label.row(slot).own,
            s.silent(check, clause, why);
            st.asked(
            st.asked(value, s, emission, &goal, at)?
            true => Plicity::Implicit,
            ty,
            value,
            }
            }
            }
            })
            });
            };
            };
            };
            };
            };
        ..Asking::of(Asked::new(Rule::Statement, premise), Vec::new())
        .cloned()
        .collect();
        .filter(|e| e.brought_in().is_some() && !st.is_dead(e.key()))
        // A case of a local `elim` has no `where` block. And what a reading is handed of such a case's names is made for a
        // check ([`elim::names_in_a_statement`]: the form's function, opaque), which reading the block for the language does not ask for.
        against,
        at,
        at: f.at,
        binders,
        binders.push(match field.implicit {
        binders.push(Plicity::Explicit);
        Clause {
        clause: one.clause,
        clauses: f.clauses.iter().map(with_its_hypotheses).collect(),
        column_of.push(binders.len());
        column_of.push(binders.len());
        End::NoInstance => {
        End::TooLong(binders) => Err(Unmade::TooLong(binders)),
        End::Yes(walked) => Ok(*walked),
        explicit.extend(written.cloned());
        explicit: binders.iter().filter(|b| **b == Plicity::Explicit).count(),
        for (k, field) in decl.fields.iter().enumerate() {
        handed_over,
        heard(s, Check::TheClause, *case, at, |s| {
        heard(s, Check::TheClause, one.clause, at, |s| {
        heard(s, Check::TheLeaf, one.clause, at, |s| {
        id: f.id,
        if !one.met.is_empty() && !one.is_a_copy() {
        if field.recursive.is_some() {
        if is_absurd(&of_the_method, *case) {
        if let Err(why) = said {
        if s.states_clauses() && !one.is_a_copy() {
        if st.label.form == Form::Clauses {
        lambda: in_sight(st).flat_map(lambda::binders).collect(),
        let (mut written, mut explicit, mut named) = (case.explicit.iter(), Vec::new(), Vec::new());
        let (value, ty) = st.carried(st.label.read(s, slot), s, at)?;
        let at = tree::clause(&of_the_method, *case).at;
        let at = tree::clause(f, one.clause).at;
        let met: Vec<PatPlace<S::T>> = (met.iter())
        let said: Result<(), Silent<FailedOf<S>>> = s.scope(|s| match made(s) {
        names,
        names.push(LeafName {
        None => st.goal,
        plain: st.label.plain_order().to_vec(),
        Premise::Emission,
        return Ok(body);
        return Ok(body);
        return;
        s,
        Some(ty) => {
        stage: Some(stage),
        Stage::Question,
        stated,
        ty: method_type,
        Unmade::Met(ended.into())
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
        });
        });
        });
        });
        });
        });
    (st.delta.iter()).filter(move |e| !left_out.contains(&e.key()))
    )?)
    // (under a written motive a case's columns are not the form's)
    // 13.11: flat, a case under a written motive is the kernel's own rule. With a nested pattern its method is stated, once
    // 13.11: with the function opaque a named hypothesis reads as the call that 12.4 says it is.
    // 20.7. The clause over its own leaf: no walk, so nothing can be stuck.
    // As at a leaf (9.7, 15.4): where the rider brought binders in, the body is read against the Π over them.
    // Section 13. (It states a clause as it is written.)
    // that is made ([`of_a_method`]): here the case notes the tree's order. (Which of the two it is, the text says: whether
    // The columns; and which one each field has, a path constructor's dimensions counting as its last fields (11.1).
    // the tree has taken a pattern of the case's.)
    /// A refusal, or a stop, was met on the way.
    /// The walk's Λ grew too long.
    alive: &[Alive<S::T>],
    answer: crate::sem::Ask<R>,
    Asked, At, Check, ConDecl, Leaf, LeafName, Premise, Reading, Rule, Sem, Silent, Stage, Tm,
    at: At<S>,
    at: At<S>,
    check: Check,
    check: Check,
    clause: ClauseId,
    clause: ClauseId,
    decl: &ConDecl<S::T>,
    entries
    entries.sort_by_key(Entry::brought_in);
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    fn from(ended: E) -> Self {
    for &(name, slot) in &one.names {
    for (case, met) in orders {
    for _ in 0..decl.dims {
    for field in &decl.fields {
    for one in alive.iter().filter(|one| one.under_a_motive.is_none()) {
    function: Tm<S>,
    if !s.states_clauses() || orders.is_empty() {
    if cfg!(debug_assertions) && s.tests_leaves() {
    if is_absurd(f, one.clause) {
    if let Some(orders) = &one.under_a_motive {
    if s.states_clauses() && !one.is_a_copy() {
    leaf: Leaf<S::T>,
    let (mut binders, mut column_of) = (Vec::new(), Vec::new());
    let (question, if_not) = question::the_question(s, f, stated, check, function, &e)?;
    let (st, one) = (&stated.state, &stated.clause);
    let against = match st.asked(left, s, emission, &goal, at)? {
    let asking = || Asking {
    let at = tree::clause(f, clause).at;
    let at = tree::clause(f, one.clause).at;
    let at = tree::clause(f, one.clause).at;
    let at = tree::clause(f, stated.clause.clause).at;
    let at_the_leaf = Asked::new(Rule::Leaf, Premise::Body);
    let body = s.body(leaf);
    let body = st.asked(body, s, at_the_leaf, &[Typed::a_type(st.goal)], at)?;
    let e = asked_at(e, s, stated, Stage::Reading, Premise::Body, at)?;
    let e = s.read_opaque(reading);
    let emission = Asked::new(Rule::Statement, Premise::Emission);
    let goal = [Typed::a_type(st.goal)];
    let handed_over = s.to_confirm(question, if_not);
    let left = lower::left_type(s, st.goal, &brought_in(st));
    let left_out = st.left_out();
    let mut entries: Vec<Entry<T>> = (st.delta.iter())
    let mut names: Vec<LeafName<S::T>> = Vec::with_capacity(one.names.len());
    let of_the_method = Function {
    let reading = reading(s, f, stated)?;
    let with_its_hypotheses = |case: &Clause<S::T>| {
    made: impl FnOnce(&mut S) -> Result<(), Unmade<S>>,
    match walk::walk(s, f, clause, met, st.root.as_ref())? {
    matches!(tree::clause(f, clause).body, Body::ElimOfNoCase(_))
    Met(Ended<S::T, S::Here>),
    met: &[PatPlace<S::T>],
    method: &Tm<S>,
    method_type: V<S>,
    names.extend(elim::names_in_a_statement(s, f, st, one)?);
    Ok(())
    Ok(asked_at(
    Ok(body)
    Ok(Reading {
    Ok(settle(answer, s, asking, &stated.state.label, at)?)
    one: &Alive<S::T>,
    orders: &[(ClauseId, Vec<PatPlace<S::T>>)],
    premise: Premise,
    s.apart(|s| {
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    stage: Stage,
    stated: &ClauseOver<S::T>,
    stated: &ClauseOver<S::T>,
    stated: &ClauseOver<S::T>,
    TooLong(usize),
    Typed, Types, V,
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
    });
    };
    };
    };
    };
#[cfg(test)]
) -> Made<S, ()> {
) -> Made<S, R> {
) -> Made<S, Reading<S::T>> {
) -> Made<S, Tm<S>> {
) -> Result<(), Unmade<S>> {
) -> Result<ClauseOver<S::T>, Unmade<S>> {
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//! ([`crate::tree::every_clause_has_its_leaf`]). There the path from the root is known, which gives the walk its order, and Λ
//! **A local `elim`** (13.11). The cases of the λ form and of the form with no motive (12.2, 12.3) are the clauses of the
//! **When.** The tree has no finished form: a leaf is filled as the recursion comes to it. So a clause is checked at its
//! - *confirmed*: the kernel, asked once the function is admitted, says that the equation holds ([`Sem::to_confirm`]);
//! - *not confirmed*: the kernel says no, or two things that antt made apart do not agree: antt's own fault;
//! - *silent*: the check could not be made. That is the check's own inability, and is counted ([`Sem::silent`]).
//! A clause `f p̄ = e` is an equation that the compiled function must satisfy. The tree is built so that it does: it
//! and the leaf's Δ are in scope together, which 13.8 wants.
//! Both read the body once more with the function opaque ([`Sem::read_opaque`]), so that a call stands as `f r̄` and no
//! computes as its clauses say is argued rule by rule and tested, not proved: Goguen, McBride and McKinna's Theorem 24 is of
//! function N that the form defines, with Γ⁺ as Γ. A flat case under a written motive (12.1) is the kernel's own rule. Of
//! hypothesis needs a value, and both make the question by the same code (`question`). The oracle has a walk of its own:
//! own leaf, and an absurd clause at its absurd split; a clause comes to exactly one of the two
//! refuses a split that is not exact, a clause that is not reached and a face that is not met. That what it admits
//! such a case with a nested pattern c's method is stated, when the method has been made ([`of_a_method`]).
//! the compiler. **Nothing here ever refuses the text.** Each check ends, for each clause, in one of three ways:
//! their design, and no theorem covers antt's. The verdict on a text is the tree's; what stands here looks for a fault in
//! Whether each written clause holds by `refl` of the compiled function (section 13; 20.7): **two checks of antt's own
//! work, and no rule of the language.**
//! | 20.7's test ([`Check::TheLeaf`]) | a debug build | `f p̄`, read off the STATE's label at the clause's leaf | the leaf's own Δ |
//! | check | when | the equation's left side | over |
//! | section 7's steps | 13.4 | [`crate::unify`], as it stands, on a state whose form is a statement's |
//! | the oracle ([`Check::TheClause`]) | a run that asks for it | `f p̄σ`, made from the TEXT and the declared type | a telescope Λ of its own |
//! | the walk, in the tree's order; its outcomes | 13.3, 13.5 | `walk` |
//! | | rule | where |
//! | δ̂, where Λ meets the leaf | 13.8 | `bridge` |
//! | Λ, its live and dead binders, places, σ̂ | 13.2; 13.4, 2 to 6 | `lambda` |
//! |---|---|---|
//! |---|---|---|---|
///
///
/// ([`Sem::apart`]), so that what stops or refuses in it neither stops nor refuses the match. Nothing comes back from it. What
/// **Of the language:** its `where` block is read, over that state ([`Sem::read_the_block`]): what is refused there refuses
/// 13.11, under a written motive (12.1): **what is stated of a case with a nested pattern is c's method,**
/// 13.6 and 13.7: the clause's body is read over the state with the function opaque, and the question is handed over.
/// `(r → h)` reads as that binder. By the kernel's own ι, `N (c ā) ≡ m_c ā` at the hypotheses that N computes, this gives
/// `N (c p̄)σ ≡ E[σ̂]`; and it holds at every h̄, which is more.
/// `Γ⁺ , Λ ⊢ m_c p̄σ h̄ ≡ E[σ̂] : P ū (c p̄σ)`. The function is m_c, at the kernel's own type for c's method. Its columns are c's
/// An absurd clause (4.8) at its absurd split. `st` is the state there, `alive` the clauses alive: the absurd clause alone.
/// An answer passes; a stop becomes the refusal, told with the stage that was at work (13.10, 18.3).
/// check that its left-hand side is well typed (13.5).
/// fields, and after each recursive field its hypothesis, which is a binder of Λ that no pattern meets: a named
/// function opaque no call is served, so nothing names them, and nothing is typed over them. Λ has none.
/// has a nested pattern, the tree's order.
/// How a check ends, if it does not hand a question over.
/// It is made when the method is: no hypothesis is a call, so no function stands opaque, and the left side is headed by
/// it met is told to the implementation, which counts it, or tells it as antt's own fault where it is one.
/// its question is closed over ([`crate::sem::Question::over`]), which are to be one list: a metavariable that is made in the
/// reading can name whatever is in sight. A hypothesis and a `Below` argument of a leaf's state are left out: with the
/// Runs a check of a clause **apart**: in a scope of its own, whose binders end with it, and with a stop state of its own
/// slot is indirect and the clause comes to a leaf; beneath a cube that leaf's goal is not the function's (14.6).
/// The body of the one clause alive at a leaf (9.7), for [`crate::tree`]'s leaf; and the two checks of the clause. `st` is
/// The entries of a clause's state that a check has to do with: what its reading has in sight ([`Reading::lambda`]) and what
/// the leaf's state, `one` the clause as the tree has it there, `leaf` what the elaborator is handed.
/// the method's own term. `f` has c's cases as clauses whose columns are c's fields (12.5); `orders`, for each case that
/// the text. **Of the oracle** (13.3, 6): the clause is walked to its empty split, and states nothing; the walk is the
/// the tree must agree on 'yes' against 'no instance'." The tree has said yes. `st` is the tree's state there.
/// The walk of a clause that the tree has brought to a leaf or to an absurd split (13.3), held to 13.5: "The walk and
/// What 13.6's reading is handed: `Γ , Λ , each slot x ≔ σx , f̄ ⊢ e ⇐ T[p̄σ]`.
/// What 3.8's rider brought in, as it stands: the live entries, in the order of the bringing in (15.4).
/// Whether a clause's whole body is `elim y [ ]` (4.8), by the text. Such a clause states nothing (13.3, 6), also where y's
enum Unmade<S: Sem> {
fn asked_at<S: Sem, R>(
fn asked_of_the_kernel<S: Sem>(
fn brought_in<T: Types>(st: &State<T>) -> Vec<Entry<T>> {
fn heard<S: Sem>(
fn in_sight<T: Types>(st: &State<T>) -> impl Iterator<Item = &Entry<T>> {
fn is_absurd<T: Types>(f: &Function<T>, clause: ClauseId) -> bool {
fn reading<S: Sem>(
fn walked<S: Sem>(
impl<S: Sem, E: Into<Ended<S::T, S::Here>>> From<E> for Unmade<S> {
mod bridge;
mod question;
mod tests;
mod walk;
pub fn absurd<S: Sem>(
pub fn body<S: Sem>(
pub fn of_a_method<S: Sem>(
pub(crate) mod lambda;
use crate::elim;
use crate::lower;
use crate::sem::{
use crate::state::{Entry, Label, State};
use crate::stop::{Asking, finish, settle};
use crate::text::{Body, Clause, ClauseId, Form, Function, Named, Pat, PatPlace, Plicity};
use crate::tree::{self, Alive};
use crate::why::{ClauseAt, Ended, FailedOf, Fault, Made, Why};
use walk::{ClauseOver, End};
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
};
