




                    left = lower::apply(s, left, std::mem::take(&mut plain));
                    left = s.ext_app(left, dims);
                    let dims = (0..*n).map(|_| next(s)).collect::<Ask<Vec<_>>>()?;
                Applied::Plainly => plain.push(next(s)?),
                Applied::Together(n) => {
                }
            clause: ClauseAt { id: one.clause, at },
            Entry::Cube(c) => over.extend(c.dims.iter().map(|dim| (dim.0, None))),
            Entry::Variable(v) => over.push((v.bound.var, Some(v.bound.ty))),
            goal: lambda.goal,
            left,
            let (value, _) = lambda.label.read(s, *slot)?;
            let args = lower::args_of(s, &brought_in);
            let head = s.ascribe(left_type, right);
            let slot = columns.next().expect("a column for each that 3.8 made");
            match applied {
            node: by,
            over: lambda.told(),
            right = lower::apply(s, head, args);
            right,
            s.quote(value)
            ty: lambda.goal,
            }
        // `E[σ̂]`, not E: what was read over Λ may name a dead binder. At a pretype goal it is applied to Λᵍ: E is most
        // `f p̄σ`, and Λᵍ after it, each at its live binder.
        // often a λ, which the kernel checks and does not infer, so the head of the application states its type (9.7).
        at,
        check,
        clause: one.clause,
        for applied in &walk::how_applied(lambda) {
        id,
        if let Some(left_type) = lower::left_type(s, lambda.goal, &brought_in)? {
        let (left, right) = lambda.asked(sides, s, by, &goal, at)?;
        let left = lower::apply(s, left, plain);
        let mut columns = lambda.label.columns.iter();
        let mut left = function;
        let mut next = |s: &mut S| {
        let mut plain = Vec::new();
        let mut right = s.put_in(e, &dead)?;
        let sides = (|| Ok((s.eval(&left)?, s.eval(&right)?)))();
        let ty = s.quote_type(lambda.goal)?;
        let why = Why::ClauseNotConfirmed {
        let why = Why::GoalIsAPretype {
        match entry {
        None
        None => s.sort(lambda.goal),
        Ok((s.id(level, ty, left.clone(), right.clone()), left, right))
        over,
        plain.extend(lower::args_of(s, &brought_in));
        return Err(lambda.refused(s, why, at).into());
        Some(lambda.refused(s, why, at))
        Some(sort) => Ok(sort),
        }
        }
        }
        };
        };
        };
    // The two sides as values are for the words alone.
    // What is left of T is the Kan type T' (13.3, 1): at a pretype `Id` cannot be formed.
    check: Check,
    e: &Tm<S>,
    f: &Function<S::T>,
    for entry in super::in_sight(lambda) {
    function: Tm<S>,
    let (id, left, right) = lambda.asked(written, s, by, &goal, at)?;
    let (lambda, one) = (&stated.state, &stated.clause);
    let at = tree::clause(f, one.clause).at;
    let brought_in = super::brought_in(lambda);
    let by = Asked::new(Rule::Statement, Premise::Emission);
    let by = Asked::new(Rule::Statement, Premise::GoalSort);
    let dead = lambda::sigma_hat(s, lambda, &one.places, at)?;
    let goal = [Typed::a_type(lambda.goal)];
    let if_not = if s.seeking() {
    let mut over = Vec::new();
    let question = Question {
    let sort = match lambda.goal_sort_of_a_statement() {
    let SortOf::Kan(level) = lambda.asked(sort, s, by, &goal, at)? else {
    let written = (|| -> Ask<(Tm<S>, Tm<S>, Tm<S>)> {
    Ok((question, if_not))
    s: &mut S,
    stated: &ClauseOver<S::T>,
    }
    } else {
    })();
    };
    };
    };
    };
) -> Made<S, (Question<S::T>, Option<FailedOf<S>>)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `(Γ Λ) → Id T[p̄σ] (f p̄σ) E[σ̂]`. This module writes the `Id`, over Γ, the block's functions as variables, and Λ; the
//! implementation closes it, keeps it, and asks once the functions are admitted ([`Sem::to_confirm`]). The kernel types
//! It is asked as a closed judgment of the kernel's own: whether `λ Γ Λ. refl` has the type
//! the question from nothing, and its typing of the left side gives R1 (13.1).
//! The question put to the kernel (13.7): `Γ , Λ ⊢ f p̄σ ≡ E[σ̂][f̄] : T[p̄σ]`.
/// ([`Sem::seeking`]), it also returns the refusal to give if the kernel answers "no" (13.10); that refusal is made here, where Λ's binders are in scope.
/// The question of a clause, where `e` is the E that 13.6's reading gave and `function` heads the left side. When the run seeks a refusal's words
pub(super) fn the_question<S: Sem>(
use crate::lower;
use crate::sem::{Ask, Asked, Check, Premise, Question, Rule, Sem, SortOf, Tm, Typed};
use crate::state::Entry;
use crate::text::Function;
use crate::tree;
use crate::why::{ClauseAt, FailedOf, Made, Why};
use super::lambda;
use super::walk::{self, Applied, ClauseOver};
}
