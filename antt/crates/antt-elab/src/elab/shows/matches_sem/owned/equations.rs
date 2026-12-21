// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 7: a stuck equation.

use super::*;
use crate::matter::index_equation_not_solved as iens;

/// Section 7: a stuck equation. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
pub(super) fn equations<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
    let Teller { mut r, of, told } = teller;
    match why {
        Why::Stuck(stuck) => {
            let Stuck {
                equation,
                constructor,
                arose,
                chosen,
                at_a_record: at_a_record_type,
                solved_whole,
                at: stuck_at,
                ..
            } = *stuck;
            let sides = [equation.target.value, equation.scrutinee.value];
            let equation = r.equation(equation);
            let constructor = constructor.map(|c| Box::new(r.con(c)));
            let arose = match arose {
                // (which form of text the match is, `of` says)
                Arose::Split | Arose::LocalElim | Arose::Statement => m::Arose::Case,
                Arose::RecNode => m::Arose::RecNode,
                Arose::Opening(path) => m::Arose::Opening {
                    path: path.into_iter().map(|f| r.field(f)).collect(),
                },
            };
            let chosen = chosen.map(|e| Box::new(r.entry(e)));
            // (7.2b's refusal, a side that may become a variable, hands over a part: here we find why that part may compute further; and, where no step is open, on what the sides are stuck)
            let (free_part, (reason, asked)) = match &stuck_at {
                StuckAt::ASideMayBecomeAVariable {
                    part: Some(part), ..
                } => {
                    let (by, found) = r.may_compute_by(part.value);
                    let term = r.term(part.value);
                    (Some(Box::new(m::FreePart { term, by })), found)
                }
                StuckAt::NoStep { .. } => (None, r.values_stuck_on(sides)),
                _ => (None, (Reason(Vec::new()), Vec::new())),
            };
            use iens::Finding as F;
            told.error(
                match stuck_at {
                    StuckAt::Stays { entry, not_before } => {
                        F::MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                            of,
                            equation,
                            constructor,
                            arose,
                            chosen,
                            entry: Box::new(r.entry(entry)),
                            not_before: r.not_before(*not_before),
                            at_a_record_type,
                        }
                    }
                    // (at these two steps what is near can only be that the two sides are the same, and it is known in the first run: a fact, and a code, of its own)
                    StuckAt::Field { near: Some(_), .. }
                    | StuckAt::BinderCrossing { near: Some(_), .. } => {
                        F::MatchEquationSidesAreTheSame {
                            of,
                            equation,
                            constructor,
                            arose,
                            chosen,
                        }
                    }
                    StuckAt::Field {
                        not_before,
                        near: None,
                    } => F::MatchEquationSolvesAFieldByWhatStandsAfterIt {
                        of,
                        equation,
                        constructor,
                        arose,
                        chosen,
                        not_before: r.not_before(*not_before),
                        // (the function's own arguments: a constructor's field at a record type can be solved whole too, and nobody can write a tuple pattern for that in the function's type)
                        solved_whole: (solved_whole.into_iter())
                            .filter_map(|solved| {
                                Some(m::SolvedWhole {
                                    at: r.head_kind_of(solved.ty?),
                                    variable: r.entry(solved),
                                })
                            })
                            .filter(|solved| {
