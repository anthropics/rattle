


                                    at: r.head_kind_of(solved.ty?),
                                    variable: r.entry(solved),
                                (solved.variable.stands.as_ref()).is_some_and(|s| s.whole)
                                Side::Scrutinee => m::Side::Scrutinee,
                                Side::Target => m::Side::Target,
                                Some(m::SolvedWhole {
                                })
                            .collect(),
                            .filter(|solved| {
                            .filter_map(|solved| {
                            arose,
                            arose,
                            arose,
                            arose,
                            arose,
                            arose,
                            at_a_record_type,
                            at_a_record_type,
                            chosen,
                            chosen,
                            chosen,
                            chosen,
                            chosen,
                            chosen,
                            constructor,
                            constructor,
                            constructor,
                            constructor,
                            constructor,
                            constructor,
                            could_be: Box::new(r.entry(could_be)),
                            cube: r.cube(cube),
                            entry: Box::new(r.entry(entry)),
                            entry: Box::new(r.entry(entry)),
                            equation,
                            equation,
                            equation,
                            equation,
                            equation,
                            equation,
                            movable: r.entries(to_move),
                            not_before: r.not_before(*not_before),
                            not_before: r.not_before(*not_before),
                            not_before: r.not_before(*not_before),
                            of,
                            of,
                            of,
                            of,
                            of,
                            of,
                            part: free_part,
                            reason,
                            side: match side {
                            })
                            })
                            },
                        // (the function's own arguments: a constructor's field at a record type can be solved whole too, and nobody can write a tuple pattern for that in the function's type)
                        arose,
                        arose,
                        arose,
                        chosen,
                        chosen,
                        chosen,
                        constructor,
                        constructor,
                        constructor,
                        equation,
                        equation,
                        equation,
                        F::MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                        F::MatchEquationSidesAreTheSame {
                        F::MatchEquationSolvesAcrossADimensionWithFaces {
                        F::MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                        F::MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                        F::MatchTypeOfAnEquationDependsOnWhatItSolves {
                        near: n,
                        near: n.map(near),
                        near: None,
                        near: None,
                        not_before,
                        not_before,
                        not_before: r.not_before(*not_before),
                        not_before: r.not_before(*not_before),
                        of,
                        of,
                        of,
                        passed_over: r.opened_and_passed_over(),
                        reason,
                        scrutinee_head,
                        scrutinee_head: value_kind(scrutinee_head),
                        solved_whole: (solved_whole.into_iter())
                        target_head,
                        target_head: value_kind(target_head),
                        ty_head,
                        ty_head: head_kind(ty_head),
                        }
                        }
                        }
                        }
                        }
                        }
                    (Some(Box::new(m::FreePart { term, by })), found)
                    // (at these two steps what is near can only be that the two sides are the same, and it is known in the first run: a fact, and a code, of its own)
                    // (its `variable` is what was chosen, again)
                    let (by, found) = r.may_compute_by(part.value);
                    let term = r.term(part.value);
                    part: Some(part), ..
                    path: path.into_iter().map(|f| r.field(f)).collect(),
                    StuckAt::ASideMayBecomeAVariable { side, could_be, .. } => {
                    StuckAt::BinderCrossing {
                    StuckAt::BinderType { not_before } => {
                    StuckAt::CrossesACube { cube, to_move, .. } => {
                    StuckAt::Field {
                    StuckAt::Field { near: Some(_), .. }
                    StuckAt::LeftOut { entry, not_before } => {
                    StuckAt::NoStep {
                    StuckAt::Stays { entry, not_before } => {
                    | StuckAt::BinderCrossing { near: Some(_), .. } => {
                    }
                    }
                    }
                    }
                    }
                    }
                    } => F::MatchEquationSolvesAFieldByWhatStandsAfterIt {
                    } => F::MatchEquationSolvesAVariableByWhatStandsAfterIt {
                    } => F::MatchNoStepSolvesTheEquation {
                    },
                    },
                    },
                ..
                .into(),
                // (which form of text the match is, `of` says)
                _ => (None, (Reason(Vec::new()), Vec::new())),
                arose,
                Arose::Opening(path) => m::Arose::Opening {
                Arose::RecNode => m::Arose::RecNode,
                Arose::Split | Arose::LocalElim | Arose::Statement => m::Arose::Case,
                at: stuck_at,
                at_a_record: at_a_record_type,
                chosen,
                constructor,
                equation,
                match stuck_at {
                solved_whole,
                StuckAt::ASideMayBecomeAVariable {
                StuckAt::NoStep { .. } => (None, r.values_stuck_on(sides)),
                }
                }
                } => {
                },
            )
            .with_related(asked)
            // (7.2b's refusal, a side that may become a variable, hands over a part: here we find why that part may compute further; and, where no step is open, on what the sides are stuck)
            let (free_part, (reason, asked)) = match &stuck_at {
            let arose = match arose {
            let chosen = chosen.map(|e| Box::new(r.entry(e)));
            let constructor = constructor.map(|c| Box::new(r.con(c)));
            let equation = r.equation(equation);
            let sides = [equation.target.value, equation.scrutinee.value];
            let Stuck {
            told.error(
            use iens::Finding as F;
            } = *stuck;
            };
            };
        _ => unreachable!("sent elsewhere"),
        Why::Stuck(stuck) => {
        }
    let Teller { mut r, of, told } = teller;
    match why {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Section 7: a stuck equation.
/// Section 7: a stuck equation. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
pub(super) fn equations<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
use crate::matter::index_equation_not_solved as iens;
use super::*;
}
