








                                compared,
                                members: members_named.clone(),
                                of: of.clone(),
                                parted: cut.clone(),
                                variables: variables.clone(),
                            .into(),
                            entry,
                            members: members_named,
                            nys::Finding::MatchMutualFunctionsDifferInParameters {
                            of,
                            variables,
                            }
                        )
                        ..
                        .and_then(|caller| cut_before(&r, call.of.0 as usize, caller)),
                        .expect("a member of the block that is refused"),
                        .filter(|_| all.iter().all(|g| has_dimensions(&g))),
                        .first()
                        .into(),
                        [SideIs::OfOneMember, SideIs::OfAnotherMember],
                        argument: place.column as u32 + 1,
                        at,
                        bar: bar(why),
                        call,
                        cannot_be_shared,
                        closed_by: closed_by(by),
                        compared,
                        con: PatHead::Con(all),
                        differs,
                        false,
                        first: Box::new(named(first)),
                        function: named(differs),
                        head: head_kind(head),
                        head: head_kind(head),
                        index: position + 1,
                        members: members_named,
                        members: members_named,
                        members: members_named,
                        nys::Finding::MatchMutualFunctionHasADimensionOrAnArgumentAtAPretype {
                        of,
                        of,
                        of,
                        of,
                        parted: apart_from_the_first(differs.0 as usize),
                        parted: r.member.and_then(apart_from_the_first),
                        position: position + 1,
                        repeats_at: to_write_out,
                        rest: r.term(rest),
                        told.error(
                        ty: r.term(ty),
                        type_at: type_at.clone(),
                        variables,
                        variables,
                        variables,
                        }
                    (el.seen.data_read(c.data)).is_some_and(|data| data.con(c).dims > 0)
                    (Reason(Vec::new()), Vec::new()),
                    )
                    );
                    .and_then(|k| names.get(k).cloned())
                    .collect(),
                    .expect("a member of the block that is refused")
                    .into(),
                    .into(),
                    .into(),
                    .into(),
                    .into(),
                    .map(|Barred { place, bar: why }| m::Barred {
                    .with_sides(Some(text.second.clone()), Some(text.first.clone()))
                    // (an explicit argument that is left out reads as `Other`)
                    _ => None,
                    argument: place.argument,
                    at_a_pretype,
                    barred_by: column.barred_by.map(|call| r.call(call)),
                    blank,
                    bound_by_a_local_elim,
                    by_an_outer_recursion: above,
                    call: *r.call(pulls.call),
                    call: call.clone(),
                    call: r.call(call),
                    call: r.call(call),
                    caller: member_named(&r, pulls.caller)
                    candidate: r.entry(candidate),
                    cannot_be_shared,
                    compared,
                    crate::scope::ClauseLhs::Alias => None,
                    crate::scope::ClauseLhs::Patterns { pats, .. } => Some(pats),
                    cut_at(&r, &calls).filter(|_| both.count() == 1)
                    cut_at(&r, &never).filter(|_| never[0])
                    descends: pulls.descends.into_iter().map(across).collect(),
                    does: descent(column.does),
                    goal,
                    goal,
                    has_no_argument,
                    head: head_kind(head),
                    head: head_kind(head),
                    lacks,
                    Lacks::AtNoDataType {
                    Lacks::None {
                    Lacks::OfABinderSort { sort },
                    left_out,
                    let [calls, called] = [false, true].map(|b| reached(&r, member.0 as usize, b));
                    let both = calls.iter().zip(called).filter(|(a, b)| **a && *b);
                    let cut = apart_from_the_first(member.0 as usize);
                    let entry = Box::new(r.entry(entry));
                    let explicit = |a| matches!(a, &antt_matches::text::CallArg::Other);
                    let never = Vec::from_iter(reached(&r, member, true).iter().map(|it| !it));
                    let text = r.compared_of_the_text(
                    ns::Finding::MatchEquationOfACallFails {
                    nys::Finding::MatchMutualFunctionsDifferInLevelArguments {
                    nys::Finding::MatchMutualFunctionsDifferInTheKindOfAParameter {
                    nys::Finding::MatchMutualFunctionsRecurseOnUnrelatedTypes {
                    of,
                    of,
                    of,
                    of,
                    of: of.clone(),
                    of_a_sibling,
                    of_a_sibling: pulls.caller != pulls.call.of,
                    parted: (r.member.filter(|_| of_a_sibling))
                    parted: cut_before(&r, pulls.call.of.0 as usize, pulls.caller.0 as usize),
                    passed: passed_over,
                    PassedWhy::NoBelow(by) => m::PassedWhy::NoBelow {
                    PassedWhy::NoHeadForm => m::PassedWhy::NoHeadForm,
                    Pat::Con {
                    path_constructor,
                    place: r.pat_place(column.place),
                    places: columns,
                    position,
                    r.closed_by_its_reason(&text, |compared| {
                    r.stuck_on(head, rest),
                    r.stuck_on(head, ty),
                    reason,
                    reason,
                    reason,
                    super::super::scan::pat_walk(p)
                    tm::Finding::MutualFunctionsInDifferentUniverses {
                    told.error(
                    value: Box::new(r.valued(value)),
                    why,
                    within: place.path.clone(),
                    written.iter().all(Option::is_none) && it.args.iter().any(explicit)
                    }
                    }
                    }
                    }
                    }
                    } => all
                    })
                    })
                    },
                    },
                    },
                (
                (members.iter().position(|m| *m == f))
                )
                )
                ),
                ),
                ),
                ),
                ),
                ),
                .collect();
                .collect();
                .collect();
                .filter(|it| it.span.start <= call.at.start && call.at.end <= it.span.end)
                .filter_map(|clause| match &clause.lhs {
                .filter_map(|f| member_named(&r, *f))
                .find(|((it, _), _)| it.at == call.at)
                .find_map(|p| match p {
                .flat_map(|(ArgPat::Explicit(p) | ArgPat::Named(_, p))| {
                .flat_map(|member| member.of.calls.iter().zip(&member.of.written))
                .flatten()
                .into(),
                .into(),
                .into(),
                .into(),
                .is_some_and(|((it, _), written)| {
                .map(|column: Column<K>| m::Column {
                .map(|g| Box::new(el.named_bare(el.seen.row(*g).name, None)));
                .map(|pulls: Pulls<K>| m::Pulls {
                // (A finding that stood before this compiler, with the fields that it had.)
                [SideIs::OfTheCall, SideIs::OfTheHypothesis],
                _ => false,
                a_variable_at: r.subtype_of_the_variable(leaf.value).map(Box::new),
                argument: column + 1,
                at,
                barred: (barred.into_iter())
                call: r.call(call),
                call: r.call(call),
                call: r.call(call),
                called,
                calls,
                closed_by: closed_by(by),
                crate::elab::shows::KernelRef::Con(c) => {
                cut_before(&r, member, 0).or_else(|| {
                data_type: Box::new(r.sort(family)),
                depth,
                differs,
                eft::Finding::MatchGoalHasNoArgumentToMatchOn {
                eft::Finding::MatchGoalIsNoFunction {
                entry: Box::new(r.entry(entry)),
                er::Finding::MatchArgumentOfACallIsAtNoRecordType {
                field: Box::new(r.field_beside(field, named, at)),
                field: Box::new(r.field_beside(field, named, at)),
                field: Box::new(r.valued(field)),
                from: pair.from.column as u32 + 1,
                from_barred: pair.from_barred.map(bar),
                function: member_named(&r, member).expect("a member of the block that is refused"),
                generalizes_from: Box::new(r.entry(first_of_the_reach)),
                generalizes_from: Box::new(r.entry(first_of_the_reach)),
                holds: Box::new(r.valued(leaf)),
                let (of, call, to_write_out) = (of.clone(), call.clone(), to_write_out.clone());
                let finding = ns::Finding::MatchCallChangesAnArgumentThatTheRecursionKeeps {
                let why = match why {
                MutualWhy::LevelArguments => told.error(
                MutualWhy::ParameterKinds {
                MutualWhy::Parameters(differs, member) => {
                MutualWhy::Signature => told.error(
                MutualWhy::Stays(entry) => {
                MutualWhy::Universes { differs, first } => told.error(
                named: Box::new(r.pat_var(named, at)),
                named: Box::new(r.pat_var(named, at)),
                named: Box::new(r.pat_var(named, pattern)),
                NoArgument::AtNoDataType { ty, head } => (
                NoArgument::Cofibration => of_a_sort(BinderSort::Cofibrations),
                NoArgument::Dimension => of_a_sort(BinderSort::Interval),
                NoArgument::None { rest, head } => (
                NoArgument::Proof => of_a_sort(BinderSort::Proofs),
                not_before: r.not_before(*not_before),
                ns::Finding::MatchNotStructural {
                of,
                of,
                of,
                of,
                of,
                of,
                of,
                of,
                of,
                of,
                parameter: parameter + 1,
                parted: {
                passed_over.push(m::Passed {
                pattern,
                pattern,
                place: Box::new(r.pat_place(path)),
                place: Box::new(r.target_place(path)),
                r.call(call),
                recursed_on: Box::new(r.entry(y)),
                recursed_on: Box::new(r.entry(y)),
                recursed_on: Box::new(r.entry(y)),
                starts_there_for: r.reach_start(starts_there_for),
                starts_there_for: r.reach_start(starts_there_for),
                to: pair.to + 1,
                to_barred: pair.to_barred.map(bar),
                to_write_out.into_iter().map(|k| k + 1).collect(),
                told.error(
                told.error(finding.into())
                type_at.is_some(),
                value: Box::new(r.valued(value)),
                wanted: Box::new(r.con(wanted)),
                wanted: r.term(wanted),
                }
                }
                }
                }
                }
                }
                }
                } => told.error(
                })
                })
                })
                })
                })
                })
                });
                });
                },
                };
                };
            )
            )
            )
            )
            );
            );
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .with_related(asked)
            .with_related(asked)
            .with_related(asked)
            .with_sides_as_data(Some(expected), None)
            .with_sides_as_data(Some(expected), None)
            // (it goes first with what it calls, or last with what calls it)
            // (the function in whose clauses the refusal lies is the caller: the refusal stands at the call)
            // (what the context supplies is the report's `expected`)
            // a member of the block by its number
            above,
            barred,
            blank,
            bound_by_a_local_elim,
            ca::Finding::MatchHypothesisOfNoRecursiveField {
            call,
            call,
            call,
            call,
            call,
            call,
            called,
            calls,
            ci::Finding::MatchBlankOfAHypothesisUndecided {
            closed_by: by,
            column,
            columns,
            depth,
            differs,
            differs,
            entry,
            false => next[caller] = callees,
            false => Vec::from_iter(member.of.calls.iter().map(|(call, _)| call.of.0 as usize)),
            family,
            field,
            first_of_the_reach,
            first_of_the_reach,
            for Passed { candidate, why } in passed {
            left.push(f);
            let (call, to_write_out): (_, Vec<u32>) = (
            let (lacks, (reason, asked)) = match lacks {
            let (of, members_named) = (of.clone(), names.clone());
            let (reason, asked) = r.stuck_on(head, goal);
            let (reason, asked) = r.stuck_on(head, value.ty);
            let across = |pair: Across<K>| m::Across {
            let apart_from_the_first = |member: usize| {
            let at_a_pretype = differs.parts().2.is_some_and(|ty| r.is_a_pretype(ty));
            let call = r.call(call);
            let calls = (calls.into_iter())
            let columns = (columns.into_iter())
            let el = &r.judge.el;
            let expected = goal.part();
            let expected = goal.part();
            let goal = r.term(goal);
            let goal = r.term(goal);
            let has_dimensions = |g: &&crate::ast::GlobalId| match el.seen.row(**g).kernel {
            let has_no_argument = (r.judge.members.iter())
            let left_out = r.leaves_out(&call, place.column as u32);
            let mut passed_over = Vec::new();
            let named = |f: FunctionId| {
            let names: Vec<NamedItem> = (members.iter())
            let of_a_sibling = r.member.is_some_and(|caller| caller != call.of.0 as usize);
            let of_a_sort = |sort| {
            let path_constructor = (r.judge.members.iter().flat_map(|member| member.clauses))
            let place = r.pat_place(place);
            let text = r.compared_of_the_text(
            let text = r.compared_of_the_text(differs, true, at, [SideIs::Found, SideIs::Expected]);
            let type_at = type_at.map(|place| Box::new(r.pat_place(place)));
            let variables = r.entries(variables);
            match which {
            member,
            members,
            not_before,
            ns::Finding::MatchCallLacksTheConstructorOfThePattern {
            ns::Finding::MatchCallTooDeepForItsType {
            ns::Finding::MatchHypothesisWhereNoMotiveIsWritten {
            ns::Finding::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable {
            ns::Finding::MatchParameterDependsOnWhatTheRecursionGeneralizes {
            ns::Finding::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            nys::Finding::MatchMutualFunctionHasNoArgumentToRecurseOn {
            parameter,
            passed,
            path,
            pattern,
            place,
            position,
            r.closed_by_its_reason(&text, |compared| {
            r.closed_by_its_reason(&text, |compared| {
            scope::Finding::MatchHypothesisOnANestedPattern {
            starts_there_for,
            starts_there_for,
            to_write_out,
            todo.extend(next[f].iter().map(|g| (*g, false)));
            todo.push((f, true));
            told.error(
            told.error(
            told.error(
            told.error(
            told.error(ns::Finding::MatchNoChoiceOfArgumentsServesTheCalls { of, calls }.into())
            true => callees.iter().for_each(|callee| next[*callee].push(caller)),
            true => Vec::from_iter(0..members.len()),
            type_at,
            use crate::matter::clauses::BinderSort;
            use eft::NoArgumentToMatchOn as Lacks;
            value,
            variables,
            wanted,
            wanted,
            which,
            y,
            y,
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
            })
            };
            };
            };
            };
            };
            };
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        _ => unreachable!("sent elsewhere"),
        if done {
        let callees = match member.ast.has_a_hole() {
        match back {
        parts[usize::from(first[f])].extend(member_named(r, FunctionId(f as u32)));
        Why::ArgumentOfACallAtNoRecord { call, value, head } => {
        Why::CallDiffers {
        Why::CallHasNoHead {
        Why::CallsEquationFails {
        Why::GoalHasNoArgument { goal, lacks } => {
        Why::GoalIsNoFunction { goal, head } => {
        Why::HypothesisBlank {
        Why::HypothesisOfNoRecursiveField { named, field } => told.error(
        Why::HypothesisOnANestedPattern { named, pattern } => told.error(
        Why::HypothesisWhereNoMotiveIsWritten { named, field } => told.error(
        Why::IndexLeaf { y, path, leaf } => told.error(
        Why::MutualBlock {
        Why::NoBelow {
        Why::NoChoiceServes { calls } => {
        Why::NoExpectedType => told.error(ci::Finding::MatchNoExpectedType { of }.into()),
        Why::NoRecursionVariable {
        Why::NotStructural {
        Why::ParametersInTheReach {
        Why::ReachNotMovable {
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
        } => told.error(
        } => told.error(
        } => told.error(
        } => told.error(
        } => told.error(
        } => told.error(
        } => {
        } => {
        } => {
        } => {
        } else if !std::mem::replace(&mut met[f], true) {
        };
    (!first.is_empty() && !then.is_empty()).then(|| Box::new(m::Cut { first, then }))
    // (Kosaraju: each walk back is one cycle of calls, or one function, and callers come first)
    cannot_infer as ci, constructor_arity as ca, expected_function_type as eft,
    cut_at(r, &first).filter(|_| !first[caller])
    cycles.iter_mut().for_each(|cycle| cycle.sort_unstable());
    expected_record as er, not_structural as ns, not_yet_supported as nys, scope,
    for (caller, member) in members.iter().enumerate() {
    for f in cycles.into_iter().rev().flatten() {
    led_to(&calls(r, back), from, &mut met);
    left
    let ([forth, back], mut met) = ([false, true].map(|b| calls(r, b)), vec![false; first.len()]);
    let (mut left, mut todo) = (Vec::new(), vec![(from, false)]);
    let [then, first] = parts;
    let at = told.at;
    let first = reached(r, callee, false);
    let left = Vec::from_iter((0..first.len()).flat_map(|f| led_to(&forth, f, &mut met)));
    let members = &r.judge.members;
    let mut cycles = Vec::from_iter(left.iter().rev().map(|f| led_to(&back, *f, &mut met)));
    let mut met = vec![false; r.judge.members.len()];
    let mut next = vec![Vec::new(); members.len()];
    let mut parts = [Vec::new(), Vec::new()];
    let name = r.spelled(r.judge.el.name(token));
    let Teller { mut r, of, told } = teller;
    let token = r.judge.members.get(f.0 as usize)?.of.name;
    let whole = r.judge.el.whole_name_at(token);
    match why {
    met
    met.fill(false);
    next
    Some(r.judge.el.named_bare(&name, Some(&whole)))
    type_mismatch as tm,
    while let Some((f, done)) = todo.pop() {
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Sections 11 and 12: recursion, and the local `elim`.
/// A function of the `mutual` block that is compiled, by its number. (A block stands among a module's own declarations, never under a `where`: so its functions are items of the module, and have
/// Of each function of the block, those that it calls; `back`: those that call it. A hole may come to call any.
/// Of each function of the block, whether `from` calls it, directly or through others, or is it. `back`: whether it calls `from`.
/// Sections 11 and 12: recursion, and the local `elim`. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
/// The cut that puts `callee` and all that it calls first, if `caller` is not among them.
/// The cut with those functions first, unless that is none or all of them.
/// What `next` leads to from `from`, itself included, but for what was `met` before: each after all that it leads to, if that does not lead back.
/// whole names.)
fn calls(r: &Reads<'_, '_, '_, '_, '_>, back: bool) -> Vec<Vec<usize>> {
fn cut_at(r: &Reads<'_, '_, '_, '_, '_>, first: &[bool]) -> Option<Box<m::Cut>> {
fn cut_before(r: &Reads<'_, '_, '_, '_, '_>, callee: usize, caller: usize) -> Option<Box<m::Cut>> {
fn led_to(next: &[Vec<usize>], from: usize, met: &mut [bool]) -> Vec<usize> {
fn member_named(r: &Reads<'_, '_, '_, '_, '_>, f: FunctionId) -> Option<NamedItem> {
fn reached(r: &Reads<'_, '_, '_, '_, '_>, from: usize, back: bool) -> Vec<bool> {
pub(super) fn recursion<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
use crate::ast::{ArgPat, Pat, PatHead};
use crate::matter::{
use super::*;
}
}
}
}
}
}
}
};
