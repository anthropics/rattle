// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sections 4, 5, 8, 14 and 15: the tree, a split, an opening.

use super::*;
use crate::matter::{
    cannot_infer as ci, constructor_arity as ca, constructor_of_wrong_type as cwt,
    expected_data_type as edt, expected_function_type as eft, expected_record as er,
    expected_type as et, index_equation_not_solved as iens, missing_cases as mc,
    not_exact_split as nes, not_yet_supported as nys, overlapping_clauses as oc, scope,
    type_mismatch as tm, unreachable_clause as uc, unsupported,
};
use crate::token::name_spelled;
use antt_matches::why::Misfit;

/// Sections 4, 5, 8, 14 and 15: the tree, a split, an opening. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
pub(super) fn tree<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
    let Teller { mut r, of, told } = teller;
    let at = told.at;
    match why {
        Why::Arity {
            clauses,
            counts,
            declared,
        } => {
            let mut related = the_clauses(&clauses, at);
            match declared {
                None => told.error(
                    nes::Finding::MatchClausesDifferInTheirNumberOfPatterns {
                        of,
                        clauses: (r.clauses(clauses).into_iter().zip(counts))
                            .map(|(clause, patterns)| nes::Writes { clause, patterns })
                            .collect(),
                    }
                    .into(),
                ),
                // The clauses agree, and the declared type is too short: the fact that the elaborator tells of a clause whose patterns are all names, under its code.
                Some((declared, left)) => {
                    let (reason, asked) = r.what_is_left_of_the_type_is_stuck_on();
                    related.extend(asked);
                    told.error(
                        eft::Finding::PatternAtNoFunctionType {
                            pattern: None,
                            expected: r.term(left),
                            reason,
                            in_the_match: Some(of),
                            written: counts.first().copied(),
                            declared: Some(declared),
                        }
                        .into(),
                    )
                }
            }
            .with_related(related)
        }
        Why::TooFewDimensions {
            clauses,
            writes,
            dimensions,
            left,
        } => told
            .error(
                eft::Finding::ClauseBindsTooFewDimensions {
                    writes: writes as usize,
                    arity: dimensions as usize,
                    expected: r.term(left),
                    reason: Reason(Vec::new()),
                    in_the_match: Some(of),
                }
                .into(),
            )
            .with_related(the_clauses(&clauses, at)),
        Why::NonLinear { variable, places } => {
            let variable = Box::new(r.pat_var(variable, places.first().copied().unwrap_or(at)));
            let related = places
                .iter()
                .filter(|p| **p != at)
                .map(|p| Related::Pattern { at: *p })
                .collect();
            told.error(
                scope::Finding::MatchNameBoundTwice {
                    of,
                    variable,
                    places,
                }
                .into(),
            )
            .with_related(related)
        }
        Why::Scope { named, place } => {
            let named = named.map(|h| Box::new(r.pat_var(h, place)));
            told.error(scope::Finding::MatchHypothesisNamedInAClause { of, named }.into())
        }
        Why::Overlap {
            clauses, mut names, ..
        } => {
            let related = the_clauses(&clauses, at);
            names.sort_by_key(|(.., matched)| !matched);
            let meant = (names.into_iter()).find_map(|(x, ty, matched)| {
                r.constructor_meant(x, clauses.first()?.at, ty, matched)
            });
            told.error(
                oc::Finding::MatchOverlap {
                    of,
                    clauses: r.clauses(clauses),
                    meant: meant.map(Box::new),
                }
                .into(),
            )
            .with_related(related)
        }
        Why::CoversNothing { clause } => {
            let clause = Box::new(r.clause(clause));
            told.error(uc::Finding::MatchClauseCoversNothing { of, clause }.into())
        }
        Why::NotExactSplit {
            with_a_constructor,
            with_a_variable,
            with_a_tuple,
            ..
        } => {
            // The constructor patterns that the sentence speaks of, each where its clause writes it: a finer place than the clause (docs/elaborator/s7 §7.2, `related`). Where one is not found, the
            // clauses.
            let patterns: Option<Vec<Related>> = r.not_exact_at.as_ref().and_then(|place| {
                (with_a_constructor.iter())
                    .map(|c| {
                        (r.judge)
                            .constructor_pattern_at(
                                r.member,
                                of.label.arguments as usize,
                                c.at,
                                place,
                            )
                            .map(|at| Related::Pattern { at })
                    })
                    .collect()
            });
            let related = patterns.unwrap_or_else(|| {
                let mut clauses = the_clauses(&with_a_constructor, at);
                clauses.extend(the_clauses(&with_a_variable, at));
                clauses
            });
            // (the argument, and the way down into its pattern)
            let place = (r.not_exact_at.take())
                .expect("the slot at which no clause's pattern decides is one of the label's");
            told.error(
                nes::Finding::MatchNotExactSplit {
                    of,
                    place: Box::new(r.pat_place(place)),
                    with_a_constructor: r.clauses(with_a_constructor),
                    with_a_variable: r.clauses(with_a_variable),
                    with_a_tuple: r.clauses(with_a_tuple),
                }
                .into(),
            )
            .with_related(related)
        }
        Why::WrongConstructor {
            candidates,
            family,
            ty,
            ..
        } => {
            let data_type = r.sort(family);
            // The type as the text has it; which of its names the text cannot write is told after the sentence.
            let (matched_at, listed) = (r.judge.el).show_val_metas(&r.here, r.judge.st, &ty);
            let listed = r.as_the_match_knows_them(&listed);
            let (reason, places) = r.judge.el.whose(&listed).into_reason();
            // To which data types the candidates do belong: by name, and not in the order of the `use` lines that brought the candidates in; each once.
            let mut theirs: Vec<SortRef> = (candidates.iter())
                .filter_map(|c| r.sort_of_the_constructor(*c))
                .collect();
            theirs.dedup();
            let mut belong_to: Vec<NamedItem> = theirs.iter().map(|s| r.sort(*s)).collect();
            belong_to.sort_by(|a, b| a.whole().cmp(&b.whole()));
            belong_to.dedup_by(|a, b| a.whole() == b.whole());
            let spelled_alike = (belong_to.iter()).any(|theirs| {
                theirs.spelled() == data_type.spelled() && theirs.whole() != data_type.whole()
            });
            // (the report's `actual` is given only where the sentence names exactly one data type)
            let actual = match &belong_to[..] {
                [one] => Some(crate::message::Part::from(one.spelled().to_string())),
                _ => None,
            };
            let quoted = *matched_at.print() != *data_type.spelled();
            told.error(
                cwt::Finding::MatchWrongConstructor {
                    of,
                    // (by their whole names: scope checking lists them in the order of the `use` lines, on which no sentence should hang)
                    candidates: {
                        let mut all: Vec<NamedItem> =
                            candidates.into_iter().map(|c| r.con(c)).collect();
                        all.sort_by(|a, b| a.whole().cmp(&b.whole()));
                        all
                    },
                    data_type: Box::new(data_type),
                    constructors: r.constructors_of(family),
                    types: Box::new(cwt::TheTwoTypes {
                        matched_at: ShownTerm::of(&matched_at),
                        quoted,
                        belong_to,
                        spelled_alike,
                        reason,
                    }),
                }
                .into(),
            )
            .with_related(places)
            .with_sides_as_data(Some(matched_at), actual)
        }
        Why::ConstructorArity {
            constructor,
            found,
            fields,
            dimensions,
            ..
        } => told.error(
            ca::Finding::MatchConstructorArity {
                of,
                constructor: Box::new(r.con(constructor)),
                written: found,
                fields,
                dimensions,
            }
            .into(),
        ),
        Why::NoSuchField {
            constructor, name, ..
        } => told.error(
            ca::Finding::MatchNoSuchImplicitField {
                of,
                constructor: Box::new(r.con(constructor)),
                name: r.quoted(name),
                name_at: name,
                implicit_fields: r.implicit_fields_of(constructor),
            }
            .into(),
        ),
        // (the elaborator's own finding, which says of its `of`: "the function or constructor whose implicit it is")
        Why::FieldNamedAgain {
            constructor, field, ..
        } => {
            // (by the declaration, and not by the text at the name's span: a host's tree may have none)
            let declared = r.implicit_binders(constructor);
            let declared = (declared.get(field).and_then(Option::as_ref))
                .expect("an implicit field of the constructor, by its position");
            let implicit = r.judge.el.named_implicit(declared);
            told.error(
                tm::Finding::ImplicitNamedAgain {
                    implicit,
                    of: r.con(constructor),
                    // (a constructor has one field of a name: the type's end stopped the search)
                    before_the_next_explicit: false,
                    in_the_match: Some(of),
                }
                .into(),
            )
        }
        Why::NamedOutOfOrder {
            constructor,
            name,
            too_late,
            ..
        } => {
            let instance = (r.implicit_binders(constructor).iter().flatten())
                .any(|b| b.instance && b.name == name_spelled(r.judge.el.quoted_at(name)));
            told.error(
                ca::Finding::MatchImplicitFieldNamedOutOfOrder {
