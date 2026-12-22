


                                c.at,
                                of.label.arguments as usize,
                                place,
                                r.member,
                            )
                            .collect(),
                            .constructor_pattern_at(
                            .map(|(clause, patterns)| nes::Writes { clause, patterns })
                            .map(|at| Related::Pattern { at })
                            candidates.into_iter().map(|c| r.con(c)).collect();
                            declared: Some(declared),
                            expected: r.term(left),
                            in_the_match: Some(of),
                            pattern: None,
                            reason,
                            written: counts.first().copied(),
                        (false, false) => ca::OutOfOrder::TooEarly,
                        (false, true) => ca::OutOfOrder::TooLate,
                        (r.judge)
                        (true, false) => ca::OutOfOrder::InstanceTooEarly,
                        (true, true) => ca::OutOfOrder::InstanceTooLate,
                        .into()
                        .into(),
                        all
                        all.sort_by(|a, b| a.whole().cmp(&b.whole()));
                        belong_to,
                        by: refuted_by.map(|e| r.equation(*e)),
                        case: r.case_to_write(c).case,
                        clauses: (r.clauses(clauses).into_iter().zip(counts))
                        constructor: r.con(c),
                        eft::Finding::PatternAtNoFunctionType {
                        field: r.a_label(FieldLabel::Word(field)),
                        let mut all: Vec<NamedItem> =
                        matched_at: ShownTerm::of(&matched_at),
                        module: None,
                        of,
                        private: el.fields_as_data(&private),
                        quoted,
                        reason,
                        record: Box::new(el.named_in(&r.here, &declared.name)),
                        record: el.named_in(&r.here, &declared.name),
                        spelled_alike,
                        value: Box::new(r.valued(value)),
                        }
                    (None, Some(value)) => uc::RuledOut::Decided {
                    )
                    .any(|c| r.sort_of_the_constructor(*c).is_some_and(|x| x != family)),
                    .collect()
                    .collect(),
                    .collect(),
                    .filter_map(|c| Some(r.sort(r.sort_of_the_constructor(*c)?)))
                    .into()
                    .into()
                    .into(),
                    .map(|c| mc::LeftOut {
                    .map(|c| {
                    // (a constructor has one field of a name: the type's end stopped the search)
                    // (by their whole names: scope checking lists them in the order of the `use` lines, on which no sentence should hang)
                    _ => uc::RuledOut::Refuted {
                    arity: dimensions as usize,
                    before_the_next_explicit: false,
                    candidates: {
                    clauses: r.clauses(clauses),
                    constructor: Box::new(r.con(constructor)),
                    constructors: r.constructors_of(family),
                    cube: r.cube(cube),
                    data_type: Box::new(data_type),
                    expected,
                    expected: r.term(left),
                    face: r.term(face),
                    field: r.a_label(FieldLabel::Word(field)),
                    fields,
                    fields,
                    head,
                    head,
                    head: head_kind(head),
                    implicit,
                    in_the_match: Some(of),
                    in_the_match: Some(of),
                    in_the_match: Some(of),
                    kind,
                    label: r.a_label(label),
                    let (reason, asked) = r.what_is_left_of_the_type_is_stuck_on();
                    let declared = el.record_read(record).expect("a declared record");
                    let declared = el.record_read(record).expect("a declared record");
                    let el = &*r.judge.el;
                    let el = &*r.judge.el;
                    let field = r.a_label(FieldLabel::Word(field));
                    let field = r.a_label(label);
                    matched,
                    matched,
                    matched: Box::new(r.entry(x)),
                    matched: x.map(|x| Box::new(r.entry(x))),
                    matched: x.map(|x| Box::new(r.entry(x))),
                    meant: meant.map(Box::new),
                    name: r.quoted(name),
                    name_at: name,
                    named_by: tm::FieldNamedBy::PatternOfARecord,
                    nes::Finding::MatchClausesDifferInTheirNumberOfPatterns {
                    nys::Finding::MatchCallBesideADimensionOrAnArgumentAtAPretype { of, entry }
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
                    of,
                    of: r.con(constructor),
                    place: Box::new(r.pat_place(place)),
                    places,
                    reason,
                    reason,
                    reason,
                    reason,
                    reason,
                    reason: Reason(Vec::new()),
                    reason: Reason(Vec::new()),
                    related.extend(asked);
                    scope::Finding::PatternOfARecordWithPrivateFields {
                    scope::Finding::PrivateField {
                    scrutinee: Box::new(r.valued(scrutinee)),
                    slot,
                    slot,
                    stands: match (instance, too_late) {
                    tm::Finding::FieldTwiceInAPattern { field }.into()
                    tm::Finding::PatternBindsAFieldWithImplicits { field }.into()
                    told.error(
                    types: Box::new(cwt::TheTwoTypes {
                    unreachable!("a face that is an earlier constructor's value refuses no split")
                    unreachable!("what 15.6 refuses but a proof has its entry")
                    variable,
                    wanted: wanted as usize,
                    with_a_constructor: r.clauses(with_a_constructor),
                    with_a_tuple: r.clauses(with_a_tuple),
                    with_a_variable: r.clauses(with_a_variable),
                    writes: writes as usize,
                    written: found as usize,
                    }
                    }
                    }
                    })
                    })
                    }),
                    },
                    },
                    },
                    },
                (Undesigned::BroughtInThatStays, None) => {
                (Undesigned::BroughtInThatStays, Some(entry)) => {
                (Undesigned::Proof, _) => nys::Finding::MatchProofAmongTheArguments { of }.into(),
                (with_a_constructor.iter())
                ),
                .any(|b| b.instance && b.name == name_spelled(r.judge.el.quoted_at(name)));
                .collect();
                .collect();
                .expect("an implicit field of the constructor, by its position");
                .expect("the slot at which no clause's pattern decides is one of the label's");
                .filter(|p| **p != at)
                .filter_map(|c| r.sort_of_the_constructor(*c))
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
                .into(),
                .into(),
                .iter()
                .map(|p| Related::Pattern { at: *p })
                .with_sides_as_data(Some(expected), None)
                // (14.4 refuses a split for a face that is NOT a neighbor's)
                // (the crate makes an entry for all but a proof)
                // (the crate's three makers: a case that a step refuted has the step, and no value; a clause that 4.7's row 4 dropped has the one value, and no step)
                // The clauses agree, and the declared type is too short: the fact that the elaborator tells of a clause whose patterns are all names, under its code.
                [one] => Some(crate::message::Part::from(one.spelled().to_string())),
                _ => None,
                asked: Box::new(asked(node)),
                ca::Finding::MatchImplicitFieldNamedOutOfOrder {
                case: Box::new(r.skeleton(&case, false)),
                clause: Box::new(r.clause(clause)),
                clauses
                clauses.extend(the_clauses(&with_a_variable, at));
                constructor: Box::new(r.con(constructor)),
                constructor: Box::new(r.con(constructor)),
                constructors: candidates.map(|c| r.con_in_a_pattern(c)).into(),
                cwt::Finding::MatchWrongConstructor {
                data_type: Box::new(r.sort(family)),
                data_types: (candidates.iter())
                dimensions,
                edt::Finding::MatchOnNoDataType {
                eft::Finding::ClauseBindsTooFewDimensions {
                entry: Box::new(r.entry(entry)),
                FaceKind::Coercion => m::FaceKind::Coercion,
                FaceKind::Composite => m::FaceKind::Composite,
                FaceKind::Goal => m::FaceKind::Goal,
                FaceKind::Hypothesis => m::FaceKind::Hypothesis,
                FaceKind::Neighbor(_) => {
                false => er::Finding::MatchTuplePatternAtNoRecord {
                false => mc::Finding::MatchMissingCase { of, state, cases }.into(),
                false => unsupported::Finding::MatchPatternAtAPretype { of, entry }.into(),
                fields,
                goal: r.term(goal),
                implicit_fields: r.implicit_fields_of(constructor),
                left_out: (left_out.into_iter())
                let mut clauses = the_clauses(&with_a_constructor, at);
                Misfit::Hidden(record, private) => {
                Misfit::LeftOut(field) => tm::Finding::PatternOfARecordLeavesOutAField {
                Misfit::NamesAHiddenOne(record, field) => {
                Misfit::NoSuchField(label) => tm::Finding::HasNoField {
                Misfit::TakesImplicits(field) => {
                Misfit::Twice(label) => {
                name: r.quoted(name),
                name_at: name,
                nes::Finding::MatchNotExactSplit {
                None => told.error(
                not_before: r.not_before(*not_before),
                nys::Finding::MatchSplitInsideACube {
                oc::Finding::MatchOverlap {
                of,
                of,
                of,
                of,
                of,
                of,
                of,
                of_its_block: (left_out.iter())
                r.constructor_meant(x, clauses.first()?.at, ty, matched)
                ruled_out: match (step, dropped_by.into_iter().next()) {
                scope::Finding::MatchNameBoundTwice {
                Some((declared, left)) => {
                theirs.spelled() == data_type.spelled() && theirs.whole() != data_type.whole()
                tm::Finding::ImplicitNamedAgain {
                tm::Finding::TuplePatternOfAnotherLength {
                true => er::Finding::MatchRecordsPatternAtNoRecord {
                true => mc::Finding::MatchElimWithNoCasesIsMissingACase { of, state, cases }.into(),
                true => tm::Finding::MatchPatternAtADimension { of, entry }.into(),
                written: found,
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
                }
                }
                }
                }
                }
                }
                }
                },
                },
                },
            (told.error(finding.into()).with_related(asked))
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            ..
            ..
            ..
            ..
            ..
            ..
            ..
            .error(
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .into(),
            .with_related(asked)
            .with_related(places)
            .with_related(related)
            .with_related(related)
            .with_related(related)
            .with_related(related)
            .with_related(the_clauses(&clauses, at)),
            .with_sides_as_data(Some(matched_at), actual)
            .with_sides_as_data(Some(side), None)
            // (by the declaration, and not by the text at the name's span: a host's tree may have none)
            // (the argument, and the way down into its pattern)
            // (the elaborator's own finding, which it makes of a λ's and a `let`'s pattern)
            // (the report's `actual` is given only where the sentence names exactly one data type)
            // (the type against which the pattern is held is the report's `expected`)
            // (what the second run has told of, as it came to each)
            // clauses.
            // The constructor patterns that the sentence speaks of, each where its clause writes it: a finer place than the clause (docs/elaborator/s7 §7.2, `related`). Where one is not found, the
            // The type as the text has it; which of its names the text cannot write is told after the sentence.
            // To which data types the candidates do belong: by name, and not in the order of the `use` lines that brought the candidates in; each once.
            belong_to.dedup_by(|a, b| a.whole() == b.whole());
            belong_to.sort_by(|a, b| a.whole().cmp(&b.whole()));
            ca::Finding::MatchConstructorArity {
            ca::Finding::MatchNoSuchImplicitField {
            candidates,
            case,
            ci::Finding::MatchConstructorOfTwoTypes {
            clause,
            clauses,
            clauses,
            clauses, mut names, ..
            constructor,
            constructor,
            constructor, field, ..
            constructor, name, ..
            counts,
            cube,
            declared,
            dimensions,
            dimensions,
            dropped_by,
            et::Finding::MatchGoalIsAPretype {
            face,
            family,
            fields,
            fields,
            found,
            found,
            head,
            iens::Finding::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
            kind,
            labeled,
            left,
            let (matched, head) = (x.map(|x| Box::new(r.entry(x))), head_kind(head));
            let (matched_at, listed) = (r.judge.el).show_val_metas(&r.here, r.judge.st, &ty);
            let (of, reason) = (r.term(slot.ty), Reason(Vec::new()));
            let (reason, asked) = r.stuck_on(head, scrutinee.ty);
            let (reason, asked) = r.stuck_on(head, slot.ty);
            let (reason, places) = r.judge.el.whose(&listed).into_reason();
            let a_dimension = matches!(entry.kind, EntryKind::Cube);
            let actual = match &belong_to[..] {
            let cases = std::mem::take(&mut r.judge.missing);
            let clause = Box::new(r.clause(clause));
            let data_type = r.sort(family);
            let declared = (declared.get(field).and_then(Option::as_ref))
            let declared = r.implicit_binders(constructor);
            let entry = Box::new(r.entry(entry));
            let entry = entry.map(|e| Box::new(r.entry(e)));
            let expected = r.term(slot.ty);
            let expected = slot.ty.part();
            let fields = r.judge.el.fields_as_data(&fields);
            let finding = match labeled {
            let implicit = r.judge.el.named_implicit(declared);
            let instance = (r.implicit_binders(constructor).iter().flatten())
            let kind = match kind {
            let listed = r.as_the_match_knows_them(&listed);
            let meant = (names.into_iter()).find_map(|(x, ty, matched)| {
            let mut belong_to: Vec<NamedItem> = theirs.iter().map(|s| r.sort(*s)).collect();
            let mut related = the_clauses(&clauses, at);
            let mut theirs: Vec<SortRef> = (candidates.iter())
            let named = named.map(|h| Box::new(r.pat_var(h, place)));
            let patterns: Option<Vec<Related>> = r.not_exact_at.as_ref().and_then(|place| {
            let place = (r.not_exact_at.take())
            let quoted = *matched_at.print() != *data_type.spelled();
            let related = patterns.unwrap_or_else(|| {
            let related = places
            let related = the_clauses(&clauses, at);
            let side = expected.part();
            let slot = Box::new(r.valued(slot));
            let slot = Box::new(r.valued(slot));
            let spelled_alike = (belong_to.iter()).any(|theirs| {
            let state = r.entries(state);
            let variable = Box::new(r.pat_var(variable, places.first().copied().unwrap_or(at)));
            match declared {
            mc::Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
            misfit,
            name,
            names.sort_by_key(|(.., matched)| !matched);
            refuted_by,
            slot,
            slot,
            slot,
            step,
            theirs.dedup();
            told.error(
            told.error(
            told.error(
            told.error(
            told.error(
            told.error(
            told.error(
            told.error(
            told.error(
            told.error(match (what, entry) {
            told.error(match a_dimension {
            told.error(match absurd {
            told.error(match misfit {
            told.error(scope::Finding::MatchHypothesisNamedInAClause { of, named }.into())
            told.error(tm::Finding::MatchConstructorPatternAtADecidedValue { of, slot }.into())
            told.error(uc::Finding::MatchClauseCoversNothing { of, clause }.into())
            too_late,
            ty,
            uc::Finding::MatchUnreachableClause {
            wanted,
            with_a_constructor,
            with_a_tuple,
            with_a_variable,
            writes,
            x,
            x,
            x,
            x, scrutinee, head, ..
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
            })
            })
            });
            });
            });
            });
            };
            };
            };
        ))
        ),
        ),
        ),
        ),
        ),
        ),
        .with_related(the_clauses(&[clause], at)),
        // (the elaborator's own finding, which says of its `of`: "the function or constructor whose implicit it is")
        // (the elaborator's own findings, which it makes of a λ's and a `let`'s pattern)
        _ => unreachable!("sent elsewhere"),
        Why::Arity {
        Why::CaseLeftOut { family, left_out } => told.error(
        Why::ConstructorArity {
        Why::ConstructorOfTwoTypes { candidates, .. } => told.error(
        Why::CoversNothing { clause } => {
        Why::ExpectedRecord {
        Why::FieldNamedAgain {
        Why::GoalIsAPretype { goal, node } => told.error(
        Why::Inaccessible { slot, .. } => {
        Why::LabelsDoNotFit {
        Why::MissingCase { state, absurd } => {
        Why::NamedOutOfOrder {
        Why::NonLinear { variable, places } => {
        Why::NoSuchField {
        Why::NotData {
        Why::NotDesigned { entry, what } => {
        Why::NotExactSplit {
        Why::Overlap {
        Why::PatternAtAPretype { entry, .. } => {
        Why::Scope { named, place } => {
        Why::SplitInsideACube {
        Why::StaysOver { entry, not_before } => told.error(
        Why::TooFewDimensions {
        Why::TupleArity {
        Why::Unreachable {
        Why::WrongConstructor {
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
        }
        }
        }
        }
        }
        } => (told.error(
        } => told
        } => told.error(
        } => told.error(
        } => {
        } => {
        } => {
        } => {
        } => {
        } => {
        } => {
        } => {
        } => {
        } => {
        } => {
    cannot_infer as ci, constructor_arity as ca, constructor_of_wrong_type as cwt,
    expected_data_type as edt, expected_function_type as eft, expected_record as er,
    expected_type as et, index_equation_not_solved as iens, missing_cases as mc,
    let at = told.at;
    let Teller { mut r, of, told } = teller;
    match why {
    not_exact_split as nes, not_yet_supported as nys, overlapping_clauses as oc, scope,
    type_mismatch as tm, unreachable_clause as uc, unsupported,
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Sections 4, 5, 8, 14 and 15: the tree, a split, an opening.
/// Sections 4, 5, 8, 14 and 15: the tree, a split, an opening. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
pub(super) fn tree<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
use antt_matches::why::Misfit;
use crate::matter::{
use crate::token::name_spelled;
use super::*;
}
};
