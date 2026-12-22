


                                decided_by,
                                reason,
                                reason: reason.clone(),
                                shown_as,
                                undetermined: r.judge.el.undetermined_as_data(meta),
                            Box::new(ci::WaitedFor {
                            Box::new(ci::WaitedForALevel {
                            let (shown_as, decided_by) = r.judge.el.undetermined_level_as_data(p);
                            })
                            })
                        .show_two_vals_metas_capped(&r.here, r.judge.st, ty, &found, &wanted);
                        // (It also notes where the metavariable stands behind a comparison that has FAILED.)
                        asked: Box::new(asked(by)),
                        clause: clause.clone(),
                        compared,
                        compared,
                        copied_by: copy_of,
                        cube,
                        entries,
                        face,
                        found,
                        found: ShownTerm::try_of(&text.first)?,
                        hypotheses,
                        in_an_elim,
                        in_antts_notation,
                        level: level.map(|p| {
                        of,
                        of,
                        of: of.clone(),
                        open: meta.map(|meta| {
                        over: over.clone(),
                        required: ShownTerm::try_of(&text.second)?,
                        required: wanted,
                        under_equations,
                        values,
                        }),
                        }),
                    (false, false) => Some(bm::Plainly::Differ {
                    (false, false) if undeclared => None,
                    (false, true) => None,
                    (ShownTerm::of(&found), ShownTerm::of(&wanted), unlike)
                    (true, _) => Some(bm::Plainly::PrintedAlike { both: found }),
                    .into(),
                    .into(),
                    .into(),
                    .looked_into_in_an_elim(open, whole.value, by)
                    .map(Box::new),
                    // (a value that names what nobody declared cannot be written at all: it is no plain term)
                    // (of the value that is required: it is the one that a reader would write)
                    asked: by.map(|by| Box::new(asked(by))),
                    bm::Finding::MatchFaceNotMet {
                    ci::Finding::MatchNeedsWhatIsStillOpen {
                    cnc::Finding::MatchClauseDoesNotHoldByComputation {
                    compared: r.compared(differs, false),
                    compared: r.compared(differs, false),
                    copy_of,
                    copy_of.clone(),
                    cube,
                    cube.clone(),
                    data_type: Box::new(r.sort(family)),
                    entries.clone(),
                    face,
                    face.clone(),
                    hypotheses.clone(),
                    kind,
                    let [(found, _), (wanted, of_the_print)] = (r.judge.el)
                    let by_clauses = matches!(of.written_as, m::Form::Clauses);
                    let unlike = r.printed_unlike_source(&of_the_print, by_clauses);
                    matter::begin_with_where_the_values_differ(message, &text.first, &text.second);
                    moved,
                    name: name.map(|x| Box::new(r.pat_var(x, at))),
                    names: Box::new(r.entry_of(names)),
                    of,
                    of,
                    of,
                    of,
                    of,
                    of.clone(),
                    plainly,
                    proofs,
                    Some(matter::Added::WhereTheValuesDiffer {
                    under_equations.clone(),
                    value: Box::new(r.valued(value)),
                    wanted: r.derived(wanted),
                    witness: Box::new(r.valued(witness)),
                    }
                    }
                    }
                    })
                    }),
                && !(r.judge.local.as_deref()).is_some_and(|cases| cases.with_a_motive)
                && matches!(cube, CubeOrigin::Constructor(c) if indexed(c));
                && matches!(kind, FaceKind::Composite | FaceKind::Coercion)
                &name,
                (left, right, Some(ty)),
                (m::Form::LocalElim, Some(open), Some(whole)) => r
                (None, None) => None,
                (None, None) => refusal,
                (None, Some(level)) => refusal.about_a_level(level),
                (None, Some(whole)) => r.first_open_in(whole.value),
                (Some(meta), _) => refusal.about(meta),
                (Some(meta), _) => Some(crate::elab::shows::meta::Undetermined::Meta(meta)),
                )
                )
                )
                );
                ..ShownMetas::default()
                .error(
                .flatten()
                .into()
                .into()
                .into()
                .into()
                .into()
                .map(|(found, wanted)| {
                .then(|| r.with_the_equations_proved((found, wanted)))
                .with_related(places);
                .with_sides_as_data(Some(text.second.clone()), Some(text.first.clone()))
                [SideIs::LeftHandSide, SideIs::RightHandSide],
                _ => None,
                asked: Box::new(asked(by)),
                asked: by,
                asked: by.map(|by| Box::new(asked(by))),
                at,
                at,
                before,
                before: Box::new(r.entry_of(before)),
                Box::new(bm::UnderEquations {
                case,
                case: Box::new(r.skeleton(&case, false)),
                clause,
                clause: Box::new(r.clause(clause)),
                client: c,
                client: client(c),
                copy_of.map(|by| Box::new(asked(by))),
                crate::message::Message::of(matter::Matter::from(finding)),
                d.is_some_and(|d| d.sorts[d.con(c).sort as usize].nindices > 0)
                data_type: declaration,
                FaceAt {
                false,
                headed_by,
                headed_by: headed_by.map(|x| Box::new(r.entry_of(x))),
                internal::Finding::MatchInternalDerivedDefinitionWanting {
                internal::Finding::MatchInternalFirstStopAskedForWithNone { of }.into()
                internal::Finding::MatchInternalStatementAndTermDifferAtAClausesBody {
                internal::Finding::MatchInternalValueIllTypedAtAJudgment {
                internal::Finding::MatchInternalWitnessDiffersFromItsValue {
                internal::Finding::MatchInternalWitnessNamesWhatItAvoids {
                invariant: invariant(which),
                invariant: which,
                let (of, cube, copy_of, face, entries, hypotheses, under_equations) = (
                let d = r.judge.el.data_read(c.data);
                let plain = (found.part().print(), wanted.part().print());
                let quoted = (text.first.print(), text.second.print());
                levels: level.into_iter().collect(),
                match (plain.0 == plain.1, plain == quoted) {
                name: crate::names::shown(h).into_owned(),
                None => (None, None),
                None => declaration.whole().unwrap_or("…").to_string(),
                of,
                of,
                of,
                of,
                of,
                of.label = r.as_the_case_of(of.label.clone(), *c, false);
                of.label.has_a_tuple_for(&variable, parts, labels);
                part,
                part: Box::new(r.valued(part)),
                r.assumes(face);
                r.cube(cube),
                r.entries(entries),
                refusal,
                refusal: refusal.held(),
                ShownTerm::of(&face_shown),
                Some(crate::elab::shows::meta::Undetermined::Level(p)) => (None, Some(p)),
                Some(crate::elab::shows::meta::Undetermined::Meta(meta)) => (Some(meta), None),
                Some(row) => row.name.to_string(),
                state,
                state,
                state: r.entries(state),
                state: r.entries(state),
                terms: meta.into_iter().collect(),
                text.shown.extend(of_the_face);
                told.error(
                told.error(
                tree_refutes,
                tree_refutes,
                value,
                value: Box::new(r.valued(value)),
                wanted: r.derived(wanted),
                |message| {
                || {
                }
                }
                }
                }
                }
                }
                })
                });
                },
                },
                },
            (refusal.related).extend(text.shown.unnamed_hyps.iter().map(|h| Related::NotInScope {
            (text.shown.printed.iter()).for_each(|(t, _)| open.note(&el.metas, el.terms(), *t));
            )
            );
            );
            );
            .into(),
            .into(),
            .into(),
            .into(),
            // (`closed_by_its_reason` can compare the two values again)
            // (by the name of its row in the table, as every other refusal for want of a declaration names it)
            // (by the terms: `text.shown` leaves out what a print has cut)
            // (It is shown from OUTSIDE itself: under `j = 0` the face `j = 0` is ⊤. The two values are shown under it, as they were compared.)
            // (they are two values, and are told as the session's own clause tells them: what is found first, then what is required)
            // (Two that are then printed alike differ in the proofs alone: that is said, and not "computes to `n`, and there it must be `n`".)
            // (what the clause in hand writes as a tuple of names is shown so)
            // (Where the judgment could not say which: the first thing that is open in what the match looks into: a term's metavariable, or a level's.)
            // In plain terms: the two with the match's index equations proved by `refl`, where that shows more than the two as they are quoted. Nothing is said while something is open in either.
            // The face is a term of the message too: a dimension that it shows and the text writes as `_` is told of with the two values' variables, in words and as data. The refusal's context has
            // the text's names, of a function's clauses and of an `elim` expression's cases (`names`). Not in the statement of a clause, which has neither.
            // What the words explain by a legend the data list too: no text names a hypothesis or an equation's proof, so a term that shows one does not paste back.
            // whose it is, "the implicit argument {A} of `f` (introduced at 3:9)", as data, with its place for the report's `related`
            asked: by,
            asked: by,
            at:
            clause,
            differs,
            entries,
            Fault::DerivedLacks { family, wanted } => {
            Fault::IllTypedToAJudgment { value, asked: by } => {
            Fault::KernelRefused {
            Fault::LeafDiffers { differs, name } => {
            Fault::NothingStopped => {
            Fault::NoWitness {
            Fault::StateBroken {
            Fault::WalkAndTreeDiffer {
            Fault::WitnessDiffers(differs) => {
            Fault::WitnessNames { witness, names } => {
            for (variable, parts, labels) in as_tuples {
            if let (CubeOrigin::Constructor(c), m::Form::LocalElim) = (&cube, &of.written_as) {
            if let Some(face) = under {
            if matches!(of.written_as, m::Form::Clauses | m::Form::LocalElim) {
            left,
            let ([found, wanted], as_tuples) = r.with_the_texts_tuples([found, wanted]);
            let (clause, over) = (Box::new(r.clause(clause)), r.entries(over));
            let (cube, copy_of, face, entries) = (
            let (el, mut open) = (&*r.judge.el, crate::elab::shows::ShownMetas::default());
            let (face_shown, of_the_face) = (r.judge.el).show_val_metas(&r.here, r.judge.st, &face);
            let (found, wanted, ty) = differs.into_parts();
            let (meta, level) = match open {
            let (reason, places) = r.judge.el.whose(&shown).into_reason();
            let are = [SideIs::Found, SideIs::Required];
            let declaration = Box::new(r.sort(sort));
            let finding = dou::Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted {
            let hypotheses = r.hypotheses_shown_as(text.shown.unnamed_hyps.iter());
            let in_an_elim = match (&of.written_as, open, values.first()) {
            let indexed = |c: ConRef| {
            let moved = !hypotheses.is_empty()
            let mut of = of;
            let mut refusal = r.closed_by_its_reason(&text, |compared| {
            let mut text = r.compared_as_the_text_has_them((found, wanted, ty), true, at, are);
            let name = match row {
            let open = match (meta, values.first()) {
            let outside = r.assumes(face);
            let plainly = proved.and_then(|(found, wanted, (undeclared, in_antts_notation))| {
            let proofs = r.proofs_shown_as(text.shown.unnamed_hyps.iter());
            let proved = (open.is_empty() && text.shown.is_empty())
            let refusal = told
            let row = (r.judge.el.seen).row_of_kernel(&[crate::elab::shows::KernelRef::Sort(sort)]);
            let shown = ShownMetas {
            let text = r.compared_as_the_text_has_them(
            let under_equations = (!proofs.is_empty() || plainly.is_some() || moved).then(|| {
            let under_the_face = std::mem::replace(&mut r.here, outside);
            let values = values.into_iter().map(|v| r.valued(v)).collect();
            match (meta, level) {
            meta,
            over,
            r.closed_by_its_reason(&text, |compared| {
            r.here = under_the_face;
            r.judge.el.rests_on(
            refusal
            refusal.message.adding(
            right,
            sort,
            ty,
            under,
            values,
            wanted,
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
            } => internal::Finding::MatchInternalNoWitnessFound {
            } => internal::Finding::MatchInternalRejectedByTheKernel {
            } => internal::Finding::MatchInternalStateBreaksAnInvariant {
            } => internal::Finding::MatchInternalStatementAndTreeDifferOnACase {
            })
            }));
            });
            });
            });
            };
            };
            };
            };
            };
            };
            };
        // (it cannot be made: `Kernel`'s `Types::Limit` has no value)
        _ => unreachable!("sent elsewhere"),
        Why::ClauseNotConfirmed {
        Why::FaceNotMet {
        Why::Internal(fault) => told.error(match fault {
        Why::Limit { limit, .. } => match limit {},
        Why::RestsOn {
        Why::WaitsOn {
        }
        }
        }
        }
        } => {
        } => {
        } => {
        } => {
        }),
    boundary_mismatch as bm, clause_not_confirmed as cnc, depends_on_unadmitted as dou, internal,
    let at = told.at;
    let Teller { mut r, of, told } = teller;
    match why {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Sections 13 and 14, the ends at which no premise said no, and 18.4's faults.
/// Sections 13 and 14, the ends at which no premise said no, and 18.4's faults. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
pub(super) fn ends<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
use crate::matter::{
use super::*;
}
};
