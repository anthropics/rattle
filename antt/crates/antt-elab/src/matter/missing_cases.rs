






                                "write the case `"
                                "write the cases:"
                                "write the clause `"
                                "write the clauses:"
                                to.words("\n  ");
                                to_write(to, one);
                            .clause(&one.case)
                            .clause(&one.case)
                            .name(y)
                            .number(all.len() as u64)
                            .words(" cases are not ruled out by their index equations"),
                            .words(" ↦ …`");
                            .words(": no constructor fits the type of `")
                            .words("` is not ruled out by its index equations"),
                            .words("` there, but ")
                            .words("the case `")
                            .words("write the case `")
                            .words(none_searched),
                            for one in all {
                            to.advice().words(if an_elim {
                            to.advice().words(if an_elim {
                            to.words("\n  ").clause(&one.case).words(" ↦ …");
                            to.words("`");
                            to_write(to, one);
                            }
                            } else {
                            } else {
                            });
                            });
                        ", or, if an argument `y` of that case has an empty type, name `y` and write ",
                        "no case of the `elim` covers "
                        "no case of the `elim` covers `"
                        "no clause covers "
                        "no clause covers the case `"
                        "write the case `"
                        "write the cases:"
                        "write the clause `"
                        "write the clauses:"
                        ([one], _) => {
                        (_, an_elim) => {
                        .clause(&of.label)
                        .clause(&of.label)
                        .clause(&of.label)
                        .clause(&of.label)
                        .words(" = …`");
                        .words(" ↦ …`");
                        .words("` is not ruled out by its index equations");
                        .words("`, and its index equations do not rule it out (antt does not search its arguments for one of an empty type)");
                        .words(if an_elim { " ↦ " } else { " = " });
                        [one] => to
                        _ => to
                        for one in cases {
                        None => to.words(", and its index equations do not rule it out"),
                        None => to.words("…"),
                        Some(y) => to
                        Some(y) => to.words("elim ").name(y).words(" [ ]"),
                        to.advice()
                        to.advice().words("write the cases:");
                        to.words(" (").words(none_searched).words(")");
                        to.words("\n  ");
                        to.words("`").clause(&of.label).words(" = elim y [ ]`");
                        to.words("`elim y [ ]` for the case's value");
                        to_write(to, one);
                        }
                        }
                        }
                    "antt does not search a case's arguments for one of an empty type";
                    );
                    .clause(&one.case)
                    .list(left_out, ", ", ticked)
                    .number(all.len() as u64)
                    .words(" cases, and their index equations do not rule them out");
                    .words(": with a written motive no case is ruled out by its indices");
                    .words("`");
                    .words("`, and none is written for ")
                    // (its author has said that no constructor fits: each that does is written out)
                    [one] => {
                    _ => {
                    false => "an `elim … as` has a case for every constructor of `",
                    for one in all {
                    if all.iter().any(|one| one.empty.is_some()) {
                    if an_elim {
                    match &all[..] {
                    match &one.empty {
                    match &one.empty {
                    match (&all[..], an_elim) {
                    to.advice().words(if an_elim {
                    to.advice().words(if an_elim {
                    to.clause(&one.case)
                    to.words(
                    to.words("`").name(&one.constructor).words("`");
                    to.words("`");
                    to.words("this `elim … [ ]` claims that no constructor fits, and ");
                    to.words("this `elim … [ ]` claims that no constructor fits, and the case `")
                    to.words("write the case `")
                    to.words("write the clause `")
                    to.words(if an_elim {
                    to.words(if an_elim {
                    to.words(if an_elim { "no case of the `elim` covers `" } else { "no clause covers the case `" })
                    to_write(to, one);
                    true => "an `elim … as` with a motive for each type has a case for every constructor of the `mutual` block of `",
                    what_does_not_paste(to, !*absurd, all.iter().map(|one| &one.case));
                    what_does_not_paste(to, !*absurd, all.iter().map(|one| &one.case));
                    what_does_not_paste(to, !*absurd, std::iter::once(&one.case));
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                    } else {
                    } else {
                    } else {
                    } else {
                    })
                    })
                    });
                    });
                    };
                    };
                    };
                ..
                // `f zero i = elim i [ ]`, `f (suc n) j = …`; in an `elim` expression `zero ↦ …`
                data_type,
                if !*absurd {
                if !all.is_empty() =>
                if *absurd {
                if *absurd {
                if an_elim {
                left_out,
                let an_elim = matches!(of.written_as, Form::LocalElim);
                let an_elim = matches!(of.written_as, Form::LocalElim);
                let cases = left_out;
                let none_searched =
                let ticked = |to: &mut Wording, one: &LeftOut| {
                let to_write = |to: &mut Wording, one: &Missing| {
                match &cases[..] {
                of_its_block,
                to.advice();
                to.name(data_type)
                to.words(match of_its_block {
                what_does_not_paste(to, !*absurd, std::iter::once(&of.label));
                what_does_not_paste(to, false, cases.iter().map(|one| &one.case));
                }
                }
                }
                }
                }
                } else if let [one] = &all[..] {
                } else {
                } else {
                } else {
                });
                };
                };
            Finding::MatchElimWithNoCasesIsMissingACase { of, .. }
            Finding::MatchElimWithNoCasesIsMissingACase { of, .. }
            Finding::MatchElimWithNoCasesIsMissingACase { of, cases: all, .. }
            Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
            to.words(", but a last case or clause with `_` there takes it");
            {
            | Finding::MatchMissingCase { of, .. }
            | Finding::MatchMissingCase { of, .. } => {
            | Finding::MatchMissingCase { of, cases: all, .. }
            | Finding::MatchNoCaseForAConstructorUnderAWrittenMotive { of, .. } => Some(of),
            }
            }
            }
            } => {
        // (the two have one shape, and say much alike)
        /// (the matches specification, 18.2): empty until then. A case may be told as several, by definitions marked `pattern`.
        /// (the matches specification, 18.2): empty until then. A case may be told as several, by definitions marked `pattern`.
        /// EVERY case that is not ruled out (of very many long ones the first few, and the words say so), in the order of the match, the one at `of` first, each as the clause to write. Sought in the second run of a refused declaration, for the words
        /// EVERY case that no clause covers (of very many long ones the first few, and the words say so), in the order of the match, the one at `of` first, each as the clause to write. Sought in the second run of a refused declaration, for the words alone
        /// the constructors with no case
        /// the data type that is matched on
        /// what is in scope at the case's end
        /// what is in scope at the case's end
        /// whether one of them belongs to another type of `data_type`'s `mutual` block: a motive is written for each type
        cases: Vec<Missing>,
        cases: Vec<Missing>,
        data_type: Box<NamedItem>,
        if after_a_case {
        left_out: Vec<LeftOut>,
        let absurd = &matches!(self, Finding::MatchElimWithNoCasesIsMissingACase { .. });
        match self {
        match self {
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of_its_block: bool,
        state: Vec<Entry>,
        state: Vec<Entry>,
        to.words(" — a line with `‹out of reach …›` does not paste: antt found no way to write that constructor here");
        }
        }
        }
    /// An `elim … as`, which has a written motive, has no case for a constructor of the data type: under a written motive no case is ruled out by its indices (the matches specification, 12.1).
    /// No clause, or no case of an `elim`, covers a case, and the case's index equations do not rule it out (the matches specification, 4.8, 12.2).
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    /// the case to write: its pattern
    /// the constructor
    /// The text writes `elim y [ ]`, which claims that no constructor fits the type of `y`, and a case is not ruled out by its index equations (the matches specification, 4.8, 12.2).
    /// Which case has no clause; the clause to write is the advice, by the case's own left-hand side.
    after_a_case: bool,
    fn word(&self, to: &mut Wording) {
    if proposed.any(Skeleton::holds_what_cannot_be_written) {
    MatchElimWithNoCasesIsMissingACase = "match-elim-with-no-cases-is-missing-a-case" {
    MatchMissingCase = "match-missing-case" {
    MatchNoCaseForAConstructorUnderAWrittenMotive = "match-no-case-for-a-constructor-under-a-written-motive" {
    mut proposed: impl Iterator<Item = &'s Skeleton>,
    pub case: Skeleton,
    pub constructor: NamedItem,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    to: &mut Wording,
    }
    }
    }
    },
    },
    },
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `MissingCases`: a case has no clause, as the compiler of matches finds it (the matches specification, 18.3).
/// " — a line with `‹out of reach …›` does not paste: …", where one of the left-hand sides that are proposed holds a constructor that no text can write at that place; for the end of what was found.
/// `after_a_case`: the text is known to have a case or a clause, after which a `_` can stand.
/// A constructor for which an `elim … as` writes no case.
/// What is found.
fn what_does_not_paste<'s>(
impl Finding {
impl Worded for Finding {
pub enum Finding in MissingCases {
pub struct LeftOut {
shaped! {
shaped! {
use super::matches::{Entry, Form, Missing, Of, Skeleton};
use super::{NamedItem, Worded, Wording};
}
}
}
}
}
}
}
