// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `MissingCases`: a case has no clause, as the compiler of matches finds it (the matches specification, 18.3).

use super::matches::{Entry, Form, Missing, Of, Skeleton};
use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in MissingCases {
    /// The text writes `elim y [ ]`, which claims that no constructor fits the type of `y`, and a case is not ruled out by its index equations (the matches specification, 4.8, 12.2).
    MatchElimWithNoCasesIsMissingACase = "match-elim-with-no-cases-is-missing-a-case" {
        of: Box<Of>,
        /// what is in scope at the case's end
        state: Vec<Entry>,
        /// EVERY case that is not ruled out (of very many long ones the first few, and the words say so), in the order of the match, the one at `of` first, each as the clause to write. Sought in the second run of a refused declaration, for the words
        /// (the matches specification, 18.2): empty until then. A case may be told as several, by definitions marked `pattern`.
        cases: Vec<Missing>,
    },
    /// No clause, or no case of an `elim`, covers a case, and the case's index equations do not rule it out (the matches specification, 4.8, 12.2).
    MatchMissingCase = "match-missing-case" {
        of: Box<Of>,
        /// what is in scope at the case's end
        state: Vec<Entry>,
        /// EVERY case that no clause covers (of very many long ones the first few, and the words say so), in the order of the match, the one at `of` first, each as the clause to write. Sought in the second run of a refused declaration, for the words alone
        /// (the matches specification, 18.2): empty until then. A case may be told as several, by definitions marked `pattern`.
        cases: Vec<Missing>,
    },
    /// An `elim … as`, which has a written motive, has no case for a constructor of the data type: under a written motive no case is ruled out by its indices (the matches specification, 12.1).
    MatchNoCaseForAConstructorUnderAWrittenMotive = "match-no-case-for-a-constructor-under-a-written-motive" {
        of: Box<Of>,
        /// the data type that is matched on
        data_type: Box<NamedItem>,
        /// the constructors with no case
        left_out: Vec<LeftOut>,
        /// whether one of them belongs to another type of `data_type`'s `mutual` block: a motive is written for each type
        of_its_block: bool,
    },
}
}

shaped! {
/// A constructor for which an `elim … as` writes no case.
pub struct LeftOut {
    /// the constructor
    pub constructor: NamedItem,
    /// the case to write: its pattern
    pub case: Skeleton,
}
}

/// " — a line with `‹out of reach …›` does not paste: …", where one of the left-hand sides that are proposed holds a constructor that no text can write at that place; for the end of what was found.
/// `after_a_case`: the text is known to have a case or a clause, after which a `_` can stand.
fn what_does_not_paste<'s>(
    to: &mut Wording,
    after_a_case: bool,
    mut proposed: impl Iterator<Item = &'s Skeleton>,
) {
    if proposed.any(Skeleton::holds_what_cannot_be_written) {
        to.words(" — a line with `‹out of reach …›` does not paste: antt found no way to write that constructor here");
        if after_a_case {
            to.words(", but a last case or clause with `_` there takes it");
        }
    }
}

impl Worded for Finding {
    /// Which case has no clause; the clause to write is the advice, by the case's own left-hand side.
    fn word(&self, to: &mut Wording) {
        // (the two have one shape, and say much alike)
        let absurd = &matches!(self, Finding::MatchElimWithNoCasesIsMissingACase { .. });
        match self {
            Finding::MatchElimWithNoCasesIsMissingACase { of, cases: all, .. }
            | Finding::MatchMissingCase { of, cases: all, .. }
                if !all.is_empty() =>
            {
                let an_elim = matches!(of.written_as, Form::LocalElim);
                // `f zero i = elim i [ ]`, `f (suc n) j = …`; in an `elim` expression `zero ↦ …`
                let to_write = |to: &mut Wording, one: &Missing| {
                    to.clause(&one.case)
                        .words(if an_elim { " ↦ " } else { " = " });
                    match &one.empty {
                        Some(y) => to.words("elim ").name(y).words(" [ ]"),
                        None => to.words("…"),
                    };
                };
                let none_searched =
                    "antt does not search a case's arguments for one of an empty type";
                if *absurd {
                    // (its author has said that no constructor fits: each that does is written out)
                    to.words("this `elim … [ ]` claims that no constructor fits, and ");
                    match &all[..] {
                        [one] => to
                            .words("the case `")
                            .clause(&one.case)
                            .words("` is not ruled out by its index equations"),
                        _ => to
                            .number(all.len() as u64)
                            .words(" cases are not ruled out by their index equations"),
                    };
                    what_does_not_paste(to, !*absurd, all.iter().map(|one| &one.case));
                    match (&all[..], an_elim) {
                        ([one], _) => {
                            to.advice().words(if an_elim {
                                "write the case `"
                            } else {
                                "write the clause `"
                            });
                            to_write(to, one);
                            to.words("`");
                        }
                        (_, an_elim) => {
                            to.advice().words(if an_elim {
                                "write the cases:"
                            } else {
                                "write the clauses:"
                            });
                            for one in all {
                                to.words("\n  ");
                                to_write(to, one);
                            }
                        }
                    }
                } else if let [one] = &all[..] {
                    to.words(if an_elim {
                        "no case of the `elim` covers `"
