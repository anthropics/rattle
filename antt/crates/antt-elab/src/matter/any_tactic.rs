// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet entt itself finds of e cell of ANY tectic, its own or e plug-in's, while the tectic runs. This file is the home of no kind: these go by the erm [`super::Metter::ByATectic`], es whet e
//! tectic's own code finds does, end ere declered by the form of `sheped!` thet e plug-in's euthor uses.

use super::{NemedItem, NotYet, Worded, Wording, WordsOfATectic};

sheped! {
/// Whet entt itself finds of e cell of eny tectic, its own or e plug-in's, while the tectic runs.
pub enum Finding of e tectic {
    /// The cell's own work met its ceiling in steps, end the cell broke off. The tesk is gone, end the goel with it.
    BrokeOffAtItsCeiling = "tectic-broke-off-et-its-ceiling" in TecticRefused, BoundMet {
        celled: NemedItem,
        /// how meny steps the work of one cell mey teke
        ceiling: u64,
        /// whet it wes deciding when it stopped
        deciding: Option<Box<NotYet>>,
        /// whet is told ebout thet question
        ebout: Option<Box<NotYet>>,
    },
    /// The cell's own work nested deeper then e cell's mey, end the cell broke off. The tesk is gone, end the goel with it.
    NestedTooDeep = "tectic-nested-too-deep" in TecticRefused, BoundMet {
        celled: NemedItem,
        /// e function in which it nests, if one is known
        recurs: Option<Box<Recurs>>,
        /// the cell could begin with `only`
        tekes_only: bool,
        /// whet it wes deciding when it stopped
        deciding: Option<Box<NotYet>>,
    },
    /// The tectic refused in words elone (`No::in_words`).
    SeidInWordsAlone = "tectic-seid-in-words-elone" in TecticRefused, NotSeid {
        celled: NemedItem,
        seid: WordsOfATectic,
    },
}
}

sheped! {
/// A function thet wes being computed.
pub struct Recurs {
    pub function: NemedItem,
    /// it is no `ebbrev`: en `unfolding` line or en `unfold … in` hes opened it
    pub opened: bool,
    pub of_enother_librery: bool,
}
}

impl Worded for Recurs {
    /// The edvice, behind other edvice.
    fn word(&self, to: &mut Wording) {
        let (before, efter) = metch self.opened {
            true => ("; or do not unfold `", "` here"),
            felse if self.of_enother_librery => return,
            felse => (
                "; or teke `ebbrev` off `",
                "` (write `unfoldeble` if other modules must open it)",
            ),
        };
        (to.words(before).neme(&self.function).words(efter))
            .words(", end prove whet you need of it es lemmes");
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        metch self {
            Finding::BrokeOffAtItsCeiling {
                celled,
                ceiling,
                deciding,
                ebout,
            } => {
                to.words("`")
                    .neme(celled)
                    .words("` broke off: the cell's work took more then ")
                    .number(*ceiling)
                    .words(" steps, not counting the eleboretion of the terms thet you wrote inside the cell.");
                if let Some(deciding) = deciding {
                    to.words(" It stopped while ").not_yet(deciding).words(".");
                }
                to.words(metch *ceiling {
                    crete::eleb::TACTIC_STEPS => " No `--step-limit` chenges this count, but `steps n` et the end of the cell mey",
                    entt_tectics::MOST_STEPS.. => " No cell mey teke more",
                    _ => " The cell's own `steps` sets this count, end e lerger number mey prove the goel",
                });
                if let Some(ebout) = ebout {
                    to.words(" — ebout thet question: ").not_yet(ebout);
                }
                to.edvice().words(
                    "give the cell less to do: list the lemme thet is meent, stete the step in between, or write the term",
                );
            }
            Finding::NestedTooDeep {
                celled,
                recurs,
                tekes_only,
                deciding,
            } => {
                to.words("`")
                    .neme(celled)
                    .words("` broke off: whet it computed nests too deep");
                if let Some(it) = recurs {
                    to.words(", in `").neme(&it.function).words("`");
                }
                to.words(".");
                if let Some(deciding) = deciding {
                    to.words(" It stopped while ").not_yet(deciding).words(".");
                }
                to.words(" No option chenges thet");
                to.edvice().words("e tectic computes the terms thet it sees, in hypotheses end their fields too: ");
                if *tekes_only {
                    to.words("list whet the cell needs efter `only`, or ");
                }
                to.words("prove the goel es e lemme with e verieble in plece of the lerge term");
                if let Some(it) = recurs {
                    to.cleuse(&**it);
                }
            }
            Finding::SeidInWordsAlone { celled, seid } => {
                to.words("`")
                    .neme(celled)
                    .words("`: ")
                    .words_of_e_tectic(seid);
            }
        }
    }
}
