





                    "give the call less to do: list the lemma that is meant, state the step in between, or write the term",
                    .name(called)
                    .name(called)
                    .name(called)
                    .number(*ceiling)
                    .words(" steps, not counting the elaboration of the terms that you wrote inside the call.");
                    .words("` broke off: the call's work took more than ")
                    .words("` broke off: what it computed nests too deep");
                    .words("`: ")
                    .words_of_a_tactic(said);
                    _ => " The call's own `steps` sets this count, and a larger number may prove the goal",
                    antt_tactics::MOST_STEPS.. => " No call may take more",
                    crate::elab::TACTIC_STEPS => " No `--step-limit` changes this count, but `steps n` at the end of the call may",
                    to.clause(&**it);
                    to.words(" It stopped while ").not_yet(deciding).words(".");
                    to.words(" It stopped while ").not_yet(deciding).words(".");
                    to.words(" — about that question: ").not_yet(about);
                    to.words(", in `").name(&it.function).words("`");
                    to.words("list what the call needs after `only`, or ");
                "; or take `abbrev` off `",
                "` (write `unfoldable` if other modules must open it)",
                );
                about,
                called,
                called,
                ceiling,
                deciding,
                deciding,
                if *takes_only {
                if let Some(about) = about {
                if let Some(deciding) = deciding {
                if let Some(deciding) = deciding {
                if let Some(it) = recurs {
                if let Some(it) = recurs {
                recurs,
                takes_only,
                to.advice().words(
                to.advice().words("a tactic computes the terms that it sees, in hypotheses and their fields too: ");
                to.words(" No option changes that");
                to.words(".");
                to.words("`")
                to.words("`")
                to.words("`")
                to.words("prove the goal as a lemma with a variable in place of the large term");
                to.words(match *ceiling {
                }
                }
                }
                }
                }
                }
                });
            ),
            .words(", and prove what you need of it as lemmas");
            false => (
            false if self.of_another_library => return,
            Finding::BrokeOffAtItsCeiling {
            Finding::NestedTooDeep {
            Finding::SaidInWordsAlone { called, said } => {
            true => ("; or do not unfold `", "` here"),
            }
            }
            }
            } => {
            } => {
        (to.words(before).name(&self.function).words(after))
        /// a function in which it nests, if one is known
        /// how many steps the work of one call may take
        /// the call could begin with `only`
        /// what is told about that question
        /// what it was deciding when it stopped
        /// what it was deciding when it stopped
        about: Option<Box<NotYet>>,
        called: NamedItem,
        called: NamedItem,
        called: NamedItem,
        ceiling: u64,
        deciding: Option<Box<NotYet>>,
        deciding: Option<Box<NotYet>>,
        let (before, after) = match self.opened {
        match self {
        recurs: Option<Box<Recurs>>,
        said: WordsOfATactic,
        takes_only: bool,
        }
        };
    /// it is no `abbrev`: an `unfolding` line or an `unfold … in` has opened it
    /// The advice, behind other advice.
    /// The call's own work met its ceiling in steps, and the call broke off. The task is gone, and the goal with it.
    /// The call's own work nested deeper than a call's may, and the call broke off. The task is gone, and the goal with it.
    /// The tactic refused in words alone (`No::in_words`).
    BrokeOffAtItsCeiling = "tactic-broke-off-at-its-ceiling" in TacticRefused, BoundMet {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    NestedTooDeep = "tactic-nested-too-deep" in TacticRefused, BoundMet {
    pub function: NamedItem,
    pub of_another_library: bool,
    pub opened: bool,
    SaidInWordsAlone = "tactic-said-in-words-alone" in TacticRefused, NotSaid {
    }
    }
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! tactic's own code finds does, and are declared by the form of `shaped!` that a plug-in's author uses.
//! What antt itself finds of a call of ANY tactic, its own or a plug-in's, while the tactic runs. This file is the home of no kind: these go by the arm [`super::Matter::ByATactic`], as what a
/// A function that was being computed.
/// What antt itself finds of a call of any tactic, its own or a plug-in's, while the tactic runs.
impl Worded for Finding {
impl Worded for Recurs {
pub enum Finding of a tactic {
pub struct Recurs {
shaped! {
shaped! {
use super::{NamedItem, NotYet, Worded, Wording, WordsOfATactic};
}
}
}
}
}
}
