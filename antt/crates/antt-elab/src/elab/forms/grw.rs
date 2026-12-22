











                                .name(argument)
                                .name(argument)
                                .term(place)
                                .term(place)
                                .term(place)
                                .term(premise)
                                .words("` is not of the argument's type, so `grw` did not look inside `")
                                .words("`");
                                .words("`");
                                .words("`, so `grw` did not look inside `")
                                .words("`: give that argument in the list");
                                .words("`: list that congruence applied to a proof of it, with `_` for each explicit argument before the proof");
                            to.words("`").term(place).words("`");
                            to.words("`grw` could not use it there, and did not look inside `")
                            to.words("`grw` does not prove its premise `")
                            to.words("does not show its argument `")
                            to.words("what that gives for its argument `")
                        ", ",
                        "` is no rule: drop the `←`. It is used whichever way the walk needs it",
                        .quoted(congruence)
                        .term(place)
                        .words(" side of `")
                        .words("` fits `")
                        .words("`, but ");
                        .words(side(*back))
                        back,
                        congruence,
                        fell_at,
                        place,
                        stopped_at,
                        WhereItFell::APremiseIsLeft { premise } => {
                        WhereItFell::ArgumentNotShown { argument } => {
                        WhereItFell::ArgumentOfAnotherType { argument } => {
                        WhereItFell::Elsewhere => {
                        |to, place| {
                        }
                        }
                        }
                        }
                        },
                    );
                    );
                    .quoted(entry)
                    .quoted(entry)
                    .quoted(rule)
                    .term(goal)
                    .term(goal)
                    .term(left)
                    .words(
                    .words(" side of `")
                    .words("`, and only where a listed congruence reaches");
                    .words("`, which no reflexivity of the list proves. Give a proof of it as a last argument, `grw L t`");
                    .words("`. ");
                    .words("`. It looks for an instance of the ")
                    .words("`: ")
                    .words(side(*back))
                    .words(why.words());
                    let Unfinished {
                    match fell_at {
                    to.words(". An instance stands there that does not show all of the rule's arguments: write them");
                    to.words(". An instance stands where only a lemma that runs the other way would be sound: `grw` uses no symmetry");
                    to.words(". No listed congruence goes into ").list(
                    to.words(". The ")
                    to.words("If `").quoted(listed).words("` is meant, write the arguments that the goal does not show, such as the structure that its relation comes from. Otherwise list");
                    to.words("List");
                    }
                    } = &**unfinished;
                ". `grw L` closes it by a reflexivity only once it is fully determined: give a proof of it as a last argument, `grw L t`"
                ". `grw` reads the goal's two sides by a listed transitivity, and none fits the goal as far as it is determined"
                ". `grw` walks a side of the goal only once that side is fully determined, and this rule rewrites nothing in the other"
                "both its sides are bare variables, so it would fit everything, and it is no transitivity `R a b → R b c → R a c`"
                "it carries a proof under an argument of its own, as `R (G a) (G b)` does, and an argument applied or eliminated fits no place"
                "its type ends in no relation applied to two sides, as `R a b` is"
                an_instance_leaves_arguments_open,
                an_instance_runs_the_other_way,
                and_more_stopped: _,
                back,
                goal,
                if !stopped_at.is_empty() {
                if *an_instance_leaves_arguments_open {
                if *an_instance_runs_the_other_way {
                if let Some(listed) = listed {
                if let Some(unfinished) = unfinished {
                rule,
                stopped_at,
                to.words(" a lemma of the form `R a b → R b c → R a c` for the goal's relation");
                to.words("`grw` cannot use `")
                to.words("`grw` cannot use `").quoted(entry).words("` as it stands: the kernel infers no type for it (a constructor, a λ, a record value and the like are only checked), and `grw` applies its entries to what it finds. Declare a lemma for it, with a signature, and list that");
                to.words("`grw` needs a rule in its list: a lemma that ends in `R a b` and is no congruence, transitivity or reflexivity");
                to.words("`grw`: ").held(refusal).words(needs.then());
                to.words("`grw`: `←` turns a rule round, and `")
                to.words("`grw`: after the last rule the goal is `")
                to.words("`grw`: no transitivity of the list fits the goal `")
                to.words("`grw`: this rule rewrites nothing in the goal `")
                unfinished,
                }
                }
                }
                }
                }
                } else {
            Finding::EntryHasNoInferredType { entry } => {
            Finding::EntryIsOfNoKind { entry, why } => {
            Finding::GoesByWhatIsNotDetermined { refusal, needs } => {
            Finding::ListHasNoRule => {
            Finding::MarkOnNoRule { entry, .. } => {
            Finding::NoReflexivityClosesWhatIsLeft { left } => {
            Finding::NoTransitivityFits { goal, listed } => {
            Finding::RuleRewritesNothing {
            Needs::ASideOfTheGoal => {
            Needs::TheGoalsTwoSides => {
            Needs::WhatIsLeft => {
            NoKind::CarriesAProofUnderItsOwnArgument => {
            NoKind::EndsInNoRelation => {
            NoKind::FitsEverything => {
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
            } => {
        /// an instance stands there that does not show all of the rule's arguments
        /// an instance stands where only a lemma that runs the other way would be sound
        /// the first few places into which no listed congruence goes
        /// the rule is marked `←`: an instance of its right side is looked for
        /// there are more such places than those
        /// what it is instead, by the shape of its type
        an_instance_leaves_arguments_open: bool,
        an_instance_runs_the_other_way: bool,
        and_more_stopped: bool,
        back: bool,
        entry: Quoted,
        false => "left",
        goal: ShownTerm,
        is: NoRule,
        match self {
        match self {
        match self {
        needs: Needs,
        refusal: HeldMessage,
        rule: Quoted,
        stopped_at: Vec<ShownTerm>,
        true => "right",
        unfinished: Option<Box<Unfinished>>,
        }
        }
        }
    /// a part was rewritten, and this premise, which relates no part, was left
    /// A rule has no instance at any place of the goal that a listed congruence reaches. The error's place is the rule.
    /// a side of the goal, to walk it
    /// After the last rule no listed reflexivity proves what is left, and the call has no last argument.
    /// An entry is a rule, a congruence, a transitivity or a reflexivity by the shape of its type, and this one's has none of those shapes.
    /// both its sides are bare variables, and it is no transitivity
    /// how the message ends
    /// it carries a proof under an argument of its own
    /// it carries a relation from arguments to a whole
    /// it ends in `R a a`
    /// it ends in `R a c`, from `R a b` and `R b c`
    /// it ends in no relation applied to two sides
    /// its right side is the one that was tried, and it fitted: only the side that the wanted proof starts from is tried
    /// No entry of the list is a rule.
    /// No listed transitivity reads the goal's two sides. `listed`: the list's first transitivity, if it has one.
    /// not known
    /// Something that `grw` goes by is not determined yet. The elaborator's own refusal says what.
    /// the goal, to read its two sides by a listed transitivity
    /// The kernel infers no type for an entry that is a term, and `grw` applies its entries.
    /// The mark `←` stands on an entry that is no rule.
    /// the place does not show this argument of the congruence
    /// what is left of the goal after the last rule, to close it by a reflexivity
    /// what the place gives for this argument is not of the argument's type
    APremiseIsLeft { premise: ShownTerm },
    ArgumentNotShown { argument: NamedItem },
    ArgumentOfAnotherType { argument: NamedItem },
    ASideOfTheGoal,
    CarriesAProofUnderItsOwnArgument,
    Congruence,
    Elsewhere,
    EndsInNoRelation,
    EntryHasNoInferredType = "grw-entry-has-no-inferred-type" in TacticRefused, EntryUnusable { entry: Quoted },
    EntryIsOfNoKind = "grw-entry-is-of-no-kind" in TacticRefused, EntryUnusable { entry: Quoted, why: NoKind },
    FitsEverything,
    fn word(&self, to: &mut Wording) {
    GoesByWhatIsNotDetermined = "grw-goes-by-what-is-not-determined" in RewriteUndetermined, NotDeterminedYet {
    ListHasNoRule = "grw-list-has-no-rule" in TacticRefused, CallIllFormed,
    MarkOnNoRule = "grw-mark-on-no-rule" in TacticRefused, EntryUnusable {
    match back {
    NoReflexivityClosesWhatIsLeft = "grw-no-reflexivity-closes-what-is-left" in TacticRefused, NothingFound { left: ShownTerm },
    NoTransitivityFits = "grw-no-transitivity-fits" in TacticRefused, NothingFound { goal: ShownTerm, listed: Option<Box<Quoted>> },
    pub back: bool,
    pub congruence: Quoted,
    pub fell_at: WhereItFell,
    pub place: ShownTerm,
    pub(crate) fn then(&self) -> &'static str {
    pub(crate) fn words(&self) -> &'static str {
    Reflexivity,
    RuleRewritesNothing = "grw-rule-rewrites-nothing" in RewriteNoOccurrence, NothingFound {
    TheGoalsTwoSides,
    Transitivity,
    WhatIsLeft,
    }
    }
    }
    }
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `grw` finds, as data and in words.
/// A congruence that fitted a place, and could not be used there.
/// What `grw` needs determined, and for what.
/// What `grw`'s own code finds.
/// What an entry that is no rule is, by the shape of its type.
/// Where the use of a congruence fell.
/// Why an entry's type has the shape of no kind of entry.
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
impl Needs {
impl NoKind {
impl Worded for Finding {
pub enum Finding of a tactic {
pub enum Needs {
pub enum NoKind {
pub enum NoRule {
pub enum WhereItFell {
pub struct Unfinished {
pub(crate) fn side(back: bool) -> &'static str {
use super::*;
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
