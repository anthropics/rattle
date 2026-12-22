




                                .words("`, which is private"),
                            (_, true) => to.words("`, whose name was generated"),
                            (Some(shows), _) => (to.words("`, an `abbrev` whose body leads to `").name(shows))
                            _ => to.words("`, which is not marked `pub`"),
                            false => "`, does not compute here to what the types speak of",
                            true => "`, is not the one that the types here speak of",
                        .braced_given_as(binder, it),
                        .words("` if the types say what it is");
                        .words("write one that fits, `")
                        a_type: _,
                        false => to.words("mark `").name(marked).words("` `pub`"),
                        generated,
                        instance,
                        let [before, after] = if ring.is_empty() { [""; 2] } else { [" (through `", "`)"] };
                        match (shows, generated) {
                        shows,
                        to.braced_given_as(binder, term).words("` or `");
                        to.clause(shut)
                        to.term(first).words("` and `").term(second).words("`")
                        to.term(goal).words("` or only what that returns")
                        to.words(", or `abbrev` if it has a body and no `unfolding` line");
                        to.words(", while other modules read this text")
                        to.words("` `pub` in place of `abbrev`, which shuts it; or ");
                        to.words("` is one of its arguments or is computed from one, so it may fit the whole function type `");
                        to.words("` that can lead back to itself through the instances in scope, and need not get smaller on the way");
                        to.words("`").term(goal).words("`, or an instance that may fit it, binds a dimension or a cofibration, which the look-up does not enter")
                        to.words("`, but in the cases of an `elim` on it with no motive a look-up takes neither it nor an instance that differs from it")
                        to.words("`, but that type does not show what each of its arguments is")
                        to.words("`, for which that type names something that is not the instance in scope")
                        to.words("`, which is not looked up, because `").name(instance).words("` would fill a premise of `").name(of);
                        to.words("mark `").name(instance);
                        to.words("no instance in scope fits: one of them needs `").term(it).words("`, and nothing fits that")
                        to.words("the instance `").name(instance).words("` fits `").term(goal);
                        to.words("the instance `").name(instance).words("` may fit `").term(goal);
                        to.words("the instance `").name(instance).words("` needs `").term(premise);
                        to.words("the instance `").name(instance).words("` needs `").term(premise);
                        to.words("the instance that fits, `").term(found);
                        to.words("the result type of the instance `").name(instance);
                        to.words("two instances fit `").term(goal).words("` and are not equal: `");
                        to.words("what fits holds the instance `").name(instance);
                        to.words(before).list(ring, "`, `", |to, it| _ = to.name(it)).words(after)
                        to.words(match shut.0.is_empty() {
                        true => to.words("declare it `pub` under a name that is not generated"),
                        });
                        };
                    .advice()
                    .advice()
                    .braced(binder)
                    .braced(binder)
                    .braced_given(binder)
                    .braced_given(binder)
                    .name(head)
                    .name(head)
                    .name(head)
                    .term(wanted)
                    .words("` if the types say what it is");
                    .words("` is a dimension, cofibration or proof, which is never inferred")
                    .words("` is left out on an `open` line: each use of an opened name would look it up again, and could find another instance")
                    .words("` of `")
                    .words("` of `")
                    .words("` right after `")
                    .words("`");
                    .words("`, is left out, and ");
                    .words("`, with both in brackets if a projection follows");
                    .words("write `")
                    .words("write it as `")
                    _ => to.words("write it, `").braced_given(binder),
                    a_type,
                    false => "`, or `",
                    generated,
                    if !a_type {
                    if let Some(term) = forced_to {
                    if shows.is_some() && !generated {
                    instance,
                    let marked = shows.as_ref().unwrap_or(instance);
                    match *generated && shows.is_none() {
                    NotFilled::ArgumentLeftOpen { goal, instance } => {
                    NotFilled::BindsADimension { goal } => {
                    NotFilled::DiffersFromTheTypes { found, shut } => {
                    NotFilled::EndsInAnArgument { goal, instance } => {
                    NotFilled::GoalNamesAnother { instance, premise } => {
                    NotFilled::IsPrivate {
                    NotFilled::IsTakenApart { goal, instance } => {
                    NotFilled::NoneFits { premise: None } => to.words("no instance in scope fits"),
                    NotFilled::NoneFits { premise: Some(it) } => {
                    NotFilled::PremiseNotFollowed { fits: Some(it), .. } => to
                    NotFilled::PremiseNotFollowed { instance, premise, of, ring, .. } => {
                    NotFilled::TwoFit { goal, first, second } => {
                    return;
                    return;
                    shows,
                    to.braced_blank(binder)
                    to.braced_blank(binder).words("`");
                    to.words("; or ");
                    to.words("; or name an instance on a `use` line");
                    to.words("; or, if `").name(instance).words("` is marked `instance`, keep it out of look-ups: take the mark off it, or take its name off the `use` line");
                    to.words("to take what the types here say, write `");
                    to.words("write `");
                    true => "` (`hlevel` may prove it), or `",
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
                    };
                binder,
                for_a_host,
                forced,
                forced_to,
                head,
                if *forced {
                if let NotFilled::ArgumentLeftOpen { instance, .. }
                if let NotFilled::IsPrivate {
                if matches!(**why, NotFilled::NoneFits { .. }) && !for_a_host {
                level,
                match &**why {
                match &**why {
                to.advice();
                to.braced_blank(binder)
                to.words("`")
                to.words("`").braced(binder).words("` of `").name(head);
                to.words("`, of type `")
                to.words("the implicit argument `")
                to.words(match level {
                wanted,
                why,
                {
                {
                | NotFilled::EndsInAnArgument { instance, .. }
                | NotFilled::PremiseNotFollowed { of: instance, .. } = &**why
                }
                }
                }
                }
                } = &**why
                });
                };
                };
            Finding::ImplicitArgumentOfABinderSort { binder, head, .. } => {
            Finding::InstanceIsNotFilled {
            Finding::InstanceOfAnOpenedName { binder, head } => {
            }
            }
            }
            } => {
        /// antt reads the term for a host: the `use` leaves that come with such a term bring no instance
        /// its type
        /// that type says `IsProp` or `IsSet`
        /// the types say what it is
        /// what they say, if the text can write that here
        binder: NamedItem,
        binder: NamedItem,
        for_a_host: bool,
        forced: bool,
        forced_to: Option<Box<ShownTerm>>,
        head: Box<NamedItem>,
        head: NamedItem,
        is: BinderSort,
        level: bool,
        match self {
        wanted: ShownTerm,
        why: Box<NotFilled>,
        }
    /// `ring`: the instances on that way, if none of them gets smaller, or else those on one shortest way from `premise` back to `of`; `fits`: another one fits the argument's type
    /// An `open` line opens a name, or a projection of one, whose instance argument is left out.
    /// An implicit argument that is left out is a dimension, a cofibration or a proof.
    /// An instance argument is left out, and the look-up does not fill it.
    /// no instance fits; `premise`: one would, but nothing fits this premise of it
    /// the goal does not show every argument of the instance
    /// the goal is a function type, and the result type of the instance is one of its arguments or is computed from one, so it may fit the whole or only what that returns
    /// the goal or the instance binds a dimension, a cofibration or a proof of one
    /// the goal says what stands for a premise of the instance, and the look-up finds another or none
    /// the instance fits the goal, an enclosing `elim` with no motive takes it apart, and no other fit equals it
    /// the instance may fit a premise of `of` that can lead back to itself and need not get smaller, so its own premise is not looked up;
    /// two fit, and they are not equal
    /// what fits holds a private instance, and other modules read the text; `generated`: its name was generated, so no text can write it; `shows`: it is an `abbrev` whose body leads to this private item (for a constructor, its type); `a_type`: that item is a data type or a record
    /// what the types say of the argument does not hold of the one instance that fits; `shut`: why that instance does not compute here; empty if the types fix the argument, or if it waits on no definition
    ArgumentLeftOpen { goal: ShownTerm, instance: NamedItem },
    BindsADimension { goal: ShownTerm },
    DiffersFromTheTypes { found: ShownTerm, shut: Reason },
    EndsInAnArgument { goal: ShownTerm, instance: NamedItem },
    fn word(&self, to: &mut Wording) {
    GoalNamesAnother { instance: NamedItem, premise: ShownTerm },
    ImplicitArgumentOfABinderSort = "implicit-argument-of-a-binder-sort" {
    InstanceIsNotFilled = "instance-is-not-filled" {
    InstanceOfAnOpenedName = "instance-of-an-opened-name" { binder: NamedItem, head: NamedItem },
    IsPrivate { instance: NamedItem, generated: bool, shows: Option<NamedItem>, a_type: bool },
    IsTakenApart { goal: ShownTerm, instance: NamedItem },
    NoneFits { premise: Option<ShownTerm> },
    PremiseNotFollowed { instance: NamedItem, premise: ShownTerm, of: NamedItem, ring: Vec<NamedItem>, fits: Option<ShownTerm> },
    TwoFit { goal: ShownTerm, first: ShownTerm, second: ShownTerm },
    }
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ImplicitRequired`: an implicit argument must be written where it stands.
/// What is found.
/// Why a look-up fills nothing. `goal` is the type that is wanted, or a premise on the way to it.
impl Worded for Finding {
pub enum Finding in ImplicitRequired {
pub enum NotFilled {
shaped! {
shaped! {
use super::clauses::BinderSort;
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};
}
}
}
}
}
