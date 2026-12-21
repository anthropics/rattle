// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ImplicitRequired`: an implicit argument must be written where it stands.

use super::clauses::BinderSort;
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ImplicitRequired {
    /// An implicit argument that is left out is a dimension, a cofibration or a proof.
    ImplicitArgumentOfABinderSort = "implicit-argument-of-a-binder-sort" {
        binder: NamedItem,
        head: NamedItem,
        is: BinderSort,
    },
    /// An `open` line opens a name, or a projection of one, whose instance argument is left out.
    InstanceOfAnOpenedName = "instance-of-an-opened-name" { binder: NamedItem, head: NamedItem },
    /// An instance argument is left out, and the look-up does not fill it.
    InstanceIsNotFilled = "instance-is-not-filled" {
        binder: NamedItem,
        head: Box<NamedItem>,
        /// its type
        wanted: ShownTerm,
        /// that type says `IsProp` or `IsSet`
        level: bool,
        /// antt reads the term for a host: the `use` leaves that come with such a term bring no instance
        for_a_host: bool,
        why: Box<NotFilled>,
        /// the types say what it is
        forced: bool,
        /// what they say, if the text can write that here
        forced_to: Option<Box<ShownTerm>>,
    },
}
}

shaped! {
/// Why a look-up fills nothing. `goal` is the type that is wanted, or a premise on the way to it.
pub enum NotFilled {
    /// no instance fits; `premise`: one would, but nothing fits this premise of it
    NoneFits { premise: Option<ShownTerm> },
    /// two fit, and they are not equal
    TwoFit { goal: ShownTerm, first: ShownTerm, second: ShownTerm },
    /// the goal does not show every argument of the instance
    ArgumentLeftOpen { goal: ShownTerm, instance: NamedItem },
    /// the instance fits the goal, an enclosing `elim` with no motive takes it apart, and no other fit equals it
    IsTakenApart { goal: ShownTerm, instance: NamedItem },
    /// the instance may fit a premise of `of` that can lead back to itself and need not get smaller, so its own premise is not looked up;
    /// `ring`: the instances on that way, if none of them gets smaller, or else those on one shortest way from `premise` back to `of`; `fits`: another one fits the argument's type
    PremiseNotFollowed { instance: NamedItem, premise: ShownTerm, of: NamedItem, ring: Vec<NamedItem>, fits: Option<ShownTerm> },
    /// the goal says what stands for a premise of the instance, and the look-up finds another or none
    GoalNamesAnother { instance: NamedItem, premise: ShownTerm },
    /// the goal or the instance binds a dimension, a cofibration or a proof of one
    BindsADimension { goal: ShownTerm },
    /// the goal is a function type, and the result type of the instance is one of its arguments or is computed from one, so it may fit the whole or only what that returns
    EndsInAnArgument { goal: ShownTerm, instance: NamedItem },
    /// what fits holds a private instance, and other modules read the text; `generated`: its name was generated, so no text can write it; `shows`: it is an `abbrev` whose body leads to this private item (for a constructor, its type); `a_type`: that item is a data type or a record
    IsPrivate { instance: NamedItem, generated: bool, shows: Option<NamedItem>, a_type: bool },
    /// what the types say of the argument does not hold of the one instance that fits; `shut`: why that instance does not compute here; empty if the types fix the argument, or if it waits on no definition
    DiffersFromTheTypes { found: ShownTerm, shut: Reason },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::ImplicitArgumentOfABinderSort { binder, head, .. } => {
                to.words("the implicit argument `")
                    .braced(binder)
                    .words("` of `")
                    .name(head)
                    .words("` is a dimension, cofibration or proof, which is never inferred")
                    .advice()
                    .words("write it as `")
                    .braced_given(binder)
                    .words("`");
            }
            Finding::InstanceOfAnOpenedName { binder, head } => {
                to.words("`")
                    .braced(binder)
                    .words("` of `")
                    .name(head)
                    .words("` is left out on an `open` line: each use of an opened name would look it up again, and could find another instance")
                    .advice()
                    .words("write `")
                    .braced_given(binder)
                    .words("` right after `")
                    .name(head)
                    .words("`, with both in brackets if a projection follows");
            }
            Finding::InstanceIsNotFilled {
                binder,
                head,
                wanted,
                level,
                for_a_host,
                why,
                forced,
                forced_to,
            } => {
                to.words("`").braced(binder).words("` of `").name(head);
                to.words("`, of type `")
                    .term(wanted)
                    .words("`, is left out, and ");
                match &**why {
                    NotFilled::NoneFits { premise: None } => to.words("no instance in scope fits"),
                    NotFilled::NoneFits { premise: Some(it) } => {
                        to.words("no instance in scope fits: one of them needs `").term(it).words("`, and nothing fits that")
                    }
                    NotFilled::TwoFit { goal, first, second } => {
