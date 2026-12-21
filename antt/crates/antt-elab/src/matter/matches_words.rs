// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that the findings of a match share.

use super::matches::{
    Bar, Call, ClosedBy, ComparedAt, Cut, Entry, EntryKind, Equation, HeadKind, NotBefore, Of,
    PatPlace, PatStep, ReachStart, Rule, Sides, Skeleton, SkeletonHolds, SkeletonPlace, Stands,
    WrittenAs,
};
use super::{NamedItem, Worded, Wording};

impl Skeleton {
    /// The place of each column, in order. (The places are flat: a column's are itself and those of its parts.)
    pub(super) fn columns_places(&self) -> Vec<&SkeletonPlace> {
        let (mut found, mut at) = (Vec::new(), 0);
        for _ in 0..self.arguments {
            let Some(column) = self.places.get(at) else {
                break;
            };
            found.push(column);
            let mut left = 1;
            while left > 0 {
                let Some(place) = self.places.get(at) else {
                    return found;
                };
                left += place.holds.parts();
                left -= 1;
                at += 1;
            }
        }
        found
    }

    /// What stands at `place`: the column, and then a part for each step. None where the label has no such place, for instance because it has not been taken apart so far down.
    pub(super) fn at(&self, place: &PatPlace) -> Option<&SkeletonPlace> {
        // (the places after `at` that make up what stands there, itself counted)
        let size = |mut at: usize| {
            let (from, mut left) = (at, 1);
            while left > 0 {
                left += self.places.get(at)?.holds.parts();
                left -= 1;
                at += 1;
            }
            Some(at - from)
        };
        let mut at = 0;
        for _ in 1..place.argument {
            at += size(at)?;
        }
        for step in &place.path {
            let (nth, parts) = match (step, &self.places.get(at)?.holds) {
                (PatStep::Con { field, .. }, SkeletonHolds::Con { parts, .. }) => (*field, *parts),
                (
                    PatStep::Tuple { component },
                    holds @ (SkeletonHolds::Tuple { .. } | SkeletonHolds::Record { .. }),
                ) => (*component, holds.parts()),
                (PatStep::Field { field }, SkeletonHolds::Record { labels }) => {
                    let nth = labels.iter().position(|it| it == field)?;
                    (nth as u32 + 1, labels.len() as u32)
                }
                _ => return None,
            };
            if nth == 0 || nth > parts {
                return None;
            }
            at += 1;
            for _ in 1..nth {
                at += size(at)?;
            }
        }
        self.places.get(at)
    }

    /// Whether a pattern of the constructor `con` stands in it.
    pub(super) fn holds_a_pattern_of(&self, con: &NamedItem) -> bool {
        (self.places.iter()).any(|place| {
            matches!(&place.holds, SkeletonHolds::Con { constructor: held, .. } if held.whole().is_some() && held.whole() == con.whole())
        })
    }

    /// Whether it holds a constructor that no text can write where the match stands: it is shown as a mark, `‹out of reach …›`, and what holds it cannot be pasted.
    pub(crate) fn holds_what_cannot_be_written(&self) -> bool {
        (self.places.iter()).any(
            |place| matches!(&place.holds, SkeletonHolds::Con { constructor, .. } if constructor.is_out_of_reach()),
        )
    }
}

impl Worded for Skeleton {
    /// As a clause's left-hand side is written where the function's clauses stand, so that it can be pasted there ([`Wording::left_hand_side`]).
    fn word(&self, to: &mut Wording) {
        to.left_hand_side(self);
    }
}

impl SkeletonHolds {
    /// How many of the places that follow are its parts.
    pub(crate) fn parts(&self) -> u32 {
        match self {
            SkeletonHolds::Con { parts, .. } | SkeletonHolds::Tuple { parts } => *parts,
            SkeletonHolds::Record { labels } => labels.len() as u32,
            _ => 0,
        }
    }
}

impl SkeletonPlace {
    /// Whether a clause can leave it out: an implicit place at which it would write a blank.
    pub(super) fn may_be_left_out(&self) -> bool {
        let blank = matches!(
            self.holds,
            SkeletonHolds::Variable { name: None }
                | SkeletonHolds::Dimension { name: None }
                | SkeletonHolds::Decided { .. }
        );
        self.implicit.is_some() && blank
    }
}

impl Worded for Entry {
    /// `x` between backticks, where the text names it so. An argument that no clause names is said by its number, with the name that the message's terms show it by: "argument 2 (`x`)". What no
    /// name reaches is said by its kind.
    fn word(&self, to: &mut Wording) {
        match (&self.name, &self.kind) {
            (Some(name), _) => match &self.stands {
                Some(Stands {
                    argument,
                    whole: true,
                    named_in_the_text: false,
                    ..
                }) => to
                    .words("argument ")
                    .number(u64::from(*argument))
                    .words(" (`")
                    .name(name)
                    .words("`)"),
                _ => to.words("`").name(name).words("`"),
            },
            (None, EntryKind::Variable) => to.words("a variable that the text does not name"),
            (None, EntryKind::Hypothesis) => to.words("an induction hypothesis"),
            (None, EntryKind::Equation) => to.words("an index equation"),
            (None, EntryKind::Cube) => to.words("a dimension"),
        };
    }
}

impl Worded for Equation {
    /// `v = u` at `T`, the constructor's side first, as `Id` spells it.
    fn word(&self, to: &mut Wording) {
        to.words("`")
            .term(&self.target)
            .words("` = `")
            .term(&self.scrutinee)
            .words("` (at type `")
            .term(&self.ty)
            .words("`)");
    }
}

impl NotBefore {
    /// the entry on which it hangs, if that has been sought and found
    pub(super) fn first(&self) -> Option<&Entry> {
        self.hangs_on.as_ref().map(|on| &on.entry)
    }

    /// whether that entry's own type names `before`
    pub(super) fn first_is_typed_over_it(&self) -> bool {
        (self.hangs_on.as_ref()).is_some_and(|on| on.typed_over_before)
    }
}

impl Worded for ComparedAt {
    /// The two sides and the type. (The reason closes the whole sentence: whoever words the finding says it last.)
    fn word(&self, to: &mut Wording) {
        match &self.sides {
            Sides::Demanded { expected, actual } => {
                to.words("`")
                    .term(actual)
                    .words("`, where `")
                    .term(expected)
                    .words("` is wanted");
            }
            Sides::EitherWay { one, other } => {
                to.words("`")
                    .term(one)
                    .words("` and `")
                    .term(other)
                    .words("`");
            }
        }
        if let Some(at) = &self.ty {
            to.words(" (at type `").term(at).words("`)");
        }
    }
}

impl Worded for HeadKind {
    /// "its type is …"
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            HeadKind::Data => "a data type",
            HeadKind::Record => "a record type",
            HeadKind::DeclaredRecord => "a declared record",
            HeadKind::Pi => "a function type",
            HeadKind::Ext => "a path or extension type",
            HeadKind::Universe => "a universe",
            HeadKind::Subtype => "a cubical subtype",
            HeadKind::Former => "no type that has constructors",
            HeadKind::Stuck => "stuck: it does not compute to a type former here",
        });
    }
}

impl Worded for ClosedBy {
    /// "because the type …"
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            ClosedBy::Index => "has an index",
            ClosedBy::PathConstructor => "has a path constructor",
            ClosedBy::Mutual => "is declared in a `mutual` block that has a path constructor",
            ClosedBy::Host => "was declared by a program that asked for no derived definitions",
        });
    }
}

/// "declare `g` before the block", or the other part after it if that is the shorter list and `or_after` allows it.
pub(super) fn cut_the_block(to: &mut Wording, cut: &Cut, or_after: bool) {
    let (moved, place) = match or_after && cut.then.len() < cut.first.len() {
        false => (&cut.first, "` before the block"),
        true => (&cut.then, "` after the block"),
    };
    to.words("declare `")
        .list(moved, "`, `", |to, it| {
            to.name(it);
        })
        .words(place);
    if moved.len() > 1 {
        to.words(", in this order, with `mutual` only around those calling each other");
    }
}

/// [`cut_the_block`] with its reason.
pub(super) fn cut_the_block_since(to: &mut Wording, cut: &Cut) {
    cut_the_block(to, cut, true);
    to.words(": the block's functions do not all call each other");
}

/// "no clause of `g` writes a constructor at argument 1": why a function of a `mutual` block cannot recurse on an argument.
pub(super) fn cannot_recurse_on(to: &mut Wording, function: &NamedItem, argument: u32, bar: &Bar) {
    let n = u64::from(argument);
    match bar {
        Bar::NoConstructor => {
            to.words("no clause of `")
                .name(function)
                .words("` writes a constructor at argument ")
                .number(n);
        }
        Bar::NoDataType => {
            to.words("the type of argument ")
                .number(n)
                .words(" of `")
                .name(function)
                .words("` is no data type");
        }
        Bar::NoBelow {
            closed_by,
            in_every_clause,
        } => {
            to.words("a recursion on argument ")
                .number(n)
                .words(" of `")
                .name(function)
                .words("` would have to be the function's first match, because the type ")
                .clause(closed_by)
                .words(match in_every_clause {
                    true => ", and every clause writes a constructor at an earlier argument too, which is matched first",
                    false => ", and some clause writes no constructor there",
                });
        }
    }
}

/// What to write so that the function can recurse on the argument. It stands by itself: an advice is printed before what was found.
pub(super) fn so_that_it_can_recurse_on(
    to: &mut Wording,
    function: &NamedItem,
    argument: u32,
    bar: &Bar,
) {
    to.words(match bar {
        Bar::NoConstructor => "match on argument ",
        Bar::NoDataType => "write a variable at argument ",
        Bar::NoBelow {
            in_every_clause: true,
            ..
        } => "declare argument ",
        Bar::NoBelow {
            in_every_clause: false,
            ..
        } => "write a constructor at argument ",
    });
    to.number(u64::from(argument));
    to.words(match bar {
        Bar::NoConstructor => " in the clauses of `",
        Bar::NoDataType => " in the clauses of `",
        Bar::NoBelow {
            in_every_clause: true,
            ..
        } => " before the other arguments of `",
        Bar::NoBelow {
            in_every_clause: false,
            ..
        } => " in every clause of `",
    });
    to.name(function).words(match bar {
        Bar::NoDataType => "`, and match on an argument whose type is a data type",
        _ => "`",
    });
}

impl Worded for Rule {
    /// The step's name, for a sentence about antt's own working.
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            Rule::Root => "the initial state",
            Rule::Column => "the choice of an argument to split",
            Rule::IndirectSlot => "a pattern on what an equation decided",
            Rule::Split => "a split",
