










































                    (nth as u32 + 1, labels.len() as u32)
                    ..
                    .name(name)
                    .number(u64::from(*argument))
                    .term(actual)
                    .term(expected)
                    .term(one)
                    .term(other)
                    .words(" (`")
                    .words("` and `")
                    .words("` is wanted");
                    .words("`");
                    .words("`)"),
                    .words("`, where `")
                    .words("argument ")
                    argument,
                    false => ", and some clause writes no constructor there",
                    holds @ (SkeletonHolds::Tuple { .. } | SkeletonHolds::Record { .. }),
                    let nth = labels.iter().position(|it| it == field)?;
                    named_in_the_text: false,
                    PatStep::Tuple { component },
                    return found;
                    true => ", and every clause writes a constructor at an earlier argument too, which is matched first",
                    whole: true,
                (
                (PatStep::Con { field, .. }, SkeletonHolds::Con { parts, .. }) => (*field, *parts),
                (PatStep::Field { field }, SkeletonHolds::Record { labels }) => {
                ) => (*component, holds.parts()),
                ..
                ..
                .clause(closed_by)
                .name(con)
                .name(con)
                .name(function)
                .name(function)
                .name(function)
                .name(name)
                .name(whole)
                .number(n)
                .number(n)
                .number(n);
                .number(u64::from(*component))
                .number(u64::from(*nth))
                .number(u64::from(place.index))
                .quoted(&call.written)
                .words(" is a component of `")
                .words(" of `")
                .words(" of `")
                .words(" of `")
                .words(" of its type names that argument");
                .words(" of the tuple"),
                .words("` is no data type");
                .words("` of `")
                .words("` passes something else at ");
                .words("` would have to be the function's first match, because the type ")
                .words("` writes a constructor at argument ")
                .words("`"),
                .words("`"),
                .words("`, argument "),
                .words("component ")
                .words("field ")
                .words("the implicit field `")
                .words(match in_every_clause {
                _ => return None,
                _ => to.words("`").name(name).words("`"),
                at += 1;
                at += 1;
                at += size(at)?;
                break;
                constructor: con,
                constructor: con,
                left += place.holds.parts();
                left += self.places.get(at)?.holds.parts();
                left -= 1;
                left -= 1;
                let Some(place) = self.places.get(at) else {
                return None;
                Some(Stands {
                to.words("`")
                to.words("`")
                to.words("the field `").name(field).words("` of the record")
                written: WrittenAs::Named { name },
                written: WrittenAs::Nth { nth },
                | SkeletonHolds::Decided { .. }
                | SkeletonHolds::Dimension { name: None }
                }
                }) => to
                });
                };
            " at "
            " in "
            (None, EntryKind::Cube) => to.words("a dimension"),
            (None, EntryKind::Equation) => to.words("an index equation"),
            (None, EntryKind::Hypothesis) => to.words("an induction hypothesis"),
            (None, EntryKind::Variable) => to.words("a variable that the text does not name"),
            (Some(name), _) => match &self.stands {
            ..
            ..
            ..
            ..
            ..
            .clause(earlier)
            .clause(earlier)
            .clause(later)
            .clause(later)
            .name(c)
            .number(s.argument.into())
            .term(&self.scrutinee)
            .term(&self.target)
            .term(&self.ty)
            .words(" before ")
            .words(" that has no name yet (name it first)");
            .words(" without ")
            .words(", if it can be; then ");
            .words(", or keep the signature: ");
            .words("` (at type `")
            .words("` = `")
            .words("`"),
            .words("`)");
            .words("write a variable for the pattern `")
            // (counted as an author counts: what the pattern writes without braces)
            _ => 0,
            argument(to, of, call, place.argument);
            argument,
            at += 1;
            at += size(at)?;
            closed_by,
            ClosedBy::Host => "was declared by a program that asked for no derived definitions",
            ClosedBy::Index => "has an index",
            ClosedBy::Mutual => "is declared in a `mutual` block that has a path constructor",
            ClosedBy::PathConstructor => "has a path constructor",
            continue;
            for _ in 1..nth {
            found.push(column);
            HeadKind::Data => "a data type",
            HeadKind::DeclaredRecord => "a declared record",
            HeadKind::Ext => "a path or extension type",
            HeadKind::Former => "no type that has constructors",
            HeadKind::Pi => "a function type",
            HeadKind::Record => "a record type",
            HeadKind::Stuck => "stuck: it does not compute to a type former here",
            HeadKind::Subtype => "a cubical subtype",
            HeadKind::Universe => "a universe",
            if nth == 0 || nth > parts {
            in_every_clause,
            in_every_clause: false,
            in_every_clause: false,
            in_every_clause: true,
            in_every_clause: true,
            later.whole && earlier.whole && later.argument > earlier.argument
            let (from, mut left) = (at, 1);
            let (nth, parts) = match (step, &self.places.get(at)?.holds) {
            let mut left = 1;
            let Some(column) = self.places.get(at) else {
            matches!(&place.holds, SkeletonHolds::Con { constructor: held, .. } if held.whole().is_some() && held.whole() == con.whole())
            None => to.words(" is bound in the pattern of argument "),
            part_of,
            PatStep::Con {
            PatStep::Con {
            PatStep::Field { field } => {
            PatStep::Tuple { component } => to
            Rule::AbsurdSplit => "an absurd split",
            Rule::AbsurdSubtree => "an absurd case under a dimension",
            Rule::Binder => "the solution of an argument",
            Rule::Call => "a recursive call",
            Rule::Column => "the choice of an argument to split",
            Rule::Face => "the check of a face",
            Rule::Field => "the solution of a constructor's field",
            Rule::Heads => "the step for two sides with one constructor",
            Rule::Ind | Rule::Rec => "the recursion",
            Rule::IndirectSlot => "a pattern on what an equation decided",
            Rule::InsideACube => "a split after a dimension",
            Rule::Leaf => "a clause's body",
            Rule::LocalElim => "an `elim` expression",
            Rule::Lowering => "the building of the term",
            Rule::Mutual => "a `mutual` block of functions",
            Rule::OneElement => "the step for a type with one element",
            Rule::Opening => "the opening of a tuple pattern",
            Rule::Reach => "what the recursion generalizes",
            Rule::Record => "the step for an equation at a record type",
            Rule::Refute => "the refutation of an equation",
            Rule::Root => "the initial state",
            Rule::Search => "the search for the argument of the recursion",
            Rule::Split => "a split",
            Rule::Statement => "the statement of a clause",
            self.holds,
            Sides::Demanded { expected, actual } => {
            Sides::EitherWay { one, other } => {
            SkeletonHolds::Con { parts, .. } | SkeletonHolds::Tuple { parts } => *parts,
            SkeletonHolds::Record { labels } => labels.len() as u32,
            SkeletonHolds::Variable { name: None }
            SkeletonHolds::Variable { name: Some(name) } | SkeletonHolds::Dimension { name: Some(name) },
            Some(at - from)
            Some(whole) => to
            to.name(it);
            to.words(" (at type `").term(at).words("`)");
            to.words(", since in a block of functions that is all that stands before it");
            to.words(", since index ")
            to.words(", since the call `")
            to.words("a recursion on argument ")
            to.words("no clause of `")
            to.words("the type of argument ")
            while left > 0 {
            while left > 0 {
            whole: false,
            |place| matches!(&place.holds, SkeletonHolds::Con { constructor, .. } if constructor.is_out_of_reach()),
            }
            }
            }
            }
            }
            }
            }
            } => to
            } => to
            },
            };
            };
        "state the function at two different indices, as at `Id A a b`, and use it at `a` and `a`",
        "state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument",
        && !s.named_in_the_text
        && !s.whole
        && s.part_of.is_none()
        &entry.name,
        (&call.callee, &of.label.head),
        (None, None) => to.clause(entry),
        (None, None) => true,
        (self.hangs_on.as_ref()).is_some_and(|on| on.typed_over_before)
        (self.places.iter()).any(
        (self.places.iter()).any(|place| {
        (Some(callee), Some(head)) if callee.spelled() == head.spelled()
        (Some(later), Some(earlier)) => {
        (Some(name), _) | (None, Some(name)) => to.words("`").name(name).words("`"),
        )
        );
        ..
        ..
        .and_then(|n| of.label.argument(n));
        .clause(&of.label)
        .clause(first)
        .clause(variable)
        .list(moved, "`, `", |to, it| {
        .quoted(&call.written)
        .term(&equation.scrutinee)
        .term(&equation.target)
        .term(&equation.ty)
        .then_some(column)
        .then_some(earlier.argument)
        .words(" as arguments of their own");
        .words(" itself: its type has one element, so the call means the same");
        .words("` = `")
        .words("` pass ")
        .words("`");
        .words("`");
        .words("`, at type `")
        .words("in the call `")
        .words(place);
        // (a refusal that was made with no clauses in hand says nothing of where they stand: it is taken as declared in this order)
        // (the places after `at` that make up what stands there, itself counted)
        _ => "`",
        _ => false,
        Bar::NoBelow {
        Bar::NoBelow {
        Bar::NoBelow {
        Bar::NoBelow {
        Bar::NoBelow {
        Bar::NoConstructor => " in the clauses of `",
        Bar::NoConstructor => "match on argument ",
        Bar::NoConstructor => {
        Bar::NoDataType => " in the clauses of `",
        Bar::NoDataType => "`, and match on an argument whose type is a data type",
        Bar::NoDataType => "write a variable at argument ",
        Bar::NoDataType => {
        call,
        else {
        entry.stands.as_ref().and_then(|s| s.part_of.as_ref()),
        false => (&cut.first, "` before the block"),
        for _ in 0..self.arguments {
        for _ in 1..place.argument {
        for step in &place.path {
        found
        holds:
        if let Some(at) = &self.ty {
        let (mut found, mut at) = (Vec::new(), 0);
        let blank = matches!(
        let mut at = 0;
        let size = |mut at: usize| {
        let Some(Stands {
        match &self.sides {
        match (&self.name, &self.kind) {
        match part_of {
        match self {
        match step {
        None => to.words("a later argument"),
        None => to.words("one of them"),
        None => to.words("what the equation's other side depends on"),
        None => to.words("write a variable for the argument that is matched on here"),
        one_element: true,
        ReachStart::Block => {
        ReachStart::Call { call, place, .. } => {
        ReachStart::Index { place } => {
        return false;
        return;
        said = true;
        self.hangs_on.as_ref().map(|on| &on.entry)
        self.implicit.is_some() && blank
        self.places.get(at)
        Some(c) => to
        Some(first) => to.clause(first),
        Some(first) => to.clause(first),
        Some(first) => to.clause(first).words(", which is one of them"),
        to.left_hand_side(self);
        to.number(u64::from(*argument));
        to.words(" (`").name(name).words("`)");
        to.words(", in this order, with `mutual` only around those calling each other");
        to.words("`")
        to.words("declare ")
        to.words("first state the type of ")
        to.words("the part of argument ")
        to.words(if k + 1 == within.len() {
        to.words(if said { "; " } else { " (" }).clause(*entry);
        to.words(match self {
        to.words(match self {
        to.words(match self {
        true => (&cut.then, "` after the block"),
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
        } => " before the other arguments of `",
        } => " in every clause of `",
        } => "declare argument ",
        } => "write a constructor at argument ",
        } => {
        } else {
        })
        })
        }) = &entry.stands
        });
        });
        });
        });
        };
        };
        };
        };
        };
    (earlier.part_of.is_some() && later.whole && later.argument > earlier.argument)
    (no.first()).is_some_and(|first| first.name == no.before.name)
    ) {
    );
    );
    );
    // (As they are declared the two cannot change places, in the signature or in a helper's. Where the type only SPELLS the earlier one, as an abbreviation that ignores its argument does, it can be stated
    // `tests::matches_words_of_texts::a_crossing_whose_later_argument_is_typed_over_the_earlier_says_so`.)
    // without; where it hangs on it in earnest there is no remedy of this kind (the matches specification, 21.2.13).
    /// "because the type …"
    /// "its type is …"
    /// `v = u` at `T`, the constructor's side first, as `Id` spells it.
    /// `x` between backticks, where the text names it so. An argument that no clause names is said by its number, with the name that the message's terms show it by: "argument 2 (`x`)". What no
    /// As a clause's left-hand side is written where the function's clauses stand, so that it can be pasted there ([`Wording::left_hand_side`]).
    /// How many of the places that follow are its parts.
    /// name reaches is said by its kind.
    /// the entry on which it hangs, if that has been sought and found
    /// The place of each column, in order. (The places are flat: a column's are itself and those of its parts.)
    /// The step's name, for a sentence about antt's own working.
    /// The two sides and the type. (The reason closes the whole sentence: whoever words the finding says it last.)
    /// What stands at `place`: the column, and then a part for each step. None where the label has no such place, for instance because it has not been taken apart so far down.
    /// Whether a clause can leave it out: an implicit place at which it would write a blank.
    /// Whether a pattern of the constructor `con` stands in it.
    /// Whether it holds a constructor that no text can write where the match stands: it is shown as a mark, `‹out of reach …›`, and what holds it cannot be pasted.
    /// whether that entry's own type names `before`
    argument: u32,
    Bar, Call, ClosedBy, ComparedAt, Cut, Entry, EntryKind, Equation, HeadKind, NotBefore, Of,
    bar: &Bar,
    constructor: Option<&NamedItem>,
    cut_the_block(to, cut, true);
    earlier: &Entry,
    else {
    first: &Entry,
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    for (k, step) in within.iter().rev().enumerate() {
    for entry in entries {
    function: &NamedItem,
    if declared_in_this_order(later, earlier) {
    if let Some(s) = &entry.stands
    if let Some(SkeletonPlace {
    if moved.len() > 1 {
    if typed_over_it {
    later: &Entry,
    let (later, earlier) = (later.stands.as_ref()?, earlier.stands.as_ref()?);
    let (moved, place) = match or_after && cut.then.len() < cut.first.len() {
    let mut said = false;
    let n = u64::from(argument);
    let of_itself = matches!(
    let place = of_itself
    let ReachStart::Call {
    match (
    match (&later.stands, &earlier.stands) {
    match bar {
    match constructor {
    match no.first() {
    match no.first() {
    match no.first() {
    match starts {
    match_in_a_helper_that_takes(to, constructor);
    PatPlace, PatStep, ReachStart, Rule, Sides, Skeleton, SkeletonHolds, SkeletonPlace, Stands,
    pub(crate) fn holds_what_cannot_be_written(&self) -> bool {
    pub(crate) fn parts(&self) -> u32 {
    pub(super) fn at(&self, place: &PatPlace) -> Option<&SkeletonPlace> {
    pub(super) fn columns_places(&self) -> Vec<&SkeletonPlace> {
    pub(super) fn first(&self) -> Option<&Entry> {
    pub(super) fn first_is_typed_over_it(&self) -> bool {
    pub(super) fn holds_a_pattern_of(&self, con: &NamedItem) -> bool {
    pub(super) fn may_be_left_out(&self) -> bool {
    starts: &ReachStart,
    to.advice()
    to.advice().words(
    to.name(function).words(match bar {
    to.number(u64::from(argument));
    to.words(
    to.words(" and then ");
    to.words(" as arguments");
    to.words(" — in the case `")
    to.words(" — in the case `").clause(&of.label).words("`");
    to.words(", and match on that variable in a `where` function that takes ");
    to.words(": its two sides are equal already, and antt does not delete an equation (that would be axiom K)");
    to.words(": the block's functions do not all call each other");
    to.words("; a body that is nothing but `elim y [ ]` counts as such a match: write it under a `let`, as in `let z = … in elim y [ ]`");
    to.words("argument ").number(u64::from(column));
    to.words("argument ").number(u64::from(column));
    to.words("cannot solve the index equation `")
    to.words("declare `")
    to.words("declare the parts of ")
    to.words(if said { ")" } else { "" });
    to.words(match bar {
    to.words(match bar {
    to: &mut Wording,
    to: &mut Wording,
    to: &mut Wording,
    to_pass(to, earlier);
    to_pass(to, later);
    true
    typed_over_it: bool,
    WrittenAs,
    {
    {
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
    }
    }
    }
    }
    }
    } = starts
    }) = place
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
) -> bool {
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The words that the findings of a match share.
/// " (`d` is bound in the pattern of argument 2)": of each of `entries` that is no whole argument, what it is; for the end of a sentence that has named them.
/// " — in the case `f (suc n) _`": where in the match, for the end of a sentence. (After a dash, as the clauses that follow a sentence are: the lines break there.)
/// ", since the call `f (suc a) t` passes something else at argument 1 (`a`)": why what a recursion generalizes begins where it does, after "from `a` on". (Not "changes": the call's TEXT is read
/// "`x`, which is one of them", once that has been sought; until then "one of them". After "depends on ".
/// "argument 2 (`a`)": a column of `call` by its number, from 1 and with the implicit ones counted, and by its name where the label has a named variable there. The name is given only
/// "argument 2"; "component 1 of the tuple at argument 1"; "field 2 of `cons` in component 1 of the tuple at argument 1".
/// "declare `g` before the block", or the other part after it if that is the shorter list and `or_after` allows it.
/// "no clause of `g` writes a constructor at argument 1": why a function of a `mutual` block cannot recurse on an argument.
/// (11.2), and at a type with one element another text means the same.)
/// 7.10: deletion is not taken. What to write then: [`at_two_indices`].
/// [`cut_the_block`] with its reason.
/// [`what_it_hangs_on`] for an advice, which stands before the sentence and cannot point back to it.
/// `tests::matches_words_of_texts`: `a_crossing_of_two_declared_arguments_is_mended_by_their_order_or_by_a_helper` and the two tests after it.)
/// And how it ends: in which case, and at which type.
/// component of a tuple and a variable that the match has come to bind in another order than the text's are declared nowhere. (Where a field `d` of an earlier pattern has taken the place of an
/// For the end of an advice to match in the body: a clause of names whose whole body is `elim y [ ]` IS a clause's match (3.8, 4.8), so the advice would be said of a text that follows it already.
/// helper alone. `constructor`: the pattern at which the equation arose. `typed_over_it`: the later one's type names the earlier. (Each remedy is followed, and the text then admitted, in
/// How every refusal of a stuck equation begins.
/// How the advice to match in a helper function begins. `constructor`: the pattern at which the equation arose.
/// implicit argument that it solved, declaring the later argument first leaves the refusal standing: `tests::matches_words_of_texts::a_crossing_at_a_field_of_an_earlier_pattern_is_mended_by_a_helper_and_not_by_the_order`.)
/// The advice after [`the_sides_are_one`].
/// The advice where `later` must be bound before `earlier`: whole, after [`Wording::advice`]. Where both are declared arguments in that order, their order in the signature, or a helper; otherwise the
/// The advice where a variable at a record type cannot be solved whole: with its parts as arguments the equation goes by fields (the matches specification, 21.2.72 to 21.2.74).
/// The advice where an index cannot be worked on as it stands: it becomes a variable, and what it was an equation.
/// The entry on which a no of "lives before" hangs, by its name; until it has been sought, in words.
/// the text has no name goes by the argument's number.
/// What a helper function is passed for `entry`, by its bare name: itself; for a component of a variable that the match opened, that variable. A part of an argument for which
/// What to write so that the function can recurse on the argument. It stands by itself: an advice is printed before what was found.
/// Where `later` is a whole argument of the function, and `earlier` a component of a variable of an earlier argument, which the match has opened: that argument's number.
/// where the call is of the label's own function: another member of a block has columns of its own, at which the label's names would mislead.
/// Where the reach starts at a call that writes another text for an argument whose type has one element, writes the whole advice and returns true; otherwise returns false.
/// Whether `later` and `earlier` are both whole arguments of the function, declared in that order: then, and only then, "declare `later` before `earlier`" can be followed. A field of a pattern, a
/// Whether a no of "lives before" hangs on the very variable that it was asked of: then no order of the arguments helps.
fn to_pass(to: &mut Wording, entry: &Entry) {
impl NotBefore {
impl Skeleton {
impl SkeletonHolds {
impl SkeletonPlace {
impl Worded for ClosedBy {
impl Worded for ComparedAt {
impl Worded for Entry {
impl Worded for Equation {
impl Worded for HeadKind {
impl Worded for Rule {
impl Worded for Skeleton {
pub(super) fn argument(to: &mut Wording, of: &Of, call: &Call, column: u32) {
pub(super) fn at_two_indices(to: &mut Wording) {
pub(super) fn bind_it_earlier(
pub(super) fn cannot_recurse_on(to: &mut Wording, function: &NamedItem, argument: u32, bar: &Bar) {
pub(super) fn cut_the_block(to: &mut Wording, cut: &Cut, or_after: bool) {
pub(super) fn cut_the_block_since(to: &mut Wording, cut: &Cut) {
pub(super) fn declared_after_the_whole(later: &Entry, earlier: &Entry) -> Option<u32> {
pub(super) fn declared_in_this_order(later: &Entry, earlier: &Entry) -> bool {
pub(super) fn hangs_on(to: &mut Wording, no: &NotBefore) {
pub(super) fn in_the_case(to: &mut Wording, of: &Of) {
pub(super) fn its_parts_as_arguments(to: &mut Wording, variable: &Entry) {
pub(super) fn match_in_a_helper_that_takes(to: &mut Wording, constructor: Option<&NamedItem>) {
pub(super) fn on_itself(no: &NotBefore) -> bool {
pub(super) fn or_the_body_under_a_let(to: &mut Wording) {
pub(super) fn so_that_it_can_recurse_on(
pub(super) fn stuck(to: &mut Wording, equation: &Equation) {
pub(super) fn the_index_as_a_variable(to: &mut Wording) {
pub(super) fn the_place(to: &mut Wording, column: u32, within: &[PatStep]) {
pub(super) fn the_sides_are_one(to: &mut Wording) {
pub(super) fn what_is_no_argument(to: &mut Wording, entries: &[&Entry]) {
pub(super) fn what_it_hangs_on(to: &mut Wording, no: &NotBefore) {
pub(super) fn what_to_declare_earlier(to: &mut Wording, no: &NotBefore) {
pub(super) fn where_it_arose(to: &mut Wording, of: &Of, equation: &Equation) {
pub(super) fn why_the_reach_starts_there(to: &mut Wording, of: &Of, starts: &ReachStart) {
pub(super) fn write_the_variable_itself(
use super::matches::{
use super::{NamedItem, Worded, Wording};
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
};
