// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `IndexEquationNotSolved`: a match at an indexed family leaves an equation between indices that no step takes. (So far: what the compiler of matches finds; the matches specification, 18.3.)

use super::matches::{
    self, Arose, CubeOrigin, Entry, Equation, Form, FreePart, HeadKind, MayComputeBy, Near,
    NotBefore, Of, Side, SkeletonHolds, SkeletonPlace, SolvedWhole, ValueKind,
};
use super::reason::{Clause, Reason, Remedy};
use super::{NamedItem, Worded, Wording, matches_words};

shaped! {
/// What is found.
pub enum Finding in IndexEquationNotSolved {
    /// An argument whose type is a pretype has a type that depends on what is matched on, taken apart or recursed on. A match binds again whatever depends on what it takes apart, and nothing at a
    /// pretype can be bound again (the matches specification, 15.2; asked at 5.1, 8.1, 11.5, 14.6).
    MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn = "match-argument-at-a-pretype-depends-on-what-is-matched-on" {
        of: Box<Of>,
        /// the argument at a pretype
        entry: Box<Entry>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
    },
    /// Solving an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would change the type of an argument at a
    /// pretype, which cannot be bound again (the matches specification, 15.2).
    MatchEquationChangesTheTypeOfAnArgumentAtAPretype = "match-equation-changes-the-type-of-an-argument-at-a-pretype" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the argument at a pretype
        entry: Box<Entry>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
        /// the equation stands at a record type with a field, where a variable is solved whole
        at_a_record_type: bool,
    },
    /// The two sides of an index equation are one variable, or one component of one: the equation says nothing, and antt does not delete it, which would be axiom K (the matches specification,
    /// 7.10). (Where no step at all takes the equation, the same is told under `match-no-step-solves-the-equation`, by its field `near`: it is known only in the second run there.)
    MatchEquationSidesAreTheSame = "match-equation-sides-are-the-same" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would solve a field of the constructor by its
    /// other side, and that side, or the equation's type, depends on what has come to stand after the field (the matches specification, 7.5).
    MatchEquationSolvesAFieldByWhatStandsAfterIt = "match-equation-solves-a-field-by-what-stands-after-it" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
        /// The variables at record types that earlier equations of this case have solved whole, in that order. A whole solution leaves the constructor's fields where they stand; with the parts of
        /// such a variable as arguments, or a tuple or a record's pattern for it, the equations go by fields.
        solved_whole: Vec<SolvedWhole>,
    },
    /// Solving an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) for a variable would leave an argument
    /// where it stands whose type depends on that variable, or on what stands after it (the matches specification, 6.3; asked at 7.5 and 7.6).
    MatchSolvingAnEquationLeavesBehindWhatDependsOnIt = "match-solving-an-equation-leaves-behind-what-depends-on-it" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the argument that would be left where it stands
        entry: Box<Entry>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would solve, or take apart, a variable that
    /// stands before a dimension with faces, from behind that dimension: the values on the faces are stated over the variable (the matches specification, 14.4; asked at 7.5, 7.6, 8.2).
    MatchEquationSolvesAcrossADimensionWithFaces = "match-equation-solves-across-a-dimension-with-faces" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what brought the dimension in
        cube: CubeOrigin,
        /// what could be moved: the indexed argument first
        movable: Vec<Entry>,
        /// the equation stands at a record type with a field, where a variable is solved whole
        at_a_record_type: bool,
    },
    /// The type at which an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) stands depends on the variable
    /// that the equation would solve, or on what stands after it (the matches specification, 7.6).
    MatchTypeOfAnEquationDependsOnWhatItSolves = "match-type-of-an-equation-depends-on-what-it-solves" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would solve a variable by its other side, and
    /// that side depends on the variable itself, or on what is bound after it (the matches specification, 7.6).
    MatchEquationSolvesAVariableByWhatStandsAfterIt = "match-equation-solves-a-variable-by-what-stands-after-it" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
        /// The implicit arguments that the equations have taken apart and no clause binds, by the signature's names. What is shown names them, and `of` has them bound.
        passed_over: Vec<NamedItem>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) stands at a record type, and one of its sides is no
    /// variable of the match, while antt cannot tell that it never becomes one, or a component of one: at other values of the variables from outside the match, where a sealed definition is unfolded,
    /// or once a hole is filled. There antt would solve that variable whole, so it can neither take the equation apart here nor solve it (the matches specification, 7.2b). It is a thing that antt
    /// cannot rule out, and no claim that it happens: of `gs p.1`, `gs` bound outside, no value of `gs` makes `p`.
    MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable = "match-side-of-an-equation-at-a-record-type-may-become-a-variable" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the side of which antt cannot tell; if it cannot tell of either, the constructor's
        side: Side,
        /// a variable of the match that nothing in the side rules out; if there are several, the first
        could_be: Box<Entry>,
        /// the first part of that side that may compute further; none if every part is a component of `could_be` already
        part: Option<Box<FreePart>>,
        /// Where that part is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty.
        reason: Reason,
    },
    /// antt has no step that solves, takes apart or refutes an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched
    /// on) as it stands (the matches specification, 7.1 to 7.7). `near` says what is nearly so.
    MatchNoStepSolvesTheEquation = "match-no-step-solves-the-equation" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the head form of the equation's type
        ty_head: HeadKind,
        /// the head form of the side of the constructor's declared type
        target_head: ValueKind,
        /// the head form of the side of the type that is matched on
        scrutinee_head: ValueKind,
        /// What is near it. Sought in the second run of a refused declaration (the matches specification, 18.2). None means that nothing is near, or, before the second run, that it has not been sought yet.
        near: Option<Near>,
        /// Where a side is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty. Sought in the second run.
        reason: Reason,
    },
}
}

impl Worded for Finding {
    /// What cannot be done and why, then in which case and at which type. What to write is the advice: the command's lines put it first.
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of,
                entry,
                not_before,
            } => {
                // (What the type names: the variable that is matched on, or something that stands after it, which the match binds again. The entry itself cannot be declared before either.)
                let later = (not_before.first()).filter(|_| !matches_words::on_itself(not_before));
                to.clause(&**entry)
                    // (the premise is on its TYPE, and a dimension has none: so it is a variable at a pretype; the matches specification, 15.2)
                    .words(
                        " cannot be bound again (it stands at a pretype), and its type depends on ",
                    );
                match later {
                    Some(later) => to
                        .clause(later)
                        .words(", which stands after ")
                        .clause(&not_before.before)
                        .words(", which is matched on"),
                    None => to.clause(&not_before.before).words(", which is matched on"),
                };
                matches::in_the_case(to, of);
                to.advice();
                if let Some(later) = later {
                    to.words("declare ")
                        .clause(later)
                        .words(" before ")
                        .clause(&not_before.before)
                        .words(", or ");
                }
                to.words("name ")
                    .clause(&not_before.before)
                    .words(" whole and match on it in the body");
                matches_words::or_the_body_under_a_let(to);
            }
            Finding::MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                of,
                equation,
                constructor,
                entry,
                not_before,
                at_a_record_type,
                ..
            } => {
                matches::stuck(to, equation);
                to.words(": that would change the type of ")
                    .clause(&**entry)
                    .words(", which cannot be bound again (it stands at a pretype)");
                matches::where_it_arose(to, of, equation);
                if *at_a_record_type {
                    // (the entry's type names the variable, so it cannot be declared before it; the variable's parts can go by fields)
                    to.advice_that_may_not_bear();
                    matches_words::its_parts_as_arguments(to, &not_before.before);
                } else {
                    // (the entry's type names the variable or something after it, so the entry itself cannot be declared before it)
                    to.advice();
                    let before = &not_before.before;
                    if let Some(later) = not_before.first()
                        && !matches_words::on_itself(not_before)
                        && !not_before.first_is_typed_over_it()
                        && matches_words::declared_in_this_order(later, before)
                    {
                        to.words("declare ")
                            .clause(later)
                            .words(" before ")
                            .clause(before)
                            .words(", or ");
                    }
                    matches_words::match_in_a_helper_that_takes(to, constructor.as_deref());
                    to.words("it, the variables in its type and what depends on them, and ")
                        .clause(&**entry)
                        .words(" at a type that is no pretype, or not at all");
                }
            }
            Finding::MatchEquationSidesAreTheSame { of, equation, .. } => {
                matches::stuck(to, equation);
                matches::the_sides_are_one(to);
                matches::where_it_arose(to, of, equation);
                matches_words::at_two_indices(to);
            }
            Finding::MatchEquationSolvesAFieldByWhatStandsAfterIt {
                of,
                equation,
                not_before,
                solved_whole,
                ..
            } => {
                matches::stuck(to, equation);
                to.words(": the constructor's field ")
                    .clause(&not_before.before)
                    .words(" would be solved by the other side, which depends on ");
                matches::what_it_hangs_on(to, not_before);
                to.words(", and that has come to stand after the field");
                if let Some(whole) = solved_whole.first() {
                    to.words(": an earlier equation has solved ")
                        .clause(&whole.variable)
                        .words(" whole, which leaves the constructor's fields in the order in which they are declared");
                }
                matches::where_it_arose(to, of, equation);
                // "Declare it earlier" can be followed only for a whole argument: a field of a pattern is declared nowhere in the function's type.
                let an_argument = (not_before.first())
                    .is_none_or(|first| first.stands.as_ref().is_none_or(|stands| stands.whole));
                match (solved_whole.first(), an_argument) {
                    (Some(whole), _) => {
                        to.advice_that_may_not_bear();
                        matches_words::its_parts_as_arguments(to, &whole.variable);
                        // (a tuple pattern matches a `×` type alone: at a declared record it is refused)
                        to.words(match whole.at {
                            HeadKind::Record => ", or write a tuple or a record's pattern for ",
                            _ => ", or write a record's pattern for ",
                        })
                        .clause(&whole.variable);
                    }
                    (None, true) => {
                        to.advice().words("declare ");
                        matches_words::what_to_declare_earlier(to, not_before);
                        to.words(" before the argument whose index the field was found in");
                    }
                    (None, false) => {
                        to.advice_that_may_not_bear();
                        matches_words::the_index_as_a_variable(to);
                    }
                }
            }
            Finding::MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                of,
                equation,
                entry,
                not_before,
                ..
            } => {
                let on_itself = matches_words::on_itself(not_before);
                matches::stuck(to, equation);
                to.words(": solving ")
                    .clause(&not_before.before)
                    .words(" leaves ")
                    .clause(&**entry)
                    .words(" where it is, and the type of ")
                    .clause(&**entry)
                    .words(" depends on ");
                if on_itself {
                    to.clause(&not_before.before).words(" itself");
                } else {
                    matches::what_it_hangs_on(to, not_before);
                    to.words(", which stands after ").clause(&not_before.before);
                }
                matches::where_it_arose(to, of, equation);
                to.advice().words("declare ");
                if on_itself {
                    to.clause(&**entry)
                        .words(" after the argument that is matched on here");
                } else {
                    matches_words::what_to_declare_earlier(to, not_before);
                    to.words(" before ").clause(&not_before.before);
                }
            }
            Finding::MatchEquationSolvesAcrossADimensionWithFaces {
                of,
                equation,
                constructor,
                chosen,
                cube,
                movable,
                at_a_record_type,
                ..
            } => {
                matches::stuck(to, equation);
                to.words(": ");
                match chosen {
                    Some(variable) => to.clause(&**variable),
