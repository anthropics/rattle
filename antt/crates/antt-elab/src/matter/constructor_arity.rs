





                                false => to.words("`").name(field),
                                true => to.words("`").braced(field),
                            .words("`");
                            match field.is_instance() {
                            }
                        ", ",
                        .advice()
                        .advice()
                        .advice()
                        .braced_quoted(name, instance)
                        .braced_quoted(name, instance)
                        .braced_quoted_given(name, instance)
                        .braced_quoted_given(name, instance)
                        .braced_quoted_given(name, instance)
                        .name(constructor)
                        .name(constructor)
                        .name(constructor)
                        .name(constructor)
                        .name(constructor)
                        .number(*dimensions as u64)
                        .number(u64::from(*dimensions))
                        .number(u64::from(*expected))
                        .quoted(name)
                        .words(" and ")
                        .words(" argument(s), one per explicit field, and then its ")
                        .words(" dimension(s)"),
                        .words(" dimensions"),
                        .words(" patterns after `")
                        .words("` before its next explicit argument (implicit arguments are matched by name in the type's order)")
                        .words("` comes earlier in its type than the patterns before this one reach (implicit arguments are matched by name in the type's order)")
                        .words("` has no implicit argument `")
                        .words("` is written too late: constructor `")
                        .words("` left");
                        .words("` out");
                        .words("` right, behind the patterns for the explicit arguments that come before it in the type of `")
                        .words("`"),
                        .words("`"),
                        .words("`");
                        .words("`'s implicit `")
                        .words("move `")
                        .words("move `")
                        .words("take the pattern for `")
                        .words("write ")
                        .words("write one pattern after `")
                        implicit_fields,
                        |to, field| {
                        },
                    );
                    .advice()
                    .advice();
                    .clause(&**field)
                    .name(constructor)
                    .name(constructor)
                    .name(constructor)
                    .name(named)
                    .number(*arguments as u64)
                    .number(*fields as u64);
                    .number(*nth_field as u64)
                    .number(u64::from(*written))
                    .quoted(name)
                    .words(" argument(s)");
                    .words(" binds at most its ")
                    .words(", which is no recursive field: its type does not end in the type that is matched on")
                    .words("` has no implicit field called `")
                    .words("` names the hypothesis of ")
                    .words("` takes exactly ")
                    .words("`");
                    .words("`'s infinitary field ")
                    .words("write the field's pattern alone");
                    0 => &mut *to,
                    0 => to.words(" argument(s), one per explicit field"),
                    0 => to.words("no explicit field"),
                    0 => to.words("write `").name(constructor).words("` alone"),
                    1 => to
                    1 => to.words(" and one dimension"),
                    1 => to.words("one explicit field"),
                    _ => to
                    _ => to
                    _ => to
                    _ => to.number(u64::from(*fields)).words(" explicit fields"),
                    to.advice().words("name one of its implicit fields: ").list(
                    to.words(": it has no implicit field at all")
                    to.words("`")
                    to.words("constructor `")
                ..
                ..
                ..
                ..
                ..
                arguments,
                constructor,
                constructor,
                constructor,
                constructor,
                constructor,
                dimensions,
                dimensions,
                fields,
                fields,
                if implicit_fields.is_empty() {
                if matches!(stands, TooLate | InstanceTooLate) {
                implicit_fields,
                let expected = &(fields + dimensions);
                let instance = matches!(stands, InstanceTooEarly | InstanceTooLate);
                match dimensions {
                match dimensions {
                match expected {
                match fields {
                name,
                name,
                nth_field,
                stands,
                to.words(", and this pattern writes ")
                to.words("`")
                to.words("`")
                to.words("`").name(constructor).words("` has ");
                to.words("in a face, `")
                to.words("in this face, `")
                use OutOfOrder::{InstanceTooEarly, InstanceTooLate, TooLate};
                written,
                }
                }
                } else {
                } else {
                };
                };
                };
                };
            _ => None,
            Finding::InAFace {
            Finding::InfinitaryFieldBindsTooMany {
            Finding::MatchConstructorArity {
            Finding::MatchConstructorArity { of, .. }
            Finding::MatchHypothesisOfNoRecursiveField { named, field, .. } => {
            Finding::MatchImplicitFieldNamedOutOfOrder {
            Finding::MatchNoSuchImplicitField {
            | Finding::MatchHypothesisOfNoRecursiveField { of, .. }
            | Finding::MatchImplicitFieldNamedOutOfOrder { of, .. }
            | Finding::MatchNoSuchImplicitField { of, .. } => Some(of),
            }
            }
            }
            }
            }
            }
            } => {
            } => {
            } => {
            } => {
            } => {
        /// how many arguments are written
        /// how many arguments the field has
        /// how many dimensions it has
        /// how many dimensions it has: a pattern writes one for each, after the fields'
        /// how many explicit fields it has
        /// how many explicit fields it has
        /// how many names the λs there bind, one inside the other
        /// how many patterns are written after the constructor, without braces
        /// on which side of its place it stands
        /// the field `r`
        /// the implicit fields that the constructor has, in order
        /// the name `h`
        /// the name as it is written
        /// the name as it is written
        /// the pattern's constructor
        /// the pattern's constructor
        /// the pattern's constructor
        /// where the name is written
        /// where the name is written
        /// which of the constructor's fields, from 1
        arguments: usize,
        bound: usize,
        constructor: Box<NamedItem>,
        constructor: Box<NamedItem>,
        constructor: Box<NamedItem>,
        constructor: NamedItem,
        constructor: NamedItem,
        dimensions: u32,
        dimensions: usize,
        field: Box<Entry>,
        fields: u32,
        fields: usize,
        given: usize,
        implicit_fields: Vec<NamedItem>,
        match self {
        match self {
        name: Quoted,
        name: Quoted,
        name_at: Span,
        name_at: Span,
        named: Box<NamedItem>,
        nth_field: usize,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        stands: OutOfOrder,
        written: u32,
        }
        }
    /// 4.6).
    /// `(r → h)` names the hypothesis of a field that is not recursive, and so has none (the matches specification, 12.4).
    /// `{z = p}` or `⦃z = p⦄` in a constructor's pattern names an implicit field that the constructor has not (the matches specification, 4.6).
    /// `{z = p}` or `⦃z = p⦄` in a constructor's pattern stands before or after the place that the field `z` has in the constructor's type, among the patterns of the explicit fields (the matches specification,
    /// A constructor's pattern writes, without braces, another number of patterns than the constructor has explicit fields and dimensions (the matches specification, 4.6).
    /// In a face of a constructor's boundary an earlier constructor of the declaration has another number of arguments than one for each explicit field and then one for each dimension.
    /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, the λs bind more names than the field has arguments.
    /// the field comes earlier in the constructor's type than the patterns before the name reach
    /// the field comes later in the constructor's type: after an explicit field for which no pattern is written yet
    /// The match that this finding refuses, if it is one of the refusals of the compiler of matches ([`super::Matter::of_a_match`]).
    /// too early, and the field is an instance field, written in `⦃ ⦄`
    /// too late, likewise
    fn word(&self, to: &mut Wording) {
    InAFace = "arguments-of-a-constructor-in-a-face" {
    InfinitaryFieldBindsTooMany = "infinitary-field-binds-too-many" {
    InstanceTooEarly,
    InstanceTooLate,
    MatchConstructorArity = "match-constructor-arity" {
    MatchHypothesisOfNoRecursiveField = "match-hypothesis-of-no-recursive-field" {
    MatchImplicitFieldNamedOutOfOrder = "match-implicit-field-named-out-of-order" {
    MatchNoSuchImplicitField = "match-no-such-implicit-field" {
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    TooEarly,
    TooLate,
    }
    }
    },
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ConstructorArity`: a constructor has another number of arguments, or a binder of another number of names, than its declaration gives it.
/// On which side of its place `{z = p}` or `⦃z = p⦄` stands.
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum Finding in ConstructorArity {
pub enum OutOfOrder {
shaped! {
shaped! {
use crate::span::Span;
use super::matches::{Entry, Of};
use super::{NamedItem, Quoted, Worded, Wording};
}
}
}
}
}
}
