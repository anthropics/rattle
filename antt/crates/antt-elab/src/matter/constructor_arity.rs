// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ConstructorArity`: a constructor has another number of arguments, or a binder of another number of names, than its declaration gives it.

use super::matches::{Entry, Of};
use super::{NamedItem, Quoted, Worded, Wording};
use crate::span::Span;

shaped! {
/// What is found.
pub enum Finding in ConstructorArity {
    /// In a face of a constructor's boundary an earlier constructor of the declaration has another number of arguments than one for each explicit field and then one for each dimension.
    InAFace = "arguments-of-a-constructor-in-a-face" {
        constructor: NamedItem,
        /// how many explicit fields it has
        fields: usize,
        /// how many dimensions it has
        dimensions: usize,
        /// how many arguments are written
        given: usize,
    },
    /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, the λs bind more names than the field has arguments.
    InfinitaryFieldBindsTooMany = "infinitary-field-binds-too-many" {
        constructor: NamedItem,
        /// which of the constructor's fields, from 1
        nth_field: usize,
        /// how many arguments the field has
        arguments: usize,
        /// how many names the λs there bind, one inside the other
        bound: usize,
    },
    /// A constructor's pattern writes, without braces, another number of patterns than the constructor has explicit fields and dimensions (the matches specification, 4.6).
    MatchConstructorArity = "match-constructor-arity" {
        of: Box<Of>,
        /// the pattern's constructor
        constructor: Box<NamedItem>,
        /// how many patterns are written after the constructor, without braces
        written: u32,
        /// how many explicit fields it has
        fields: u32,
        /// how many dimensions it has: a pattern writes one for each, after the fields'
        dimensions: u32,
    },
    /// `(r → h)` names the hypothesis of a field that is not recursive, and so has none (the matches specification, 12.4).
    MatchHypothesisOfNoRecursiveField = "match-hypothesis-of-no-recursive-field" {
        of: Box<Of>,
        /// the name `h`
        named: Box<NamedItem>,
        /// the field `r`
        field: Box<Entry>,
    },
    /// `{z = p}` or `⦃z = p⦄` in a constructor's pattern names an implicit field that the constructor has not (the matches specification, 4.6).
    MatchNoSuchImplicitField = "match-no-such-implicit-field" {
        of: Box<Of>,
        /// the pattern's constructor
        constructor: Box<NamedItem>,
        /// the name as it is written
        name: Quoted,
        /// where the name is written
        name_at: Span,
        /// the implicit fields that the constructor has, in order
        implicit_fields: Vec<NamedItem>,
    },
    /// `{z = p}` or `⦃z = p⦄` in a constructor's pattern stands before or after the place that the field `z` has in the constructor's type, among the patterns of the explicit fields (the matches specification,
    /// 4.6).
    MatchImplicitFieldNamedOutOfOrder = "match-implicit-field-named-out-of-order" {
        of: Box<Of>,
        /// the pattern's constructor
        constructor: Box<NamedItem>,
        /// the name as it is written
        name: Quoted,
        /// where the name is written
        name_at: Span,
        /// on which side of its place it stands
        stands: OutOfOrder,
    },
}
}

shaped! {
/// On which side of its place `{z = p}` or `⦃z = p⦄` stands.
pub enum OutOfOrder {
    /// the field comes later in the constructor's type: after an explicit field for which no pattern is written yet
    TooEarly,
    /// the field comes earlier in the constructor's type than the patterns before the name reach
    TooLate,
    /// too early, and the field is an instance field, written in `⦃ ⦄`
    InstanceTooEarly,
    /// too late, likewise
    InstanceTooLate,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::InAFace {
                constructor,
                fields,
                dimensions,
                ..
            } => {
                to.words("in a face, `")
                    .name(constructor)
                    .words("` takes exactly ")
                    .number(*fields as u64);
                match dimensions {
                    0 => to.words(" argument(s), one per explicit field"),
                    _ => to
                        .words(" argument(s), one per explicit field, and then its ")
                        .number(*dimensions as u64)
                        .words(" dimension(s)"),
                };
            }
            Finding::InfinitaryFieldBindsTooMany {
                constructor,
                nth_field,
                arguments,
                ..
            } => {
                to.words("in this face, `")
                    .name(constructor)
                    .words("`'s infinitary field ")
                    .number(*nth_field as u64)
                    .words(" binds at most its ")
                    .number(*arguments as u64)
                    .words(" argument(s)");
            }
