// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The crate's small enums, each to its owned twin.

use super::*;

pub(super) fn asked(by: Asked) -> m::Asked {
    m::Asked {
        rule: rule(by.rule),
        premise: premise(by.premise),
    }
}

pub(super) fn rule(x: Rule) -> m::Rule {
    match x {
        Rule::Root => m::Rule::Root,
        Rule::Column => m::Rule::Column,
        Rule::IndirectSlot => m::Rule::IndirectSlot,
        Rule::Split => m::Rule::Split,
        Rule::AbsurdSplit => m::Rule::AbsurdSplit,
        Rule::Opening => m::Rule::Opening,
        Rule::OneElement => m::Rule::OneElement,
        Rule::Record => m::Rule::Record,
        Rule::Refute => m::Rule::Refute,
        Rule::Field => m::Rule::Field,
        Rule::Binder => m::Rule::Binder,
        Rule::Heads => m::Rule::Heads,
        Rule::Leaf => m::Rule::Leaf,
        Rule::Lowering => m::Rule::Lowering,
        Rule::Search => m::Rule::Search,
        Rule::Reach => m::Rule::Reach,
        Rule::Ind => m::Rule::Ind,
        Rule::Rec => m::Rule::Rec,
        Rule::Call => m::Rule::Call,
        Rule::Mutual => m::Rule::Mutual,
        Rule::LocalElim => m::Rule::LocalElim,
        Rule::Statement => m::Rule::Statement,
        Rule::InsideACube => m::Rule::InsideACube,
        Rule::Face => m::Rule::Face,
        Rule::AbsurdSubtree => m::Rule::AbsurdSubtree,
    }
}

pub(super) fn premise(x: Premise) -> m::Premise {
    match x {
        Premise::Guard => m::Premise::Guard,
        Premise::TypeHead => m::Premise::TypeHead,
        Premise::GoalHead => m::Premise::GoalHead,
        Premise::ValueHead => m::Premise::ValueHead,
        Premise::GoalSort => m::Premise::GoalSort,
        Premise::EntrySort => m::Premise::EntrySort,
        Premise::Wall => m::Premise::Wall,
        Premise::Stays => m::Premise::Stays,
        Premise::LeftOut => m::Premise::LeftOut,
        Premise::Type => m::Premise::Type,
        Premise::OtherSide => m::Premise::OtherSide,
        Premise::Parameters => m::Premise::Parameters,
        Premise::Index => m::Premise::Index,
        Premise::Conversion => m::Premise::Conversion,
        Premise::Witness => m::Premise::Witness,
        Premise::Declared => m::Premise::Declared,
        Premise::Carrying => m::Premise::Carrying,
        Premise::Emission => m::Premise::Emission,
        Premise::Body => m::Premise::Body,
        Premise::Invariant => m::Premise::Invariant,
    }
}

pub(super) fn head_kind(x: HeadKind) -> m::HeadKind {
    match x {
        HeadKind::Data => m::HeadKind::Data,
        HeadKind::Record => m::HeadKind::Record,
        HeadKind::DeclaredRecord => m::HeadKind::DeclaredRecord,
        HeadKind::Pi => m::HeadKind::Pi,
        HeadKind::Ext => m::HeadKind::Ext,
        HeadKind::Universe => m::HeadKind::Universe,
        HeadKind::Subtype => m::HeadKind::Subtype,
        HeadKind::Former => m::HeadKind::Former,
        HeadKind::Stuck => m::HeadKind::Stuck,
