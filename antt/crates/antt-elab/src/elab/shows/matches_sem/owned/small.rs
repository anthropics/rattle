













            closed_by: by,
            closed_by: closed_by(by),
            in_every_clause,
            in_every_clause,
        Bar::NoBelow {
        Bar::NoConstructor => m::Bar::NoConstructor,
        Bar::NoDataType => m::Bar::NoDataType,
        Client::LeftOut => m::Client::LeftOut,
        Client::Parameters => m::Client::Parameters,
        Client::Solution => m::Client::Solution,
        Client::Stays => m::Client::Stays,
        ClosedBy::Host => m::ClosedBy::Host,
        ClosedBy::Index => m::ClosedBy::Index,
        ClosedBy::Mutual => m::ClosedBy::Mutual,
        ClosedBy::PathConstructor => m::ClosedBy::PathConstructor,
        Descent::Descends => m::Descent::Descends,
        Descent::Neither => m::Descent::Neither,
        Descent::Repeats => m::Descent::Repeats,
        Form::Clauses => m::Form::Clauses,
        Form::LocalElim => m::Form::LocalElim,
        Form::Statement => m::Form::Statement,
        HeadKind::Data => m::HeadKind::Data,
        HeadKind::DeclaredRecord => m::HeadKind::DeclaredRecord,
        HeadKind::Ext => m::HeadKind::Ext,
        HeadKind::Former => m::HeadKind::Former,
        HeadKind::Pi => m::HeadKind::Pi,
        HeadKind::Record => m::HeadKind::Record,
        HeadKind::Stuck => m::HeadKind::Stuck,
        HeadKind::Subtype => m::HeadKind::Subtype,
        HeadKind::Universe => m::HeadKind::Universe,
        Invariant::NamesWhatHasLeft => m::Invariant::NamesWhatHasLeft,
        Invariant::Order => m::Invariant::Order,
        Invariant::Slots => m::Invariant::Slots,
        Invariant::Telescope => m::Invariant::Telescope,
        Near::ACycleAtNoLiveVariable => m::Near::CycleAtNoLiveVariable,
        Near::HeadsAtAnIndexedFamily => m::Near::HeadsAtAnIndexedFamily,
        Near::HeadsAtPathConstructors => m::Near::HeadsAtPathConstructors,
        Near::TheSidesAreOne => m::Near::SidesAreOne,
        Near::TheSidesConvert => m::Near::SidesConvert,
        premise: premise(by.premise),
        Premise::Body => m::Premise::Body,
        Premise::Carrying => m::Premise::Carrying,
        Premise::Conversion => m::Premise::Conversion,
        Premise::Declared => m::Premise::Declared,
        Premise::Emission => m::Premise::Emission,
        Premise::EntrySort => m::Premise::EntrySort,
        Premise::GoalHead => m::Premise::GoalHead,
        Premise::GoalSort => m::Premise::GoalSort,
        Premise::Guard => m::Premise::Guard,
        Premise::Index => m::Premise::Index,
        Premise::Invariant => m::Premise::Invariant,
        Premise::LeftOut => m::Premise::LeftOut,
        Premise::OtherSide => m::Premise::OtherSide,
        Premise::Parameters => m::Premise::Parameters,
        Premise::Stays => m::Premise::Stays,
        Premise::Type => m::Premise::Type,
        Premise::TypeHead => m::Premise::TypeHead,
        Premise::ValueHead => m::Premise::ValueHead,
        Premise::Wall => m::Premise::Wall,
        Premise::Witness => m::Premise::Witness,
        rule: rule(by.rule),
        Rule::AbsurdSplit => m::Rule::AbsurdSplit,
        Rule::AbsurdSubtree => m::Rule::AbsurdSubtree,
        Rule::Binder => m::Rule::Binder,
        Rule::Call => m::Rule::Call,
        Rule::Column => m::Rule::Column,
        Rule::Face => m::Rule::Face,
        Rule::Field => m::Rule::Field,
        Rule::Heads => m::Rule::Heads,
        Rule::Ind => m::Rule::Ind,
        Rule::IndirectSlot => m::Rule::IndirectSlot,
        Rule::InsideACube => m::Rule::InsideACube,
        Rule::Leaf => m::Rule::Leaf,
        Rule::LocalElim => m::Rule::LocalElim,
        Rule::Lowering => m::Rule::Lowering,
        Rule::Mutual => m::Rule::Mutual,
        Rule::OneElement => m::Rule::OneElement,
        Rule::Opening => m::Rule::Opening,
        Rule::Reach => m::Rule::Reach,
        Rule::Rec => m::Rule::Rec,
        Rule::Record => m::Rule::Record,
        Rule::Refute => m::Rule::Refute,
        Rule::Root => m::Rule::Root,
        Rule::Search => m::Rule::Search,
        Rule::Split => m::Rule::Split,
        Rule::Statement => m::Rule::Statement,
        ValueKind::Component => m::ValueKind::Component,
        ValueKind::Con => m::ValueKind::Con,
        ValueKind::Other => m::ValueKind::Other,
        ValueKind::PathCon => m::ValueKind::PathCon,
        ValueKind::Variable => m::ValueKind::Variable,
        } => m::Bar::NoBelow {
        },
    m::Asked {
    match x {
    match x {
    match x {
    match x {
    match x {
    match x {
    match x {
    match x {
    match x {
    match x {
    match x {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The crate's small enums, each to its owned twin.
pub(super) fn asked(by: Asked) -> m::Asked {
pub(super) fn bar(x: Bar) -> m::Bar {
pub(super) fn client(x: Client) -> m::Client {
pub(super) fn closed_by(x: ClosedBy) -> m::ClosedBy {
pub(super) fn descent(x: Descent) -> m::Descent {
pub(super) fn form(x: Form) -> m::Form {
pub(super) fn head_kind(x: HeadKind) -> m::HeadKind {
pub(super) fn invariant(x: Invariant) -> m::Invariant {
pub(super) fn near(x: Near) -> m::Near {
pub(super) fn premise(x: Premise) -> m::Premise {
pub(super) fn rule(x: Rule) -> m::Rule {
pub(super) fn value_kind(x: ValueKind) -> m::ValueKind {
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
