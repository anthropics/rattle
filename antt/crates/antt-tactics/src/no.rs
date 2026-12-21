// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic's refusals and notes, as data. The codes and the names of their fields are those of docs/elaborator/codes.

use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_tree::{Item, Place};
use antt_values::{BlankId, Cx, Name, Tm, Val};

pub type Res<T = ()> = Result<T, Box<No>>;

/// What sort of failure it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    NothingFound,
    BoundMet,
    EntryUnusable,
    CallIllFormed,
    NotDeterminedYet,
    KernelRefusedWhatWasBuilt,
    NotYetSupported,
    NotSaid,
    /// the tactic gives no answer: the code is the reason
    Declined,
    /// the core has the refusal ([`crate::Tc::settle`])
    Kept,
}

/// What a refusal or a note shows. Nothing is read back until the call has ended.
#[derive(Clone, Debug)]
pub enum Part {
    /// in the call's context, or one that extends it
    Val(Cx, Val),
    Tm(Cx, Tm),
    /// the same, with the names of the innermost variables
    Under(Cx, Val, std::rc::Rc<[Name]>),
    TmUnder(Cx, Tm, std::rc::Rc<[Name]>),
    Item(Item),
    /// an item of the values: definition, data type or record
    Ref(u32),
    Entry(u32),
    Text(TmId),
    Place(Place),
    /// an open level
    Level(u32),
    Name(Name),
    Word(&'static str),
    Number(i128),
    Flag(bool),
    List(Vec<Part>),
    Row(Fields),
    Absent,
    /// a variant that has fields, by its name
    Form(&'static str, Fields),
    /// a term or a text, of which so many bytes are shown
    Clipped(Box<Part>, u32),
    /// another refusal, held
    No(Box<No>),
    /// the refusal that this term is not determined yet, and what it is called: "the goal"
    Open(Box<Part>, &'static str),
    /// the kernel's refusal of a term at a type, or as a type (`NONE`)
    Kernel(Cx, Tm, Val),
    /// an item of the values, as the call's author could write it
    Writable(u32),
}

impl Part {
    /// A type, shown for what it says; a term, shown and then computed; shown with no mark; a field's label.
    pub fn says(cx: Cx, v: Val) -> Part {
        Part::Form("@says", vec![("", Part::Val(cx, v))])
    }

    pub fn computed(cx: Cx, t: Tm) -> Part {
        Part::Form("@computed", vec![("", Part::Tm(cx, t))])
    }

    pub fn plain(it: Part) -> Part {
        Part::Form("@plain", vec![("", it)])
    }

    pub fn label(it: Name) -> Part {
        Part::Form("@label", vec![("", Part::Name(it))])
