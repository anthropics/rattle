






        /// all that it mentions
        body: DefBody,
        id: DefId,
        levels: &'a [Arc<str>],
        mentions: &'a [ItemRef],
        name: &'a str,
        None
        None
        rank: u128,
        ty: TmId,
    /// `d` has been given its body on trust.
    /// a judgment as a part that stands alone
    /// If a second kernel checks again: how many checks it has agreed on, and the steps that they took.
    /// Likewise the body of `d`, as a gift.
    /// of a judgment: the two sides differ
    /// the body that a definition owes, or none, with its level names and its type
    /// The built-in definitions and then the bindings, as parts, from that number on: at most as many as have been handed out.
    /// The declaration comes in on trust, with this signature.
    /// The item as one part on trust that stands alone, as `over` shows it. The flag: with its body; else a checked body is owed.
    /// the same of a body whose mentions came with the definition
    /// Where the elaborator keeps what that copy has loaded, for all who share this session.
    /// Whether it binds the extension to this data type, or its operation of that number to this definition.
    /// With [`DefBody::Withheld`], the body is owed.
    /// Words to follow those of a limit that that kernel met in a definition's check.
    Data(DataId, &'a DataSig),
    Def {
    Differ,
    fn ask(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer;
    fn bindings(&self, from: usize) -> Vec<(ItemRef, Vec<u8>)>;
    fn binds(&self, over: Showing<'_>, ext: &str, op: Option<usize>, to: ItemRef) -> bool;
    fn copy(&self) -> &std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>>;
    fn gift(&self, over: Showing<'_>, d: DefId, body: TmId) -> Vec<u8>;
    fn given(&self, over: Showing<'_>, d: DefId);
    fn of_its_limit(&self, _met: ResourceLimitExceeded) -> Option<String> {
    fn part(&self, over: Showing<'_>, item: (ItemRef, bool)) -> Vec<u8>;
    fn seconded(&self) -> Option<[u64; 2]> {
    fn trusts(&self, id: DataId, sig: &DataSig);
    Judge(&'a [DefId], &'a [Arc<str>], Statement),
    Keep(DefId, &'a [Arc<str>], TmId, Option<TmId>),
    Limit(ResourceLimitExceeded),
    No(String),
    Pay(DefId, &'a [Arc<str>], TmId, TmId),
    pub cost: TaskCost,
    pub reads: Vec<(ItemRef, ReadKind)>,
    pub said: Said,
    Record(&'a RecordDecl),
    Written(&'a [u8]),
    Yes,
    }
    }
    },
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The kernel behind a session (`docs/kernel/wire.md`): its doors put each item and each judgment to that kernel.
/// For an elaborator that evaluates with a copy of that kernel's code, which decides nothing. None of these tells that kernel anything.
pub enum Asked<'a> {
pub enum Said {
pub struct Answer {
pub trait Behind: Copies + std::fmt::Debug {
pub trait Copies: Send + Sync {
use crate::data::DataSig;
use crate::globals::{DefBody, ItemRef, Statement, TaskCost};
use crate::published::Showing;
use crate::record::RecordDecl;
use crate::store::{Limits, ResourceLimitExceeded};
use crate::syntax::{DataId, DefId, TmId};
use crate::trace::ReadKind;
use std::sync::Arc;
}
}
}
}
}
