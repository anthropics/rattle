// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel behind a session (`docs/kernel/wire.md`): its doors put each item and each judgment to that kernel.

use crate::data::DataSig;
use crate::globals::{DefBody, ItemRef, Statement, TaskCost};
use crate::published::Showing;
use crate::record::RecordDecl;
use crate::store::{Limits, ResourceLimitExceeded};
use crate::syntax::{DataId, DefId, TmId};
use crate::trace::ReadKind;
use std::sync::Arc;

#[derive(Clone, Copy)]
pub enum Asked<'a> {
    /// With [`DefBody::Withheld`], the body is owed.
    Def {
        id: DefId,
        name: &'a str,
        levels: &'a [Arc<str>],
        ty: TmId,
        body: DefBody,
        rank: u128,
        /// all that it mentions
        mentions: &'a [ItemRef],
    },
    /// the body that a definition owes, or none, with its level names and its type
    Keep(DefId, &'a [Arc<str>], TmId, Option<TmId>),
    /// the same of a body whose mentions came with the definition
    Pay(DefId, &'a [Arc<str>], TmId, TmId),
    Data(DataId, &'a DataSig),
    Record(&'a RecordDecl),
    Judge(&'a [DefId], &'a [Arc<str>], Statement),
    /// a judgment as a part that stands alone
    Written(&'a [u8]),
}

pub enum Said {
    Yes,
    /// of a judgment: the two sides differ
