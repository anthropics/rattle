// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part that stands alone, read into the session's own terms: its ids are the session's.

pub use super::read::Shares;
use super::read::{Reader, Told};
use super::{Bytes, part};
use antt_terms::Globals;
use antt_terms::data::DataSig;
use antt_terms::globals::Statement;
use antt_terms::record::RecordSig;
use antt_terms::syntax::{DataId, DefId, TmId};

pub enum Part<'a> {
    Def {
        id: u32,
        levels: Vec<&'a str>,
        rank: u128,
        /// as on the wire
        kind: u8,
        ty: TmId,
        body: Option<TmId>,
    },
    Data(u32, DataSig),
    Record(u32, RecordSig),
    Judge(Vec<DefId>, Vec<&'a str>, Statement),
}

/// None: the bytes are not one part of tag 1, 2, 3 or 5. If the session's arena has no room for its nodes, it unwinds with that limit.
/// `shares`: for a definition, with whether it holds the body of the next, and whether it is that one.
pub fn read<'a>(
    g: &Globals,
    bytes: &'a [u8],
    name: &str,
    shares: Option<(&mut Shares, [bool; 2])>,
    nodes: &mut Vec<TmId>,
) -> Option<Part<'a>> {
    let (shares, how) = shares.unzip();
    let mut r = Reader {
        bytes: Bytes(bytes),
        told: &mut Told::default(),
        ours: &Some,
        own: None,
        open: None,
        shares,
        nodes: Vec::new(),
    };
