// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! THE LISTER: what the kernel says of the session and of each item it holds. NO READER OF A FILE
//! CAN CHECK MOST OF WHAT THIS MODULE GIVES (`docs/export-format.md`, "What is believed and what is
//! checked"); only a test inside antt can, and `tests/asks_the_kernel.rs` does. A reader believes
//! that the list is the session's, whole and in order, that the name and admission written
//! for an item are the ones that the kernel's public API gives for that one item, that its digests are
//! `antt_text::digest`'s of that item, and that the session's
//! byte is the trust report's answer. So this module copies them, gives each its byte, puts the
//! items in order, and does nothing else; [`crate::file`] only puts what it gives beside the
//! messages.

use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{DataId, DefId, RecordId};
use antt_terms::trust::Admission;
use antt_text::hash::Digest;
use std::sync::Arc;

/// One item as the kernel holds it.
pub struct Listed {
    pub item: ItemRef,
    /// A data declaration's is its first sort's.
    pub name: Arc<str>,
    pub admission: Admission,
    /// A definition's interface and body digests; a declaration's one.
    pub digests: Vec<Digest>,
    /// Where its block of terms begins and ends in the session's arena: what the items are put in
    /// order by (an empty block stands before the one that begins where it does).
    pub block: (u32, u32),
}

/// 1 a definition, 2 a data declaration, 3 a record declaration.
pub fn kind_byte(item: ItemRef) -> u8 {
    match item {
        ItemRef::Def(_) => 1,
        ItemRef::Data(_) => 2,
        ItemRef::Record(_) => 3,
    }
}

impl Listed {
    /// 1 checked, 2 assumed, 3 on trust.
    pub fn admission_byte(&self) -> u8 {
        match self.admission {
            Admission::Checked => 1,
            Admission::Assumed => 2,
            Admission::Trusted => 3,
        }
    }
}

/// 1 if the kernel's trust report is clean, with the word of a `K` for the kernel's own, else 0.
pub fn session_byte<K: 'static>(g: &Globals) -> u8 {
    u8::from(g.trust_report().is_clean_under::<K>())
}
