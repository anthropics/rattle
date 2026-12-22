







                .map(|h| h.expect(hashed))
                .to_vec(),
            admission: d.admission,
            admission: d.admission,
            admission: r.admission,
            Admission::Assumed => 2,
            Admission::Checked => 1,
            Admission::Trusted => 3,
            block: (d.block.start, d.block.end),
            block: (d.block.start, d.block.end),
            block: (r.block.start, r.block.end),
            digests: [g.iface_hash(DefId(i)), g.body_hash(DefId(i))]
            digests: vec![g.data_hash(DataId(i)).expect(hashed)],
            digests: vec![g.record_hash(RecordId(i)).expect(hashed)],
            item: ItemRef::Data(DataId(i)),
            item: ItemRef::Def(DefId(i)),
            item: ItemRef::Record(RecordId(i)),
            let operations = scalar.ops().iter();
            lines.extend(operations.map(|op| format!("native {name} operation {op}")));
            lines.push(format!("native {name} type {}", scalar.sort()));
            name: Arc::clone(&d.name),
            name: Arc::clone(&d.sorts[0].name),
            name: Arc::clone(&r.name),
        .filter_map(held)
        .filter_map(held)
        .filter_map(held)
        .map(|(d, i)| Listed {
        .map(|(d, i)| Listed {
        .map(|(r, i)| Listed {
        if let Some(scalar) = extension.scalar() {
        ItemRef::Data(_) => 2,
        ItemRef::Def(_) => 1,
        ItemRef::Record(_) => 3,
        let name = extension.name();
        lines.push(format!("native {name}"));
        match self.admission {
        Some((row?, id))
        }
        }
        });
        });
        });
    // (an id whose item was refused or withdrawn has an empty row)
    /// 1 checked, 2 assumed, 3 on trust.
    /// A data declaration's is its first sort's.
    /// A definition's interface and body digests; a declaration's one.
    /// order by (an empty block stands before the one that begins where it does).
    /// Where its block of terms begins and ends in the session's arena: what the items are put in
    all
    all.sort_by_key(|l| l.block);
    fn held<T>((row, id): (Option<&T>, u32)) -> Option<(&T, u32)> {
    for (_, extension) in g.natives().iter() {
    let datas = (g.datas().iter().zip(0..))
    let defs = (g.defs().iter().zip(0..))
    let hashed = "there is a hash of every item that the kernel holds";
    let mut all: Vec<Listed> = defs.chain(datas).chain(records).collect();
    let mut lines = Vec::new();
    let records = (g.records().iter().zip(0..))
    lines
    match item {
    pub admission: Admission,
    pub block: (u32, u32),
    pub digests: Vec<Digest>,
    pub fn admission_byte(&self) -> u8 {
    pub item: ItemRef,
    pub name: Arc<str>,
    u8::from(g.trust_report().is_clean_under::<K>())
    use antt_text::digest::Hashed as _;
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt_text::digest`'s of that item, and that the session's
//! byte is the trust report's answer. So this module copies them, gives each its byte, puts the
//! CAN CHECK MOST OF WHAT THIS MODULE GIVES (`docs/export-format.md`, "What is believed and what is
//! checked"); only a test inside antt can, and `tests/asks_the_kernel.rs` does. A reader believes
//! for an item are the ones that the kernel's public API gives for that one item, that its digests are
//! items in order, and does nothing else; [`crate::file`] only puts what it gives beside the
//! messages.
//! that the list is the session's, whole and in order, that the name and admission written
//! THE LISTER: what the kernel says of the session and of each item it holds. NO READER OF A FILE
/// 1 a definition, 2 a data declaration, 3 a record declaration.
/// 1 if the kernel's trust report is clean, with the word of a `K` for the kernel's own, else 0.
/// Every item of the session, in the order in which the kernel closed their blocks of terms.
/// One item as the kernel holds it.
/// The header's lines `native` (section 7).
impl Listed {
pub fn kind_byte(item: ItemRef) -> u8 {
pub fn list(g: &Globals) -> Vec<Listed> {
pub fn natives(g: &Globals) -> Vec<String> {
pub fn session_byte<K: 'static>(g: &Globals) -> u8 {
pub struct Listed {
use antt_terms::globals::ItemRef;
use antt_terms::Globals;
use antt_terms::syntax::{DataId, DefId, RecordId};
use antt_terms::trust::Admission;
use antt_text::hash::Digest;
use std::sync::Arc;
}
}
}
}
}
}
