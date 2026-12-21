





            let d = g.def(d).expect(held);
            out.bytes(&m);
            out.extend_from_slice(&digest.0);
            vec![message::def_interface(g, d), message::def_body(g, d)]
        (items.iter().zip(0..)).map(|(l, n)| (l.item, n)).collect();
        // (the lister's three; that they stand before THIS item's messages is believed)
        crate::beside::write(g, l.item, &mentions, &mut beside);
        for (digest, m) in l.digests.iter().zip(messages::<Vec<u8>>(g, l.item)) {
        ItemRef::Data(x) => vec![message::data(g, g.data(x).expect(held))],
        ItemRef::Def(d) => {
        ItemRef::Record(r) => vec![message::record(g, g.record(r).expect(held))],
        let mentions = Vec::from_iter(g.mentions_of(l.item).iter().map(|m| places[m]));
        let mut beside = Vec::new();
        out.bytes(&beside);
        out.str(&l.name);
        out.u32(places[&l.item]);
        out.u8(kind_byte(l.item));
        out.u8(l.admission_byte());
        }
        }
    /// how the session was made, in words: what was read, and the flags that bear on what its
    /// verdicts rest on
    /// which sources this antt was built from
    for l in &items {
    let held = "the lister lists what the session holds";
    let items = list(g);
    let mut out = Vec::new();
    let places: std::collections::HashMap<ItemRef, u32> =
    match item {
    out
    out.count(items.len());
    out.str("antt stored items 2");
    out.str(header.build);
    out.str(header.made_by);
    out.u8(session_byte::<K>(g));
    pub build: &'a str,
    pub made_by: &'a str,
    write_under::<Globals>(g, header)
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! messages under its digests, and what stands beside them.
//! The file (`docs/export-format.md`, section 4): a header, then each item as the lister gives it, the
/// The messages under `item`'s digests, in the digests' order.
/// The same of a session that is clean if a `K` checked it.
/// The whole session.
/// What the caller says of the session. The writer holds none of it to the kernel.
pub fn messages<M: Bytes + Default>(g: &Globals, item: ItemRef) -> Vec<M> {
pub fn write(g: &Globals, header: &Header<'_>) -> Vec<u8> {
pub fn write_under<K: 'static>(g: &Globals, header: &Header<'_>) -> Vec<u8> {
pub struct Header<'a> {
use antt_terms::globals::ItemRef;
use antt_terms::Globals;
use crate::lister::{kind_byte, list, session_byte};
use crate::message;
use crate::stream::Bytes;
}
}
}
}
