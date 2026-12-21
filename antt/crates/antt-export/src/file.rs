// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The file (`docs/export-format.md`, section 4): a header, then each item as the lister gives it, the
//! messages under its digests, and what stands beside them.

use crate::lister::{kind_byte, list, session_byte};
use crate::message;
use crate::stream::Bytes;
use antt_terms::Globals;
use antt_terms::globals::ItemRef;

/// What the caller says of the session. The writer holds none of it to the kernel.
pub struct Header<'a> {
    /// which sources this antt was built from
    pub build: &'a str,
    /// how the session was made, in words: what was read, and the flags that bear on what its
    /// verdicts rest on
    pub made_by: &'a str,
}

/// The messages under `item`'s digests, in the digests' order.
pub fn messages<M: Bytes + Default>(g: &Globals, item: ItemRef) -> Vec<M> {
    let held = "the lister lists what the session holds";
    match item {
        ItemRef::Def(d) => {
            let d = g.def(d).expect(held);
            vec![message::def_interface(g, d), message::def_body(g, d)]
        }
        ItemRef::Data(x) => vec![message::data(g, g.data(x).expect(held))],
        ItemRef::Record(r) => vec![message::record(g, g.record(r).expect(held))],
    }
}

