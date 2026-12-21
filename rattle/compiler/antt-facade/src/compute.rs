




                return added.checked_add(bytes.first().copied().unwrap_or(0));
            _ => return None,
            Datum::Constructor { fields: 0, .. } => return Some(added),
            Datum::Constructor { fields: 1, .. } => added = added.checked_add(1)?,
            Datum::Literal { bytes, .. } if bytes.len() <= 1 => {
            }
        bytes.push(next_byte(&mut nodes)?);
        match nodes.next()? {
        return None;
        }
    let Datum::Constructor { fields: 1, .. } = nodes.next()? else {
    let mut added = 0u8;
    let mut bytes = Vec::new();
    let mut nodes = items.value(name).ok()?.into_iter();
    loop {
    Some(bytes)
    while let Datum::Constructor { fields: 2, .. } = nodes.next()? {
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Reads the bytes that a definition computes to.
/// A number may be `suc`s around `zero` or a literal.
/// The definition has the type `Option (List ℕ)`. Gives `None` unless it computes to some bytes.
fn next_byte(nodes: &mut impl Iterator<Item = Datum>) -> Option<u8> {
pub(crate) fn bytes_of(items: KernelItems<'_>, name: &str) -> Option<Vec<u8>> {
use antt_elab::items::Datum;
use antt_elab::items::KernelItems;
}
}
