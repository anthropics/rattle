// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads the bytes that a definition computes to.

use antt_elab::items::Datum;
use antt_elab::items::KernelItems;

/// The definition has the type `Option (List ℕ)`. Gives `None` unless it computes to some bytes.
pub(crate) fn bytes_of(items: KernelItems<'_>, name: &str) -> Option<Vec<u8>> {
    let mut nodes = items.value(name).ok()?.into_iter();
    let Datum::Constructor { fields: 1, .. } = nodes.next()? else {
        return None;
    };

    let mut bytes = Vec::new();
    while let Datum::Constructor { fields: 2, .. } = nodes.next()? {
        bytes.push(next_byte(&mut nodes)?);
