// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The elaborator's hash maps and sets: [`Map`] and [`Set`] of `antt_text::hashed`, which are
//! `std`'s tables behind a type that exposes no iteration; [`TextMap`] and
//! [`TextSet`] where a text chooses the keys.
//!
//! The fixed hasher (Fx-style multiply–rotate, seeded by nothing), for cost: the elaborator keys
//! hundreds of thousands of small maps per library on term ids, metavariable ids, levels and
//! short names, and SipHash-1-3 with a per-process random seed was 5–6 % of all instructions on
//! a math library and the translated cubical library for a guarantee,
//! resistance to adversarial keys, that a type checker's own ids and the names in a source file
//! do not need. No iteration, for reproducibility: what is walked is walked in the order of its
//! keys. What that closes and what it leaves open is said at the head of that module.

pub(crate) use antt_bytes::bytes::fit;
pub use antt_text::hashed::{Map, Set, TextMap, TextSet};

/// One copy of each text, for long lists that repeat the same names.
#[derive(Default)]
pub(crate) struct Texts(TextMap<std::sync::Arc<str>, std::sync::Arc<str>>);

impl Texts {
    /// Puts the equal text that is kept in the place of `text`. The first of a text is kept.
    pub(crate) fn share(&mut self, text: &mut std::sync::Arc<str>) {
        match self.0.get(&**text) {
            Some(kept) => *text = kept.clone(),
            None => _ = self.0.insert(text.clone(), text.clone()),
        }
    }

    /// The copy of `text` that is kept.
    pub(crate) fn of(&mut self, text: &str) -> std::sync::Arc<str> {
        self.0.get(text).cloned().unwrap_or_else(|| {
            let mut made = text.into();
            self.share(&mut made);
            made
        })
    }
}

/// Makes room for one more entry in `m`; call it just before an `insert` or `entry` into a map
/// that one task can grow with every step it takes. If the allocator refuses the larger table
/// this panics with `antt_terms::store::ResourceLimitExceeded` (`Resource::Memory`) where `insert`
