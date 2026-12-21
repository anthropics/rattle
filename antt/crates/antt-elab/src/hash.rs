








            let mut made = text.into();
            made
            None => _ = self.0.insert(text.clone(), text.clone()),
            self.share(&mut made);
            Some(kept) => *text = kept.clone(),
        assert!(huge.is_empty());
        assert_eq!((limit.bytes, limit.limit, limit.steps), (0, 0, 0));
        assert_eq!(limit.resource, antt_terms::store::Resource::Memory);
        assert_eq!(small.len(), 1);
        bytes: held as u64,
        let limit = refused.expect_err("no address space holds four entries of 2^46 bytes");
        let mut huge: Map<u32, [u8; 1 << 46]> = Map::default();
        let mut small: Map<u32, u32> = Map::default();
        let refused = antt_terms::store::catch_resource_limit(|| room_in_map(&mut huge));
        limit: 0,
        match self.0.get(&**text) {
        refuse_growth(m.capacity().saturating_mul(std::mem::size_of::<(K, V)>()));
        resource: antt_terms::store::Resource::Memory,
        room_in_map(&mut small);
        self.0.get(text).cloned().unwrap_or_else(|| {
        small.insert(1, 2);
        steps: 0,
        }
        })
    #[test]
    /// A growth the allocator refuses unwinds with the memory limit's payload and leaves the map as
    /// entries of 2⁴⁶ bytes each is beyond any x86-64 or 48-bit aarch64 user address space, and no
    /// entry is ever built.
    /// it was; after one it grants the insert goes through. The refusal is real: a table of four
    /// Puts the equal text that is kept in the place of `text`. The first of a text is kept.
    /// The copy of `text` that is kept.
    fn a_refused_growth_is_the_memory_limits_unwind_and_the_map_is_as_it_was() {
    if m.try_reserve(1).is_err() {
    pub(crate) fn of(&mut self, text: &str) -> std::sync::Arc<str> {
    pub(crate) fn share(&mut self, text: &mut std::sync::Arc<str>) {
    std::panic::panic_any(antt_terms::store::ResourceLimitExceeded {
    use super::*;
    }
    }
    }
    }
    })
#[cfg(test)]
#[cold]
#[derive(Default)]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`TextSet`] where a text chooses the keys.
//! `std`'s tables behind a type that exposes no iteration; [`TextMap`] and
//! a math library and the translated cubical library for a guarantee,
//! do not need. No iteration, for reproducibility: what is walked is walked in the order of its
//! hundreds of thousands of small maps per library on term ids, metavariable ids, levels and
//! keys. What that closes and what it leaves open is said at the head of that module.
//! resistance to adversarial keys, that a type checker's own ids and the names in a source file
//! short names, and SipHash-1-3 with a per-process random seed was 5–6 % of all instructions on
//! The elaborator's hash maps and sets: [`Map`] and [`Set`] of `antt_text::hashed`, which are
//! The fixed hasher (Fx-style multiply–rotate, seeded by nothing), for cost: the elaborator keys
/// `refuse_growth`), `held` being the bytes the structure had room for.
/// Makes room for one more entry in `m`; call it just before an `insert` or `entry` into a map
/// One copy of each text, for long lists that repeat the same names.
/// that one task can grow with every step it takes. If the allocator refuses the larger table
/// the payload as the declaration's refusal; outside one the run ends.
/// The unwind of [`room_in_map`]: as `antt_terms`'s own tables raise it (`store/table.rs`
/// this panics with `antt_terms::store::ResourceLimitExceeded` (`Resource::Memory`) where `insert`
/// would abort the process, and `m` is unchanged. Call it inside a kernel task, which catches
impl Texts {
mod tests {
pub fn room_in_map<K: Eq + std::hash::Hash, V>(m: &mut Map<K, V>) {
pub use antt_text::hashed::{Map, Set, TextMap, TextSet};
pub(crate) fn refuse_growth(held: usize) -> ! {
pub(crate) struct Texts(TextMap<std::sync::Arc<str>, std::sync::Arc<str>>);
pub(crate) use antt_bytes::bytes::fit;
}
}
}
}
