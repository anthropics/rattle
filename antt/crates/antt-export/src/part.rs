// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A PART of a session (`docs/export-format.md`, section 4, "A part").

use crate::file::{Header, messages};
use crate::stream::Bytes;
use antt_terms::Globals;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::syntax::Name;
use antt_text::digest::Hashed;
use antt_text::hash::Sha256;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const HELD: &str = "a part holds what the session holds";

/// The items of a part, in its order, each with whether it is whole.
pub struct Part<'g> {
    g: &'g Globals,
    items: Vec<(ItemRef, bool)>,
}

/// A message, with the names of the variables that its records bind.
#[derive(Default)]
struct Named {
    message: Vec<u8>,
    binders: Vec<Name>,
}

impl Bytes for Named {
    fn u8(&mut self, x: u8) {
        self.message.u8(x);
    }
    fn u32(&mut self, x: u32) {
        self.message.u32(x);
    }
    fn u64(&mut self, x: u64) {
        self.message.u64(x);
    }
    fn bytes(&mut self, b: &[u8]) {
        self.message.bytes(b);
    }
    fn binder(&mut self, name: Name) {
        self.binders.push(name);
    }
}

impl<'g> Part<'g> {
    /// `Err`: the name of one of `whole` that lacks its body and is no axiom.
    pub fn of(
        g: &'g Globals,
        whole: &[ItemRef],
        is_axiom: &dyn Fn(&str) -> bool,
    ) -> Result<Part<'g>, Arc<str>> {
        let name = |item| g.items().name_of(item).expect(HELD);
        let last_first = |items: &[ItemRef]| {
            let by_name: BTreeMap<_, _> = items.iter().map(|&it| (name(it), it)).collect();
            by_name.into_values().rev().map(|it| (it, false))
        };
        let is_whole: BTreeSet<ItemRef> = whole.iter().copied().collect();
        let mut todo: Vec<(ItemRef, bool)> = last_first(whole).collect();
        let (mut met, mut items) = (BTreeSet::new(), Vec::new());
        while let Some((item, its_turn)) = todo.pop() {
            if its_turn {
                items.push((item, true));
            } else if !met.insert(item) {
                continue;
            } else if !is_whole.contains(&item) {
                items.push((item, false));
            } else if match body(g, item) {
                Some(DefBody::Assumed) => !is_axiom(name(item)),
