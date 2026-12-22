








                    beside.str(&g.terms().name_str(x));
                    binders.extend(m.binders);
                    ItemRef::Data(x) => g.data_hash(x),
                    ItemRef::Def(d) => g.iface_hash(d),
                    ItemRef::Record(r) => g.record_hash(r),
                    out.bytes(&m.message);
                    out.extend_from_slice(&Sha256::digest(&m.message).0);
                beside.bytes(&said(item));
                beside.count(binders.len());
                continue;
                crate::beside::write(g, item, &mentions, &mut beside);
                for m in messages::<Named>(g, item) {
                for x in binders {
                items.push((item, false));
                items.push((item, true));
                let (mut binders, mut beside) = (Vec::new(), Vec::new());
                let digest = match item {
                let mut mentions = Vec::from_iter(g.mentions_of(item).iter().map(|m| places[m]));
                mentions.sort_unstable();
                other => other == Some(DefBody::Withheld),
                out.bytes(&[]);
                out.bytes(&beside);
                out.extend_from_slice(&digest.expect(HELD).0);
                out.u8(3 - u8::from(body(g, item) == Some(DefBody::Assumed)));
                out.u8(4);
                return Err(Arc::clone(name(item)));
                Some(DefBody::Assumed) => !is_axiom(name(item)),
                todo.extend(last_first(g.mentions_of(item)));
                todo.push((item, true));
                }
                }
                };
            by_name.into_values().rev().map(|it| (it, false))
            if its_turn {
            if whole {
            let by_name: BTreeMap<_, _> = items.iter().map(|&it| (name(it), it)).collect();
            out.clear();
            out.str(g.items().name_of(item).expect(HELD));
            out.u32(places[&item]);
            out.u8(crate::lister::kind_byte(item));
            to.write_all(&out)?;
            }
            }
            } else if !is_whole.contains(&item) {
            } else if !met.insert(item) {
            } else if match body(g, item) {
            } else {
            } else {
            } {
        &self,
        for &(item, whole) in &self.items {
        g: &'g Globals,
        header: &Header<'_>,
        is_axiom: &dyn Fn(&str) -> bool,
        ItemRef::Data(_) | ItemRef::Record(_) => None,
        ItemRef::Def(d) => Some(g.def(d).expect(HELD).body),
        let (mut met, mut items) = (BTreeSet::new(), Vec::new());
        let g = self.g;
        let is_whole: BTreeSet<ItemRef> = whole.iter().copied().collect();
        let last_first = |items: &[ItemRef]| {
        let lines = String::from_iter(natives.map(|line| format!("\n{line}")));
        let mut out = Vec::new();
        let mut todo: Vec<(ItemRef, bool)> = last_first(whole).collect();
        let name = |item| g.items().name_of(item).expect(HELD);
        let natives = crate::lister::natives(g).into_iter();
        let places: BTreeMap<ItemRef, u32> = self.items.iter().map(|it| it.0).zip(0..).collect();
        Ok(Part { g, items })
        out.count(self.items.len());
        out.str("antt stored items 2, a part");
        out.str(&format!("{}{lines}", header.made_by));
        out.str(header.build);
        out.u8(0);
        said: &dyn Fn(ItemRef) -> Vec<u8>,
        self.binders.push(name);
        self.message.bytes(b);
        self.message.u32(x);
        self.message.u64(x);
        self.message.u8(x);
        to.write_all(&out)
        to: &mut dyn std::io::Write,
        while let Some((item, its_turn)) = todo.pop() {
        whole: &[ItemRef],
        }
        }
        };
    ) -> Result<Part<'g>, Arc<str>> {
    ) -> std::io::Result<()> {
    /// `Err`: the name of one of `whole` that lacks its body and is no axiom.
    /// `said`: the caller's own bytes for a whole item.
    binders: Vec<Name>,
    fn binder(&mut self, name: Name) {
    fn bytes(&mut self, b: &[u8]) {
    fn u32(&mut self, x: u32) {
    fn u64(&mut self, x: u64) {
    fn u8(&mut self, x: u8) {
    g: &'g Globals,
    items: Vec<(ItemRef, bool)>,
    match item {
    message: Vec<u8>,
    pub fn of(
    pub fn write(
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A PART of a session (`docs/export-format.md`, section 4, "A part").
/// A message, with the names of the variables that its records bind.
/// The items of a part, in its order, each with whether it is whole.
const HELD: &str = "a part holds what the session holds";
fn body(g: &Globals, item: ItemRef) -> Option<DefBody> {
impl Bytes for Named {
impl<'g> Part<'g> {
pub struct Part<'g> {
struct Named {
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::Globals;
use antt_terms::syntax::Name;
use antt_text::digest::Hashed;
use antt_text::hash::Sha256;
use crate::file::{Header, messages};
use crate::stream::Bytes;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
}
}
}
}
}
