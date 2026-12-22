






































                    "locals enter in the order of their slots"
                    e.locals.last().is_none_or(|&s| s < slot),
                );
                assert!(
                assert_eq!(top, Some(slot), "locals leave innermost first");
                e.locals.push(slot);
                false => self.entries[o.0 as usize].spelling.cmp(&e.spelling),
                let top = e.locals.pop();
                true => std::cmp::Ordering::Equal,
            && !holds(there, first)
            && holds(&self.by_skeleton, &e.skeleton) == e.bound()
            && holds(here, first) == e.bound()
            (&self.led, &self.nud)
            (&self.nud, &self.led)
            (id, std::mem::take(&mut e.relisted))
            (map.get(key)).is_some_and(|ids| ids.binary_search_by(by_spelling).is_ok())
            ..
            ..
            ..
            .collect()
            .copied()
            .expect("a local") -= 1;
            .expect("an operator name has a name part");
            .filter(move |id| self.entries[id.0 as usize].bound_at(watermark))
            .filter_map(|id| fixity::section_of(text, self.name(id)).map(|kept| (id, kept)))
            .flatten()
            .is_some()
            .last_mut()
            .locals
            .next()
            .next()
            .parts()
            by_part,
            by_part,
            by_part,
            by_skeleton,
            by_skeleton,
            by_skeleton,
            changed: false,
            e.changed = false;
            entries,
            entries,
            entries,
            false => remove_sorted(map.get_mut(at), id, entries),
            FirstPart => (by_part, first),
            frames: 0,
            insert_sorted(list(by_part, part), id, entries);
            LastPart => (by_part, e.parts().last().expect("a part")),
            Layer::Frame => e.frames += 1,
            Layer::Frame => e.frames -= 1,
            Layer::Local(slot) => {
            Layer::Local(slot) => {
            Layer::Pending => e.pending += 1,
            Layer::Pending => e.pending -= 1,
            led,
            led,
            led,
            let by_spelling = |o: &OpId| match *o == id {
            let e = &mut self.entries[id.0 as usize];
            locals: Vec::new(),
            nud,
            nud,
            nud,
            OtherRole => (if is_led { nud } else { led }, first),
            PatElem::Hole => None,
            PatElem::Part(p) => Some(p.as_str()),
            pattern: fixity::pattern(name),
            pending: 0,
            relisted: false,
            remove_sorted(by_part.get_mut(part), id, entries);
            return id;
            return Vec::new();
            return;
            return;
            Role => (if is_led { led } else { nud }, first),
            self.changed.push(id);
            self.generation += 1;
            self.generation += 1;
            self.register(id);
            self.unregister(id);
            Skeleton => (by_skeleton, &*e.skeleton),
            skeleton: atoms::without_holes(name).into_boxed_str(),
            spelling: name.into(),
            true => insert_sorted(list(map, at), id, entries),
            }
            }
            };
        &'s self,
        &self,
        &self.entries[id.0 as usize].pattern
        &self.entries[id.0 as usize].spelling
        (3 + e.parts().count()) * (1 + e.spelling.len() / 8)
        (led, first)
        *self.entries[id.0 as usize]
        e.parts().all(|p| holds(&self.by_part, p) == e.bound())
        for part in e.parts() {
        for part in e.parts() {
        id
        ids.insert(at, id);
        ids.remove(at);
        if !atoms::has_a_hole(text) {
        if !bound {
        if !fixity::is_operator_name(name) {
        if !fixity::is_operator_name(name) {
        if !matches!(layer, Layer::Local(_)) {
        if !matches!(layer, Layer::Local(_)) {
        if !std::mem::replace(&mut self.entries[id.0 as usize].changed, true) {
        if !was_bound {
        if let Some(&id) = self.ids.get(name) {
        insert_sorted(list(by_skeleton, &e.skeleton), id, entries);
        insert_sorted(list(if is_led { led } else { nud }, first), id, entries);
        led: bool,
        let (here, there) = if is_led {
        let (is_led, first) = e.first();
        let (is_led, first) = e.first();
        let (is_led, first) = e.first();
        let (is_led, first) = e.first();
        let (map, at) = match key {
        let bound = e.bound();
        let changed = std::mem::take(&mut self.changed).into_iter();
        let e = &entries[id.0 as usize];
        let e = &entries[id.0 as usize];
        let e = &entries[id.0 as usize];
        let e = &mut self.entries[id.0 as usize];
        let e = &mut self.entries[id.0 as usize];
        let e = &self.entries[id.0 as usize];
        let e = &self.entries[id.0 as usize];
        let first = self
        let holds = |map: &TextMap<Box<str>, Vec<OpId>>, key: &str| {
        let id = *self.ids.get(name).expect("a name that was bound");
        let id = *self.ids.get(name).expect("a name that was bound");
        let id = *self.ids.get(name).expect("a name that was bound");
        let id = *self.ids.get(name).expect("unbinding a name that was bound");
        let id = OpId(u32::try_from(self.entries.len()).expect("operator names fit u32"));
        let id = self.intern(name);
        let led = matches!(self.pattern.first(), Some(PatElem::Hole));
        let map = if led { &self.led } else { &self.nud };
        let Self {
        let Self {
        let Self {
        let skeleton = atoms::without_holes(text);
        let was_bound = e.bound();
        let with_maps = changed.map(|id| {
        list.into_iter()
        list: Option<&'s Vec<OpId>>,
        map.insert(key.into(), Vec::new());
        match layer {
        match layer {
        match listed {
        part: &str,
        remove_sorted((if is_led { led } else { nud }).get_mut(first), id, entries);
        remove_sorted(by_skeleton.get_mut(&*e.skeleton), id, entries);
        self.bound_in(map.get(part), watermark)
        self.bound_in(self.by_part.get(part), watermark)
        self.bound_in(self.by_part.get(text), watermark)
        self.bound_in(self.by_skeleton.get(skeleton.as_str()), watermark)
        self.entries.len()
        self.entries.push(Entry {
        self.entries[id.0 as usize].bound_at(watermark)
        self.entries[id.0 as usize].frames = 0;
        self.entries[id.0 as usize].locals.last().copied()
        self.entries[id.0 as usize].relisted = true;
        self.entries[id.0 as usize].relisted = true;
        self.frames > 0 || self.pending > 0 || !self.locals.is_empty()
        self.frames > 0 || self.pending > 0 || self.locals.first().is_some_and(|&s| s < watermark)
        self.generation
        self.generation += 1;
        self.ids.contains_key(name)
        self.ids.insert(name.into(), id);
        self.note(id);
        self.note(id);
        self.pattern.iter().filter_map(|e| match e {
        use super::OpsKey::*;
        watermark: u32,
        watermark: u32,
        with_maps.collect()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self;
        } = self;
        } = self;
        } else {
        })
        });
        });
        };
        };
        };
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    ) -> impl Iterator<Item = OpId> + '_ {
    ) -> impl Iterator<Item = OpId> + 's {
    // ---- queries, at a watermark
    /// (does the pattern begin with a hole, its first name part)
    /// `led` — by spelling.
    /// `name` is bound in `layer` (no-op for a name that is not an operator's).
    /// A binding of the spelling has come or gone.
    /// A change to what a bound name denotes that binds nothing (a fixity declared).
    /// a local, by slot
    /// a member of the group being scoped
    /// a name of a block frame, or what its lines bring
    /// block frames binding it, and those whose lines bring one operator under it (not an ambiguous set)
    /// changed for it.
    /// changed.
    /// changed.
    /// Counts every change but the binding and unbinding of locals: two reads agree on all
    /// Do the part maps hold the spelling under each of its keys if it is bound anywhere, and under
    /// Enter a name that has just become bound into the part maps, at its place by spelling.
    /// first name part → the bound names whose pattern begins with it (prefix and closed use) …
    /// Has a spelling like `name` ever been bound?
    /// How many operator-shaped spellings are or were bound.
    /// Is `text` a name part of an operator usable here (R1)?
    /// Is the spelling bound at the watermark?
    /// it stands in [`OpIndex::changed`]
    /// it was entered into the part maps, or taken out, since [`OpIndex::take_changed`] was last called
    /// members of the group being scoped so named
    /// Move the index's innermost local of `name` one slot outward, and do not note the spelling as
    /// name part → the bound names it is a part of, by spelling
    /// none if it is not?
    /// One binding of `name` in `layer` is gone (for a local: the one in that slot, which is
    /// other layers iff they see one generation.
    /// part and three more, each of which may compare whole spellings.
    /// Put `name` into the list under one of its keys, or take it out, and do not note the spelling as
    /// Roughly the steps that [`OpIndex::is_listed_as_bound`] takes, at a step per eight bytes of
    /// Set the index's count of blocks binding `name` to zero, and do not note the spelling as changed.
    /// skeleton → the bound names with it, by spelling
    /// slots of the live locals so named, in binding order
    /// spelling compared and leaving out the logarithm of a list's length: one binary search per name
    /// spelling.
    /// Take a name no longer bound anywhere out of the part maps.
    /// the innermost so named — locals leave innermost first).
    /// The operators usable here that `text` is a section of, with the kept-hole masks, by
    /// The operators usable here whose pattern begins with `part` — after a leading hole when
    /// The operators usable here with `part` among their name parts, by spelling.
    /// The slot of the innermost live local of that spelling.
    /// the spelling with its holes deleted: what every section of it shares
    /// the spellings bound or unbound since [`OpIndex::take_changed`] was last called, each once
    /// The spellings bound or unbound since the last call, each with whether the part maps were
    /// … or with a hole and then it (infix and postfix use), by spelling
    by_part: TextMap<Box<str>, Vec<OpId>>,
    by_skeleton: TextMap<Box<str>, Vec<OpId>>,
    changed: bool,
    changed: Vec<OpId>,
    entries: Vec<Entry>,
    fn bound(&self) -> bool {
    fn bound_at(&self, watermark: u32) -> bool {
    fn bound_in<'s>(
    fn first(&self) -> (bool, &str) {
    fn intern(&mut self, name: &str) -> OpId {
    fn note(&mut self, id: OpId) {
    fn parts(&self) -> impl Iterator<Item = &str> {
    fn register(&mut self, id: OpId) {
    fn unregister(&mut self, id: OpId) {
    Frame,
    frames: u32,
    generation: u64,
    ids: TextMap<Box<str>, OpId>,
    if !map.contains_key(key) {
    if let Err(at) = ids.binary_search_by(|other| entries[other.0 as usize].spelling.cmp(spelling))
    if let Ok(at) = ids.binary_search_by(|other| entries[other.0 as usize].spelling.cmp(spelling)) {
    led: TextMap<Box<str>, Vec<OpId>>,
    let ids = ids.expect("a registered name is in each of its lists");
    let spelling = &entries[id.0 as usize].spelling;
    let spelling = &entries[id.0 as usize].spelling;
    Local(u32),
    locals: Vec<u32>,
    map.get_mut(key).expect("just ensured")
    nud: TextMap<Box<str>, Vec<OpId>>,
    pattern: Vec<PatElem>,
    Pending,
    pending: u32,
    pub(super) fn bind(&mut self, name: &str, layer: Layer) {
    pub(super) fn forget_untold(&mut self, name: &str) {
    pub(super) fn generation(&self) -> u64 {
    pub(super) fn has_met(&self, name: &str) -> bool {
    pub(super) fn innermost_local(&self, id: OpId) -> Option<u32> {
    pub(super) fn is_bound_at(&self, id: OpId, watermark: u32) -> bool {
    pub(super) fn is_listed_as_bound(&self, id: OpId) -> bool {
    pub(super) fn is_part(&self, text: &str, watermark: u32) -> bool {
    pub(super) fn len(&self) -> usize {
    pub(super) fn listing_steps(&self, id: OpId) -> usize {
    pub(super) fn move_innermost_local(&mut self, name: &str) {
    pub(super) fn name(&self, id: OpId) -> &str {
    pub(super) fn pattern(&self, id: OpId) -> &[PatElem] {
    pub(super) fn relist(&mut self, name: &str, key: super::OpsKey, listed: bool) {
    pub(super) fn sections_of(&self, text: &str, watermark: u32) -> Vec<(OpId, Vec<bool>)> {
    pub(super) fn starting_with(
    pub(super) fn take_changed(&mut self) -> Vec<(OpId, bool)> {
    pub(super) fn touch(&mut self) {
    pub(super) fn unbind(&mut self, name: &str, layer: Layer) {
    pub(super) fn with_part(&self, part: &str, watermark: u32) -> impl Iterator<Item = OpId> + '_ {
    relisted: bool,
    skeleton: Box<str>,
    spelling: Box<str>,
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`Scoper::check_ops` checks that they agree, in every build); what a name *denotes* stays with the
//! an event is proportional to the names it adds or removes, with a lookup of each where the next
//! assert.
//! but locals changes while a sequence is read, which [`OpIndex::generation`] lets the caller
//! Every query is asked *at a watermark*: locals in slots at or above it do not count. A
//! layer and is looked up there when an operator is actually met (`OpsHere::winner`). The cost of
//! of them a name part belongs to, which begin with a given part in each role, which a section
//! pattern's variables are already in scope for name lookup in its later items; the watermark is
//! sequence begins; the cost of a query to the few names sharing the queried part.
//! sequence is classified and resolved against the operators usable where it begins, while a
//! the depth of the context at its start, and behind a Σ binder the depth beneath that. Nothing
//! The operator-shaped names in scope, indexed for mixfix resolution (spec §2.4, R1/R2): which
//! the scope (locals, pending group members, block frames) reports its bindings here
//! through the one method that changes it, so that the index and the scope do not drift apart
//! token abbreviates — maintained as names are bound and unbound, never rebuilt. Each layer of
/// A layer of the scope an operator name can be bound in, innermost kind first.
/// Keep `ids` sorted by spelling; a name already there (a part occurring twice in it) stays once.
/// One operator-shaped spelling that is or was bound, with where it is bound now.
/// The list under `key`, made if absent (the key is copied only then).
fn insert_sorted(ids: &mut Vec<OpId>, id: OpId, entries: &[Entry]) {
fn list<'m>(map: &'m mut TextMap<Box<str>, Vec<OpId>>, key: &str) -> &'m mut Vec<OpId> {
fn remove_sorted(ids: Option<&mut Vec<OpId>>, id: OpId, entries: &[Entry]) {
impl Entry {
impl OpIndex {
pub(super) enum Layer {
pub(super) struct OpIndex {
struct Entry {
use antt_text::atoms;
use crate::fixity::{self, OpId, PatElem};
use crate::hash::TextMap;
}
}
}
}
}
}
}
}
