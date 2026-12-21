
































                    .get()
                    .map_or(&[], |it| it.own()),
                    .mentions
                    all.push(d.0);
                    break;
                    let new = it.mark(id, bits | bit(Interface));
                    Marks::brought(g, id, new, &mut lists);
                    short(self.gift(DefId(id)).mentions.get().expect("given"), t)
                &mut all,
                (_, Given::Body(t)) => {
                (Body::Defined(t), _) => short(&item.mentions, t),
                .filter(|k| read >> k & 1 == 1)
                .filter(|row| row[0] != 0)
                .for_each(|k| each(table << 2 | k, outer));
                .for_each(|named| bring(named, 0));
                .into_iter()
                .into_iter()
                _ => None,
                continue;
                false
                if bits != 0 || word & ELIMINATED != 0 {
                if let Node::Def(d, _) = node {
                if word == id && more == 0 {
                item.mentions.own(),
                let at = self.row(row[0] - 1);
                let bits = more & !bit(Native) | (u32::from(met) * bit(Native));
                let id = word & !MARKS;
                let met = (word != id || more & bit(Native) != 0) && bound.contains(&Some(id));
                prefetch(word);
                return true;
                row.set(Some(([d.0, self.epoch], self.g.data(d))));
                row.set(Some(([r.0, self.epoch], self.g.record(r))));
                self.g.data(d)
                self.g.record(r)
                self.gift(DefId(id))
                self.reads.note(Read::Text, d.0);
                self.reads.note(Read::Text, r.0);
                self.rows[at] = row;
                short(&item.mentions, def.ty).into_iter().chain(body),
                table == 0 && read & bit(Native) != 0 && matches!(g.item(id).decl, Decl::Def(_));
                to.push((named, more));
                told(read) | (u32::from(opened) * bit(Body)) | (u32::from(looked) * bit(Interface));
                work.extend(self.named_by(id));
                }
                }
                }
                }
            (0..4)
            );
            .for_each(|&it| _ = self.0.borrow_mut().mark(it & !MARKS, bit(Read::Interface)));
            // (a built-in definition may not have been named)
            // (a list is in order, so that the marked words come last)
            ],
            _ => [&[]; 2],
            _ => {
            _ => {
            any_node(&self.terms, t, seen, |node| {
            at = (at + 1) & last;
            body = t.0;
            body => body == Body::Axiom,
            Body::Late => self.given(d) == Given::Never,
            bring(g.item(id).mentions.own(), new & bit(Native));
            Decl::Def(_) => [item.mentions.own(), item.mentions.more()],
            Decl::Def(def) if def.body == Body::Late => [
            for &word in named.iter().rev() {
            for row in std::mem::replace(&mut self.rows, wider)
            g.body_mentions(id)
            if id == late.0 {
            if id >= floor && level(id) >= floor && seen.insert(id) {
            if let Some(word) = named.last() {
            if outer == u32::MAX {
            it.items.clear();
            it.items.shrink_to(1 << 12);
            it.rows.clear();
            it.rows.resize(128, [0; 2]);
            it.rows.shrink_to(1 << 12);
            let (read, (table, outer)) = (it.read(id), g.outer(ItemId(id)));
            let answered =
            let body = match (def.body, self.given(DefId(id))) {
            let id = word & !MARKS;
            let looked = read & (bit(Text) | bit(Bound)) != 0;
            let opened = answered || read & bit(Bound) != 0;
            let read =
            let short = |it: &Mentions, t| (!it.whole()).then_some(t);
            let wider = vec![[0; 2]; 4 * self.rows.len()];
            Marks::brought(g, id, it.read(id), &mut lists);
            next += 1;
            prefetch(g.item(id));
            self.defs_in(
            self.gift(d).mentions.get_or_init(|| kept);
            self.items.push(id);
            Some((at, it)) if at == [d.0, self.epoch] => it,
            Some((at, it)) if at == [r.0, self.epoch] => it,
            want(!self.lead_to(d, mentions, &mut lowered), CIRCLE)?;
            {
            }
            }
            }
            }
            }
            }
            }
            }
            });
            };
        (it.items.iter().map(|&id| id << 6 | told(it.read(id)) & 63)).collect()
        (it.rows.iter_mut()).for_each(|row| row[1] = told(row[1]));
        (named.iter())
        (noted.iter()).for_each(|&word| _ = it.mark(word >> 6, word & 63));
        (other.items.iter()).for_each(|&id| _ = it.mark(id, other.read(id)));
        all
        at
        bits & !read
        false
        for &id in &it.items {
        for &id in &it.items {
        for &id in &it.items {
        for t in terms {
        if !it.items.is_empty() || it.rows.is_empty() {
        if let Decl::Def(def) = &item.decl {
        if let Some((t, mentions, kept)) = gift {
        if new & (bit(Text) | bit(Native)) != 0 {
        if new & bit(Body) != 0 {
        if was == 0 && 2 * self.items.len() > self.rows.len() {
        if was == 0 {
        it
        it.reset();
        let (floor, mut work, mut seen) = (level(late.0), named.to_vec(), Set::default());
        let (mut it, other) = (self.0.borrow_mut(), other.0.borrow());
        let [was, read] = self.rows[at];
        let at = self.row(id);
        let bound = g.bound.each_ref().map(|d| d.get().map(|d| d.0));
        let it = self.0.borrow();
        let it = self.0.get_mut();
        let it = self.0.get_mut();
        let item = self.item(id);
        let item = self.item(id);
        let last = self.rows.len() - 1;
        let level = |id: u32| lowered.get(&id).copied().unwrap_or(id);
        let mut all = [item.mentions.own(), self.body_mentions(id)[1]].concat();
        let mut at = (id.wrapping_mul(0x9E37_79B9) >> (last as u32).leading_zeros()) as usize;
        let mut body = 1;
        let mut bring = |named: &'g [u32], more| {
        let mut it = Reads::default();
        let mut it = self.0.borrow_mut();
        let mut lists = vec![(own, bit(Interface))];
        let mut lowered = self.gifts.lock().unwrap_or_else(|e| e.into_inner());
        let mut lowered = self.gifts.lock().unwrap_or_else(|e| e.into_inner());
        let mut next = 0;
        let row = &self.datas[d.0 as usize % self.datas.len()];
        let row = &self.records[r.0 as usize % self.records.len()];
        let seen = &mut Default::default();
        lowered.extend(seen.into_iter().map(|id| (id, floor)));
        match &item.decl {
        match row.get() {
        match row.get() {
        match self.def(d).body {
        Ok(())
        self.0.borrow().read(item) & bit(kind) != 0
        self.0.borrow_mut().mark(item, bit(kind));
        self.def(d).body == Body::Late && self.given(d) == Given::Not
        self.epoch.fetch_add(1, Release);
        self.gift(d).at.store(self.epoch.load(Relaxed), Relaxed);
        self.gift(d).body.store(body, Release);
        self.noted()
        self.rows[at] = [id + 1, read | bits];
        self.rows[self.row(id)][1]
        use Read::*;
        use Read::*;
        want(!self.lead_to(d, mentions, &mut lowered), CIRCLE)
        want(self.waits(d), "DuplicateDefinition")?;
        while let Some(&(named, more)) = lists.get(next) {
        while let Some(word) = work.pop() {
        while self.rows[at][0] != id + 1 && self.rows[at][0] != 0 {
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
        };
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    /// (`own`), and, in the texts that were read, the sorts of the literals and the declarations that are eliminated.
    /// A body with its mentions and what is kept of them, or none for ever.
    /// a definition was seen to be no seal, which its body's read says too
    /// a definition's type or a declaration was looked at
    /// a symbol was assumed; on the wire, its body was read
    /// Adds the definitions that these terms name.
    /// Adds what [`Reads::noted`] gave, and counts the interfaces of what is noted now in the same way.
    /// All on which the answer rests, as on the wire: what was noted, the interface of what the part's terms mention
    /// an item's id plus one, and what was read of it; a power of two, at most half of them taken
    /// Gives the bits that are new.
    /// It has no body, and gets none.
    /// its level is its id, or what `lowered` has.
    /// Refuses a body that leads back to the definition.
    /// The item's row, or the free row where it belongs.
    /// The lists of mentions that these new reads of an item bring, each with what it hands on.
    /// The same, with the interfaces of these.
    /// unfolded, or found wanting; of a sealed constant: opened
    /// What was noted, to be handed to [`Reads::again`].
    /// Whether these items lead to `late` through types, bodies and declarations. An item leads to none of a higher level:
    1 << kind as u32
    Body,
    Bound,
    fn body_mentions(&self, id: u32) -> [&[u32]; 2] {
    fn brought<'g>(g: &'g Globals, id: u32, new: u32, to: &mut Vec<(&'g [u32], u32)>) {
    fn lead_to(&self, late: DefId, named: &[u32], lowered: &mut Map<u32, u32>) -> bool {
    fn mark(&mut self, id: u32, bits: u32) -> u32 {
    fn named_by(&self, id: u32) -> Vec<u32> {
    fn read(&self, id: u32) -> u32 {
    fn row(&self, id: u32) -> usize {
    Interface,
    items: Vec<u32>,
    Kind,
    let kind = read & (bit(Read::Kind) | bit(Read::Body)) == bit(Read::Kind);
    Native,
    pub fn add(&self, other: &Reads) {
    pub fn again(&self, noted: &[u32]) {
    pub fn all<'a>(&mut self, g: &'a Globals, own: &'a [u32], mut each: impl FnMut(u8, u32)) {
    pub fn assumed(&self, d: DefId) -> bool {
    pub fn data_decl(&self, d: DataId) -> &'h Data {
    pub fn defs_in(&self, terms: impl IntoIterator<Item = Tm>, all: &mut Vec<u32>) {
    pub fn give(&self, d: DefId, gift: Option<(Tm, &[u32], Mentions)>) -> Res {
    pub fn has(&self, kind: Read, item: u32) -> bool {
    pub fn may_give(&self, d: DefId, mentions: &[u32]) -> Res {
    pub fn new() -> Reads {
    pub fn note(&self, kind: Read, item: u32) {
    pub fn noted(&self) -> Noted {
    pub fn noted_with(&self, named: &[u32]) -> Noted {
    pub fn record_decl(&self, r: RecId) -> &'h Record {
    pub fn reset(&mut self) {
    pub fn waits(&self, d: DefId) -> bool {
    Rank,
    read | (u32::from(kind) * bit(Read::Interface))
    rows: Vec<[u32; 2]>,
    Text,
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
#[derive(Clone, Copy)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What an answer rests on, and where a body leads.
/// Beside that, by an eliminator, whose node holds the declaration's counts.
/// Items, each above the six bits of what was read of it.
/// On a mention of a data declaration: by a literal, a constructor or an eliminator, whose type has constructors.
/// The first four have the numbers of the wire.
/// Whoever looks at an item notes it, also where the machine is only borrowed.
/// With the interface, if it was seen to be no seal and its body was not read.
const _: () = assert!(MAX_ROWS <= 1 << 26);
const CIRCLE: &str = "UnknownDefinition";
const fn bit(kind: Read) -> u32 {
fn told(read: u32) -> u32 {
impl Globals {
impl Marks {
impl Reads {
impl<'h> Machine<'h> {
pub const ELIMINATED: u32 = 1 << 30;
pub const LITERAL: u32 = 1 << 31;
pub const MARKS: u32 = LITERAL | ELIMINATED;
pub enum Read {
pub struct Reads(RefCell<Marks>);
pub type Noted = Box<[u32]>;
struct Marks {
use crate::data::any_node;
use crate::globals::*;
use crate::hash::{Map, Set};
use crate::limit::{Res, want};
use crate::machine::Machine;
use crate::raw::prefetch;
use crate::term::{Node, Tm};
use std::cell::RefCell;
use std::sync::atomic::Ordering::{Relaxed, Release};
}
}
}
}
}
}
}
}
