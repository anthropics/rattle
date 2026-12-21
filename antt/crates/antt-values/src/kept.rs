// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is found of items alone. It is found on a machine aside, so that no value or term of it is a task's. It is kept
//! for the task, with what was read for it. Later tasks have what has read nothing, and what is [`Lasting`].

use crate::globals::{DefId, Rows};
use crate::hash::{Map, Set};
use crate::held::{Held, Span};
use crate::limit::{Limit, limit, narrow};
use crate::machine::Machine;
use crate::view::{Stopped, catch};
use std::mem::swap;
use std::sync::{Arc, OnceLock};

pub type Found = Option<[u64; 2]>;
type Key = (u64, DefId, Held);

/// The questions. Those of forced.rs lie from `WALKS` on.
pub const KEYS: u64 = 64;
pub const TYPE_OF_CON: u64 = 65;
pub const PREMISES: u64 = 66;
/// The types of an eliminator's parameters, motives and methods.
pub const SHARED: u64 = 67;
/// From here on, two for each row of the session's table.
pub const ROWS: u64 = 68;
const FACTS: u64 = 1 << 62;

/// Question `k` of `of` about a row of the session's table; with `of` 0 it does not last. Its answer is a part of [`Kept::keys`],
/// like that to `KEYS`. There is none where symbols open a seal that it met.
pub fn fact(row: u32, k: usize, of: usize) -> Option<u64> {
    (k.max(of) < 1 << 12).then_some(FACTS | u64::from(row) << 24 | (of << 12 | k) as u64)
}

/// An answer for all threads, to `KEYS` or to a [`fact`] where no symbol holds. It rests on items and on bodies that are never
/// taken back, and on no other finding. Whoever takes it reads what it has read.
pub(crate) struct Lasting {
    what: u64,
    words: Box<[u64]>,
    reads: Box<[(u32, u32)]>,
    /// of the sealed constants among them
    faces: Box<[Held]>,
}

/// By the definition and the kind of question. They go when more bindings are taken in.
pub(crate) type Lasted = Arc<Rows<Box<[OnceLock<Lasting>]>>>;

/// `new`: it is made if it is not there.
fn place_for(all: &Option<Lasted>, what: u64, d: DefId, new: bool) -> Option<&OnceLock<Lasting>> {
    let (kind, of, k) = match what {
        KEYS => (0, 1, 0),
        FACTS..WALKS if what >> 12 & 0xfff > 0 => (1, what >> 12 & 0xfff, what & 0xfff),
        _ => return None,
    };
    let (all, id) = (all.as_ref()?, 2 * d.0 + kind);
    if new && all.find(id).is_none() {
        all.put(id, (0..of).map(|_| OnceLock::new()).collect());
    }
    all.find(id)?.get(k as usize)
}

#[derive(Default)]
pub struct Kept {
    /// how many bindings had been taken in, and bodies taken back
    bindings: usize,
    /// by question, definition and the symbols that hold: a place in `all`
    rows: Map<Key, u32>,
    all: Vec<Finding>,
    /// Answers to questions from `ROWS` on for which nothing was read or paid. Question `ROWS + k` has slot `k % MOST[1]`,
    /// which holds `k / MOST[1]`, the definition plus one, and the answer; a later one takes the slot.
    of_rows: Vec<[u32; 4]>,
    /// how many findings are under way, one for the other; they are too many
    nested: u32,
    too_deep: bool,
    /// a walk is under way, and this one has to be made before it
    walking: bool,
    first: Option<Key>,
    /// the steps of walks that the task has yet to pay
    walked: u64,
    reads: Vec<(u32, u32)>,
    /// places in `all`; the same of the findings under way
    asked: Vec<u32>,
    asking: Vec<u32>,
    /// whether these symbols open a seal that a finding met, or one that it asked for
    opens: Map<(u32, Held), bool>,
    span: (Held, Span),
    /// for answers that are longer; the same of `KEYS`, which end with the task
    pub words: Vec<u64>,
    pub keys: Vec<u64>,
    pub(crate) lasted: Option<Lasted>,
}

/// An answer, its price, its own parts of `reads` and `asked`, and whether the task has read it.
#[derive(Clone, Copy)]
struct Finding {
    found: Found,
    price: u64,
    parts: [[u32; 2]; 2],
    read: bool,
}

fn part<T>(all: &[T], [from, to]: [u32; 2]) -> &[T] {
    &all[from as usize..to as usize]
}

/// The steps that one finding may take; how many words or reads, and how many answers about rows, are kept.
const STEPS: u64 = 1 << 12;
const MOST: [usize; 2] = [1 << 17, 1 << 14];
/// A finding pays for those that it asks for, kept or not, and so much more that none stands on more than so many.
const DEEP: u32 = 32;
/// More stack than a finding takes in practice: 4 KiB a step. A task with less finds everything anew, so that the stack does not turn on other tasks.
const ROOM: usize = (STEPS as usize) << 12;
/// The questions from this number on are walks over texts, which compute nothing. They have no bound but the task's.
pub(crate) const WALKS: u64 = 1 << 63;

impl Kept {
    /// For a task. False: `bindings` has grown, and all that was kept is dropped.
    pub(crate) fn begin(&mut self, bindings: usize) -> bool {
        (self.nested, self.too_deep) = (0, false);
        (self.walking, self.first, self.walked) = (false, None, 0);
        let same = self.bindings == bindings;
        if !same
            || [&self.words, &self.keys]
                .iter()
                .any(|it| it.len() > MOST[0])
            || self.reads.len() > MOST[0]
        {
            *self = Kept::default();
            self.bindings = bindings;
        }
        self.rows.clear();
        self.opens.clear();
        self.all.clear();
        self.reads.clear();
        self.asked.clear();
        self.asking.clear();
        self.keys.clear();
        same
    }

    pub(crate) fn is_given_up(&self) -> bool {
        self.first.is_some()
    }
}

impl Machine<'_> {
    /// A task reads what the finding has read, and those that it asked for; a finding notes that it asks.
    fn takes(&mut self, it: u32) {
        let kept = &mut self.of_items;
        if kept.nested > 0 {
            return kept.asking.push(it);
        }
        let mut work = vec![it];
        while let Some(it) = work.pop() {
            let it = &mut kept.all[it as usize];
            if !std::mem::replace(&mut it.read, true) {
                self.reads.note_all(part(&kept.reads, it.parts[0]));
                work.extend(part(&kept.asked, it.parts[1]));
            }
        }
    }

    /// With whether these symbols open a seal that it met.
    fn has_lasted(&mut self, (what, d, held): Key) -> Option<(Found, bool)> {
        let fact = (FACTS..WALKS).contains(&what);
        (fact || what == KEYS).then_some(())?;
        if self.of_items.nested > 0 {
            return fact.then_some((None, false));
        }
        self.meter.has_room(ROOM).then_some(())?;
        let mut span = std::mem::take(&mut self.of_items.span);
        let it = place_for(&self.of_items.lasted, what, d, false).and_then(OnceLock::get);
        let it = it.filter(|it| it.what == what);
        let mut faces = it.iter().flat_map(|it| &it.faces);
        let opens = held != Held::NONE && faces.any(|&it| self.includes_by(&mut span, held, it));
        self.of_items.span = span;
        let (it, from) = (it?, self.of_items.keys.len());
        self.reads.note_all(&it.reads);
        self.of_items.keys.extend(&it.words);
        let found = [from, self.of_items.keys.len()].map(|n| n as u64);
        Some((Some(found), opens))
    }

    fn opens_a_seal(&mut self, it: u32, held: Held) -> bool {
        // (each with how many of those that it asked for have been looked at)
        let (mut path, mut found) = (vec![(it, 0)], false);
        let mut span = std::mem::take(&mut self.of_items.span);
        while let Some(&mut (it, ref mut next)) = path.last_mut() {
            let [reads, asked] = self.of_items.all[it as usize].parts;
            if *next == 0 && !found {
                let known = self.of_items.opens.get(&(it, held)).copied();
                let mut own = self.faces_among(part(&self.of_items.reads, reads));
                found =
                    known.unwrap_or_else(|| own.any(|it| self.includes_by(&mut span, held, it)));
                drop(own);
                *next = if known.is_some() {
                    asked[1] - asked[0]
                } else {
                    0
                };
            }
            match part(&self.of_items.asked, asked).get(*next as usize) {
                Some(&below) if !found => {
                    *next += 1;
                    path.push((below, 0));
                }
                _ => {
                    self.of_items.opens.insert((it, held), found);
                    path.pop();
                }
