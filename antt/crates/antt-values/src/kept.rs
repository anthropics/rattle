



















                    *next += 1;
                    0
                    asked[1] - asked[0]
                    known.unwrap_or_else(|| own.any(|it| self.includes_by(&mut span, held, it)));
                    path.pop();
                    path.push((below, 0));
                    self.of_items.opens.insert((it, held), found);
                *next = if known.is_some() {
                .any(|it| it.len() > MOST[0])
                .iter()
                _ => {
                ask_once(machine(holder), |m| m, ((what, d, held), false), walk)
                drop(own);
                found =
                let known = self.of_items.opens.get(&(it, held)).copied();
                let mut own = self.faces_among(part(&self.of_items.reads, reads));
                let walk = |m: &mut Machine, held| m.walk(what, d, held);
                self.reads.note_all(part(&kept.reads, it.parts[0]));
                Some(&below) if !found => {
                work.extend(part(&kept.asked, it.parts[1]));
                }
                }
                } else {
                };
            *self = Kept::default();
            assert!(new, "a body leads back to its own definition");
            below.into_iter().for_each(|it| m.takes(it));
            faces: m.faces_among(reads).collect(),
            found,
            if !std::mem::replace(&mut it.read, true) {
            if *next == 0 && !found {
            let [reads, asked] = self.of_items.all[it as usize].parts;
            let it = &mut kept.all[it as usize];
            let new = first != key && begun.insert(first);
            m.aside = Some(other);
            m.meter.tick_steps(price + STEPS / u64::from(DEEP));
            m.of_items.first = None;
            m.reads.note_all(reads);
            m.takes(it);
            match part(&self.of_items.asked, asked).get(*next as usize) {
            None => ask_once(holder, machine, (key, true), find),
            parts,
            price,
            read,
            reads: reads.into(),
            return fact.then_some((None, false));
            return found;
            return found;
            return kept.asking.push(it);
            self.bindings = bindings;
            Some(&(what, d, held)) => {
            stopped.go_on()
            what: key.0,
            words: m.of_items.keys[from as usize..to as usize].into(),
            work.push(first);
            || [&self.words, &self.keys]
            || self.reads.len() > MOST[0]
            }
            }
            }
            }
        && [its, d] == [of, key.1.0 + 1]
        && let Some(&[its, d, from, to]) = m.of_items.of_rows.get(k)
        && let Some(place) = place_for(&m.of_items.lasted, key.0, key.1, true)
        (fact || what == KEYS).then_some(())?;
        (kept.all).push(Finding {
        (self.nested, self.too_deep) = (0, false);
        (self.walking, self.first, self.walked) = (false, None, 0);
        .map(|k| ((k % most) as usize, (k / most) as u32));
        // (each with how many of those that it asked for have been looked at)
        _ = place.set(Lasting {
        _ => return None,
        all.put(id, (0..of).map(|_| OnceLock::new()).collect());
        assert!(before == (m.meter.steps(), m.reads.noted().len()));
        catch(&mut *other, |m| m, |m| m.walk(key.0, key.1, key.2))
        Err(stopped) => {
        Err(Stopped::Limit(Limit::Steps | Limit::Rows)) if known => None,
        FACTS..WALKS if what >> 12 & 0xfff > 0 => (1, what >> 12 & 0xfff, what & 0xfff),
        false => Ok(it),
        found
        found
        if !it.is_some_and(|it| machine(holder).opens_a_seal(it, held)) {
        if !same
        if asked {
        if kept.nested > 0 {
        if kept.walking || !kept.is_given_up() && work.pop().is_none() {
        if let Some(first) = kept.first.take() {
        if m.of_items.nested > 0 && !walks {
        if self.of_items.nested > 0 {
        if walks { u64::MAX } else { STEPS },
        kept.asked.extend(below);
        kept.of_rows.resize(kept.of_rows.len().max(k + 1), [0; 4]);
        kept.of_rows[k] = [of, key.1.0 + 1, narrow(from as usize), narrow(to as usize)];
        kept.reads.extend(reads);
        kept.rows.insert(key, it);
        KEYS => (0, 1, 0),
        let (found, it) = ask(holder, machine, (what, d, Held::NONE), find);
        let (from, it) = (ends(kept), kept.all.len() as u32);
        let (it, from) = (it?, self.of_items.keys.len());
        let (mut path, mut found) = (vec![(it, 0)], false);
        let (to, read) = (ends(kept), false);
        let [from, to] = found.map(|n| narrow(n as usize));
        let before = (m.meter.steps(), m.reads.noted().len());
        let ends = |it: &Kept| [it.reads.len(), it.asked.len()].map(narrow);
        let fact = (FACTS..WALKS).contains(&what);
        let Finding { found, price, .. } = m.of_items.all[it as usize];
        let found = [from, self.of_items.keys.len()].map(|n| n as u64);
        let found = catch(holder, machine, |it| find(it, key.2));
        let found = find(holder, key.2);
        let found = match work.last() {
        let it = it.filter(|it| it.what == what);
        let it = place_for(&self.of_items.lasted, what, d, false).and_then(OnceLock::get);
        let kept = &mut machine(holder).of_items;
        let kept = &mut self.of_items;
        let m = machine(holder);
        let mut faces = it.iter().flat_map(|it| &it.faces);
        let mut span = std::mem::take(&mut self.of_items.span);
        let mut span = std::mem::take(&mut self.of_items.span);
        let mut work = vec![it];
        let opens = held != Held::NONE && faces.any(|&it| self.includes_by(&mut span, held, it));
        let parts = [0, 1].map(|k| [from[k], to[k]]);
        let rows = &mut m.of_items.of_rows;
        let same = self.bindings == bindings;
        limit(Limit::Steps)
        m.aside = Some(other);
        m.meter.floor(),
        m.meter.steps_beside(std::mem::take(&mut m.of_items.walked));
        m.of_items.first.get_or_insert(key);
        m.of_items.too_deep = true;
        m.takes(it);
        Ok(it) => Some(it),
        other.meter.own_steps()
        pay(m, 0);
        pay(m, price);
        place = Some(it);
        return (found, Some(it));
        return (None, None);
        return (Some([0; 2]), None);
        return (Some([from.into(), to.into()]), None);
        return (Some(found), None);
        return found;
        return None;
        rows.resize(rows.len().max(k + 1), [0; 4]);
        rows[k] = [of, key.1.0 + 1, from, to];
        same
        self.all.clear();
        self.asked.clear();
        self.asking.clear();
        self.first.is_some()
        self.keys.clear();
        self.meter.has_room(ROOM).then_some(())?;
        self.of_items.keys.extend(&it.words);
        self.of_items.span = span;
        self.of_items.span = span;
        self.opens.clear();
        self.reads.clear();
        self.reads.note_all(&it.reads);
        self.rows.clear();
        Some((Some(found), opens))
        STEPS
        swap(&mut m.need, &mut other.need);
        swap(&mut m.of_items, &mut other.of_items);
        swap(m, &mut other);
        swap(machine(holder), &mut other);
        true => Err(Stopped::Limit(Limit::Steps)),
        u64::MAX,
        while let Some(&mut (it, ref mut next)) = path.last_mut() {
        while let Some(it) = work.pop() {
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
        });
        });
        };
    &all[from as usize..to as usize]
    (found, place)
    (k.max(of) < 1 << 12).then_some(FACTS | u64::from(row) << 24 | (of << 12 | k) as u64)
    (key, asked): (Key, bool),
    (m.of_items.nested, m.of_items.walking) = (m.of_items.nested + 1, walks);
    (m.of_items.nested, m.of_items.walking) = (m.of_items.nested - 1, false);
    (what, d, held): Key,
    );
    // (a row is read off in place: it names, and does nothing that is counted or noted)
    // (of those under way, that is known of the first alone)
    /// A task reads what the finding has read, and those that it asked for; a finding notes that it asks.
    /// a walk is under way, and this one has to be made before it
    /// Answers to questions from `ROWS` on for which nothing was read or paid. Question `ROWS + k` has slot `k % MOST[1]`,
    /// by question, definition and the symbols that hold: a place in `all`
    /// For a task. False: `bindings` has grown, and all that was kept is dropped.
    /// for answers that are longer; the same of `KEYS`, which end with the task
    /// how many bindings had been taken in, and bodies taken back
    /// how many findings are under way, one for the other; they are too many
    /// of the sealed constants among them
    /// places in `all`; the same of the findings under way
    /// the steps of walks that the task has yet to pay
    /// whether these symbols open a seal that a finding met, or one that it asked for
    /// which holds `k / MOST[1]`, the definition plus one, and the answer; a later one takes the slot.
    /// With whether these symbols open a seal that it met.
    all.find(id)?.get(k as usize)
    all: Vec<Finding>,
    ask(holder, machine, (what, d, held), find).0
    asked: Vec<u32>,
    asking: Vec<u32>,
    bindings: usize,
    faces: Box<[Held]>,
    find: impl Fn(&mut S, Held) -> [u64; 2] + Copy,
    find: impl Fn(&mut S, Held) -> [u64; 2] + Copy,
    find: impl Fn(&mut S, Held) -> [u64; 2],
    first: Option<Key>,
    fn has_lasted(&mut self, (what, d, held): Key) -> Option<(Found, bool)> {
    fn opens_a_seal(&mut self, it: u32, held: Held) -> bool {
    fn takes(&mut self, it: u32) {
    found: Found,
    holder: &mut S,
    holder: &mut S,
    holder: &mut S,
    if found.is_ok() && m.of_items.is_given_up() {
    if held != Held::NONE && (FACTS..WALKS).contains(&what) {
    if held != Held::NONE && lasted.is_none() {
    if let (Some((k, of)), 0) = (row, m.of_items.nested) {
    if let (Some((k, of)), Some([from, to]), [], [], 0) = (row, found, reads, &below[..], price) {
    if let (Some([from, to]), true) = (found, alone)
    if let Some(&it) = m.of_items.rows.get(&key) {
    if let Some((found, false)) = lasted {
    if let Some((k, of)) = row
    if m.of_items.nested == 0 {
    if m.of_items.nested == DEEP && !walks {
    if new && all.find(id).is_none() {
    if walks && m.of_items.walking {
    key: Key,
    lend(m, &mut other);
    lend(m, &mut other);
    let (all, id) = (all.as_ref()?, 2 * d.0 + kind);
    let (from, told) = (m.of_items.asking.len(), m.need.told);
    let (kept, mut place) = (&mut m.of_items, None);
    let (kind, of, k) = match what {
    let (mut work, mut begun) = (Vec::new(), Set::default());
    let alone = alone && (m.need.felt, other.recurring) == (None, None) && other.broke.is_empty();
    let alone = told == m.need.told && below.is_empty() && key.2 == Held::NONE;
    let below = m.of_items.asking.split_off(from);
    let found = found.and_then(|it| match m.of_items.too_deep {
    let found = if walks {
    let found = match found {
    let known = m.of_items.nested == 0 || !m.of_items.too_deep;
    let lasted = machine(holder).has_lasted((what, d, held));
    let lend = |m: &mut Machine<'h>, other: &mut Machine<'h>| {
    let m = machine(holder);
    let m = machine(holder);
    let most = MOST[1] as u64;
    let mut other = m.take_aside();
    let pay = |m: &mut Machine, price: u64| {
    let price = if found.is_ok() {
    let reads = other.reads.noted();
    let row = (key.0.checked_sub(ROWS).filter(|_| key.0 < FACTS))
    let walks = key.0 >= WALKS;
    loop {
    m.aside = Some(other);
    m.audit.takes_from(&mut other.audit);
    m.broke.append(&mut other.broke);
    m.of_items.too_deep &= !known;
    m.of_items.walked += if walks { price } else { 0 };
    m.recurring = other.recurring.or(m.recurring);
    machine: impl Fn(&mut S) -> &mut Machine<'h> + Copy,
    machine: impl Fn(&mut S) -> &mut Machine<'h> + Copy,
    machine: impl Fn(&mut S) -> &mut Machine<'h> + Copy,
    nested: u32,
    of_rows: Vec<[u32; 4]>,
    opens: Map<(u32, Held), bool>,
    other.begin(
    other.owed.clear();
    parts: [[u32; 2]; 2],
    pay(m, price);
    price: u64,
    pub keys: Vec<u64>,
    pub words: Vec<u64>,
    pub(crate) fn begin(&mut self, bindings: usize) -> bool {
    pub(crate) fn is_given_up(&self) -> bool {
    pub(crate) lasted: Option<Lasted>,
    read: bool,
    reads: Box<[(u32, u32)]>,
    reads: Vec<(u32, u32)>,
    rows: Map<Key, u32>,
    span: (Held, Span),
    too_deep: bool,
    walked: u64,
    walking: bool,
    what: u64,
    words: Box<[u64]>,
    {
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
    } else {
    } else {
    } else {
    });
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Default)]
) -> (Found, Option<u32>) {
) -> (Found, Option<u32>) {
) -> Found {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! for the task, with what was read for it. Later tasks have what has read nothing, and what is [`Lasting`].
//! What is found of items alone. It is found on a machine aside, so that no value or term of it is a task's. It is kept
/// `new`: it is made if it is not there.
/// A finding pays for those that it asks for, kept or not, and so much more that none stands on more than so many.
/// A walk that needs another is given up, and made again after it, so that the stack does not turn on what is kept.
/// An answer for all threads, to `KEYS` or to a [`fact`] where no symbol holds. It rests on items and on bodies that are never
/// An answer, its price, its own parts of `reads` and `asked`, and whether the task has read it.
/// By the definition and the kind of question. They go when more bindings are taken in.
/// From here on, two for each row of the session's table.
/// like that to `KEYS`. There is none where symbols open a seal that it met.
/// More stack than a finding takes in practice: 4 KiB a step. A task with less finds everything anew, so that the stack does not turn on other tasks.
/// open a seal that it met there: `find` may look at symbols in no other way.
/// Question `k` of `of` about a row of the session's table; with `of` 0 it does not last. Its answer is a part of [`Kept::keys`],
/// taken back, and on no other finding. Whoever takes it reads what it has read.
/// The questions from this number on are walks over texts, which compute nothing. They have no bound but the task's.
/// The questions. Those of forced.rs lie from `WALKS` on.
/// The steps that one finding may take; how many words or reads, and how many answers about rows, are kept.
/// The types of an eliminator's parameters, motives and methods.
/// What `find` gives where these symbols hold; none, if it met a limit. It is what it gives where none holds, unless they
/// With its place, if it has read something. `asked`: by the machine, and not for a walk that was given up.
const DEEP: u32 = 32;
const FACTS: u64 = 1 << 62;
const MOST: [usize; 2] = [1 << 17, 1 << 14];
const ROOM: usize = (STEPS as usize) << 12;
const STEPS: u64 = 1 << 12;
fn ask<'h, S>(
fn ask_once<'h, S>(
fn part<T>(all: &[T], [from, to]: [u32; 2]) -> &[T] {
fn place_for(all: &Option<Lasted>, what: u64, d: DefId, new: bool) -> Option<&OnceLock<Lasting>> {
impl Kept {
impl Machine<'_> {
pub const KEYS: u64 = 64;
pub const PREMISES: u64 = 66;
pub const ROWS: u64 = 68;
pub const SHARED: u64 = 67;
pub const TYPE_OF_CON: u64 = 65;
pub fn fact(row: u32, k: usize, of: usize) -> Option<u64> {
pub fn of_item<'h, S>(
pub struct Kept {
pub type Found = Option<[u64; 2]>;
pub(crate) const WALKS: u64 = 1 << 63;
pub(crate) struct Lasting {
pub(crate) type Lasted = Arc<Rows<Box<[OnceLock<Lasting>]>>>;
struct Finding {
type Key = (u64, DefId, Held);
use crate::globals::{DefId, Rows};
use crate::hash::{Map, Set};
use crate::held::{Held, Span};
use crate::limit::{Limit, limit, narrow};
use crate::machine::Machine;
use crate::view::{Stopped, catch};
use std::mem::swap;
use std::sync::{Arc, OnceLock};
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
