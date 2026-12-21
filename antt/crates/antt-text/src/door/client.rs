// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The elaborator's end.

use super::write::{Writer, def, item_in};
use super::{Bytes, Door, Kernel, LIMITS, Map, number, numbered, part, put};
use crate::hashed::Set;
use antt_terms::behind::{Answer, Asked, Behind, Copies, Said};
use antt_terms::data::DataSig;
use antt_terms::globals::{DefBody, ItemRef, Statement, TaskCost};
use antt_terms::prelude::{BUILT_IN, NAMES};
use antt_terms::published::Showing;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, Tm, TmId};
use antt_terms::trace::ReadKind;
use antt_terms::trust::Admission;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

struct Connection {
    door: Box<dyn Door>,
    w: Writer,
    answer: Vec<u8>,
}

/// What the kernel holds, and whether with its body: by table and id.
#[derive(Default)]
struct Sent([Vec<Option<bool>>; 3], Vec<Option<(TmId, [u64; 2])>>);

impl Sent {
    fn get(&self, item: ItemRef) -> Option<bool> {
        let (table, id) = number(item);
        *self.0[table as usize].get(id as usize)?
    }

    fn insert(&mut self, item: ItemRef, whole: bool) {
        let (table, id) = number(item);
        let all = &mut self.0[table as usize];
        all.resize(all.len().max(id as usize + 1), None);
        all[id as usize] = Some(whole);
    }

    /// It has checked `ty`, the type of `d`, which will hold the body of a seal, at this cost.
    fn has_typed(&mut self, d: DefId, ty: TmId, cost: &TaskCost) {
        self.insert(ItemRef::Def(d), false);
        self.1.resize(self.1.len().max(d.0 as usize + 1), None);
        self.1[d.0 as usize] = Some((ty, [cost.steps, cost.peak_charged_bytes]));
    }
}

pub struct Client<K: ?Sized> {
    kernel: Box<K>,
    /// [`Client::whole`]
    whole: bool,
    /// [`Client::trusting_the_rest`]
    trusting: bool,
    stopped: OnceLock<ResourceLimitExceeded>,
    idle: Mutex<Vec<Connection>>,
    sent: RwLock<Sent>,
    /// how many bodies have been given; it moves before `sent` says so
    gifts: AtomicU32,
    /// held while items go over on trust, so that each goes once
    sending: Mutex<()>,
    sigs: Mutex<Map<DataId, DataSig>>,
    /// definitions whose bodies were to be given before a task saw them
    due: Mutex<Vec<DefId>>,
    /// Of a symbol: the definitions that hold the bodies of its seals. The kernel gets those bodies when a frame names the symbol (`None`: that has happened).
    opens: RwLock<Map<DefId, Option<Vec<DefId>>>>,
    bindings: Mutex<Vec<(ItemRef, Vec<u8>)>>,
    /// for parts that stand alone
    spare: Mutex<Vec<Writer>>,
    copy: std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>>,
}

impl<K: ?Sized> std::fmt::Debug for Client<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the kernel")
    }
}

fn is_built_in(item: ItemRef) -> bool {
    matches!(item, ItemRef::Def(d) if d.0 < BUILT_IN)
}

/// The end of the name of a definition that holds the body of a seal.
const HOLDS: &str = ".@unfolding";

const LOST: &str = "bug in antt: the kernel does not answer; please report it";

impl<K: Kernel + ?Sized> Client<K> {
    pub fn of(kernel: Box<K>) -> Client<K> {
        Client {
            kernel,
            whole: false,
            trusting: false,
            stopped: OnceLock::new(),
            idle: Mutex::default(),
            sent: RwLock::default(),
            gifts: AtomicU32::new(0),
            sending: Mutex::default(),
            sigs: Mutex::default(),
            copy: Default::default(),
            due: Mutex::default(),
            opens: RwLock::default(),
            bindings: Mutex::new(Vec::from_iter((0..).zip(NAMES).map(|(id, name)| {
                let mut w = Writer::default();
                w.out.push(part::BUILT_IN);
                put(&mut w.out, id);
                w.text(name);
                (ItemRef::Def(DefId(id)), w.out)
            }))),
            spare: Mutex::default(),
        }
    }

    /// For `antt-proved`, whose proof leaves out what came on trust: a definition that has its body goes over with it, to be checked and kept. It is sent no part 9, node 53 or judgment of kind 3.
    pub fn whole(self) -> Client<K> {
        let whole = true;
        Client { whole, ..self }
    }

    /// For a kernel that does not decide: what the session holds and this kernel did not admit goes over on trust.
    pub(super) fn trusting_the_rest(self) -> Client<K> {
        let trusting = true;
        Client { trusting, ..self }
    }

    fn alone(&self, write: impl FnOnce(&mut Writer)) -> Vec<u8> {
        let mut w = self.spare.lock().expect(LOST).pop().unwrap_or_default();
        write(&mut w);
        let out = w.afresh();
        self.spare.lock().expect(LOST).push(w);
        out
    }

    fn written(&self, [steps, bytes]: [u64; 2], write: impl FnOnce(&mut Writer)) -> Connection {
        let idle = self.idle.lock().expect(LOST).pop();
        let mut c = idle.unwrap_or_else(|| Connection {
            door: self.kernel.connect(),
            w: Writer::nameless(),
            answer: Vec::new(),
        });
        c.w.out.clear();
        c.w.named.clear();
        c.w.symbols.clear();
        (c.w.own, c.w.its_face, c.w.stated) = (None, None, None);
        (c.w.holds, c.w.alone) = (false, false);
        put(&mut c.w.out, steps);
        put(&mut c.w.out, bytes);
        write(&mut c.w);
        c
    }

    /// `checks`: what the kernel cannot read is refused.
    fn answered(&self, over: Showing<'_>, mut c: Connection, checks: bool) -> Answer {
        c.answer.clear();
        let mut fresh = c.w.alone.then(|| self.kernel.connect());
        let door = fresh.as_mut().unwrap_or(&mut c.door);
        let whole = door.exchange(&c.w.out, over.stack().floor(), &mut c.answer);
        if !whole && c.answer == b"the kernel has no room left" {
            return at_a_limit(Resource::Memory, Vec::new(), TaskCost::default());
        }
        if !whole && (c.w.alone || checks && c.answer.is_empty()) {
            let why = String::from_utf8_lossy(&c.answer);
            let said = Said::No(format!("no answer: {why}"));
            let (reads, cost) = (Vec::new(), TaskCost::default());
            return Answer { said, reads, cost };
        }
        assert!(whole, "{LOST} ({})", String::from_utf8_lossy(&c.answer));
        let mut answer = answer(Bytes(&c.answer)).expect(LOST);
        if let Said::Limit(met) = &mut answer.said
            && met.resource == Resource::Stack
        {
            met.limit = over.stack().bytes() as u64;
        }
        // (after a no or a limit a door is not used again: it may have stopped before it had read all new names and levels)
        if c.w.alone || matches!(answer.said, Said::Yes | Said::Differ) {
            c.w.give_back();
            c.answer.shrink_to(1 << 16);
            self.idle.lock().expect(LOST).push(c);
        }
        answer
    }

    fn checked(
        &self,
        over: Showing<'_>,
        limits: Limits,
        write: impl FnOnce(&mut Writer),
    ) -> Answer {
        if let Some(limit) = self.stopped.get() {
            std::panic::resume_unwind(Box::new(*limit));
        }
        let mut c = self.written([limits.max_steps, limits.max_bytes], write);
        // (The kernel forgets nothing, so what this task may name is tested here.)
        let held = |it: &ItemRef| Some(*it) == c.w.own || over.items().name_of(*it).is_some();
        if c.w.holds_a_blank || !c.w.named.iter().all(held) {
            let said = Said::No("it names what is not there".into());
            let (reads, cost) = (Vec::new(), TaskCost::default());
            return Answer { said, reads, cost };
        }
        let mut symbols = std::mem::take(&mut c.w.symbols);
        let sent = self.sent.read().expect(LOST);
        (c.w.named).retain(|it| sent.get(*it).is_none() && Some(*it) != c.w.own);
        drop(sent);
        self.send(over, c.w.named.drain(..), &mut symbols);
        symbols.retain(|it| Some(*it) != c.w.its_face);
        while let Some(s) = symbols.pop() {
            if !matches!(self.opens.read().expect(LOST).get(&s), Some(None)) {
                let held = self.opens.write().expect(LOST).insert(s, None).flatten();
                (held.into_iter().flatten()).for_each(|d| self.give(over, d, &mut symbols));
            }
        }
        self.answered(over, c, true)
    }

    /// To be handed to [`Client::took`], once no lock is held.
    fn unchecked(&self, over: Showing<'_>, write: impl FnOnce(&mut Writer)) -> Answer {
        if let Some(limit) = self.stopped.get() {
            let (reads, cost) = (Vec::new(), TaskCost::default());
            let said = Said::Limit(*limit);
            return Answer { said, reads, cost };
        }
        let answer = self.answered(over, self.written([u64::MAX; 2], write), false);
        if let Said::Limit(limit) = answer.said {
            self.stopped.get_or_init(|| limit);
        }
        answer
    }

    /// Of a frame that is not checked. If a limit stopped it, the kernel lacks a part of it, and is asked nothing more.
    fn took(&self, answer: Answer) {
        if let Said::Limit(limit) = answer.said {
            std::panic::resume_unwind(Box::new(limit));
        }
        let yes = matches!(answer.said, Said::Yes);
        assert!(
            yes,
            "bug in antt: the kernel refuses what needs no check; please report it"
        );
    }

    /// Sends those of `wanted` that the kernel does not hold, after what they mention: they are built in, or came in on trust.
    /// `symbols` gets those that they name.
    fn send(
        &self,
        over: Showing<'_>,
        wanted: impl Iterator<Item = ItemRef>,
        symbols: &mut Vec<DefId>,
    ) {
        let mut wanted = Vec::from_iter(wanted.map(|it| (it, false)));
        if wanted.is_empty() {
            return;
        }
        let alone = self.sending.lock().expect(LOST);
        let (items, mut new, mut met) = (over.items(), Vec::new(), Map::new());
        let sent = self.sent.read().expect(LOST);
        while let Some((item, below_it_done)) = wanted.pop() {
            if below_it_done {
                new.push((item, met[&item]));
            } else if sent.get(item).is_none() && !met.contains_key(&item) {
                let its = match item {
                    ItemRef::Def(d) => (items.def(d))
                        .map(|it| (&it.mentions, it.admission, it.body != DefBody::Withheld)),
                    ItemRef::Data(x) => items.data(x).map(|it| (&it.mentions, it.admission, true)),
                    ItemRef::Record(r) => {
                        (items.record(r)).map(|it| (&it.mentions, it.admission, true))
                    }
                };
                let (mentions, admission, whole) = its.expect("it is held");
                assert!(
                    admission == Admission::Trusted || is_built_in(item) || self.trusting,
                    "the kernel has not seen {item:?}"
                );
                // (a body that comes from here on is given later)
                met.insert(item, whole);
                wanted.push((item, true));
                wanted.extend(mentions.iter().map(|it| (*it, false)));
            }
        }
        drop(sent);
        if new.is_empty() {
            return;
        }
        let said = self.unchecked(over, |w| {
            (new.iter()).for_each(|it| self.on_trust(w, over, *it));
            symbols.append(&mut w.symbols);
        });
        if let Said::Yes = said.said {
            let mut sent = self.sent.write().expect(LOST);
            (new.into_iter()).for_each(|(it, whole)| sent.insert(it, whole));
        }
        drop(alone);
        self.took(said);
    }

    /// Gives `d` the body that this task sees, if the kernel lacks it. The kernel has judged that body, or it came in on trust.
    fn give(&self, over: Showing<'_>, d: DefId, symbols: &mut Vec<DefId>) {
        let body = over.items().def(d).and_then(|it| it.body.held());
        let lacks = || self.sent.read().expect(LOST).get(ItemRef::Def(d)) == Some(false);
        // (it may be going over without its body just now)
        drop(self.sending.lock().expect(LOST));
        let Some(body) = body.filter(|_| lacks()) else {
            (self.due.lock().expect(LOST)).extend(lacks().then_some(d));
            return;
        };
        let mut named = Vec::new();
        (over.terms()).for_each_reachable(&[body], |_, t| named.extend(item_in(t)));
        self.send(over, named.into_iter(), symbols);
        let alone = self.sending.lock().expect(LOST);
        if lacks() {
            let kind = part::GIVE | part::ON_TRUST;
            let said = self.unchecked(over, |w| {
                give(w, over, kind, d, body);
                symbols.append(&mut w.symbols);
            });
            if let Said::Yes = said.said {
                self.gifts.fetch_add(1, SeqCst);
                self.sent.write().expect(LOST).insert(ItemRef::Def(d), true);
            }
            drop(alone);
            self.took(said);
        }
    }

    fn on_trust(&self, w: &mut Writer, over: Showing<'_>, (item, whole): (ItemRef, bool)) {
        let (items, (table, id)) = (over.items(), number(item));
        let name = items.name_of(item).expect("it is held");
        if NAMES.contains(&&**name) {
            w.out.push(part::BUILT_IN);
            put(&mut w.out, id);
            return w.text(name);
        }
        w.out.push((part::DEF + table) | part::ON_TRUST);
        put(&mut w.out, id);
        match item {
            ItemRef::Def(d) => {
                let d = items.def(d).expect("it is held");
                let owed = !whole && matches!(d.body, DefBody::Checked(_));
                let body = if owed { DefBody::Withheld } else { d.body };
                def(w, over, &d.level_names, (d.ty, body), d.unfold_rank);
            }
            ItemRef::Data(x) => w.data(over, &self.sigs.lock().expect(LOST)[&x]),
            ItemRef::Record(r) => w.record(over, items.record(r).expect("it is held")),
        }
    }
}

fn give(w: &mut Writer, over: Showing<'_>, kind: u8, d: DefId, body: TmId) {
    w.out.push(kind);
    put(&mut w.out, d.0);
    w.nodes(over, [body].into_iter());
    w.term(body);
}

/// Of the type of a sealed constant: its face, if that is one symbol, and the definition that holds its body.
