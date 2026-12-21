// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls of the wire (docs/kernel/wire.md).

use crate::globals::{Body, DataId, Decl, Def, DefId, Globals, ItemId};
use crate::limit::{Limit, No, Res, stack_address, want};
use crate::load::{Buffers, CUT, K, Loader, Reader, T, Told, extension, skim};
use crate::machine::Machine;
use crate::raw::{Tied, address_space, is_short};
use crate::reads::{MARKS, Read};
use crate::term::{Node, Pen, Tm};
use crate::value::PLACE;
use crate::{bind, check, data, held, kan, text};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::Ordering::{Acquire, Relaxed};
use std::sync::{Arc, Mutex};

/// One for a session. (None: it could not begin, and every frame meets the limit of memory.)
pub struct Kernel(Option<Arc<Session>>);

/// It may outlive the borrow of its kernel.
pub struct Door {
    session: Option<Arc<Session>>,
    told: Told,
    /// it has said `false`
    shut: bool,
    /// where the hand lies that it used last, which its core may still have in its cache
    last: usize,
}

struct Session {
    /// those that no exchange is using
    #[expect(clippy::vec_box, reason = "a door knows its last hand by its place")]
    hands: Mutex<Vec<Box<Hand>>>,
    /// for the names of frames that get no hand
    spare: Mutex<Pen>,
    g: Arc<Globals>,
}

/// What an exchange works with.
struct Hand {
    m: Tied,
    /// the words of its heap, and how many there may be
    room: usize,
    most: usize,
    /// the words that it keeps for a large task
    kept: usize,
    /// steps, bytes and the floor of the stack
    limits: (u64, u64, usize),
    buf: Buffers,
    /// what the terms of the part in hand mention
    own: Box<[u32]>,
    /// the table and the id of the declaration in hand, which is none of its own reads
    declared: Option<(u8, u32)>,
}

#[derive(PartialEq)]
enum Said {
    Yes,
    Differ,
    No(No),
    Limit(Limit),
}

const ON_TRUST: u8 = 16;
/// The steps of a task that may be in vain.
const SHORT: u64 = 1 << 13;
/// The steps of the task that types what is derived from a declaration.
const DERIVED: u64 = 1 << 17;
/// The steps that reading has if the frame's limit is lower.
const READING: u64 = 1 << 25;
/// What the hands that no exchange is using may keep in all.
const KEPT: usize = 1 << 26;
/// A fault of the kernel's own: no answer, but these words in its place.
const BROKE: No = No("the kernel broke");
const FULL: No = No("the kernel has no room left");
/// Words of a heap.
const LEAST: usize = 1 << 19;
const MOST: usize = 1 << if usize::BITS == 64 { PLACE } else { 28 };
/// The most where address space is limited. (At 32 bits [`most_room`] stays below it.)
const ROOMY: usize = 1 << if usize::BITS == 64 { 32 } else { 28 };

impl Session {
    fn begin() -> Session {
        // up to a quarter of the address space, in words of four bytes
        let g = Globals::new(1 << (address_space() / 16).clamp(1 << 20, 1 << 31).ilog2());
        let rules = kan::start(&g, &mut Pen::default());
        assert!(g.rules.set(rules).is_ok());
        Session {
            hands: Mutex::default(),
            spare: Mutex::default(),
            g: Arc::new(g),
        }
    }
}

impl Kernel {
    pub fn open() -> Kernel {
        Kernel(within(Session::begin).ok().map(Arc::new))
    }

    pub fn connect(&self) -> Door {
        Door {
            session: self.0.clone(),
            told: Told::default(),
            shut: false,
            last: 0,
        }
    }
}

impl Door {
    /// Runs on the caller's thread, and does not go below the address `floor` of its stack (0: no limit).
    /// `false`: the bytes are no frame, or the kernel broke; the door is not used again. It never unwinds.
    pub fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
        let Some(session) = self.session.as_deref() else {
            answer.extend([3, Limit::Memory as u8, 0, 0, 0, 0, 0, 0, 0]);
            return true;
        };
        let (told, last, from) = (&mut self.told, &mut self.last, answer.len());
        let whole = || {
            let deep = stack_address() < floor.saturating_add(1 << 19);
            // (address: it picks among idle hands, which are alike)
            let place = |hand: &Hand| std::ptr::from_ref(hand).addr();
            let idle = || {
                let mut hands = session.hands.lock().expect("hands");
                let own = hands.iter().position(|hand| place(hand) == *last);
                own.map(|at| hands.swap_remove(at)).or_else(|| hands.pop())
            };
            let hand = || idle().or_else(|| Hand::new(&session.g).map(Box::new));
            let Some(mut hand) = (!deep).then(hand).flatten() else {
                let r = &mut Reader(frame);
                let met = (r.uint()?, r.uint()?, told.len()).2;
                skim(
                    &session.g,
                    &mut session.spare.lock().unwrap_or_else(|it| it.into_inner()),
                    told,
                    met,
                    r,
                )?;
                let met = if deep { Limit::Stack } else { Limit::Memory };
                answer.extend([3, met as u8, 0, 0, 0, 0, 0, 0, 0]);
                return Ok(());
            };
            let framed = hand.answer(&session.g, told, frame, floor, answer);
            *last = place(&hand);
            hand.kept = hand.m.with(|m| m.kept());
            let idle = || -> usize {
                session
                    .hands
                    .lock()
                    .expect("hands")
                    .iter()
                    .map(|it| it.kept)
                    .sum()
            };
            if hand.kept > 0 && hand.kept + idle() > KEPT {
                hand.m.with(|m| m.rest());
                hand.kept = 0;
            }
            session.hands.lock().expect("hands").push(hand);
            framed
        };
        let said = if self.shut {
            Ok(Err(CUT))
        } else {
            catch_unwind(AssertUnwindSafe(whole))
        };
        // (a limit here was met while the door was told the frame's names, so that it cannot go on)
        let ended = |payload: Box<dyn std::any::Any + Send>| {
            Err(if payload.is::<Limit>() { FULL } else { BROKE })
        };
        if let Err(no) = said.unwrap_or_else(ended) {
            answer.truncate(from);
            answer.extend(no.0.as_bytes());
            self.shut = true;
        }
        !self.shut
    }
}

/// What `work` gives, or the limit that it met. None: it broke.
fn within<T>(work: impl FnOnce() -> T) -> Result<T, Option<Limit>> {
    catch_unwind(AssertUnwindSafe(work)).map_err(|payload| payload.downcast_ref().copied())
}

fn put(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

/// The words of the largest heap: under a limit, with all that belongs to it, about an eighth of the address space.
fn most_room() -> usize {
    match is_short() {
        true => 1 << (address_space() / 16 / 13 * 3).clamp(LEAST, ROOMY).ilog2(),
        false => MOST,
    }
}

/// Where address space is free, all that a frame allows; else, or with no limit, a part, which grows on need.
fn first_room(most: usize, bytes: u64) -> usize {
    match most {
        ROOMY.. if bytes == u64::MAX => ROOMY,
        ROOMY.. => ((bytes / 8).min(most as u64 - 128) as usize + 128)
            .next_power_of_two()
            .max(LEAST),
        most => (most / 64).clamp(LEAST, 1 << 23),
    }
}

fn is_type(ty: Tm) -> impl Fn(&mut Machine) -> Res<bool> {
    move |m| check::definition(m, ty, None).map(|()| true)
}

/// What stands past the hypotheses with which the type begins.
fn past_faces(g: &Globals, mut ty: Tm) -> Tm {
    while let Node::Pi(phi, rest) = g.terms.node(ty)
        && let Node::PrfSort(_) = g.terms.node(phi)
        && !cfg!(antt_plain_way)
    {
        ty = rest;
    }
    ty
}

impl Hand {
    fn new(g: &Arc<Globals>) -> Option<Hand> {
        let room = LEAST;
        let (limits, buf, own, declared) = Default::default();
        Some(Hand {
            m: Tied::new(g.clone(), room)?,
            room,
            most: most_room(),
            kept: 0,
            limits,
            buf,
            own,
            declared,
        })
    }

    /// An error: there is no answer.
    fn answer(
        &mut self,
        g: &Globals,
        told: &mut Told,
        frame: &[u8],
        floor: usize,
        out: &mut Vec<u8>,
    ) -> Res {
        let r = &mut Reader(frame);
        self.limits = (r.uint()?, r.uint()?, floor);
        let mut said = Said::Yes;
        (self.own, self.declared) = Default::default();
        self.m.with(|m| m.reads.reset());
        let (mut cost, parts) = ((0, 0), r.0.len());
        while !r.0.is_empty() && matches!(said, Said::Yes) {
            let (from, met) = (r.0, told.len());
            // a part that is checked or judged is its frame's only one (what it would add is refused before it stands)
            let alone = matches!(from[0], 1..=5 | 9);
            want(!alone || from.len() == parts, CUT.0)?;
            self.m.meter().begin(self.limits.0.max(READING), floor);
            self.m.with(|m| m.session = g.epoch.load(Acquire) + 1);
            said = match within(|| self.part(g, told, r, &mut cost)) {
                Ok(said) => said.unwrap_or_else(Said::No),
                Err(limit) => limit.map_or(Said::No(BROKE), Said::Limit),
            };
            self.buf.pen.drop_draft(&g.terms);
            self.m.with(|m| m.pen.begin_task(m.terms));
            want(
                !alone || r.0.is_empty() || matches!(said, Said::Limit(_) | Said::No(BROKE)),
                CUT.0,
            )?;
            // after any answer the door has been told all that the frame tells
            if !r.0.is_empty() && !matches!(said, Said::Yes | Said::No(CUT | BROKE)) {
                skim(g, &mut self.buf.pen, told, met, &mut Reader(from))?;
            }
        }
        match said {
            Said::Yes => out.push(0),
            Said::Differ => out.push(1),
            Said::No(no @ (CUT | BROKE)) => return Err(no),
            Said::No(No(kind)) => {
                out.extend([2, kind.len() as u8]);
                out.extend(kind.as_bytes());
            }
            Said::Limit(kind) => {
                let (kind, most) = match kind {
                    Limit::Steps => (kind, self.limits.0),
                    Limit::Bytes => (kind, self.limits.1),
                    Limit::Full => (Limit::Rows, 0),
                    _ => (kind, 0),
                };
                out.extend([3, kind as u8]);
                ([cost.1, most, cost.0].into_iter()).for_each(|n| put(out, n));
            }
        }
        [0, cost.0, cost.1, cost.1]
            .into_iter()
            .for_each(|n| put(out, n));
        self.m.with(|m| {
            m.reads.all(g, &self.own, |what, id| {
                if self.declared != Some((what >> 2, id)) {
                    out.push(what);
                    put(out, id.into());
                }
            });
            if cost.1 > 1 << 22 {
                m.reset();
            }
        });
        self.buf.shrink();
        // where address space is short, what has grown gives it back
        let usual = first_room(self.most, 0);
        if self.most < ROOMY
            && self.room > usual
            && let Some(m) = self.m.another(usual)
        {
            (self.m, self.room) = (m, usual);
        }
        Ok(())
    }

    /// The task's answer, in the first way that gives one and the first room that is large enough.
    fn task(
        &mut self,
        first: &[DefId],
        cost: &mut (u64, u64),
        work: impl Fn(&mut Machine) -> Res<bool>,
    ) -> Res<Said> {
        let (mut wider, session) = (
            first_room(self.most, self.limits.1),
            self.m.with(|m| m.session),
        );
        loop {
            for words in [wider, wider.min(ROOMY)] {
                if words > self.room
                    && let Some(m) = self.m.another(words)
                {
                    (self.m, self.room) = (m, words);
                }
            }
            let last = self.room >= self.most || self.room < wider;
            let said = self.m.with(|m| {
                m.begin(self.limits.0, self.limits.1, self.limits.2);
                m.session = session;
                m.first.clear();
                m.first.extend(first);
                m.first.sort_unstable();
                let said;
                (said, *cost) = m.in_some_way(last, |m| match within(|| work(m)) {
                    Ok(_) if m.meter.overdrawn() => Err(Limit::Steps),
                    Ok(said) => Ok(said),
                    Err(Some(limit)) => Err(limit),
                    Err(None) => Ok(Err(BROKE)),
                });
                said
            });
            let last = std::mem::replace(&mut wider, (16 * self.room).min(self.most));
            match said {
                Ok(said) => return Ok(if said? { Said::Yes } else { Said::Differ }),
                Err(Limit::Memory) if wider > self.room && wider != last => {}
                Err(limit) => return Ok(Said::Limit(limit)),
