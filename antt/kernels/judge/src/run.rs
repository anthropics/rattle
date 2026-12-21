// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The machine that runs lowered code (code.rs) to a head form.
//!
//! What waits for a result is a record on the stack; each names the one before, down to the run's first. Below
//! `floor` lie the records, the frames to which they return and the keys that they may remember, and none of it is
//! written but a record by its result, and a key by equal values. The stack has room for twice `MOST_SLOTS` words past the last record, and a
//! frame with the operands of a call takes less. `sp` is set above all that is live before other code is called.

use crate::code::*;
use crate::eval::{Args, Mode};
use crate::globals::{ConId, DefId};
use crate::machine::Machine;
use crate::native::{self, COMPARE, MOD, short_answer};
use crate::raw::Window;
use crate::term::{self, Labels, Name, Tm};
use crate::value::*;
use std::cmp::Ordering::{Equal, Greater, Less};

/// The work from which on a task is warm: it lowers texts sooner (code.rs `hot`).
const WARM: u64 = 1 << 14;
/// The work from which a call's head form is remembered, and from which it is kept until the item ends.
const WORTH: [u64; 2] = [32, 2048];
/// Every 32 calls remembered in vain double the first, up to the second.
const IN_VAIN: u64 = 6 * 32;
/// In an entry, above that count: such a call has been kept, or remembered.
const KEPT: u64 = 1 << 8;
const REMEMBERED: u64 = 2 * KEPT;
/// How many calls, each in the last place of the one before, may be remembered.
const AT_ONCE: u64 = 8;

// A record is four words: [place of code and frame to go on at, tag; `floor` and `wp` before it; the work left, `once`
// before it, the length of a key that lies just above; the entry that remembers that key or 0, or a cell].
const RETURN: u64 = 0;
const MEMO: u64 = 1;
const UPDATE: u64 = 2;
const BASE: u64 = 3;
const RECORD: usize = 4;

/// The last record, where a call in the last place may lay its frame, and how many such calls in a row have records.
#[derive(Clone, Copy, Default)]
pub struct Regs {
    wp: usize,
    floor: usize,
    once: u64,
}

/// The places of the fixed code.
const LOOK: usize = 1;
const GIVEN: usize = 2;
const APPLIED: usize = 3;
const CHOSEN: usize = 4;

/// Where to go on, and in which frame.
type Out<'h> = (usize, &'h Window);

/// An instruction's place and first word.
#[derive(Clone, Copy)]
struct At(usize, u64);

impl At {
    #[inline(always)]
    fn on(self, k: u16) -> usize {
        self.0.wrapping_add(k.into())
    }

    #[inline(always)]
    fn to(self) -> u16 {
        (self.1 >> 16) as u16
    }

    #[inline(always)]
    fn last(self) -> bool {
        self.1 & 256 != 0
    }

    /// An operand, or how many follow.
    #[inline(always)]
    fn a(self) -> u32 {
        (self.1 >> 32) as u32
    }
}

/// The k-th of the operands, which stand two a word.
#[inline(always)]
fn half(xs: &Window, k: u16) -> u32 {
    (xs[usize::from(k / 2)].get() >> (k % 2 * 32)) as u32
}

#[inline(always)]
fn code_of(target: u64) -> usize {
    (target >> 32) as usize
}

fn built(v: Val) -> bool {
    v.tag() <= Tag::Con
}

impl<'h> Machine<'h> {
    /// Has the task done this part of that work?
    #[inline(always)]
    pub(crate) fn warm(&self, part: u64) -> bool {
        !cfg!(antt_plain_way) && (cfg!(antt_lower_at_once) || self.meter.spent() >= WARM / part)
    }

    /// Of the records that one result ends, the first few and the last; of a nest of calls that end one after the
    /// other, some and the outermost.
    fn keep_some(&mut self, record: usize, v: Val, cost: u64) {
        let (now, (at, last, kept)) = (self.meter.spent(), self.last_kept);
        let below = self.slot(self.slot(record + 1).get() as u32 as usize).get();
        let keep = match now - at {
            _ if cost < WORTH[1] => false,
            0 => kept < 3 * AT_ONCE || matches!(below & 3, RETURN | BASE),
            since => since >= WORTH[1] / 2 || cost >= 2 * last,
        };
        if keep {
            self.last_kept = (now, cost, if now == at { kept + 1 } else { 0 });
            self.keep(v, cost);
        } else if cost >= WORTH[1] {
            self.outermost = Some((v, cost));
        }
    }

    #[inline(never)]
    fn remember(&mut self, record: usize, entry: usize, cost: u64, v: Val) {
        let (state, head) = (
            self.text.at(entry),
            Header(self.text.at(entry + 1).get() & !SYM),
        );
        let len = (self.slot(record + 2).get() & 0xfff) as usize;
        let (from, flags) = (record + RECORD, self.text.at(entry + 1).get() & SYM);
        // (a result that is one word holds no cell)
        let key = match v.tag() {
            Tag::Nat | Tag::Con0 => self.key(from, len).iter(),
            _ => self.between(from, from + len).iter(),
        };
        let key = self.make(head.kind(), head.kind().tag(), head.aux(), flags, key);
        self.set_cell(key, v);
        let unmet = (state.get() % KEPT + 1).min(IN_VAIN);
        state.set(state.get() & KEPT | REMEMBERED | unmet);
        if cost >= WORTH[1] {
            self.keep_some(record, key, cost);
            state.set(state.get() | KEPT);
        }
    }

    /// The key that lies there. A cell that has come to data gives way to it, so that keys meet; before the call the
    /// frame has the data too, so the result is made of what the key holds.
    fn key(&mut self, from: usize, len: usize) -> Run<'h> {
        let key = self.between(from, from + len);
        for (k, v) in key.iter().enumerate().filter(|it| it.1.waits()) {
            let data = self.at_hand(v).filter(|&v| built(v));
            self.slot(from + k).set(data.unwrap_or(v).0);
        }
        key
    }

    /// What the call with this key came to, if that is known.
    #[inline(never)]
    fn came_to(&mut self, entry: usize, from: usize, len: usize) -> Val {
        let (state, head) = (self.text.at(entry), self.text.at(entry + 1).get() & !SYM);
        let (head, key) = (Header(head), self.key(from, len));
        let known = self.result_of(head.kind(), head.aux(), key);
        let Some(known) = self.at_hand(known).filter(|&v| v != Val::NONE) else {
            return Val::NONE;
        };
        state.set(state.get() & (KEPT | REMEMBERED));
        known
    }

    /// A step of a recursion is remembered with its arguments; else the function is found once.
    pub(crate) fn recurs_at(&mut self, on: Val) -> bool {
        let con = if built(on) { self.as_con(on) } else { None };
        con.is_some_and(|(c, fields)| self.con_row(c).takes as usize > fields.len())
    }

    /// The constructor's place among those that `cons` names, or their number; and the object with its fields, or the field of `suc`.
    #[inline(always)]
    fn select(&mut self, cons: u64, v: Val) -> (usize, Val) {
        let v = if matches!(v.tag(), Tag::Lit | Tag::Imm) {
            self.peeled(v)
        } else {
            v
        };
        let (c, held) = match v.tag() {
            Tag::Con0 => (v.payload() as u32, v),
            Tag::Con if self.aux(v) == self.zero.0 + 1 => (self.zero.0 + 1, self.part(v, 0)),
            Tag::Con => (self.aux(v), v),
            Tag::Nat => (self.zero.0 + u32::from(v.0 != 1), Val(v.0.wrapping_sub(2))),
            _ => (u32::MAX, v),
        };
        (
            c.wrapping_sub(cons as u32).min((cons >> 32) as u32) as usize,
            held,
        )
    }

    #[inline(always)]
    fn lay_parts(&mut self, v: Val, to: usize) -> usize {
        let len = self.header(v).len();
        self.frame_room(to + len);
        (0..len).for_each(|k| self.slot(to + k).set(self.part(v, k).0));
        len
    }

    #[inline(always)]
    fn record(&mut self, at: usize, first: u64, len: usize, last: u64) {
        let record = self.memory().from(at);
        record[0].set(first);
        record[1].set((self.r.floor as u64) << 32 | self.r.wp as u64);
        record[2].set(self.meter.left() << 16 | self.r.once << 12 | len as u64);
        record[3].set(last);
        self.r.wp = at;
        self.frame_room(at);
    }

    /// The cell is to keep the result.
    #[inline(always)]
    fn update(&mut self, v: Val) {
        self.record(self.r.floor, UPDATE, 0, v.0);
        self.r.floor = self.r.floor.wrapping_add(RECORD);
    }

    /// The result goes to place `at`, and the code goes on in the frame.
    #[inline(always)]
    fn ret(&mut self, pc: usize, fp: usize, at: usize, key: (usize, usize)) {
        let first = (pc as u64) << 32 | (fp as u64) << 2 | RETURN;
        self.record(at, first, key.1, key.0 as u64);
        (self.r.floor, self.r.once) = (at.wrapping_add(RECORD), 0);
    }

    /// A target, lowered now if need be. `live`: the first free place.
    #[inline(always)]
    fn target(&mut self, at: usize, k: usize, live: usize) -> u64 {
        if self.text.at(at).get() >> 32 == 0 {
            self.sp = live;
            self.lower(at, k as u32);
        }
        self.text.at(at).get()
    }

    /// Word k of the fixed code, on this value at the floor.
    #[inline(always)]
    fn fixed(&self, k: usize, v: u64) -> Out<'h> {
        let floor = self.memory().from(self.r.floor);
        floor[0].set(v);
        (k, floor)
    }

    /// The same when x has its head form, with so many places kept from the floor on.
    #[inline(always)]
    fn once_known(&mut self, x: Val, k: usize, v: u64, kept: usize) -> Out<'h> {
        let (pc, floor) = (self.fixed(k, v).0, self.r.floor);
        self.ret(pc, floor, floor.wrapping_add(kept), (0, 0));
        self.fixed(LOOK, x.0)
    }

    /// What the call came to, if its entry (0: none) says to look and it is known.
    #[inline(always)]
    fn recalled(&mut self, entry: usize, above: usize, len: usize) -> Val {
        let state = if entry == 0 {
            0
        } else {
            self.text.at(entry).get()
        };
        let dear = state % KEPT == IN_VAIN;
        if state & if dear { KEPT } else { KEPT | REMEMBERED } == 0 {
            if !dear {
                return Val::NONE;
            }
            // (one in 64 is looked for all the same: a find begins the count again)
            let passed = state.wrapping_add(1 << 58);
            self.text.at(entry).set(passed);
            if passed >> 58 != 0 {
                return Val::NONE;
            }
        }
        self.came_to(entry, above, len)
    }

    /// A call in the last place, which lies past the room of a record at the floor, is run unless its result is known.
    #[inline(always)]
    fn begun(&mut self, entry: usize, target: u64, len: usize) -> Out<'h> {
        let above = self.r.floor.wrapping_add(RECORD);
        let entry = if target & 1 == 1 { entry } else { 0 };
        let known = self.recalled(entry, above, len);
        if known != Val::NONE {
            return self.fixed(GIVEN, known.0);
        }
        if entry != 0 && self.r.once < AT_ONCE {
            self.record(self.r.floor, MEMO, len, entry as u64);
            (self.r.floor, self.r.once) = (above.wrapping_add(len), self.r.once + 1);
        }
        (code_of(target), self.memory().from(above))
    }

    /// The head form of a value that waits.
    pub(crate) fn execute(&mut self, v: Val) -> Val {
        self.meter.probe();
        let (mark, outer) = (self.sp, self.r);
        (self.r.wp, self.r.floor, self.r.once) = (mark, mark + RECORD, 0);
        self.slot(mark).set(BASE);
        self.raise_sp(mark + RECORD);
        let head = self.steps(self.fixed(LOOK, v.0));
        (self.sp, self.r) = (mark, outer);
        head
    }

    /// A value that waits, and whose cell is empty.
    #[inline(always)]
    fn look(&mut self, v: Val) -> Out<'h> {
        let (header, part) = (self.header(v), |k| self.part(v, k));
        let (on, lv, second) = (part(0), Lenv::of(part(0)), part(1));
        self.sp = self.r.floor;
        let entry = match header.kind() {
            _ if cfg!(antt_plain_way) => 0,
            Kind::Thunk => self.hot(Entry::Thunk, header.aux(), lv, 0),
            Kind::Call => {
                let (d, args) = (DefId(header.aux()), self.parts(v).from(1));
                let row = self.def_row(d);
                match args.len().cmp(&row.needs()) {
                    Equal if row.op == 0 && row.takes > 0 => self.hot(Entry::Body, d.0, lv, 0),
                    // what the body makes of the arguments that it binds is shared
                    Greater if self.unfolds(row, lv.held()) => {
                        self.open_body(row, lv.held());
                        let f = self.call(d, lv, args.to(row.needs()));
                        self.update(v);
                        let len = self.lay_parts(v, self.r.floor + RECORD) - row.needs();
                        let all = &self.memory().all()[self.r.floor + RECORD..];
                        (1..len).for_each(|k| all[k].set(all[k + row.needs()].get()));
                        all[0].set(f.0);
                        return self.fixed(APPLIED, Val::nat(len as u64).0);
                    }
                    _ => 0,
                }
            }
            kind @ (Kind::App | Kind::Put) if kind == Kind::App || header.aux() == 0 => {
                self.update(v);
                let len = self.lay_parts(v, self.r.floor + RECORD);
                return self.fixed(APPLIED, Val::nat(len as u64).0);
            }
            Kind::Elim if self.kind(second) == Kind::Cases => match self.at_hand(on) {
                None => return self.once_known(on, LOOK, v.0, 1),
                Some(on) if built(on) => {
                    self.update(v);
                    self.slot(self.r.floor + RECORD).set(second.0);
                    self.slot(self.r.floor + RECORD + 1).set(on.0);
                    return self.fixed(CHOSEN, Val::nat(2).0);
                }
                _ => 0,
            },
            // what eval.rs would force first
            kind => {
                let first = match kind {
                    Kind::Op => (self.parts(v).from(1).iter())
                        .find(|&x| !self.at_hand(x).is_some_and(Self::is_literal)),
                    _ => (kind == Kind::Put || v.tag() == Tag::Flex).then_some(on),
                };
                match first.filter(|&x| self.at_hand(x).is_none()) {
                    Some(x) => return self.once_known(x, LOOK, v.0, 1),
                    None => 0,
                }
            }
        };
        if entry == 0 {
            return self.stepped_on(v);
        }
        self.update(v);
        self.slot(self.r.floor).set(v.0);
        let n = match header.kind() {
            Kind::Thunk => 1,
            _ => self.lay_parts(v, self.r.floor),
        };
        let target = self.target(entry + 3, 0, self.r.floor + n);
        (code_of(target), self.memory().from(self.r.floor))
    }

    /// By eval.rs.
    #[inline(never)]
    fn stepped_on(&mut self, v: Val) -> Out<'h> {
        self.meter.probe();
        // a thunk keeps the folded form, unless that is another thunk
        let thunk = matches!(self.kind(v), Kind::Thunk | Kind::Moved | Kind::Put);
        if !thunk {
            self.update(v);
        }
        self.sp = self.r.floor;
        let step = self.compute(v, Mode::Eager);
        let came = self.finish(step, Mode::Eager);
        match came.tag() {
            _ if !thunk => {}
            Tag::Cell => self.update(v),
            _ => self.set_cell(v, came),
        }
        self.fixed(LOOK, came.0)
    }

    /// Cases, a constructor's value and further arguments lie past the room of a record at the floor.
    #[inline(never)]
    fn chosen(&mut self, len: usize) -> Out<'h> {
        let above = self.r.floor + RECORD;
        let (cases, on) = (Val(self.slot(above).get()), Val(self.slot(above + 1).get()));
        self.sp = above + len;
        let lv = Lenv::of(self.part(cases, 0));
        let entry = self.hot(Entry::Cases, self.aux(cases), lv, len - 2);
        if entry == 0 {
            return self.by_rule(cases, Some(on), above + 2);
        }
        let cons = self.text.at(entry + 2).get();
        let (k, held) = self.select(cons, on);
        assert!((k as u64) < cons >> 32);
        let target = self.target(entry + 3 + k, k, above + len);
        self.slot(above + len).set(held.0);
        self.begun(entry, target, len)
    }

    /// Cases at a value, or a function, at the arguments from this place on: by eval.rs.
    #[inline(never)]
    fn by_rule(&mut self, f: Val, on: Option<Val>, from: usize) -> Out<'h> {
        let args = Args::Values(self.between(from, self.sp));
        let step = match on {
            Some(on) => self.elim_on(0, f, Run::EMPTY, on, args, Mode::Eager),
            None => self.apply_now(f, args, Mode::Eager),
        };
        let came = self.finish(step, Mode::Eager);
        self.fixed(LOOK, came.0)
    }

    /// The same of a function and its arguments.
    #[inline(never)]
    fn applied(&mut self, len: usize) -> Out<'h> {
        let above = self.r.floor.wrapping_add(RECORD);
        let (frame, again) = (self.memory().from(above), (len as u64) << 1 | 1);
        let f = self.furthest(Val(frame[0].get()));
        frame[0].set(f.0);
        self.sp = above.wrapping_add(len);
        let (header, lv) = (self.header(f), Lenv::of(self.part(f, 0)));
        if header.kind() == Kind::Clo
            && let entry @ 1.. = self.hot(Entry::Closure, header.aux(), lv, len - 1)
        {
            let first = self.text.at(entry + 2).get() as u16;
            let x = Val(frame[usize::from(first)].get());
            let Some(known) = self.at_hand(x) else {
                return self.once_known(x, APPLIED, again, RECORD + len);
            };
            frame[usize::from(first)].set(known.0);
            let target = self.target(entry + 3, 0, above + len);
            return self.begun(entry, target, len);
        }
        self.applied_other(f, len)
    }

    #[inline(never)]
    fn applied_other(&mut self, f: Val, len: usize) -> Out<'h> {
        let above = self.r.floor + RECORD;
        let all = &self.memory().all()[above..];
        let (header, lv) = (self.header(f), Lenv::of(self.part(f, 0)));
        self.frame_room(above + len);
        self.sp = above + len;
        // the places from `from` on, moved to begin at `to`
        let shift = |from: usize, to: usize| {
            let one = |k: usize| all[k + to - from].set(all[k].get());
            match from < to {
                true => (from..len).rev().for_each(one),
                false => (from..len).for_each(one),
            }
            len + to - from
        };
        // cases, what they look at, and the place of the first argument after that
        let cases = match header.kind() {
            Kind::Cases => (self.terms.cases(Tm(header.aux())))
                .filter(|it| len >= it.1 + 2)
                .map(|it| (f, Val(all[1 + it.1].get()), 2 + it.1)),
            Kind::Elim if f.waits() && self.kind(self.part(f, 1)) == Kind::Cases => {
                Some((self.part(f, 1), self.part(f, 0), 1))
            }
            _ => None,
        };
        let takes = match header.kind() {
            Kind::Call => Some(self.def_row(DefId(header.aux()))),
            _ => None,
        };
        let first = match cases.map(|it| (it, self.at_hand(it.1))) {
