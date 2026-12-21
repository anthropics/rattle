// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one thread checks with: the heap of values, the stack of environments, and the meter.

use crate::code::{Lowered, MOST_SLOTS};
use crate::globals::{ConId, Data, DefId, Globals, Record};
use crate::hash::Map;
use crate::held::{Held, Span};
use crate::limit::{Grown, filled};
use crate::limit::{Limit, Meter, limit};
use crate::raw::{Cells, Room, commit, prefetch, release};
use crate::reads::{Read, Reads};
use crate::shape::Shapes;
use crate::term::{Level, Levels, Pen, Terms, Tm};
use crate::value::*;
use std::cell::Cell;

/// What is used beyond so many words is given back once small tasks have made `IDLE` words without it, and
/// beyond `IDLE` at once.
const USUAL: usize = 1 << 17;
const IDLE: usize = 1 << 25;
/// So many words of the heap at most are asked for at a time.
const AHEAD: usize = 1 << 17;
/// Lists keep room for so many entries.
pub(crate) const FEW: usize = 1 << 10;
/// So many words of the heap, and half as many of the stack and of conversion's lists, cost no steps.
const FREE: usize = 1 << 26;
/// Rows, as powers of two: of a table at first, of `near` at most, and of the others before they forget.
const FIRST: u32 = 10;
const NEAR: u32 = 14;
const FAR: u32 = 20;
const MAX_ROWS: usize = 1 << 26;
/// A row of a table is the upper part of an object's hash over its offset.
const HASH: u64 = !0 << PLACE;
/// The row beside a part has less of the hash, whether the part is kept, and the bit `listed` of each object over
/// it that is in the tables.
const BRIEF: u64 = !0 << 51;
const LASTS: u64 = 1 << 48;
/// Two bits from here on: the object is the first word of a key in `equal`; of one in `yes`.
const KEYED: u32 = 49;
/// An object of so many parts is not forgotten.
const WIDE: usize = 64;
/// A search gives up after so many rows, which only numbers that were chosen for their hashes fill.
const PATIENCE: usize = 256;

#[inline(always)]
fn listed(h: u64) -> u64 {
    1 << (u64::from(PLACE) + (h >> 28 & 255) * 12 / 256)
}

/// Objects by their parts, in the first 2^`bits` rows.
#[derive(Clone, Copy)]
struct Table<'h> {
    rows: Room<'h>,
    bits: u32,
    taken: usize,
    /// the most bits since memory was given back
    most: u32,
}

impl Table<'_> {
    fn clear(&mut self, bits: u32) {
        match 1 << bits {
            rows if rows > MAX_ROWS => limit(Limit::Rows),
            rows if rows > self.rows.all().len() => limit(Limit::Memory),
            _ if (self.bits, self.taken) == (bits, 0) => {}
            rows => self.rows.all()[..rows].iter().for_each(|r| r.set(0)),
        }
        (self.bits, self.taken, self.most) = (bits, 0, self.most.max(bits));
    }

    #[inline(always)]
    fn put(&mut self, row: usize, h: u64, at: usize) {
        self.rows.at(row).set(h & HASH | at as u64);
        self.taken += 1;
    }

    /// Where a row of this hash may stand. If all are taken it is put past the table, where no one looks, or, if the room ends there, over the first row.
    #[inline(always)]
    fn places(&self, h: u64) -> impl Iterator<Item = usize> + use<> {
        let (first, last) = ((h >> (64 - self.bits)) as usize, (1 << self.bits) - 1);
        (first..first + PATIENCE).map(move |row| row & last)
    }

    fn add(&mut self, rows: impl Iterator<Item = u64>) {
        for it in rows {
            let free = self.places(it).find(|&row| self.rows.at(row).get() == 0);
            self.put(free.unwrap_or(1 << self.bits), it, (it & !HASH) as usize);
        }
    }

    fn all(self) -> impl Iterator<Item = u64> {
        let rows = self.rows.all()[..1 << self.bits].iter().map(Cell::get);
        rows.filter(|&r| r != 0)
    }

    fn grow(&mut self) {
        let all = Vec::from_iter(self.all());
        self.clear(self.bits + if self.bits < 16 { 2 } else { 1 });
        self.add(all.into_iter());
    }

    #[inline(always)]
    fn full(&self) -> bool {
        self.taken >> (self.bits - 1) != 0
    }
}

/// From N words, compared whole, to one. It forgets all at once, when it holds very many.
pub(crate) struct Exact<const N: usize> {
    rows: Vec<([u64; N], u64)>,
    taken: usize,
    by: [u64; N],
}

impl<const N: usize> Exact<N> {
    pub(crate) fn new() -> Self {
        Exact {
            rows: vec![([0; N], 0); 64],
            taken: 0,
            by: crate::hash::drawn(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.taken == 0
    }

    fn clear(&mut self) {
        if self.taken > 0 {
            self.rows.truncate(256);
            self.rows.shrink_to(256);
            self.rows.fill(([0; N], 0));
            self.taken = 0;
        }
    }

    /// The key's row, or the free row where it belongs. A key does not begin with zero.
    #[inline(always)]
    fn row(&self, key: [u64; N]) -> usize {
        let last = self.rows.len() - 1;
        let each = key.into_iter().zip(self.by);
        let h = each.fold(0, |h: u64, (w, by)| h.wrapping_add(w.wrapping_mul(by)));
        let mut at = (crate::hash::spread(h) >> (last as u64).leading_zeros()) as usize;
        while self.rows[at].0 != key && self.rows[at].0[0] != 0 {
            at = (at + 1) & last;
        }
        at
    }

    /// 0 if there is none.
    #[inline(always)]
    pub(crate) fn get(&self, key: [u64; N]) -> u64 {
        self.rows[self.row(key)].1
    }

    pub(crate) fn put(&mut self, key: [u64; N], value: u64) {
        if 2 * self.taken >= MAX_ROWS / 16 {
            self.clear();
        }
        let at = self.row(key);
        self.taken += usize::from(self.rows[at].0[0] == 0);
        self.rows[at] = (key, value);
        if 2 * self.taken > self.rows.len() {
            let wider = filled(4 * self.rows.len(), ([0; N], 0));
            for row in std::mem::replace(&mut self.rows, wider)
                .into_iter()
                .filter(|row| row.0[0] != 0)
            {
                let at = self.row(row.0);
                self.rows[at] = row;
            }
        }
    }
}

/// The room above a frame of lowered code, which is not charged.
const FRAME: u64 = 2 * MOST_SLOTS as u64;

/// The most words of a stack, whose places run.rs keeps in 30 bits. Code has a quarter of that.
const STACK: usize = 1 << 30;

/// The limit that is met at the end of an array of so many words, where the largest room has `most`.
fn end_of(words: usize, most: u64) -> Limit {
    if (words as u64) < most {
        Limit::Memory
    } else {
        Limit::Full
    }
}

pub struct Memory {
    heap: Cells,
    stack: Cells,
    code: Cells,
    rows: [Cells; 3],
}

impl Memory {
    /// For a heap of so many words, a power of two from 2¹⁹ to 2³⁶. It reserves 14 bytes a word and 6 MiB at most.
    pub fn new(words: usize) -> Option<Memory> {
        assert!((1 << 19..=1 << PLACE).contains(&(words as u64)));
        let rows = || Cells::new(MAX_ROWS.min(words / 8));
        Some(Memory {
            heap: Cells::new(words)?,
            stack: Cells::new((words / 4).clamp(1 << 18, STACK))?,
            code: Cells::new((words / 16).clamp(1 << 17, STACK / 4))?,
            rows: [rows()?, rows()?, rows()?],
        })
    }
}

type Noted<'h, T> = Cell<Option<([u32; 2], &'h T)>>;

pub struct Machine<'h> {
    pub g: &'h Globals,
    pub terms: &'h Terms,
    pub pen: Pen,
    pub meter: Meter,
    heap: Room<'h>,
    top: usize,
    stack: Room<'h>,
    /// the checker's context lies below this place of the stack, and evaluation's frames above
    context: usize,
    /// where heap and stack end for this task, and what it is to go past
    ends: [(usize, Limit); 2],
    /// up to where the heap may grow with no look, and up to where its pages have been asked for
    ready: usize,
    /// up to where heap, stack and conversion's lists are free or paid for
    paid: [usize; 3],
    committed: usize,
    /// the highest place of the stack so far
    high: usize,
    /// the first free place of evaluation's part of the stack
    pub sp: usize,
    /// the first free place of the checker's part
    pub cp: usize,
    /// what was made since the heap stood at `born`, and before; and what was found among the latter
    near: Table<'h>,
    born: usize,
    far: Table<'h>,
    hot: Table<'h>,
    /// how many were found in `far` since it was last full
    met: usize,
    /// the rows that `far` does not forget
    kept: Grown<u64>,
    /// how many rows of `far` are there for that alone
    held: usize,
    /// what is to be kept unless a call around it ends soon, and its cost
    pub(crate) outermost: Option<(Val, u64)>,
    /// the words made since a task needed much of what is committed
    idle: usize,
    pub reads: Reads,
    /// the definitions to unfold before all others
    pub first: Vec<DefId>,
    /// the number of the task
    pub(crate) epoch: u32,
    /// `Globals::epoch` before the part in hand was read, plus one
    pub(crate) session: u32,
    /// the free variables of `FUZZY` texts (close.rs)
    pub(crate) wide: Map<Tm, Run<'h>>,
    /// the words that these take
    pub(crate) marks: u64,
    pub(crate) pending: Grown<Val>,
    pub(crate) shapes: Shapes,
    /// the declarations that have been read, by id and task
    pub(crate) records: Box<[Noted<'h, Record>; 256]>,
    pub(crate) datas: Box<[Noted<'h, Data>; 256]>,
    pub(crate) lowered: Lowered,
    pub(crate) r: crate::run::Regs,
    pub(crate) text: Room<'h>,
    /// its first free place
    code: usize,
    pub(crate) charged: usize,
    /// the values of closed texts and of constants
    pub(crate) closed_values: Exact<2>,
    /// the literals that some constructors were found to equal, and the other way round
    pub(crate) literals: Exact<1>,
    /// of cases, what their values tell of the argument that is forced (shape.rs)
    pub(crate) loops: Exact<2>,
    /// how two texts that begin alike are ordered: 1, 2 or 3; of two such numerals, 2 if they are equal
    pub(crate) ordered: Exact<2>,
    /// of numbers, plus one, whether they are those of characters (2) or not; of texts, that all in them are
    pub(crate) scalars: Exact<1>,
    /// the unions of sets of symbols
    pub(crate) joined: Exact<1>,
    /// by a wide set and another: 2 if that holds all of it, else 1
    pub(crate) included: Exact<1>,
    /// how many hypotheses are being carried out, one inside the other
    pub(crate) unrolling: u32,
    /// the work that has gone into that, and how many trials of it have failed
    pub(crate) unrolled: (u64, u32),
    /// when a call was last kept, what it had cost, and how many were kept at that time
    pub(crate) last_kept: (u64, u64, u64),
    /// the checker's context, beside its part of the stack
    pub(crate) entries: Grown<crate::check::Entry>,
    /// sets of symbols with several greatest members, written out
    pub(crate) spans: Map<Held, Span>,
    pub(crate) conv: crate::conv::State<'h>,
    /// the first constructor of the numerals' sort
    pub(crate) zero: ConId,
}

#[derive(Clone, Copy)]
pub(crate) struct Stack<'h>(Room<'h>);

impl Stack<'_> {
    #[inline(always)]
    pub(crate) fn get(self, env: Env, ix: u32) -> Val {
        Val(self.0.at(env.top.wrapping_sub(1 + ix as usize)).get())
    }
}

#[inline(always)]
fn mix(h: u64, w: u64) -> u64 {
    (h.rotate_left(23) ^ w).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

#[inline(always)]
fn limbs_mixed(limbs: &[Cell<u64>]) -> u64 {
    let (fours, rest) = limbs.as_chunks::<4>();
    let lanes = (fours.iter()).fold([0; 4], |h, w| [0, 1, 2, 3].map(|k| mix(h[k], w[k].get())));
    (lanes.into_iter().chain(rest.iter().map(Cell::get))).fold(0, mix)
}

impl<'h> Machine<'h> {
    pub fn new(g: &'h Globals, memory: &'h Memory) -> Machine<'h> {
        let [near, far, hot] = memory.rows.each_ref().map(|rows| Table {
            rows: rows.room(),
            bits: FIRST,
            taken: 0,
            most: FIRST,
        });
        let (heap, stack) = (memory.heap.room(), memory.stack.room());
        let (words, context) = (heap.all().len(), stack.all().len() / 16);
        heap.at(words - 2).set(HASH & !BRIEF | (words as u64 - 2));
        Machine {
            g,
            terms: &g.terms,
            pen: Pen::default(),
            meter: Meter::default(),
            heap,
            top: 0,
            stack,
            context,
            ends: [(0, Limit::Memory); 2],
            ready: 0,
            paid: [usize::MAX; 3],
            committed: AHEAD,
            high: context,
            sp: context,
            cp: 0,
            near,
            born: 0,
            far,
            hot,
            met: 0,
            kept: Grown::default(),
            held: 0,
            outermost: None,
            idle: 0,
            reads: Reads::default(),
            first: Vec::new(),
            epoch: 1,
            session: 1,
            wide: Map::default(),
            marks: 0,
            pending: Grown::default(),
            shapes: Shapes::new(),
            records: Box::new([const { Cell::new(None) }; 256]),
            datas: Box::new([const { Cell::new(None) }; 256]),
            lowered: Lowered::new(),
            r: Default::default(),
            text: memory.code.room(),
            code: 0,
            charged: 0,
            closed_values: Exact::new(),
            joined: Exact::new(),
            scalars: Exact::new(),
            ordered: Exact::new(),
            included: Exact::new(),
            loops: Exact::new(),
            literals: Exact::new(),
            unrolling: 0,
            unrolled: (0, 0),
            last_kept: (0, 0, 0),
            entries: Grown::default(),
            spans: Map::default(),
            conv: crate::conv::State::default(),
            zero: ConId(u32::MAX - 1),
        }
    }

    /// The limits of the tasks to come: steps of the wire, bytes of values, and the floor of the thread's stack.
    pub fn begin(&mut self, steps: u64, bytes: u64, floor: usize) {
        self.meter.begin(steps, floor);
        let end = |from: usize, [room, stack]: [usize; 2], words: u64| match room - 64 {
            most if (most - from) as u64 > words => (from + words as usize, Limit::Bytes),
            most => (most, end_of(room, [1 << PLACE, STACK as u64][stack])),
        };
        self.charged = 0;
        self.ends = [
            end(0, [self.heap.all().len(), 0], bytes / 8),
            end(
                self.context,
                [self.stack.all().len(), 1],
                bytes / 32 + FRAME,
            ),
        ];
        self.reset();
    }

    /// Steps of the wire, and the most bytes of values that were held.
    pub fn cost(&self) -> (u64, u64) {
        (
            self.meter.steps(),
            8 * ((self.top + self.charged) as u64
                + ((self.high - self.context) as u64).saturating_sub(FRAME)),
        )
    }

    /// The words of heap and tables that it holds beyond what a small task needs.
    pub fn kept(&self) -> usize {
        let rows = |table: &Table| (1usize << table.most).saturating_sub(4 << NEAR);
        self.committed.saturating_sub(USUAL) + rows(&self.far) + rows(&self.hot)
    }

    /// Forgets the last task, and gives those back.
    pub fn rest(&mut self) {
        self.reset();
        self.idle = IDLE + 1;
        self.reset();
    }

    /// Forgets the last task.
    pub fn reset(&mut self) {
        let needed = 4 * self.top > self.committed;
        self.idle = if needed {
            0
        } else {
            self.idle.saturating_add(self.top)
        };
        let (words, bits) = if self.idle > IDLE {
            (USUAL, NEAR + 2)
        } else {
            (IDLE, FAR)
        };
        release(&self.heap.all()[words.min(self.committed)..self.committed]);
        (self.ready, self.committed) = (0, words.min(self.committed));
        for table in [&mut self.far, &mut self.hot] {
            release(&table.rows.all()[1 << bits.min(table.most)..1 << table.most]);
            table.most = bits.min(table.most);
        }
        if self.entries.capacity() > FEW {
            release(&self.stack.all()[FEW..self.entries.capacity().min(self.context)]);
            self.entries = Grown::default();
        }
        release(&self.stack.all()[(self.context + USUAL / 8).min(self.high)..self.high]);
        release(&self.text.all()[(USUAL / 8).min(self.code)..self.code]);
        self.lowered.reset();
        self.ends[0].0 += std::mem::take(&mut self.charged);
        self.code = 0;
        self.put_code(&crate::code::FIXED);
        for table in [&mut self.near, &mut self.far, &mut self.hot] {
            table.clear(FIRST);
        }
        self.kept.clear();
        self.kept.shrink_to(1 << bits);
        (self.born, self.met, self.held, self.outermost) = (0, 0, 0, None);
        (self.top, self.sp, self.cp) = (0, self.context, 0);
        (self.high, self.unrolling, self.unrolled) = (self.context, 0, (0, 0));
        self.meter.reset();
        self.paid = [FREE, self.context + FREE / 2, FREE / 2];
        self.closed_values.clear();
        self.loops.clear();
        self.scalars.clear();
        self.ordered.clear();
        for table in [&mut self.joined, &mut self.included, &mut self.literals] {
            table.clear();
        }
        self.wide.clear();
        self.marks = 0;
        self.wide.shrink_to(FEW);
        self.spans.clear();
        self.spans.shrink_to(FEW);
        self.reads.reset();
        self.pending.clear();
        self.pending.shrink_to(FEW);
        self.last_kept = (0, 0, 0);
        self.conv.reset();
        self.pen.begin_task(self.terms);
        if self.epoch == u32::MAX {
            (self.shapes, self.epoch) = (Shapes::new(), 0);
            self.records.iter().for_each(|it| it.set(None));
            self.datas.iter().for_each(|it| it.set(None));
        }
        self.epoch += 1;
        self.zero = self.bound_zero();
    }

    #[inline(always)]
    pub fn tick(&mut self) {
        self.meter.tick(1);
    }

    pub fn opened(&mut self, d: DefId) {
        self.reads.note(Read::Body, d.0);
    }

    // The heap.

    #[inline(always)]
    fn word(&self, at: usize) -> &'h Cell<u64> {
        self.heap.at(at)
    }

    #[inline(always)]
    fn heap_room(&mut self, end: usize) {
        if end > self.ready {
            self.more_room(end);
        }
    }

    #[cold]
    fn more_room(&mut self, end: usize) {
        if end > self.ends[0].0 {
            limit(self.ends[0].1)
        }
        if end > self.committed {
            let to = (end + (end / 2).clamp(AHEAD / 16, AHEAD)).min(self.ends[0].0);
            commit(&self.heap.all()[end..to]);
            self.committed = to;
        }
        self.pay_rent(0, end);
        self.ready = self.committed.min(self.ends[0].0).min(self.paid[0]);
    }

    /// Conversion's lists take so many bytes. Past their mark they count as values.
    #[inline(always)]
    pub(crate) fn hold(&mut self, bytes: usize) {
        if bytes / 8 > self.paid[2] {
            let before = self.paid[2];
            self.pay_rent(2, bytes / 8);
            self.charge(self.paid[2] - before);
        }
    }

    /// Up to this place of the heap (0), of the stack (1) or of those lists (2).
    fn pay_rent(&mut self, of: usize, to: usize) {
        if to > self.paid[of] {
            let more = (to - self.paid[of]).next_multiple_of(1 << 16);
            self.paid[of] += more;
            self.meter.rent(more);
        }
    }

    #[inline(always)]
    pub fn header(&self, v: Val) -> Header {
        assert!(v.0 & 1 == 0 && v.0 & 31 >= Tag::Lit as u64, "an object");
        Header(self.word(v.payload().wrapping_sub(1)).get())
    }

    #[inline(always)]
    pub fn kind(&self, v: Val) -> Kind {
        self.header(v).kind()
    }

    /// The parts of a value whose kind the rules take for granted.
    #[inline(always)]
    pub fn as_kind(&self, v: Val, kinds: &[Kind]) -> Run<'h> {
        assert!(self.kind_of(v).is_some_and(|kind| kinds.contains(&kind)));
        self.parts(v)
    }

    /// The kind, if the value is an object.
    pub fn kind_of(&self, v: Val) -> Option<Kind> {
        (v.tag() >= Tag::Lit).then(|| self.kind(v))
