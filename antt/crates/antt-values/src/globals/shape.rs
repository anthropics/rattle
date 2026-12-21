// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What evaluation reads off a declaration or a text again and again, kept in small tables of the thread.

use crate::data::RecInfo;
use crate::eval::{Mode, done};
use crate::globals::{Body, ConId, Data, DataId, DefId, Given, ItemId, RecId};
use crate::hash::Map;
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::reads::Read;
use crate::term::{DIM, Node, Terms, Tm};
use crate::value::{ARGUMENT, Kind, Lenv, SYM, Val};
use std::cmp::Ordering;
use std::sync::PoisonError;
use std::sync::atomic::Ordering::Relaxed;

const ROWS: usize = 1 << 12;
/// How many nodes are read to find what a text forces.
const FUEL: u32 = 256;
/// Of cases: their text does not tell, but their values may.
const APPLIES: u32 = 1 << 31;

#[derive(Clone, Copy, Default)]
pub struct DefRow {
    id: u32,
    /// the text that it unfolds to where `face` holds; 0 of an axiom
    body: Tm,
    face: Held,
    /// the last set that was found to include the face
    open: Held,
    /// what `strict` gave under this set; of an operation, the first constructor of the type in which it answers
    strict: (Held, u32),
    /// the task for which the row was made
    task: u32,
    /// once it is opened, its place among those that are
    place: u32,
    /// how many arguments the body binds before it computes
    pub takes: u8,
    /// 0, or a bound on the steps that the body takes, besides forcing its arguments
    light: u8,
    pub op: u8,
    flags: u8,
    /// `takes`, `light` and the flags of the body's form are there
    pub shaped: bool,
    /// it was declared with its body
    lasts: bool,
    /// the body of which an earlier task found them from its text alone, and what it found
    earlier: (Tm, [u8; 3]),
}

/// The body is another reference, perhaps at `*`.
const ALIAS: u8 = 1;
/// The body ends by applying cases that it has bound, each of which hands back or applies a variable.
const THIN: u8 = 2;
/// The body ends in an eliminator as it is written.
const CHOOSES: u8 = 16;
const SEALED: u8 = 4;
const READS_SYMBOLS: u8 = 8;
/// It came with no body. Its calls are folded like any, and come to a rigid form if none comes.
const LATE: u8 = 32;
/// This task has opened it.
const OPENED: u8 = 64;
const ANSWERED: u8 = 128;

impl DefRow {
    pub fn remembered(self) -> bool {
        self.light == 0 && self.flags & THIN == 0
    }

    /// It is not remembered, and takes one case of several.
    pub fn chooses(self) -> bool {
        self.flags & THIN != 0 || self.flags & CHOOSES != 0 && self.light != 0
    }

    pub fn alias(self) -> bool {
        self.flags & ALIAS != 0 && self.op == 0
    }

    pub fn sealed(self) -> bool {
        self.flags & SEALED != 0
    }

    /// The flag of a call.
    pub fn sym(self) -> u64 {
        if self.flags & READS_SYMBOLS != 0 {
            SYM
        } else {
            0
        }
    }

    pub fn answer(self, order: Ordering) -> Val {
        Val::con0(self.strict.1 + (order as i8 + 1) as u32)
    }
}

#[derive(Clone, Copy, Default)]
pub struct ConRow {
    id: u32,
    task: u32,
    pub data: DataId,
    pub at: u32,
    pub sort: u32,
    /// its method's place among the eliminator's arguments, and how many fields and hypotheses that takes
    pub method: u32,
    pub takes: u32,
    /// Bit k: field k is recursive; bit 31: it or a later one. None: some such field has domains or indices, or is of another sort.
    pub plain: Option<u32>,
}

/// What a text is read under: the symbols that hold, and the variables that force first the argument that `strict` names.
#[derive(Clone, Copy)]
struct Under {
    held: Held,
    hypotheses: u32,
    strict: u32,
    /// the text is about to run, so that a body which it enters first may be opened now
    sure: bool,
    /// the closure in whose text this stands, if its values are to be looked at, and how many variables are bound since
    within: (Val, u32),
}

/// A text, the symbols that hold, and the task.
type Reading = (Tm, Held, u32);

pub struct Shapes {
    defs: Box<[DefRow; ROWS]>,
    cons: Box<[ConRow; ROWS]>,
    forced: Box<[(Reading, u32); ROWS]>,
    /// a data type or record, its sort, and how many arguments it takes over whether it reads symbols
    formers: Box<[[u32; 4]; ROWS]>,
    /// the definitions that this task has opened, with how often, and their places in that list
    opened: (Vec<(u32, u64)>, Map<u32, u32>),
    fuel: u32,
    /// the method that recurs gives its hypothesis what a function of the cases makes
    applies: bool,
    /// the search passed over a body that has not been opened
    unread: bool,
    /// the shape that is being found turns on a data declaration
    of_data: bool,
}

/// Made in place, not on the stack.
fn rows<T: Clone>(row: T) -> Box<[T; ROWS]> {
    vec![row; ROWS].try_into().ok().expect("so many")
}

impl Shapes {
    pub fn new() -> Shapes {
        let id = u32::MAX;
        Shapes {
            defs: rows(DefRow {
                id,
                ..Default::default()
            }),
            cons: rows(ConRow {
                id,
                ..Default::default()
            }),
            forced: rows(Default::default()),
            formers: rows([id; 4]),
            opened: Default::default(),
            fuel: 0,
            unread: false,
            of_data: false,
            applies: false,
        }
    }

    pub(crate) fn reset(&mut self) {
        self.opened.0.clear();
        self.opened.1.clear();
    }
}

/// A text whose value is a closure over it: to evaluate it twice loses no work.
pub fn is_closure(terms: &Terms, t: Tm) -> bool {
    match terms.node(t) {
        Node::Lam(..) => true,
        Node::App(e, args) => {
            matches!(terms.node(e), Node::Elim(.., n, _) if n as usize == args.len())
        }
        _ => false,
    }
}

/// What a body binds before it computes, λs by number and `let`s of closures by text, and what is under them.
fn spine(terms: &Terms, mut t: Tm) -> (Vec<Result<u32, Tm>>, Tm) {
    let (mut binders, mut takes) = (Vec::new(), 0);
    loop {
        match terms.node(t) {
            Node::Lam(_, body) if takes < u8::MAX.into() => {
                binders.push(Ok(takes));
                (t, takes) = (body, takes + 1);
            }
            Node::Let(_, x, body) if is_closure(terms, x) => {
                binders.push(Err(x));
                t = body;
            }
            _ => return (binders, t),
        }
    }
}

/// Of `c` or `c *`: the reference, and whether the proof is there.
pub fn referent(terms: &Terms, t: Tm) -> Option<(Tm, bool)> {
    let (f, star) = match terms.app(t) {
        Some((f, &[a])) if matches!(terms.node(a), Node::Star) => (f, true),
        _ => (t, false),
    };
    terms.def(f).map(|_| (f, star))
}

impl<'h> Machine<'h> {
    /// A data type that a body eliminates. Each task that goes by the body's shape reads it.
    fn eliminated(&mut self, d: DataId) -> &'h Data {
        self.shapes.of_data = true;
        self.data(d)
    }

    #[inline(always)]
    pub(crate) fn def_row(&mut self, d: DefId) -> DefRow {
        let row = &self.shapes.defs[d.0 as usize % ROWS];
        if (row.id, row.task) != (d.0, self.epoch) {
            self.new_def_row(d);
        }
        self.shapes.defs[d.0 as usize % ROWS]
    }

    /// Whether a reference unfolds where these symbols hold. One that came with no body is taken to.
    #[inline(always)]
    pub(crate) fn unfolds_here(&mut self, row: DefRow, held: Held) -> bool {
        let open = row.face == Held::NONE || row.open == held || self.opens(row, held);
        open && (row.body != Tm(0) || row.flags & LATE != 0)
    }

    /// To ask this of what is not sealed is to read whether it has a body.
    pub fn unfolds(&mut self, d: DefId, held: Held) -> bool {
        let row = self.def_row(d);
        match self.def(d).body {
            Body::Axiom => self.open_body(row, held).is_some(),
            Body::Sealed => self.unfolds_here(row, held),
            _ => {
                self.opened(d);
                self.unfolds_here(row, held)
            }
        }
    }

    fn opens(&mut self, row: DefRow, held: Held) -> bool {
        let open = held != Held::NONE && self.includes(held, row.face);
        if open {
            self.shape_mut(row).open = held;
        }
        open
    }

    fn shape_mut(&mut self, row: DefRow) -> &mut DefRow {
        self.def_row(DefId(row.id));
        &mut self.shapes.defs[row.id as usize % ROWS]
    }

    /// The text that it unfolds to, by which evaluation comes to every body: the read is noted, also of a body that has
    /// not come. None: it does not unfold here.
    #[inline(always)]
    pub(crate) fn open_body(&mut self, row: DefRow, held: Held) -> Option<Tm> {
        if !self.unfolds_here(row, held) {
            return None;
        }
        if row.flags & OPENED == 0 {
            self.first_opened(row);
        }
        if row.body == Tm(0) {
            self.owed(row)
        } else {
            Some(row.body)
        }
    }

    /// The same for a step of evaluation, which is counted.
    #[inline(always)]
    pub(crate) fn enter_body(&mut self, row: DefRow, held: Held) -> Option<Tm> {
        let body = self.open_body(row, held)?;
        let (all, places) = &mut self.shapes.opened;
        let place = match row.flags & OPENED {
            0 => places[&row.id],
            _ => row.place,
        };
        all[place as usize].1 += 1;
        Some(body)
    }

    #[cold]
    fn first_opened(&mut self, row: DefRow) {
        self.opened(DefId(row.id));
        if row.body != Tm(0) {
            self.reads.note(Read::Text, row.id);
        }
        let (all, places) = &mut self.shapes.opened;
        let place = *places.entry(row.id).or_insert(all.len() as u32);
        if place as usize == all.len() {
            all.push((row.id, 0));
        }
        let it = self.shape_mut(row);
        (it.flags, it.place) = (it.flags | OPENED, place);
        self.may_recur(DefId(row.id), row.body);
    }

    /// The definitions that evaluation has unfolded, by their ids on the wire, with how often.
    pub fn times_opened(&self) -> impl Iterator<Item = (u32, u64)> {
        (self.shapes.opened.0.iter().filter(|it| it.1 > 0)).map(|&(d, n)| (self.outer_id(d).1, n))
    }

    #[cold]
    fn owed(&mut self, row: DefRow) -> Option<Tm> {
        let given = self.given(DefId(row.id));
        if let Given::Body(t) = given {
            self.reads.note(Read::Text, row.id);
            self.may_recur(DefId(row.id), t);
        }
        let row = self.shape_mut(row);
        match given {
            Given::Not => limit(Limit::Body),
            Given::Never => {}
            Given::Body(t) => row.body = t,
        }
        Some(row.body).filter(|&t| t != Tm(0))
    }

    /// Notes that the operation has answered.
    #[inline(always)]
    pub(crate) fn answered(&mut self, d: DefId) {
        let row = self.def_row(d);
        if row.flags & ANSWERED == 0 {
            self.reads.note(Read::Native, row.id);
            self.shape_mut(row).flags |= ANSWERED;
        }
    }

    /// What this task takes a late body for: what it was when the task first asked.
    fn given(&mut self, d: DefId) -> Given {
        let key = [u64::from(d.0) + 1];
        if self.given.get(key) == 0 {
            let found = match self.given_now(d) {
                Given::Not => 1,
                Given::Never => 2,
                Given::Body(t) => t.0.into(),
            };
            self.given.put(key, found);
        }
        match self.given.get(key) {
            1 => Given::Not,
            2 => Given::Never,
            t => Given::Body(Tm(t as u32)),
        }
    }

    /// Bit k, if the body forces its argument k first.
    #[inline(always)]
    pub(crate) fn strict(&mut self, row: DefRow, held: Held) -> u32 {
        assert!(row.shaped);
        if row.strict.0 == held {
            return row.strict.1;
        }
        // (no node begins within three words after another)
        let it = self.known(Tm(row.body.0 + 2), held, |m| m.find_strict(row.body, held));
        self.shape_mut(row).strict = (held, it);
        it
    }

    /// The row with what the body shows, if it is open where these symbols hold. An elaborator's task reads the body for it.
    #[inline(always)]
    pub(crate) fn shaped(&mut self, d: DefId, held: Held) -> DefRow {
        let row = self.def_row(d);
        if row.shaped {
            row
        } else {
            self.shape_now(row, held)
        }
    }

    #[cold]
    fn shape_now(&mut self, row: DefRow, held: Held) -> DefRow {
        let Some(body) = self.open_body(row, held) else {
            return self.def_row(DefId(row.id));
        };
        self.shapes.of_data = false;
        let found = match row.earlier {
            (of, found) if of == body => found,
            _ => self.shape_of(body),
        };
        let kept = if self.shapes.of_data { Tm(0) } else { body };
        let (row, [takes, light, flags]) = (self.shape_mut(row), found);
        row.earlier = (kept, found);
        (row.body, row.takes, row.light, row.shaped) = (body, takes, light, true);
        row.flags |= flags;
        *row
    }

    /// How many arguments it takes, whether it is light, and its flags.
    fn shape_of(&mut self, body: Tm) -> [u8; 3] {
        self.meter.probe();
        let terms = self.terms;
        let (binders, inner) = spine(terms, body);
        let head = self.terms.app(inner).and_then(|(f, _)| self.terms.var(f));
        let bound = head.and_then(|x| binders.iter().rev().nth(x as usize)?.err());
        let picks = |&method: &Tm| {
            let inner = terms.lams(method).1;
            let head = terms.app(inner).map_or(inner, |(f, _)| f);
            terms.weight(inner) == 1 || terms.weight(inner) <= 4 && terms.var(head).is_some()
        };
        let thin = bound
            .and_then(|cases| terms.app(cases))
            .is_some_and(|(e, shared)| {
                let Node::Elim(d, ..) = terms.node(e) else {
                    return false;
                };
                shared[shared.len() - self.eliminated(d).cons.len()..]
                    .iter()
                    .all(picks)
            });
        let alias = referent(self.terms, body).is_some();
        let chooses = self
            .terms
            .app(inner)
            .is_some_and(|(f, _)| self.terms.cases(f).is_some());
        let flags =
            (u8::from(alias) * ALIAS) | (u8::from(thin) * THIN) | (u8::from(chooses) * CHOOSES);
        let (takes, light) = (
            binders.iter().flatten().count() as u8,
            self.light(body).unwrap_or(0),
        );
        [takes, light, flags]
    }

    #[inline(never)]
    fn new_def_row(&mut self, d: DefId) {
        let row = &mut self.shapes.defs[d.0 as usize % ROWS];
        let earlier = if row.id == d.0 {
            row.earlier
        } else {
            Default::default()
        };
        if row.id == d.0 && row.op == 0 && row.lasts {
            (row.open, row.strict.0, row.task) = (row.face, Held(u32::MAX), self.epoch);
            (row.flags, row.shaped) = (row.flags & (SEALED | READS_SYMBOLS), false);
            (row.takes, row.light) = (0, 0);
            return self.reads.note(Read::Interface, d.0);
        }
        let def = self.def(d);
        self.reads.note(Read::Interface, d.0);
        let (body, face) = match def.body {
            Body::Defined(t) => (t, Held::NONE),
            Body::Withheld(_) => (def.given().map_or(Tm(0), |it| it.0), Held::NONE),
            Body::Axiom | Body::Late => (Tm(0), Held::NONE),
            Body::Sealed => {
