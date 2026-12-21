// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What evaluation reads off a declaration or a text again and again, kept in small tables of the thread.

use crate::globals::{Body, ConId, DataId, DefId, Given};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::reads::Read;
use crate::term::{Node, Terms, Tm};
use crate::value::{Kind, Lenv, SYM, Tag, Val};
use std::cmp::Ordering;
use std::sync::atomic::Ordering::Relaxed;

const ROWS: usize = 1 << 12;
/// A body of up to so many nodes is lowered in place of its call.
pub const SMALL: u32 = 120;
/// How many nodes are read to find what a text forces.
const FUEL: u32 = 256;
/// Of cases: their text does not tell, but their values may.
pub const APPLIES: u32 = 1 << 31;

#[derive(Clone, Copy, Default)]
pub struct DefRow {
    id: u32,
    /// the text that it unfolds to where `face` holds; 0 of an axiom
    body: Tm,
    face: Held,
    /// the last set that was found to include the face
    open: Held,
    /// of an operation, the first constructor of the type in which it answers
    answer: u32,
    /// the task for which the row was made
    task: u32,
    /// how many arguments the body binds before it computes
    pub takes: u8,
    pub op: u8,
    flags: u8,
}

/// The body is another reference, perhaps at `*`.
const ALIAS: u8 = 1;
/// It is lowered in place of its call.
const IN_PLACE: u8 = 2;
const SEALED: u8 = 4;
const READS_SYMBOLS: u8 = 8;
/// Its body was declared to come later.
const LATE: u8 = 32;
/// This task has opened it.
const OPENED: u8 = 64;
const ANSWERED: u8 = 128;

impl DefRow {
    /// How many arguments a call needs before it computes.
    pub fn needs(self) -> usize {
        match self.op {
            0 => self.takes.into(),
            op => crate::native::arity(op),
        }
    }

    pub fn small(self) -> bool {
        self.flags & IN_PLACE != 0
    }

    pub fn alias(self) -> bool {
        self.flags & ALIAS != 0 && self.op == 0 && !cfg!(antt_plain_way)
    }

    pub fn late(self) -> bool {
        self.flags & LATE != 0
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
        Val::con0(self.answer + (order as i8 + 1) as u32)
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
    /// bit k: field k is recursive. None: some such field has domains or indices, is of another sort, or lies past 32.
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

pub struct Shapes {
    defs: Box<[DefRow; ROWS]>,
    cons: Box<[ConRow; ROWS]>,
    fuel: u32,
    /// the method that recurs gives its hypothesis what a function of the cases makes
    applies: bool,
    /// a body that might have told more
    pub unread: Option<DefId>,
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
            fuel: 0,
            applies: false,
            unread: None,
        }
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
            Node::Let(_, x, body) if is_closure(terms, x) && !cfg!(antt_plain_way) => {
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

impl Machine<'_> {
    #[inline(always)]
    pub(crate) fn def_row(&mut self, d: DefId) -> DefRow {
        let row = &self.shapes.defs[d.0 as usize % ROWS];
        if (row.id, row.task) != (d.0, self.epoch) {
            self.new_def_row(d);
        }
        self.shapes.defs[d.0 as usize % ROWS]
    }

    /// Whether a reference unfolds where these symbols hold.
    #[inline(always)]
    pub(crate) fn unfolds(&mut self, row: DefRow, held: Held) -> bool {
        let open = row.face == Held::NONE || row.open == held || self.opens(row, held);
        open && row.body != Tm(0)
    }

    fn opens(&mut self, row: DefRow, held: Held) -> bool {
        let open = held != Held::NONE && self.includes(held, row.face);
        if open {
            self.row_mut(row).open = held;
        }
        open
    }

    fn row_mut(&mut self, row: DefRow) -> &mut DefRow {
        self.def_row(DefId(row.id));
        &mut self.shapes.defs[row.id as usize % ROWS]
    }

    /// Its body has not come, and may.
    pub(crate) fn waits(&mut self, row: DefRow) -> bool {
        row.late() && self.given(DefId(row.id)) == Given::Not
    }

    /// It has no body and gets none. To ask is to read that.
    pub(crate) fn found_wanting(&mut self, row: DefRow) -> bool {
        let wanting = row.body == Tm(0) && !self.waits(row);
        if wanting {
            self.opened(DefId(row.id));
        }
        wanting
    }

    /// The text that it unfolds to, which leaves this file by no other way: the read is noted, also of a body that
    /// has not come.
    #[inline(always)]
    pub(crate) fn open_body(&mut self, row: DefRow, held: Held) -> Tm {
        if row.flags & OPENED == 0 {
            self.opened(DefId(row.id));
            self.row_mut(row).flags |= OPENED;
        }
        if row.body == Tm(0) {
            limit(Limit::Body)
        }
        assert!(self.unfolds(row, held));
        row.body
    }

    /// Notes that the operation has answered.
    #[inline(always)]
    pub(crate) fn answered(&mut self, d: DefId) {
        let row = self.def_row(d);
        if row.flags & ANSWERED == 0 {
            self.reads.note(Read::Native, row.id);
            self.row_mut(row).flags |= ANSWERED;
        }
    }

    /// What this task takes a late body for: what it was when the task began.
    pub fn given(&self, d: DefId) -> Given {
        let now = self.g.given(d);
        match self.g.gift(d).at.load(Relaxed) < self.session - 1 {
            true => now,
            false => Given::Not,
        }
    }

    /// Bit k, if the body forces its argument k first.
    pub(crate) fn strict(&mut self, row: DefRow, held: Held) -> u32 {
        self.shapes.fuel = FUEL;
        self.find_strict(row.body, held, true)
    }

    #[cold]
    fn new_def_row(&mut self, d: DefId) {
        let def = self.g.def(d);
        let sealed = def.body == Body::Sealed;
        (self.reads).note(if sealed { Read::Interface } else { Read::Kind }, d.0);
        let (body, face) = match def.body {
            Body::Defined(t) => (t, Held::NONE),
            Body::Axiom => (Tm(0), Held::NONE),
            Body::Late => match self.given(d) {
                Given::Body(t) => (t, Held::NONE),
                _ => (Tm(0), Held::NONE),
            },
            Body::Sealed => {
                let Node::Sub(_, _, u) = self.terms.node(def.ty) else {
                    unreachable!()
                };
                (u, def.face())
            }
        };
        let (known, bindings) = (def.shape.load(Relaxed), self.g.bindings.load(Relaxed));
        let mut shape = if body == Tm(0) { 0 } else { known as u32 };
        if known >> 32 != bindings.into() && body != Tm(0) {
            self.meter.probe();
            let takes = spine(self.terms, body).0.iter().flatten().count() as u8;
            let flags = (u8::from(referent(self.terms, body).is_some()) * ALIAS)
                | (u8::from(self.fits(body, &mut { SMALL })) * IN_PLACE);
            shape = u32::from_le_bytes([takes, flags, 0, 0]);
            def.shape
                .store(u64::from(bindings) << 32 | u64::from(shape), Relaxed);
        }
        let ([takes, flags, ..], op) = (shape.to_le_bytes(), def.native.load(Relaxed));
        let flags = flags
            | (u8::from(sealed) * SEALED)
            | (u8::from(def.body == Body::Late) * LATE)
