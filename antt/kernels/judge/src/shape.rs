









































                        held,
                        hypotheses: 0,
                        return 0;
                        self.forced_by_value(self.part(cases, 1 + place as usize), args.len());
                        strict: 1,
                        sure: true,
                        within: (f, lams),
                    ..under
                    <= row.takes as usize + further
                    _ => 0,
                    at(self, args, which << u32::from(past))
                    at(self, args, which)
                    held,
                    hypotheses,
                    hypotheses: hypotheses << 1,
                    if cases == Val::NONE {
                    let past = self.def_row(d).op != 0 && self.terms.nat(args[0]).is_some();
                    let place = self.place(Tm(self.aux(cases)), x - bound);
                    let under = Under {
                    let which =
                    let which = self.forced_by_call(d, held, args.len(), sure);
                    self.find_forced(inner, under).reverse_bits() >> (32 - args)
                    self.shapes.applies = true;
                    Some((_, n, _)) if n < 32 => at(self, args, 1 << n),
                    strict,
                    sure: one && row.plain != Some(0),
                    unreachable!()
                    unreachable!()
                    within: (cases, bound + 1),
                    within: (within, lams),
                    }
                    };
                (lams, inner) if lams as usize == args && args <= 32 => {
                (t, takes) = (body, takes + 1);
                (u, def.face())
                ..Default::default()
                ..Default::default()
                .checked_sub(1 + x as usize)
                .filter(|_| which != 0);
                .get(which.trailing_zeros() as usize)
                .len()
                .map(|k| binders[k])
                .store(u64::from(bindings) << 32 | u64::from(shape), Relaxed);
                // a function that the closure holds
                1 => go(self, x),
                _ => (Tm(0), Held::NONE),
                _ => 0,
                _ => 0,
                _ => go(self, f),
                binders.push(Err(x));
                binders.push(Ok(takes));
                body,
                Given::Body(t) => (t, Held::NONE),
                hypotheses |= (recursive >> field & 1) << left;
                id,
                id,
                inner => inner >> 1,
                inner,
                left -= 1 + (recursive >> field & 1);
                let (reference, star) = referent(self.terms, body).expect("an alias");
                let before = header.len() - 1;
                let Node::Def(d, _) = self.terms.node(reference) else {
                let Node::Sub(_, _, u) = self.terms.node(def.ty) else {
                let row = self.con_row(ConId(data.first_con.0 + k));
                Node::App(..) => match self.terms.cases(f) {
                Node::Def(d, _) => {
                Node::Elim(..) => 0,
                Node::Var(x) if sure && strict != 0 && x >= bound => {
                Node::Var(x) if x < 32 && hypotheses >> x & 1 == 1 => at(self, args, strict),
                return false;
                self.forced_by_call(d, held, args + usize::from(star), sure) >> u32::from(star)
                self.forced_by_call(DefId(header.aux()), held, before + args, true) >> before
                self.terms.lams(shared[row.method as usize]).0 as usize
                Some((_, indices, _)) if indices < args.min(32) => 1 << indices,
                Some(all | 1u32.checked_shl(k as u32)?)
                t = body;
                Under {
                Under {
                | (u8::from(self.fits(body, &mut { SMALL })) * IN_PLACE);
                }
                }
                }
                },
                },
                },
                };
                };
            && (0..data.cons.len() as u32).all(|k| {
            && let Node::App(e, _) = self.terms.node(cases)
            && let Node::Elim(.., n) = self.terms.node(e)
            && let Node::Var(x) = self.terms.node(f)
            && let Some(&on) = args.get(n as usize)
            && let Some(Err(cases)) = binder(x)
            &data.info().cons[con.at as usize].recs,
            (0..data.cons.len() as u32).map(|k| self.con_row(ConId(data.first_con.0 + k))),
            ) {
            );
            0
            0 => self.takes.into(),
            _ => 0,
            _ => 0,
            _ => 0,
            _ => return (binders, t),
            answer,
            applies: false,
            arg.map_or(0, |&a| go(m, a))
            at: con.at,
            binders
            body,
            Body::Axiom => (Tm(0), Held::NONE),
            Body::Defined(t) => (t, Held::NONE),
            Body::Late => match self.given(d) {
            Body::Sealed => {
            cons: rows(ConRow {
            data.cons[con.at as usize].sort,
            data: con.data,
            def.shape
            defs: rows(DefRow {
            face,
            false => Given::Not,
            flags,
            for field in 0..32 - recursive.leading_zeros() {
            forced = self.find_forced(on, under);
            forced = self.find_forced(t, under);
            fuel: 0,
            held,
            held,
            held,
            hypotheses,
            hypotheses: 0,
            hypotheses: 0,
            id: c.0,
            id: d.0,
            Kind::Call | Kind::Rigid if header.len() <= 32 => {
            Kind::Cases => match self.terms.cases(Tm(header.aux())) {
            Kind::Clo => match self.terms.lams(Tm(header.aux())) {
            let (lams, inner) = self.terms.lams(shared[row.method as usize]);
            let (recursive, mut hypotheses, mut left) = (row.plain.unwrap_or(0), 0, lams);
            let (t, held) = (Tm(self.aux(cases)), Lenv::of(self.part(cases, 0)).held());
            let arg = args
            let flags = (u8::from(referent(self.terms, body).is_some()) * ALIAS)
            let forced = self.find_forced(
            let found = self.forced_by_cases(t, held, further, cases);
            let may = !row.sealed() || self.unfolds(row, held);
            let Some(more) = lams.checked_sub(row.takes).filter(|_| lams < 32) else {
            let takes = spine(self.terms, body).0.iter().flatten().count() as u8;
            limit(Limit::Body)
            matches!(terms.node(e), Node::Elim(.., n, _) if n as usize == args.len())
            method: (data.params.len() + data.sorts.len()) as u32 + con.at,
            more > strict.trailing_zeros() && forced == 1 << (more - 1 - strict.trailing_zeros())
            Node::App(f, args) => match self.terms.node(f) {
            Node::Lam(_, body) if takes < u8::MAX.into() => {
            Node::Let(_, x, body) => match self.find_forced(
            Node::Let(_, x, body) if is_closure(terms, x) && !cfg!(antt_plain_way) => {
            Node::The(_, x) | Node::Proj(x, _) => go(self, x),
            Node::Var(x) => 1u32.checked_shl(x).unwrap_or(0),
            None => Some(all),
            op => crate::native::arity(op),
            op,
            open: face,
            plain: recs.iter().enumerate().try_fold(0, bit),
            return 0;
            return 0;
            return 0;
            return u32::from(args == crate::native::arity(row.op));
            self.loops.put(key, (found | APPLIES).into());
            self.meter.probe();
            self.meter.tick(FUEL.into());
            self.new_con_row(c);
            self.new_def_row(d);
            self.opened(DefId(row.id));
            self.opened(DefId(row.id));
            self.reads.note(Read::Native, row.id);
            self.row_mut(row).flags |= ANSWERED;
            self.row_mut(row).flags |= OPENED;
            self.row_mut(row).open = held;
            self.shapes.unread = self.shapes.unread.or(may.then_some(d));
            shape = u32::from_le_bytes([takes, flags, 0, 0]);
            Some(_) => None,
            Some(body) if args >= row.takes.into() => self.find_strict(body, held, sure),
            Some(body) if row.alias() => {
            Some(r) if r.doms == 0 && r.indices.is_empty() && r.sort == sort && sort < 1 << 10 => {
            sort,
            strict,
            strict: 0,
            strict: 0,
            sure,
            sure,
            sure: true,
            SYM
            takes,
            takes: (recs.len() + recs.iter().flatten().count()) as u32,
            task: self.epoch,
            task: self.epoch,
            true => now,
            unreachable!()
            unreachable!()
            unreachable!()
            unread: None,
            within: (cases, bound),
            within: (Val::NONE, 0),
            within: (Val::NONE, 0),
            | (u8::from(def.body == Body::Late) * LATE)
            | (u8::from(sealed) * SEALED)
            | (u8::from(self.g.sym(d.0) != 0) * READS_SYMBOLS);
            }
            }
            }
            }
            }
            }
            }
            })
            }),
            }),
            },
            },
            },
            },
            },
            };
        &mut self,
        &mut self.shapes.defs[row.id as usize % ROWS]
        (1..=4).contains(&data.cons.len())
        (self.reads).note(if sealed { Read::Interface } else { Read::Kind }, d.0);
        (self.shapes.fuel, self.shapes.applies, self.shapes.unread) = (FUEL, false, None);
        );
        );
        // the one method that recurs comes last: what it gives its hypothesis runs, if the others force it
        _ => (t, false),
        _ => false,
        arg.and_then(|k| 1u32.checked_shl(k.ok()?)).unwrap_or(0)
        assert!(self.unfolds(row, held));
        found.unwrap_or(if self.shapes.applies { APPLIES } else { 0 })
        further: usize,
        held: Held,
        if !sure && !self.reads.has(Read::Body, d.0) {
        if (row.id, row.task) != (c.0, self.epoch) {
        if (row.id, row.task) != (d.0, self.epoch) {
        if known >> 32 != bindings.into() && body != Tm(0) {
        if let Node::App(f, args) = self.terms.node(t)
        if open {
        if row.body == Tm(0) {
        if row.flags & ANSWERED == 0 {
        if row.flags & OPENED == 0 {
        if row.op != 0 {
        if self.flags & READS_SYMBOLS != 0 {
        if self.loops.get(key) == 0 {
        if self.shapes.fuel == 0 {
        if self.shapes.fuel == 0 || self.terms.closed(t) {
        if wanting {
        let ([takes, flags, ..], op) = (shape.to_le_bytes(), def.native.load(Relaxed));
        let (binders, t) = spine(self.terms, body);
        let (body, face) = match def.body {
        let (e, shared) = self.terms.app(cases).expect("cases");
        let (header, held) = (self.header(f), Lenv::of(self.part(f, 0)).held());
        let (known, bindings) = (def.shape.load(Relaxed), self.g.bindings.load(Relaxed));
        let (recs, sort) = (
        let answer = if op == 0 { 0 } else { self.first_answer(d).0 };
        let arg = binder(forced.trailing_zeros()).filter(|_| forced != 0);
        let at = |m: &mut Self, args: &[Tm], which: u32| {
        let binder = |x: u32| {
        let bit = |all: u32, (k, rec): (usize, &Option<crate::data::RecInfo>)| match rec {
        let call = f.tag() == Tag::Call && self.kind(f) == Kind::Call;
        let con = self.g.con(c);
        let data = self.data_decl(con.data);
        let data = self.data_decl(d);
        let data = self.data_decl(d);
        let def = self.g.def(d);
        let entered = !self.found_wanting(row) && (self.unfolds(row, held) || self.waits(row));
        let f = if call { f } else { self.force(f) };
        let flags = flags
        let found = bits.find(|&strict| self.in_every_case(t, held, strict, within));
        let fuel = self.shapes.fuel;
        let go = |m: &mut Self, t| m.find_forced(t, under);
        let id = u32::MAX;
        let key = [cases.0, further as u64];
        let mut bits = (0..8 * u32::from(self.every_method_ends(t, further))).map(|k| 1 << k);
        let mut forced = 0;
        let mut rows = Vec::from_iter(
        let mut shape = if body == Tm(0) { 0 } else { known as u32 };
        let Node::App(e, shared) = self.terms.node(cases) else {
        let Node::Elim(d, ..) = self.terms.node(e) else {
        let Node::Elim(d, ..) = self.terms.node(e) else {
        let now = self.g.given(d);
        let one = rows.iter().filter(|row| row.plain != Some(0)).count() == 1;
        let open = held != Held::NONE && self.includes(held, row.face);
        let open = row.face == Held::NONE || row.open == held || self.opens(row, held);
        let row = &self.shapes.cons[c.0 as usize % ROWS];
        let row = &self.shapes.defs[d.0 as usize % ROWS];
        let row = ConRow {
        let row = self.def_row(d);
        let row = self.def_row(d);
        let sealed = def.body == Body::Sealed;
        let under = Under {
        let under = Under {
        let Under {
        let wanting = row.body == Tm(0) && !self.waits(row);
        match entered.then(|| self.open_body(row, held)) {
        match header.kind() {
        match self.g.gift(d).at.load(Relaxed) < self.session - 1 {
        match self.op {
        match self.terms.node(t) {
        match terms.node(t) {
        Node::App(e, args) => {
        Node::Lam(..) => true,
        open
        open && row.body != Tm(0)
        row.body
        row.late() && self.given(DefId(row.id)) == Given::Not
        rows.into_iter().all(|row| {
        rows.sort_by_key(|row| row.plain != Some(0));
        self.def_row(DefId(row.id));
        self.find_forced(t, under)
        self.find_strict(row.body, held, true)
        self.flags & ALIAS != 0 && self.op == 0 && !cfg!(antt_plain_way)
        self.flags & IN_PLACE != 0
        self.flags & LATE != 0
        self.flags & SEALED != 0
        self.loops.get(key) as u32 & !APPLIES
        self.meter.probe();
        self.meter.probe();
        self.meter.words(binders.len());
        self.shapes.cons[c.0 as usize % ROWS]
        self.shapes.cons[c.0 as usize % ROWS] = row;
        self.shapes.defs[d.0 as usize % ROWS]
        self.shapes.defs[d.0 as usize % ROWS] = DefRow {
        self.shapes.fuel -= 1;
        self.shapes.fuel -= 1;
        self.shapes.fuel = FUEL * u32::from(self.terms.var(t).is_none());
        self.shapes.fuel = FUEL;
        self.shapes.fuel = fuel;
        Shapes {
        Some((f, &[a])) if matches!(terms.node(a), Node::Star) => (f, true),
        t: Tm,
        Val::con0(self.answer + (order as i8 + 1) as u32)
        wanting
        within: Val,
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
        } = under;
        } else if self.terms.var(t).is_none() {
        } else {
        })
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    ) -> u32 {
    /// a body that might have told more
    /// arguments. `within`: the cases, if their values are to be looked at.
    /// at only if the task has read it.
    /// Bit k, if a call with so many arguments forces argument k first. Unless it is `sure` to run, its body is looked
    /// Bit k, if the body forces its argument k first.
    /// Bit k, if the eliminator at the cases `t`, where no scrutinee is stuck, forces first the k-th of so many further
    /// Bit k, if this function, which is about to run at so many arguments, forces argument k first.
    /// bit k: field k is recursive. None: some such field has domains or indices, is of another sort, or lies past 32.
    /// Bit x, if x is known to be the variable whose head form a function's body needs first, before anything can be
    /// Does every method force this further argument first, if its hypotheses do?
    /// has not come.
    /// How many arguments a call needs before it computes.
    /// how many arguments the body binds before it computes
    /// It has no body and gets none. To ask is to read that.
    /// Its body has not come, and may.
    /// its method's place among the eliminator's arguments, and how many fields and hypotheses that takes
    /// Notes that the operation has answered.
    /// of an operation, the first constructor of the type in which it answers
    /// Some constructor is there, and no method's λs take more than the fields and `further` arguments.
    /// stuck. An argument that is only handed back is left to the caller's loop.
    /// the closure in whose text this stands, if its values are to be looked at, and how many variables are bound since
    /// The flag of a call.
    /// the last set that was found to include the face
    /// the method that recurs gives its hypothesis what a function of the cases makes
    /// The same by the values of these cases.
    /// the task for which the row was made
    /// the text is about to run, so that a body which it enters first may be opened now
    /// the text that it unfolds to where `face` holds; 0 of an axiom
    /// The text that it unfolds to, which leaves this file by no other way: the read is noted, also of a body that
    /// What this task takes a late body for: what it was when the task began.
    /// Whether a reference unfolds where these symbols hold.
    answer: u32,
    applies: bool,
    body: Tm,
    cons: Box<[ConRow; ROWS]>,
    defs: Box<[DefRow; ROWS]>,
    face: Held,
    flags: u8,
    fn every_method_ends(&mut self, cases: Tm, further: usize) -> bool {
    fn find_forced(&mut self, t: Tm, under: Under) -> u32 {
    fn find_strict(&mut self, body: Tm, held: Held, sure: bool) -> u32 {
    fn forced_by_call(&mut self, d: DefId, held: Held, args: usize, sure: bool) -> u32 {
    fn forced_by_value(&mut self, f: Val, args: usize) -> u32 {
    fn in_every_case(&mut self, cases: Tm, held: Held, strict: u32, within: Val) -> bool {
    fn new_con_row(&mut self, c: ConId) {
    fn new_def_row(&mut self, d: DefId) {
    fn opens(&mut self, row: DefRow, held: Held) -> bool {
    fn row_mut(&mut self, row: DefRow) -> &mut DefRow {
    fuel: u32,
    held: Held,
    hypotheses: u32,
    id: u32,
    id: u32,
    let (f, star) = match terms.app(t) {
    let (mut binders, mut takes) = (Vec::new(), 0);
    loop {
    match terms.node(t) {
    open: Held,
    pub at: u32,
    pub data: DataId,
    pub fn alias(self) -> bool {
    pub fn answer(self, order: Ordering) -> Val {
    pub fn given(&self, d: DefId) -> Given {
    pub fn late(self) -> bool {
    pub fn needs(self) -> usize {
    pub fn new() -> Shapes {
    pub fn sealed(self) -> bool {
    pub fn small(self) -> bool {
    pub fn sym(self) -> u64 {
    pub method: u32,
    pub op: u8,
    pub plain: Option<u32>,
    pub sort: u32,
    pub takes: u32,
    pub takes: u8,
    pub unread: Option<DefId>,
    pub(crate) fn answered(&mut self, d: DefId) {
    pub(crate) fn con_row(&mut self, c: ConId) -> ConRow {
    pub(crate) fn def_row(&mut self, d: DefId) -> DefRow {
    pub(crate) fn forced_by_body(&mut self, t: Tm, held: Held) -> u32 {
    pub(crate) fn forced_by_cases(
    pub(crate) fn forced_by_held(&mut self, cases: Val, further: usize) -> u32 {
    pub(crate) fn found_wanting(&mut self, row: DefRow) -> bool {
    pub(crate) fn open_body(&mut self, row: DefRow, held: Held) -> Tm {
    pub(crate) fn strict(&mut self, row: DefRow, held: Held) -> u32 {
    pub(crate) fn unfolds(&mut self, row: DefRow, held: Held) -> bool {
    pub(crate) fn waits(&mut self, row: DefRow) -> bool {
    strict: u32,
    sure: bool,
    task: u32,
    task: u32,
    terms.def(f).map(|_| (f, star))
    vec![row; ROWS].try_into().ok().expect("so many")
    within: (Val, u32),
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
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What evaluation reads off a declaration or a text again and again, kept in small tables of the thread.
/// A body of up to so many nodes is lowered in place of its call.
/// A text whose value is a closure over it: to evaluate it twice loses no work.
/// How many nodes are read to find what a text forces.
/// It is lowered in place of its call.
/// Its body was declared to come later.
/// Made in place, not on the stack.
/// Of `c` or `c *`: the reference, and whether the proof is there.
/// Of cases: their text does not tell, but their values may.
/// The body is another reference, perhaps at `*`.
/// This task has opened it.
/// What a body binds before it computes, λs by number and `let`s of closures by text, and what is under them.
/// What a text is read under: the symbols that hold, and the variables that force first the argument that `strict` names.
const ALIAS: u8 = 1;
const ANSWERED: u8 = 128;
const FUEL: u32 = 256;
const IN_PLACE: u8 = 2;
const LATE: u8 = 32;
const OPENED: u8 = 64;
const READS_SYMBOLS: u8 = 8;
const ROWS: usize = 1 << 12;
const SEALED: u8 = 4;
fn rows<T: Clone>(row: T) -> Box<[T; ROWS]> {
fn spine(terms: &Terms, mut t: Tm) -> (Vec<Result<u32, Tm>>, Tm) {
impl DefRow {
impl Machine<'_> {
impl Shapes {
pub const APPLIES: u32 = 1 << 31;
pub const SMALL: u32 = 120;
pub fn is_closure(terms: &Terms, t: Tm) -> bool {
pub fn referent(terms: &Terms, t: Tm) -> Option<(Tm, bool)> {
pub struct ConRow {
pub struct DefRow {
pub struct Shapes {
struct Under {
use crate::globals::{Body, ConId, DataId, DefId, Given};
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::reads::Read;
use crate::term::{Node, Terms, Tm};
use crate::value::{Kind, Lenv, SYM, Tag, Val};
use std::cmp::Ordering;
use std::sync::atomic::Ordering::Relaxed;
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
