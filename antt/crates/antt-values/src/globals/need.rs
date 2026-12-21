// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items of a session, which threads share and load as they need them, and what a thread elaborates with.

use super::*;
use crate::held::Held;
use crate::limit::{Limit, No, Res, limit, want};
use crate::load::{CUT, Nodes, Reader, extension};
use crate::machine::Exact;
use crate::machine::Machine;
use crate::raw::{Lent, Tied, address_space};
use crate::reads::{ELIMINATED, LITERAL, Read};
use crate::shape::Shapes;
use crate::term::{Builder, List, Name, Node, Pen, SYM, Tm, tag};
use crate::{data, held, kan, native, text};
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, PoisonError};

/// What comes of asking for the body of a definition that was loaded without one.
pub enum Late<'a> {
    /// a part of tag 20
    Given(&'a [u8]),
    Never,
    NotYet,
}

/// Where items come from. Tables: 0 definitions and symbols, 1 data, 2 records.
pub trait Source {
    /// One part (tag 1 to 3, with or without 16), whose names and levels count from 0. A definition may be of kind 5, a type
    /// alone: it has a body, which `late` gives.
    fn item(&self, table: u8, id: u32) -> &[u8];
    fn late(&self, def: u32) -> Late<'_>;
    /// It has no body because its text has holes, and may compute when they are filled.
    fn has_holes(&self, def: u32) -> bool;
    /// It is not private to another module, nor a function of a `where` block.
    fn may_be_named(&self, _def: u32) -> bool {
        true
    }
    /// The bindings from number `from` on: parts of tag 0, 6 or 7.
    fn bindings(&self, from: usize) -> Vec<Vec<u8>>;
}

#[derive(Default)]
pub struct Need {
    source: Lent,
    spare: Vec<Nodes>,
    /// a limit that was caught, of those that are no one's own allowance
    pub(crate) felt: Option<Limit>,
    /// how many bindings it has seen taken in
    bound: usize,
    /// how often it was told what may be otherwise for another task
    pub(crate) told: u64,
}

impl Need {
    pub(crate) fn rest(&mut self) {
        self.spare.truncate(4);
        self.spare.retain(|it| !it.holds_much());
    }
}

/// One for a run.
#[derive(Clone)]
pub struct Session(Arc<Globals>);

impl Session {
    pub fn new() -> Session {
        // an eighth of the address space, in words of four bytes
        let g = Globals::new(1 << (address_space() / 32).clamp(1 << 20, 1 << 31).ilog2());
        let rules = kan::start(&g, &mut Pen::default());
        assert!(g.rules.set(rules).is_ok());
        Session(Arc::new(g))
    }

    /// The body that came late for this definition is withdrawn: it is asked for again.
    pub fn take_back(&self, outer: u32) {
        let item = (self.0.standing(0, outer)).and_then(|id| self.0.loaded(id.0));
        if let Some(Decl::Def(def)) = item.map(|it| &it.decl)
            && def.body == Body::Late
            && def.gift.swap(0, Relaxed) != 0
        {
            self.0.withdrawn.fetch_add(1, Relaxed);
        }
    }

    /// How many words its items hold.
    pub fn words(&self) -> usize {
        self.0.terms.lasting()
    }
}

/// One for a thread. Its machine has the room of the largest task so far: so many halvings less than the most.
pub struct Worker(Option<Tied>, Session, u32);

/// Steps of the wire, bytes of values, and the lowest address of the stack that may be used (0: none).
#[derive(Clone, Copy)]
pub struct Limits {
    pub steps: u64,
    pub bytes: u64,
    pub floor: usize,
}

impl Worker {
    pub fn new(session: &Session) -> Worker {
        Worker(None, session.clone(), 5)
    }

    /// False: the address space for a task, some ten megabytes at first, is not to be had.
    pub fn has_room(&mut self) -> bool {
        if self.0.is_none() {
            self.0 = Tied::new(self.1.0.clone(), self.2);
        }
        self.0.is_some()
    }

    /// A task: all values, blanks and terms of the one before are gone. Limits unwind up to `Machine::catch`, or
    /// through this call if they are met before the work begins (`limit::caught`).
    pub fn task<T>(
        &mut self,
        source: &dyn Source,
        limits: Limits,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
    ) -> T {
        let done = self.task_kept(source, limits, work);
        self.rest();
        done
    }

    /// The same, and all that it has made stays for `go_on`, until `rest` or the next task.
    pub fn task_kept<T>(
        &mut self,
        source: &dyn Source,
        limits: Limits,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
    ) -> T {
        // (twice its bytes, of 32 GiB)
        let less = (limits.bytes.saturating_sub(1).leading_zeros()).saturating_sub(30);
        if less < self.2
            && let Some(wider) = Tied::new(self.1.0.clone(), less)
        {
            (self.0, self.2) = (Some(wider), less);
        }
        self.lent(source, |m| {
            m.meter.begin(u64::MAX, limits.floor);
            m.need.felt = None;
            m.bind_more();
            m.begin(limits.steps, limits.bytes, limits.floor);
            work(m)
        })
    }

    /// After `task_kept`, of the same source, if no blank has been made: values, terms, what was found and what was read
    /// stay, and the bytes count on. The steps begin anew.
    pub fn go_on<T>(
        &mut self,
        source: &dyn Source,
        limits: Limits,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
    ) -> T {
        self.lent(source, |m| {
            m.begin_again(limits.steps, limits.floor);
            work(m)
        })
    }

    /// Gives back what a large task has held.
    pub fn rest(&mut self) {
        self.0.iter_mut().for_each(|it| it.with(|m| m.rest()));
    }

    fn lent<T>(
        &mut self,
        source: &dyn Source,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
    ) -> T {
        self.has_room();
        let m = (self.0.as_mut()).unwrap_or_else(|| limit(Limit::Memory));
        let work = |m: &mut Machine<'_>| {
            let done = work(m);
            m.tell_the_audit();
            (done, m.audit.spoiled)
        };
        let (done, spoiled) = m.with(|m| Lent::lend(m, |m| &mut m.need.source, source, work));
        if spoiled {
            self.0 = None;
        }
        done
    }
}

/// Names with the numbers of their types' nodes.
type Named = (Vec<Name>, Vec<u32>);

fn tele(nodes: &Nodes, b: &mut Builder, r: &mut Reader) -> Res<Named> {
    let all = r.list(|r| Ok((b.name(r.bytes()?), nodes.root(r)?)))?;
    Ok(all.into_iter().unzip())
}

fn terms(nodes: &mut Nodes, b: &mut Builder, roots: &[u32]) -> Tele {
    roots.iter().map(|&k| nodes.term(b, k)).collect()
}

fn data(g: &Globals, b: &mut Builder, nodes: &mut Nodes, r: &mut Reader, id: DataId) -> Res<Data> {
    let (levels, universe, (names, params)) = (r.parameters()?, r.level(b)?, tele(nodes, b, r)?);
    let sorts = r.list(|r| tele(nodes, b, r))?;
    let cons = r.list(|r| {
        let mut names = Vec::new();
        let fields = r.list(|r| match (r.u8()?, names.push(b.name(r.bytes()?))) {
            (0, _) => Ok(((Vec::new(), vec![nodes.root(r)?]), None)),
            _ => Ok((
                tele(nodes, b, r)?,
                Some((r.u32()?, r.list(|r| nodes.root(r))?)),
            )),
        })?;
        let (sort, indices) = (r.u32()?, r.list(|r| nodes.root(r))?);
        names.extend(r.list(|r| Ok(b.name(r.bytes()?)))?);
        Ok((names, fields, sort, indices, r.list(|r| nodes.root(r))?))
    })?;
    let first_con = g.new_cons(id, cons.iter().map(|c| c.1.len() as u32));
    nodes.build(g, b, Some((id.0, first_con)));
    let con = |(names, fields, sort, indices, faces): &(Vec<Name>, Vec<_>, u32, Vec<_>, Vec<_>)| {
        let field = |((names, types), rec): &(Named, Option<(u32, Vec<_>)>)| match rec {
            None => Field::Ext(nodes.term(b, types[0])),
            Some((sort, indices)) => Field::Rec {
                doms: terms(nodes, b, types),
                names: names[..].into(),
                sort: *sort,
                indices: terms(nodes, b, indices),
            },
        };
        Con {
            fields: fields.iter().map(field).collect(),
            sort: *sort,
            indices: terms(nodes, b, indices),
            dims: (names.len() - fields.len()) as u32,
            names: names[..].into(),
            boundary: terms(nodes, b, faces).as_chunks().0.into(),
        }
    };
    let cons = cons.iter().map(con).collect();
    let sort = |(names, indices): Named| Sort {
        indices: terms(nodes, b, &indices),
        names: names.into(),
    };
    Ok(Data {
        levels,
        universe,
        sorts: sorts.into_iter().map(sort).collect(),
        params: terms(nodes, b, &params),
        names: names.into(),
        cons,
        first_con,
        derived: Default::default(),
    })
}

fn record(g: &Globals, b: &mut Builder, nodes: &mut Nodes, r: &mut Reader) -> Res<Record> {
    let (levels, universe) = (r.parameters()?, r.level(b)?);
    let ((names, params), (labels, fields)) = (tele(nodes, b, r)?, tele(nodes, b, r)?);
    nodes.build(g, b, None);
    Ok(Record {
        levels,
        universe,
        params: terms(nodes, b, &params),
        names: names.into(),
        labels: b.labels(&labels),
        fields: terms(nodes, b, &fields),
        derived: Default::default(),
    })
}

/// Of a declaration: `SYM`, if it names another item or a literal. It goes by the declaration's own text, since no read is noted for it.
fn flags(nodes: &Nodes, own: u32) -> u8 {
    let another = |(by, id)| matches!(by, tag::DEF | tag::COFSYM) || id != own;
    u8::from(nodes.has_literals() || nodes.references().any(another)) * SYM
}

/// From so many nodes on a body is not loaded with its type; the form of such a definition, which is not the wire's.
const LARGE: usize = 24;
const WITHHELD: u8 = u8::MAX;

impl<'h> Machine<'h> {
    /// A definition, which is loaded now if it has not been.
    #[inline]
    pub(super) fn def(&mut self, d: DefId) -> &'h Def {
        if let Some(Decl::Def(it)) = self.g.loaded(d.0).map(|it| &it.decl) {
            return it;
        }
        self.load(0, self.g.outer(ItemId(d.0)).1);
        self.g.def(d)
    }

    /// The definition of this id on the wire. Nothing is loaded or read.
    pub fn def_id(&mut self, outer: u32) -> DefId {
        self.g.name_def(outer)
    }

    pub fn symbol_id(&mut self, outer: u32) -> SymId {
        SymId(self.looked_at(tag::COFSYM, outer))
    }

    pub fn data_id(&mut self, outer: u32) -> DataId {
        let d = DataId(self.looked_at(tag::DATATY, outer));
        if self.g.bound.iter().any(|it| it.get() == Some(&d)) {
            self.reads.note(Read::Native, d.0);
        }
        d
    }

    pub fn record_id(&mut self, outer: u32) -> RecId {
        RecId(self.looked_at(tag::RECORDTY, outer))
    }

    pub fn con_id(&mut self, data: u32, k: u32) -> ConId {
        let data = self.data_id(data);
        ConId(self.g.data(data).first_con.0 + k)
    }

    fn looked_at(&mut self, by: u8, outer: u32) -> u32 {
        let id = self.named(by, outer).0;
        self.reads.note(Read::Interface, id);
        id
    }

    /// The table and id on the wire.
    pub fn outer_id(&self, item: u32) -> (u8, u32) {
        self.g.outer(ItemId(item))
    }

    /// The item that a node of this tag names, as far loaded as a reference needs.
    fn named(&mut self, by: u8, outer: u32) -> ItemId {
        let table = match by {
            tag::DEF | tag::COFSYM => 0,
            tag::RECORDTY => 2,
            _ => 1,
        };
        if let Some(known) = self.g.standing(table, outer) {
            return known;
        }
        if by == tag::DEF {
            return ItemId(self.g.name_def(outer).0);
        }
        self.load(table, outer);
        self.g.standing(table, outer).expect("loaded")
    }

    pub(super) fn asking<T: 'static>(
        &mut self,
        ask: impl FnOnce(&mut Self, &dyn Source) -> T,
    ) -> T {
        self.need.told += 1;
        self.loading(ask)
    }

    /// For an item or a body, which is the same for all who get it.
    fn loading<T: 'static>(&mut self, ask: impl FnOnce(&mut Self, &dyn Source) -> T) -> T {
        Lent::with(self, |m| &mut m.need.source, ask)
    }

    pub(crate) fn may_be_named(&mut self, d: DefId) -> bool {
        let outer = self.outer_id(d.0).1;
        self.asking(move |_, s| s.may_be_named(outer))
    }

    /// Of a definition that does not unfold: it stands by its type until its holes are filled.
    pub fn lacks_its_body(&mut self, d: DefId) -> bool {
        let outer = self.outer_id(d.0).1;
        !self.def_row(d).sealed()
            && self.is_an_axiom(d)
            && self.asking(move |_, s| s.has_holes(outer))
    }

    #[cold]
    fn load(&mut self, table: u8, outer: u32) {
        let loaded = self.loading(|m, s| m.install(s.item(table, outer)));
        loaded.unwrap_or_else(|_| panic!("item {outer} of table {table} is no part"));
    }

    /// A limit that is no one's own allowance, if one has been caught since this was last asked: what has been found may turn on it.
    pub fn felt(&mut self) -> Option<Limit> {
        self.need.felt.take()
    }

