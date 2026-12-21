// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finished terms as parts of the wire, each with lists of names and levels of its own.

use crate::globals::{DataId, DefId, Globals, RecId};
use crate::level::{GONE, MOST_PARAMETERS};
use crate::machine::Machine;
use crate::term::{Binder, BlankId, Level, Levels, Name, Node, Tm, tag};

pub fn put(out: &mut Vec<u8>, mut n: u128) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

pub fn put_text(out: &mut Vec<u8>, text: &[u8]) {
    put(out, text.len() as u128);
    out.extend(text);
}

/// The nodes of one part: `term` gives the numbers of roots, `finish` writes the list.
#[derive(Default)]
pub struct Writer {
    /// the head of the spine that was last found to hold no redex
    plain: Tm,
    nodes: Vec<u8>,
    count: u32,
    /// terms, names and levels, which lie in one store: what each is in its list
    placed: Places,
    names: u32,
    levels: u32,
    stack: Vec<u32>,
    after: Vec<u8>,
    /// the names and levels of the part, each with its number
    listed: Vec<(u32, u32)>,
    front: Front,
    /// terms whose nodes are asked for, and of the last part their numbers there, each with its place in `asked`
    pub asked: Vec<Tm>,
    pub found: Vec<(u32, usize)>,
    /// what the nodes so far name, as `mention` gives it
    pub mentions: Vec<u64>,
    /// of the level parameters that no declaration has the last that was written, or else a blank
    pub open: Option<Result<BlankId, u32>>,
    /// it writes for a reader: a level that was given up is written as its bound
    pub shows: bool,
}

/// The definition of which this may be the word.
pub fn definition_of(mention: u64) -> Option<DefId> {
    (mention & 3 == 0).then_some(DefId((mention >> 2) as u32))
}

/// A word for the item, constructor or universe that the node is.
#[inline]
pub fn mention(m: &Machine, t: Tm) -> Option<u64> {
    let (kind, it): (_, u64) = match m.terms.node(t) {
        Node::Def(DefId(it), _) | Node::Record(RecId(it), _) => (0, it.into()),
        Node::Data(DataId(it), ..) | Node::Elim(DataId(it), ..) => (0, it.into()),
        Node::Con(c, _) | Node::PathCon(c, _) => (1, c.0.into()),
        Node::Type(l) => (2, l.0.into()),
        _ => return None,
    };
    Some(it << 2 | kind)
}

/// The type with which two parts begin: its nodes, how many they are, and how many names and levels they list.
#[derive(Default)]
struct Front {
    ty: Tm,
    nodes: Vec<u8>,
    counts: [u32; 3],
    listed: Vec<(u32, u32)>,
}

/// A row is a place of the store over a number. Those past `last` are free.
#[derive(Default)]
struct Places {
    rows: Vec<u64>,
    last: usize,
    taken: usize,
}

impl Places {
    #[inline]
    fn row(&self, key: u32) -> usize {
        let mut at = (u64::from(key).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 40) as usize;
        loop {
            at &= self.last;
            let it = self.rows[at];
            if it == 0 || (it >> 32) as u32 == key {
                return at;
            }
            at += 1;
        }
    }

    #[inline]
    fn get(&self, key: u32) -> Option<u32> {
        let it = *self.rows.get((self.taken > 0).then(|| self.row(key))?)?;
        (it != 0).then_some(it as u32)
    }

    /// Of a key that it does not have.
    #[inline]
    fn put(&mut self, key: u32, value: u32) {
        if 2 * self.taken >= self.last {
            self.grow();
        }
        let at = self.row(key);
        self.rows[at] = u64::from(key) << 32 | u64::from(value);
        self.taken += 1;
    }

    #[cold]
    fn grow(&mut self) {
        let old = Vec::from_iter(self.rows.iter().take(self.last + 1).copied());
        self.clear();
        crate::machine::lengthen(&mut self.rows, 128.max(4 * old.len()), 0);
        self.last = 128.max(4 * old.len()) - 1;
        for it in old.into_iter().filter(|&it| it != 0) {
            let at = self.row((it >> 32) as u32);
            self.rows[at] = it;
            self.taken += 1;
        }
    }

    fn clear(&mut self) {
        let used = self.rows.len().min(self.last + 1);
        self.rows[..used].fill(0);
        self.rows.truncate(1 << 16);
        (self.last, self.taken) = (self.last.min(127), 0);
    }
}

/// A telescope as it is written: names and types.
pub type Named = Vec<(Name, Tm)>;

/// A field of a constructor: its name, and its type, or domains, sort and indices.
pub enum FieldOf {
    Ext(Name, Tm),
    Rec(Name, Named, u32, Vec<Tm>),
}

pub struct ConOf {
    pub fields: Vec<FieldOf>,
    pub sort: u32,
    pub indices: Vec<Tm>,
    pub dims: Vec<Name>,
    pub boundary: Vec<[Tm; 2]>,
}

fn texts(out: &mut Vec<u8>, all: &[&str]) {
    put(out, all.len() as u128);
    all.iter().for_each(|it| put_text(out, it.as_bytes()));
}

impl Writer {
    /// A part: its tag, its id if it has one, the nodes, and what `rest` writes after them.
    fn part(
        &mut self,
        tag: u8,
        id: Option<u32>,
        rest: impl FnOnce(&mut Self, &mut Vec<u8>),
    ) -> Vec<u8> {
        let mut after = std::mem::take(&mut self.after);
        after.clear();
        rest(self, &mut after);
        let mut out = Vec::with_capacity(16 + self.nodes.len() + after.len());
        out.push(tag);
        id.into_iter().for_each(|id| put(&mut out, id.into()));
        let each = |(k, t): (usize, &Tm)| Some((self.placed.get(t.0)?, k));
        self.found = self.asked.iter().enumerate().filter_map(each).collect();
        self.finish(&mut out);
        out.extend(&after);
        self.after = after;
        out
    }

    fn root(&mut self, m: &mut Machine, out: &mut Vec<u8>, t: Tm) {
        put(out, self.term(m, t).into());
    }

    fn roots(&mut self, m: &mut Machine, out: &mut Vec<u8>, ts: &[Tm]) {
        put(out, ts.len() as u128);
        ts.iter().for_each(|&t| self.root(m, out, t));
    }

    fn tele(&mut self, m: &mut Machine, out: &mut Vec<u8>, tele: &Named) {
        put(out, tele.len() as u128);
        for &(x, t) in tele {
            put_text(out, m.text_of(x).as_bytes());
            self.root(m, out, t);
        }
    }

    /// Part 1. `kind` 0: type and body; 1: an axiom; 2: sealed; 3: a symbol, whose bound is `ty`; 4: no body yet.
    pub fn def(
        &mut self,
        m: &mut Machine,
        id: u32,
        levels: &[&str],
        rank: u128,
        kind: u8,
        ty: Tm,
        body: Option<Tm>,
    ) -> Vec<u8> {
        if let (2, Node::Sub(a, ..)) = (kind, m.node(ty))
            && a == std::mem::take(&mut self.front.ty)
        {
            std::mem::swap(&mut self.nodes, &mut self.front.nodes);
            [self.count, self.names, self.levels] = self.front.counts;
            (self.front.listed.iter()).for_each(|&(key, n)| self.placed.put(key, n));
            self.placed.put(a.0, self.count - 1);
        }
        self.part(1, Some(id), |w, out| {
            texts(out, levels);
            put(out, rank);
            out.push(kind);
            ([ty].into_iter().chain(body)).for_each(|t| w.root(m, out, t));
        })
    }

    /// The next part begins with this type, and so does the sealed constant of that type, if it comes.
    pub fn begin_with(&mut self, m: &mut Machine, ty: Tm) {
        if self.term(m, ty) + 1 == self.count {
            self.front.ty = ty;
            self.front.nodes.clone_from(&self.nodes);
            self.front.counts = [self.count, self.names, self.levels];
            self.front.listed.clone_from(&self.listed);
        }
    }

    /// For another task.
    pub fn reset(&mut self) {
        self.finish(&mut Vec::new());
        self.front.ty = Tm(0);
        self.mentions.clear();
        self.open = None;
    }

    /// Part 2.
    pub fn data(
        &mut self,
        m: &mut Machine,
        id: u32,
        (levels, universe): (&[&str], Level),
        params: &Named,
        sorts: &[Named],
        cons: &[ConOf],
    ) -> Vec<u8> {
        self.part(2, Some(id), |w, out| {
            texts(out, levels);
            w.open = w.open.max(Self::put_level(m, (out, false), universe));
            w.tele(m, out, params);
            put(out, sorts.len() as u128);
            sorts.iter().for_each(|indices| w.tele(m, out, indices));
            put(out, cons.len() as u128);
            for con in cons {
                put(out, con.fields.len() as u128);
                for field in &con.fields {
                    match field {
                        &FieldOf::Ext(x, ty) => {
                            out.push(0);
                            put_text(out, m.text_of(x).as_bytes());
                            w.root(m, out, ty);
                        }
                        FieldOf::Rec(x, doms, sort, indices) => {
                            out.push(1);
                            put_text(out, m.text_of(*x).as_bytes());
                            w.tele(m, out, doms);
                            put(out, (*sort).into());
                            w.roots(m, out, indices);
                        }
                    }
                }
                put(out, con.sort.into());
                w.roots(m, out, &con.indices);
                put(out, con.dims.len() as u128);
                (con.dims.iter()).for_each(|&i| put_text(out, m.text_of(i).as_bytes()));
                w.roots(m, out, con.boundary.as_flattened());
            }
        })
    }

    /// Part 3.
    pub fn record(
        &mut self,
        m: &mut Machine,
        id: u32,
        (levels, universe): (&[&str], Level),
        params: &Named,
        fields: &Named,
    ) -> Vec<u8> {
        self.part(3, Some(id), |w, out| {
            texts(out, levels);
            w.open = w.open.max(Self::put_level(m, (out, false), universe));
            w.tele(m, out, params);
            w.tele(m, out, fields);
        })
    }

    /// Part 4.
    pub fn gift(&mut self, m: &mut Machine, id: u32, body: Tm) -> Vec<u8> {
        self.part(4, Some(id), |w, out| w.root(m, out, body))
    }

    /// Part 5. `kind` 0: type, term; 1: two types; 2: two terms and their type. `first`: ids on the wire.
    pub fn judge(
        &mut self,
        m: &mut Machine,
        first: &[u32],
        levels: &[&str],
        kind: u8,
        terms: &[Tm],
    ) -> Vec<u8> {
        self.part(5, None, |w, out| {
            put(out, first.len() as u128);
            first.iter().for_each(|&id| put(out, id.into()));
            texts(out, levels);
            out.push(kind);
            terms.iter().for_each(|&t| w.root(m, out, t));
