// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the bytes of a part to terms, on trust: one pass reads the nodes, and one builds them when what they name is there.

use super::*;
use crate::hash::Set;
use crate::level::MOST_PARAMETERS;
use crate::limit::{Limit, No, Res, limit, narrow, want};
use crate::machine::Machine;
use crate::raw::words_as;
use crate::reads::{ELIMINATED, LITERAL};
use crate::term::tag::*;
use crate::term::*;

pub struct Reader<'a>(pub &'a [u8]);

/// The bytes are no part.
pub const CUT: No = No("");

impl<'a> Reader<'a> {
    #[inline(always)]
    pub fn u8(&mut self) -> Res<u8> {
        let (&it, rest) = self.0.split_first().ok_or(CUT)?;
        self.0 = rest;
        Ok(it)
    }

    #[inline(always)]
    pub fn uint(&mut self) -> Res<u64> {
        match *self.0 {
            // one byte or two, told apart without a branch
            [a, b, ..] if a & b < 128 => {
                let more = a >> 7;
                self.0 = &self.0[1 + usize::from(more)..];
                Ok(u64::from(a & 127) | u64::from(b * more) << 7)
            }
            _ => u64::try_from(self.wide()?).map_err(|_| CUT),
        }
    }

    #[inline(never)]
    pub fn wide(&mut self) -> Res<u128> {
        let mut v = 0;
        for shift in (0..128).step_by(7) {
            let b = self.u8()?;
            v |= u128::from(b & 127) << shift;
            if b < 128 {
                return Ok(v);
            }
        }
        Err(CUT)
    }

    #[inline(always)]
    pub fn u32(&mut self) -> Res<u32> {
        u32::try_from(self.uint()?).map_err(|_| CUT)
    }

    /// A child of node `i`.
    #[inline(always)]
    fn back(&mut self, i: u32) -> Res<u32> {
        i.checked_sub(self.u32()?).filter(|&k| k < i).ok_or(CUT)
    }

    pub fn bytes(&mut self) -> Res<&'a [u8]> {
        let n = usize::try_from(self.uint()?).map_err(|_| CUT)?;
        let it;
        (it, self.0) = self.0.split_at_checked(n).ok_or(CUT)?;
        Ok(it)
    }

    /// How many level parameters an item has.
    pub fn parameters(&mut self) -> Res<u32> {
        let all = self.list(|r| r.bytes().map(drop))?.len();
        if all > MOST_PARAMETERS as usize {
            limit(Limit::Ids)
        }
        Ok(all as u32)
    }

    pub fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        (0..self.uint()?).map(|_| one(self)).collect()
    }

    pub fn level(&mut self, b: &mut Builder) -> Res<Level> {
        let (n, pairs) = (self.uint()?, self.list(|r| Ok((r.u32()?, r.uint()?)))?);
        Ok(b.level(n, pairs))
    }
}

/// A node of the part, whose children are `Nodes::kids` from `at` on; those of an application are `at` and `len`.
#[derive(Clone, Copy, Default)]
struct Raw {
    tag: u8,
    /// of a reference the item, on the wire and then here; of an application, how many arguments its node has
    id: u32,
    /// a sort or constructor; of an application, how many arguments a node with its head may have
    k: u32,
    /// a name, labels or levels
    n: u32,
    at: u32,
    len: u32,
    tm: Tm,
}

/// Tag 51 is a blank.
const WRITTEN_BLANK: u8 = NAT;
const LEFT_OUT: u8 = u8::MAX;

#[derive(Default)]
pub struct Nodes {
    all: Vec<Raw>,
    kids: Vec<u32>,
    names: Vec<Name>,
    levels: Vec<Level>,
    /// the nodes that name items, and literals
    named: Vec<u32>,
    ops: Vec<u32>,
    spine: Vec<u32>,
    /// of the literals
    bytes: Vec<u8>,
    /// further terms that a node was found to be
    met: Set<(u32, Tm)>,
}

impl Nodes {
    pub fn holds_much(&self) -> bool {
        self.all.capacity() > 1 << 14 || self.bytes.capacity() > 1 << 16
    }

    pub fn read(&mut self, b: &mut Builder, r: &mut Reader) -> Res {
        let Nodes {
            all,
            kids,
            names,
            levels,
            named,
            ops,
            bytes,
            met,
            ..
        } = self;
        all.clear();
        bytes.clear();
        kids.clear();
        named.clear();
        names.clear();
        levels.clear();
        met.clear();
        let blank = b.name(b"_");
        for i in 0..r.u32()? {
            let mut name = |b: &mut Builder, r: &mut Reader| {
                let at = r.u32()? as usize;
                if at == names.len() {
                    names.push(b.name(r.bytes()?));
                }
                names.get(at).copied().ok_or(CUT)
            };
            let mut level = |b: &mut Builder, r: &mut Reader| {
                let at = r.u32()? as usize;
                if at == levels.len() {
                    levels.push(r.level(b)?);
                }
                levels.get(at).copied().ok_or(CUT)
            };
            let (tag, at) = (r.u8()?, kids.len() as u32);
            let mut it = Raw {
                tag,
                at,
                ..Raw::default()
            };
            let count = match tag {
                APP => {
                    (it.at, it.len) = (r.back(i)?, r.back(i)?);
                    all.push(it);
                    continue;
                }
                VAR => {
                    it.tm = b.var(r.u32()?);
                    0
                }
                TYPE => {
                    let l = level(b, r)?;
                    it.tm = b.mk(Node::Type(l));
                    0
                }
                LIT => {
                    let (of, payload) = (extension(r.bytes()?).ok_or(CUT)?, r.bytes()?);
                    (it.id, it.k, it.n) = (of as u32, narrow(bytes.len()), narrow(payload.len()));
                    bytes.extend(payload);
                    named.push(i);
                    0
                }
                DEF | RECORDTY | DATATY | ELIM | PATHCON | CON | COFSYM => {
                    it.id = r.u32()?;
                    named.push(i);
                    if !matches!(tag, DEF | RECORDTY | COFSYM) {
                        it.k = r.u32()?;
                    }
                    match tag {
                        COFSYM => 0,
                        CON => r.u32()?,
                        _ => {
                            ops.clear();
                            for _ in 0..r.u32()? {
                                ops.push(level(b, r)?.0);
                            }
                            it.n = b.levels(words_as(ops)).0;
                            0
                        }
                    }
                }
                RECTY | REC => {
                    ops.clear();
                    for _ in 0..r.u32()? {
                        ops.push(name(b, r)?.0);
                        kids.push(r.back(i)?);
                    }
                    it.n = b.labels(words_as(ops)).0;
                    0
                }
                PROJ => {
                    kids.push(r.back(i)?);
                    it.n = name(b, r)?.0;
                    0
                }
                LET | PI | LAM | BIND | ILAM | CLAM | EXT | EXTLAM => {
                    it.n = Some(name(b, r)?).filter(|&x| x != blank).map_or(0, |x| x.0);
                    1 + u32::from(tag == PI) + 2 * u32::from(tag == LET)
                }
                WRITTEN_BLANK => {
                    (it.id, it.k, it.n) = (r.u32()?, r.u32()?, r.u32()?);
                    r.u32()?
                }
                ITYPE | I0 | I1 | COFTYPE | COFTOP | COFBOT | PRF => 0,
                PRFTYPE | INS | OUTS => 1,
                THE | COFEQ | COFAND | COFOR | LAMP | EXTBODY => 2,
                SUBTY => 3,
                COE | FCOE | VTY => 4,
                EXTAPP | SYS | TCOE | SPEC | HCOM | VIN | VPROJ | BOX | CAP => r.u32()?,
                _ => return Err(CUT),
            };
            for _ in 0..count {
                kids.push(r.back(i)?);
            }
            it.len = kids.len() as u32 - at;
            all.push(it);
        }
        Ok(())
    }

    /// Each reference gets the item that `item` gives for its tag and its id on the wire.
    pub fn name(&mut self, mut item: impl FnMut(u8, u32) -> u32) {
        for &k in &self.named {
            let it = &mut self.all[k as usize];
            if it.tag != LIT {
                it.id = item(it.tag, it.id);
            }
        }
    }

    pub fn has_literals(&self) -> bool {
        (self.named.iter()).any(|&k| self.all[k as usize].tag == LIT)
    }

    /// The tags and items of the references.
    pub fn references(&self) -> impl Iterator<Item = (u8, u32)> {
        let all = self.named.iter().map(|&k| self.all[k as usize]);
        all.filter(|it| it.tag != LIT).map(|it| (it.tag, it.id))
    }

    /// `own`: the declaration that is being read, with its first constructor.
    pub fn build(&mut self, g: &Globals, b: &mut Builder, own: Option<(u32, ConId)>) {
        for i in 0..self.all.len() {
            let it = self.all[i];
            let (id, ls) = (it.id, Levels(it.n));
            let here = own.filter(|own| own.0 == id);
            let con = || {
                ConId(
                    here.map_or_else(|| g.data(DataId(id)).first_con, |own| own.1)
                        .0
                        + it.k,
                )
            };
            self.all[i].tm = match it.tag {
                _ if it.tm != Tm(0) => continue,
                LEFT_OUT => continue,
                LIT => {
                    let of = [Extension::Nat, Extension::Char, Extension::String][id as usize];
                    literal(b, of, &self.bytes[it.k as usize..][..it.n as usize])
                        .expect("a literal has the bytes of its kind")
                }
                // (an application is made when it is no other's head, and an extension type when it is whole)
                APP => {
                    self.term(b, it.len);
                    let f = self.all[it.at as usize];
                    let (n, room) = match (f.tag, b.terms.node(f.tm)) {
                        (APP, _) if f.id < f.k => (f.id + 1, f.k),
                        (ELIM, Node::Elim(.., shared, _)) => (1, shared),
                        _ => (1, MAX_ARGS as u32),
