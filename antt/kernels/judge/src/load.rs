// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the bytes of a frame's part to terms and declarations: one pass reads the nodes and holds them to the grammar of
//! raw terms, one builds them.

use crate::close::Bits;
use crate::globals::*;
use crate::hash::{Map, Set};
use crate::level::MAX_WRITTEN;
use crate::limit::Grown;
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::raw::words_as;
use crate::reads::MARKS;
use crate::term::tag::*;
use crate::term::*;
use std::collections::hash_map::Entry;
use std::mem::take;
use std::sync::OnceLock;

pub struct Reader<'a>(pub &'a [u8]);

/// The bytes are no frame.
pub const CUT: No = No("");

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        let (it, rest) = self.0.split_at_checked(n).ok_or(CUT)?;
        self.0 = rest;
        Ok(it)
    }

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
            _ => self.long(),
        }
    }

    #[inline(never)]
    fn long(&mut self) -> Res<u64> {
        let mut v = 0;
        for shift in (0..64).step_by(7) {
            let b = self.u8()?;
            v |= u64::from(b & 127) << shift;
            if b < 128 {
                return want(shift < 63 || b < 2, CUT.0).map(|()| v);
            }
        }
        Err(CUT)
    }

    #[inline(always)]
    pub fn u32(&mut self) -> Res<u32> {
        u32::try_from(self.uint()?).map_err(|_| CUT)
    }

    /// A number below `n`.
    #[inline(always)]
    pub fn below(&mut self, n: usize) -> Res<u32> {
        let k = self.u32()?;
        want((k as usize) < n, CUT.0).map(|()| k)
    }

    /// A child of node `i`.
    #[inline(always)]
    fn back(&mut self, i: u32) -> Res<u32> {
        i.checked_sub(self.u32()?).filter(|&k| k < i).ok_or(CUT)
    }

    pub fn bytes(&mut self) -> Res<&'a [u8]> {
        let n = usize::try_from(self.uint()?).map_err(|_| CUT)?;
        self.take(n)
    }

    pub fn text(&mut self) -> Res<&'a str> {
        str::from_utf8(self.bytes()?).map_err(|_| CUT)
    }

    /// How many names there are.
    pub fn texts(&mut self) -> Res<u32> {
        Ok(self.list(|r| r.text().map(drop))?.len() as u32)
    }

    fn rank(&mut self) -> Res<u128> {
        let mut v = 0;
        for shift in (0..128).step_by(7) {
            let b = self.u8()?;
            v |= u128::from(b & 127) << shift;
            if b < 128 {
                return want(shift < 126 || b < 4, CUT.0).map(|()| v);
            }
        }
        Err(CUT)
    }

    pub fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let n = self.uint()?;
        // (each takes a byte; lengths are kept, and up to three added, in 32 bits)
        if n.min(self.0.len() as u64) >> 30 != 0 {
            limit(Limit::Rows)
        }
        (0..n).map(|_| one(self)).collect()
    }
}

// The places at which text may stand (raw-terms.md, section 2).
pub const T: u8 = 1;
pub const K: u8 = 2;
const D: u8 = 4;
const N: u8 = 8;
const R: u8 = 16;
const PHI: u8 = 32;
const S: u8 = 64;
const TERM: u8 = T | K | D | N;

/// The tag of a node that is a definition's declared type, past its first k binders.
const STATED: u8 = 53;
/// Set on such a node's number in `named`: the item is a definition that the type names, which the frame does not read.
const LISTED: u32 = 1 << 31;

/// A node of the frame. Its children (of a reference: its operands) lie in `Buffers::kids` from `at` on; those of an application are `at` and `len`.
#[derive(Clone, Copy, Default)]
struct Raw {
    tag: u8,
    /// the places at which it may stand
    places: u8,
    /// if it may stand nowhere for another reason than its class, that among `WHY`
    why: u8,
    /// the operand that is no child; of an application, how many arguments its node has; of a reference, its flags
    n: u32,
    at: u32,
    len: u32,
    tm: u32,
    /// how many arguments a node with this head may have
    room: u32,
    /// 0, or 1 if it names a sort of its own declaration, or 2 + the last own constructor that it names
    own: u32,
}

const WHY: [&str; 10] = [
    "IllSorted",
    "InvalidLiteral",
    "ConstructorArity",
    "ExpectedCofibration",
    "LevelTooLarge",
    "LevelScope",
    "LevelArity",
    "UnknownData",
    "UnboundVariable",
    "InvalidSignature",
];
const LITERAL: u8 = 1;
const ARITY: u8 = 2;
const SYMBOL: u8 = 3;
const LARGE: u8 = 4;
const SCOPE: u8 = 5;
const LEVELS: u8 = 6;
const UNKNOWN: u8 = 7;
const UNBOUND: u8 = 8;
const SIGNATURE: u8 = 9;

/// The node of a reference or universe, with the item that it names and the level parameters that it needs in scope.
#[derive(Clone, Copy, Default)]
struct Seen {
    /// tag, id and place on the wire; how many levels or fields, and the levels
    key: [u64; 2],
    node: Raw,
    item: u32,
    scope: u32,
}

impl Told {
    pub fn len(&self) -> [usize; 2] {
        [self.names.len(), self.levels.len()]
    }
}

const SEEN: usize = 1 << 12;

/// What a door has been told. None: a level that is too large to write.
#[derive(Default)]
pub struct Told {
    names: Vec<Name>,
    levels: Vec<Option<Level>>,
    /// how many of each stand before the place that is being read
    met: [usize; 2],
}

/// The declaration that is being read, as its own boundaries may name it.
#[derive(Default)]
struct Own<'a> {
    outer: u32,
    id: u32,
    levels: u32,
    sorts: u32,
    /// the number of fields, and whether there are dimensions
    cons: &'a [(u32, bool)],
    first: u32,
}

#[derive(Clone, Copy, PartialEq)]
enum Class {
    Term,
    Dim,
    Cof,
    Proof,
}

/// The classes of the variables in scope, and what has been walked under them.
#[derive(Default)]
struct Scope {
    /// class, the id of the list up to here, and how many term variables stand after the last one of another class
    bound: Vec<(Class, u32, u32)>,
    /// which of the last 64 variables are dimensions, and which cofibrations; a proof counts as both
    window: [u64; 2],
    lists: Map<(u32, u8), u32>,
    /// the classes under which each term was walked first, and those under which it was walked again
    first: Map<Tm, [u64; 2]>,
    again: Set<(Tm, [u64; 2])>,
    /// how many rows `lists` and `again` may each have
    room: usize,
}

/// A table with so many rows may get one more.
fn one_more<E>(rows: usize, room: usize, reserved: Result<(), E>) {
    if rows >= room {
        limit(Limit::Bytes)
    }
    reserved.unwrap_or_else(|_| limit(Limit::Memory))
}

impl Scope {
    fn clear(&mut self) {
        self.bound.clear();
        self.lists.clear();
        self.first.clear();
        self.again.clear();
    }

    fn push(&mut self, class: Class) {
        let (_, list, terms) = self
            .bound
            .last()
            .copied()
            .unwrap_or((Class::Term, 0, u32::MAX / 2));
        one_more(self.lists.len(), self.room, self.lists.try_reserve(1));
        let fresh = self.lists.len() as u32 + 1;
        let list = *self.lists.entry((list, class as u8)).or_insert(fresh);
        let terms = if class == Class::Term { terms + 1 } else { 0 };
        self.bound.push((class, list, terms));
        let [dims, cofs] = self.window.map(|w| w << 1);
        self.window = [
            dims | u64::from(matches!(class, Class::Dim | Class::Proof)),
            cofs | u64::from(matches!(class, Class::Cof | Class::Proof)),
        ];
    }

    fn under(
        &mut self,
        g: &Globals,
        meter: &mut Meter,
        class: Class,
        n: u32,
        t: Tm,
        place: u8,
    ) -> Res {
        let (len, window) = (self.bound.len(), self.window);
        (0..n).for_each(|_| self.push(class));
        let walked = self.walk(g, meter, t, place);
        self.bound.truncate(len);
        self.window = window;
        walked
    }

    /// First walks are linear in the term, so only the others are charged. None: it has been walked under these classes.
    fn price(&mut self, t: Tm, key: [u64; 2]) -> Option<u64> {
        match self.first.entry(t) {
            Entry::Vacant(it) => return Some((it.insert(key), 0).1),
            Entry::Occupied(it) if *it.get() == key => return None,
            Entry::Occupied(_) => {}
        }
        one_more(self.again.len(), self.room, self.again.try_reserve(1));
        self.again.insert((t, key)).then_some(1)
    }

    /// Each variable has the class that its place asks for. All else was asked when the term was built.
    fn walk(&mut self, g: &Globals, meter: &mut Meter, t: Tm, place: u8) -> Res {
        let (node, loose) = (g.terms.node(t), g.terms.loose(t));
        if let Node::Var(ix) = node {
            let ok = match self.bound[self.bound.len() - 1 - ix as usize].0 {
                Class::Term => place & TERM != 0,
                Class::Dim => place & (R | N) != 0,
                Class::Cof => place & (PHI | N) != 0,
                Class::Proof => false,
            };
            return want(ok, "IllSorted");
        }
        let (_, list, terms) = self.bound.last().copied().unwrap_or((Class::Term, 0, 0));
        let is_term = |&ix: &u32| self.bound[self.bound.len() - 1 - ix as usize].0 == Class::Term;
        let key = match loose {
            ..64 => self.window.map(|w| w & g.terms.mask(t)),
            _ if loose <= terms => [0; 2],
            _ if g.terms.far(t).is_some_and(|far| far.iter().all(is_term)) => {
                self.window.map(|w| w & g.terms.mask(t) & !DEEP)
            }
            _ => [list.into(), u64::MAX],
        };
        if key == [0; 2] && g.terms.flags(t) & DIM == 0 && !cfg!(antt_plain_way) {
            return Ok(());
        }
        // (as the line of a `tcoe`, an application takes no dimension; this bit is free in every key)
        let line = if place == S { DEEP } else { 0 };
        let Some(price) = self.price(t, [key[0] | line, key[1]]) else {
            return Ok(());
        };
        meter.probe();
        meter.tick_steps(price);
        let class = match node {
            Node::Pi(a, _) => match g.terms.node(a) {
                Node::Interval => Class::Dim,
                Node::CofSort => Class::Cof,
                Node::PrfSort(_) => Class::Proof,
                _ => Class::Term,
            },
            Node::Lam(Binder::Cof, _) => Class::Cof,
            Node::Lam(Binder::Proof(_), _) => Class::Proof,
            Node::Lam(Binder::Term, _) | Node::Let(..) | Node::RecTy(..) => Class::Term,
            _ => Class::Dim,
        };
        if let Node::RecTy(_, fields) = node {
            let (len, window) = (self.bound.len(), self.window);
            meter.tick_steps(price * fields.len() as u64);
            for &c in fields {
                self.walk(g, meter, c, T)?;
                self.push(class);
            }
            self.bound.truncate(len);
            self.window = window;
            return Ok(());
        }
        if let Node::Ext(n, family, faces) = node {
            let (len, window) = (self.bound.len(), self.window);
            meter.tick_steps(u64::from(n) + price * faces.len() as u64);
            (0..n).for_each(|_| self.push(class));
            self.walk(g, meter, family, T)?;
            for &[face, part] in faces {
                self.walk(g, meter, face, PHI)?;
                self.walk(g, meter, part, T)?;
            }
            self.bound.truncate(len);
            self.window = window;
            return Ok(());
        }
        for (k, (c, n)) in g.terms.kids(t).enumerate() {
            meter.tick_steps(price);
            let place = match node {
                Node::App(..) if place == S => [S, T][k.min(1)],
                Node::App(..) if k > 0 => N,
                Node::Eq(..) => R,
                Node::And(..) | Node::Or(..) | Node::PrfSort(_) => PHI,
                Node::Lam(Binder::Proof(_), _) if k == 0 => PHI,
                Node::Sub(..) if k == 1 => PHI,
                Node::Sys(_) if k % 2 == 0 => PHI,
                Node::ExtApp(..) if k > 0 => R,
                Node::V(_) | Node::VIn(_) | Node::VProj(_) if k == 0 => R,
                Node::TCoe(..) if k == 2 => S,
                Node::Coe(_) | Node::FCoe(_) | Node::TCoe(..) if k < 2 => R,
                Node::HCom(..) | Node::Cap(..) | Node::Box(..) if k < 2 => R,
                Node::HCom(..) | Node::Cap(..) if k >= 4 && k % 2 == 0 => PHI,
                Node::Box(..) if k >= 4 && k % 3 == 1 => PHI,
                _ => T,
            };
            self.under(g, meter, class, n, c, place)?;
        }
        Ok(())
    }
}

/// What is kept from part to part.
#[derive(Default)]
pub struct Buffers {
    pub pen: Pen,
    nodes: Grown<Raw>,
    kids: Grown<u32>,
    /// a bit for each node that is more than the head of an application or the inside of an extension type
    todo: Grown<u64>,
    order: Grown<u32>,
    ops: Grown<u32>,
    spine: Grown<u32>,
    seen: Vec<Seen>,
    /// lists of levels, by their hashes
    lists: Vec<u32>,
    vars: Vec<Raw>,
    /// the references whose nodes are to be built, each with its node
    new: Grown<(u32, Seen)>,
    /// each node that names an item, with the item
    named: Grown<(u32, u32)>,
    scope: Scope,
}

impl Buffers {
    /// What a large part needed is given back.
    pub fn shrink(&mut self) {
        if self.nodes.capacity().max(self.scope.again.capacity()) > 1 << 14 {
            *self = Buffers {
                pen: take(&mut self.pen),
                seen: take(&mut self.seen),
                lists: take(&mut self.lists),
                vars: take(&mut self.vars),
                ..Buffers::default()
            };
        }
    }
}

pub struct Loader<'a, 'b> {
    pub g: &'a Globals,
    pub buf: &'a mut Buffers,
    pub told: &'a mut Told,
    pub meter: &'a mut Meter,
    /// where the nodes begin, and how much the door had been told there
    start: (&'b [u8], [usize; 2]),
    /// how many level parameters the nodes need in scope
    need: u32,
    flags: u8,
    /// a variable may be of another class than terms, or be asked to
    cube: bool,
    /// a node is the type of a definition that lists the definitions which it names
    whole: bool,
    /// it is to hold the body of a seal
    pub holds: bool,
    /// of a seal: its face and its term
    pub opening: Option<[u32; 2]>,
    /// whether the variables in the terms of the faces have their classes: to be asked after the declaration's shape
    pub faces: Res,
}

type RawTele = Vec<u32>;

enum RawField {
    Ext(u32),
    Rec(RawTele, u32, Vec<u32>),
}

struct RawCon {
    fields: Vec<RawField>,
    sort: u32,
    indices: Vec<u32>,
    dims: u32,
    boundary: Vec<u32>,
}

/// Node `k` is to be built, if it is `wanted` and has not been.
#[inline(always)]
fn want_node(todo: &mut [u64], k: u32, raw: &Raw, wanted: bool) {
    todo[k as usize / 64] |= u64::from(wanted & (raw.tm == 0)) << (k % 64);
}

impl<'a, 'b> Loader<'a, 'b> {
    pub fn new(
        g: &'a Globals,
        buf: &'a mut Buffers,
        told: &'a mut Told,
        meter: &'a mut Meter,
        bytes: u64,
    ) -> Self {
        buf.scope.clear();
        // (128 bytes a row, while the tables grow; the ids of lists have 32 bits)
        buf.scope.room = (bytes / 128).clamp(1 << 16, 1 << 31) as usize;
        told.met = told.len();
        Loader {
            g,
            buf,
            told,
            meter,
            start: (&[], [0; 2]),
            need: 0,
            flags: 0,
            cube: false,
            whole: false,
            holds: false,
            opening: None,
            faces: Ok(()),
        }
    }

    #[inline(always)]
    fn name_at(told: &mut Told, b: &mut Builder, r: &mut Reader) -> Res<Name> {
        let at = r.u32()? as usize;
        if at == told.met[0] {
            let name = b.name(r.text()?.as_bytes());
            told.names.extend((at == told.names.len()).then_some(name));
            told.met[0] += 1;
        }
        told.names[..told.met[0]].get(at).copied().ok_or(CUT)
    }

    fn level(b: &mut Builder, r: &mut Reader) -> Res<Option<Level>> {
        let (n, pairs) = (r.uint()?, r.list(|r| Ok((r.u32()?, r.uint()?)))?);
        want(pairs.iter().all(|x| x.1 <= 1 << 62) && n <= 1 << 62, CUT.0)?;
        let small = n <= MAX_WRITTEN && pairs.iter().all(|x| x.1 <= MAX_WRITTEN && x.0 < u32::MAX);
        Ok(small.then(|| b.level(n, pairs)))
    }

    #[inline(always)]
    fn level_at(told: &mut Told, b: &mut Builder, r: &mut Reader) -> Res<Option<Level>> {
        let at = r.u32()? as usize;
        if at == told.met[1] {
            let level = Self::level(b, r)?;
            told.levels
                .extend((at == told.levels.len()).then_some(level));
            told.met[1] += 1;
        }
        told.levels[..told.met[1]].get(at).copied().ok_or(CUT)
    }

    /// The node of a reference or universe, whose operands take the place of its levels at the end of `kids`; of a
    /// constructor at `count` fields, the node as far as the name tells.
    fn reference(
        &self,
        mut it: Raw,
        [outer, k, count, l]: [u32; 4],
        kids: &mut Grown<u32>,
        own: Option<&Own>,
    ) -> Res<Seen> {
        let (g, tag) = (self.g, it.tag);
        let table = match tag {
            DEF | COFSYM => 0,
            RECORDTY => 2,
            _ => 1,
        };
        let id = match own {
            _ if tag == TYPE => 0,
            Some(own) => own.id,
            None => g.standing(table, outer).ok_or(CUT)?.0,
        };
        let large = l == u32::MAX;
        let levels = kids.drain(it.at as usize..).filter(|_| !large);
        let needs = levels.map(|l| g.terms.level_scope(Level(l))).max();
        fn ops<const N: usize>(takes: u32, all: [u32; N]) -> Result<(u32, [u32; 5], usize), u8> {
            Ok((takes, std::array::from_fn(|k| all[k % N]), N))
        }
        let con = |shape: Option<(u32, bool)>, first: u32, takes: u32| match (tag, shape) {
            (_, None) => Err(UNKNOWN),
            (CON, Some(shape)) if shape == (count, false) => ops(count, [first + k]),
            (PATHCON, Some((_, true))) => ops(takes, [first + k, l]),
            _ => Err(ARITY),
        };
        let found = match (
            tag,
            own,
            (own.is_none() && tag != TYPE).then(|| &g.item(id).decl),
        ) {
            (TYPE, ..) => ops(1, [l]),
            (DEF, _, Some(Decl::Def(d))) => ops(d.levels, [id, l]),
            (COFSYM, _, Some(Decl::Symbol(_))) => ops(0, [id]),
            (RECORDTY, _, Some(Decl::Record(d))) => ops(d.levels, [id, l]),
            (DATATY | ELIM, _, Some(Decl::Data(d))) if k as usize >= d.sorts.len() => Err(UNKNOWN),
            (DATATY, _, Some(Decl::Data(d))) => ops(d.levels, [id, k, l]),
            (ELIM, _, Some(Decl::Data(d))) => {
                it.room = (d.params.len() + d.sorts.len() + d.cons.len()) as u32;
                let indices = d.sorts[k as usize].indices.len() as u32;
                ops(d.levels + 1, [id, k, l, it.room, indices])
            }
            (_, _, Some(Decl::Data(d))) => con(
                d.cons
                    .get(k as usize)
                    .map(|c| (c.fields.len() as u32, c.dims > 0)),
                d.first_con.0,
                d.levels,
            ),
            (DATATY, Some(o), _) if k < o.sorts => ops(o.levels, [id, k, l]),
            (CON | PATHCON, Some(o), _) => con(o.cons.get(k as usize).copied(), o.first, o.levels),
            (_, Some(_), _) => Err(SIGNATURE),
            _ => Err(SYMBOL),
        };
        it.own = match tag {
            _ if own.is_none() => 0,
            CON | PATHCON => k.saturating_add(2),
            _ => 1,
        };
        let mut scope = 0;
        match found {
            Err(why) => it.why = why,
            Ok((takes, ..)) if takes != count => it.why = LEVELS,
            Ok(_) if large => it.why = LARGE,
            Ok((_, ops, _)) if tag == CON => (it.n, it.places) = (ops[0], TERM),
            Ok((_, ops, len)) => {
                scope = needs.unwrap_or(0);
                let sym = match own {
                    _ if tag == TYPE => 0,
                    Some(_) => self.flags,
                    None => g.sym(id),
                };
                (it.n, it.len) = ((sym | if scope > 0 { LEVEL } else { 0 }).into(), len as u32);
                it.places = if tag == COFSYM { PHI | N } else { TERM };
                kids.extend(&ops[..len]);
            }
        }
        Ok(Seen {
            key: [0; 2],
            node: it,
            item: id,
            scope,
        })
    }

    /// Reads a part's nodes, finds where each may stand, and builds some that have no children. `own`: the id of the
    /// data declaration that follows.
    pub fn nodes(&mut self, r: &mut Reader<'b>, own: Option<u32>) -> Res {
        self.start = (r.0, self.told.met);
        let own = own.map(|outer| Own {
            outer,
            ..Own::default()
        });
        self.pass(r, u32::MAX, own.as_ref())
    }

    fn pass(&mut self, r: &mut Reader<'b>, arity: u32, own: Option<&Own>) -> Res {
        let mut buf = std::mem::take(self.buf);
        let read = self.read(r, &mut buf, arity, own);
        *self.buf = buf;
        read
    }

    pub fn root_number(&self, r: &mut Reader) -> Res<u32> {
        r.below(self.buf.nodes.len())
    }

    /// Builds the roots under so many level parameters. The nodes are read again if that, or `own`, tells more of them.
    fn build_under(&mut self, roots: &[u32], arity: u32, own: Option<&Own>) -> Res {
        if self.need > arity || own.is_some() {
            self.told.met = self.start.1;
            self.pass(&mut Reader(self.start.0), arity, own)?;
        }
        self.build(roots);
        Ok(())
    }

    /// Closed terms, each at its place. Each has a walk of its own, under the whole limit.
    pub fn closed<const N: usize>(&mut self, roots: [(u32, u8); N], arity: u32) -> Res<[Tm; N]> {
        self.build_under(&roots.map(|x| x.0), arity, None)?;
        let (mut all, mut last) = ([Tm(0); N], roots[0].0);
        for (t, (k, place)) in all.iter_mut().zip(roots) {
            if std::mem::replace(&mut last, k) != k {
                self.buf.scope.clear();
            }
            self.meter.reset();
            *t = self.root(k, place, 0, 0)?;
        }
        Ok(all)
    }

    /// The items that the nodes under these name; with none given, all nodes.
    pub fn mentions(&mut self, under: &[u32]) -> Box<[u32]> {
        self.named(under, [true, false])
    }

    /// What an item keeps of those, and of the `rest`. A small definition is walked when its definitions are asked for.
    pub fn kept(&mut self, under: &[u32], rest: bool) -> Mentions {
        let whole = under.is_empty() || self.buf.nodes.len() > 512 || self.whole;
        let rest = if rest {
            self.named(&[], [whole; 2])
        } else {
            Box::default()
        };
        Mentions::new(&self.named(under, [whole; 2]), &rest, whole)
    }

    fn named(&mut self, under: &[u32], [defs, listed]: [bool; 2]) -> Box<[u32]> {
        let Buffers {
            nodes,
            kids,
            named,
            todo,
            ..
        } = &mut *self.buf;
        let bit = |k: u32| (k as usize / 64, 1u64 << (k % 64));
        if let Some(&root) = under.iter().max() {
            todo.fill(0);
            under.iter().for_each(|&k| todo[bit(k).0] |= bit(k).1);
            for i in (0..=root).rev() {
                let (it, pair) = (
                    &nodes[i as usize],
                    [nodes[i as usize].at, nodes[i as usize].len],
                );
                let below = match it.tag {
                    _ if todo[bit(i).0] & bit(i).1 == 0 => &[],
                    APP => &pair[..],
                    VAR | TYPE | DEF | DATATY | ELIM | PATHCON | RECORDTY | COFSYM | LIT => &[],
                    _ => &kids[it.at as usize..][..it.len as usize],
                };
                below.iter().for_each(|&k| todo[bit(k).0] |= bit(k).1);
            }
        }
        let reached = |x: &&(u32, u32)| {
            let at = x.0 % LISTED;
            (defs || nodes[at as usize].tag != DEF)
                && (listed || at == x.0)
                && (under.is_empty() || todo[bit(at).0] & bit(at).1 != 0)
        };
        let mut all = Vec::from_iter(named.iter().filter(reached).map(|x| x.1));
        all.sort_unstable();
        all.dedup();
        all.into()
    }

    fn read(
        &mut self,
        r: &mut Reader<'b>,
        buf: &mut Buffers,
        arity: u32,
        own: Option<&Own>,
    ) -> Res {
        let Buffers {
            nodes,
            kids,
            todo,
            pen,
            seen,
            lists,
            vars,
            new,
            named,
            ..
        } = buf;
        let (g, size) = (self.g, r.0.len());
        seen.resize(SEEN, Seen::default());
        lists.resize(SEEN, 0);
        vars.resize(64, Raw::default());
        named.clear();
        let term = |ok: bool| if ok { TERM } else { 0 };
        let either = |t: bool, k: bool| term(t) | if k { K | D } else { 0 };
        let (b, count) = (&mut g.terms.build(pen), r.below(r.0.len())?);
        if count >= LISTED {
            limit(Limit::Rows)
        }
        b.hold();
        nodes.resize(count as usize, Raw::default());
        kids.clear();
        new.clear();
        todo.clear();
        todo.resize(count as usize / 64 + 1, 0);
        for i in 0..count {
            let (nodes, [it, ..]) = nodes.split_at_mut(i as usize) else {
                unreachable!()
            };
            let tag = r.u8()?;
            *it = Raw {
                tag,
                at: kids.len() as u32,
                room: MAX_ARGS as u32,
                ..Raw::default()
            };
            let leaf = |it: Raw, places: u8, t: Result<Tm, u8>| match t {
                Ok(t) => Raw {
                    places,
                    tm: t.0,
                    ..it
                },
                Err(why) => Raw { why, ..it },
            };
            let mut kid = |r: &mut Reader| {
                let k = r.back(i)?;
                want_node(todo, k, &nodes[k as usize], true);
                kids.push(k);
                Ok(())
            };
            let count = match tag {
                APP => {
                    (it.at, it.len) = (r.back(i)?, r.back(i)?);
