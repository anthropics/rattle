


































                                body.tag == SPEC && self.are(m, (body.at, body.len), &all, false)
                                let (head, args) = crate::data::spine(terms, c);
                                let all = [&[head], &args[..]].concat();
                                ops.push(level(b, r)?.0);
                            0
                            _ => self.are(m, (line.at, 1), &[c], false),
                            for _ in 0..r.u32()? {
                            it.n = b.levels(words_as(ops)).0;
                            ops.clear();
                            return false;
                            TCOE => {
                            }
                            }
                        && match it.tag {
                        && named(dimension(bound.next().expect("no end")), line.n)
                        (APP, _) if f.id < f.k => (f.id + 1, f.k),
                        (ELIM, Node::Elim(.., shared, _)) => (1, shared),
                        (head, it) = (it.at, self.all[it.at as usize]);
                        + it.k,
                        .0
                        .expect("a literal has the bytes of its kind")
                        _ => (1, MAX_ARGS as u32),
                        _ => b.former(tag, &names, kids),
                        _ => {
                        BIND => kids[0],
                        CLAM => b.lam(x, Binder::Cof, kids[0]),
                        COFSYM => 0,
                        CON => b.mk(Node::Con(con(), kids)),
                        CON => r.u32()?,
                        EXTLAM => b.former(tag, &[x], kids),
                        if it.tag != APP || !self.is(m, it.len, x, false) {
                        ILAM => b.lam(x, Binder::Dim, kids[0]),
                        it.k = r.u32()?;
                        kids.push(r.back(i)?);
                        LAM => b.lam(x, Binder::Term, kids[0]),
                        LAMP => b.lam(x, Binder::Proof(kids[0]), kids[1]),
                        LET => b.let_in(x, kids[0], kids[1], kids[2]),
                        let k = self.kids[at as usize];
                        let kid = self.all[k as usize];
                        names.extend((kid.tag == BIND).then_some(Name(kid.n)));
                        ops.push(name(b, r)?.0);
                        ops.push(self.term(b, k).0);
                        PI => b.pi(x, kids[0], kids[1]),
                        PROJ => b.mk(Node::Proj(kids[0], x)),
                        REC => b.mk(Node::Rec(Labels(it.n), kids)),
                        RECTY => b.mk(Node::RecTy(Labels(it.n), kids)),
                        return false;
                        return self.is(m, k, c, principal && j == 0);
                        self.term(b, it.at);
                        SPEC => b.app(kids[0], &kids[1..]),
                        WRITTEN_BLANK => b.blank(BlankId(id), it.k, it.n, kids),
                        }
                        }
                        }
                    && payload == Some(c.encode_utf8(&mut [0; 4]).as_bytes());
                    && self.are(m, (it.at, 1), &[family], false)
                    && self.are(m, (system.at, system.len), faces.as_flattened(), false);
                    (*arg, it) = (self.all[it.len as usize].tm.0, self.all[it.at as usize]);
                    (it.at, it.len) = (r.back(i)?, r.back(i)?);
                    (it.id, it.k, it.n) = (of as u32, narrow(bytes.len()), narrow(payload.len()));
                    (it.id, it.k, it.n) = (r.u32()?, r.u32()?, r.u32()?);
                    (self.all[i].id, self.all[i].k) = (n, room);
                    0
                    0
                    0
                    0
                    0
                    1 + u32::from(tag == PI) + 2 * u32::from(tag == LET)
                    all.push(it);
                    all.push(it.n);
                    bytes.extend(payload);
                    continue;
                    continue;
                    continue;
                    for &x in args.iter().rev() {
                    for _ in 0..r.u32()? {
                    for at in it.at..it.at + it.len {
                    here.map_or_else(|| g.data(DataId(id)).first_con, |own| own.1)
                    if !matches!(tag, DEF | RECORDTY | COFSYM) {
                    if it.tag != EXT || !named(dimension(k), it.n) {
                    if more == 0 {
                    if n == 1 {
                    it = kid(it, 0);
                    it = self.all[self.kids[it.at as usize] as usize];
                    it.id = r.u32()?;
                    it.n = b.labels(words_as(ops)).0;
                    it.n = name(b, r)?.0;
                    it.n = Some(name(b, r)?).filter(|&x| x != blank).map_or(0, |x| x.0);
                    it.tm = b.mk(Node::Type(l));
                    it.tm = b.var(r.u32()?);
                    kids.push(r.back(i)?);
                    let (kids, x): (&[Tm], _) = (words_as(&ops), Name(it.n));
                    let (mut ops, mut names) = (std::mem::take(&mut self.ops), Vec::new());
                    let (n, room) = match (f.tag, b.terms.node(f.tm)) {
                    let (of, payload) = (extension(r.bytes()?).ok_or(CUT)?, r.bytes()?);
                    let body = self.all[self.kids[line.at as usize] as usize];
                    let f = self.all[it.at as usize];
                    let k = self.kids[(it.at + j) as usize];
                    let l = level(b, r)?;
                    let line = self.all[k as usize];
                    let of = [Extension::Nat, Extension::Char, Extension::String][id as usize];
                    let t = match tag {
                    levels.push(r.level(b)?);
                    line.tag == BIND
                    literal(b, of, &self.bytes[it.k as usize..][..it.n as usize])
                    match tag {
                    named.push(i);
                    named.push(i);
                    names.push(b.name(r.bytes()?));
                    ops.clear();
                    ops.clear();
                    r.u32()?
                    self.ops = ops;
                    self.term(b, it.len);
                    self.term(b, self.kids[it.at as usize]);
                    t
                    t = f;
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                    };
                && Iterator::all(&mut all, |b| rest.next().unwrap_or(0) == b)
                && rest.all(|b| b == 0)
                )
                ..Raw::default()
                // (an application is made when it is no other's head, and an extension type when it is whole)
                _ => &self.kids[it.at as usize..][..it.len as usize],
                _ => return Err(CUT),
                _ if it.tm != Tm(0) => continue,
                _ if reached[bit(i).0] & bit(i).1 == 0 => &[],
                all.resize(it.id as usize, 0);
                APP => &[it.at, it.len][..],
                APP => {
                APP => {
                at,
                b.app(it.tm, words_as(&all))
                b.named(node, words_as(&all))
                COE | FCOE | VTY => 4,
                COFSYM => b.mk(Node::Sym(SymId(id))),
                ConId(
                DATATY => b.mk(Node::Data(DataId(id), it.k, ls)),
                DEF => g.reference(b, Node::Def(DefId(id), ls)),
                DEF | RECORDTY | DATATY | ELIM | PATHCON | CON | COFSYM => {
                ELIM => g.elim_node(b, DataId(id), it.k, ls),
                EXT => continue,
                EXTAPP | SYS | TCOE | SPEC | HCOM | VIN | VPROJ | BOX | CAP => r.u32()?,
                EXTBODY => {
                for arg in all.iter_mut().rev() {
                for k in 0..n as usize {
                if at == levels.len() {
                if at == names.len() {
                it.id = item(it.tag, it.id);
                ITYPE | I0 | I1 | COFTYPE | COFTOP | COFBOT | PRF => 0,
                kids.push(r.back(i)?);
                LEFT_OUT => continue,
                let (kids, mut bound) = (Vec::from_iter(terms.kids(t)), 0..);
                let at = r.u32()? as usize;
                let at = r.u32()? as usize;
                let each = |(j, &(c, more)): (u32, &(Tm, u32))| {
                let faces = b.terms.children(kid(it, 1).tm).as_chunks().0;
                let more = a >> 7;
                let mut head = 0;
                let node = Node::Ext(all.len() as u32, kid(it, 0).tm, faces);
                let principal = terms.eliminated(t).is_some();
                let system = self.all[self.kids[(it.at + it.len - 1) as usize] as usize];
                LET | PI | LAM | BIND | ILAM | CLAM | EXT | EXTLAM => {
                levels.get(at).copied().ok_or(CUT)
                LIT => {
                LIT => {
                names.get(at).copied().ok_or(CUT)
                Ok(u64::from(a & 127) | u64::from(b * more) << 7)
                PATHCON => b.mk(Node::PathCon(con(), ls)),
                PRFTYPE | INS | OUTS => 1,
                PROJ => {
                RECORDTY => g.reference(b, Node::Record(RecId(id), ls)),
                RECTY | REC => {
                return (it.tag, system.tag) == (EXTBODY, SYS)
                return bytes(Extension::Char)
                return bytes(Extension::String) && payload == Some(&terms.bytes(s)[..]);
                return kids.len() == it.len as usize && (0..).zip(&kids).all(each);
                return Ok(v);
                return self.is(m, head, t, true);
                return Some(b.mk(Node::Nat(digit(payload))));
                self.0 = &self.0[1 + usize::from(more)..];
                SUBTY => 3,
                tag => {
                tag,
                THE | COFEQ | COFAND | COFOR | LAMP | EXTBODY => 2,
                TYPE => {
                VAR => {
                while it.tag == EXT {
                while let Node::App(f, args) = terms.node(t) {
                WRITTEN_BLANK => {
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
            (k as usize / 64, 1u64 << (k % 64))
            (m.outer_id(id).1, k) == (it.id, it.k) && terms.levels(ls) == terms.levels(Levels(it.n))
            ..
            .filter(|&&k| reached[bit(k).0] & bit(k).1 != 0);
            .iter()
            .iter()
            .map(|it| it.count_ones())
            .named
            .reached(&[root])
            .sum::<u32>();
            // one byte or two, told apart without a branch
            [a, b, ..] if a & b < 128 => {
            [self.kids[at], self.kids[at + 1]]
            [ty; 2]
            _ => Tm(0),
            _ => u64::try_from(self.wide()?).map_err(|_| CUT),
            _ => {
            _ if terms.tag(t) != it.tag => return false,
            all,
            all.push(it);
            APP => {
            b.mk(Node::Big(&digits))
            b.mk(Node::Str(s))
            below.iter().for_each(|&k| reached[bit(k).0] |= bit(k).1);
            bytes(Extension::Nat)
            bytes,
            EXT => {
            for _ in 0..count {
            if b < 128 {
            if it.tag != LIT {
            if payload.len() <= 8 && digit(payload) < SMALL {
            it => Some(it.id),
            it.len = kids.len() as u32 - at;
            kids,
            let (id, ls) = (it.id, Levels(it.n));
            let (tag, at) = (r.u8()?, kids.len() as u32);
            let b = self.u8()?;
            let below = match it.tag {
            let con = || {
            let count = match tag {
            let digit = |c: &[u8]| c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b));
            let digits = Vec::from_iter(payload.chunks(4).map(|c| digit(c) as u32));
            let here = own.filter(|own| own.0 == id);
            let it = &mut self.all[k as usize];
            let it = self.all[i as usize];
            let it = self.all[i];
            let mut it = Raw {
            let mut level = |b: &mut Builder, r: &mut Reader| {
            let mut name = |b: &mut Builder, r: &mut Reader| {
            let mut rest = payload.into_iter().flatten().copied();
            let s = b.name(payload);
            levels,
            limit(Limit::Ids)
            met,
            named,
            names,
            Node::App(..) => {
            Node::Big(n) => return digits(&mut n.iter().flat_map(|d| d.to_le_bytes())),
            Node::Char(c) => {
            Node::Con(c, _) => refers(m.con_place(c).0.0, m.con_place(c).1, Levels::NONE),
            Node::Data(d, s, ls) | Node::Elim(d, s, ls, ..) => refers(d.0, s, ls),
            Node::Def(d, ls) => refers(d.0, 0, ls),
            Node::Ext(n, family, faces) => {
            Node::ExtLam(_) => named(dimension(0), it.n),
            Node::Lam(..) | Node::Pi(..) | Node::Let(..) => named(terms.binder(t), it.n),
            Node::Lam(Binder::Proof(_), _) => true,
            Node::Nat(n) => return digits(&mut n.to_le_bytes().into_iter()),
            Node::PathCon(c, ls) => refers(m.con_place(c).0.0, m.con_place(c).1, ls),
            Node::Proj(_, f) => f.0 == it.n,
            Node::Record(r, ls) => refers(r.0, 0, ls),
            Node::RecTy(l, _) | Node::Rec(l, _) => terms.labels(l) == terms.labels(Labels(it.n)),
            Node::Str(s) => {
            Node::Sym(p) => refers(p.0, 0, Levels::NONE),
            Node::Type(l) => return matches!(terms.node(it.tm), Node::Type(its) if its == l),
            Node::Var(x) => return terms.var(it.tm) == Some(x),
            ops,
            Raw { tag: CON, id, .. } => Some(id | LITERAL),
            Raw { tag: DEF, .. } => None,
            Raw { tag: ELIM, id, .. } => Some(id | ELIMINATED),
            Raw { tag: LIT, id, .. } => Some(g.bound[id as usize].get()?.0 | LITERAL),
            return true;
            self.all[i].tm = match it.tag {
            self.all[k as usize].tm = put;
            self.met.insert((k, put));
            t => t,
            Tm(0) => self.finish(b, k),
            v |= u128::from(b & 127) << shift;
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
            };
            };
            };
            };
            };
            };
        (0..self.uint()?).map(|_| one(self)).collect()
        (it, self.0) = self.0.split_at_checked(n).ok_or(CUT)?;
        (self.all[k as usize].tm, self.spine) = (t, all);
        (self.named.iter()).any(|&k| self.all[k as usize].tag == LIT)
        _ => None,
        alike && self.are(m, (it.at, it.len), terms.children(t), principal)
        all.clear();
        all.clear();
        all.dedup();
        all.filter(|it| it.tag != LIT).map(|it| (it.tag, it.id))
        all.sort_unstable();
        b"char" => Some(Extension::Char),
        b"nat" => Some(Extension::Nat),
        b"string" => Some(Extension::String),
        b.list(&all)
        bytes.clear();
        Err(CUT)
        Extension::Char => b.mk(Node::Char(str::from_utf8(payload).ok()?.chars().next()?)),
        Extension::Nat => {
        Extension::String => {
        for &k in &self.named {
        for i in (0..under.iter().max().map_or(0, |root| root + 1)).rev() {
        for i in 0..r.u32()? {
        for i in 0..self.all.len() {
        for shift in (0..128).step_by(7) {
        i.checked_sub(self.u32()?).filter(|&k| k < i).ok_or(CUT)
        if all > MOST_PARAMETERS as usize {
        if it.tm == put || it.tm != Tm(0) && self.met.contains(&(k, put)) {
        if same && it.tm == Tm(0) {
        if sealed {
        kids.clear();
        len as usize == put.len() && (0..).zip(put).all(each)
        let (&it, rest) = self.0.split_first().ok_or(CUT)?;
        let (mut it, mut all) = (self.all[k as usize], std::mem::take(&mut self.spine));
        let (n, pairs) = (self.uint()?, self.list(|r| Ok((r.u32()?, r.uint()?)))?);
        let (reached, bit) = (self.reached(under), |k: u32| {
        let alike = match terms.node(t) {
        let all = self.list(|r| r.bytes().map(drop))?.len();
        let all = self.named.iter().map(|&k| self.all[k as usize]);
        let at = self.all[ty as usize].at as usize;
        let bit = |k: u32| (k as usize / 64, 1u64 << (k % 64));
        let blank = b.name(b"_");
        let bytes = |of| (it.tag, it.id) == (LIT, of as u32);
        let digits = |mut all: &mut dyn Iterator<Item = u8>| {
        let dimension = |k: usize| terms.dimensions(t).get(k).copied().unwrap_or(Name(0));
        let each = |(j, &t)| self.is(m, self.kids[(at + j) as usize], t, plain && j == 0);
        let is = |k: usize| reached[k / 64] >> (k % 64) & 1 == 1;
        let it = self.all[k as usize];
        let it;
        let k = r.u32()?;
        let kid = |it: Raw, j: u32| self.all[self.kids[(it.at + j) as usize] as usize];
        let mut all = Vec::from_iter(named.filter_map(|&k| match self.all[k as usize] {
        let mut reached = vec![if under.is_empty() { !0 } else { 0 }; self.all.len() / 64 + 1];
        let mut v = 0;
        let n = usize::try_from(self.uint()?).map_err(|_| CUT)?;
        let named = self
        let named = |x: Name, n: u32| x.0 == n || n == 0 && terms.spelling(x).eq(*b"_");
        let Nodes {
        let out = self.all.iter_mut().enumerate().filter(|it| !is(it.0));
        let payload = self.bytes.get(it.k as usize..(it.k + it.n) as usize);
        let principal = it.tag == PROJ;
        let reached = self.reached(&[root]);
        let refers = |id: u32, k: u32, ls| {
        let same = self.is_anew(m, it, t);
        let t = m.as_on_the_wire(put, plain);
        let t = match it.tag {
        let terms = m.terms;
        let under = self
        levels.clear();
        m.meter.probe();
        match *self.0 {
        match self.all[k as usize].tm {
        met.clear();
        named.clear();
        names.clear();
        Ok(())
        Ok(all as u32)
        Ok(b.level(n, pairs))
        Ok(it)
        Ok(it)
        out.for_each(|it| it.1.tag = LEFT_OUT);
        reached
        same
        self.0 = rest;
        self.all.capacity() > 1 << 14 || self.bytes.capacity() > 1 << 16
        self.all.len() - under as usize
        self.named.retain(|&k| is(k as usize));
        t
        u32::try_from(self.uint()?).map_err(|_| CUT)
        under.iter().for_each(|&k| reached[bit(k).0] |= bit(k).1);
        want((k as usize) < self.all.len(), CUT.0).map(|()| k)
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
        } = self;
        } else if same {
        } else {
        }));
        });
        };
        };
        };
        };
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline]
    /// `own`: the declaration that is being read, with its first constructor.
    /// A bit for each node under these; with none given, for all nodes.
    /// A child of node `i`.
    /// a name, labels or levels
    /// a sort or constructor; of an application, how many arguments a node with its head may have
    /// Each reference gets the item that `item` gives for its tag and its id on the wire.
    /// From now on there are only the nodes under this one.
    /// further terms that a node was found to be
    /// How many level parameters an item has.
    /// How many nodes are not under this one.
    /// Node `k`, whose parts have been built.
    /// of a reference the item, on the wire and then here; of an application, how many arguments its node has
    /// of the literals
    /// The declarations and symbols that the nodes under these name; with none given, all nodes.
    /// the nodes that name items, and literals
    /// The tags and items of the references.
    /// What a definition's type shows: of a seal, the type and the face.
    /// Whether node `k`, which has only been read, is how the wire has the term. `plain`: no introduction is at its root.
    all: Vec<Raw>,
    at: u32,
    bytes: Vec<u8>,
    fn are(&mut self, m: &mut Machine, (at, len): (u32, u32), put: &[Tm], plain: bool) -> bool {
    fn back(&mut self, i: u32) -> Res<u32> {
    fn finish(&mut self, b: &mut Builder, k: u32) -> Tm {
    fn is_anew(&mut self, m: &mut Machine, mut it: Raw, mut t: Tm) -> bool {
    fn reached(&self, under: &[u32]) -> Vec<u64> {
    id: u32,
    k: u32,
    kids: Vec<u32>,
    len: u32,
    levels: Vec<Level>,
    match name {
    met: Set<(u32, Tm)>,
    n: u32,
    named: Vec<u32>,
    names: Vec<Name>,
    ops: Vec<u32>,
    pub fn beside(&self, root: u32) -> usize {
    pub fn build(&mut self, g: &Globals, b: &mut Builder, own: Option<(u32, ConId)>) {
    pub fn bytes(&mut self) -> Res<&'a [u8]> {
    pub fn has_literals(&self) -> bool {
    pub fn holds_much(&self) -> bool {
    pub fn level(&mut self, b: &mut Builder) -> Res<Level> {
    pub fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
    pub fn mentions(&self, g: &Globals, b: &mut Builder, under: &[u32]) -> List {
    pub fn name(&mut self, mut item: impl FnMut(u8, u32) -> u32) {
    pub fn only(&mut self, root: u32) {
    pub fn parameters(&mut self) -> Res<u32> {
    pub fn read(&mut self, b: &mut Builder, r: &mut Reader) -> Res {
    pub fn references(&self) -> impl Iterator<Item = (u8, u32)> {
    pub fn root(&self, r: &mut Reader) -> Res<u32> {
    pub fn shown(&self, ty: u32, sealed: bool) -> [u32; 2] {
    pub fn term(&mut self, b: &mut Builder, k: u32) -> Tm {
    pub fn u32(&mut self) -> Res<u32> {
    pub fn u8(&mut self) -> Res<u8> {
    pub fn uint(&mut self) -> Res<u64> {
    pub fn wide(&mut self) -> Res<u128> {
    pub(super) fn is(&mut self, m: &mut Machine, k: u32, put: Tm, plain: bool) -> bool {
    Some(match x {
    spine: Vec<u32>,
    tag: u8,
    tm: Tm,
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
    })
#[derive(Clone, Copy, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! From the bytes of a part to terms, on trust: one pass reads the nodes, and one builds them when what they name is there.
/// A node of the part, whose children are `Nodes::kids` from `at` on; those of an application are `at` and `len`.
/// Tag 51 is a blank.
/// The bytes are no part.
const LEFT_OUT: u8 = u8::MAX;
const WRITTEN_BLANK: u8 = NAT;
fn literal(b: &mut Builder, x: Extension, payload: &[u8]) -> Option<Tm> {
impl Nodes {
impl<'a> Reader<'a> {
pub const CUT: No = No("");
pub fn extension(name: &[u8]) -> Option<Extension> {
pub struct Nodes {
pub struct Reader<'a>(pub &'a [u8]);
struct Raw {
use crate::hash::Set;
use crate::level::MOST_PARAMETERS;
use crate::limit::{Limit, No, Res, limit, narrow, want};
use crate::machine::Machine;
use crate::raw::words_as;
use crate::reads::{ELIMINATED, LITERAL};
use crate::term::*;
use crate::term::tag::*;
use super::*;
}
}
}
}
}
}
