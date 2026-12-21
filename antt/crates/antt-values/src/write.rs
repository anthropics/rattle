














































                            out.push(0);
                            out.push(1);
                            put(out, (*sort).into());
                            put_text(out, m.text_of(*x).as_bytes());
                            put_text(out, m.text_of(x).as_bytes());
                            self.nodes.push(of);
                            self.number(a);
                            self.number(f);
                            w.root(m, out, ty);
                            w.roots(m, out, indices);
                            w.tele(m, out, doms);
                        &FieldOf::Ext(x, ty) => {
                        [f @ ..128, a @ ..128] => self.nodes.extend([of, f as u8, a as u8]),
                        [f, a] => {
                        _ => all.push(x),
                        c
                        FieldOf::Rec(x, doms, sort, indices) => {
                        Node::Nothing(levels) => all.resize(all.len() + levels as usize, star),
                        self.binder(g, BIND, bound.next().expect("no end"), &[c])
                        }
                        }
                        }
                    (f, self.count) = (me, me + 1);
                    .for_each(|n| self.number(n));
                    .into_iter()
                    kids.push(if more > 0 {
                    let (a, me) = (self.term(m, a), self.count);
                    let c = self.term(m, c);
                    match [me - f, me - a] {
                    match field {
                    match g.terms.node(x) {
                    self.name(g, label);
                    self.number(me - self.stack[k]);
                    }
                    }
                    }
                    } else {
                    });
                (0..dims as usize).rev().fold(body, bind)
                (con.dims.iter()).for_each(|&i| put_text(out, m.text_of(i).as_bytes()));
                [id.0, prefix, skip]
                all.extend(self.all(m, indices));
                assert!(of <= CAP && of != BIND, "the wire has no {node:?}");
                f
                for &a in args {
                for &x in at {
                for (&label, k) in g.terms.labels(labels).iter().zip(from..) {
                for (c, more) in g.terms.kids(t) {
                for field in &con.fields {
                let (data, at) = m.con_place(c);
                let (family, faces) = (self.term(m, family), self.all(m, faces.as_flattened()));
                let (head, args) = crate::data::spine(&g.terms, line);
                let (mut kids, mut bound) = (Vec::new(), (0..).map(dimension));
                let (prefix, skip, at) = g.terms.placing(t);
                let (star, mut all) = (m.out().mk(Node::Star), Vec::new());
                let at = self.all(m, &all);
                let bind = |inner, k| self.binder(g, of, dimension(k), &[inner]);
                let body = self.node(tag::EXTBODY, false, &[family, faces]);
                let body = self.term(m, body);
                let bytes = digits.iter().flat_map(|d| d.to_le_bytes());
                let count = matches!(of, EXTAPP | SYS | HCOM | VIN | VPROJ | BOX | CAP);
                let faces = self.node(tag::SYS, true, &faces);
                let from = self.stacked(m, fields);
                let from = self.stacked(m, g.terms.children(t));
                let from = self.stacked(m, ts);
                let kids = self.all(m, g.terms.children(t));
                let line = self.binder(g, tag::BIND, dimension(0), &[spec]);
                let me = self.begin(of);
                let me = self.begin(of);
                let me = self.begin(of);
                let me = self.begin(of);
                let me = self.begin(of);
                let me = self.begin(tag::NAT);
                let me = self.binder(g, of, g.terms.binder(t), &[]);
                let me = self.node(of, false, &[r]);
                let me = self.term(m, short);
                let mut all = vec![self.term(m, r), self.term(m, s), line, self.term(m, x)];
                let mut f = self.term(m, f);
                let put = |_: &mut Machine, x: u32| at[at.len() - 1 - x as usize];
                let r = self.term(m, r);
                let spec = self.all(m, &[&[head], &args[..]].concat());
                let spec = self.node(tag::SPEC, true, &spec);
                let t = m.substitute(inner, &put);
                let text = g.terms.spelling(n);
                m.without_redex(t)
                me
                me
                me
                me
                me
                put(out, con.dims.len() as u128);
                put(out, con.fields.len() as u128);
                put(out, con.sort.into());
                return at;
                return me;
                self.binder(g, of, dimension(0), &[body])
                self.kids(me, true, &at)
                self.level(m, l);
                self.literal(b"nat", &Vec::from_iter(bytes))
                self.name(g, label);
                self.named(m, of, data.0, Some(at), ls)
                self.node(of, count, &kids)
                self.node(of, false, &kids)
                self.node(of, true, &all)
                self.nodes.extend(text);
                self.number(i);
                self.number(m.con_place(c).1);
                self.number(m.outer_id(m.con_place(c).0.0).1);
                self.number(m.outer_id(p.0).1);
                self.number(text.len() as u32);
                self.number(ts.len() as u32);
                self.open = self.open.max(Some(Ok(id)));
                self.placed.put(t.0, me);
                self.stack.truncate(from);
                self.term(m, t)
                self.unstacked(me, false, from)
                self.unstacked(me, true, from)
                t
                use tag::*;
                w.roots(m, out, &con.indices);
                w.roots(m, out, con.boundary.as_flattened());
                }
                }
                }
                }
                }
            && a == std::mem::take(&mut self.front.ty)
            ([ty].into_iter().chain(body)).for_each(|t| w.root(m, out, t));
            (self.front.listed.iter()).for_each(|&(key, n)| self.placed.put(key, n));
            ..128 => self.nodes.push(n as u8),
            .max(Self::put_level(m, (&mut self.nodes, self.shows), l));
            .open
            // an introduction at the root of a spine is reduced, since the kernel infers no type for it
            [self.count, self.names, self.levels] = self.front.counts;
            _ => bytes.len(),
            _ => self.long_number(n),
            _ => {
            at &= self.last;
            at += 1;
            b"nat" => bytes.iter().rposition(|&b| b != 0).map_or(0, |k| k + 1),
            first.iter().for_each(|&id| put(out, id.into()));
            for con in cons {
            if it == 0 || (it >> 32) as u32 == key {
            if short != t {
            let at = self.row((it >> 32) as u32);
            let it = self.rows[at];
            let k = self.term(m, t);
            let short = if t == self.plain {
            n >>= 7;
            Name(0) => put_text(&mut self.nodes, b"_"),
            node => {
            Node::App(f, args) => {
            Node::Big(digits) => {
            Node::Blank(id) => {
            Node::Both(first, _) => self.term(m, first),
            Node::Char(c) => self.literal(b"char", c.encode_utf8(&mut [0; 4]).as_bytes()),
            Node::Con(c, fields) => {
            Node::Data(d, s, ls) | Node::Elim(d, s, ls, ..) => self.named(m, of, d.0, Some(s), ls),
            Node::Def(d, ls) => self.named(m, of, d.0, None, ls),
            Node::Ext(dims, family, faces) => {
            Node::ExtLam(body) => {
            Node::Lam(Binder::Proof(_), _) => {
            Node::Moved(inner, at) => {
            Node::Nat(n) => self.literal(b"nat", &n.to_le_bytes()),
            Node::PathCon(c, ls) => {
            Node::Pi(..) | Node::Let(..) | Node::Lam(..) => {
            Node::Proj(r, label) => {
            Node::Record(r, ls) => self.named(m, of, r.0, None, ls),
            Node::RecTy(labels, ts) | Node::Rec(labels, ts) => {
            Node::Str(s) => self.literal(b"string", &g.terms.bytes(s)),
            Node::Sym(p) => {
            Node::TCoe([r, s, line, x], indices) => {
            Node::Type(l) => {
            Node::Var(i) => {
            out.push(kind);
            out.push(kind);
            put(out, cons.len() as u128);
            put(out, first.len() as u128);
            put(out, k.into());
            put(out, p.into());
            put(out, rank);
            put(out, sorts.len() as u128);
            put_text(out, m.text_of(x).as_bytes());
            return self.number(known);
            return self.number(known);
            self.front.counts = [self.count, self.names, self.levels];
            self.front.listed.clone_from(&self.listed);
            self.front.nodes.clone_from(&self.nodes);
            self.front.ty = ty;
            self.grow();
            self.nodes.push(n as u8 | 128);
            self.number((self.stack.len() - from) as u32);
            self.number(kids.len() as u32);
            self.placed.put(a.0, self.count - 1);
            self.plain = head;
            self.root(m, out, t);
            self.rows[at] = it;
            self.stack.push(k);
            self.taken += 1;
            sorts.iter().for_each(|indices| w.tele(m, out, indices));
            std::mem::swap(&mut self.nodes, &mut self.front.nodes);
            terms.iter().for_each(|&t| w.root(m, out, t));
            texts(out, levels);
            texts(out, levels);
            texts(out, levels);
            texts(out, levels);
            w.open = w.open.max(Self::put_level(m, (out, false), universe));
            w.open = w.open.max(Self::put_level(m, (out, false), universe));
            w.tele(m, out, fields);
            w.tele(m, out, params);
            w.tele(m, out, params);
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
            } else {
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (from..self.stack.len()).for_each(|k| self.number(me - self.stack[k]));
        (it != 0).then_some(it as u32)
        (levels, universe): (&[&str], Level),
        (levels, universe): (&[&str], Level),
        (out, shows): (&mut Vec<u8>, bool),
        (self.count, self.names, self.levels) = (0, 0, 0);
        (self.last, self.taken) = (self.last.min(127), 0);
        // (no place of the store is 1)
        // (what many terms share may be written for each)
        _ => return None,
        after.clear();
        all.filter(|&p| p >= MOST_PARAMETERS).last().map(Err)
        body: Option<Tm>,
        cons: &[ConOf],
        crate::machine::lengthen(&mut self.rows, 128.max(4 * old.len()), 0);
        fields: &Named,
        first: &[u32],
        for &(x, t) in tele {
        for &t in ts {
        for (p, k) in pairs() {
        for it in old.into_iter().filter(|&it| it != 0) {
        from
        id.into_iter().for_each(|id| put(&mut out, id.into()));
        id: Option<u32>,
        id: u32,
        id: u32,
        id: u32,
        if 2 * self.taken >= self.last {
        if count {
        if count {
        if let (2, Node::Sub(a, ..)) = (kind, m.node(ty))
        if let Some(head) = m.terms.eliminated(t) {
        if let Some(known) = self.placed.get(l.0) {
        if let Some(known) = self.placed.get(n.0.max(1)) {
        if self.term(m, ty) + 1 == self.count {
        k.into_iter().for_each(|k| self.number(k));
        kids.iter().for_each(|k| self.number(me - k));
        kind: u8,
        kind: u8,
        l: Level,
        let (g, of) = (m.g, m.terms.tag(t));
        let all = m.terms.level_pairs(l).map(|it| it.0);
        let at = self.row(key);
        let dimension = |k: usize| g.terms.dimensions(t).get(k).copied().unwrap_or(Name(0));
        let each = |(k, t): (usize, &Tm)| Some((self.placed.get(t.0)?, k));
        let from = self.stack.len();
        let it = *self.rows.get((self.taken > 0).then(|| self.row(key))?)?;
        let ls = m.terms.levels(ls);
        let me = (self.placed.get(t.0)).unwrap_or_else(|| self.new_term(m, t));
        let me = match g.terms.node(t) {
        let me = self.begin(tag);
        let me = self.begin(tag);
        let me = self.begin(tag);
        let me = self.begin(tag::LIT);
        let mut after = std::mem::take(&mut self.after);
        let mut at = (u64::from(key).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 40) as usize;
        let mut out = Vec::with_capacity(16 + self.nodes.len() + after.len());
        let old = Vec::from_iter(self.rows.iter().take(self.last + 1).copied());
        let pairs = || (m.terms.level_pairs(l)).filter(|it| !(shows && it.0 == GONE));
        let used = match of {
        let used = self.rows.len().min(self.last + 1);
        levels: &[&str],
        levels: &[&str],
        loop {
        ls.iter().for_each(|&l| self.level(m, l));
        m.deeper();
        m.has_written(self.nodes.len());
        m: &Machine,
        m: &mut Machine,
        m: &mut Machine,
        m: &mut Machine,
        m: &mut Machine,
        match n {
        match n {
        me
        me
        me
        me
        me
        me
        n >>= 7;
        Node::Con(c, _) | Node::PathCon(c, _) => (1, c.0.into()),
        Node::Data(DataId(it), ..) | Node::Elim(DataId(it), ..) => (0, it.into()),
        Node::Def(DefId(it), _) | Node::Record(RecId(it), _) => (0, it.into()),
        Node::Type(l) => (2, l.0.into()),
        out
        out.append(&mut self.nodes);
        out.extend(&after);
        out.push(n as u8 | 128);
        out.push(tag);
        params: &Named,
        params: &Named,
        put(out, m.terms.level_constant(l).into());
        put(out, pairs().count() as u128);
        put(out, self.count.into());
        put(out, self.term(m, t).into());
        put(out, tele.len() as u128);
        put(out, ts.len() as u128);
        put_text(&mut self.nodes, &bytes[..used]);
        put_text(&mut self.nodes, of);
        rank: u128,
        rest(self, &mut after);
        rest: impl FnOnce(&mut Self, &mut Vec<u8>),
        self.after = after;
        self.clear();
        self.count += 1;
        self.count - 1
        self.finish(&mut out);
        self.finish(&mut Vec::new());
        self.found = self.asked.iter().enumerate().filter_map(each).collect();
        self.front.ty = Tm(0);
        self.kids(me, count, kids)
        self.kids(me, false, kids)
        self.last = 128.max(4 * old.len()) - 1;
        self.levels += 1;
        self.listed.clear();
        self.listed.push((l.0, self.levels));
        self.listed.push((n.0.max(1), self.names));
        self.mentions.clear();
        self.mentions.extend(mention(m, t));
        self.name(g, x);
        self.names += 1;
        self.nodes.push(n as u8);
        self.nodes.push(tag);
        self.number(ls.len() as u32);
        self.number(m.outer_id(item).1);
        self.number(self.levels);
        self.number(self.names);
        self.open = None;
        self.open = self
        self.part(1, Some(id), |w, out| {
        self.part(2, Some(id), |w, out| {
        self.part(3, Some(id), |w, out| {
        self.part(4, Some(id), |w, out| w.root(m, out, body))
        self.part(5, None, |w, out| {
        self.placed.clear();
        self.placed.get(t.0).is_some()
        self.placed.put(l.0, self.levels);
        self.placed.put(n.0.max(1), self.names);
        self.placed.put(t.0, me);
        self.plain = Tm(0);
        self.rows.truncate(1 << 16);
        self.rows[..used].fill(0);
        self.rows[at] = u64::from(key) << 32 | u64::from(value);
        self.stack.clear();
        self.stack.truncate(from);
        self.taken += 1;
        sorts: &[Named],
        tag: u8,
        terms: &[Tm],
        ts.iter().for_each(|&t| self.root(m, out, t));
        ts.iter().map(|&t| self.term(m, t)).collect()
        ty: Tm,
        while n >= 128 {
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
        })
        })
        })
        })
        };
        };
    #[cold]
    #[inline(always)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    (mention & 3 == 0).then_some(DefId((mention >> 2) as u32))
    ) -> Option<Result<BlankId, u32>> {
    ) -> Vec<u8> {
    ) -> Vec<u8> {
    ) -> Vec<u8> {
    ) -> Vec<u8> {
    ) -> Vec<u8> {
    /// `level` of the wire.
    /// `nodes` of the wire; the writer is as new.
    /// A part: its tag, its id if it has one, the nodes, and what `rest` writes after them.
    /// For another task.
    /// it writes for a reader: a level that was given up is written as its bound
    /// Of a key that it does not have.
    /// of the level parameters that no declaration has the last that was written, or else a blank
    /// Part 1. `kind` 0: type and body; 1: an axiom; 2: sealed; 3: a symbol, whose bound is `ty`; 4: no body yet.
    /// Part 2.
    /// Part 3.
    /// Part 4.
    /// Part 5. `kind` 0: type, term; 1: two types; 2: two terms and their type. `first`: ids on the wire.
    /// Returns a parameter that no declaration has.
    /// terms whose nodes are asked for, and of the last part their numbers there, each with its place in `asked`
    /// terms, names and levels, which lie in one store: what each is in its list
    /// The children's numbers, from this place of the stack on.
    /// the head of the spine that was last found to hold no redex
    /// the names and levels of the part, each with its number
    /// The next part begins with this type, and so does the sealed constant of that type, if it comes.
    /// The number of a term's node. A blank is written under tag 51, which no kernel reads.
    /// The term has its node.
    /// what the nodes so far name, as `mention` gives it
    after: Vec<u8>,
    all.iter().for_each(|it| put_text(out, it.as_bytes()));
    count: u32,
    counts: [u32; 3],
    Ext(Name, Tm),
    fn all(&mut self, m: &mut Machine, ts: &[Tm]) -> Vec<u32> {
    fn begin(&mut self, tag: u8) -> u32 {
    fn binder(&mut self, g: &Globals, tag: u8, x: Name, kids: &[u32]) -> u32 {
    fn clear(&mut self) {
    fn get(&self, key: u32) -> Option<u32> {
    fn grow(&mut self) {
    fn kids(&mut self, me: u32, count: bool, kids: &[u32]) -> u32 {
    fn level(&mut self, m: &Machine, l: Level) {
    fn literal(&mut self, of: &[u8], bytes: &[u8]) -> u32 {
    fn long_number(&mut self, mut n: u32) {
    fn name(&mut self, g: &Globals, n: Name) {
    fn named(&mut self, m: &Machine, tag: u8, item: u32, k: Option<u32>, ls: Levels) -> u32 {
    fn new_term(&mut self, m: &mut Machine, t: Tm) -> u32 {
    fn node(&mut self, tag: u8, count: bool, kids: &[u32]) -> u32 {
    fn number(&mut self, n: u32) {
    fn part(
    fn put(&mut self, key: u32, value: u32) {
    fn put_level(
    fn root(&mut self, m: &mut Machine, out: &mut Vec<u8>, t: Tm) {
    fn roots(&mut self, m: &mut Machine, out: &mut Vec<u8>, ts: &[Tm]) {
    fn row(&self, key: u32) -> usize {
    fn stacked(&mut self, m: &mut Machine, ts: &[Tm]) -> usize {
    fn tele(&mut self, m: &mut Machine, out: &mut Vec<u8>, tele: &Named) {
    fn unstacked(&mut self, me: u32, count: bool, from: usize) -> u32 {
    front: Front,
    last: usize,
    let (kind, it): (_, u64) = match m.terms.node(t) {
    levels: u32,
    listed: Vec<(u32, u32)>,
    listed: Vec<(u32, u32)>,
    names: u32,
    nodes: Vec<u8>,
    nodes: Vec<u8>,
    out.extend(text);
    out.push(n as u8);
    placed: Places,
    plain: Tm,
    pub asked: Vec<Tm>,
    pub boundary: Vec<[Tm; 2]>,
    pub dims: Vec<Name>,
    pub fields: Vec<FieldOf>,
    pub fn begin_with(&mut self, m: &mut Machine, ty: Tm) {
    pub fn data(
    pub fn def(
    pub fn finish(&mut self, out: &mut Vec<u8>) {
    pub fn gift(&mut self, m: &mut Machine, id: u32, body: Tm) -> Vec<u8> {
    pub fn has(&self, t: Tm) -> bool {
    pub fn judge(
    pub fn record(
    pub fn reset(&mut self) {
    pub fn term(&mut self, m: &mut Machine, t: Tm) -> u32 {
    pub found: Vec<(u32, usize)>,
    pub indices: Vec<Tm>,
    pub mentions: Vec<u64>,
    pub open: Option<Result<BlankId, u32>>,
    pub shows: bool,
    pub sort: u32,
    put(out, all.len() as u128);
    put(out, text.len() as u128);
    Rec(Name, Named, u32, Vec<Tm>),
    rows: Vec<u64>,
    Some(it << 2 | kind)
    stack: Vec<u32>,
    taken: usize,
    ty: Tm,
    while n >= 128 {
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
    }
    }
    }
    };
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Finished terms as parts of the wire, each with lists of names and levels of its own.
/// A field of a constructor: its name, and its type, or domains, sort and indices.
/// A row is a place of the store over a number. Those past `last` are free.
/// A telescope as it is written: names and types.
/// A word for the item, constructor or universe that the node is.
/// The definition of which this may be the word.
/// The nodes of one part: `term` gives the numbers of roots, `finish` writes the list.
/// The type with which two parts begin: its nodes, how many they are, and how many names and levels they list.
fn texts(out: &mut Vec<u8>, all: &[&str]) {
impl Places {
impl Writer {
pub enum FieldOf {
pub fn definition_of(mention: u64) -> Option<DefId> {
pub fn mention(m: &Machine, t: Tm) -> Option<u64> {
pub fn put(out: &mut Vec<u8>, mut n: u128) {
pub fn put_text(out: &mut Vec<u8>, text: &[u8]) {
pub struct ConOf {
pub struct Writer {
pub type Named = Vec<(Name, Tm)>;
struct Front {
struct Places {
use crate::globals::{DataId, DefId, Globals, RecId};
use crate::level::{GONE, MOST_PARAMETERS};
use crate::machine::Machine;
use crate::term::{Binder, BlankId, Level, Levels, Name, Node, Tm, tag};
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
