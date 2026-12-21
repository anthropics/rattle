// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is derived from a data declaration whose shape the kernel has admitted (theory-data.md, 17 to 19).

use crate::bitset::BitSet;
use crate::globals::{Con, ConId, Data, DataId, Decl, Field, Globals, ItemId, Tele};
use crate::hash::{Map, Set};
use crate::limit::Meter;
use crate::machine::Machine;
use crate::term::{Binder, Builder, Levels, Name, Node, Pen, Terms, Tm};
use std::sync::OnceLock;

pub struct DataInfo {
    pub sorts: Box<[SortInfo]>,
    /// the types of the parameters, motives and methods, which all eliminators take first
    shared: OnceLock<Tele>,
    pub cons: Box<[ConInfo]>,
    /// no dimension and no index: composition goes through constructors
    pub plain: bool,
    /// no parameter and no index: coercion is the identity
    pub closed: bool,
}

/// Closed types. The eliminator's has one more level parameter, and is made when it is asked for.
pub struct SortInfo {
    pub former_ty: Tm,
    elim_ty: OnceLock<Tm>,
}

pub struct ConInfo {
    /// under the parameters and all earlier fields
    pub fields: Tele,
    pub recs: Box<[Option<RecInfo>]>,
    /// whether the field's type names an earlier field
    pub dependent: Box<[bool]>,
    /// whether a later field's type or the target names the field
    pub named: Box<[bool]>,
    /// under the parameters and the fields
    pub target: Tele,
    pub path: Option<PathInfo>,
}

pub struct RecInfo {
    pub sort: u32,
    pub doms: u32,
    /// under the parameters, all fields and the domains
    pub indices: Tele,
    /// λ ȳ. E ē (x ȳ), under the parameters, each sort's eliminator at its shared arguments, and all fields
    pub hypothesis: Tm,
}

/// Of a constructor with dimensions.
pub struct PathInfo {
    /// closed
    pub ty: Tm,
    /// its end, under the parameters, the fields and the dimensions
    pub target: Tm,
}

pub struct RecordInfo {
    pub former_ty: Tm,
}

/// Π over a telescope. A variable that nothing names has no name, as in an arrow that is written.
fn over(b: &mut Builder, names: &[Name], doms: &[Tm], end: Tm) -> Tm {
    assert_eq!(names.len(), doms.len());
    let named = named_later(b.terms, doms, &[end]);
    (names.iter().zip(doms).zip(named).rev()).fold(end, |cod, ((&x, &dom), named)| {
        b.pi(if named { x } else { Name(0) }, dom, cod)
    })
}

fn variables_in(terms: &Terms, t: Tm) -> BitSet {
    let all = || terms.all_free(t).iter().map(|&x| x as usize).collect();
    terms.exact_mask(t).map_or_else(all, BitSet::word)
}

fn named_later(terms: &Terms, tele: &[Tm], after: &[Tm]) -> Vec<bool> {
    crate::check::named_later(tele, after, |t| variables_in(terms, t))
}

/// As soon as the declaration is in the table.
pub(super) fn install(g: &Globals, pen: &mut Pen, meter: &mut Meter, item: ItemId) {
    match &g.item(item.0).decl {
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
            let mut b = g.terms.build(pen);
            let universe = b.mk(Node::Type(record.universe));
            let former_ty = over(&mut b, &record.names, &record.params, universe);
            record.derived.get_or_init(|| RecordInfo { former_ty });
        }
        Decl::Data(data) => {
            let info = Deriver::new(g, pen, meter, DataId(item.0)).derive();
            data.derived.get_or_init(|| info);
        }
    }
}

impl Machine<'_> {
    pub fn elim_type(&mut self, d: DataId, sort: u32) -> Tm {
        let info = self.data(d).info();
        let cell = &info.sorts[sort as usize].elim_ty;
        if let Some(&known) = cell.get() {
            return known;
        }
        // No task is charged for what the first one makes, and none waits for another with a builder in hand.
        if info.shared.get().is_none() {
            let meter = &mut self.meter.for_all(None);
            let made = Deriver::new(self.g, &mut self.lasting, meter, d).shared();
            info.shared.get_or_init(|| made);
        }
        let (shared, meter) = (info.shared.wait(), &mut self.meter.for_all(None));
        let made = Deriver::new(self.g, &mut self.lasting, meter, d).elim_type(shared, sort);
        *cell.get_or_init(|| made)
    }
}

/// Whether some node of the term that has not been `seen` satisfies the test.
pub fn any_node(
    terms: &Terms,
    t: Tm,
    seen: &mut Set<Tm>,
    mut test: impl FnMut(Node) -> bool,
) -> bool {
    let mut work = Vec::from_iter(seen.insert(t).then_some(t));
    while let Some(t) = work.pop() {
        if test(terms.node(t)) {
            return true;
        }
        work.extend(terms.kids(t).map(|k| k.0).filter(|&k| seen.insert(k)));
    }
    false
}

pub fn spine(terms: &Terms, mut t: Tm) -> (Tm, Vec<Tm>) {
    let mut runs = Vec::new();
    while let Node::App(f, args) = terms.node(t) {
        runs.push(args);
        t = f;
    }
    runs.reverse();
    (t, runs.concat())
}

struct Deriver<'a> {
    g: &'a Globals,
    b: Builder<'a>,
    meter: &'a mut Meter,
    own: DataId,
    data: &'a Data,
    /// the declaration's level parameters
    levels: Levels,
}

/// Where a text is put: the length of the new context, and the position there of each variable of the old one,
/// the outermost first. The parameters stay where they are.
#[derive(Clone)]
struct Place {
    depth: u32,
    params: u32,
    of: Vec<u32>,
}

impl Place {
    fn new(depth: u32, params: u32) -> Place {
        let of = Vec::new();
        Place { depth, params, of }
    }

    /// Under more binders of both contexts.
    fn bound(&self, n: u32) -> Place {
        let mut it = self.deeper(n);
        it.of.extend(self.depth..it.depth);
        it
    }

    /// Under more binders of the new context alone.
    fn deeper(&self, n: u32) -> Place {
        let depth = self.depth + n;
        Place {
            depth,
            ..self.clone()
        }
    }

    fn len(&self) -> u32 {
        self.params + self.of.len() as u32
    }

    fn position(&self, k: u32) -> u32 {
        k.checked_sub(self.params)
            .map_or(k, |j| self.of[j as usize])
    }
}

impl<'a> Deriver<'a> {
    fn new(g: &'a Globals, pen: &'a mut Pen, meter: &'a mut Meter, own: DataId) -> Deriver<'a> {
        let (mut b, data) = (g.terms.build(pen), g.data(own));
        let levels = b.identity(data.levels);
        Deriver {
            g,
            b,
            meter,
            own,
            data,
            levels,
        }
    }

    fn np(&self) -> u32 {
        self.data.params.len() as u32
    }

    fn ns(&self) -> u32 {
        self.data.sorts.len() as u32
    }

    /// The variable at a position, counted from outside.
    fn var(&mut self, depth: u32, position: u32) -> Tm {
        self.b.var(depth - 1 - position)
    }

    fn vars(&mut self, depth: u32, positions: impl IntoIterator<Item = u32>) -> Vec<Tm> {
        let all = Vec::from_iter(positions.into_iter().map(|p| self.var(depth, p)));
        self.meter.tick(all.len() as u64);
        all
    }

    /// The text at its new place. `outer` stands for one more variable, outside those that the place knows.
    fn moved_with(&mut self, t: Tm, at: &Place, outer: Option<Tm>) -> Tm {
        let n = self.g.terms.loose(t);
        if at.depth == at.len() && n <= at.depth {
            return t;
        }
        if n > 64
            && n <= at.len()
            && let Some(copy) = self.copied(t, 0, at, &mut (n as usize / 4))
        {
            return copy;
        }
        let stays = |ix: u32| ix < at.len() && at.depth - at.position(at.len() - 1 - ix) == ix + 1;
        self.meter.tick(n.into());
        let named = variables_in(&self.g.terms, t);
        let used = |ix: u32| named.has(ix as usize);
        if (0..n).all(|ix| !used(ix) || stays(ix)) {
            return t;
        }
        let entry = |ix: u32| match at.len().checked_sub(ix + 1) {
            _ if !used(ix) => self.b.mk(Node::Nat(0)),
            Some(k) => self.var(at.depth, at.position(k)),
            None => outer.expect("a variable of the text"),
        };
        let env = Vec::from_iter((0..n).rev().map(entry));
        match self.g.terms.node(t) {
            Node::Var(_) => env[0],
            _ => self.b.mk(Node::Moved(t, &env)),
        }
    }

    /// The same by writing it anew under `d` binders of its own, unless that takes more than `fuel` nodes.
    fn copied(&mut self, t: Tm, d: u32, at: &Place, fuel: &mut usize) -> Option<Tm> {
        let terms = &self.g.terms;
        if terms.loose(t) <= d {
            return Some(t);
        }
        if let Node::Var(ix) = terms.node(t) {
            return Some(self.var(at.depth + d, at.position(at.len() - 1 - (ix - d))));
        }
        self.meter.probe();
        *fuel = fuel.checked_sub(terms.kids(t).count())?;
        let kids = terms.kids(t).map(|(c, k)| self.copied(c, d + k, at, fuel));
        let kids = kids.collect::<Option<Vec<_>>>()?;
        self.meter.tick(kids.len() as u64);
        Some(self.b.remake(t, &kids))
    }

    fn moved(&mut self, t: Tm, at: &Place) -> Tm {
        self.moved_with(t, at, None)
    }

    fn all_moved(&mut self, ts: &[Tm], at: &Place) -> Vec<Tm> {
        ts.iter().map(|&t| self.moved(t, at)).collect()
    }

    /// The sort at the parameters and these indices.
    fn sort_at(&mut self, sort: u32, depth: u32, indices: &[Tm]) -> Tm {
        let former = Node::Data(self.own, sort, self.levels);
        let former = self.b.mk(former);
        let args = [&self.vars(depth, 0..self.np())[..], indices].concat();
        self.b.app(former, &args)
    }

    /// A telescope at its new place, and the place under it.
    fn tele(&mut self, tele: &[Tm], at: &Place) -> (Vec<Tm>, Place) {
        self.meter.tick(at.of.len() as u64 / 16);
        let (mut out, mut at) = (Vec::new(), at.clone());
        for &t in tele {
            out.push(self.moved(t, &at));
            at.of.push(at.depth);
            at.depth += 1;
        }
        (out, at)
    }

    fn field_type(&mut self, field: &Field, at: &Place) -> Tm {
        match field {
            &Field::Ext(t) => self.moved(t, at),
            Field::Rec {
                doms,
                names,
                sort,
                indices,
            } => {
                let (doms, inner) = self.tele(doms, at);
