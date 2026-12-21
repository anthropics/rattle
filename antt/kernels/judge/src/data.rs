// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declarations: the rules that go by shape, and what is derived from a data declaration (theory-data.md, 17 to 19).
//! All of it reads text that nothing has typed yet.

use crate::globals::{Con, ConId, Data, DataId, Decl, Field, Globals, ItemId, Tele};
use crate::hash::{Map, Set};
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::machine::Machine;
use crate::term::{Binder, Builder, Levels, Node, Pen, SYM, Terms, Tm};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::OnceLock;

pub struct DataInfo {
    pub sorts: Box<[SortInfo]>,
    /// the types of the parameters, motives and methods, which all eliminators take first
    shared: OnceLock<Tele>,
    /// its own levels and the motives' universe, as what is derived on demand names them
    levels: (Levels, Tm),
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

/// The rules of shape and the derivation, on trust too, as soon as the declaration is in the table.
pub fn install(g: &Globals, pen: &mut Pen, meter: &mut Meter, item: ItemId) -> Res {
    match &g.item(item.0).decl {
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
            let mut b = g.terms.build(pen);
            let universe = b.mk(Node::Type(record.universe));
            let former_ty = b.pis(&record.params, universe);
            record.derived.get_or_init(|| RecordInfo { former_ty });
            Ok(())
        }
        Decl::Data(data) => {
            let info = Deriver::new(g, pen, meter, DataId(item.0)).derive()?;
            data.derived.get_or_init(|| info);
            Ok(())
        }
    }
}

impl Machine<'_> {
    pub fn elim_type(&mut self, d: DataId, sort: u32) -> Tm {
        let info = self.data_decl(d).info();
        let cell = &info.sorts[sort as usize].elim_ty;
        if cell.get().is_none() {
            // No task is charged for what the first one makes, and none waits for another with a builder in hand.
            let made = catch_unwind(AssertUnwindSafe(|| {
                if info.shared.get().is_none() {
                    let meter = &mut self.meter.beside(ON_DEMAND);
                    let made = Deriver::new(self.g, &mut self.pen, meter, d).shared();
                    info.shared.get_or_init(|| made);
                }
                let meter = &mut self.meter.beside(ON_DEMAND);
                Deriver::new(self.g, &mut self.pen, meter, d).elim_type(info.shared.wait(), sort)
            }));
            let made = match made {
                Err(payload) if payload.downcast_ref() != Some(&Limit::Steps) => {
                    resume_unwind(payload)
                }
                made => made.unwrap_or(Tm(0)),
            };
            cell.get_or_init(|| made);
        }
        match *cell.wait() {
            Tm(0) => limit(Limit::Rows),
            known => known,
        }
    }
}

/// The rule by which an eliminator computes on a constructor: the fields' types, and the two sides, which abstract
/// the dimensions. They stand under the shared arguments and each sort's eliminator at those.
pub struct Rule {
    pub fields: Vec<Tm>,
    pub sides: [Tm; 2],
}

impl Machine<'_> {
    /// Each sort's eliminator at the shared arguments, under those and the eliminators before it; and the rules.
    pub fn rules_of(&mut self, d: DataId) -> (Vec<Tm>, Vec<Rule>) {
        let meter = &mut self.meter.beside(u64::MAX);
        let mut deriver = Deriver::new(self.g, &mut self.pen, meter, d);
        let heads = Vec::from_iter((0..deriver.ns()).map(|sort| deriver.eliminator(sort)));
        let rules = (self.g.data(d).cons.iter().zip(0..)).map(|(con, c)| deriver.rule(con, c));
        (heads, rules.collect())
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

/// The work that an eliminator's type may take; none is made (0) of a declaration that needs more.
const ON_DEMAND: u64 = 1 << 24;
const SIGNATURE: &str = "InvalidSignature";

struct Deriver<'a> {
    g: &'a Globals,
    b: Builder<'a>,
    meter: &'a mut Meter,
    own: DataId,
    data: &'a Data,
    sym: u8,
    /// the declaration's level parameters
    levels: Levels,
    motives: Tm,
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
        let (mut b, data, sym) = (g.terms.build(pen), g.data(own), g.sym(own.0));
        let (levels, motives) = data.derived.get().map_or_else(
            || {
                // (so that the list lasts, which the check of what is derived names)
                b.identity(data.levels + 1);
                let kappa = b.level_param(data.levels);
                (b.identity(data.levels), b.mk(Node::Type(kappa)))
            },
            |info| info.levels,
        );
        Deriver {
            g,
            b,
            meter,
            own,
            data,
            sym,
            levels,
            motives,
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
        let (n, mask) = (self.g.terms.loose(t), self.g.terms.mask(t));
        let used = |ix: u32| ix >= 63 || mask >> ix & 1 == 1;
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
        let former = self.b.mk_flagged(former, self.sym);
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
                sort,
                indices,
            } => {
                let (doms, inner) = self.tele(doms, at);
                let indices = self.all_moved(indices, &inner);
                let end = self.sort_at(*sort, inner.depth, &indices);
                self.b.pis(&doms, end)
            }
        }
    }

    /// The domains ȳ of a recursive field x, and `h ē (x ȳ)` under them; h and x are given by position.
    fn over(&mut self, doms: &[Tm], indices: &[Tm], at: &Place, h: u32, x: u32) -> (Vec<Tm>, Tm) {
        let (doms, inner) = self.tele(doms, at);
        let mut args = self.all_moved(indices, &inner);
        let (x, ys) = (
            self.var(inner.depth, x),
            self.vars(inner.depth, at.depth..inner.depth),
        );
        args.push(self.b.app(x, &ys));
        let h = self.var(inner.depth, h);
        (doms, self.b.app(h, &args))
    }

    /// The indices of a sort and an element of it, as a telescope under `depth` variables.
    fn family(&mut self, sort: u32, depth: u32) -> Vec<Tm> {
        let indices = &self.data.sorts[sort as usize].indices;
        let (mut doms, at) = self.tele(indices, &Place::new(depth, self.np()));
        let indices = self.vars(at.depth, depth..at.depth);
        doms.push(self.sort_at(sort, at.depth, &indices));
        doms
    }

    fn shared(&mut self) -> Tele {
        let mut shared = self.data.params.to_vec();
        for sort in 0..self.ns() {
            let doms = self.family(sort, self.np() + sort);
            shared.push(self.b.pis(&doms, self.motives));
        }
        for (con, c) in self.data.cons.iter().zip(0..) {
            shared.push(self.method(con, c).expect("a boundary that was read"));
        }
        shared.into()
    }

    fn elim_type(&mut self, shared: &[Tm], sort: u32) -> Tm {
        let first = shared.len() as u32;
        let doms = self.family(sort, first);
        let depth = first + doms.len() as u32;
        let (motive, args) = (
            self.var(depth, self.np() + sort),
            self.vars(depth, first..depth),
        );
        let end = self.b.app(motive, &args);
        self.meter.tick(first.into());
        self.b.pis(&[shared, &doms].concat(), end)
    }

    fn eliminator(&mut self, sort: u32) -> Tm {
        let shared = self.np() + self.ns() + self.data.cons.len() as u32;
        let indices = self.data.sorts[sort as usize].indices.len() as u32;
        let levels = self.b.identity(self.data.levels + 1);
        let head = Node::Elim(self.own, sort, levels, shared, indices);
        let (head, args) = (
            self.b.mk_flagged(head, self.sym),
            self.vars(shared + sort, 0..shared),
        );
        self.b.app(head, &args)
    }

    fn rule(&mut self, con: &Con, c: u32) -> Rule {
        let (np, ns) = (self.np(), self.ns());
        let shared = np + ns + self.data.cons.len() as u32;
        let (first, nf) = (shared + ns, con.fields.len() as u32);
        let (mut at, mut beside) = (Place::new(first, np), Place::new(first + nf, np));
        let (mut fields, mut args) = (Vec::new(), Vec::new());
        for (field, k) in con.fields.iter().zip(first..) {
            fields.push(self.field_type(field, &at));
            args.push(self.var(beside.depth, k));
            match field {
                Field::Ext(_) => [&mut at, &mut beside].map(|place| place.of.push(k))[0],
                Field::Rec {
                    doms,
                    sort,
                    indices,
                } => {
                    let (_, body) = self.over(doms, indices, &beside, shared + sort, k);
                    args.push(self.b.lams(doms.len() as u32, body));
                }
            }
            at.depth += 1;
        }
        let method = self.var(beside.depth, np + ns + c);
        let inner = at.deeper(con.dims);
        let built = self.built(con, c, inner.depth, first..inner.depth);
