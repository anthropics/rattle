

































                        it.above_new |= run.is_scratch();
                        let kept = (!it.above_own).then_some((&mut it.fields, &mut it.new_fields));
                        let run = drafted(kept, all, |all| ts.draft_fields(&mut it.draft, all));
                        run
                    .collect(),
                    .entry(sum(ts.get(*t)))
                    .filter(|it| it.1 != shares.items && ts.get(it.0) == node)
                    .flatten(),
                    .map(|&[a, b]| (a, b))
                    .map(|it| std::mem::replace(it, (it.0, shares.items)).0),
                    .nodes
                    .or_insert((*t, shares.items));
                    .then(|| shares.of_the_last_type.remove(&node))
                    doms: r.tele()?,
                    indices: r.list(Self::term)?,
                    name,
                    name,
                    None => ts.fields(&all),
                    Some(it) => {
                    sort: r.bytes.number()?,
                    Tm::Rec(fields)
                    Tm::RecTy(fields)
                    ty: r.term()?,
                    }
                (_, true) => sealed
                (true, _) => None,
                0 => FieldSig::Ext {
                _ => (shares.nodes.get_mut(&sum(node)))
                _ => FieldSig::Rec {
                _ => return None,
                boundary: (r.list(Self::term)?.as_chunks().0.iter())
                bytes: 0,
                dims: strings(r)?,
                fields: r.list(field)?,
                if tag == 8 {
                ItemRef::Record(r) => Tm::RecordTy(r, self.level_args(ts)?),
                let (prefix, skip): (u32, u32) = (self.bytes.number()?, self.bytes.number()?);
                let all = self.list(|r| Some((r.name(ts)?, r.child()?)))?;
                let bytes = self.bytes.bytes()?.into();
                let ext = g.natives().registry().get(self.text()?)?.0;
                let fields = match &mut self.shares {
                let front = [head, Tm::Var(Ix(prefix)), Tm::Var(Ix(skip))].map(|it| ts.add(it));
                let head = Tm::Meta(antt_terms::syntax::MetaId(FIRST_BLANK.checked_add(id)?));
                let id: u32 = self.bytes.number()?;
                limit: entries,
                name: next(),
                None => here += 1,
                resource: Resource::TermArena(ArenaFull::Table { table, entries }),
                shares
                shares.of_the_last_type.entry(ts.get(*t)).or_insert(*t);
                Some(back) => own[here - back as usize] = true,
                sort: r.bytes.number()?,
                steps: 0,
                target_indices: r.list(Self::term)?,
                Tm::ExtApp(ts.args(&[&front[..], &self.list(Self::child)?].concat()))
                Tm::Lit(ts.lit(Lit { ext, bytes }).0)
                }
                } else {
                },
                },
                };
            &mut b,
            (_, Some(ItemRef::Data(x))) => x,
            (self.nodes).push(had.unwrap_or_else(|| ts.draft(&mut shares.draft, node)));
            (Some((theirs, ours)), _) if theirs == id => ours,
            *own.get_mut(b.small()? as usize)? = true;
            *t = written.tm(*t);
            // (a proof that is not written)
            0 => Tm::Var(Ix(self.bytes.number()?)),
            1 => Tm::Def(self.def()?, self.level_args(ts)?),
            10 => Tm::Proj(self.child()?, self.name(ts)?),
            11 => Tm::DataTy(sort(self.data()?), self.level_args(ts)?),
            12 => Tm::Con(con(self.data()?), self.args(ts)?),
            13 => Tm::Elim(sort(self.data()?), self.level_args(ts)?),
            14 => Tm::PathCon(con(self.data()?), self.level_args(ts)?),
            15 => match (self.ours)(numbered(2, self.bytes.number()?))? {
            16 => Tm::IType,
            17 => Tm::I0,
            18 => Tm::I1,
            19 => Tm::CofType,
            2 => Tm::Let(self.name(ts)?, self.child()?, self.child()?, self.child()?),
            20 => Tm::CofEq(self.child()?, self.child()?),
            21 => Tm::CofAnd(self.child()?, self.child()?),
            22 => Tm::CofOr(self.child()?, self.child()?),
            23 => Tm::CofTop,
            24 => Tm::CofBot,
            25 => Tm::PrfType(self.child()?),
            26 => Tm::Prf,
            27 => Tm::Bind(self.name(ts)?, self.child()?),
            28 => Tm::ILam(self.name(ts)?, self.child()?),
            29 => Tm::CLam(self.name(ts)?, self.child()?),
            3 => Tm::The(self.child()?, self.child()?),
            30 => Tm::LamP(self.child()?, self.child()?),
            31 => Tm::Ext(self.name(ts)?, self.child()?),
            32 => Tm::ExtBody(self.child()?, self.child()?),
            33 => Tm::ExtLam(self.name(ts)?, self.child()?),
            34 => Tm::ExtApp(self.args(ts)?),
            35 => Tm::SubTy(self.child()?, self.child()?, self.child()?),
            36 => Tm::InS(self.child()?),
            37 => Tm::OutS(self.child()?),
            38 => Tm::Sys(self.args(ts)?),
            39 => Tm::Coe(self.child()?, self.child()?, self.child()?, self.child()?),
            4 => Tm::Type(self.level_id(ts)?),
            40 => Tm::FCoe(self.child()?, self.child()?, self.child()?, self.child()?),
            41 => Tm::TCoe(self.args(ts)?),
            42 => Tm::HCom(self.args(ts)?),
            43 => Tm::V(self.child()?, self.child()?, self.child()?, self.child()?),
            44 => Tm::VIn(self.args(ts)?),
            45 => Tm::VProj(self.args(ts)?),
            46 => Tm::Box(self.args(ts)?),
            47 => Tm::Cap(self.args(ts)?),
            48 => {
            49 => Tm::CofSym(self.def()?),
            5 => Tm::Pi(self.name(ts)?, self.child()?, self.child()?),
            50 => Tm::Spec(self.args(ts)?),
            51 if self.open.is_some() => {
            52 if self.open.is_some() => Tm::Prf,
            6 => Tm::Lam(self.name(ts)?, self.child()?),
            7 => Tm::App(self.child()?, self.child()?),
            _ => None,
            _ => return None,
            _ => return None,
            bad.insert(t);
            blanks.for_each(|it| it.0.0 = blank(it.0.0 - 65536));
            cons,
            fields: self.tele()?,
            if shares.own[at] && holds && at <= ty {
            ItemRef::Data(d) => g.data(d).is_some(),
            ItemRef::Def(d) => g.def(d).is_some(),
            ItemRef::Def(d) => Some(d),
            ItemRef::Record(r) => g.record(r).is_some(),
            kept.insert(all.into(), made);
            kept.insert(of, run(made));
            let (kind, name) = (r.bytes.byte()?, r.text()?.to_string());
            let (name, indices) = (next(), r.tele()?);
            let (table, entries) = (ArenaTable::Nodes, room as u64);
            let blanks = params.iter_mut().filter(|it| it.0.0 >= 65536);
            let had = match (std::mem::take(&mut shares.above_new), shares.own[at]) {
            let made = ts.level_args(&all);
            let new = t.is_scratch();
            let new = ts.level(self.level()?);
            let new = ts.name(self.text()?);
            let node = self.node(g)?;
            let node = self.node(g)?;
            let shares = self.shares.as_mut()?;
            level,
            level: self.level()?,
            level_names,
            level_names: self.list(|r| Some(r.text()?.to_string()))?,
            made
            name: name.to_string(),
            of.iter_mut().for_each(|it| *it = entry(*it));
            own.len() as u32,
            params,
            params.sort();
            params: self.tele()?,
            return Some(ts.args(&all));
            self.list(|r| Some((LevelParam(r.bytes.number()?), r.bytes.number()?)))?;
            self.nodes.push(g.terms().add(node));
            self.told.levels.push(new);
            self.told.names.push(new);
            shares.above_new |= self.nodes.get(at)?.is_scratch();
            shares.above_own |= shares.own.get(at)?;
            shares.of_the_last_type.clear();
            shares.own[at] |= std::mem::take(&mut shares.above_own);
            Some(ConSig {
            Some(match kind {
            Some(SortSig { name, indices })
            sorts,
            std::panic::resume_unwind(Box::new(ResourceLimitExceeded {
            tag @ (8 | 9) => {
            |_, _| (),
            |bound| match bound {
            }
            }
            }
            }
            } else if new && !shares.own[at] {
            })
            })
            }));
            },
            },
            };
        &mut self,
        (0..b.small()?).try_for_each(|_| b.bytes().map(drop))?;
        (0..len).map(|_| one(self)).collect()
        (len <= self.bytes.0.len()).then_some(())?;
        (nodes <= b.0.len()).then_some(())?;
        (shares.above_own, shares.above_new) = (false, false);
        )?;
        *own.get_mut(ty)? = true;
        // (what an item left that was not written)
        assert!(g.terms().final_lengths()[0] - before < 8);
        assert!(Shares::default().mark(Bytes(&most)).is_none());
        assert!(task_nodes(&g, &[&[1, 51][..], &most, &[0; 3]].concat()).is_none());
        assert!(task_nodes(&g, &[1, 51, 0, 0x80, 0x80, 0x80, 0x02, 0, 0]).is_some());
        bytes: Bytes(bytes),
        bytes: Bytes(bytes),
        for (at, t) in self.nodes.iter_mut().enumerate() {
        for _ in 0..self.room(g.terms())? {
        for at in 0..self.room(ts)? {
        if !sealed {
        if at == self.told.levels.len() {
        if at == self.told.names.len() {
        if is_bad {
        if kind == 0 {
        if let Some((entry, run)) = &written {
        if let Some(blank) = self.open {
        if let Some(shares) = &mut self.shares {
        if ts.final_lengths()[0] + nodes > room {
        it.above_new |= run.is_scratch();
        kept.insert(of[..].into(), made);
        kept.remove(&of);
        lacks.set(lacks.get() || !has);
        let (level_names, level, params) = (strings(self)?, self.level()?, self.tele()?);
        let (nodes, room) = (self.bytes.small()? as usize, ts.shared().capacity().nodes);
        let (ts, bytes) = (g.terms(), Bytes(self.bytes.0));
        let (ty, kind) = shares.mark(bytes)?;
        let _turn = g.terms().one_turn();
        let all = self.list(Self::child)?;
        let all = self.list(|r| r.level_id(ts))?;
        let args = at.map(|at| (move |t| at.tm(t), move |r| at.args(r)));
        let at = self.nodes.len().checked_sub(self.bytes.small()? as usize)?;
        let at: usize = self.bytes.number()?;
        let at: usize = self.bytes.number()?;
        let before = g.terms().final_lengths()[0];
        let con = |(data, con)| ConRef { data, con };
        let cons = self.list(|r| {
        let data = match (self.own, (self.ours)(numbered(1, id))) {
        let field = |r: &mut Self| {
        let fields = at.map(|at| (move |(f, t)| (f, at.tm(t)), move |r| at.fields(r)));
        let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
        let has = match it {
        let id = self.bytes.number()?;
        let kept = (!it.above_own).then_some((&mut it.args, &mut it.new_args));
        let kept = (self.shares.as_mut()).map_or(&mut self.told.lists, |it| &mut it.levels);
        let kind = (b.number::<u128>()?, b.byte()?).1;
        let len: usize = self.bytes.number()?;
        let made = make(&of);
        let most = [0xff, 0xff, 0xff, 0xff, 0x0f];
        let mut here = 0;
        let mut is_bad = lacks.take();
        let mut k = 0;
        let mut next = || format!("{name}.{}", (k, k += 1).0);
        let mut params: Vec<(LevelParam, u64)> =
        let n = self.bytes.number()?;
        let node = r.node(g)?;
        let node = r.node(g)?;
        let nodes = b.small()? as usize;
        let own = &mut self.own;
        let run = drafted(kept, all, |all| ts.draft_args(&mut it.draft, all));
        let sealed = sealed && kind == 2;
        let shares = self.shares.as_mut()?;
        let shares = self.shares.as_mut()?;
        let Some(it) = &mut self.shares else {
        let sort = |(data, sort)| SortRef { data, sort };
        let sorts = self.list(|r| {
        let strings = |r: &mut Self| r.list(|r| Some(r.text()?.to_string()));
        let t = ts.add(node);
        let ts = g.terms();
        let ty = b.small()? as usize;
        let written = ts.write_draft(&mut shares.draft);
        Level::from_summands(n, &params)
        made
        match (self.ours)(numbered(0, self.bytes.number()?))? {
        mut one: impl FnMut(&mut Self) -> Option<T>,
        new.push((of.into(), made));
        nodes: Vec::new(),
        nodes: Vec::new(),
        open: Some(&|k| 65536 + k),
        open: Some(level_blank),
        ours: &ours,
        ours: &|it| Some(it),
        out.push((!is_bad).then_some(t));
        own.clear();
        own.resize(nodes, false);
        own: None,
        own: None,
        r.nodes.push(g.terms().add(node));
        r.nodes.push(t);
        return make(&of);
        self.list(|r| Some((r.text()?.to_string(), r.term()?)))
        self.nodes(g)?;
        self.nodes(g)?;
        self.nodes.clear();
        self.nodes.clear();
        self.nodes.get(at).copied()
        self.nodes.get(self.bytes.number::<usize>()?).copied()
        self.told.levels.get(at).copied()
        self.told.names.get(at).copied()
        settle((&mut self.args, &mut self.new_args), args);
        settle((&mut self.fields, &mut self.new_fields), fields);
        shares.draft.clear();
        shares.items += 1;
        shares.settle(None);
        shares.settle(Some(written));
        shares: None,
        shares: None,
        Some(())
        Some(())
        Some((data, self.bytes.number()?))
        Some((ty, kind))
        Some(DataSig {
        Some(it)
        Some(kept.get(&all[..]).copied().unwrap_or_else(|| {
        Some(match self.bytes.byte()? {
        Some(nodes)
        Some(RecordSig {
        Some(run)
        std::str::from_utf8(self.bytes.bytes()?).ok()
        super::write::skim(
        told: &mut Told::default(),
        told: &mut Told::default(),
        ts.each_child(t, &mut |c| is_bad |= bad.contains(&c));
        use antt_terms::store::{Resource, ResourceLimitExceeded};
        use antt_terms::syntax::{ArenaFull, ArenaTable};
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
        }))
        })?;
        })?;
        };
        };
        };
        };
    #[test]
    (antt_terms::store::FixedState::default().hash_one(node) >> 32) as u32
    (kept, new): Runs<'_, T, R>,
    ) -> Option<Vec<T>> {
    /// [`Reader::nodes`] of a definition, which share. `holds`: it holds the body of the next; `sealed`: it is that one.
    /// a declaration, and a place in it
    /// by a sum of the node, with the last item that took it; of two with one sum, the first
    /// equal lists of levels are one
    /// How many nodes follow. If the arena has no room for them it refuses before any is written, so that one large item does not fill it for those that follow.
    /// Marks the nodes of the definition `b` that are its own by what holds them, and gives the number of its type's, and its kind.
    /// Of terms that may be open: the parameter for a level blank.
    /// of the item in hand
    /// Sorts and constructors are named after `name`.
    /// The declaration that is being read, by both ids: its constructors' boundaries name it.
    /// the item's new nodes, and those of its new runs that later nodes may share
    /// the kernel's item for one of the elaborator's
    above_new: bool,
    above_own: bool,
    Args, ConRef, DataId, DefId, Draft, Fields, Ix, LevelArgs, LevelId, Lit, Name, SortRef, Terms,
    args: Map<Box<[TmId]>, Args>,
    bytes: &[u8],
    draft: Draft,
    fields: Map<Box<[(Name, TmId)]>, Fields>,
    fn a_few_bytes_make_a_few_nodes() {
    fn args(&mut self, ts: &Terms) -> Option<Args> {
    fn child(&mut self) -> Option<TmId> {
    fn data(&mut self) -> Option<(DataId, u32)> {
    fn level(&mut self) -> Option<Level> {
    fn level_args(&mut self, ts: &Terms) -> Option<LevelArgs> {
    fn level_id(&mut self, ts: &Terms) -> Option<LevelId> {
    fn mark(&mut self, mut b: Bytes<'_>) -> Option<(usize, u8)> {
    fn name(&mut self, ts: &Terms) -> Option<Name> {
    fn node(&mut self, g: &Globals) -> Option<Tm> {
    fn room(&mut self, ts: &Terms) -> Option<usize> {
    fn settle(&mut self, at: Option<Written>) {
    fn tele(&mut self) -> Option<Vec<(String, TmId)>> {
    for (mut of, made) in new.drain(..) {
    for _ in 0..r.bytes.number::<u32>()? {
    for _ in 0..r.bytes.number::<u32>()? {
    g: &Globals,
    items: u32,
    kept.get(&of[..]).copied().unwrap_or_else(|| {
    kept: Option<Runs<'_, T, R>>,
    let (ts, mut out) = (g.terms(), Vec::<Option<TmId>>::new());
    let lacks = std::cell::Cell::new(false);
    let mut bad = crate::hashed::Set::new();
    let mut r = Reader {
    let mut r = Reader {
    let ours = |it: ItemRef| {
    let Some((kept, new)) = kept else {
    level_blank: &dyn Fn(u32) -> u32,
    levels: Map<Box<[LevelId]>, LevelArgs>,
    levels: Vec<LevelId>,
    lists: Map<Box<[LevelId]>, LevelArgs>,
    make: impl FnOnce(&[T]) -> R,
    names: Vec<Name>,
    new_args: New<TmId, Args>,
    new_fields: New<(Name, TmId), Fields>,
    nodes: Map<u32, (TmId, u32)>,
    of: Vec<T>,
    of_the_last_type: Map<Tm, TmId>,
    own: Vec<bool>,
    pub(crate) bytes: Bytes<'a>,
    pub(crate) fn data_sig(&mut self, g: &Globals, name: &str) -> Option<DataSig> {
    pub(crate) fn def(&mut self) -> Option<DefId> {
    pub(crate) fn list<T>(
    pub(crate) fn nodes(&mut self, g: &Globals) -> Option<()> {
    pub(crate) fn record_sig(&mut self, g: &Globals, name: &str) -> Option<RecordSig> {
    pub(crate) fn shared_nodes(&mut self, g: &Globals, [holds, sealed]: [bool; 2]) -> Option<()> {
    pub(crate) fn term(&mut self) -> Option<TmId> {
    pub(crate) fn text(&mut self) -> Option<&'a str> {
    pub(crate) nodes: Vec<TmId>,
    pub(crate) open: Option<&'a dyn Fn(u32) -> u32>,
    pub(crate) ours: &'r dyn Fn(ItemRef) -> Option<ItemRef>,
    pub(crate) own: Option<(u32, DataId)>,
    pub(crate) shares: Option<&'r mut Shares>,
    pub(crate) told: &'r mut Told,
    Some(out)
    Some(r.nodes)
    Tm, TmId, Written,
    use std::hash::BuildHasher;
    use super::*;
    written: Option<(impl Fn(T) -> T, impl Fn(R) -> R)>,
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
    };
    };
    };
    };
#[cfg(test)]
#[derive(Default)]
#[derive(Default)]
) -> Option<Vec<Option<TmId>>> {
) -> R {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Terms and signatures, from bytes that are not believed.
/// In what [`open_nodes`] gives, blank k is an `ExtApp` of the metavariable of this number plus k, two indices that say how many of the first variables it shares and how
/// many it skips, and a term for each further entry of its context.
/// Nodes that may hold blanks, for display. None for a node that names what `g` does not hold.
/// one item follows its bytes alone, as [`Terms::add`] asks, so that its cost does not turn on what was read before. It serves one session, with no scratch region open.
/// The new runs go, and come again under their final handles if the item was written.
/// The nodes of a tactic's task, as they stand.
/// The run that is kept for `of`, or a new one, which is kept under its draft's handles till the item is written.
/// type and all above those. A sealed constant shares those too with the type of its holder, which was read just before. What is shared inside
/// What one connection has told.
/// What the definitions that are read one after another share: equal nodes, but for a root, what stands directly under a binder, a field's
fn drafted<T: Copy + Eq + std::hash::Hash, R: Copy>(
fn settle<T: Copy + Eq + std::hash::Hash, R>(
fn sum(node: Tm) -> u32 {
impl Shares {
impl<'a> Reader<'a, '_> {
mod tests {
pub const FIRST_BLANK: u32 = 1 << 30;
pub fn open_nodes(
pub fn task_nodes(g: &Globals, bytes: &[u8]) -> Option<Vec<TmId>> {
pub struct Shares {
pub(crate) struct Reader<'a, 'r> {
pub(crate) struct Told {
type New<T, R> = Vec<(Box<[T]>, R)>;
type Runs<'a, T, R> = (&'a mut Map<Box<[T]>, R>, &'a mut New<T, R>);
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::ItemRef;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{
use crate::hashed::Map;
use super::{Bytes, numbered};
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
