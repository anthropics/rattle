// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms and signatures, from bytes that are not believed.

use super::{Bytes, numbered};
use crate::hashed::Map;
use antt_terms::Globals;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::ItemRef;
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{
    Args, ConRef, DataId, DefId, Draft, Fields, Ix, LevelArgs, LevelId, Lit, Name, SortRef, Terms,
    Tm, TmId, Written,
};

/// What one connection has told.
#[derive(Default)]
pub(crate) struct Told {
    names: Vec<Name>,
    levels: Vec<LevelId>,
    /// equal lists of levels are one
    lists: Map<Box<[LevelId]>, LevelArgs>,
}

pub(crate) struct Reader<'a, 'r> {
    pub(crate) bytes: Bytes<'a>,
    pub(crate) told: &'r mut Told,
    /// the kernel's item for one of the elaborator's
    pub(crate) ours: &'r dyn Fn(ItemRef) -> Option<ItemRef>,
    /// The declaration that is being read, by both ids: its constructors' boundaries name it.
    pub(crate) own: Option<(u32, DataId)>,
    pub(crate) nodes: Vec<TmId>,
    /// Of terms that may be open: the parameter for a level blank.
    pub(crate) open: Option<&'a dyn Fn(u32) -> u32>,
    pub(crate) shares: Option<&'r mut Shares>,
}

/// What the definitions that are read one after another share: equal nodes, but for a root, what stands directly under a binder, a field's
/// type and all above those. A sealed constant shares those too with the type of its holder, which was read just before. What is shared inside
/// one item follows its bytes alone, as [`Terms::add`] asks, so that its cost does not turn on what was read before. It serves one session, with no scratch region open.
#[derive(Default)]
pub struct Shares {
    /// by a sum of the node, with the last item that took it; of two with one sum, the first
    nodes: Map<u32, (TmId, u32)>,
    of_the_last_type: Map<Tm, TmId>,
    levels: Map<Box<[LevelId]>, LevelArgs>,
    args: Map<Box<[TmId]>, Args>,
    fields: Map<Box<[(Name, TmId)]>, Fields>,
    items: u32,
    /// of the item in hand
    own: Vec<bool>,
    above_own: bool,
    /// the item's new nodes, and those of its new runs that later nodes may share
    draft: Draft,
    new_args: New<TmId, Args>,
    new_fields: New<(Name, TmId), Fields>,
    above_new: bool,
}

type New<T, R> = Vec<(Box<[T]>, R)>;
type Runs<'a, T, R> = (&'a mut Map<Box<[T]>, R>, &'a mut New<T, R>);

/// The run that is kept for `of`, or a new one, which is kept under its draft's handles till the item is written.
fn drafted<T: Copy + Eq + std::hash::Hash, R: Copy>(
    kept: Option<Runs<'_, T, R>>,
    of: Vec<T>,
    make: impl FnOnce(&[T]) -> R,
) -> R {
    let Some((kept, new)) = kept else {
        return make(&of);
    };
    kept.get(&of[..]).copied().unwrap_or_else(|| {
        let made = make(&of);
        kept.insert(of[..].into(), made);
        new.push((of.into(), made));
        made
    })
}

/// The new runs go, and come again under their final handles if the item was written.
fn settle<T: Copy + Eq + std::hash::Hash, R>(
    (kept, new): Runs<'_, T, R>,
    written: Option<(impl Fn(T) -> T, impl Fn(R) -> R)>,
) {
    for (mut of, made) in new.drain(..) {
        kept.remove(&of);
        if let Some((entry, run)) = &written {
            of.iter_mut().for_each(|it| *it = entry(*it));
            kept.insert(of, run(made));
        }
    }
}

fn sum(node: Tm) -> u32 {
    use std::hash::BuildHasher;
    (antt_terms::store::FixedState::default().hash_one(node) >> 32) as u32
}

impl Shares {
    fn settle(&mut self, at: Option<Written>) {
        let args = at.map(|at| (move |t| at.tm(t), move |r| at.args(r)));
        settle((&mut self.args, &mut self.new_args), args);
        let fields = at.map(|at| (move |(f, t)| (f, at.tm(t)), move |r| at.fields(r)));
        settle((&mut self.fields, &mut self.new_fields), fields);
    }

    /// Marks the nodes of the definition `b` that are its own by what holds them, and gives the number of its type's, and its kind.
    fn mark(&mut self, mut b: Bytes<'_>) -> Option<(usize, u8)> {
        let own = &mut self.own;
        own.clear();
        let nodes = b.small()? as usize;
        (nodes <= b.0.len()).then_some(())?;
        own.resize(nodes, false);
        let mut here = 0;
        super::write::skim(
            &mut b,
            own.len() as u32,
            |_, _| (),
            |bound| match bound {
                Some(back) => own[here - back as usize] = true,
                None => here += 1,
            },
        )?;
        (0..b.small()?).try_for_each(|_| b.bytes().map(drop))?;
        let kind = (b.number::<u128>()?, b.byte()?).1;
        let ty = b.small()? as usize;
        *own.get_mut(ty)? = true;
        if kind == 0 {
            *own.get_mut(b.small()? as usize)? = true;
        }
        Some((ty, kind))
    }
}

/// In what [`open_nodes`] gives, blank k is an `ExtApp` of the metavariable of this number plus k, two indices that say how many of the first variables it shares and how
/// many it skips, and a term for each further entry of its context.
pub const FIRST_BLANK: u32 = 1 << 30;

/// Nodes that may hold blanks, for display. None for a node that names what `g` does not hold.
pub fn open_nodes(
    g: &Globals,
    bytes: &[u8],
    level_blank: &dyn Fn(u32) -> u32,
) -> Option<Vec<Option<TmId>>> {
    let lacks = std::cell::Cell::new(false);
    let ours = |it: ItemRef| {
        let has = match it {
            ItemRef::Def(d) => g.def(d).is_some(),
            ItemRef::Data(d) => g.data(d).is_some(),
            ItemRef::Record(r) => g.record(r).is_some(),
        };
        lacks.set(lacks.get() || !has);
        Some(it)
    };
    let mut r = Reader {
        bytes: Bytes(bytes),
        told: &mut Told::default(),
        ours: &ours,
        own: None,
        nodes: Vec::new(),
        open: Some(level_blank),
        shares: None,
    };
    let (ts, mut out) = (g.terms(), Vec::<Option<TmId>>::new());
    let mut bad = crate::hashed::Set::new();
    for _ in 0..r.bytes.number::<u32>()? {
        let node = r.node(g)?;
        let t = ts.add(node);
        let mut is_bad = lacks.take();
        ts.each_child(t, &mut |c| is_bad |= bad.contains(&c));
        if is_bad {
            bad.insert(t);
        }
        r.nodes.push(t);
        out.push((!is_bad).then_some(t));
    }
    Some(out)
}

/// The nodes of a tactic's task, as they stand.
pub fn task_nodes(g: &Globals, bytes: &[u8]) -> Option<Vec<TmId>> {
    let mut r = Reader {
        bytes: Bytes(bytes),
        told: &mut Told::default(),
        ours: &|it| Some(it),
        own: None,
        nodes: Vec::new(),
        open: Some(&|k| 65536 + k),
        shares: None,
    };
    for _ in 0..r.bytes.number::<u32>()? {
        let node = r.node(g)?;
        r.nodes.push(g.terms().add(node));
    }
    Some(r.nodes)
}

impl<'a> Reader<'a, '_> {
    pub(crate) fn text(&mut self) -> Option<&'a str> {
        std::str::from_utf8(self.bytes.bytes()?).ok()
    }

    pub(crate) fn list<T>(
        &mut self,
        mut one: impl FnMut(&mut Self) -> Option<T>,
    ) -> Option<Vec<T>> {
        let len: usize = self.bytes.number()?;
        (len <= self.bytes.0.len()).then_some(())?;
        (0..len).map(|_| one(self)).collect()
    }

    fn name(&mut self, ts: &Terms) -> Option<Name> {
        let at: usize = self.bytes.number()?;
        if at == self.told.names.len() {
            let new = ts.name(self.text()?);
            self.told.names.push(new);
        }
        self.told.names.get(at).copied()
    }

    fn level(&mut self) -> Option<Level> {
        let n = self.bytes.number()?;
        let mut params: Vec<(LevelParam, u64)> =
            self.list(|r| Some((LevelParam(r.bytes.number()?), r.bytes.number()?)))?;
        if let Some(blank) = self.open {
            let blanks = params.iter_mut().filter(|it| it.0.0 >= 65536);
            blanks.for_each(|it| it.0.0 = blank(it.0.0 - 65536));
            params.sort();
        }
        Level::from_summands(n, &params)
    }

    fn level_id(&mut self, ts: &Terms) -> Option<LevelId> {
        let at: usize = self.bytes.number()?;
        if at == self.told.levels.len() {
            let new = ts.level(self.level()?);
            self.told.levels.push(new);
        }
        self.told.levels.get(at).copied()
    }

    fn level_args(&mut self, ts: &Terms) -> Option<LevelArgs> {
        let all = self.list(|r| r.level_id(ts))?;
        let kept = (self.shares.as_mut()).map_or(&mut self.told.lists, |it| &mut it.levels);
        Some(kept.get(&all[..]).copied().unwrap_or_else(|| {
            let made = ts.level_args(&all);
            kept.insert(all.into(), made);
            made
        }))
    }

    pub(crate) fn def(&mut self) -> Option<DefId> {
        match (self.ours)(numbered(0, self.bytes.number()?))? {
            ItemRef::Def(d) => Some(d),
            _ => None,
        }
    }

    /// a declaration, and a place in it
    fn data(&mut self) -> Option<(DataId, u32)> {
        let id = self.bytes.number()?;
        let data = match (self.own, (self.ours)(numbered(1, id))) {
            (Some((theirs, ours)), _) if theirs == id => ours,
            (_, Some(ItemRef::Data(x))) => x,
            _ => return None,
        };
        Some((data, self.bytes.number()?))
    }
