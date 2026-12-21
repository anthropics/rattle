// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The grammar of raw terms (raw-terms.md), after antt-judge's load.rs. It can only refuse: no yes rests on it. census.rs reads `Items`.
use kernel::advice::door::Board;
use kernel::advice::{Stop, stop};
use kernel::tag::*;
use kernel::wire::{Body, Con, Node, Part, Tele};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::sync::atomic::{
    AtomicU32,
    Ordering::{Acquire, Release},
};
use std::sync::{Arc, Mutex, OnceLock};

pub type Res<X = ()> = Result<X, u8>;

pub fn want(ok: bool, kind: u8) -> Res {
    ok.then_some(()).ok_or(kind)
}

/// A value for each definition, data declaration and record, for all hands. Few values differ, so each is kept once.
#[derive(Default)]
pub struct PerItem<X> {
    tables: [Board<AtomicU32>; 3],
    values: Board<OnceLock<X>>,
    numbers: Mutex<HashMap<X, u32>>,
}

impl<X: Clone + Eq + Hash> PerItem<X> {
    #[inline(always)]
    pub fn get(&self, table: usize, id: u64) -> Option<&X> {
        self.values
            .get(
                self.tables[table]
                    .get(id)?
                    .load(Acquire)
                    .checked_sub(1)?
                    .into(),
            )?
            .get()
    }

    pub fn set(&self, table: usize, id: u64, x: X) {
        let mut numbers = self.numbers.lock().expect("numbers");
        let next = numbers.len() as u32;
        let n = *numbers.entry(x.clone()).or_insert(next);
        self.values.at(n.into()).get_or_init(|| x);
        self.tables[table].at(id).store(n + 1, Release);
    }
}

/// What the grammar knows of an item.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub enum Item {
    #[default]
    None,
    /// levels, and whether its body is still to come
    Def(u64, bool),
    Symbol,
    Record(u64),
    Data(Arc<Counts>),
}

#[derive(PartialEq, Eq, Hash)]
pub struct Counts {
    levels: u64,
    params: usize,
    sorts: usize,
    /// the number of fields, and whether there are dimensions
    cons: Vec<(usize, bool)>,
}

#[derive(Default)]
pub struct Items {
    all: Arc<PerItem<Item>>,
    /// the data declarations that an item's texts eliminate or have literals of
    pub uses: Arc<PerItem<Arc<[u64]>>>,
    bound: Arc<[OnceLock<u64>; 3]>,
    /// `bound`, as it was at the last `refresh`
    pub sorts: [Option<u64>; 3],
    /// how many parts came on trust
    pub trusted: usize,
}

fn counts(p: &Part, params: &Tele, sorts: &[Tele], cons: &[Con]) -> Item {
    let cons = cons.iter().map(|c| (c.fields.len(), c.dims > 0)).collect();
    Item::Data(Arc::new(Counts {
        levels: p.arity,
        params: params.roots.len(),
        sorts: sorts.len(),
        cons,
    }))
}

impl Items {
    fn get(&self, table: usize, id: u64) -> &Item {
        self.all.get(table, id).unwrap_or(&Item::None)
    }

    /// For a hand, which sees all that is added later.
    pub fn share(&self) -> Items {
        Items {
            all: self.all.clone(),
            uses: self.uses.clone(),
            bound: self.bound.clone(),
            sorts: self.sorts,
            trusted: 0,
        }
    }

    pub fn refresh(&mut self) {
        self.sorts = self.bound.each_ref().map(|it| it.get().copied());
    }

    /// The part's id is free, or names what the part is for.
    pub fn takes(&self, p: &Part) -> Res {
        let free = |table| p.id < 1 << 31 && matches!(self.get(table, p.id), Item::None);
        let ok = match &p.body {
            Body::Def(..) | Body::BuiltIn(_) => free(0),
            Body::Data(..) => free(1),
            Body::Record(..) => free(2),
            Body::Gift(_) | Body::NoGift => matches!(self.get(0, p.id), Item::Def(_, true)),
            Body::Judge(first, kind, _) => {
                *kind < 3 && first.iter().all(|&d| !matches!(self.get(0, d), Item::None))
            }
            Body::BindSort(_) => matches!(self.get(1, p.id), Item::Data(_)),
            Body::BindOp(..) => matches!(self.get(0, p.id), Item::Def(..)),
        };
        want(ok, NO_FRAME)
    }

    pub fn add(&mut self, p: &Part) {
        match &p.body {
            Body::Def(_, 3, ..) => self.all.set(0, p.id, Item::Symbol),
            Body::Def(_, kind, ..) => self.all.set(0, p.id, Item::Def(p.arity, *kind == 4)),
            Body::Data(_, params, sorts, cons) => {
                self.all.set(1, p.id, counts(p, params, sorts, cons))
            }
            Body::Record(..) => self.all.set(2, p.id, Item::Record(p.arity)),
            Body::Gift(_) | Body::NoGift => self.all.set(0, p.id, Item::Def(self.arity(p), false)),
            Body::BindSort(x) => {
                self.sorts[*x as usize] = Some(*self.bound[*x as usize].get_or_init(|| p.id))
            }
            _ => {}
        }
    }

    fn arity(&self, p: &Part) -> u64 {
        match (&p.body, self.get(0, p.id)) {
            (Body::Gift(_) | Body::NoGift, Item::Def(levels, _)) => *levels,
            _ => p.arity,
        }
    }
}

// The places at which text may stand. LINE and SPEC are those of a binder over a term and over the line of a tcoe, FACES of a system
// of terms, INSIDE of what stands under a binder of an extension type.
const T: u16 = 1;
const K: u16 = 2;
const D: u16 = 4;
const N: u16 = 8;
const R: u16 = 16;
const PHI: u16 = 32;
const S: u16 = 64;
const LINE: u16 = 128;
const SPEC: u16 = 256;
const FACES: u16 = 512;
const INSIDE: u16 = 1024;
const TERM: u16 = T | K | D | N;

/// Why text may stand nowhere; the last speaks first.
const WHY: [u8; 10] = [
    ILL_SORTED,
    INVALID_LITERAL,
    CONSTRUCTOR_ARITY,
    EXPECTED_COFIBRATION,
    LEVEL_TOO_LARGE,
    LEVEL_SCOPE,
    LEVEL_ARITY,
    UNKNOWN_DATA,
    UNBOUND_VARIABLE,
    INVALID_SIGNATURE,
];
const MAX_ARGS: u32 = 1 << 12;
/// So many rows of a system are copied without being counted.
const SHORT: usize = 16;
/// A node with more free far variables than this is crowded. antt-judge tells apart 63 near and 128 far ones.
const LISTED: usize = 192;

/// After how many arguments a spine is cut. shape.rs reads a face's application of a sort, a path constructor or a recursive field
/// as one tree, so a data declaration has room for the widest of those.
fn max_args(body: &Body) -> u32 {
    let Body::Data(_, params, sorts, cons) = body else {
        return MAX_ARGS;
    };
    let indices = sorts.iter().map(|s| s.roots.len());
    let paths = cons
        .iter()
        .map(|c| c.fields.len().saturating_add(c.dims as usize));
    let own = indices
        .chain(paths)
        .map(|n| n.saturating_add(params.roots.len()));
    let fields = cons.iter().flat_map(|c| &c.fields).map(|f| f.domains.len());
    own.chain(fields)
        .map(|n| n.try_into().unwrap_or(u32::MAX))
        .fold(MAX_ARGS, u32::max)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Class {
    Term,
    Dim,
    Cof,
    Proof,
}

#[derive(Clone, Copy, Default)]
struct Info {
    /// for each class, which of the innermost 64 variables may not be of it
    not: [u64; 4],
    loose: u32,
    /// 0, or 1 if it names a sort of its own declaration, or 2 + the last own constructor that it names
    own: u32,
    /// how many arguments its tree has; how many a tree with its head may have, if that is an eliminator
    args: u32,
    room: u32,
    places: u16,
    why: u8,
    var: bool,
    /// a variable is of another class than its place asks for
    mixed: bool,
    /// a variable past the 64 occurs in it
    far: bool,
    /// its number, and where its steps end
    at: u32,
    steps: u32,
}

/// How a node with `far` was put together.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Step {
    Begin,
    Has(u32, u16),
    Bind(Class),
}

/// What `mixed_far` keeps from root to root. The tables by node after `same` are filled only for nodes that stand for themselves.
#[derive(Default)]
struct Far {
    /// by list of classes (0: terms alone) and class, the list with that class added
    lists: Vec<[u32; 4]>,
    /// By node, the first that has the same steps, which stands for it: antt-judge has one term for texts that differ in names alone.
    /// Until a node is met under a second key, each stands for itself.
    same: Vec<u32>,
    merged: bool,
    /// by node, how often it is a child, up to 255; 255 for a root of a declaration
    uses: Vec<u8>,
    /// by node, the key under which it was first walked (0: none)
    first: Vec<u32>,
    /// other keys under which crowded nodes were walked
    again: HashSet<(u32, u32)>,
    /// what `count` has not yet charged
    quarters: u64,
    /// By node, its outermost `LISTED + 1` free far variables, outermost first: 16 * index + a bit for each class that it may not have.
    /// Binders take the innermost away, so a shorter set is complete. None: not asked for again, or crowded.
    sets: Vec<Option<Box<[u32]>>>,
    /// how many more variables the sets may hold, and how many they took since the process was asked for room
    room: u64,
    unasked: usize,
}

fn reserved<E>(it: Result<(), E>) {
    it.unwrap_or_else(|_| store::no_room())
}

/// The roots of a declaration. Those of other parts are closed.
fn open_roots(body: &Body) -> Vec<u64> {
    match body {
        Body::Data(_, params, sorts, cons) => {
            let fields = cons.iter().flat_map(|c| &c.fields).flat_map(|f| {
                (f.domains.iter().chain(&f.indices)).chain((!f.recursive).then_some(&f.sort))
            });
            let ends = cons
                .iter()
                .flat_map(|c| c.indices.iter().chain(&c.boundary));
            let teles = [params].into_iter().chain(sorts).flat_map(|t| &t.roots);
            teles.chain(fields).chain(ends).copied().collect()
        }
        Body::Record(_, params, fields) => [&params.roots[..], &fields.roots].concat(),
        _ => Vec::new(),
    }
}

impl Far {
    /// It points the steps at the nodes of `same`.
    fn new(infos: &[Info], mut steps: &mut [Step], merged: bool, room: u64, body: &Body) -> Far {
        let (mut same, mut uses) = (Vec::<u32>::new(), vec![0u8; infos.len()]);
        let (mut seen, mut start) = (HashMap::new(), 0);
        reserved(seen.try_reserve(infos.iter().filter(|it| it.far && merged).count()));
        for it in infos {
            let its = (steps.split_off_mut(..(it.steps - start) as usize)).expect("its steps");
            start = it.steps;
            for step in &mut *its {
                if let Step::Has(k, _) = step {
                    *k = same[*k as usize];
                }
            }
            let key = (&*its, if it.var { it.loose } else { 0 });
            same.push(match it.far && merged {
                true => *seen.entry(key).or_insert(it.at),
                false => it.at,
            });
            for step in key.0.iter().filter(|_| same[it.at as usize] == it.at) {
                if let Step::Has(k, _) = *step {
                    uses[k as usize] = uses[k as usize].saturating_add(1);
                }
            }
        }
        for k in open_roots(body)
            .iter()
            .filter_map(|&k| same.get(k as usize))
        {
            uses[*k as usize] = u8::MAX;
        }
        Far {
            lists: vec![[0; 4]],
            same,
            merged,
            uses,
            first: vec![0; infos.len()],
            room,
            ..Far::default()
        }
    }

    /// Four quarters make a step. antt-judge counts a step for an argument; here its two children cost a quarter each, and testing one at most two.
    fn count(&mut self, left: &Cell<u64>, quarters: usize) {
        self.quarters += quarters as u64;
        charge(left, self.quarters / 4);
        self.quarters %= 4;
    }

    /// The free far variables of node `k`, unless it is crowded. It makes the sets up to that node.
    fn set(
        &mut self,
        infos: &[Info],
        steps: &[Step],
        left: &Cell<u64>,
        k: usize,
    ) -> Option<&[u32]> {
        let mut set = Vec::<u32>::new();
        for at in self.sets.len()..=k {
            let start = at.checked_sub(1).map_or(0, |before| infos[before].steps);
            let stands = self.same[at] as usize == at;
            let steps =
                &steps[start as usize..if stands { infos[at].steps } else { start } as usize];
            for &step in steps {
                match step {
                    Step::Begin => {}
                    Step::Bind(_) => {
                        set.pop_if(|it| *it < 16);
                        set.iter_mut().for_each(|it| *it -= 16);
                    }
                    // (no root reaches an index of more than 28 bits)
                    Step::Has(kid, place) if infos[kid as usize].var => {
                        set.push(
                            classes(place)
                                .iter()
                                .rfold(infos[kid as usize].loose - 1, |it, &may| {
                                    it << 1 | u32::from(!may)
                                }),
                        );
                    }
                    Step::Has(kid, _) => {
                        let its = self.sets[kid as usize].as_deref();
                        set.extend(its.expect("kept for its last use"));
                    }
                }
                self.count(left, set.len() / 32);
                // (this sort is linear on two sorted runs)
                set.sort_by(|a, b| b.cmp(a));
                set.dedup_by(|it, kept| {
                    let same = *it / 16 == *kept / 16;
                    *kept |= if same { *it } else { 0 };
                    same
                });
                set.truncate(LISTED + 1);
            }
            // (the set of a child of this node alone is asked for again only in a repeated walk of the node, or for a closed root with the same steps)
            let settled = set.len() <= LISTED;
            for &step in steps {
                if let Step::Has(kid, _) = step
                    && self.uses[kid as usize] == 1
                {
                    let its = self.sets[kid as usize].take_if(|it| settled || it.len() > LISTED);
                    self.room += its.map_or(0, |it| it.len() as u64);
                }
            }
            let room = self.room.checked_sub(set.len() as u64);
            self.room = room.unwrap_or_else(|| stop(Stop::Limit(0)));
            self.unasked += set.len();
            if self.unasked > 1 << 20 {
                store::want_room(1 << 25);
                self.unasked = 0;
            }
            self.sets.push(Some(set.drain(..).collect()));
        }
        self.sets[k].as_deref().filter(|it| it.len() <= LISTED)
    }
}

struct Taking<'a>(Info, &'a mut Vec<Step>);

impl std::ops::Deref for Taking<'_> {
    type Target = Info;
    fn deref(&self) -> &Info {
        &self.0
    }
}

impl std::ops::DerefMut for Taking<'_> {
    fn deref_mut(&mut self) -> &mut Info {
        &mut self.0
    }
}

/// For each class, whether a variable of it may stand at the place.
#[inline(always)]
fn classes(place: u16) -> [bool; 4] {
    [
        place & TERM != 0,
        place & (R | N) != 0,
        place & (PHI | N) != 0,
        false,
    ]
}

impl Taking<'_> {
    /// Takes in a child that stands at this place.
    #[inline(always)]
    fn has(&mut self, kid: &Info, place: u16) -> bool {
        if kid.far {
            self.1.extend((!self.0.far).then_some(Step::Begin));
            self.1.push(Step::Has(kid.at, place));
            self.far = true;
        }
        for (class, may) in classes(place).into_iter().enumerate() {
            self.not[class] |= if kid.var && may { 0 } else { kid.not[class] };
        }
        (self.loose, self.own, self.why) = (
            self.loose.max(kid.loose),
            self.own.max(kid.own),
            self.why.max(kid.why),
        );
        self.mixed |= kid.mixed;
        kid.places & place != 0
    }

    /// All that it has taken in stands under a variable.
    #[inline(always)]
    fn bind(&mut self, class: Class) {
        if self.far {
            self.1.push(Step::Bind(class));
        }
        self.mixed |= self.not[class as usize] & 1 == 1;
        (self.not, self.loose) = (self.not.map(|x| x >> 1), self.loose.saturating_sub(1));
    }

    #[inline(always)]
    fn under(&mut self, class: Class, kid: &Info, place: u16) -> bool {
        let ok = self.has(kid, place);
        self.bind(class);
        ok
    }
}

impl Info {
    #[inline(always)]
    fn unless(&mut self, fault: Res, places: u16) -> u16 {
        let Err(kind) = fault else { return places };
        self.why = self
            .why
            .max(WHY.iter().position(|&k| k == kind).unwrap_or(0) as u8);
        0
    }
}

fn level(l: &[u64], arity: u64) -> Res {
    want(l.iter().step_by(2).all(|&n| n <= 1 << 24), LEVEL_TOO_LARGE)?;
    want(l.iter().skip(1).step_by(2).all(|&p| p < arity), LEVEL_SCOPE)
}

fn canonical(n: &Node) -> bool {
    let chars =
        || String::from_utf8(n.xs.iter().map(|&x| x as u8).collect()).map(|s| s.chars().count());
    match n.a {
