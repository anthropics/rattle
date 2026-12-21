// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items go to the kernel as a checked file has them, each after those that it names. The session reads texts, and gets what is to be printed.

use crate::files::{in_order, on_threads};
use crate::shown::{Held, with_all_below};
use crate::{Failed, LIMITS, is_under_prim};
use antt_terms::behind::Said;
use antt_terms::data::DataSig;
use antt_terms::error::Part;
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::level::Level;
use antt_terms::prelude::{BUILT_IN, NAMES};
use antt_terms::store::{FixedState, Limits, Resource};
use antt_terms::syntax::Tm;
use antt_terms::{Globals, StackBudget};
use antt_text::door::parts::{self, Part as Came};
use antt_text::door::{Bytes, Kernel, as_held, client::answer, number, numbered, part, put};
use antt_text::items::{itag, rtag};
use antt_text::lexer::{Tok, lex};
use antt_text::names::symbol_parts;
use antt_text::session::MOST_NODES_AS_A_TREE;
use antt_text::straight::{Declared, File, Item, Sends, Target, Told};
use antt_text::words::{in_words, of_rent};
use antt_text::{Item as Read, Session};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasher, RandomState};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::*};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, RwLock};
use std::time::Instant;

/// In the place of an item's number.
const NONE: u32 = u32::MAX;
/// In the place of those that wait for an item.
const STANDS: u32 = u32::MAX;
const FULL: &str = ", or use --kernel proved, which can hold more";
/// The table on the wire, by the tag of a reference.
const TABLES: [u8; 4] = [0, 1, 1, 2];

fn table(it: &Item) -> u8 {
    u8::from(it.kind == itag::DATA) + 2 * u8::from(it.kind == itag::RECORD)
}

/// Of a module or a text: what the names of its items begin with, their bytes and number, and the modules that it imports among those that come with it.
pub type Whole<'a> = (String, &'a [u8], usize, Vec<usize>);

struct Module<'a> {
    file: File<'a>,
    input: usize,
    /// the number of its first item
    first: u32,
    rank: u128,
    /// Of all that [`File::named`] may hold: what goes on the wire, and the number of the item, unless it is the kernel's own.
    targets: Vec<Target>,
    whom: Vec<u32>,
}

/// An item's id on the wire is its number plus [`BUILT_IN`].
#[derive(Default)]
pub struct All<'a> {
    seed: RandomState,
    modules: Vec<Module<'a>>,
    /// For each declared name: its item, its place in [`File::names`], and the earlier entry with the same hash. `by_hash` has the latest.
    names: Vec<[u32; 3]>,
    by_hash: HashMap<u64, u32, FixedState>,
    /// the constructors' places in [`File::names`], by the name's hash and the item
    cons: HashMap<(u64, u32), usize, FixedState>,
    /// of each item: its module, and the seal whose body or only symbol it is
    items: Vec<(u32, u32)>,
    /// how many are built in, once all of those have come, and which of them the others name
    built_in: Option<u32>,
    used: BTreeSet<u32>,
    literals: HashMap<&'static str, u32>,
    /// how many modules the kernel has checked
    checked: usize,
    /// Lists of waiting items, as numbers plus one. For each item: the head of the list that waits for it, and its own link in the list that it is in.
    waiting: Vec<[AtomicU32; 2]>,
    native: Vec<AtomicBool>,
}

/// The items that the session holds, by number, and for some modules the targets with the session's ids.
#[derive(Default)]
pub struct Here {
    items: HashMap<u32, (ItemRef, Option<DataSig>)>,
    targets: HashMap<usize, Vec<Target>>,
}

/// Why the kernel has not taken all.
pub enum Fell {
    /// A check asked for a body that was held back.
    Opened,
    /// The process had no more memory, which fewer threads may leave; and what to say.
    Crowded(Failed),
    /// What to say if no better words are found.
    Said(Failed),
    /// The kernel's tables are full, as a session's would be; and what to say.
    Full(Failed),
}

impl Fell {
    pub fn unread() -> Fell {
        let why = "these inputs can't be checked as they are written, though a second check in order found no fault. If antt wrote them, please report a bug";
        Fell::Said((1, why.into()))
    }
}

/// The bodies that met a limit of their own task: the input, and what was said.
type Met = BTreeSet<(usize, String)>;

#[derive(Default)]
struct Work {
    ready: Vec<u32>,
    runs: Vec<(u32, u32)>,
    /// Bodies for the proved kernel. It keeps them, and counts what they name among the reads of later checks; so they go after all else, the newest first.
    owed: Vec<u32>,
    /// how many items are not done
    left: usize,
    idle: usize,
    threads: usize,
    fell: Option<Fell>,
    met: Met,
    /// the bodies that wait to the end
    last: HashSet<u32>,
}

/// The name of the item that a thread is checking (empty if none), and since when.
type Hand = Arc<Mutex<(String, Instant)>>;

/// What can be told if the process is stopped: what its threads are checking, and what was said of the bodies that met a limit.
#[derive(Default)]
pub struct Busy(Mutex<(Vec<Hand>, BTreeSet<String>)>);

fn locked<T>(it: &Mutex<T>) -> MutexGuard<'_, T> {
    it.lock().unwrap_or_else(|it| it.into_inner())
}

impl Busy {
    pub fn clear(&self) {
        *locked(&self.0) = Default::default();
    }

    /// The items with their seconds, the longest first; and what was said.
    pub fn now(&self) -> (Vec<(u64, String)>, BTreeSet<String>) {
        let (hands, met) = locked(&self.0).clone();
        let hands = hands.iter().map(|it| locked(it).clone());
        let mut hands = Vec::from_iter(hands.map(|it| (it.1.elapsed().as_secs(), it.0)));
        hands.retain(|it| !it.1.is_empty());
        hands.sort_by(|a, b| b.cmp(a));
        (hands, met)
    }
}

pub struct How<'k> {
    pub busy: &'k Busy,
    pub kernel: &'k dyn Kernel,
    /// it is the proved one, which takes nothing on trust
    pub whole: bool,
    pub limits: Limits,
    pub threads: usize,
    /// the bodies of seals that nothing seems to open come after their types, and those that are too large to print at the end
    pub later: bool,
    pub last: bool,
}

impl<'a> All<'a> {
    fn item(&self, who: u32) -> (&Module<'a>, &Item) {
        let m = &self.modules[self.items[who as usize].0 as usize];
        (m, &m.file.items[(who - m.first) as usize])
    }

    fn id(&self, who: u32) -> ItemRef {
        numbered(table(self.item(who).1), who + BUILT_IN)
    }

    fn who(&self, it: ItemRef) -> Option<u32> {
        number(it).1.checked_sub(BUILT_IN)
    }

    /// The items that it names, but for the kernel's own.
    fn named(&self, who: u32) -> impl Iterator<Item = u32> {
        let (m, it) = self.item(who);
        let all = m.file.named[it.named.clone()].iter();
        all.map(|&it| m.whom[it as usize]).filter(|&it| it != NONE)
    }

    /// Those that declare this name.
    fn declare(&self, name: &str) -> impl Iterator<Item = (u32, Declared)> {
        let last = self.by_hash.get(&self.seed.hash_one(name));
        let at = |k: u32| self.names.get(k as usize);
        let all = std::iter::successors(last.and_then(|&it| at(it)), move |it| at(it[2]));
        all.filter_map(move |&[who, at, _]| {
            let (its, what) = self.item(who).0.file.names[at as usize];
            (its == name).then_some((who, what))
        })
    }

    /// The item of this name, if it is no constructor's.
    fn find(&self, name: &str) -> Option<(u32, Declared)> {
        (self.declare(name).next()).filter(|it| !matches!(it.1, Declared::Con(..)))
    }

    /// Ends the built-in items. `None` if what the kernel got of them differs from what the session holds.
    pub fn inputs_begin(&mut self, g: &mut Globals, here: &mut Here) -> Option<()> {
        let all = (0..self.items.len() as u32).map(|it| (it, Some(Sends::Whole(0))));
        self.bring(g, here, &Vec::from_iter(all))?;
        self.built_in = Some(self.items.len() as u32);
        Some(())
    }

    /// The modules of one input, by its number.
    pub fn add(&mut self, threads: usize, input: usize, all: &[Whole<'a>]) -> Option<()> {
        let (from, is_built_in) = (self.modules.len(), self.built_in.is_none());
        let read = on_threads(threads, all, |(under, items, count, _)| {
            let file = File::read(items).filter(|file| file.items.len() == *count)?;
            let fits = |name: &str| name.starts_with(under) && is_under_prim(name) == is_built_in;
            let apart = |k| {
                let all = file.level_names(k)?;
                (BTreeSet::from_iter(&all).len() == all.len()).then_some(())
            };
            (0..*count).try_for_each(apart)?;
            let hash = |it: &(&str, _)| fits(it.0).then(|| self.seed.hash_one(it.0));
            let hashes = file.names.iter().map(hash).collect::<Option<Vec<_>>>()?;
            Some((file, hashes))
        });
        (self.by_hash).reserve(read.iter().flatten().map(|it| it.1.len()).sum());
        for (it, whole) in read.into_iter().zip(all) {
            let ((file, hashes), first) = (it?, self.items.len() as u32);
            let module = self.modules.len();
            self.items
                .resize(first as usize + whole.2, (module as u32, NONE));
            let (rank, targets, whom) = Default::default();
            (self.modules).push(Module {
                file,
                input,
                first,
                rank,
                targets,
                whom,
            });
            let file = &self.modules[module].file;
            for (it, who) in file.items.iter().zip(first..) {
                for at in it.names.clone() {
                    let before = self.by_hash.insert(hashes[at], self.names.len() as u32);
                    // a name is declared once, but that constructors of two declarations may share one
                    if let Some([other, its, _]) = before.map(|it| self.names[it as usize]) {
                        let both = [file.names[at], self.item(other).0.file.names[its as usize]];
                        let cons = both.iter().all(|it| matches!(it.1, Declared::Con(..)));
                        (cons && other != who && both[0].0 == both[1].0).then_some(())?;
                    }
                    self.names.push([who, at as u32, before.unwrap_or(NONE)]);
                    if let Declared::Con(..) = file.names[at].1 {
                        self.cons.insert((hashes[at], who), at);
                    }
                }
            }
        }
        let found = on_threads(threads, &self.modules[from..], |m| self.resolve(m));
        let (mut named, mut below) = (Vec::new(), Vec::new());
        for ((it, m), whole) in found.into_iter().zip(from..).zip(all) {
            let (its, owners, used);
            let m = &mut self.modules[m];
            (m.targets, m.whom, its, owners, used) = it?;
            (self.items[m.first as usize..].iter_mut().zip(owners)).for_each(|(it, of)| it.1 = of);
            self.used.extend(used);
            let here = its.iter().filter_map(|it| it.checked_sub(from));
            let here = BTreeSet::from_iter(here.chain(whole.3.iter().copied()));
            below.push(Vec::from_iter(here));
            named.push(its);
        }
        for ((_, k), at) in in_order(&below).into_iter().zip(from..) {
            self.modules[from + k].rank = (at as u128) << 64;
        }
        let rank = |k: usize| self.modules[k].rank;
        let earlier = |(its, k): (&Vec<_>, _)| its.iter().all(|&it| rank(it) < rank(k));
        named.iter().zip(from..).all(earlier).then_some(())
    }

    #[expect(clippy::type_complexity, reason = "the parts of a module")]
    fn resolve(
        &self,
        m: &Module<'a>,
    ) -> Option<(Vec<Target>, Vec<u32>, Vec<usize>, Vec<u32>, BTreeSet<u32>)> {
        let (file, own) = (&m.file, m.first..m.first + m.file.items.len() as u32);
        let string = |k: u32| file.strings.get(k as usize).copied();
        let each = |&(tag, a, b): &(u8, u32, u32)| {
            let (tag, who, place) = if tag >= rtag::LOCAL_DEF {
                file.items.get(a as usize)?;
                (tag - rtag::LOCAL_DEF, m.first + a, b)
            } else if let Some(k) = NAMES.iter().position(|it| Some(*it) == string(a)) {
                return (tag == rtag::EXT_DEF).then_some(((tag, k as u32, 0), NONE));
            } else {
                let (who, what) = self.find(string(a)?).filter(|it| !own.contains(&it.0))?;
                let place = match (tag, what) {
                    (rtag::EXT_SORT, Declared::Sort(k)) => k,
                    (rtag::EXT_CON, Declared::Sort(sort)) => {
                        let at = *self.cons.get(&(self.seed.hash_one(string(b)?), who))?;
                        match self.item(who).0.file.names[at] {
                            (it, Declared::Con(of, k)) if of == sort && it == string(b)? => k,
                            _ => return None,
                        }
                    }
                    _ => 0,
                };
                (tag, who, place)
            };
            let fits = table(self.item(who).1) == TABLES[tag as usize];
            fits.then_some(((tag, who + BUILT_IN, place), who))
        };
        let (mut targets, mut whom): (Vec<_>, Vec<_>) =
            file.refs.iter().map(each).collect::<Option<_>>()?;
        let below = whom.iter().filter(|it| **it != NONE && !own.contains(it));
        let below = BTreeSet::from_iter(below.map(|&it| self.items[it as usize].0 as usize));
        whom.extend((file.strings.iter()).map(|it| *self.literals.get(it).unwrap_or(&NONE)));
        let sorts = whom[targets.len()..]
            .iter()
            .map(|it| it.saturating_add(BUILT_IN));
        targets.extend(sorts.map(|it| (rtag::EXT_SORT, it, 0)));
        let (mut owners, mut used) = (Vec::new(), BTreeSet::new());
        for (it, who) in file.items.iter().zip(m.first..) {
            for &at in &file.named[it.named.clone()] {
                let (id, named) = (targets[at as usize].1, whom[at as usize]);
                used.extend(self.built_in.filter(|it| named < *it).map(|_| named));
                let later = named > who || named == who && it.kind != itag::DATA;
                (id != NONE && !(own.contains(&named) && later)).then_some(())?;
            }
            let name = file.names[it.names.start].0;
            let parts = (it.kind == itag::SYMBOL).then(|| symbol_parts(name));
            let only = parts.flatten().filter(|it| it.1.len() == 1);
            let only = only.map(|(home, own)| [home, own[0]].concat());
            let of = match it.kind {
                itag::DEF => name.strip_suffix(".@unfolding"),
                _ => only.as_deref(),
            };
            owners.push((of.and_then(|it| self.find(it))).map_or(NONE, |it| it.0));
        }
        Some((targets, whom, below.into_iter().collect(), owners, used))
    }

    /// What the session lacks to read or write these names: the items that declare them, each declaration after what it names.
    fn for_names(&self, here: &Here, names: BTreeSet<&str>) -> Vec<(u32, Option<Sends>)> {
        let named = names.into_iter().flat_map(|it| self.declare(it));
        let mut work = Vec::from_iter(named.map(|it| (it.0, false)));
        let (mut met, mut all) = (HashSet::new(), Vec::new());
        while let Some((who, below_it_done)) = work.pop() {
            if below_it_done || table(self.item(who).1) == 0 {
                all.push((who, None));
            } else if !here.items.contains_key(&who) && met.insert(who) {
                work.push((who, true));
                work.extend(self.named(who).map(|it| (it, false)));
            }
        }
        all
    }

    /// The items of a text, as a file has them, and their number. The session keeps them.
    pub fn encoded(
        &self,
        g: &mut Globals,
        here: &mut Here,
        text: &str,
    ) -> Option<(Vec<u8>, usize)> {
        let words = lex(text, 0, text.len()).ok()?;
        let words = words.iter().filter_map(|it| match &it.0 {
            Tok::Ident(it) | Tok::Marked(it, _) | Tok::Proj(it) => Some(&**it),
            _ => None,
        });
        let named = self.for_names(here, words.collect());
        self.bring(g, here, &named)?;
        let mut s = Session::on_globals(g);
        s.load(text).ok()?;
        let items = Vec::from_iter(s.items().iter().map(|it| match *it {
            Read::Def(d) => (ItemRef::Def(d), None),
            Read::Data(x) => (ItemRef::Data(x), s.data_sig(x).cloned()),
            Read::Record(r) => (ItemRef::Record(r), None),
        }));
        let ids = Vec::from_iter(items.iter().map(|it| it.0));
        (here.items).extend((self.items.len() as u32..).zip(items));
        let bytes = antt_text::binary::encode(s.globals(), &ids, &|x| s.data_sig(x).cloned());
        Some((bytes.ok()?, ids.len()))
    }

    /// Puts these into the session, which checks nothing, in this order. With nothing to send, a definition comes by its name and levels alone.
    /// What the session has read, or holds as built in, is written again and must be what is sent.
    fn bring(&self, g: &mut Globals, here: &mut Here, all: &[(u32, Option<Sends>)]) -> Option<()> {
        let (mut prepared, mut sent) = (Vec::new(), Vec::new());
        for &(who, sends) in all {
            let ((m, it), at) = (self.item(who), self.items[who as usize].0 as usize);
            let (k, names) = ((who - m.first) as usize, &m.file.names[it.names.clone()]);
            let (name, held, mut kept) = (names[0].0, here.items.contains_key(&who), None);
            if held && (sends.is_none() || self.built_in.is_some()) {
                continue;
            }
            if sends.is_none() && table(it) == 0 {
                let ts = g.terms();
                let (top, ty) = (Tm::CofTop, Tm::Type(ts.level(Level::constant(0))));
                let (top, ty) = (ts.add(top), ts.add(ty));
                prepared.push(PreparedItem::Def(match it.kind {
                    itag::SYMBOL => g.prepare_symbol(name, top),
                    _ => g.prepare_assumed_definition(name, &m.file.level_names(k)?, ty),
                }));
            } else {
                let own = g.next_data_id();
                (here.items.entry(who)).or_insert((ItemRef::Data(own), None));
                let targets = here.targets.entry(at).or_insert_with(|| m.targets.clone());
                for &at in &m.file.named[it.named.clone()] {
                    if m.whom[at as usize] != NONE {
                        let its = here.items.get(&m.whom[at as usize]);
                        targets[at as usize].1 = its.map_or(NONE, |it| number(it.0).1);
                    }
                }
                let mut out = vec![part::DEF + table(it)];
                put(&mut out, own.0);
                let (from, told) = (out.len(), &mut Told::default());
                let sends = sends.unwrap_or(Sends::Whole(0));
                (m.file).write((at, k), sends, targets, (told, false), &mut out)?;
                sent.push((who, out[from..].to_vec()));
                if held {
                    let (it, sig) = &here.items[&who];
                    let sorts = sig
                        .iter()
                        .flat_map(|it| &it.sorts)
                        .skip(1)
                        .map(|it| &*it.name);
                    let cons = sig.iter().flat_map(|it| &it.cons).map(|it| &*it.name);
                    let its = [g.name(*it)].into_iter().chain(sorts).chain(cons);
                    its.eq(names.iter().map(|it| it.0)).then_some(())?;
                    continue;
                }
                prepared.push(match parts::read(g, &out, name, None, &mut Vec::new())? {
                    Came::Def {
                        levels,
                        kind,
