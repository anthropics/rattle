// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a task leaves in the session's term arena, cut down to what its result reaches.
//!
//! A task writes far more nodes than its result keeps
//! (as measured).
//!
//! So a task builds in the arena's scratch region (`Terms::scratch`).
//! No item can be admitted while a task runs:
//! the task borrows the kernel's tables and a front door needs them exclusively. So every handle that
//! outlives the task is in the value it returned. [`keep_only`] seals the region, adds copies of what
//! those handles reach to the session's final tables, and rewrites them; the rest goes with the
//! region. Equal nodes of one term get one copy. A handle that some [`Handles`] forgot names nothing afterward, and every use of it in the same
//! arena is refused in words, in every build. In another thread's arena it may name another term.
//!
//! This uses the kernel's public interface only. What it keeps is what a telling shows, and goes to no
//! front door. Against mistakes every build holds each copy to its
//! original, form and children (the end of `copy_out`), and an AUDITED build ([`AUDITED`]: what `cargo test`
//! runs) also compares every kept root as a tree before and after.

use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::{Map, Set};
use antt_terms::Globals;
use antt_terms::store::{Resource, ResourceLimitExceeded};
use antt_terms::syntax::{
    ArenaFull, ArenaTable, Args, Fields, LevelArgs, ScratchRegion, Terms, Tm, TmId, with_its_parts,
};
use std::hash::{Hash, Hasher};

/// Whether the pass checks its own work as it runs. The check gives no memory back and costs time.
const AUDITED: bool = cfg!(debug_assertions);

/// A value that holds term handles. An implementation names every field of its type (no `..`), so
/// that a field added later has to be looked at here.
pub(crate) trait Handles {
    /// Calls `f` on every handle whose term must survive.
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId));
    /// Rewrites what is only KEYED on handles and keeps nothing alive. `moved` answers `None` for a
    /// term that did not survive.
    fn rekey(&mut self, _moved: &dyn Fn(TmId) -> Option<TmId>) {}
}

/// Keep, of what was written in `scratch`, what `held`'s handles reach, and rewrite `held`. Equal
/// nodes that the same handle is the first to reach become one, but for [`bodies_of_motives`]. Those
/// of two handles stay two. No table outlives the call, and a node older than the task counts by its
/// handle.
///
/// A task calls it as the last thing it does.
///
/// # Panics
/// With the arena's resource-limit payload if a table has no room for the copies, before any is
/// written, which the task's own catch turns into the task's refusal. (If the operating system will
/// not commit more of a table's reservation half-way, the copies made by then stay.)
pub(crate) fn keep_only(globals: &Globals, scratch: ScratchRegion<'_>, held: &mut dyn Handles) {
    keep_only_audited(globals, scratch, held, AUDITED);
}

/// [`keep_only`]; with `audit`, the roots are compared as trees before and after.
fn keep_only_audited(
    globals: &Globals,
    scratch: ScratchRegion<'_>,
    held: &mut dyn Handles,
    audit: bool,
) {
    let trees_before = audit.then(|| root_trees(globals, held));
    copy_out(globals, &scratch, held);
    drop(scratch);
    assert!(
        trees_before.is_none_or(|before| before == root_trees(globals, held)),
        "a term changed while it was copied out of the term arena's scratch region: a bug in antt, \
         please report it"
    );
}

/// Whether `t` is a scratch handle.
fn is_scratch(t: TmId) -> bool {
    t.index() >= antt_terms::syntax::SCRATCH
}

/// The runs of one kind in [`copy_out`]. Those that hold the same become one. Until the copies are written, each old node or run has a STAND-IN:
/// an earlier equal one, or itself.
struct Runs<T, R> {
    /// the first run met with each content, by the stand-ins of its entries
    first: Map<Vec<T>, R>,
    /// how many entries the scratch runs have, a run counted for each node that names it
    met: usize,
    /// the scratch runs of `first`, each with its final copy
    copies: Map<R, R>,
    /// a buffer
    entries: Vec<T>,
    /// the last answers for runs of no entry or one
    last: [Option<(Option<T>, R)>; 4],
}

impl<T: Copy + Eq + Hash, R: Copy + Eq + Hash> Runs<T, R> {
    fn new() -> Self {
        let (first, met, copies, entries) = Default::default();
        Runs {
            first,
            met,
            copies,
            entries,
            last: [None; 4],
        }
    }

    /// What stands for `r`, given what stands for its entries: the first run met that holds the same.
    /// (A final run is not written again. It counts by what it holds: which items share a run turns on how they came into the session.)
    fn stand_in(&mut self, (r, scratch): (R, bool), entries: impl Iterator<Item = T>) -> R {
        self.entries.clear();
        self.entries.extend(entries);
        let run = &self.entries[..];
        self.met += if scratch { run.len() } else { 0 };
        let short = (run.len() < 2).then(|| run.first().copied());
        if let Some(it) = (self.last.iter().flatten()).find(|it| Some(it.0) == short) {
            return it.1;
        }
        if let Some(one) = self.first.get(run) {
            if let Some(short) = short {
                self.last.rotate_right(1);
                self.last[0] = Some((short, *one));
            }
            return *one;
        }
        self.first.insert(run.to_vec(), r);
        r
    }

    /// The copy of `r`, a scratch run that stands for itself, given the copies of its entries.
    fn copy(&mut self, r: R, entries: impl Iterator<Item = T>, write: impl Fn(&[T]) -> R) -> R {
        *(self.copies.entry(r)).or_insert_with(|| write(&Vec::from_iter(entries)))
    }
}

/// Copies of the nodes that `roots` reach among the final nodes from `first` on, added now. So a task builds on what an earlier one kept as on nodes of its own.
/// No step is counted. `news`: the copies that have been made, by their nodes; those are not made again.
pub(crate) fn copied_in(
    ts: &Terms,
    first: u32,
    roots: &[TmId],
    news: &mut Map<TmId, TmId>,
) -> Vec<TmId> {
    copies_of(ts, &to_copy_in(ts, first, roots, news), roots, news)
}

/// The nodes that [`copied_in`] copies, oldest first.
pub(crate) fn to_copy_in(
    ts: &Terms,
    first: u32,
    roots: &[TmId],
    news: &Map<TmId, TmId>,
) -> Vec<TmId> {
    let (mut olds, mut met, mut todo) = (Vec::new(), Set::new(), roots.to_vec());
    while let Some(t) = todo.pop() {
        // (no need to look below a node that is left out: its parts are older than `first` too, or were copied before it)
        if t.index() >= first && !news.contains_key(&t) && met.insert(t) {
            olds.push(t);
            ts.each_child(t, &mut |part| todo.push(part));
        }
    }
    olds.sort_unstable_by_key(|t| t.index());
    olds
}

/// [`copied_in`], given [`to_copy_in`].
pub(crate) fn copies_of(
    ts: &Terms,
    olds: &[TmId],
    roots: &[TmId],
    news: &mut Map<TmId, TmId>,
) -> Vec<TmId> {
    for &old in olds {
        news.insert(old, copy_of(ts, old, news));
    }
    (roots.iter().map(|t| news.get(t).copied().unwrap_or(*t))).collect()
}

/// A copy of the node `old`, over the copies of its parts that `news` has.
fn copy_of(ts: &Terms, old: TmId, news: &Map<TmId, TmId>) -> TmId {
    let tm = |t: TmId| news.get(&t).copied().unwrap_or(t);
    let a = |r: Args| ts.args(&ts.arg_vec(r).into_iter().map(tm).collect::<Vec<_>>());
    let fs = |r: Fields| {
        let field = |i| (ts.field(r, i).0, tm(ts.field(r, i).1));
        ts.fields(&(0..r.len()).map(field).collect::<Vec<_>>())
    };
    ts.add(with_its_parts(ts.get(old), &tm, (a, fs, |r| r)))
}

/// The most entries that copies of `olds` can take in the tables of nodes, fields, level arguments, arguments.
fn room_for_copies(ts: &Terms, olds: &[TmId]) -> [usize; 4] {
    fn once<R: Copy + Eq + Hash>(met: &mut (Set<R>, usize), r: R, scratch: bool, len: usize) -> R {
        met.1 += if scratch && met.0.insert(r) { len } else { 0 };
        r
    }
    let (mut args, mut fields, mut levels) = Default::default();
    for &old in olds {
        let a = |r: Args| once(&mut args, r, r.is_scratch(), r.len());
        let fs = |r: Fields| once(&mut fields, r, r.is_scratch(), r.len());
        let ls = |r: LevelArgs| once(&mut levels, r, r.is_scratch(), r.len());
        with_its_parts(ts.get(old), &|t| t, (a, fs, ls));
    }
    [olds.len(), fields.1, levels.1, args.1]
}

/// Seal `scratch`, add copies of what `held`'s handles reach in it to `ts`'s final tables, oldest
/// first, and rewrite `held`.
fn copy_out(globals: &Globals, scratch: &ScratchRegion<'_>, held: &mut dyn Handles) {
    let ts = globals.terms();
    // a scratch term's place among those written (a handle of a region that is gone has none, and the
    // arena's own words say so)
    let row = |t: TmId| {
        ts.written_index(t)
            .unwrap_or_else(|| panic!("{:?}", ts.get(t)))
    };
    // which of them are reached, a bit for each that was written
    let mut kept = vec![0u64; ts.nodes_written().div_ceil(64)];
    let (mut met, mut roots): (Vec<(TmId, u32)>, Vec<TmId>) = (Vec::new(), Vec::new());
    let (mut args, mut fields, mut levels) = (Runs::new(), Runs::new(), Runs::new());
    held.each_handle(&mut |t| roots.push(*t));
    // (`met` has each node with the number of the first handle that reaches it)
    let (mut all_new, mut an_eliminator, mut todo) = (true, false, Vec::new());
    for (&handle, root) in roots.iter().zip(0..) {
        todo.push(handle);
        while let Some(t) = todo.pop() {
            match is_scratch(t).then(|| row(t)) {
                Some(k) if kept[k / 64] >> (k % 64) & 1 == 0 => {
                    kept[k / 64] |= 1 << (k % 64);
                    met.push((t, root));
                    ts.each_child(t, &mut |c| todo.push(c));
                    an_eliminator |= matches!(ts.get(t), Tm::Elim(..));
                }
                Some(_) => {}
                None => all_new = false,
            }
        }
    }
    // no room for them all: the arena's own refusal, raised before anything is written, so that one
    // declaration too large for the arena does not fill it for those that follow
    let cap = ts.shared().capacity();
    let tables = [
        (ArenaTable::Nodes, cap.nodes),
        (ArenaTable::Fields, cap.runs),
        (ArenaTable::LevelArgs, cap.runs),
        (ArenaTable::Args, cap.runs),
    ];
    let full = |need: [usize; 4]| {
        let mut asked = tables.into_iter().zip(ts.final_lengths()).zip(need);
        (asked.find(|(((_, room), have), need)| have + need > *room)).map(|it| it.0.0)
    };
    let refuse_if_full = |need| {
        if let Some((table, room)) = full(need) {
            std::panic::panic_any(ResourceLimitExceeded {
                resource: Resource::TermArena(ArenaFull::Table {
                    table,
                    entries: room as u64,
                }),
                bytes: 0,
                limit: cap.nodes as u64,
                steps: 0,
            });
        }
    };
    refuse_if_full([met.len(), 0, 0, 0]);
    // oldest first, which is children first: a node's place is how many older ones are reached
    let mut before = Vec::with_capacity(kept.len());
    kept.iter().fold(0, |so_far, bits| {
        before.push(so_far);
        so_far + bits.count_ones()
    });
    let place_of_row = |k: usize| {
        let (bits, bit) = (kept[k / 64], 1u64 << (k % 64));
        (bits & bit != 0).then(|| (before[k / 64] + (bits & (bit - 1)).count_ones()) as usize)
    };
    let (mut olds, mut reached_from) = (
        Vec::from_iter(met.iter().map(|it| it.0)),
        vec![0; met.len()],
    );
    for (t, root) in met {
        let at = place_of_row(row(t)).expect("it was reached");
        (olds[at], reached_from[at]) = (t, root);
    }
    // (a motive needs an eliminator, which is among these nodes unless an older node is reached)
    let apart = match an_eliminator || !all_new {
        true => bodies_of_motives(globals, &olds),
        false => Set::new(),
    };
    let kept_place = |t: TmId| {
        place_of_row(row(t)).unwrap_or_else(|| {
            panic!(
                "a term that is kept in the term arena names one that is not ({t:?}): a bug in antt's \
                 elaborator (evacuate.rs), please report it"
            )
        })
    };
    // What to write is settled before the turn, since other threads wait during it. Until then `news` holds each old node's stand-in ([`Runs`]).
    // First the equal nodes that one handle reached first are made one. `firsts` has the first of each kind with its place. Its children and levels are stand-ins; its run of terms or fields is still the old one.
    let mut news: Vec<TmId> = Vec::with_capacity(olds.len());
    let mut firsts: Vec<(u32, Tm)> = Vec::new();
    // (open addressing: 0 for a free slot, or 1 + a place in `firsts`)
    let mut table = vec![0u32; (2 * olds.len()).next_power_of_two()];
    let mut stays = vec![false; olds.len()];
    for &t in apart.sorted() {
        if let Some(at) = ts.written_index(t).and_then(place_of_row) {
            stays[at] = true;
        }
    }
    let none = (ts.args(&[]), ts.fields(&[]));
    let form = |node| with_its_parts(node, &|t| t, (|_| none.0, |_| none.1, |r| r));
    for (at, (&old, &root)) in olds.iter().zip(&reached_from).enumerate() {
        let tm = |t: TmId| match is_scratch(t) {
            true => news[kept_place(t)],
            false => t,
        };
        let mut sum = antt_terms::store::FixedHasher::default();
        let ls = |r: LevelArgs| {
            let entries = (0..r.len()).map(|i| ts.level_arg_id(r, i));
            levels.stand_in((r, r.is_scratch()), entries)
        };
        let node = with_its_parts(ts.get(old), &tm, (|r| r, |r| r, ls));
        let (run, fields_run) = runs_of(node);
        let entries = |r: Args| (0..r.len()).map(move |i| tm(ts.arg(r, i)));
        let named = |r: Fields| (0..r.len()).map(move |i| (ts.field(r, i).0, tm(ts.field(r, i).1)));
        (root, form(node)).hash(&mut sum);
        if let Some(r) = run {
            args.met += if r.is_scratch() { r.len() } else { 0 };
            entries(r).for_each(|it| it.hash(&mut sum));
        } else if let Some(r) = fields_run {
            fields.met += if r.is_scratch() { r.len() } else { 0 };
            named(r).for_each(|it| it.hash(&mut sum));
        }
        let same = |(its, other): (u32, Tm)| {
            reached_from[its as usize] == root
                && form(other) == form(node)
                && run.is_none_or(|r| entries(r).eq(entries(runs_of(other).0.expect("one form"))))
                && fields_run
                    .is_none_or(|r| named(r).eq(named(runs_of(other).1.expect("one form"))))
        };
        let stays = stays[at];
        let mut slot = (sum.finish() >> 32) as usize & (table.len() - 1);
        let one = loop {
            match table[slot].checked_sub(1) {
                _ if stays => break None,
                None => {
                    table[slot] = firsts.len() as u32 + 1;
                    break None;
                }
                Some(k) if same(firsts[k as usize]) => {
                    break Some(olds[firsts[k as usize].0 as usize]);
                }
                Some(_) => slot = (slot + 1) & (table.len() - 1),
            }
        };
        if one.is_none() {
            firsts.push((at as u32, node));
        }
        news.push(one.unwrap_or(old));
    }
    drop(table);
    // the nodes that are their own stand-ins, in order, with their places
    let mut to_write: Vec<(u32, Tm)> = Vec::with_capacity(firsts.len());
    // (counted above for every old node; the loop below must not count again)
    let counted = (args.met, fields.met);
    for (at, node) in firsts {
        let tm = |t: TmId| match is_scratch(t) {
            true => news[kept_place(t)],
            false => t,
        };
        // (a run's entry is an old node, whose stand-in may have one of its own by now)
        let entry = |t: TmId| match is_scratch(t) {
            true => tm(news[kept_place(t)]),
            false => t,
        };
        let a = |r: Args| {
            let entries = (0..r.len()).map(|i| entry(ts.arg(r, i)));
            args.stand_in((r, r.is_scratch()), entries)
        };
        let fs = |r: Fields| {
            let field = |i| (ts.field(r, i).0, entry(ts.field(r, i).1));
            fields.stand_in((r, r.is_scratch()), (0..r.len()).map(field))
        };
        to_write.push((at, with_its_parts(node, &tm, (a, fs, |r| r))));
    }
    (args.met, fields.met) = counted;
    // (this counts a run for each node that names it; if that does not fit, each run is counted once, and that count decides)
    let mut need = [olds.len(), fields.met, levels.met, args.met];
    if full(need).is_some() {
        need = room_for_copies(ts, &olds);
        refuse_if_full(need);
    }
    let turn = ts.one_turn();
    scratch.seal();
    let start = ts.final_lengths();
    for (at, node) in &mut to_write {
        // (`copy` takes a stand-in; a run's entry is an old node, so `entry` goes to its stand-in first)
        let copy = |t: TmId| {
            if is_scratch(t) {
                news[kept_place(t)]
            } else {
                t
            }
        };
        let entry = |t: TmId| copy(copy(t));
        let a = |r: Args| match r.is_scratch() {
            true => args.copy(r, (0..r.len()).map(|i| entry(ts.arg(r, i))), |it| {
                ts.args(it)
            }),
            false => r,
        };
        let fs = |r: Fields| {
            let field = |i| (ts.field(r, i).0, entry(ts.field(r, i).1));
            match r.is_scratch() {
                true => fields.copy(r, (0..r.len()).map(field), |it| ts.fields(it)),
                false => r,
            }
        };
        let ls = |r: LevelArgs| {
            let level = |i| ts.level_arg_id(r, i);
            match r.is_scratch() {
                true => levels.copy(r, (0..r.len()).map(level), |it| ts.level_args(it)),
                false => r,
            }
        };
        *node = with_its_parts(*node, &copy, (a, fs, ls));
        #[cfg(test)]
        {
            *node = tests::spoiled(*node);
        }
        news[*at as usize] = ts.add(*node);
    }
    // (the room was asked for by these counts, before anything was written)
    assert!(
        (0..4).all(|k| ts.final_lengths()[k] <= start[k] + need[k]),
        "the copy out of the term arena's scratch region wrote more entries than were counted for \
         it: a bug in antt's elaborator (evacuate.rs), please report it"
    );
    drop(turn);
    for at in 0..news.len() {
        if is_scratch(news[at]) {
            news[at] = news[kept_place(news[at])];
        }
    }
    let moved = |t: TmId| {
        if !is_scratch(t) {
            return Some(t);
        }
        Some(news[place_of_row(ts.written_index(t)?)?])
    };
    // Each copy is held to its original, in every build, by a reading other than the one that made it
    // (`Terms::each_child`): it has the original's form, and its children are the original's, a scratch
    // child replaced by the copy that stands at that child's own place in `olds`. So, oldest first, each
    // copy is its original's tree but for what is no handle. That is not compared: an arm above moves a
    // name or a reference as it found it, having no other of that type in hand, and `fs` and `ls` copy a
    // run's field names and levels entry by entry, in order.
    let copy_of = |t: TmId| {
        if !is_scratch(t) {
            return Some(t);
        }
        let place = place_of_row(row(t))?;
        (olds.get(place) == Some(&t)).then(|| news[place])
    };
    let mut children = Vec::new();
    for (&old, &new) in olds.iter().zip(&news) {
        children.clear();
        ts.each_child(old, &mut |c| children.push(c));
        let mut left = children.iter();
        let mut alike =
            std::mem::discriminant(&ts.get(old)) == std::mem::discriminant(&ts.get(new));
        ts.each_child(new, &mut |c| {
            alike &= left.next().is_some_and(|&was| copy_of(was) == Some(c))
        });
        assert!(
            alike && left.next().is_none(),
            "a term changed while it was copied out of the term arena's scratch region ({old:?}): a bug \
             in antt's elaborator (evacuate.rs), please report it"
        );
    }
    // (and the handles rewritten are those that were collected, in their order)
    let (mut listed, mut alike) = (0, true);
    held.each_handle(&mut |t| {
        alike &= roots.get(listed) == Some(t);
        listed += 1;
        if alike {
            *t = copy_of(*t).expect("shown when the handles were collected");
        }
    });
    assert!(
        alike && listed == roots.len(),
        "a task's result gave a different list of the terms that it holds when it was asked a second time ({} terms, \
         then {listed}): a bug in antt's elaborator (an `each_handle`), please report it",
        roots.len()
    );
    held.rekey(&moved);
}

/// The run of terms or of fields that `node` holds, if it holds one.
#[inline(always)]
fn runs_of(node: Tm) -> (Option<Args>, Option<Fields>) {
    let (mut args, mut fields) = (None, None);
    let a = |r| *args.insert(r);
    with_its_parts(node, &|t| t, (a, |r| *fields.insert(r), |r| r));
    (args, fields)
}

/// Of the terms `olds`, children first: the body of each λ that an eliminator takes as a motive. A print tells a function's eliminators apart by that node
/// (`crate::elab::shown_calls`), so it is not made one with its equals.
#[expect(
    clippy::disallowed_methods,
    reason = "how many parameters and sorts an eliminator's declaration has: the term that names it has read that"
)]
fn bodies_of_motives(globals: &Globals, olds: &[TmId]) -> crate::hash::Set<TmId> {
    let ts = globals.terms();
    // an eliminator applied: how many arguments come before its motives still, and how many motives are still to come
    let mut spines: Map<TmId, (usize, usize)> = Map::default();
    let mut bodies = crate::hash::Set::default();
    for &old in olds {
        let Tm::App(head, argument) = ts.get(old) else {
            continue;
        };
        let left = match ts.get(head) {
            Tm::Elim(sort, _) => (globals.data(sort.data)).map(|d| (d.nparams(), d.nsorts())),
            _ => spines.get(&head).copied(),
        };
        let left = match left {
            None | Some((0, 0)) => continue,
            Some((0, motives)) => {
                if let Tm::Lam(_, body) = ts.get(argument) {
                    bodies.insert(body);
                }
                (0, motives - 1)
            }
            Some((before, motives)) => (before - 1, motives),
        };
        spines.insert(old, left);
    }
    bodies
}

/// The tree of every handle of `held`, in its order.
fn root_trees(globals: &Globals, held: &mut dyn Handles) -> Vec<TreeDigest> {
    let names = ByNumber(globals);
    let mut walk = Walk::over(globals.terms(), &names, &unrenamed);
    let mut trees = Vec::new();
    held.each_handle(&mut |t| trees.push(walk.term(*t)));
    trees
}

/// References hashed by number and not by name: a task's result may refer to what is not admitted
/// yet, a data declaration's signature to its own sorts.
struct ByNumber<'g>(&'g Globals);

impl antt_text::digest::RefNames for ByNumber<'_> {
    fn def_name(&self, d: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
        d.0.to_string().into()
    }
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
        format!("{}.{}", s.data.0, s.sort).into()
    }
    fn con_key(&self, c: antt_terms::syntax::ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
        (c.data.0.to_string().into(), c.con.to_string().into())
    }
    fn record_name(&self, r: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
        r.0.to_string().into()
    }
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
        antt_text::digest::RefNames::ext_name(self.0, x)
    }
}

/// `Handles` for types that hold none.
macro_rules! hold_no_handle {
    ($($t:ty),+ $(,)?) => {$(
        impl Handles for $t {
            fn each_handle(&mut self, _: &mut dyn FnMut(&mut TmId)) {}
        }
    )+};
}

/// `Handles` for a struct: every field is asked. The pattern names all of them, so a field added
/// later does not compile until it is listed, and then its own type answers for it.
macro_rules! each_field {
    ($t:path { $($field:ident),+ $(,)? }) => {
        impl $crate::evacuate::Handles for $t {
            fn each_handle(&mut self, f: &mut dyn FnMut(&mut antt_terms::syntax::TmId)) {
                let $t { $($field),+ } = self;
                $($crate::evacuate::Handles::each_handle($field, f);)+
            }
            fn rekey(
                &mut self,
                moved: &dyn Fn(antt_terms::syntax::TmId) -> Option<antt_terms::syntax::TmId>,
            ) {
                let $t { $($field),+ } = self;
                $($crate::evacuate::Handles::rekey($field, moved);)+
            }
        }
    };
}
pub(crate) use each_field;

/// `Handles` for an enum whose variants carry nothing: one that comes to carry something does not
/// compile here.
macro_rules! each_plain_variant {
    ($t:path { $($variant:ident),+ $(,)? }) => {
        impl Handles for $t {
            fn each_handle(&mut self, _: &mut dyn FnMut(&mut TmId)) {
                use $t as This;
                match self {
                    $(This::$variant)|+ => {}
                }
            }
        }
    };
}

macro_rules! each_part {
    ($($part:ident . $at:tt),+) => {
        impl<$($part: Handles),+> Handles for ($($part,)+) {
            fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
                $(self.$at.each_handle(f);)+
            }
            fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
                $(self.$at.rekey(moved);)+
            }
        }
    };
}

impl Handles for TmId {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
        f(self);
    }
}

// Plain data; the kernel's level expressions and metavariable numbers, which are not places in the
// arena; and types of five files whose type definitions a test below holds to naming no other.
hold_no_handle!(
    (),
    bool,
    u32,
    u64,
    usize,
    String,
    std::borrow::Cow<'static, str>,
    std::sync::Arc<str>,
    crate::elab::Place,
    crate::elab::ModulePrefix,
    crate::elab::NamedHead,
    antt_terms::level::Level,
    antt_terms::syntax::MetaId,
    antt_terms::syntax::DefId,
    antt_terms::syntax::RecordId,
    crate::span::Span,
    crate::ast::GlobalId,
    crate::report::Goal,
    crate::report::Note,
    crate::report::Obligation,
    crate::report::Signature,
    crate::elab::error::ElabError,
    Box<crate::elab::error::Related>,
    crate::elab::NameIn,
    crate::elab::About,
    crate::matter::Compared,
    crate::matter::SideIs,
);

each_part!(A.0, B.1);
each_part!(A.0, B.1, C.2);
each_part!(A.0, B.1, C.2, D.3, E.4, F.5, G.6);

impl Handles for antt_text::copy::TypeHead {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
        use antt_text::copy::TypeHead;
        match self {
            TypeHead::Record(_) | TypeHead::Definition(..) => {}
            TypeHead::Whole(ty, _) => f(ty),
        }
    }
}

/// A telescope holds no handle. Each field is named with its type, so that one which comes to hold a handle does not compile here.
impl Handles for std::sync::Arc<[antt_text::copy::Position]> {
    fn each_handle(&mut self, _: &mut dyn FnMut(&mut TmId)) {
        use antt_text::copy::Position;
        for position in self.iter() {
            match position {
                Position::Explicit => {}
                Position::Implicit { name, told_by } => {
                    let antt_text::show::ImplicitName { name, instance } = name;
                    let _: (&std::sync::Arc<str>, &bool, u64) = (name, instance, told_by.bits());
                }
            }
        }
    }
}

impl<T: Handles> Handles for Option<T> {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
        self.iter_mut().for_each(|x| x.each_handle(f));
    }
    fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
        self.iter_mut().for_each(|x| x.rekey(moved));
    }
}

impl<T: Handles> Handles for Vec<T> {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
        self.iter_mut().for_each(|x| x.each_handle(f));
    }
    fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
        self.iter_mut().for_each(|x| x.rekey(moved));
    }
}

impl<T: Handles, E: Handles> Handles for Result<T, E> {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
        match self {
            Ok(x) => x.each_handle(f),
            Err(e) => e.each_handle(f),
        }
    }
    fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
        match self {
            Ok(x) => x.rekey(moved),
            Err(e) => e.rekey(moved),
        }
    }
}

each_field!(crate::elab::NfJob {
    goal,
    spec,
    record,
    reprint,
    side,
    fields,
    lines,
    paths,
    asked
});
each_field!(crate::elab::TermNoted { info, filled_in });
each_field!(crate::elab::NfSide {
    at,
    spent,
    what,
    is,
    quoted,
    term,
    assumed,
    stuck_on,
    names_a_held_form,
    in_a_signature,
    differ,
    open,
    whole,
    only_long,
    told_beside,
    of_a_later_refusal,
    over,
    as_data,
    part_of_the_goal,
    is_around_the_part,
    of_hovers
});
each_field!(crate::elab::ContextNames {
    names,
    written,
    records,
    unwritable,
    kinds,
    instances,
    other_instances,
    found_again,
    faces_bear,
    under_a_face,
    telescopes,
    variables,
    unnameable,
    helpers,
    too_large,
    written_elsewhere,
    parts
});
each_field!(crate::elab::shown_helpers::Helper {
    name,
    telescope,
    binders,
    body
});
// Each pair is a level and a name, so the list holds no term.
hold_no_handle!(crate::elab::Few<u32>);
hold_no_handle!(crate::elab::Few<(u32, String, bool)>);
hold_no_handle!(crate::elab::Few<(u32, antt_text::copy::PartOf)>);
hold_no_handle!(std::sync::Arc<[antt_text::copy::Found]>);
each_field!(crate::elab::NfSpec {
    depth,
    kinds,
    assumed,
    goal,
    lets,
    named,
    opened,
    wholes,
    types,
    names,
    level_names,
    place
});
each_field!(crate::elab::Reprint {
    goal,
    lines,
    faces,
    faces_against,
    bound,
    wide,
    wide_values,
    names,
    level_names,
    place,
    to_read
});
each_field!(crate::elab::read_again::Around {
    kinds,
    assumed,
    entries,
    ambient
});
hold_no_handle!(crate::elab::read_again::Ambient);
each_field!(crate::elab::LineAnew {
    at,
