// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! PARTS: what one step of a build carries of the modules below it, for the steps above.
//!
//! A build system runs one check for each library, and reruns a check only if the bytes that it is handed have moved.
//! Take libraries A, B over A, and C over B. If C's check is handed A's checked files, it reruns at every edit in A. So
//! B's check writes, beside the checked files of its own modules, a PART of each lower module that those mention. C's check
//! is handed B's files and B's parts, and nothing of A: its host says so of A's root ([`crate::plugin::Plugin::at_hand`]), and only under such a
//! root is a part looked for. This serves modules under a plug-in's root. A module of a library of
//! text files cannot come as a part, so every step is handed those.
//!
//! A part is a file in the checked files' format (`crate::artifact`) with a `--@ part` line. It holds some of the
//! module's kernel items and of the elaborator's rows for them: those that the writer's own modules mention, closed under
//! mention. It has no number in the unfolding order (a check works that out from what is carried), no source hash, no reads and no place in the module's text.
//! Its table is empty, so that nothing can be named through it, unless the module is SHOWN: an own module that the roots reach by written imports passes it on by `pub use`, the host names it ([`crate::session::Own::shows`], [`crate::session::Own::shows_if_filed`]), or it is a `pub` child
//! of a module that is shown, or passed on by one. Then the part has the `pub` rows, and all that they denote is carried; and it lists the children that are named like an item ([`beside_an_item`]). Its import lines are whole names that nobody wrote, held to no library's declared
//! dependencies.
//!
//! THE BODY is a list of CLUSTERS, each installed as whole as `Session::load_items` says. A cluster is what must go in together for its rows to
//! load: a data declaration with the rows of its sorts and constructors and with its derived definitions; a record with
//! its fields; a definition with its row; an item that no row stands
//! for, or a `ruleset`'s row, by itself. One cluster names another's items by their stable names, so they stand in an
//! order in which each comes after what it mentions; among those that could come next, the one with the least key.
//!
//! WHAT IS CARRIED is what a step above can see: all that the own modules' items and tables mention, but not through the body of an abstract definition that it cannot unfold. Such a
//! body is left out, and its axioms are named. A function's `@clauses` go with its body. So a check over parts cannot load whole, and goes by need ([`crate::by_need`]). A part enters whole, when one of its names is needed.
//!
//! WHOLE is said of its data declarations and of its clusters of rows alone. The cluster of a definition or of a record enters when it is asked for, and its rows are read when they are looked at ([`shelf`]).
//!
//! THE RULE: WHAT ITEMS REST ON. Whether a kernel item is well typed hangs on the items that it reaches by mention, their types and their
//! bodies, and on nothing else. So each item that a carrying step hands on comes with a hash of all that ([`Rests`]): in its cluster, or, of the step's OWN modules, in a file
//! `<module>.rests` beside the parts. A later check makes the hash again when the load that brings the item is in, and refuses the file if it differs ([`holds`]). Of a definition that enters without its
//! body, the hash of its statement and of the axioms under the body is made again; the hash of the whole is believed, stands for the body in all that mentions it, and is held when the
//! body comes. That is the tie for all that enters. A file or a part may also stay shut, under a kept verdict, and a cluster may never be asked for. So each lists what it mentions in every other module, and the axioms under its bodies, with
//! the hashes ([`Beneath`]), and is held at its turn to what those modules state, or hold, and to the other lists. (The list of one that stands as judged is spared, if one earlier run has compared all the lists over the same files.)
//!
//! WHICH CHECK THAT IS is settled before any module is checked, by the host's word: some library is not at hand (`crate::plugin::Plugin::at_hand`) or the check carries and allows no holes, and there are
//! directories below the cache to find parts in. So "a check that holds a part" is one that could hold one: a module may enter the graph late, for
//! a path that a text names it by, with a part among what it reaches.
//!
//! For that, and only for a file that is so hashed, its recorded reads of the rows, types, bodies and members of a module that came as a part
//! are not asked. A read ties a NAME to a
//! hash, and a part has not all the names: four rules for which reads to ask, and of what, each let a mix of honest files prove something
//! false. One value decides both, the skipping and the hashing: what the steps below state is read once in a module's turn, the judge skips
//! with it in hand, and the loader compares with it (`crate::session::below::Stated`; of a file that stands as judged the loader reads it). A lower step's file for
//! which no hash is stated has every read of a row, a type, a body or a member asked as ever, of a session that holds of a part's module
//! only what was carried.
//!
//! (A directory below that is no archive and has no folder `carried` is no step's: its files are judged as the check's own.)
//!
//! A CHECK THAT HOLDS NO PART AND CARRIES NOTHING, such as a program's that is handed every library whole, asks for no hash and looks at no `.rests` file: every
//! file stands by its recorded reads, and is left unopened where it may be. One thing is forgiven, there and in
//! any check, to a lower step's file that was written over a part of a module: what goes by the whole of that module (that its table lacks a name,
//! the order of its definitions, who shares a constructor's name, what counts as a module's name). A step that saw a part and one
//! that sees the whole answer that differently, both honestly, and no item's typing hangs on it: a check that goes on from a name which a part may lack is stopped ([`crate::scope::AskedOfView::in_vain`]). Its reads of rows, types, bodies and
//! members are asked, and of each name that the part showed. So a read on which an item's typing hangs is skipped only where its owner is a part in this very run; and then the
//! check holds a part, and the hash is made again of all that enters.
//!
//! TRUST. A part is believed as a checked file is (`crate::artifact`, TRUST): antt wrote it, and the kernel checked its items in the step
//! that owns their module. That the files which a run is handed were made from ONE SNAPSHOT of the sources is not believed, as far as the kernel's
//! items go: that is what the rule is for. Besides, where two parts hold one cluster and differ in it, neither is used ([`joined`]).
//! What does rest on one snapshot is that all this is OF ONE STATE of the sources, the present one (a stale output alone gives a consistent
//! old world). Two lower outputs of two states that share nothing in
//! which they differ pass every test. What a run over them proves is true of the items that it was handed, which are consistent; it may be
//! true of no one state of the sources, and a text may be read as in neither (one output has an operator with the first state's fixity,
//! the other another operator with the second's). No test can tell: an output that held a mark of the state below it could not keep
//! its bytes across states that differ in nothing that it carries. And whether a lower step's text would still elaborate as it did
//! is that step's verdict, and not this run's. So is the list of axioms under the names that it only passes on: each module that uses one has its own list.
//!
//! AN INTERFACE ([`crate::interface`]) gives up a piece of the rule. In the modules under its roots that its step checks, and of which no output that it read has a part, `whole` ENDS AT an abstract body
//! ([`Wholes::will_end_in`]), so that an edit of the body moves nothing above. Two states of such a body are then told apart only where the steps are linked ([`crate::interface::Taken::Linked`]).

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the cache's own code: it writes and loads a module's saved file"
)]

pub(crate) mod shelf;

use crate::artifact::{Header, ItemEncoder, Loaded, Refused};
use crate::ast::GlobalId;
use crate::elab::{KernelRef, Table};
use crate::hash::{Map, Set};
use crate::records::put_str;
use crate::scope::{FileId, GlobalKind, GlobalTable, ModuleExports};
use crate::session::{DeclReport, Lent, RestedOn};
pub(crate) use antt_formats::parts::*;
pub use antt_formats::parts::{listed, sums};
use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{DataId, DefId, RecordId};
use antt_text::binary::Source;
use antt_text::digest::Installed;
use antt_text::hash::Digest;
use serde_json::{Value, json};
use shelf::{Index, Shelf};
use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(crate) const UNTOLD: &str =
    "it is an interface's, and this check was not told to take interfaces";
pub(crate) const PLAIN: &str = "it is no interface's, and this check takes interfaces";

/// [`Rests::whole`] of the items that were asked about, for all threads.
#[derive(Debug, Default)]
pub(crate) struct Wholes {
    known: [antt_text::digest::Cells; 3],
    interfaces: std::sync::OnceLock<crate::interface::Met>,
    ends_in: std::sync::OnceLock<Set<usize>>,
    /// the modules or named blocks that declare the definitions at which a hash has ended
    ended_in: std::sync::Mutex<BTreeSet<String>>,
}

impl Wholes {
    /// Whether the session reads or writes an interface.
    pub(crate) fn over_interfaces(&self) -> bool {
        self.interfaces.get().is_some()
    }
    pub(crate) fn will_be_over(&self, met: crate::interface::Met) {
        _ = self.interfaces.set(met);
    }
    /// From now on, the hash of a definition of these modules is of its type alone, if it can enter without its body (the module doc, AN INTERFACE).
    pub(crate) fn will_end_in(&self, modules: Set<usize>) {
        _ = self.ends_in.set(modules);
    }
    pub(crate) fn ended_in(&self) -> std::sync::MutexGuard<'_, BTreeSet<String>> {
        (self.ended_in.lock()).unwrap_or_else(std::sync::PoisonError::into_inner)
    }
    fn cell(&self, it: ItemRef) -> (&antt_text::digest::Cells, u32) {
        match it {
            ItemRef::Def(d) => (&self.known[0], d.0),
            ItemRef::Data(x) => (&self.known[1], x.0),
            ItemRef::Record(r) => (&self.known[2], r.0),
        }
    }
    pub(crate) fn get(&self, it: ItemRef) -> Option<Digest> {
        let (cells, id) = self.cell(it);
        cells.get(id)
    }
    /// Keeps `whole`, unless one is kept already.
    fn keep(&self, it: ItemRef, whole: Digest) {
        let (cells, id) = self.cell(it);
        cells.at(id, || whole);
    }
}

impl Table {
    /// `None`: the session neither reads nor writes an interface.
    pub fn interfaces(&self) -> Option<&crate::interface::Met> {
        self.rests().interfaces.get()
    }
}

/// `own`, and [`Rests::whole`] of each of `below` by its name, which [`whole`] has made.
fn over(g: Installed<'_>, known: &Wholes, own: &[Digest], below: &[ItemRef]) -> Digest {
    let over_interfaces = known.over_interfaces();
    let known = |it| known.get(it).expect("made before");
    let mut named: Vec<(&str, Digest)> = (below.iter())
        .map(|it| (crate::artifact::name_among(g, *it), known(*it)))
        .collect();
    named.sort();
    let mut h = antt_text::hash::Sha256::new();
    h.bytes(b"antt-rests-2");
    // (so that a check which was not told to take interfaces refuses their parts, however it is handed them)
    if over_interfaces {
        h.bytes(b"interface");
    }
    own.iter().for_each(|own| h.bytes(&own.0));
    for (name, below) in named {
        h.bytes(name.as_bytes());
        h.bytes(&below.0);
    }
    h.finish()
}

const HELD: &str = "there is a hash of every item that the kernel holds";

/// An item's own hashes: of a definition's type and body, or a declaration's one.
type OwnHashes = (Digest, Option<Digest>);

fn own_hashes(g: &Globals, table: &Table, it: ItemRef) -> Option<OwnHashes> {
    let hashes = table.hashes(g);
    Some(match it {
        ItemRef::Def(d) => (hashes.iface_hash(d)?, Some(hashes.body_hash(d)?)),
        ItemRef::Data(x) => (hashes.data_hash(x)?, None),
        ItemRef::Record(r) => (hashes.record_hash(r)?, None),
    })
}

/// [`Rests::whole`], made of what the kernel holds of `it`, its body too. (As [`over`].)
fn made_whole(g: Installed<'_>, known: &Wholes, own: OwnHashes, it: ItemRef) -> Digest {
    let own = Vec::from_iter([own.0].into_iter().chain(own.1));
    over(g, known, &own, mentions(g, it))
}

/// [`Rests::whole`]: made once in a session ([`Table::rests`]), or as its step states it: of a definition that came without its body ([`holds`]), and while a large load is held ([`hold_ahead`]).
pub(crate) fn whole(g: &Globals, table: &Table, of: ItemRef) -> Digest {
    whole_if_held(g, table, of).expect(HELD)
}

/// `None`: an id that it rests on is empty.
fn whole_if_held(g: &Globals, table: &Table, of: ItemRef) -> Option<Digest> {
    let own = |it| own_hashes(g, table, it);
    let of_one = |it| Some(table.rests().ends_in.get()?.contains(&table.whose(it)??));
    let ends = |it| of_one(it)?.then(|| statement(g, table, it))?;
    whole_by(Installed::of(g), table.rests(), (&own, &ends), of)
}

/// The hash of a type, and the items that it names.
type Statement = (Digest, Vec<ItemRef>);

/// [`whole`]. `ends`: what stands for an item at whose body the hash ends. `None`: `own` has no hashes of something that `of` rests on.
#[allow(clippy::type_complexity)]
fn whole_by(
    g: Installed<'_>,
    known: &Wholes,
    (own, ends): (
        &dyn Fn(ItemRef) -> Option<OwnHashes>,
        &dyn Fn(ItemRef) -> Option<Statement>,
    ),
    of: ItemRef,
) -> Option<Digest> {
    // (a stack and not recursion: a chain of mentions can be as long as a library)
    let mut todo = vec![(of, false)];
    while let Some((it, mentions_done)) = todo.pop() {
        if known.get(it).is_some() {
            continue;
        }
        let stated = ends(it);
        if !mentions_done {
            let below = stated.as_ref().map_or(mentions(g, it), |it| &it.1);
            todo.push((it, true));
            todo.extend(below.iter().map(|m| (*m, false)));
            continue;
        }
        let made = match stated {
            Some((own, named)) => {
                let written = crate::artifact::name_among(g, it).split(".@").next();
                let home = written.and_then(|it| it.rsplit_once('.'));
                known.ended_in().extend(home.map(|it| it.0.to_string()));
                over(g, known, &[own], &named)
            }
            None => made_whole(g, known, own(it)?, it),
        };
        known.keep(it, made);
    }
    known.get(of)
}

/// The items whose hashes [`whole`] needs for everything in `todo`.
fn with_no_whole(g: Installed<'_>, known: &Wholes, mut todo: Vec<ItemRef>) -> Vec<ItemRef> {
    let (mut met, mut all) = (Set::new(), Vec::new());
    while let Some(it) = todo.pop() {
        if known.get(it).is_none() && met.insert(it) {
            all.push(it);
            todo.extend(mentions(g, it));
        }
    }
    all
}

/// Of a definition that can enter without its body.
fn statement(g: &Globals, table: &Table, it: ItemRef) -> Option<Statement> {
    let ItemRef::Def(d) = it else { return None };
    let def = g.def(d)?;
    antt_text::names::Made::Unfolding.above(&def.name)?;
    let named = Vec::from_iter(crate::by_need::named_in(g, def.ty));
    Some((table.hashes(g).iface_hash(d).expect(HELD), named))
}

fn stated(
    g: &Globals,
    table: &Table,
    it: ItemRef,
    axioms_under: &dyn Fn(ItemRef) -> Vec<DefId>,
) -> Option<Digest> {
    let (own, named) = statement(g, table, it)?;
    let axioms = axioms_under(it).into_iter().map(ItemRef::Def);
    let named = Vec::from_iter(BTreeSet::from_iter(named.into_iter().chain(axioms)));
    named.iter().for_each(|it| _ = whole(g, table, *it));
    Some(over(Installed::of(g), table.rests(), &[own], &named))
}

/// [`made_whole`] of an item that is here with its body.
fn with_its_body(g: &Globals, table: &Table, it: ItemRef) -> Digest {
    (mentions(Installed::of(g), it).iter()).for_each(|m| _ = whole(g, table, *m));
    let own = own_hashes(g, table, it).expect(HELD);
    made_whole(Installed::of(g), table.rests(), own, it)
}

fn rests(c: &Carrying<'_>, it: ItemRef, left_out: bool) -> (String, Rests) {
    let (g, table) = (c.g, c.table);
    let stated = stated(g, table, it, &|it| c.axioms_under(it));
    let whole = whole(g, table, it);
    let apart = stated.is_some() && !left_out && table.rests().over_interfaces();
    let rests = Rests {
        stated,
        whole,
        body: (apart.then(|| with_its_body(g, table, it))).filter(|body| *body != whole),
    };
    (crate::artifact::item_name(g, it).to_string(), rests)
}

/// Whether `it`, which has just come in or got its body, rests here on what `then` says. Of a definition with no body yet, the statement is held, and the rest believed.
pub(crate) fn holds(g: &Globals, table: &Table, it: ItemRef, then: &Rests) -> bool {
    let mentioned = mentions(Installed::of(g), it);
    let withheld = |d| {
        g.def(d)
            .is_some_and(|d| d.body == antt_terms::globals::DefBody::Withheld)
    };
    if matches!(it, ItemRef::Def(d) if withheld(d)) {
        // (it came with all the axioms under its body among its mentions)
        let axiom = |it: &ItemRef| match *it {
            ItemRef::Def(d) => g.def(d).filter(|d| d.body.is_assumed()).map(|_| d),
            _ => None,
        };
        let came = |_| mentioned.iter().filter_map(axiom).collect();
        let here = stated(g, table, it, &came);
        let found = here.is_some() && then.stated == here;
        if found {
            table.rests().keep(it, then.whole);
        }
        return found;
    }
    let here = with_its_body(g, table, it);
    if let Some(body) = then.body {
        let ended = statement(g, table, it);
        let ended = ended.map(|(own, named)| over(Installed::of(g), table.rests(), &[own], &named));
        table.rests().keep(it, then.whole);
        return body == here && ended == Some(then.whole) && then.whole == whole(g, table, it);
    }
    table.rests().keep(it, here);
    then.whole == here
}

/// [`holds`], of an item that a part brought.
pub(crate) fn holds_as_carried(
    g: &Globals,
    table: &Table,
    it: ItemRef,
    then: Option<Rests>,
) -> Result<(), String> {
    match then.is_some_and(|then| holds(g, table, it, &then)) {
        true => Ok(()),
        false => Err(format!(
            "what {} rests on is not here what it was in the step that carried it. What this check was handed, and what it has for itself, were not made from one state of the sources",
            crate::artifact::item_name(g, it)
        )),
    }
}

/// [`holds`] on several threads: `true` where it holds, `false` where the caller is to ask. What is stated is kept first, so all that was kept is so only if all hold; else the check must be given up.
pub(crate) fn hold_ahead(
    g: &Globals,
    table: &Table,
    these: &[(ItemRef, Option<Rests>)],
    helpers: usize,
) -> Vec<bool> {
    let (ahead, known) = (table.hashes_ahead(g), table.rests());
    for (it, then) in these {
        then.iter().for_each(|then| known.keep(*it, then.whole));
    }
    let shares = Vec::from_iter(these.chunks(64));
    let hold = |k: usize| {
        let terms = ahead.terms();
        let holds = |&(it, then): &(_, _)| holds_ahead((&ahead, &terms, known), it, then);
        Vec::from_iter(shares[k].iter().map(holds))
    };
    let helpers = &mut vec![(); helpers];
    made_ahead((shares.len(), 1, helpers), &hold, &|_, k| hold(k), |all| {
        all.flatten().collect()
    })
}

type Ahead<'a> = (
    &'a antt_text::digest::Ahead<'a>,
    &'a antt_terms::syntax::Terms,
    &'a Wholes,
);

/// Of one item, on any thread, once what is stated of it and of all that it mentions is kept.
fn holds_ahead((ahead, terms, known): Ahead<'_>, it: ItemRef, then: Option<Rests>) -> bool {
    let holds = || {
        let own = ahead.of(terms, it)?;
        let then = then.filter(|then| then.body.is_none())?;
        let mut below = mentions(ahead.items(), it).iter();
        (below.all(|it| known.get(*it).is_some())).then_some(())?;
        Some(made_whole(ahead.items(), known, own, it) == then.whole)
    };
    // (what unwinds here is met again by the caller, who knows the file)
    let holds = std::panic::catch_unwind(std::panic::AssertUnwindSafe(holds));
    matches!(holds, Ok(Some(true)))
}

/// Whether there is an item at that id. (An id that was spent on something refused or withdrawn stays empty.)
fn is_there(g: &Globals, it: ItemRef) -> bool {
    match it {
        ItemRef::Def(d) => g.def(d).is_some(),
        ItemRef::Data(x) => g.data(x).is_some(),
        ItemRef::Record(r) => g.record(r).is_some(),
    }
}

/// How many items of each kind the kernel holds: a place from which [`rests_since`] counts.
pub(crate) fn mark(g: &Globals) -> [usize; 3] {
    [g.defs().len(), g.datas().len(), g.records().len()]
}

/// What a step shows of a lower module.
#[derive(Clone)]
pub(crate) enum Shows {
    /// all its `pub` rows; and these are its `pub` children, and [`beside_an_item`]
    All(Vec<String>, Vec<(String, bool)>),
    /// nothing: it came as a part that shows nothing
    Nothing,
}

/// A part, and the last place in the list of directories at which these very bytes lie.
pub(crate) type Met = (Lent, u32);

/// The header of a part of this build, if its head and its index are as they were written. Its interface line lacks the rows that stay on the shelf.
fn held<'b>(part: impl Into<shelf::Held<'b>>) -> Result<Header, String> {
    let part = part.into();
    let bytes = part.bytes();
    let mut header = Header::but_the_interface(bytes)?;
    header.head_intact(bytes)?;
    if header.kernel != crate::artifact::kernel_id() {
        return Err("another build of antt wrote it".into());
    }
    header.part.ok_or("the file has no `--@ part` line")?;
    if header.seal.is_empty() {
        return Err("the file has no `--@ seal` line".into());
    }
    if header.directory > 0 {
        header.interface_line = Some(Index::held(part, &header)?.table().into());
    }
    Ok(header)
}

fn lying(parts: &[Met]) -> Vec<(shelf::Held<'_>, u32)> {
    parts.iter().map(|it| ((&it.0).into(), it.1)).collect()
}

fn heads(headers: &[Header]) -> Vec<&crate::artifact::Stated> {
    headers.iter().map(|it| &it.stated).collect()
}

/// [`antt_formats::parts::joined`], of parts of this build.
pub(crate) fn joined(parts: &[Met]) -> Result<Vec<u8>, String> {
    antt_formats::parts::joined(&lying(parts), &heads(&all_held(parts)?))
}

fn all_held(parts: &[Met]) -> Result<Vec<Header>, String> {
    parts.iter().map(|(bytes, _)| held(bytes)).collect()
}

/// [`joined`], with its header. Where that would give one of the parts as it is, that one is taken, and no more is read of the others than tells so.
pub(crate) fn as_one(mut parts: Vec<Met>) -> Result<(Lent, Header), String> {
    let mut headers = all_held(&parts)?;
    if let Some(at) = one_has_all(&lying(&parts), &heads(&headers))? {
        return Ok((parts.swap_remove(at).0, headers.swap_remove(at)));
    }
    for ((part, _), header) in parts.iter_mut().zip(&headers) {
        if let Some(afar) = part.2.clone() {
            *part = afar.read_whole(&header.content)?.0.into();
        }
    }
    let bytes = joined(&parts)?;
    let header = held(&bytes)?;
    Ok((bytes.into(), header))
}

/// The part with an index by which all of it enters at the opening.
#[cfg(test)]
pub(crate) fn with_nothing_shelved(bytes: &[u8]) -> Vec<u8> {
    let (part, headers) = ([(bytes.to_vec().into(), 0)], [held(bytes).expect("a part")]);
    let (home, mut named, imports, shown) =
        heads_joined(&lying(&part), &heads(&headers)).expect("one");
    named.table = shown.map(|_| String::from_utf8_lossy(headers[0].interface_in(bytes)).into());
    let mut clusters = lying_in(&headers[0], bytes).expect("a part");
    clusters.iter_mut().for_each(|c| c.by_need = None);
    sealed_part(&home, &named, &imports, &clusters).expect("it has an index")
}

/// The part with its clusters changed, and of its head the name and the axioms.
#[cfg(test)]
pub(crate) fn resealed(bytes: &[u8], change: impl FnOnce(&mut Vec<Cluster>)) -> Vec<u8> {
    let header = Header::parse(bytes).expect("a part");
    let owned = |c: Lying<'_>| {
        let (rests, outside) = c.rests(&header.module).expect("a part");
        Cluster {
            key: c.key.into(),
            needs: (c.needs().expect("a part").into_iter().map(Into::into)).collect(),
            outside,
            rests,
            left_out: c.left_out,
            by_need: c.by_need,
            record: Vec::from_iter(c.row_hashes().into_iter().flatten().filter(|_| c.record)),
            items: c.items.into(),
            rows: c.rows.into(),
        }
    };
    let clusters = lying_in(&header, bytes).expect("a part");
    let mut clusters = Vec::from_iter(clusters.into_iter().map(owned));
    change(&mut clusters);
    let axioms = header.axioms.iter().filter_map(|line| line.0.as_array());
    let named = Named {
        axioms: (axioms
            .flatten()
            .map(|it| (it["name"].to_string(), it.clone())))
        .collect(),
        ..Named::default()
    };
    let home = Home {
        kernel: header.kernel.clone(),
        name: header.module.clone(),
        library: header.library.clone(),
        made_under: header.made_under.clone(),
        natives: Vec::new(),
        not_pub: 0,
        interface: header.source == OF_AN_INTERFACE,
    };
    sealed_of(&home, &named, &[], &Vec::from_iter(&clusters)).expect("it has an index")
}

/// What a load of a part goes by, beside its bytes.
pub(crate) struct Opened {
    /// the names on its `axioms` line
    axioms: Vec<String>,
    /// how many items have entered
    entered: usize,
}

/// The tables of a part that are read before its rows enter.
pub(crate) struct Tables {
    /// the rows of the clusters that hold no item
    alone: Vec<Value>,
    /// the interface object of its table
    shown: Value,
}

impl Tables {
    /// The rows, by their stable names, that are looked up when the part's own enter.
    pub(crate) fn rows_named(&self) -> impl Iterator<Item = &str> {
        fn list(of: &Value) -> impl Iterator<Item = &Value> {
            of.as_array().into_iter().flatten()
        }
        let rows = self.alone.iter().flat_map(|rows| list(&rows["globals"]));
        let members = rows.flat_map(|row| list(&row["set"]).map(|it| &it[0]));
        let passed_on = list(&self.shown["uses"]).map(|row| &row["of"]);
        let tables = self.alone.iter().chain([&self.shown]);
        (members.chain(passed_on).filter_map(Value::as_str))
            .chain(tables.flat_map(crate::artifact::lines_named))
    }
}

impl Opened {
    /// `shown`: the interface object of its table.
    pub(crate) fn of(
        (bytes, header): (shelf::Held<'_>, &Header),
        shown: Option<Value>,
    ) -> Result<(Opened, Tables), String> {
        let axioms = header.head().without_bodies("")?;
        let shown = shown.ok_or("its interface line does not parse")?;
        let axioms: Vec<String> = (axioms.iter())
            .map(|axiom| format!("{}.{}", header.module, axiom.name))
            .collect();
        let (index, mut alone) = (Index::of(bytes, header), Vec::new());
        for k in (index.at_opening()).filter(|k| index.holds(*k) == shelf::Holds::RowsAlone) {
            alone.extend(index.cluster(k)?.rows(!header.refused.is_empty())?);
        }
        // (an axiom is a cluster by itself)
        let held = |it: &String| index.cluster_of(it).is_some_and(|k| index.key(k) == *it);
        match axioms.iter().all(held) {
            true => Ok((Opened { axioms, entered: 0 }, Tables { alone, shown })),
            false => Err("it states an axiom that it does not hold".into()),
        }
    }

    /// The items of the cluster `k`, admitted on trust, each with what the cluster states that it rests on. Its definitions get their numbers by their places in the part.
    pub(crate) fn items_enter(
        &mut self,
        (part, k): ((shelf::Held<'_>, &Header), u32),
        numbers: (u64, u128),
        globals: &mut Globals,
        table: &mut Table,
    ) -> Result<Vec<Came>, Refused> {
        let taken = self.the_kernel_takes((part, k), numbers, globals);
        let taken = taken.map_err(Refused::PartWay)?;
        self.note(taken, &part.1.module, globals, table)
    }

    /// The first half of [`Opened::items_enter`], which any hand can do. The second is owed.
    pub(crate) fn the_kernel_takes(
        &self,
        (part, k): ((shelf::Held<'_>, &Header), u32),
        (rank, after): (u64, u128),
        globals: &mut Globals,
    ) -> Result<Taken, String> {
        let (index, module) = (Index::of(part.0, part.1), &part.1.module);
        let c = index.cluster(k as usize)?;
        let mut rests = Vec::new();
        let own = |name, it| rests.push((name, it));
        go_through_rests(&mut reading(c.lists), own, |_, _, _| {})?;
        let axiom = self.axioms.iter().filter(|axiom| **axiom == c.key);
        let bodyless = antt_text::binary::Bodyless::OfAPart(axiom.cloned().collect());
        let all = crate::session::numbered(rank);
        let numbering = antt_text::binary::Numbering {
            first: all.first + index.items_before(k as usize) as u128,
            last: all.last,
            after,
        };
        let session = antt_text::Session::on_globals(&mut *globals);
        let mut session = session.taking_bodyless(bodyless).numbering(numbering);
        let (outcome, mut came) =
            crate::artifact::take_on_trust_unnoted(&mut session, c.items, module);
        // (a fault for a test to plant: a refusal that leaves items)
        #[cfg(test)]
        let outcome = outcome.and_then(|it| match c.key.ends_with(".refused_part_way") {
            true => crate::artifact::take_on_trust_unnoted(&mut session, &[], module).0,
            false => Ok(it),
        });
        came.sort_unstable();
        let stated = |name: &str| {
            let then = (rests.iter()).find(|(of, _)| Some(*of) == name.get(module.len() + 1..));
            then.map(|it| it.1)
        };
        Ok(Taken::of(&session, (outcome.err(), came), stated))
    }

    pub(crate) fn note(
        &mut self,
        taken: Taken,
        module: &str,
        globals: &Globals,
        table: &mut Table,
    ) -> Result<Vec<Came>, Refused> {
        let (came, refused) = taken.note(module, globals, table);
        // (A limit of this run is no fault of the part's, at whichever cluster it was met: there is no text to check in the part's
        // place, so nothing hangs on whether earlier clusters came in.)
        if let Some(e) = refused {
            return Err(match self.entered {
                0 => crate::artifact::refused_for(e, true, Refused::NothingAdmitted),
                _ => crate::artifact::refused_for(e, true, Refused::PartWay),
            });
        }
        self.entered += came.len();
        Ok(came)
    }
}

/// An item, what its cluster states of it, and whether it has been held to that.
pub(crate) type Came = (ItemRef, Option<Rests>, bool);

/// What the kernel has taken of a cluster, or of a file's share in a load.
pub(crate) struct Taken {
    came: Vec<Came>,
    signatures: Vec<(antt_terms::syntax::DataId, antt_terms::data::DataSig)>,
    refused: Option<antt_text::FrontError>,
}

impl Taken {
    pub(crate) fn of(
        session: &antt_text::Session<&mut Globals>,
        (refused, came): (Option<antt_text::FrontError>, Vec<ItemRef>),
        stated: impl Fn(&str) -> Option<Rests>,
    ) -> Taken {
        let signature = |it: &ItemRef| match *it {
            ItemRef::Data(x) => Some((x, session.data_sig(x)?.clone())),
            _ => None,
        };
        let name = |it| crate::artifact::item_name(session.globals(), it);
        Taken {
            signatures: came.iter().filter_map(signature).collect(),
            came: (came.into_iter().map(|it| (it, stated(name(it)), false))).collect(),
            refused,
        }
    }

    pub(crate) fn note(
        self,
        module: &str,
        globals: &Globals,
        table: &mut Table,
    ) -> (Vec<Came>, Option<antt_text::FrontError>) {
        let came = Vec::from_iter(self.came.iter().map(|it| it.0));
        crate::artifact::note_what_came(&came, module, globals, table);
        if table.keeps_loaded_signatures {
            table.data_sigs.extend(self.signatures);
        }
        (self.came, self.refused)
    }

    /// The two halves of [`hold_ahead`].
    pub(crate) fn keep(&self, known: &Wholes) {
        for (it, then, _) in &self.came {
            then.iter().for_each(|then| known.keep(*it, then.whole));
        }
    }

    pub(crate) fn hold(&mut self, ahead: Ahead<'_>) {
        for (it, then, held) in &mut self.came {
            *held = holds_ahead(ahead, *it, *then);
        }
    }

    pub(crate) fn has_items(&self) -> bool {
        !self.came.is_empty()
    }

    pub(crate) fn is_whole(&self) -> bool {
        self.refused.is_none()
    }
}

/// The clusters' rows enter, but for those on `shelf`, and then the module's table, which is empty unless the module is shown.
pub(crate) fn rows_enter(
    (part, tables): ((shelf::Held<'_>, &Header), Tables),
    (file, shelf): (FileId, Option<&Arc<Shelf>>),
    globals: &Globals,
    (table, scope_globals, index): (&mut Table, &mut GlobalTable, &mut crate::incr::NameIndex),
    table_of: &dyn Fn(&str) -> Option<Arc<ModuleExports>>,
) -> Result<ModuleExports, String> {
    let lines = std::cell::OnceCell::new();
    let all = || crate::hash::TextSet::from_iter(part.1.imports.iter().map(|it| &*it.module));
    let imports = |of: &str| lines.get_or_init(all).contains(of);
    let mut enter = |rows: &Value, shelf| {
        crate::artifact::enter_tables(
            globals,
            rows,
            table,
            scope_globals,
            file,
            &part.1.module,
            Default::default(),
            &mut Default::default(),
            None,
            index,
            table_of,
            (None, shelf, false, Some(&imports)),
        )
        .map_err(|e| format!("interface: {e}"))
    };
    let listed = Index::of(part.0, part.1);
    let clusters = match shelf {
        Some(_) => Vec::from_iter(listed.at_opening()),
        None => Vec::from_iter(0..listed.clusters()),
    };
    for k in clusters {
        if let Some(rows) = listed.cluster(k)?.rows(!part.1.refused.is_empty())? {
            enter(&rows, None)?;
        }
    }
    let exports = enter(&tables.shown, shelf.filter(|it| it.shows() > 0))?;
    let mut exports = exports.with_hidden_blocks_shut();
    exports.hidden = crate::scope::LeftOut::of_a_part(match tables.shown.get(CHILDREN) {
        Some(_) => crate::scope::NotCarried::ThePrivate,
        None => crate::scope::NotCarried::All,
    });
    Ok(exports)
}

/// [`crate::artifact::load`] of a part.
#[allow(clippy::too_many_arguments)]
pub(crate) fn load(
    bytes: &[u8],
    header: &Header,
    rank: u64,
    mut globals: Globals,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
    file: FileId,
    index: &mut crate::incr::NameIndex,
    table_of: &dyn Fn(&str) -> Option<Arc<ModuleExports>>,
) -> (Globals, Result<Loaded, Refused>) {
    let shown = serde_json::from_slice(header.interface_in(bytes)).ok();
    let opened = (header.intact(bytes)).and_then(|()| Opened::of((bytes.into(), header), shown));
    let opened = opened.map_err(Refused::NothingAdmitted);
    let loaded = opened.and_then(|(mut opened, tables)| {
        let (part, numbers) = (
            (bytes.into(), header),
            (rank, crate::session::numbered(rank).after),
        );
        for k in 0..Index::of(bytes, header).clusters() as u32 {
            for (it, then, _) in opened.items_enter((part, k), numbers, &mut globals, table)? {
                holds_as_carried(&globals, table, it, then).map_err(Refused::PartWay)?;
            }
        }
        let to = (table, scope_globals, index);
        let exports = rows_enter((part, tables), (file, None), &globals, to, table_of);
        Ok(Loaded {
            exports: exports.map_err(Refused::PartWay)?,
            hash: header.content.clone(),
            items: opened.entered,
            declarations: 0,
            notes: Vec::new(),
        })
    });
    (globals, loaded)
}

// ============================================================================ writing

/// One thread's view of the session that has just checked the run's own modules.
pub(crate) struct Carrying<'a> {
    pub g: &'a Globals,
    pub table: &'a Table,
    pub told: &'a Told<'a>,
}

/// The session's tables for a thread that helps.
pub(crate) type Hand = (Globals, Table);

impl<'a> std::ops::Deref for Carrying<'a> {
    type Target = Told<'a>;
    fn deref(&self) -> &Told<'a> {
        self.told
    }
}

impl Carrying<'_> {
    /// The module that brought an item. `None`: the build's own, or nobody's.
    fn module_of(&self, it: ItemRef) -> Option<usize> {
        self.table.whose(it).flatten()
    }

    fn axioms_under(&self, it: ItemRef) -> Vec<DefId> {
        (self.told.axioms_under)((self.g, self.table), it)
    }

    fn rested_on(&self, own: &[ItemRef], passed_on: &[ItemRef]) -> Vec<RestedOn> {
        (self.told.rested_on)((self.g, self.table), own, passed_on)
    }

    /// `make(0)`, `make(1)` and so on below `n`, in order, or the first `Err` among them. This thread and `hands` make them ahead, so some past that `Err` are made too.
    fn by_all<T: Send>(
        &self,
        (n, hands): (usize, &mut [Hand]),
        make: &(dyn Fn(&Carrying<'_>, usize) -> Result<T, String> + Sync),
    ) -> Result<Vec<T>, String> {
        let told = self.told;
