// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What lies around the module that is being checked, for the display.
//!
//! An item that no shorter text stands for is written by its whole name. A text of the module can write that name only if a path leads from
//! there to the item's module. The module's library has to be the file's own or one that it declares. And each `mod` line on
//! the way down has to be `pub`, or the file has to stand below it. Where no path leads, the item may still be within reach: a module to which a
//! path does lead may pass it on, `pub use home.A.{x}` in `face.S`, and then `face.S.x` is read; under another name too, `{x as y}` and `face.S.y`. Or it may pass on the item's module, `pub use home.A`, and
//! then `face.S.A.x` is read; or a module above that one, from which `pub mod` lines lead down. So too through a module that is itself only passed on, row after row.
//!
//! The module that keeps the item's module private is asked first, and alone if it passes the item on. Else: which modules pass an item on is looked for among the modules that the one being checked reaches through imports. That follows from the
//! texts alone. Which other modules a session holds goes by what is checked beside the module, and in which order. None of those that it reaches
//! imports it, so a path to one closes no cycle. If none of them passes the item on, the tables of the other libraries say which of their modules do ([`crate::passes`]).
//!
//! A named block counts as a child of the module or block around it, with a node of its own. Its rows are kept among its file's ([`of_a_block`]).
//!
//! What is done for every module takes time by the module's own size: the checking loop keeps a [`Node`] of each module that it is done with, and
//! hands the module that it comes to the nodes of its imports. Whether a path leads to an item's module is seen from that module's node alone. What a
//! module reaches is walked only when an item is printed to whose module none leads.

use crate::passes::{Tables, Within};
use crate::pieces::InPieces;
use crate::scope::ModuleExports;
pub use antt_formats::head::{Denotes, Row};
use antt_text::atoms::canonical;
use antt_text::show::{Applying, Gives, Mounts, Spelling, Ways, first_name};
use std::borrow::Cow;
use std::sync::Arc;

/// Of `rows`, those of each spelling that has a `pub` row. The rows of one spelling stay together (constructors may share one): a module that sees them
/// all, from below, is told what the name means there from all of them.
pub(crate) fn of_the_spellings_with_a_pub_row(mut rows: Vec<Row>) -> Vec<Row> {
    rows.sort();
    (rows.chunk_by(|a, b| a.spelling == b.spelling))
        .filter(|of_one| (of_one.iter()).any(|row| row.public || row.spelling.ends_with('.')))
        .flatten()
        .cloned()
        .collect()
}

/// The rows of the block at `path` as its file keeps them: each spelled behind the path, `X.f`; and a row `X.` for the block, an item's if a type is spelled like the block.
/// Then what the block itself declares has to be among `rows`.
pub(crate) fn of_a_block(
    (whole, path): (&str, &str),
    (public, beside_a_type): (bool, bool),
    rows: Vec<Row>,
) -> impl Iterator<Item = Row> {
    let own = Row::new(String::new(), whole.into(), public, !beside_a_type);
    (rows.into_iter().chain([own])).map(move |row| Row {
        spelling: format!("{path}.{}", row.spelling),
        ..row
    })
}

/// The path of the block that has `row`, with its dot; empty for the file's own.
fn its_block(row: &Row) -> &str {
    let covers = usize::from(row.denotes == Denotes::AMember);
    let dot = row.spelling.rmatch_indices('.').nth(covers);
    &row.spelling[..dot.map_or(0, |it| it.0 + 1)]
}

/// The texts `Q.x` that mean, behind a module's name, a member of its item `Q`, and not the `x` of the module that it passes on as `Q` too. They are kept among the module's rows.
pub(crate) struct Covered(pub Vec<String>);

impl Covered {
    pub(crate) fn among<'r>(rows: impl IntoIterator<Item = &'r Row>) -> Covered {
        let rows = rows
            .into_iter()
            .filter(|row| row.denotes == Denotes::AMember && its_block(row).is_empty());
        Covered(rows.map(|row| row.spelling.clone()).collect())
    }

    /// `rows`, and a row for each text whose `Q` has two rows there, a module and an item. (A type of the prelude that no line brings has none.) The new row is `pub` only if both are: a reader
    /// meets the cover only where it sees both.
    pub(crate) fn beside(self, mut rows: Vec<Row>) -> Vec<Row> {
        for text in self.0 {
            let of_it = |row: &&Row| canonical(&row.spelling) == canonical(first_name(&text));
            let both = Vec::from_iter(rows.iter().filter(of_it));
            if both.iter().any(|it| it.module().is_some()) && both.iter().any(|it| it.is_an_item())
            {
                let public = both.iter().all(|it| it.public);
                rows.push(Row::covers(text, public));
            }
        }
        rows
    }
}

/// A module that the checking loop is done with, or that a host's entry has begun. It holds names, and no table of the session's: it stays in what a check leaves behind, which
/// goes from thread to thread.
pub(crate) struct Node {
    /// the module's whole name
    module: Arc<str>,
    /// [`Kept::number`] of that name
    number: u32,
    /// how many nodes were kept before it, or [`NOT_KEPT`]
    serial: u32,
    /// the module at and below which alone it can be named, if a `mod` line on the way to it is not `pub`; else its own name, which marks a part that shows nothing ([`Node::shows_nothing`])
    private_to: Option<String>,
    /// the rows of its table under each spelling by which it passes on an item of another module, or a module, in the order of the spellings
    passes_on: Vec<Row>,
    /// whether one of them denotes a module
    passes_on_a_module: bool,
    /// the rows that give arguments, which are not among those
    applies: Vec<Row>,
    /// the places in `passes_on`, once asked for: those of the rows for items and then those for modules, each in the order of what the row denotes
    by_what_is_denoted: std::sync::OnceLock<Box<[u32]>>,
    /// the modules that its own lines and paths lead to
    leads_to: InPieces<LedTo, A_PIECE>,
    /// of a file: the rows of its named blocks ([`of_a_block`])
    of_its_blocks: Vec<Row>,
    /// of a named block: [`ModuleExports::block_in`], and whether a type is spelled like it
    block: (usize, bool),
    /// it is a part that shows nothing, whether or not a `mod` line keeps it private: its blocks have no nodes
    bare: bool,
}

/// A node with its number and serial, so that a walk can pass over a node that it has met without reading it.
type LedTo = (Arc<Node>, u32, u32);

/// So that a piece with its `Arc`'s counts fits a block of 512 bytes, a size that the allocator has.
const A_PIECE: usize = 31;

fn led_to(node: &Arc<Node>) -> LedTo {
    (Arc::clone(node), node.number, node.serial)
}

fn named_among<'r>(sorted: &'r [Row], spelling: &str) -> &'r [Row] {
    let rest = &sorted[sorted.partition_point(|row| *row.spelling < *spelling)..];
    &rest[..rest.partition_point(|row| row.spelling == spelling)]
}

impl Node {
    fn new(
        (module, number, serial): (Arc<str>, u32, u32),
        private_to: Option<String>,
        mut passes_on: Vec<Row>,
        leads_to: InPieces<LedTo, A_PIECE>,
        (of_its_blocks, block, bare): (Vec<Row>, (usize, bool), bool),
    ) -> Arc<Node> {
        passes_on.sort();
        let applies = passes_on
            .extract_if(.., |row| row.gives.is_some())
            .collect();
        crate::hash::fit(&mut passes_on);
        Arc::new(Node {
            module,
            number,
            serial,
            private_to,
            passes_on_a_module: passes_on.iter().any(|row| row.module().is_some()),
            passes_on,
            applies,
            by_what_is_denoted: Default::default(),
            leads_to,
            of_its_blocks,
            block,
            bare,
        })
    }

    /// Whether what is named `rest` behind this node's name is its own, and no member of a type that is spelled like it.
    fn has(&self, rest: &str) -> bool {
        !self.block.1 || self.all_named(first_name(rest)).next().is_some()
    }

    /// All its rows, for the module's checked file, which keeps them for a run that leaves the module unopened.
    pub(crate) fn rows(&self) -> impl Iterator<Item = &Row> {
        (self.passes_on.iter().chain(&self.applies)).chain(&self.of_its_blocks)
    }

    /// A hash of the rows, and of `private_to` unless the module is a part. (A part's goes by which `mod` lines the run has read so far, and the parts alone decide it.)
    pub(crate) fn hash(&self, a_part: bool) -> antt_text::hash::Digest {
        let private_to = self.private_to.as_ref().filter(|_| !a_part);
        let mut h = antt_text::hash::Sha256::new();
        h.str(&format!("{private_to:?}"));
        for rows in [&self.passes_on[..], &self.applies, &self.of_its_blocks] {
            h.u64(rows.len() as u64);
            for row in rows {
                let (whole, module) = row.whole().map_or(("", None), |it| (it.0, Some(it.1)));
                let marks = [Some(row.public), module, Some(row.gives.is_some())];
                h.bytes(&marks.map(|it| it.map_or(2, u8::from)));
                [
                    &row.spelling,
                    whole,
                    row.gives.as_deref().unwrap_or_default(),
                ]
                .into_iter()
                .for_each(|it| h.str(it));
            }
        }
        h.finish()
    }

    /// Its rows of that spelling that give nothing.
    fn named(&self, spelling: &str) -> &[Row] {
        named_among(&self.passes_on, spelling)
    }

    fn all_named(&self, spelling: &str) -> impl Iterator<Item = &Row> {
        (self.named(spelling).iter()).chain(named_among(&self.applies, spelling))
    }

    /// Whether the text is [`Covered`] for a reader who sees `all` rows, or the `pub` ones.
    fn covers(&self, text: &str, all: bool) -> bool {
        (self.named(text).iter()).any(|row| row.denotes == Denotes::AMember && (all || row.public))
    }

    /// Its rows for modules, or for items; with `whole`, only those that denote what is so named. Rows that denote one thing come in the order of their spellings.
    fn denoting(&self, modules: bool, whole: Option<&str>) -> impl Iterator<Item = &Row> {
        let row = |at: &u32| &self.passes_on[*at as usize];
        let key = move |at: &u32| row(at).whole().map(|(whole, module)| (module, &**whole));
        let all = self.by_what_is_denoted.get_or_init(|| {
            let mut all = Vec::from_iter(0..self.passes_on.len() as u32);
            all.sort_by(|a, b| key(a).cmp(&key(b)));
            all.into()
        });
        let from = all.partition_point(|at| key(at) < Some((modules, whole.unwrap_or_default())));
        let is_one = move |at: &&u32| {
            key(at).is_some_and(|it| it.0 == modules && whole.is_none_or(|whole| it.1 == whole))
        };
        all[from..].iter().take_while(is_one).map(row)
    }

    /// Whether it is the module of that number or leads to it, by the nodes that it holds. `known`: [`Kept::reaches`] of that module.
    fn reaches(&self, number: u32, known: &mut Vec<Option<bool>>) -> bool {
        // (a node, and how many of those that it leads to have been taken up)
        let (mut path, mut yes) = (vec![(self, 0)], false);
        while let Some((node, at)) = path.last_mut() {
            yes |= node.number == number;
            match node.leads_to.get(*at).filter(|_| !yes) {
                Some((next, _, serial)) => {
                    *at += 1;
                    match known.get(*serial as usize) {
                        Some(Some(told)) => yes = *told,
                        _ => path.push((next, 0)),
                    }
                }
                None => {
                    if node.serial != NOT_KEPT {
                        let serial = node.serial as usize;
                        known.resize(known.len().max(serial + 1), None);
                        known[serial] = Some(yes);
                    }
                    path.pop();
                }
            }
        }
        yes
    }

    /// Whether it is a part that shows nothing, so that no item can be named through it. A module that a `mod` line keeps private goes by that line, and this says no.
    fn shows_nothing(&self) -> bool {
        self.private_to.as_deref() == Some(&*self.module)
    }
}

/// Freed by a loop: a node holds those of its module's imports, as deep as modules import one another.
impl Drop for Node {
    fn drop(&mut self) {
        let mut held = Vec::from_iter(std::mem::take(&mut self.leads_to).into_its_own());
        while let Some((node, ..)) = held.pop() {
            if let Some(mut last_use) = Arc::into_inner(node) {
                held.extend(std::mem::take(&mut last_use.leads_to).into_its_own());
            }
        }
    }
}

/// The nodes of a session's modules, by the modules' names. The checking loop's graph and each [`Around`] hold the one list; so do a host's entry and, for as long as that entry lasts, the table
/// ([`super::Table::in_an_entry_over`]).
#[derive(Default)]
pub(crate) struct Nodes(std::sync::Mutex<Kept>);

#[derive(Default)]
struct Kept {
    /// by number: the newest node of each module that has one
    nodes: Vec<Option<Arc<Node>>>,
    numbers: crate::hash::TextMap<Arc<str>, u32>,
    /// how many nodes have been kept
    serials: u32,
    /// By a module's number, and then by a node's serial: [`Node::reaches`], if that has been asked.
    reaches: crate::hash::Map<u32, Arc<std::sync::Mutex<Vec<Option<bool>>>>>,
    denoted: Denoted,
    /// what the nodes' lists share
    pieces: crate::pieces::Pieces<LedTo, A_PIECE>,
}

/// For [`Kept::may_be_denoted`].
#[derive(Default)]
struct Denoted {
    asked: u32,
    /// of the names that rows denote
    sums: crate::hash::Set<u64>,
    /// the numbers of the modules whose rows are not yet among them
    new: Vec<u32>,
}

impl Kept {
    fn node(&self, module: &str) -> Option<&Arc<Node>> {
        (self.nodes.get(*self.numbers.get(module)? as usize))?.as_ref()
    }

    /// `false`: no row of a module kept here denotes one of `names`. (The rows are gone through only from the eighth asking on: for fewer a walk is cheaper.)
    fn may_be_denoted<'n>(&mut self, mut names: impl Iterator<Item = &'n str>) -> bool {
        let sum = |name: &str| {
            let mut sum = crate::checksum::Xxh64::new();
            sum.update(name.as_bytes());
            sum.finish()
        };
        let Denoted { asked, sums, new } = &mut self.denoted;
        *asked += 1;
        if *asked < 8 {
            return true;
        }
        // (of a module with two nodes the newer, which says the same)
        for node in new.drain(..).flat_map(|it| &self.nodes[it as usize]) {
            (node.rows().filter_map(Row::whole)).for_each(|it| _ = sums.insert(sum(it.0)));
        }
        names.any(|name| sums.contains(&sum(name)))
    }

    /// A number for the module's name, from 0 up, so that a walk over many nodes hashes no name. A module that was left unopened and is opened later is given a second node, which says the same,
    /// while the nodes that were kept between the two hold the first: both have the one number.
    fn number(&mut self, module: &Arc<str>) -> u32 {
        let next = self.numbers.len() as u32;
        *self.numbers.entry(Arc::clone(module)).or_insert(next)
    }
}

/// (without the modules)
impl std::fmt::Debug for Nodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Nodes").finish_non_exhaustive()
    }
}

fn held<T>(it: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    (it.lock()).unwrap_or_else(std::sync::PoisonError::into_inner)
}

impl Nodes {
    fn held(&self) -> std::sync::MutexGuard<'_, Kept> {
        held(&self.0)
    }

    pub(crate) fn is_a_block(&self, module: &str) -> bool {
        self.of(module).is_some_and(|it| it.block.0 > 0)
    }

    pub(crate) fn of(&self, module: &str) -> Option<Arc<Node>> {
        self.held().node(module).cloned()
    }

    /// Drops the nodes of the file `module` and of its named blocks.
    pub(crate) fn forget(&self, module: &str) {
        let its = |it: &mut Arc<Node>| match it.block.0 {
            0 => *it.module == *module,
            file => it.module[..file] == *module,
        };
        (self.held().nodes.iter_mut()).for_each(|it| _ = it.take_if(its));
    }

    /// The longest beginning of `whole` ([`antt_text::show::may_be_its_module`]) that is the name of a module kept here, or is `in_hand`: the module that the checking loop has in hand has no node yet.
    pub(crate) fn module_of<'w>(&self, whole: &'w str, in_hand: Option<&str>) -> Option<&'w str> {
        let held = self.held();
        antt_text::show::may_be_its_module(whole)
            .find(|it| Some(*it) == in_hand || held.node(it).is_some_and(|it| it.block.0 == 0))
    }

    /// Keeps a node of `module`, in the place of an older one if there is one. `private_to`: the module at and below which alone it can be named.
    /// `passes_on`: the rows of its table under each spelling by which it passes on an item of another module, or a module.
    /// `leads_to`: the modules that its own lines and paths lead to. Each has its node by now, unless it could not be had.
    pub(crate) fn keep<'m>(
        &self,
        module: &str,
        private_to: Option<String>,
        passes_on: Vec<Row>,
        leads_to: impl Iterator<Item = &'m str>,
    ) {
        self.keep_by_numbers(module, (private_to, false), passes_on, leads_to.map(Err));
    }

    /// [`Nodes::keep`]. It gives the module's number, by which one of `leads_to` can be named in the place of its name.
    pub(crate) fn keep_by_numbers<'m>(
        &self,
        module: &str,
        (private_to, bare): (Option<String>, bool),
        mut passes_on: Vec<Row>,
        leads_to: impl Iterator<Item = Result<u32, &'m str>>,
    ) -> u32 {
        let mut held = self.held();
        let node = |next| match next {
            Ok(number) => held.nodes[number as usize].as_ref(),
            Err(name) => held.node(name),
        };
        let mut leads_to: Vec<LedTo> = leads_to.filter_map(node).map(led_to).collect();
        let in_a_block = |row: &mut Row| !its_block(row).is_empty();
        let mut of_blocks = Vec::from_iter(passes_on.extract_if(.., in_a_block));
        of_blocks.sort_by(|a, b| (its_block(a), a).cmp(&(its_block(b), b)));
        let blocks = held.keep_blocks((module, &private_to), &of_blocks, &leads_to);
        leads_to.extend(blocks);
        let blocks = (of_blocks, (0, false), bare);
        held.keep(module, private_to, passes_on, leads_to, blocks).1
    }
}

impl Kept {
    fn keep(
        &mut self,
        module: &str,
        private_to: Option<String>,
        passes_on: Vec<Row>,
        leads_to: Vec<LedTo>,
        blocks: (Vec<Row>, (usize, bool), bool),
    ) -> LedTo {
        let leads_to = (self.pieces).cut(leads_to, |it| Arc::as_ptr(&it.0));
        let module: Arc<str> = module.into();
        let (number, serial) = (self.number(&module), self.serials);
        self.serials += 1;
        (self.denoted.new).extend((!passes_on.is_empty()).then_some(number));
        let it = (module, number, serial);
        let node = Node::new(it, private_to, passes_on, leads_to, blocks);
        self.nodes.resize(self.numbers.len(), None);
        led_to(self.nodes[number as usize].insert(node))
    }

    /// Keeps a node for each block of `file` that `rows` tell of, which are in the order of the blocks' paths: each after the blocks of the file to which its rows lead, but for those around it.
    fn keep_blocks(
        &mut self,
        (file, private_to): (&str, &Option<String>),
        rows: &[Row],
        imports: &[LedTo],
    ) -> Vec<LedTo> {
        let blocks = Vec::from_iter(rows.chunk_by(|a, b| its_block(a) == its_block(b)));
        let at = |path: &str| (blocks.binary_search_by(|it| its_block(&it[0]).cmp(path))).ok();
        let is_shut = |k: usize| blocks[k][0].spelling.ends_with('.') && !blocks[k][0].public;
        let needs = |k: usize| {
            let below = |row: &Row| {
                let rest = row.whole()?.0.strip_prefix(file)?.strip_prefix('.')?;
                let (rest, own) = (format!("{rest}."), its_block(row));
                let mut ends = rest.rmatch_indices('.').map(|it| &rest[..=it.0]);
                ends.find_map(at)
                    .filter(|j| !own.starts_with(its_block(&blocks[*j][0])))
            };
            Vec::from_iter(blocks[k].iter().filter_map(below))
        };
        let (mut kept, mut begun) = (vec![None; blocks.len()], vec![false; blocks.len()]);
        let mut todo = Vec::from_iter((0..blocks.len()).map(|k| (k, false)));
        while let Some((k, ready)) = todo.pop() {
            if !ready {
                if !std::mem::replace(&mut begun[k], true) {
                    todo.push((k, true));
                    todo.extend(needs(k).into_iter().map(|j| (j, false)));
                }
                continue;
            }
            let (path, own) = (its_block(&blocks[k][0]), &blocks[k][0]);
            let whole = format!("{file}.{path}");
            // (the nearest block on the way that is not `pub` can be named in the one around it alone)
            let mut above = path.rmatch_indices('.').map(|it| &path[..=it.0]);
            let shut = above.find(|it| at(it).is_some_and(is_shut)).map(|it| {
                let shut = &whole[..file.len() + it.len()];
                shut[..shut.rfind('.').unwrap_or(0)].to_string()
            });
            let bare = |row: &Row| Row {
                spelling: row.spelling[path.len()..].into(),
                ..row.clone()
            };
            let its = blocks[k].iter().filter(|it| it.spelling != path).map(bare);
            let met = needs(k).into_iter().filter_map(|j| kept[j].clone());
            let leads_to = imports.iter().cloned().chain(met).collect();
            let block = (file.len(), own.spelling == path && own.is_an_item());
            let (whole, shut) = (&whole[..whole.len() - 1], shut.or(private_to.clone()));
            let block = (Vec::new(), block, false);
            kept[k] = Some(self.keep(whole, shut, its.collect(), leads_to, block));
        }
        kept.into_iter().flatten().collect()
    }
}

/// The modules that one module reaches through imports.
struct Reached {
    /// each after all that it leads to
    nodes: Vec<Arc<Node>>,
    /// by a module's number: where in `nodes` it stands, or [`NOT_REACHED`]
    place: Vec<u32>,
    /// the places in `nodes`, in the order of the modules' names, once asked for
    by_name: std::sync::OnceLock<Vec<u32>>,
    /// [`Reached::applying`]'s rows, by their places in `nodes` and in [`Node::applies`], in the order of what they denote
    applying: std::sync::OnceLock<Vec<(u32, u32)>>,
    /// the session's
    all: Arc<Nodes>,
    /// for each of `nodes`, [`Node::serial`]: kept here so that a walk need not open each node
    serials: Vec<u32>,
    /// for each of `nodes`, whether a row of another denotes it
    passed_on: Vec<bool>,
    /// for each of `nodes`, [`Around::a_path_leads_to`]
    by_a_path: Vec<bool>,
}

const NOT_REACHED: u32 = u32::MAX;
const NOT_KEPT: u32 = u32::MAX;

impl Reached {
    fn from<'n>(around: &'n Around) -> Reached {
        let first = around.first.iter();
        let numbers = around.nodes.held().numbers.len();
        let (mut place, mut begun) = (vec![NOT_REACHED; numbers], vec![false; numbers]);
        let (mut nodes, mut met): (Vec<Arc<Node>>, _) = (Vec::new(), Vec::new());
        // (a node, and whether all that it leads to has been put down)
        let mut todo: Vec<(&'n Arc<Node>, bool)> = first.map(|node| (node, false)).collect();
        while let Some((node, ready)) = todo.pop() {
            if ready {
                place[node.number as usize] = nodes.len() as u32;
                nodes.push(Arc::clone(node));
                met.push(node);
            } else if !std::mem::replace(&mut begun[node.number as usize], true) {
                todo.push((node, true));
                let new = (node.leads_to.iter()).filter(|(_, number, _)| !begun[*number as usize]);
                todo.extend(new.map(|(next, ..)| (next, false)));
            }
        }
        // (modules of one library mostly stand together)
        let mut last = ("", false);
        let by_a_path = |node: &'n Arc<Node>| {
            let below = node.module.strip_prefix(last.0);
            if !below.is_some_and(|it| it.starts_with('.')) {
                let library = first_name(&node.module);
                let mounted = || around.ways_to_the_mounted().contains_key(library);
                last = (library, around.may_begin_with(library) || mounted());
            }
            last.1 && around.sees(&node.private_to) && !node.shows_nothing()
        };
        let by_a_path = met.into_iter().map(by_a_path).collect();
        let mut reached = Reached {
            by_a_path,
            passed_on: vec![false; nodes.len()],
            serials: nodes.iter().map(|node| node.serial).collect(),
            nodes,
            place,
            by_name: Default::default(),
            applying: Default::default(),
            all: Arc::clone(&around.nodes),
        };
        let rows = (reached.nodes.iter().filter(|node| node.passes_on_a_module))
            .flat_map(|node| node.denoting(true, None));
        let denoted: Vec<usize> = (rows.filter_map(|row| reached.named(row.module()?))).collect();
        denoted
            .into_iter()
            .for_each(|at| reached.passed_on[at] = true);
        reached
    }

    /// Where in `nodes` the modules stand that are below the one at `above` in the tree of modules.
    fn below(&self, above: usize) -> impl Iterator<Item = usize> {
        let begins = format!("{}.", self.nodes[above].module);
        let module = |at: &u32| &*self.nodes[*at as usize].module;
        let by_name = self.by_name.get_or_init(|| {
            let mut by_name: Vec<u32> = (0..self.nodes.len() as u32).collect();
            by_name.sort_by(|a, b| module(a).cmp(module(b)));
            by_name
        });
        let first = by_name.partition_point(|at| module(at) < &*begins);
        (by_name[first..].iter())
            .take_while(move |at| module(at).starts_with(&begins))
            .map(|at| *at as usize)
    }

    /// The rows that give arguments to the item or module `denoted`, each with the place of the module that has it.
    fn applying(&self, denoted: (&str, bool)) -> impl Iterator<Item = (usize, &Row)> {
        let row = |&(at, k): &(u32, u32)| &self.nodes[at as usize].applies[k as usize];
        let key = move |it: &(u32, u32)| row(it).whole().map(|(whole, module)| (&**whole, module));
        let denoted = Some(denoted);
        let all = self.applying.get_or_init(|| {
            let of = |(at, node): (u32, &Arc<Node>)| {
                (0..node.applies.len() as u32).map(move |k| (at, k))
            };
            let mut all = Vec::from_iter((0..).zip(&self.nodes).flat_map(of));
            all.sort_by(|a, b| key(a).cmp(&key(b)));
            all
        });
        let from = all.partition_point(|it| key(it) < denoted);
        let upto = from + all[from..].partition_point(|it| key(it) == denoted);
        all[from..upto]
            .iter()
            .map(move |it| (it.0 as usize, row(it)))
    }

    /// Where in `nodes` the module `name` stands.
    fn named(&self, name: &str) -> Option<usize> {
        let number = *self.all.held().numbers.get(name)?;
        let at = self
            .place
            .get(number as usize)
            .filter(|at| **at != NOT_REACHED);
        at.map(|at| *at as usize)
    }

    /// `marked` says something of each of `nodes`: the one at `home` is marked, and each that reaches it.
    fn mark_what_reaches(&self, home: usize, marked: &mut [bool]) {
        let number = self.nodes[home].number;
        let known = Arc::clone(self.all.held().reaches.entry(number).or_default());
        let mut known = held(&known);
        // (one that reaches `home` stands after it)
        for (at, serial) in self.serials.iter().enumerate().skip(home) {
            let told = known.get(*serial as usize).copied().flatten();
            marked[at] |= told.unwrap_or_else(|| self.nodes[at].reaches(number, &mut known));
        }
    }
}

/// A walk over the modules that one module reaches, the nearest first, which goes only as far as it is asked to.
#[derive(Default)]
struct Near {
    met: Vec<Arc<Node>>,
    /// by a module's number: where in `met` it stands, or [`NOT_REACHED`]
    place: Vec<u32>,
    /// how many of `met` have been followed
    followed: usize,
}

impl Near {
    fn meets(&mut self, node: &Arc<Node>) {
        let number = node.number as usize;
        self.place
            .resize(self.place.len().max(number + 1), NOT_REACHED);
        if self.place[number] == NOT_REACHED {
            self.place[number] = self.met.len() as u32;
            self.met.push(Arc::clone(node));
        }
    }

    /// The node of the module of that number, if it is reached.
    fn to(&mut self, number: u32) -> Option<Arc<Node>> {
        loop {
            let at = self.place.get(number as usize);
            if let Some(met) = at.and_then(|at| self.met.get(*at as usize)) {
                return Some(Arc::clone(met));
            }
            let next = Arc::clone(self.met.get(self.followed)?);
            self.followed += 1;
            next.leads_to.iter().for_each(|it| self.meets(&it.0));
        }
    }
}

/// What an answer rests on in another module's table: the module, whether every row of it was in view or the `pub` rows alone, and the spelling that
/// was asked for. The empty spelling: which modules it passes on, and under which names.
pub(crate) type AskedOfATable = (String, bool, String);

/// An answer ([`Around::way_to`]), what it rests on, and [`Around::passed_on_by`].
type Answer = (Option<Spelling>, Vec<AskedOfATable>, Option<String>);

/// A text for a module and, if its last step is a row, that row: the place of the module that has it, and its spelling.
type Way = (String, Option<(usize, String)>);

/// What [`Around::written_toward`] gives: the best way to each module, and every way to the item's module, `home`.
type Toward = (Vec<Option<Way>>, Vec<Way>);

/// What lies around one module while it is checked ([`super::Shared::around`]).
pub struct Around {
    /// the module
    from: String,
    /// the libraries with whose names a path of its text may begin, sorted: its own, and those that this declares. `None`: there are no libraries,
    /// and a path may begin with any module's name
    libraries: Option<Arc<[String]>>,
    /// the modules that its `use` lines and the paths of its text lead to
    first: Vec<Arc<Node>>,
    /// the session's
    nodes: Arc<Nodes>,
    /// the children at which libraries are mounted: each one's whole name, the library, and to what it is private
    mounted: Arc<[(String, String, Option<String>)]>,
    /// what is mounted for the module's text
    mounts: Mounts,
    /// by library: the best way to it through those
    ways_to_the_mounted: std::sync::OnceLock<crate::hash::TextMap<String, String>>,
    /// the `pub` rows of the module's own table that its `use` lines made, once its scope check has ended ([`Around::passes_on`])
    own_rows: std::sync::OnceLock<Vec<Row>>,
    reached: std::sync::OnceLock<Reached>,
    near: std::sync::Mutex<Near>,
    /// for the module of the item that was asked about last, by its place among `reached`: [`Around::written_toward`]
    toward: std::sync::Mutex<Option<(usize, Toward)>>,
    /// the text is to name modules by `use` lines of its own, behind which no member covers a name ([`Around::beside`])
    by_use_lines: bool,
    /// where to look if no module that it reaches passes an item on
    afar: Arc<Tables>,
    /// the libraries through which a way from afar may lead
    within: std::sync::OnceLock<Within>,
    /// the answers so far
    answers: std::sync::Mutex<crate::hash::TextMap<String, Answer>>,
}

/// (without the modules around)
impl std::fmt::Debug for Around {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Around")
            .field("from", &self.from)
            .field("libraries", &self.libraries)
            .finish_non_exhaustive()
    }
}

impl Around {
    pub(crate) fn new(
        from: &str,
        libraries: Option<Arc<[String]>>,
        first: Vec<Arc<Node>>,
        nodes: Arc<Nodes>,
    ) -> Around {
        Around {
            from: from.to_string(),
            libraries,
            first,
            nodes,
            mounted: Default::default(),
            mounts: Default::default(),
            ways_to_the_mounted: Default::default(),
            own_rows: Default::default(),
            reached: Default::default(),
            near: Default::default(),
            toward: Default::default(),
            by_use_lines: false,
            afar: Default::default(),
            within: Default::default(),
            answers: Default::default(),
        }
    }

    pub(crate) fn with_mounts(self, mounts: Mounts) -> Around {
        Around { mounts, ..self }
    }

    pub(crate) fn with_afar(self, afar: Arc<Tables>) -> Around {
        Around { afar, ..self }
    }

    /// Whether the answer about `whole` may go by the headers of files which the module does not reach.
    pub(crate) fn files_may_tell(&self, whole: &str) -> bool {
        self.afar.files_may_tell(whole, &self.from)
    }

    /// The answers about those of `asked` that have one.
    pub(crate) fn told_by_files(
        &self,
        asked: std::collections::BTreeSet<String>,
    ) -> Vec<(String, Option<Spelling>)> {
        let answers = held(&self.answers);
        let told = |it: String| Some((answers.get(&it)?.0.clone(), it));
        Vec::from_iter(
            asked
                .into_iter()
                .filter_map(told)
                .map(|(way, it)| (it, way)),
        )
    }

    /// The answer about the item `whole` of the module `home` among the modules of other libraries, reached or not. (One of the module's own library may import it, and a path to that
    /// one would close a cycle.) No read holds what it rests on: whoever keeps the answer asks again.
    fn look_afar(&self, whole: &str, home: &Node, own: usize) -> Answer {
        type Met = std::collections::BTreeMap<String, (Option<String>, Vec<Row>)>;
        let name = first_name(&whole[own..]);
        let within = self.within.get_or_init(|| {
            let mounted =
                std::collections::BTreeSet::from_iter(self.mounted.iter().map(|it| &*it.1));
            let first = |it: &str| self.may_begin_with(it) || mounted.contains(it);
            self.afar.reached_from(&self.from, first)
        });
        let (mut met, mut asked) = (Met::new(), std::collections::BTreeSet::new());
        // a module, to what it is private, and the item's name there if it has the item
        let (its, private_to) = (Arc::<str>::from(&whole[..own - 1]), home.private_to.clone());
        let mut todo = vec![(its.to_string(), private_to, Some(name.to_string()))];
        let mut unfold = Vec::new();
        while let Some((module, private_to, name_there)) = todo.pop() {
            if !asked.insert((module.clone(), name_there.clone())) {
                continue;
            }
            met.entry(module.clone()).or_default().0 = private_to.clone();
            let node = Node::new(
                (module.as_str().into(), 0, NOT_KEPT),
                private_to,
                vec![],
                Default::default(),
                Default::default(),
            );
            let denotes = match (&name_there, self.path_to(&node)) {
                (Some(_), _) => {
                    todo.push((module.clone(), node.private_to.clone(), None));
                    &whole[..own + name.len()]
                }
                (None, Some(_)) => continue,
                (None, None) => {
                    // (from a module above, which may be passed on, `pub mod` lines lead down)
                    if let Some((above, _)) = module.rsplit_once('.')
                        && (node.private_to.as_ref()).is_none_or(|shut| shut.len() < above.len())
                    {
                        todo.push((above.to_string(), node.private_to.clone(), None));
                    }
                    &module
                }
            };
            let it = (&*module, name_there.as_deref());
            for row in self.afar.rows_for(it, &self.from, within) {
                if (self.nodes.of(&row.holder)).is_some_and(|it| it.shows_nothing()) {
                    continue;
                }
                if row.unfoldable {
                    unfold.push((row.holder.clone(), format!(".{}", row.spelling)));
                }
                let its = &mut met.entry(row.holder.clone()).or_default().1;
                let it = Row::new(row.spelling, denotes.into(), true, row.item.is_none());
                let name_there = row.item.map(|_| it.spelling.clone());
                todo.push((row.holder, row.private_to, name_there));
                its.extend((!its.contains(&it)).then_some(it));
            }
        }
        // (each after those that its rows denote)
        let (nodes, mut left) = (Arc::new(Nodes::default()), met.len());
        while left > 0 {
            let before = left;
            for (module, (private_to, rows)) in &met {
                let to = |row: &'_ Row| row.module().unwrap_or(&its).clone();
                let leads_to: Vec<Arc<str>> = rows.iter().map(to).collect();
                if nodes.of(module).is_none() && leads_to.iter().all(|it| nodes.of(it).is_some()) {
                    let leads_to = leads_to.iter().map(|it| &**it);
                    nodes.keep(module, private_to.clone(), rows.clone(), leads_to);
                    left -= 1;
                }
            }
            if left == before {
                break;
            }
        }
        let all = met.keys().filter_map(|module| nodes.of(module)).collect();
        let afar = Around {
            by_use_lines: self.by_use_lines,
            mounted: Arc::clone(&self.mounted),
            ..Around::new(&self.from, self.libraries.clone(), all, Arc::clone(&nodes))
        };
        let home = nodes.of(&its);
        let (way, asked, by) = home.map_or_else(Answer::default, |it| {
            afar.look_for_a_way_to(whole, &it, own)
        });
        let shut = |by: &String| match &way {
            Some(Spelling::Through(text)) => {
                !(unfold.iter()).any(|(holder, name)| holder == by && text.ends_with(name))
            }
            _ => true,
        };
        let by = by.filter(shut);
        (way, asked, by)
    }

    pub(crate) fn with_mounted(self, mounted: Arc<[(String, String, Option<String>)]>) -> Around {
