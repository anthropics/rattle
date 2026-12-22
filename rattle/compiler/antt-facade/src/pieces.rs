



















































                *known = place.max(*known);
                ..BuiltModule::default()
                ..pub_use(module, item)
                ..pub_use(name, item)
                applied: applied.clone(),
                applied: has_level.then(|| (module.split('.').count(), level())),
                column,
                continue;
                false => (number_for(first, count) + number_for(own, spread)) % count,
                floor: if has_further_levels { 0 } else { floor },
                has_further_levels,
                kept.push(definition);
                layer,
                let known = found.entry(name).or_default();
                let placed = definition.names().map(|item| (item.clone(), own.clone()));
                module.below.extend(placed);
                true => number_for(own, count),
                uses,
            (column, layer) = (0, layer_in(0).max(WIDE_LAYERS));
            (name, piece.has_line(), items.collect())
            (numbers[index], is_early[index]) = (round * MOST_PIECES + number, true);
            ..Pieces::passing_on(passed_on(module))
            all,
            all: BTreeMap::new(),
            ALONE + number_for(first, ALONE)
            cited.iter().map(after).max().unwrap_or(has_further_levels.into())
            copy_needed(module, &mut rest);
            copy_needed(module, it);
            emptied: None,
            false => must_move(module, &places, threads),
            for name in definition.names() {
            if (MOST_PIECES..ALONE).contains(&number) {
            if keeps && !moves {
            it.definitions.shrink_to_fit();
            kept: HashSet::new(),
            let (own, first) = (&module.definitions[index], &module.definitions[firsts[index]]);
            let after = |it: &&Place| it.layer + u32::from((it.has_further_levels, it.column) != kind);
            let applied = has_line.then(|| (2, level()));
            let floor = definition.signature.least.constant;
            let items = piece.definitions.iter().flat_map(Definition::names);
            let kind = (has_further_levels, column);
            let mut rest = module.with_no_items();
            let names = part.definitions.iter().flat_map(Definition::names);
            let number = match is_shared(index) {
            let own = format!("{start}{number}");
            let piece = by_place.entry(place);
            let piece = piece.or_insert_with(|| module.with_no_items());
            let piece = pieces.entry(own).or_insert_with(|| module.with_no_items());
            let place = Place {
            let placed = names.map(|item| (item.clone(), own.clone()));
            let spread = (sizes[firsts[index]] / EARLY_OF_ONE_SET).next_power_of_two();
            module.below.extend(placed);
            None => BuiltModule {
            number_for(first, count)
            passed_on,
            piece.below.insert(item.clone(), name.clone());
            piece.cited_floors.insert(key, floor.clone());
            piece.definitions.push(definition);
            piece.definitions.push(definition);
            pieces.insert(name.to_string(), rest);
            pieces.insert(own, part);
            postorder(&edges, index, &mut moves);
            postorder(edges, index, &mut stays);
            rest.definitions = kept;
            return BuiltModule::default();
            return None;
            Some(kept) => kept.header(uses),
            true => vec![true; places.len()],
            uses.extend(items.into_iter().map(|item| BuiltUse {
            uses.push(BuiltUse {
            }
            }
            }
            }));
            });
            },
            };
            };
        (kept, below, &self.passed_on).hash(&mut contents);
        (piece.floor, piece.has_no_line) = (place.floor, place.has_further_levels);
        // What the module keeps has to give it a line, from which its pieces get their level.
        contents.sha256()
        copy_needed(module, &mut piece);
        for ((definition, place), moves) in definitions.into_iter().zip(places).zip(moves) {
        for (definition, number) in definitions.into_iter().zip(numbers) {
        for (module, item, has_level) in &self.passed_on {
        for (name, has_line, items) in self.below(own) {
        for (own, part) in divided.map_or_else(whole, |it| it.all) {
        for definition in &cycle {
        for index in low {
        format!("_{number}_")
        format!("{number:03}")
        format!("{}_{}_{further}_{}", self.layer, self.floor, self.column)
        found.flatten().copied().collect()
        if !kept.is_empty() {
        if column > 0 && layer >= WIDE_LAYERS {
        if is_check || definition.snippet_ids().next().is_some() {
        if is_set_apart(own) && !self.all.is_empty() {
        if let Some(floor) = module.cited_floors.get(&key) {
        if let Some(name) = module.below.get(item).filter(|_| *path == module.path) {
        if place.floor > 0 || place.has_further_levels {
        if signatures.all(|it| it.further.is_empty() && it.least.constant == 0) {
        is_private: bool,
        kept.flat_map(|it| it.0.names()).cloned().collect()
        let (mut by_place, mut kept) = (BTreeMap::new(), Vec::new());
        let (mut uses, kept) = (Vec::new(), self.all.get(own));
        let below = Vec::from_iter(self.below(own));
        let cited = cycle.iter().flat_map(|it| it.cited_in(&module.path));
        let cited = Vec::from_iter(cited.filter_map(|item| found.get(item)));
        let count = (low.len() / DEFINITIONS_PER_EARLY_PIECE).next_power_of_two().min(MOST_PIECES);
        let definitions = std::mem::take(&mut module.definitions);
        let definitions = std::mem::take(&mut module.definitions);
        let divided = divides.and_then(|threads| Pieces::take_as(&start, &mut piece, threads));
        let divides = is_private.then_some(threads);
        let first = &module.definitions[together.iter().copied().min().unwrap_or_default()];
        let first = together.iter().copied().min().unwrap_or_default();
        let found = names.filter_map(|name| by_name.get(name));
        let from = module.imports.get(from)?.clone();
        let further = u8::from(self.has_further_levels);
        let has_further_levels = cycle.iter().any(|it| !it.signature.further.is_empty());
        let has_lemma = others(index).any(|it| module.definitions[it].opaque);
        let has_turn = |it: usize| round <= rounds[it] || is_shared(it);
        let is_check = definition.opaque && !is_cited[index] && !has_lemma;
        let is_low = |it: usize| edges[it].iter().all(|&to| to == it || is_early[to]);
        let keeps = all.any(|(it, moves)| !moves && !it.signature.has_no_level);
        let kept = module.definitions.iter().zip(moves).filter(|it| !it.1);
        let kept = self.all.get(own).map(|kept| kept.identity(roots));
        let key = (path.clone(), item.clone());
        let later = module.withheld.range((snippet, String::new())..);
        let layer_in = |column| {
        let level = || kept.map_or_else(Passes::same, |_| level_of_the_line());
        let low = Vec::from_iter(waiting.extract_if(.., |it| has_turn(*it) && is_low(*it)));
        let moves = match is_private {
        let moves = must_move(module, places, threads);
        let mut all = module.definitions.iter().zip(&moves);
        let mut column = column_of(&cycle);
        let mut contents = Bytes::default();
        let mut layer = layer_in(column);
        let mut pieces = BTreeMap::new();
        let mut pieces = name_by_place(name, module, by_place, number, divides);
        let mut signatures = module.definitions.iter().map(|it| &it.signature);
        let names = definition.names().chain(definition.cited_in(&module.path));
        let number = if together.len() >= many {
        let number = |place: &Place| delimited(place.layer + 100) + &delimited(place.floor);
        let numbers = assign(module, threads)?;
        let own = later.take_while(|(location_id, _)| *location_id == snippet);
        let pieces = self.all.iter().filter(move |(name, _)| *name != own);
        let places = places(module, |_| 0, threads);
        let start = format!("{parent}{PIECE}{}", number(&place));
        let threads = threads.min(pieces.len());
        let whole = || BTreeMap::from([(start, piece)]);
        low.iter().filter(|it| !is_shared(**it)).for_each(|&it| sizes[firsts[it]] += 1);
        match kept {
        module: &mut Module,
        name: &str,
        others.iter().for_each(|&other| neighbors[other].push(index));
        piece.withheld.extend(own.cloned());
        Pieces {
        Pieces {
        pieces.map(|(name, piece)| {
        Pieces::take_as(&format!("{name}{PIECE}"), module, threads)
        return None;
        sizes.fill(0);
        Some((from, item.clone(), module.passes_level_to(item)))
        Some(Pieces::new(pieces, module))
        Some(Pieces::new(pieces, module))
        threads: usize,
        threads::for_each(pieces.values_mut(), threads, |it| {
        together.iter().for_each(|&index| numbers[index] = number);
        together.iter().for_each(|&it| firsts[it] = first);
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
        })
        });
        };
        };
        };
    (0..edges.len()).flat_map(others).for_each(|it| is_cited[it] = true);
    ) -> Option<Pieces> {
    // A set's early definitions lie in few pieces, so that an edit of it leaves most pieces alone.
    // Definitions mostly share one copy of a citation.
    /// A layered module without its definitions, and their names in order.
    /// also divides each large piece. Otherwise the module keeps those that have neither and that no piece
    /// By antt's own names for them. What the module keeps is among them, under its own name.
    /// cites.
    /// Each piece but what the module keeps, with whether it has a line and the items that it declares.
    /// Each piece's name is `start` and a number.
    /// Of the module itself.
    /// Returns the module itself, which passes on its pieces' items and their level parameter.
    /// Takes a private module's definitions, unless it has too few. `name` is antt's own name for it.
    /// Takes the module's definitions, unless none has a bound or a further level. With `is_private`, it
    /// The items that `by_level` would leave in an exported module, which goes by the places' levels alone.
    /// The two kinds of definition can't share a module, so they take turns. So do the columns.
    /// Those of its items that it would declare itself if it weren't layered.
    /// What the module passes on from others.
    by_place: BTreeMap<Place, Module>,
    cited.any(|item| definition.names().any(|own| own == item))
    column: u64,
    column_of: impl Fn(&[&Definition]) -> u64,
    divides: Option<usize>,
    first.into_iter().chain(later).collect()
    floor: u32,
    fn take_as(start: &str, module: &mut Module, threads: usize) -> Option<Pieces> {
    for (index, definition) in module.definitions.iter().enumerate() {
    for (index, others) in edges.iter().enumerate() {
    for (index, place) in places.iter().enumerate() {
    for (path, item, _) in cited.filter(|it| seen.insert(ptr::from_ref(*it))) {
    for (place, mut piece) in by_place {
    for cycle in module.groups(threads) {
    for round in 1..=ROUNDS_FOR_SHARED {
    for snippet in snippets() {
    for together in joined(&edges, (0..total).map(is_shared).collect()) {
    for together in joined(&edges, is_early) {
    has_further_levels: bool,
    huge.flatten().for_each(|&it| rounds[it] = ROUNDS_FOR_HUGE);
    if number < 1000 {
    if total < 4 * DEFINITIONS_PER_PIECE {
    layer: u32,
    let (mut firsts, mut sizes) = (vec![0; total], vec![0_usize; total]);
    let (mut numbers, mut is_early) = (vec![0; total], vec![false; total]);
    let by_name = module.by_name();
    let cited = piece.definitions.iter().flat_map(Definition::cited);
    let count = (total / DEFINITIONS_PER_PIECE).next_power_of_two().min(MOST_PIECES);
    let edges = leads_to(module, threads);
    let edges = leads_to(module, threads);
    let first = parts.next();
    let huge = large.iter().filter(|it| it.len() >= HUGE.max(total / count));
    let is_free = |it: usize| is_shared(it) || !stays[it];
    let is_in_number = |it: char| it.is_ascii_digit() || it == '_';
    let is_shared = |it: usize| module.definitions[it].name.starts_with(SHARED);
    let large = joined(&edges, vec![false; total]).into_iter().filter(|it| it.len() >= many);
    let large = Vec::from_iter(large);
    let later = parts.map(|part| part.trim_start_matches(is_in_number));
    let many = MANY_TOGETHER.max(total / count / 4);
    let may_move = |&it: &usize| is_free(it) && !cites_itself(module, &module.definitions[it]);
    let message = message.replace(&format!("{LAYERS}{PIECE}"), PIECE);
    let mut cited = definition.cited_in(&module.path);
    let mut found = HashMap::<&String, Place, FixedState>::default();
    let mut is_cited = vec![false; edges.len()];
    let mut moves = vec![false; edges.len()];
    let mut name = Bytes::default();
    let mut neighbors = edges.to_vec();
    let mut parts = message.split(PIECE);
    let mut pieces = BTreeMap::new();
    let mut rounds = vec![EARLY_ROUNDS; total];
    let mut seen = HashSet::with_hasher(FixedState::default());
    let mut stays = vec![false; edges.len()];
    let mut waiting = Vec::from_iter(large.into_iter().flatten().filter(may_move));
    let named = |(from, item): &(Path, String)| {
    let others = |index: usize| edges[index].iter().copied().filter(move |it| *it != index);
    let place_of = |it: &Definition| found.get(&it.name).copied().unwrap_or_default();
    let sets = (0..edges.len()).map(|first| postorder(&neighbors, first, &mut is_left_out));
    let snippets = || piece.definitions.iter().flat_map(Definition::snippet_ids);
    let stays = beside_messages(module, &edges);
    let total = module.definitions.len();
    module.contains(PIECE)
    module.definitions.iter().map(place_of).collect()
    module.passed_on.iter().filter_map(named).collect()
    module: &Module,
    module: &mut Module,
    moves
    name.finish() as usize % count
    name.write(definition.name.as_bytes());
    number: impl Fn(&Place) -> String,
    parent: &str,
    piece.authors_imports = Arc::new(module.authors_imports.only_for(snippets()));
    pieces
    pub(crate) all: BTreeMap<String, Module>,
    pub(crate) emptied: Option<Box<(Module, Vec<String>)>>,
    pub(crate) fn below(&self, own: &str) -> impl Iterator<Item = (&String, bool, BTreeSet<&String>)> {
    pub(crate) fn by_level(
    pub(crate) fn header(&self, own: &str) -> BuiltModule {
    pub(crate) fn identity(&self, own: &str, roots: &Sum) -> String {
    pub(crate) fn kept_by_level(module: &Module, places: &[Place], threads: usize) -> HashSet<String> {
    pub(crate) fn new(all: BTreeMap<String, Module>, module: &Module) -> Pieces {
    pub(crate) fn number_in_layers(&self) -> String {
    pub(crate) fn passing_on(passed_on: Vec<PassedOn>) -> Pieces {
    pub(crate) fn take(name: &str, module: &mut Module, threads: usize) -> Option<Pieces> {
    pub(crate) kept: HashSet<String>,
    pub(crate) passed_on: Vec<PassedOn>,
    sets.filter(|it| !it.is_empty()).collect()
    Some(numbers)
    stays
    threads: usize,
    threads::map(&module.definitions, threads, |definition| {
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
    } else {
    })
    };
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
) -> BTreeMap<String, Module> {
) -> Vec<Place> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The number of pieces doesn't go by the threads, so that those change no output.
//!
//! A large module is divided since antt mostly checks a module on one thread. Such a piece cites only
//! Divides a generated module into pieces. Each is a private child of the module, which passes on all
//! each item that is passed on. But a large one is divided in layers (`pieces/layers.rs`).
//! earlier ones. One whose definitions differ in their levels is divided by those, since antt takes a bound
//! only on a module's first line. An exported one keeps what it can, since an interface has a row for
//! their items, so whoever imports it sees the same definitions under the same names.
/// A piece's name is its module's, this and a number.
/// and what is still large gets a piece apart. Namesakes lead to each other, so neither is among the lowest.
/// antt's name for a module, one of its items, and whether that is given the level.
/// any namesake. Where that would join too many, the lowest get earlier pieces, numbered after the others,
/// By its name, so that most edits elsewhere leave it in place, and so in antt's cache.
/// digits and underscores, which `without_pieces` removes. With threads, it divides each large piece.
/// For a set that is as large as an average piece, and as `HUGE`, which would otherwise be the last to end.
/// For each definition, its namesakes and those that it cites.
/// Gives a piece what its module knows of its snippets and of the items that it cites. So it imports only the
/// greater depth, and no author's text names them.
/// Has a message name each piece by its module, which is all that an author knows.
/// Names each piece as a child of `parent`, and tells it where the earlier ones' items are. A number has only
/// No round follows these, for any set.
/// piece. An opaque one that nothing here cites may be a check of such a text, unless it rests on a lemma.
/// pieces that it needs, and an edit to another piece doesn't change its hash.
/// Returns each definition's piece, unless there are too few. It shares one with those that it cites, and with
/// Spells a number so that its end is clear, whatever follows it. `without_pieces` removes these characters.
/// The few definitions from this layer on share the first column.
/// The first number of a piece for a large set. Two such sets seldom get the same.
/// The names of the generator's definitions for many functions begin with this. They cite each other to a
/// The sets of definitions that lead to each other in either direction, but not through one that is left out.
/// Whether a message about an author's text may name each definition, which it does more briefly in the same
/// Whether each definition has a bound or a further level, or else such a one leads to it or to a namesake.
/// Which piece has a definition. It cites only its own and earlier ones.
const ALONE: usize = 1 << 16;
const DEFINITIONS_PER_EARLY_PIECE: usize = 8;
const DEFINITIONS_PER_PIECE: usize = 32;
const EARLY_OF_ONE_SET: usize = 16;
const EARLY_ROUNDS: usize = 2;
const HUGE: usize = 256;
const MANY_TOGETHER: usize = 64;
const MOST_PIECES: usize = 32;
const PIECE: &str = ".piece'";
const ROUNDS_FOR_HUGE: usize = 5;
const ROUNDS_FOR_SHARED: usize = 64;
const SHARED: &str = "crate-";
const WIDE_LAYERS: u32 = 10;
fn assign(module: &Module, threads: usize) -> Option<Vec<usize>> {
fn beside_messages(module: &Module, edges: &[Vec<usize>]) -> Vec<bool> {
fn cites_itself(module: &Module, definition: &Definition) -> bool {
fn copy_needed(module: &Module, piece: &mut Module) {
fn delimited(number: u32) -> String {
fn joined(edges: &[Vec<usize>], mut is_left_out: Vec<bool>) -> Vec<Vec<usize>> {
fn leads_to(module: &Module, threads: usize) -> Vec<Vec<usize>> {
fn must_move(module: &Module, places: &[Place], threads: usize) -> Vec<bool> {
fn number_for(definition: &Definition, count: usize) -> usize {
fn passed_on(module: &Module) -> Vec<PassedOn> {
impl Pieces {
impl Place {
pub(crate) fn is_piece(module: &str) -> bool {
pub(crate) fn name_by_place(
pub(crate) fn places(
pub(crate) fn without_pieces(message: &str) -> String {
pub(crate) mod homes;
pub(crate) mod layers;
pub(crate) mod stand_ins;
pub(crate) struct Pieces {
pub(crate) struct Place {
pub(crate) type PassedOn = (String, String, bool);
use antt_elab::ast::Passes;
use antt_elab::plugin::BuiltModule;
use antt_elab::plugin::BuiltUse;
use antt_terms::store::FixedState;
use crate::module::Bytes;
use crate::module::Definition;
use crate::module::level_of_the_line;
use crate::module::Module;
use crate::module::pub_use;
use crate::module::Sum;
use crate::order::postorder;
use crate::pieces::layers::is_set_apart;
use crate::pieces::layers::LAYERS;
use crate::project::Path;
use crate::threads;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::HashSet;
use std::hash::Hash;
use std::hash::Hasher;
use std::ptr;
use std::sync::Arc;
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
