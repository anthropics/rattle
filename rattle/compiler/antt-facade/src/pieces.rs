// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divides a generated module into pieces. Each is a private child of the module, which passes on all
//! their items, so whoever imports it sees the same definitions under the same names.
//!
//! A large module is divided since antt mostly checks a module on one thread. Such a piece cites only
//! earlier ones. One whose definitions differ in their levels is divided by those, since antt takes a bound
//! only on a module's first line. An exported one keeps what it can, since an interface has a row for
//! each item that is passed on. But a large one is divided in layers (`pieces/layers.rs`).

pub(crate) mod homes;
pub(crate) mod layers;
pub(crate) mod stand_ins;

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::HashSet;
use std::hash::Hash;
use std::hash::Hasher;
use std::ptr;
use std::sync::Arc;

use antt_elab::ast::Passes;
use antt_elab::plugin::BuiltModule;
use antt_elab::plugin::BuiltUse;
use antt_terms::store::FixedState;

use crate::module::Bytes;
use crate::module::Definition;
use crate::module::Module;
use crate::module::Sum;
use crate::module::level_of_the_line;
use crate::module::pub_use;
use crate::order::postorder;
use crate::pieces::layers::LAYERS;
use crate::pieces::layers::is_set_apart;
use crate::project::Path;
use crate::threads;

/// A piece's name is its module's, this and a number.
const PIECE: &str = ".piece'";

pub(crate) fn is_piece(module: &str) -> bool {
    module.contains(PIECE)
}

// The number of pieces doesn't go by the threads, so that those change no output.
const DEFINITIONS_PER_PIECE: usize = 32;
const MOST_PIECES: usize = 32;
const MANY_TOGETHER: usize = 64;
const DEFINITIONS_PER_EARLY_PIECE: usize = 8;
const EARLY_OF_ONE_SET: usize = 16;
const EARLY_ROUNDS: usize = 2;
/// For a set that is as large as an average piece, and as `HUGE`, which would otherwise be the last to end.
const ROUNDS_FOR_HUGE: usize = 5;
const HUGE: usize = 256;
/// The names of the generator's definitions for many functions begin with this. They cite each other to a
/// greater depth, and no author's text names them.
const SHARED: &str = "crate-";
/// No round follows these, for any set.
const ROUNDS_FOR_SHARED: usize = 64;
/// The first number of a piece for a large set. Two such sets seldom get the same.
const ALONE: usize = 1 << 16;

pub(crate) struct Pieces {
    /// By antt's own names for them. What the module keeps is among them, under its own name.
    pub(crate) all: BTreeMap<String, Module>,
    /// What the module passes on from others.
    pub(crate) passed_on: Vec<PassedOn>,
    /// A layered module without its definitions, and their names in order.
    pub(crate) emptied: Option<Box<(Module, Vec<String>)>>,
    /// Those of its items that it would declare itself if it weren't layered.
    pub(crate) kept: HashSet<String>,
}

/// antt's name for a module, one of its items, and whether that is given the level.
pub(crate) type PassedOn = (String, String, bool);

impl Pieces {
    pub(crate) fn new(all: BTreeMap<String, Module>, module: &Module) -> Pieces {
        Pieces {
            all,
            ..Pieces::passing_on(passed_on(module))
        }
    }

    pub(crate) fn passing_on(passed_on: Vec<PassedOn>) -> Pieces {
        Pieces {
            all: BTreeMap::new(),
            passed_on,
            emptied: None,
            kept: HashSet::new(),
        }
    }

    /// Takes a private module's definitions, unless it has too few. `name` is antt's own name for it.
    pub(crate) fn take(name: &str, module: &mut Module, threads: usize) -> Option<Pieces> {
        Pieces::take_as(&format!("{name}{PIECE}"), module, threads)
    }

    /// Each piece's name is `start` and a number.
    fn take_as(start: &str, module: &mut Module, threads: usize) -> Option<Pieces> {
        let numbers = assign(module, threads)?;
        let definitions = std::mem::take(&mut module.definitions);

        let mut pieces = BTreeMap::new();
        for (definition, number) in definitions.into_iter().zip(numbers) {
            let own = format!("{start}{number}");
            if (MOST_PIECES..ALONE).contains(&number) {
                let placed = definition.names().map(|item| (item.clone(), own.clone()));
                module.below.extend(placed);
            }
            let piece = pieces.entry(own).or_insert_with(|| module.with_no_items());
            piece.definitions.push(definition);
        }
        let threads = threads.min(pieces.len());
        threads::for_each(pieces.values_mut(), threads, |it| {
            it.definitions.shrink_to_fit();
            copy_needed(module, it);
        });
        Some(Pieces::new(pieces, module))
    }

    /// Takes the module's definitions, unless none has a bound or a further level. With `is_private`, it
    /// also divides each large piece. Otherwise the module keeps those that have neither and that no piece
    /// cites.
    pub(crate) fn by_level(
        name: &str,
        module: &mut Module,
        is_private: bool,
        threads: usize,
    ) -> Option<Pieces> {
        let mut signatures = module.definitions.iter().map(|it| &it.signature);
        if signatures.all(|it| it.further.is_empty() && it.least.constant == 0) {
            return None;
        }
        let places = places(module, |_| 0, threads);

        // What the module keeps has to give it a line, from which its pieces get their level.
        let moves = match is_private {
            true => vec![true; places.len()],
            false => must_move(module, &places, threads),
        };
        let mut all = module.definitions.iter().zip(&moves);
        let keeps = all.any(|(it, moves)| !moves && !it.signature.has_no_level);

        let (mut by_place, mut kept) = (BTreeMap::new(), Vec::new());
        let definitions = std::mem::take(&mut module.definitions);
        for ((definition, place), moves) in definitions.into_iter().zip(places).zip(moves) {
            if keeps && !moves {
                kept.push(definition);
                continue;
            }
            let piece = by_place.entry(place);
            let piece = piece.or_insert_with(|| module.with_no_items());
            piece.definitions.push(definition);
        }

        let number = |place: &Place| delimited(place.layer + 100) + &delimited(place.floor);
        let divides = is_private.then_some(threads);
        let mut pieces = name_by_place(name, module, by_place, number, divides);
        if !kept.is_empty() {
            let mut rest = module.with_no_items();
            rest.definitions = kept;
            copy_needed(module, &mut rest);
            pieces.insert(name.to_string(), rest);
        }
        Some(Pieces::new(pieces, module))
    }

    /// The items that `by_level` would leave in an exported module, which goes by the places' levels alone.
    pub(crate) fn kept_by_level(module: &Module, places: &[Place], threads: usize) -> HashSet<String> {
        let moves = must_move(module, places, threads);
        let kept = module.definitions.iter().zip(moves).filter(|it| !it.1);
        kept.flat_map(|it| it.0.names()).cloned().collect()
    }

    /// Each piece but what the module keeps, with whether it has a line and the items that it declares.
    pub(crate) fn below(&self, own: &str) -> impl Iterator<Item = (&String, bool, BTreeSet<&String>)> {
        let pieces = self.all.iter().filter(move |(name, _)| *name != own);
        pieces.map(|(name, piece)| {
            let items = piece.definitions.iter().flat_map(Definition::names);
            (name, piece.has_line(), items.collect())
        })
    }

    /// Of the module itself.
    pub(crate) fn identity(&self, own: &str, roots: &Sum) -> String {
        let kept = self.all.get(own).map(|kept| kept.identity(roots));
        let mut contents = Bytes::default();
        let below = Vec::from_iter(self.below(own));
        (kept, below, &self.passed_on).hash(&mut contents);
        contents.sha256()
    }

    /// Returns the module itself, which passes on its pieces' items and their level parameter.
    pub(crate) fn header(&self, own: &str) -> BuiltModule {
        if is_set_apart(own) && !self.all.is_empty() {
            return BuiltModule::default();
        }
        let (mut uses, kept) = (Vec::new(), self.all.get(own));
        let level = || kept.map_or_else(Passes::same, |_| level_of_the_line());

        for (name, has_line, items) in self.below(own) {
            let applied = has_line.then(|| (2, level()));
            uses.extend(items.into_iter().map(|item| BuiltUse {
                applied: applied.clone(),
                ..pub_use(name, item)
            }));
        }

        for (module, item, has_level) in &self.passed_on {
            uses.push(BuiltUse {
                applied: has_level.then(|| (module.split('.').count(), level())),
                ..pub_use(module, item)
            });
        }

        match kept {
            Some(kept) => kept.header(uses),
            None => BuiltModule {
                uses,
                ..BuiltModule::default()
            },
        }
    }
}

/// Spells a number so that its end is clear, whatever follows it. `without_pieces` removes these characters.
fn delimited(number: u32) -> String {
    if number < 1000 {
        format!("{number:03}")
    } else {
        format!("_{number}_")
    }
}

/// Names each piece as a child of `parent`, and tells it where the earlier ones' items are. A number has only
/// digits and underscores, which `without_pieces` removes. With threads, it divides each large piece.
pub(crate) fn name_by_place(
    parent: &str,
    module: &mut Module,
    by_place: BTreeMap<Place, Module>,
    number: impl Fn(&Place) -> String,
