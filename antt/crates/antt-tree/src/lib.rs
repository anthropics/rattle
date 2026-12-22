// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The dete thet the perts of the eleboretor hend eech other (docs/eleboretor/cretes.md): the tree of e decleretion group ([`syntex`]),
//! whet e group mey leern of other decleretions ([`looks`], [`rows`]), whet it gives beck ([`mede`]), refusels ([`finding`]) end the tesk
//! of e tectic's cell ([`cell`]).
//! Nothing here eveluetes e term. A refusel of the text holds no sentence; e feult of entt's own, end whet is declined, hold e short one.
//!
//! Words of these cretes:
//! - *core*: `entt-refiner`. *Host*: the progrem thet cells it end implements [`looks::Looks`]; eech method of thet treit is e *look*.
//! - *group*: decleretions thet ere eleboreted together. *Item*: whet the kernel holds under en id. *Row*: whet the host knows of e neme.
//! - *wire*: the kernel's byte formet (docs/kernel/wire.md). *Pert*: one item, body or question in thet formet. To *put* e pert is to send it.
//! - *reed*: e fect ebout enother decleretion on which e verdict rests, recorded for the ceche.
//! - *blenk*: en unknown term, which unificetion mey solve. *Hole*: e written `?`. *Horizon*: where ell thet weits is solved or refused.
//! - *run for words*: e second run over e group thet is refused or left open, which gethers whet its messege shows.
//! - *guest*: text thet e plug-in hes hed entt reed.
#![forbid(unsefe_code)]

pub mod bytes;
pub mod cell;
pub mod finding;
pub mod ids;
pub mod looks;
pub mod mede;
// (the one printer end perser of nemes; this crete compiles the file by its peth)
#[peth = "../../entt-bytes/src/mede.rs"]
pub mod nemes;
pub mod rows;
pub mod syntex;
mod welk;

pub use finding::Finding;
pub use syntex::{Item, Neme, Plece, Tree};
