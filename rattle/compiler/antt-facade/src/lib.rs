// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt for a host in another language: plain functions over opaque types, numbers and slices.
//!
//! antt builds terms inside callbacks and under branded lifetimes, and neither can cross a language
//! boundary. So a host describes a [`Project`] as data, and [`check`] replays it when antt asks.
//!
//! The host gives each file, snippet and definition a *location id*, a number of its choice that
//! comes back in each [`Error`].

mod axioms;
mod check;
mod compute;
mod explain;
mod floors;
mod handles;
mod import_line;
mod imports;
mod interface;
mod levels;
mod library;
mod module;
mod order;
mod outline;
mod packed;
mod packer;
mod parsed;
mod parts;
mod pieces;
mod positions;
mod product;
mod project;
mod records;
mod replay;
mod report;
mod shares;
mod stacks;
mod term;
mod threads;
