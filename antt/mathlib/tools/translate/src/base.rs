// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads base/NAMES.tsv, the table of Lean constants for which the base library has a declaration written by hand.
//! Gives the AnTT name of each part of an item: the table's if it has a row, else the one that names.rs makes.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::Mode;
use crate::util::*;
use std::sync::OnceLock;

/// The modules of base whose names translated text may use.
pub fn open_module(m: &str) -> bool { m.strip_prefix("ml.Base.").is_some_and(|m| ["Explicit", "Primitives", "Lemmas", "Data", "Classes", "Nat", "NatLaws", "Quot", "Inductive", "Paths", "Short", "Cases"].contains(&m.split('.').next().unwrap())) }
pub struct Row {
    /// For each level parameter: whether it is zero.
    pub pattern: Vec<bool>,
    pub part: String, pub antt: String, pub module: String,
    /// The mode and name of each binder, and those of its code if that follows.
    pub binders: Vec<(Mode, String, Option<(Mode, String)>)>,
    /// Its proofs have native shapes; else all are El.
    pub native: bool,
    /// How it unfolds: abbrev, unfoldable, shut, con or data.
    pub open: String,
}
static ROWS: OnceLock<Map<Name, Vec<Row>>> = OnceLock::new();
fn binder(s: &str) -> (Mode, String) {
    let mut c = s.chars();
    let m = match c.next() { Some('{') => Mode::Implicit, Some('⦃') => Mode::Inst, _ => Mode::Explicit };
    c.next_back();
    (m, c.as_str().into())
}
pub fn load(path: &str) {
