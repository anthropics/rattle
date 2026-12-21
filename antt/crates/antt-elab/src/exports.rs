// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a module exports, read off its parse tree: one row for each name, with what the name is. Only declarations marked `pub`
//! are listed, a data type with its constructors. What a `pub use` passes on is not. A record's `pub` field is listed as `R.f`, the name of its projection, and a name of a `pub` block as `X.f`.

use crate::cst::{ConDecl, Cst, Decl, DeclId, FieldDecl, Mark};
use crate::token::{TokIx, Tokens};

/// One exported name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub name: String,
    pub module: String,
    /// `def` | `data` | `record` | `constructor` | `field` (a field's `name` is `Record.field`) |
    /// `ruleset`: [`What::word`] of `what`
    pub kind: &'static str,
    /// what the name is, as data
    pub what: What,
}

/// What an exported name is ([`Row::what`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum What {
    Def,
    Data,
    Record,
    Constructor,
    /// A record's `pub` field. The row's `name` is `Record.field`; these are its two parts, in the spelling that `name` has: `in` for a field written `«in»`.
    Field {
        record: String,
        field: String,
    },
    Ruleset,
    Unfolding,
}

impl What {
    /// The word for it ([`Row::kind`]).
    pub fn word(&self) -> &'static str {
        match self {
            What::Def => "def",
            What::Data => "data",
            What::Record => "record",
            What::Constructor => "constructor",
            What::Field { .. } => "field",
            What::Ruleset => "ruleset",
            What::Unfolding => "unfolding",
        }
    }
}

/// Every name module `module` (parsed from `src`) exports, in source order.
pub fn list(module: &str, src: &str, toks: &Tokens, cst: &Cst) -> Vec<Row> {
    let text = |t: TokIx| toks.declared(src, t).to_string();
    let mut out = Vec::new();
    let mut push = |name: String, what: What| {
        out.push(Row {
            name,
            module: module.to_string(),
            kind: what.word(),
            what,
        })
