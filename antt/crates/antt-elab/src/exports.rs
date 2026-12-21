





                                push(text(*n), What::Constructor);
                            for n in names {
                            let (record, field) = (record.clone(), text(*name));
                            push(format!("{record}.{field}"), What::Field { record, field });
                            }
                        ConDecl::Con { names, .. } => {
                        ConDecl::Fixity(_) => {}
                        FieldDecl::Field { name, .. } => {
                        FieldDecl::Field { public: None, .. } => {}
                        FieldDecl::Fixity(_) => {}
                        }
                        }
                    match c {
                    match f {
                    }
                    }
                // (no wildcard here or below: a new kind of clause must be decided on, not skipped)
                for c in &dd.cons.items {
                for f in &rd.fields.items {
                if !public => {}
                let record = text(rd.name);
                push(record.clone(), What::Record);
                push(text(dd.name), What::Data);
                work.push((*inner, public || matches!(mark, Mark::Pub)))
                }
                }
            // fixity, a `use` and a `mod` declare nothing; an `open` puts the fields it lists of one record
            // name them
            // none of these declares a name of its own: a clause belongs to the signature above it; a
            // not marked `pub`: nobody outside can name it
            // value in scope for the rest of its block and no further, so an importing file cannot
            Decl::Bundle { name, .. } => push(text(*name), What::Unfolding),
            Decl::Data(dd) => {
            Decl::Def { .. }
            Decl::Marked { mark, inner, .. } => {
            Decl::Module { body, .. } | Decl::Mutual(body) => work.append(&mut decls(&body.items)),
            Decl::Module { name: Some(_), .. } if !public => {}
            Decl::Record(rd) => {
            Decl::Ruleset { name, .. } => push(text(*name), What::Ruleset),
            Decl::Sig { .. }
            Decl::Sig { name, .. } => push(text(*name), What::Def),
            kind: what.word(),
            module: module.to_string(),
            name,
            what,
            What::Constructor => "constructor",
            What::Data => "data",
            What::Def => "def",
            What::Field { .. } => "field",
            What::Record => "record",
            What::Ruleset => "ruleset",
            What::Unfolding => "unfolding",
            | Decl::Bundle { .. }
            | Decl::Data(_)
            | Decl::Fixity(_)
            | Decl::Mod { .. }
            | Decl::Open(_) => {}
            | Decl::Record(_)
            | Decl::Ruleset { .. }
            | Decl::Unfolding { .. }
            | Decl::Use(_)
            }
            }
            }
        field: String,
        match cst.decl(d) {
        match self {
        out.push(Row {
        record: String,
        }
        }
        })
    // A worklist, since blocks nest to any depth. An entry is a declaration and whether `pub` stands in front of it.
    /// `def` | `data` | `record` | `constructor` | `field` (a field's `name` is `Record.field`) |
    /// `ruleset`: [`What::word`] of `what`
    /// A record's `pub` field. The row's `name` is `Record.field`; these are its two parts, in the spelling that `name` has: `in` for a field written `«in»`.
    /// The word for it ([`Row::kind`]).
    /// what the name is, as data
    Constructor,
    Data,
    Def,
    Field {
    let decls = |items: &[DeclId]| items.iter().rev().map(|&d| (d, false)).collect::<Vec<_>>();
    let mut out = Vec::new();
    let mut push = |name: String, what: What| {
    let mut work = decls(&cst.file);
    let text = |t: TokIx| toks.declared(src, t).to_string();
    out
    pub fn word(&self) -> &'static str {
    pub kind: &'static str,
    pub module: String,
    pub name: String,
    pub what: What,
    Record,
    Ruleset,
    Unfolding,
    while let Some((d, public)) = work.pop() {
    }
    }
    },
    };
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! are listed, a data type with its constructors. What a `pub use` passes on is not. A record's `pub` field is listed as `R.f`, the name of its projection, and a name of a `pub` block as `X.f`.
//! What a module exports, read off its parse tree: one row for each name, with what the name is. Only declarations marked `pub`
/// Every name module `module` (parsed from `src`) exports, in source order.
/// One exported name.
/// What an exported name is ([`Row::what`]).
impl What {
pub enum What {
pub fn list(module: &str, src: &str, toks: &Tokens, cst: &Cst) -> Vec<Row> {
pub struct Row {
use crate::cst::{ConDecl, Cst, Decl, DeclId, FieldDecl, Mark};
use crate::token::{TokIx, Tokens};
}
}
}
}
