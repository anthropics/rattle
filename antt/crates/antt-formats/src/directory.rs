// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The directory of a checked file: where each item begins, and what it needs.

use crate::bytes::{Reader, put_str, put_uint};

const MAGIC: &[u8; 4] = b"ADR2";

/// What kind of kernel item an entry of a [`Directory`] is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// with its place among the module's definitions (`antt_elab::session::numbered`)
    Definition(u32),
    Data,
    Record,
}

/// One kernel item of a checked file's body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// the byte of the items' stretch at which it begins (`antt_text::binary::Opened`)
    pub begins: usize,
    /// the kernel's name for it; a data declaration's is its first sort's (`antt_elab::artifact::item_name`)
    pub name: String,
    pub kind: Kind,
    /// the items of this file that it needs, by their numbers in the body, rising
    pub here: Vec<u32>,
    /// the items of other modules that it needs, by their numbers in [`Directory::outside`], rising
    pub outside: Vec<u32>,
    /// of the definition that holds a sealed constant's body
    pub statement: Option<Statement>,
}

/// What a definition needs that enters by its type alone.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Statement {
    /// As [`Entry::here`] and [`Entry::outside`], without what only its body mentions, and with the axioms of `rests_on` that a module declares.
    pub here: Vec<u32>,
    pub outside: Vec<u32>,
    /// the axioms that it rests on, by the kernel's names, sorted
    pub rests_on: Vec<String>,
}

/// The directory of one checked file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Directory {
    /// the body's items, in the body's order
    pub items: Vec<Entry>,
    /// the modules that own what stands in `outside`, sorted
    pub modules: Vec<String>,
    /// every item of another module that an item of this file needs: its module, by its number in `modules`, and its name
    /// ([`Entry::name`]); sorted
    pub outside: Vec<(u32, String)>,
}

impl Directory {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        put_uint(&mut out, self.modules.len() as u64);
        for module in &self.modules {
            put_str(&mut out, module);
        }
        put_uint(&mut out, self.outside.len() as u64);
        for (module, name) in &self.outside {
            put_uint(&mut out, u64::from(*module));
            put_str(&mut out, name);
        }
        put_uint(&mut out, self.items.len() as u64);
        for item in &self.items {
            put_uint(&mut out, item.begins as u64);
            put_str(&mut out, &item.name);
            // (0: a data declaration; 1: a record; from 2 on: a definition's place and 2)
            put_uint(
                &mut out,
                match item.kind {
                    Kind::Data => 0,
                    Kind::Record => 1,
                    Kind::Definition(place) => u64::from(place) + 2,
                },
            );
            put_uint(&mut out, u64::from(item.statement.is_some()));
            let alone = (item.statement.iter()).flat_map(|s| [&s.here, &s.outside]);
            for needs in [&item.here, &item.outside].into_iter().chain(alone) {
                put_uint(&mut out, needs.len() as u64);
                for need in needs {
                    put_uint(&mut out, u64::from(*need));
                }
            }
            if let Some(statement) = &item.statement {
                put_uint(&mut out, statement.rests_on.len() as u64);
                for axiom in &statement.rests_on {
                    put_str(&mut out, axiom);
                }
            }
        }
        out
    }

    /// Which of the file's items MAY REST on something that is marked: an item one of whose needs in another module `marked` says yes of (asked by that
    /// module's name and the item's), or one of whose needs in this file may rest so. By the items' numbers in the body.
    ///
