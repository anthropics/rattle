









                        .collect::<Result<_, _>>()?,
                        .map(|_| r.str().map(str::to_string))
                    .collect::<Result<Vec<_>, _>>()
                    .map(|_| below(r, of))
                    here: list(&mut r, n)?,
                    Kind::Data => 0,
                    Kind::Definition(place) => u64::from(place) + 2,
                    Kind::Record => 1,
                    outside: list(&mut r, outside.len())?,
                    put_str(&mut out, axiom);
                    put_uint(&mut out, u64::from(*need));
                    rests_on: (0..count(&mut r)?)
                    u32::try_from(place - 2).map_err(|_| "a place past the last id".to_string())?,
                &mut out,
                (0..count(r)?)
                ),
                0 => Kind::Data,
                1 => Kind::Record,
                begins,
                Err("the directory has bytes after its last entry: the file is damaged".into())
                false => Err("the directory counts more entries than it has bytes".into()),
                false => Err(format!("the directory points at entry {n} of {bound}")),
                false => None,
                for axiom in &statement.rests_on {
                for need in needs {
                here,
                items,
                kind,
                match item.kind {
                modules,
                name,
                needed_by[j as usize].push(k as u32);
                outside,
                outside: needs,
                place => Kind::Definition(
                put_uint(&mut out, needs.len() as u64);
                put_uint(&mut out, statement.rests_on.len() as u64);
                statement,
                todo.extend(&needed_by[k as usize]);
                true => Ok(n as u32),
                true => Ok(n),
                true => Some(Statement {
                }
                }
                }),
                },
            );
            .collect();
            .collect();
            .collect::<Result<Vec<_>, _>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .filter(|(_, item)| item.outside.iter().any(|&o| beyond[o as usize]))
            .map(|(k, _)| k as u32)
            .map(|(module, name)| marked(&self.modules[*module as usize], name))
            .map(|_| Ok((below(&mut r, modules.len())?, r.str()?.to_string())))
            .map(|_| r.str().map(str::to_string))
            // (0: a data declaration; 1: a record; from 2 on: a definition's place and 2)
            false => {
            for &j in &item.here {
            for needs in [&item.here, &item.outside].into_iter().chain(alone) {
            if !std::mem::replace(&mut may[k as usize], true) {
            if let Some(statement) = &item.statement {
            items.push(Entry {
            let (here, needs) = (list(&mut r, n)?, list(&mut r, outside.len())?);
            let alone = (item.statement.iter()).flat_map(|s| [&s.here, &s.outside]);
            let begins = r.uint()? as usize;
            let kind = match r.uint()? {
            let list = |r: &mut Reader<'_>, of: usize| {
            let n = r.uint()? as usize;
            let n = r.uint()?;
            let name = r.str()?.to_string();
            let stated = below(&mut r, 2)? == 1;
            let statement = match stated {
            match (n as usize) < bound {
            match n <= r.bytes.len() - r.pos {
            put_str(&mut out, &item.name);
            put_str(&mut out, module);
            put_str(&mut out, name);
            put_uint(
            put_uint(&mut out, item.begins as u64);
            put_uint(&mut out, u64::from(*module));
            put_uint(&mut out, u64::from(item.statement.is_some()));
            return Err("the directory does not begin with ADR2: the file is damaged".into());
            true => Ok(Directory {
            }
            }
            }
            }
            }
            }
            }
            }),
            });
            };
            };
            };
        // (a count is no more than the bytes that are left: nothing is reserved for a count that a damaged file states)
        // (needs may run in a circle, so the marks are carried back along them, each item once)
        fn below(r: &mut Reader<'_>, bound: usize) -> Result<u32, String> {
        fn count(r: &mut Reader<'_>) -> Result<usize, String> {
        for (k, item) in self.items.iter().enumerate() {
        for (module, name) in &self.outside {
        for _ in 0..n {
        for item in &self.items {
        for module in &self.modules {
        if r.take(4)? != MAGIC {
        let beyond: Vec<bool> = (self.outside.iter())
        let modules = (0..count(&mut r)?)
        let mut items = Vec::with_capacity(n);
        let mut may = vec![false; self.items.len()];
        let mut needed_by: Vec<Vec<u32>> = vec![Vec::new(); self.items.len()];
        let mut out = MAGIC.to_vec();
        let mut r = Reader { bytes, pos: 0 };
        let mut todo: Vec<u32> = (self.items.iter().enumerate())
        let n = count(&mut r)?;
        let outside = (0..count(&mut r)?)
        match r.pos == bytes.len() {
        may
        out
        put_uint(&mut out, self.items.len() as u64);
        put_uint(&mut out, self.modules.len() as u64);
        put_uint(&mut out, self.outside.len() as u64);
        while let Some(k) = todo.pop() {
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
    ///
    /// ([`Entry::name`]); sorted
    /// As [`Entry::here`] and [`Entry::outside`], without what only its body mentions, and with the axioms of `rests_on` that a module declares.
    /// every item of another module that an item of this file needs: its module, by its number in `modules`, and its name
    /// module's name and the item's), or one of whose needs in this file may rest so. By the items' numbers in the body.
    /// of the definition that holds a sealed constant's body
    /// the axioms that it rests on, by the kernel's names, sorted
    /// the body's items, in the body's order
    /// the byte of the items' stretch at which it begins (`antt_text::binary::Opened`)
    /// The directory that `bytes` hold. It is held to its own shape: every number that points into a list points at an entry of it.
    /// the items of other modules that it needs, by their numbers in [`Directory::outside`], rising
    /// the items of this file that it needs, by their numbers in the body, rising
    /// the kernel's name for it; a data declaration's is its first sort's (`antt_elab::artifact::item_name`)
    /// the modules that own what stands in `outside`, sorted
    /// What an item needs holds all that it mentions, so an item that truly rests on a marked one is among these. Needs hold partners too, so the answer may hold more.
    /// Which of the file's items MAY REST on something that is marked: an item one of whose needs in another module `marked` says yes of (asked by that
    /// with its place among the module's definitions (`antt_elab::session::numbered`)
    Data,
    Definition(u32),
    pub begins: usize,
    pub fn decode(bytes: &[u8]) -> Result<Directory, String> {
    pub fn encode(&self) -> Vec<u8> {
    pub fn may_rest(&self, marked: &dyn Fn(&str, &str) -> bool) -> Vec<bool> {
    pub here: Vec<u32>,
    pub here: Vec<u32>,
    pub items: Vec<Entry>,
    pub kind: Kind,
    pub modules: Vec<String>,
    pub name: String,
    pub outside: Vec<(u32, String)>,
    pub outside: Vec<u32>,
    pub outside: Vec<u32>,
    pub rests_on: Vec<String>,
    pub statement: Option<Statement>,
    Record,
    }
    }
    }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The directory of a checked file: where each item begins, and what it needs.
/// One kernel item of a checked file's body.
/// The directory of one checked file.
/// What a definition needs that enters by its type alone.
/// What kind of kernel item an entry of a [`Directory`] is of.
const MAGIC: &[u8; 4] = b"ADR2";
impl Directory {
pub enum Kind {
pub struct Directory {
pub struct Entry {
pub struct Statement {
use crate::bytes::{Reader, put_str, put_uint};
}
}
}
}
}
