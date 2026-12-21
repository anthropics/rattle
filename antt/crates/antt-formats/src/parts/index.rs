// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The index of a part. It follows from the clusters and from the table that the part shows, and each entry is read where it lies.

use super::{Lying, go_through_rests, reading};
use crate::bytes::{Reader, put_uint};
use crate::directory::{Entry, Kind};
use crate::hash::Digest;
use crate::head::Stated;
use crate::made::{Made, made_for, made_last, symbol_members};
use serde_json::Value;

const MAGIC: &[u8] = b"APX1";

/// The tables, in their order. Those whose entries say where something begins end with one more entry, which says where the last ends.
#[derive(Clone, Copy)]
pub enum Of {
    /// where it begins in the body (8 bytes), its checksum (8), how many items and how many shelved rows stand before it, where its links begin, its key's place in `Names` with its [`Holds`], and half of its SHA-256 (16)
    Clusters,
    /// where the text begins, the cluster, the shelved row that stands for the item or [`NONE`], and `super::Rests::whole`; sorted by the texts, which lack the module's name. A cluster with no item stands under its key.
    Names,
    /// of a shelved row: its item's place in `Names`, and its marks
    Rows,
    /// the module's place in `Modules`, where the rest of the name begins, and the hash; sorted
    List,
    Modules,
    /// the clusters that enter at the opening
    Opening,
    /// of each cluster: how many clusters enter with it, those, and the entries of the list that it needs
    Links,
    Texts,
    /// the shown table, less the rows that stay on the shelf
    Table,
}

pub const WIDTHS: [usize; 9] = [48, 44, 8, 40, 4, 4, 1, 1, 1];

pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Holds {
    /// items that enter at the opening
    Types,
    Definition,
    Record,
    RowsAlone,
}

pub const RECORD: u32 = 1;

pub const FIELD: u32 = 2;

pub const SEALED: u32 = 4;

pub const PATTERN: u32 = 8;

pub const INSTANCE: u32 = 16;

/// the table has a row for it, under its own name
pub const SHOWN: u32 = 32;

pub const UNFOLDS: u32 = 64;

/// from this bit on: how many levels the `module` line above it has
pub const LEVELS_AT: u32 = 8;

/// Half of the SHA-256 of `bytes`.
fn hash(bytes: &[u8]) -> [u64; 2] {
    let all = crate::hash::Sha256::digest(bytes).0;
    [0, 1].map(|at| u64::from_le_bytes(all.as_chunks().0[at]))
}

pub(super) fn sum(bytes: &[u8]) -> u64 {
    let mut sum = crate::checksum::Xxh64::new();
    sum.update(bytes);
    sum.finish()
}

/// The marks of a row, as far as the row itself tells them.
pub fn marks_of(row: &Value) -> u32 {
    let marks = [
        (row["kind"] == "record", RECORD),
        (row["kind"].get("field").is_some(), FIELD),
        (
            row["kernel"].get("sealed").is_some() || row["kind"] == "bundle",
            SEALED,
        ),
        (row["pattern"] == true, PATTERN),
        (row["instance"] == true, INSTANCE),
    ];
    // (`ModuleId::OF_THE_LINE` is `u32::MAX`)
    let line = Some(&row["module"][0]).filter(|it| it[0] == u32::MAX);
    let levels = line.and_then(|it| it[1].as_u64()).unwrap_or(0) as u32;
    marks.iter().filter(|it| it.0).map(|it| it.1).sum::<u32>() | levels << LEVELS_AT
}

/// The index of a part of `module`. `clusters` stand in their order from the byte `begins` of the body on; `table` is the interface line.
///
/// A part does not tell the top-level groups of its module. So the links go by names: what antt made for a declaration enters with the declaration, a symbol with the
/// definitions that unfold under it, and a shared motive or case with all that mentions it, as the functions of a `mutual` block do.
pub fn index_of(
    module: &str,
    (clusters, mut begins): (&[Lying<'_>], usize),
    table: &[u8],
) -> Result<Vec<u8>, String> {
    fn behind<'n>(module: &str, name: &'n str) -> &'n str {
        let rest = name
            .strip_prefix(module)
            .and_then(|it| it.strip_prefix('.'));
        rest.unwrap_or(name)
    }
    let (mut names, mut list, mut holds) = (Vec::new(), Vec::new(), Vec::new());
    for (c, k) in clusters.iter().zip(0u32..) {
        let had = names.len();
        let own = |name, it: super::Rests| names.push((name, k, NONE, it.whole));
        go_through_rests(&mut reading(c.lists), own, |of, name, whole| {
            list.push((of, name, whole))
        })?;
        let items = names.len() - had;
        holds.push(match (items, c.by_need) {
            (0, _) => (0, Holds::RowsAlone),
            (_, None) => (items, Holds::Types),
            _ if c.record => (items, Holds::Record),
            _ => (items, Holds::Definition),
        });
        if items == 0 {
            names.push((c.key, k, NONE, Digest([0; 32])));
        }
    }
    names.sort_by_key(|it| it.0);
    list.sort_unstable();
    list.dedup();
    let twice = (names.windows(2)).position(|it| it[0].0 == it[1].0 && it[0].3 != it[1].3);
    // (of two under one name, the later)
    let place = |names: &[(&str, u32, u32, Digest)], name: &str| {
        let at = names.partition_point(|it| it.0 <= name).checked_sub(1)?;
        (names[at].0 == name).then_some(at)
    };
    let number = |name| place(&names, behind(module, name)).map(|at| names[at].1);
    let (mut here, mut made) = (vec![Vec::new(); clusters.len()], Vec::new());
    for (c, k) in clusters.iter().zip(0u32..) {
        // (rows need rows, and all of those enter)
        if holds[k as usize].0 == 0 {
            continue;
        }
        for need in c.needs()? {
            let lacks = || format!("{} needs {need}, which does not stand before it", c.key);
            let j = number(need).filter(|j| *j < k).ok_or_else(lacks)?;
            here[k as usize].push(j);
            if matches!(made_last(need), Some(Made::Shared(_))) {
                here[j as usize].push(k);
            }
        }
        let members = symbol_members(c.key);
        let members = (members.iter()).filter_map(|it| place(&names, behind(module, it)));
        here[k as usize].extend(members.map(|at| names[at].1));
        if made_for(c.key) != c.key {
            made.push((made_for(c.key), k));
        }
    }
    made.sort_unstable();
    for group in made.chunk_by(|a, b| a.0 == b.0) {
        let all = (group.iter().map(|it| it.1)).chain(number(group[0].0));
        let last = all.clone().next_back().expect("a chunk is not empty");
        all.fold(last, |before, k| {
            here[before as usize].push(k);
            k
        });
    }
    let mut out: [Vec<u8>; 9] = Default::default();
    let put = |out: &mut [Vec<u8>; 9], of: Of, words: &[usize]| {
        for word in words {
            out[of as usize].extend((*word as u32).to_le_bytes());
        }
    };
    let (mut rows, mut items) = (Vec::new(), 0);
    for (k, c) in clusters.iter().enumerate() {
        let key = place(&names, behind(module, c.key)).filter(|at| names[*at].1 as usize == k);
        let key =
            key.ok_or_else(|| format!("what it holds under the name {} has no such item", c.key))?;
        out[0].extend((begins as u64).to_le_bytes());
        out[0].extend(sum(c.all).to_le_bytes());
        let links = out[Of::Links as usize].len();
        let words = [items, rows.len(), links, key << 2 | holds[k].1 as usize];
        put(&mut out, Of::Clusters, &words);
        out[0].extend(hash(c.all).map(u64::to_le_bytes).as_flattened());
        (begins, items) = (begins + c.all.len(), items + holds[k].0);
        let links = &mut out[Of::Links as usize];
        put_uint(links, here[k].len() as u64);
        (here[k].iter()).for_each(|j| put_uint(links, u64::from(*j)));
        go_through_rests(
            &mut reading(c.lists),
            |_, _| {},
            |of, name, _| {
                // (under no module's name: a further sort of a declaration that is listed by its first)
                if !of.is_empty() {
                    let at = list.partition_point(|it| (it.0, it.1) < (of, name));
                    put_uint(links, at as u64);
                }
            },
        )?;
        if let Holds::Types | Holds::RowsAlone = holds[k].1 {
            put(&mut out, Of::Opening, &[k]);
            continue;
        }
        let its = c.rows(false)?.unwrap_or_default();
        for row in its["globals"].as_array().into_iter().flatten() {
            let name = row["name"].as_str().unwrap_or_default();
            let at = place(&names, name).filter(|at| names[*at].1 as usize == k);
            let at = at.filter(|at| names[*at].2 == NONE).ok_or_else(|| {
                format!(
                    "the row `{name}` stands for no item that goes with {}",
                    c.key
                )
            })?;
            names[at].2 = rows.len() as u32;
            rows.push((at, marks_of(row)));
        }
    }
    out[0].extend([begins as u64, 0].map(u64::to_le_bytes).as_flattened());
    let words = [items, rows.len(), out[Of::Links as usize].len(), 0];
    put(&mut out, Of::Clusters, &words);
    out[0].extend([0; 16]);
    let mut table: Value =
        serde_json::from_slice(table).map_err(|_| "its interface line does not parse")?;
    let mut shown = 0;
    if let Some(uses) = table.get_mut("uses").and_then(Value::as_array_mut) {
        let alike = |a: &Value, b: &Value| a["spelling"] == b["spelling"];
        let alone = (uses.chunk_by(alike)).flat_map(|all| all.iter().map(|_| all.len() == 1));
        let mut alone = Vec::from_iter(alone).into_iter();
        uses.retain(|it| {
            let spelling = it["spelling"].as_str().unwrap_or_default();
            // (a named block's row goes by its item's name)
            let bare = crate::rows::at_the_blank(spelling).map_or(spelling, |it| it.1);
            let name = &*spelling.replace(' ', ".");
            let plain = alone.next() == Some(true)
                && (it["of"].as_str()).is_some_and(|of| of != name && behind(module, of) == name)
                && !(bare.contains(['@', '.']) || crate::atoms::has_a_hole(bare))
                && (it["pub"] == true && it["fixity"].is_null() && it.get("at").is_none())
                // ([`crate::rows::Use::home`]: in a joined part, an item of an older version may have the name of a set)
                && it["home"] == 4 * module.len();
            let row = place(&names, name).filter(|_| plain);
            let Some((row, unfolds)) = (row.and_then(|at| rows.get_mut(names[at].2 as usize)))
                .zip(it["unfoldable"].as_bool())
            else {
                return true;
            };
            row.1 |= SHOWN | if unfolds { UNFOLDS } else { 0 };
            shown += 1;
            false
        });
    }
    out[Of::Table as usize] = table.to_string().into_bytes();
    let text = |out: &mut [Vec<u8>; 9], text: &str| {
        let texts = &mut out[Of::Texts as usize];
        texts.extend(text.as_bytes());
        texts.len() - text.len()
    };
    for &(name, k, row, whole) in names.iter().chain([&("", 0, NONE, Digest([0; 32]))]) {
        let at = text(&mut out, name);
        put(&mut out, Of::Names, &[at, k as usize, row as usize]);
        out[Of::Names as usize].extend(whole.0);
    }
    for (name, marks) in rows {
        put(&mut out, Of::Rows, &[name, marks as usize]);
    }
    let modules = Vec::from_iter(list.chunk_by(|a, b| a.0 == b.0));
    let entries =
        (modules.iter().enumerate()).flat_map(|(m, its)| its.iter().map(move |it| (m, it)));
    for (m, &(_, name, whole)) in entries.chain([(0, &("", "", Digest([0; 32])))]) {
        let at = text(&mut out, name);
        put(&mut out, Of::List, &[m, at]);
        out[Of::List as usize].extend(whole.0);
    }
    for of in modules.iter().map(|its| its[0].0).chain([""]) {
        let at = text(&mut out, of);
        put(&mut out, Of::Modules, &[at]);
    }
    if names.len() >= 1 << 30 || out.iter().any(|it| it.len() > NONE as usize) {
        return Err("it is too large: divide the module".into());
    }
    let mut all = MAGIC.to_vec();
    let words = [shown, twice.map_or(NONE, |at| at as u32)];
    let words = words
        .into_iter()
        .chain(out.iter().map(|it| it.len() as u32));
    all.extend(words.flat_map(u32::to_le_bytes));
    out.iter().for_each(|it| all.extend(it));
    all.extend(sum(&all).to_le_bytes());
    Ok(all)
}

/// A part's index, where it lies.
#[derive(Clone, Copy)]
pub struct Index<'b> {
    pub module: &'b str,
    pub file: Held<'b>,
    pub at: Laid,
}

/// A part as it is held: its bytes, and the way to its clusters if those lack them.
#[derive(Clone, Copy)]
pub struct Held<'b>(pub &'b [u8], pub Option<&'b dyn Afar>);

/// The clusters of a part that are left in its file.
pub trait Afar: Sync {
    /// The bytes of the cluster `k`, which lie at this place among the clusters.
    fn cluster(&self, k: usize, at: std::ops::Range<usize>) -> Result<&[u8], String>;
    /// Of the file, and of the clusters.
    fn lengths(&self) -> (usize, usize);
}

impl<'b> Held<'b> {
    #[inline]
    pub fn bytes(self) -> &'b [u8] {
        self.0
    }
}

impl<'b, T: AsRef<[u8]> + ?Sized> From<&'b T> for Held<'b> {
    fn from(bytes: &'b T) -> Held<'b> {
        Held(bytes.as_ref(), None)
    }
}

/// How the index is laid out in the file.
#[derive(Clone, Copy)]
pub struct Laid {
    /// where the body begins, where the index does, where each table does, and where the last ends
    pub begins: [usize; 12],
    pub shown: u32,
    /// the place in `Names` of a name under which two items stand that rest on different things
    pub twice: u32,
}

#[inline]
pub fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(*bytes[at..].first_chunk().expect("within its entry"))
}

const DAMAGED: &str = "damaged: the part's index is not as it was written";

impl<'b> Index<'b> {
    pub fn read(file: Held<'b>, header: &'b Stated) -> Result<Index<'b>, String> {
        let mut r = reading(header.directory_bytes(file.0));
        if r.take(4)? != MAGIC {
