// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part: what one step of a build carries of a module below it, as clusters of items with their rows.

pub mod index;

use crate::bytes::{Reader, put_str, put_uint};
use crate::envelope::{
    FORMAT, as_the_file_states, content_hash, line_end, seal_of, sealed, sha256,
};
use crate::hash::Digest;
use crate::head::{MadeUnder, Row, Stated, line_of_a_row, stands_for_nothing};
use crate::reads::encode_reads;
use index::{Held, Index};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// A part, and the last place in the list of directories at which these very bytes lie.
pub type Met<'b> = (Held<'b>, u32);

/// What stands on a part's `--@ source` line, and for the two hashes on its `--@ exports` line. A part is of no text. And it does
/// not state the hashes of its module's table: they move with every name that comes or goes in the module, and no file of a lower
/// step is held to the table of a module that came as a part. (On the `exports` line a colon follows the word, and a hash of what the part shows, if it shows anything.)
pub const NOTHING: &str = "part";

/// What stands on the `--@ source` line of an interface's part.
pub const OF_AN_INTERFACE: &str = "interface";

/// What the key of a cluster with no item has before its row's name.
pub const ROWS_OF: &str = "rows of ";

/// How a refusal begins where what a check was handed does not fit together.
pub const DISAGREE: &str = "the outputs of the lower steps of the build disagree";

/// One cluster of a part's body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cluster {
    /// the least of its items' names in the kernel; of a cluster of rows alone, "rows of " and the first row's stable name
    pub key: String,
    /// the keys of the clusters of the same module that it mentions, sorted
    pub needs: Vec<String>,
    /// the items of other modules that it mentions
    pub outside: Vec<Beneath>,
    /// what its items rest on, by their names
    pub rests: Vec<(String, Rests)>,
    /// whether it is a definition whose body was left out
    pub left_out: bool,
    /// Of a definition, which enters when it is asked for: the hash of its row, if it has one (`Table::rhash`), by which the row goes while it waits.
    pub by_need: Option<Option<Digest>>,
    /// Of a record, which enters so too: the hashes of its rows. They are written behind the lists.
    pub record: Vec<Digest>,
    /// the items, in antt-text's binary form
    pub items: Vec<u8>,
    /// the rows: a slice of an interface object (`antt_elab::artifact::interface_of`), as JSON text; empty if there are none
    pub rows: Vec<u8>,
}

/// A [`Cluster`] as it lies in a part's bytes.
#[derive(Clone, Copy)]
pub struct Lying<'b> {
    pub all: &'b [u8],
    pub key: &'b str,
    pub left_out: bool,
    pub by_need: Option<Option<Digest>>,
    pub record: bool,
    pub needs: &'b [u8],
    /// [`put_rests`]
    pub lists: &'b [u8],
    pub items: &'b [u8],
    pub rows: &'b [u8],
}

impl<'b> Lying<'b> {
    pub fn read(r: &mut Reader<'b>) -> Result<Lying<'b>, String> {
        let from = r.pos;
        let (key, marks) = (r.str()?, r.uint()?);
        let hash = (marks & 4 != 0).then(|| r.hash().map(Digest)).transpose()?;
        let (needs, lists, items, rows) = (r.bytes()?, r.bytes()?, r.bytes()?, r.bytes()?);
        Ok(Lying {
            all: &r.bytes[from..r.pos],
            key,
            left_out: marks & 1 != 0,
            by_need: (marks & 2 != 0).then_some(hash),
            record: marks & 8 != 0,
            needs,
            lists,
            items,
            rows,
        })
    }

    pub fn needs(&self) -> Result<Vec<&'b str>, String> {
        let (mut r, mut all) = (reading(self.needs), Vec::new());
        while r.pos < r.bytes.len() {
            all.push(r.str()?);
        }
        Ok(all)
    }

    /// How many items it holds.
    pub fn holds(&self) -> Result<u64, String> {
        reading(self.lists).uint()
    }

    pub fn rests(&self, module: &str) -> Result<RestsAndBeneath, String> {
        read_rests(&mut reading(self.lists), module)
    }

    /// The hashes of its rows, if it enters by need.
    pub fn row_hashes(&self) -> Result<Vec<Digest>, String> {
        let mut r = reading(self.lists);
        go_through_rests(&mut r, |_, _| {}, |_, _, _| {})?;
        let behind = self.lists[r.pos..]
            .as_chunks()
            .0
            .iter()
            .map(|it| Digest(*it));
        Ok(self.by_need.flatten().into_iter().chain(behind).collect())
    }

    /// `None`: it has no rows. `refused`: whether the part tells of a refusal.
    pub fn rows(&self, refused: bool) -> Result<Option<Value>, String> {
        if self.rows.is_empty() {
            return Ok(None);
        }
        let rows: Value = (serde_json::from_slice(self.rows))
            .map_err(|e| format!("the rows of {}: {e}", self.key))?;
        let listed = rows["globals"].as_array();
        match refused || !listed.is_some_and(|it| it.iter().any(stands_for_nothing)) {
            true => Ok(Some(rows)),
            false => Err("interface: a row of the part stands for nothing in the kernel".into()),
        }
    }
}

pub fn reading(bytes: &[u8]) -> Reader<'_> {
    Reader { bytes, pos: 0 }
}

/// An item of another module: the module's name, the item's, and [`Rests::whole`] of it. Or, under no module's name, a further sort of a data declaration.
pub type Beneath = (String, String, Digest);

/// What some items of `module` rest on, and what they mention of other modules, sorted. An item's name begins with its module's, which is not written.
pub fn put_rests(out: &mut Vec<u8>, module: &str, rests: &[(String, Rests)], beneath: &[Beneath]) {
    put_uint(out, rests.len() as u64);
    for (name, rests) in rests {
        put_str(out, &name[module.len() + 1..]);
        out.extend_from_slice(&rests.whole.0);
        let more = [rests.stated, rests.body];
        put_uint(out, more.iter().flatten().count() as u64);
        out.extend(more.iter().flatten().flat_map(|it| it.0));
    }
    let modules = || beneath.chunk_by(|a, b| a.0 == b.0);
    put_uint(out, modules().count() as u64);
    for of_one in modules() {
        put_str(out, &of_one[0].0);
        put_uint(out, of_one.len() as u64);
        for (module, name, whole) in of_one {
            put_str(out, &name[module.len()..]);
            out.extend_from_slice(&whole.0);
        }
    }
}

pub type RestsAndBeneath = (Vec<(String, Rests)>, Vec<Beneath>);

pub fn read_rests(r: &mut Reader<'_>, module: &str) -> Result<RestsAndBeneath, String> {
    let (mut rests, mut beneath) = (Vec::new(), Vec::new());
    go_through_rests(
        r,
        |name, it| rests.push(([module, ".", name].concat(), it)),
        |of, name, whole| beneath.push((of.to_string(), [of, name].concat(), whole)),
    )?;
    Ok((rests, beneath))
}

/// What [`put_rests`] wrote, with the names as it wrote them.
pub fn go_through_rests<'b>(
    r: &mut Reader<'b>,
    mut own: impl FnMut(&'b str, Rests),
    mut beneath: impl FnMut(&'b str, &'b str, Digest),
) -> Result<(), String> {
    for _ in 0..r.uint()? {
        let (name, whole) = (r.str()?, Digest(r.hash()?));
        let more = r.uint()?;
        let mut next = |k| (more > k).then(|| r.hash().map(Digest)).transpose();
        let (stated, body) = (next(0)?, next(1)?);
        let it = Rests {
            stated,
            whole,
            body,
        };
        own(name, it);
    }
    for _ in 0..r.uint()? {
        let of = r.str()?;
        for _ in 0..r.uint()? {
            beneath(of, r.str()?, Digest(r.hash()?));
        }
    }
    Ok(())
}

impl Cluster {
    pub fn encoded(&self, module: &str) -> Vec<u8> {
        let (mut out, mut needs, mut lists) = (Vec::new(), Vec::new(), Vec::new());
        put_str(&mut out, &self.key);
        let (by_need, hash) = (self.by_need.is_some(), self.by_need.flatten());
        let record = !self.record.is_empty();
        let marks = [self.left_out, by_need, hash.is_some(), record].map(u64::from);
        put_uint(
            &mut out,
            marks[0] | marks[1] << 1 | marks[2] << 2 | marks[3] << 3,
        );
        out.extend(hash.iter().flat_map(|it| it.0));
        self.needs.iter().for_each(|need| put_str(&mut needs, need));
        put_rests(&mut lists, module, &self.rests, &self.outside);
        lists.extend(self.record.iter().flat_map(|it| it.0));
        for blob in [&needs, &lists, &self.items, &self.rows] {
            put_uint(&mut out, blob.len() as u64);
            out.extend_from_slice(blob);
        }
        out
    }
}

/// The clusters of the part `file`.
pub fn lying_in<'b>(header: &Stated, file: &'b [u8]) -> Result<Vec<Lying<'b>>, String> {
    let mut r = reading(header.kernel_items(file));
    if r.take(4)? != b"APT3" {
        return Err("this part's body does not begin with APT3: the file is damaged".into());
    }
    let n = r.uint()? as usize;
    let mut out = Vec::with_capacity(n.min(1 << 16));
    for _ in 0..n {
        out.push(Lying::read(&mut r)?);
    }
    match r.pos == r.bytes.len() {
        true => Ok(out),
        false => Err("this part has bytes after its last cluster: the file is damaged".into()),
    }
}

/// `clusters`, of one module, each after those that it needs; among those that could come next, the one with the least key. So the
/// order is a function of the set. `Err`: the keys of those that cannot be placed, because they need each other or need one that is
/// not there.
/// `clusters`: each one's key and needs, sorted by the keys, which differ. The answer has their places in that list.
pub fn in_their_order<'k>(clusters: &[(&'k str, Vec<&str>)]) -> Result<Vec<usize>, Vec<&'k str>> {
    let place = |key: &&str| clusters.binary_search_by_key(key, |it| it.0).ok();
    let mut needed_by = vec![Vec::new(); clusters.len()];
    for (at, (_, needs)) in clusters.iter().enumerate() {
        (needs.iter().filter_map(place)).for_each(|j| needed_by[j].push(at));
    }
    let mut waits_for = Vec::from_iter(clusters.iter().map(|it| it.1.len()));
    let ready = (0..clusters.len()).filter(|at| waits_for[*at] == 0);
    let mut ready = std::collections::BinaryHeap::from_iter(ready.map(std::cmp::Reverse));
    let mut out = Vec::with_capacity(clusters.len());
    while let Some(std::cmp::Reverse(next)) = ready.pop() {
        out.push(next);
        for &above in &needed_by[next] {
            waits_for[above] -= 1;
            if waits_for[above] == 0 {
                ready.push(std::cmp::Reverse(above));
            }
        }
    }
    let left = (clusters.iter().zip(waits_for)).filter(|it| it.1 > 0);
    match out.len() == clusters.len() {
        true => Ok(out),
        false => Err(left.map(|it| it.0.0).collect()),
    }
}

/// The clusters of the part `bytes`, whose header is `header`, for a listing: each one's key, and its items in antt-text's
/// binary form.
pub fn listed(header: &Stated, bytes: &[u8]) -> Result<Vec<(String, Vec<u8>)>, String> {
    let clusters = lying_in(header, bytes)?.into_iter();
    Ok((clusters.map(|c| (c.key.to_string(), c.items.to_vec()))).collect())
}

/// Each cluster's key, with a checksum of all its bytes, among which are the hashes of what its items rest on. For a host that plans its runs: no check goes by it.
pub fn sums(header: &Stated, bytes: &[u8]) -> Result<Vec<(String, u64)>, String> {
    let clusters = lying_in(header, bytes)?.into_iter();
    Ok((clusters.map(|c| (c.key.to_string(), index::sum(c.all)))).collect())
}

/// The rows of the part `bytes`, cluster by cluster.
pub fn rows_held(header: &Stated, bytes: &[u8]) -> Result<Vec<Value>, String> {
    let mut all = Vec::new();
    for c in lying_in(header, bytes)? {
        let Some(mut rows) = c.rows(true)? else {
            continue;
        };
        let listed = rows.get_mut("globals").and_then(Value::as_array_mut);
        all.append(listed.ok_or_else(|| format!("the rows of {} are no list", c.key))?);
    }
    Ok(all)
}

/// What an item rests on. `whole`: a hash of its own hashes (a definition's type and body, a declaration's whole content: the hashes to which the cache holds
/// a read) and of the like hash of each item that it mentions. `stated`: the same of the type and of the axioms under the body, for a definition that can enter without it. The names are the kernel's, and the order is theirs, so the hashes are the
/// same in every session that holds the same items under them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rests {
    pub stated: Option<Digest>,
    pub whole: Digest,
    /// Where `whole` ends at the body, and the body is handed on: what `whole` would have been. (Then `stated` is there too.)
    pub body: Option<Digest>,
}

/// What a part states of its module beside the clusters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Home {
    /// the build that writes it
    pub kernel: String,
    pub name: String,
    pub library: String,
    pub made_under: Vec<MadeUnder>,
    /// the native extensions that it names, and all that it reaches: a body that was left out may rest on them
    pub natives: Vec<String>,
    /// [`Stated::part`]
    pub not_pub: u64,
    /// `antt_elab::session::Own::interface`
    pub interface: bool,
}
