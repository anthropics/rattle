// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stream of one term (`docs/export-format.md`, sections 1 and 2): the bytes that
//! `antt_text::digest::hash_term` feeds to SHA-256, less the closing byte. Written from that
//! description and not from that module's encoder, which is private and writes into the hash.
//! `tests/digests.rs` holds it to that module's digests.

use antt_terms::level::Level;
use antt_terms::syntax::{LevelArgs, Name, Terms, Tm, TmId};
use antt_text::digest::RefNames;
use std::collections::HashMap;

/// Closes one root's stream inside a message.
pub const END: u8 = 255;

/// The primitives: fixed width, little-endian; what varies in length has a `u64` length before it.
pub trait Bytes {
    fn u8(&mut self, x: u8);
    fn u32(&mut self, x: u32);
    fn u64(&mut self, x: u64);
    fn bytes(&mut self, b: &[u8]);
    fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }
    /// How many of something follow.
    fn count(&mut self, n: usize) {
        self.u32(
            u32::try_from(n).expect("fewer than 2³²: the kernel's ids and runs are 32 bits wide"),
        );
    }
    fn level(&mut self, l: &Level) {
        let (constant, params) = l.summands();
        self.u64(constant);
        self.count(params.len());
        for (p, n) in params {
            self.u32(p.0);
            self.u64(*n);
        }
    }
    /// A record that binds a variable of this name comes next. No stream holds the name.
    fn binder(&mut self, _name: Name) {}
}

impl Bytes for Vec<u8> {
    fn u8(&mut self, x: u8) {
        self.push(x);
    }
    fn u32(&mut self, x: u32) {
        self.extend_from_slice(&x.to_le_bytes());
    }
    fn u64(&mut self, x: u64) {
        self.extend_from_slice(&x.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u64(b.len() as u64);
        self.extend_from_slice(b);
    }
}

fn levels(ts: &Terms, ls: LevelArgs, out: &mut impl Bytes) {
    out.count(ls.len());
    for k in 0..ls.len() {
        ts.with_level(ts.level_arg_id(ls, k), |l| out.level(l));
    }
}

/// What is still to be written: a node's stream, or a name that stands between or after streams.
enum Todo {
    Node(TmId),
    Name(Name),
}

/// Append the stream of the term at `root`, and [`END`]. A node that is the same tree as one written before under this root is
/// written as tag 0 and that one's ordinal.
pub fn root(ts: &Terms, names: &dyn RefNames, root: TmId, out: &mut impl Bytes) {
    let trees = trees_under(ts, names, root);
    let mut met: HashMap<usize, u32> = HashMap::new();
    // (a list of what is left and no recursion: a term is as deep as its source nests)
    let mut todo = vec![Todo::Node(root)];
    while let Some(next) = todo.pop() {
        let t = match next {
            Todo::Name(f) => {
                out.str(&ts.name_str(f));
                continue;
            }
            Todo::Node(t) => t,
        };
        if let Some(&ordinal) = met.get(&trees[&t]) {
            out.u8(0);
            out.u32(ordinal);
            continue;
        }
        let ordinal = u32::try_from(met.len()).expect("fewer than 2³² nodes");
        met.insert(trees[&t], ordinal);
        if let Tm::Let(x, ..)
        | Tm::Pi(x, ..)
        | Tm::Lam(x, _)
        | Tm::Bind(x, _)
        | Tm::ILam(x, _)
        | Tm::CLam(x, _)
        | Tm::Ext(x, _)
        | Tm::ExtLam(x, _) = ts.get(t)
        {
            out.binder(x);
        }
        record(ts, names, t, out, &mut todo);
    }
    out.u8(END);
}

/// A number for each node under `root`, the same for two nodes exactly if they are one tree.
fn trees_under(ts: &Terms, names: &dyn RefNames, root: TmId) -> HashMap<TmId, usize> {
    let (mut trees, mut records) = (HashMap::new(), HashMap::<Vec<u8>, usize>::new());
    let (mut todo, mut after) = (vec![root], Vec::new());
    while let Some(&t) = todo.last() {
        if trees.contains_key(&t) {
            todo.pop();
            continue;
        }
        // its record, with a number in the place of each child's stream, once every child has one
        let (mut bytes, before) = (Vec::new(), todo.len());
        record(ts, names, t, &mut bytes, &mut after);
        for next in after.drain(..) {
            match next {
                Todo::Node(c) => match trees.get(&c) {
                    Some(tree) => bytes.count(*tree),
                    None => todo.push(c),
                },
                Todo::Name(f) => bytes.str(&ts.name_str(f)),
            }
        }
        if todo.len() == before {
            let next = records.len();
            trees.insert(t, *records.entry(bytes).or_insert(next));
        }
    }
    trees
}

/// Append the record of `t`, and push what follows it in its stream.
