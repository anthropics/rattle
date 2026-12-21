// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reader of the file, written from `docs/export-format.md` and sharing no code with the writer. It
//! accounts for every byte and hashes each message as it stands. Then it holds what no digest covers
//! to what one does:
//! - an item's name: a declaration's against its message; a definition's through what depends on it
//!   (an item's mentions have to be the other items that its streams name);
//! - the kernel's prelude: its seven names, first in the file;
//! - counts against each other, and every root's variables against the scope the document gives it;
//! - a data declaration's signature against the hashed types that the kernel derived from it: each
//!   parameter's type is a domain of the formation type, each field's a domain of the constructor's
//!   type, the target's indices, `sort_tm` and `fn_ty` are read off that type's end; a recursive
//!   field's kind, sort, arity and indices are read off its own type, and an external field names no
//!   sort of its own declaration.
//!
//! These are cross-checks between parts of which at least one is under no digest. They catch a slip
//! of the writer's. They do not make a file trustworthy: mentions can be rewritten to fit.
//!
//! NOT HELD, by this reader or anything else in a file: which interface digest, which body digest
//! and which name of a definition belong together; that the list of items is complete and in the
//! kernel's order; admissions and the session's byte beyond their agreeing with each other; the
//! names of level parameters, of a data declaration's parameters and fields, and of dimensions.
//! `tests/asks_the_kernel.rs` holds the first three to the kernel itself, which only a test inside
//! antt can do.

use antt_text::hash::Sha256;
use std::collections::{BTreeSet, HashMap};

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

/// What a stream names: a definition, a sort, a record, or a constructor by its sort and its name.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Named {
    Def(String),
    Sort(String),
    Record(String),
    Con(String, String),
}

/// One root, taken apart.
struct Root {
    tags: Vec<u8>,
    kids: Vec<Vec<u32>>,
    /// each node's own bytes: what its record holds besides the tag and the children's streams
    own: Vec<Vec<u8>>,
    /// a variable's index, for the nodes that are variables
    index: HashMap<u32, u32>,
    /// what a node names, for the nodes that name something
    names: HashMap<u32, Named>,
    named: Vec<Named>,
    /// one more than the greatest level parameter mentioned; 0 if none is
    level_params: u32,
    literal: bool,
}

/// How many more variables are bound around the child at `place` of a node with this tag than around
/// the node: the document's "↑" marks.
fn bound(tag: u8, place: u32) -> u32 {
    match (tag, place) {
        (3, 2) | (6, 1) | (7, 0) | (34, 1) => 1,
        (31..=33 | 35 | 36, 0) => 1,
        (9, k) => k,
        _ => 0,
    }
}

impl Root {
    /// How many variables the root needs bound around it.
    fn scope(&self) -> u32 {
        // needs[n]: how many the node n needs around it; filled children first
        let mut needs: Vec<Option<u32>> = vec![None; self.tags.len()];
        let mut todo = vec![0u32];
        while let Some(&n) = todo.last() {
            let n_us = n as usize;
            if needs[n_us].is_some() {
                todo.pop();
                continue;
            }
            let waiting: Vec<u32> = (self.kids[n_us].iter().copied())
                .filter(|&k| needs[k as usize].is_none())
                .collect();
            if !waiting.is_empty() {
                todo.extend(waiting);
                continue;
            }
            let own = self.index.get(&n).map_or(0, |i| i + 1);
            let of_kids = (self.kids[n_us].iter().zip(0u32..)).map(|(&k, place)| {
                let bound = bound(self.tags[n_us], place);
                needs[k as usize].expect("filled").saturating_sub(bound)
            });
            needs[n_us] = Some(of_kids.fold(own, u32::max));
            todo.pop();
        }
        needs[0].expect("filled")
    }

    /// The domains of the Π that stand one inside the other's codomain from the root, and the node
    /// that the last one's codomain is.
    fn pis(&self) -> (Vec<u32>, u32) {
        let (mut n, mut domains) = (0u32, Vec::new());
        while self.tags[n as usize] == 6 {
            domains.push(self.kids[n as usize][0]);
            n = self.kids[n as usize][1];
        }
        (domains, n)
    }

    fn leading_pis(&self) -> u32 {
        self.pis().0.len() as u32
    }

    /// `n` as a head applied to arguments.
    fn applied(&self, mut n: u32) -> (u32, Vec<u32>) {
        let mut args = Vec::new();
        while self.tags[n as usize] == 8 {
            args.push(self.kids[n as usize][1]);
            n = self.kids[n as usize][0];
        }
        args.reverse();
        (n, args)
    }

    /// The root as a tree, whatever it shares: each node's tag, own bytes and number of children, in
    /// pre-order.
    fn tree(&self) -> Vec<u8> {
        let (mut out, mut todo) = (Vec::new(), vec![0u32]);
        while let Some(n) = todo.pop() {
            let n = n as usize;
            out.push(self.tags[n]);
            out.extend((self.own[n].len() as u32).to_le_bytes());
            out.extend(&self.own[n]);
            out.extend((self.kids[n].len() as u32).to_le_bytes());
            todo.extend(self.kids[n].iter().rev());
        }
        out
    }

    /// Whether the term at `n` and the term at `m` of `other` are one tree, whatever they share.
    fn same_tree(&self, n: u32, other: &Root, m: u32) -> bool {
        self.same_tree_under(n, other, m, 0)
    }

    /// Whether the term at `m` of `other` is the term at `n` put under `more` further variables: one
    /// tree, but that each variable free in it has an index greater by `more`.
    fn same_tree_under(&self, n: u32, other: &Root, m: u32, more: u32) -> bool {
        let mut todo = vec![(n, m, 0u32)];
        while let Some((n, m, depth)) = todo.pop() {
            let same = match (self.index.get(&n), other.index.get(&m)) {
                (Some(&i), Some(&j)) => j == if i < depth { i } else { i + more },
                (None, None) => self.own[n as usize] == other.own[m as usize],
                _ => false,
            };
            let (n, m) = (n as usize, m as usize);
            if !same || self.tags[n] != other.tags[m] || self.kids[n].len() != other.kids[m].len() {
                return false;
            }
            let kids = self.kids[n].iter().zip(&other.kids[m]).zip(0u32..);
            todo.extend(kids.map(|((&a, &b), place)| (a, b, depth + bound(self.tags[n], place))));
        }
        true
    }
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> &'a [u8] {
        let piece = &self.bytes[self.at..self.at + n];
        self.at += n;
        piece
    }
    fn u8(&mut self) -> u8 {
        self.take(1)[0]
    }
    fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.take(4).try_into().unwrap())
    }
    /// How many of something follow: each takes a byte at least, so no more than the bytes left. (A
    /// spoiled count would otherwise have room reserved for it before a byte is read.)
    fn count(&mut self) -> u32 {
        let n = self.u32();
        assert!(
            n as usize <= self.bytes.len() - self.at,
            "a count of {n} past the end"
        );
        n
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.take(8).try_into().unwrap())
    }
    fn bytes(&mut self) -> &'a [u8] {
        let n = self.u64() as usize;
        self.take(n)
    }
    fn str(&mut self) -> String {
        std::str::from_utf8(self.bytes()).expect("UTF-8").to_owned()
    }
    /// A saturated normal form: the parameters strictly increase, and no offset passes the
    /// constant. One more than the greatest parameter; 0 if there is none.
    fn level(&mut self) -> u32 {
        let constant = self.u64();
        let mut last = None;
        for _ in 0..self.count() {
            let (p, n) = (self.u32(), self.u64());
            assert!(last < Some(p) && n <= constant, "no normal form of a level");
            last = Some(p);
        }
        last.map_or(0, |p| p + 1)
    }
    fn levels(&mut self) -> u32 {
        (0..self.count()).map(|_| self.level()).max().unwrap_or(0)
    }

    /// One root's stream and its closing byte.
    fn root(&mut self) -> Root {
        enum Next {
            Node(Option<u32>),
            /// a field's name, which belongs to this node's record
            Name(u32),
        }
        let mut r = Root {
            tags: Vec::new(),
            kids: Vec::new(),
            own: Vec::new(),
            index: HashMap::new(),
            names: HashMap::new(),
            named: Vec::new(),
            level_params: 0,
            literal: false,
        };
        let mut parent_of: Vec<Option<u32>> = Vec::new();
        let mut next = vec![Next::Node(None)];
        while let Some(n) = next.pop() {
            let parent = match n {
                Next::Node(parent) => parent,
                Next::Name(of) => {
                    let from = self.at;
                    self.str();
                    r.own[of as usize].extend_from_slice(&self.bytes[from..self.at]);
                    continue;
                }
            };
            let tag = self.u8();
            if tag == 0 {
                let to = self.u32();
                assert!(
                    (to as usize) < r.tags.len(),
                    "a back-reference to a node not yet written"
                );
                let mut up = parent;
                while let Some(a) = up {
                    assert_ne!(a, to, "a back-reference to a node that it stands in");
                    up = parent_of[a as usize];
                }
                r.kids[parent.expect("the root is no back-reference") as usize].push(to);
                continue;
            }
            let me = r.tags.len() as u32;
            r.tags.push(tag);
            r.kids.push(Vec::new());
            parent_of.push(parent);
            if let Some(p) = parent {
                r.kids[p as usize].push(me);
            }
            let (mut levels, from) = (0, self.at);
            let names = |r: &mut Root, n: Named| {
                r.names.insert(me, n.clone());
                r.named.push(n);
            };
            let kids = match tag {
                1 => {
                    let i = self.u32();
                    r.index.insert(me, i);
                    0
                }
                2 => {
                    names(&mut r, Named::Def(self.str()));
                    levels = self.levels();
                    0
                }
                13 | 14 => {
                    names(&mut r, Named::Sort(self.str()));
                    levels = self.levels();
                    0
                }
                16 => {
                    names(&mut r, Named::Record(self.str()));
                    levels = self.levels();
                    0
                }
                3 => 3,
                4 | 6 | 8 => 2,
                5 => {
                    levels = self.level();
                    0
                }
                7 => 1,
                9 | 10 => {
                    for _ in 0..self.count() {
                        next.extend([Next::Node(Some(me)), Next::Name(me)]);
                    }
                    0
                }
                11 => {
                    next.push(Next::Name(me));
                    1
                }
                15 => {
                    names(&mut r, Named::Con(self.str(), self.str()));
                    self.count()
                }
                17 => {
                    names(&mut r, Named::Con(self.str(), self.str()));
                    levels = self.levels();
                    0
                }
                52 => {
                    self.str();
                    self.bytes();
                    r.literal = true;
                    0
                }
                53 => {
                    names(&mut r, Named::Def(self.str()));
                    0
                }
                20..=51 | 54 => {
                    let n = self.count();
                    let fits = match tag {
                        20..=23 | 27 | 28 | 30 => n == 0,
                        29 | 31..=33 | 35 | 36 | 39 | 40 => n == 1,
                        24..=26 | 34 | 51 => n == 2,
                        38 => n == 3,
                        42 | 44 | 49 => n == 4,
                        46 => n == 5,
                        45 => n == 6,
                        41 => n.is_multiple_of(2),
                        43 | 48 => n >= 4 && n.is_multiple_of(2),
                        47 => n >= 4 && (n - 4).is_multiple_of(3),
                        37 => n >= 2,
                        50 => n >= 4,
                        54 => n >= 1,
                        _ => unreachable!(),
                    };
                    assert!(fits, "form {tag} with {n} children");
                    n
                }
                12 => panic!("a metavariable in an admitted item"),
                _ => panic!("{tag} is no form"),
            };
            r.own.push(self.bytes[from..self.at].to_vec());
            r.level_params = r.level_params.max(levels);
            next.extend((0..kids).map(|_| Next::Node(Some(me))));
        }
        assert_eq!(self.u8(), 255, "a root's stream ends in 255");
        r
    }

    /// A telescope whose first entry stands under `around` variables: the entries' types.
    fn telescope(&mut self, around: u32, seen: &mut Seen) -> Vec<Root> {
        (0..self.count())
            .map(|k| {
                self.str();
                seen.root(self.root(), around + k)
            })
            .collect()
    }
    fn terms(&mut self, around: u32, seen: &mut Seen) -> Vec<Root> {
        (0..self.count())
            .map(|_| seen.root(self.root(), around))
            .collect()
    }
    fn done(&self) {
        assert_eq!(self.at, self.bytes.len(), "bytes are left over");
    }
}

/// What one item's roots have named and needed so far.
#[derive(Default)]
struct Seen {
    named: Vec<Named>,
    level_params: u32,
    literal: bool,
    nodes: u64,
    back_references: u64,
    /// how many records bind a variable that has a name
    binders: u32,
    /// the roots as trees, if they are asked for: a tree can be far larger than its stream
    trees: Option<Vec<Vec<u8>>>,
}

impl Seen {
    /// Take a root that the document says stands under `around` variables.
    fn root(&mut self, r: Root, around: u32) -> Root {
        assert!(
            r.scope() <= around,
            "a variable that nothing binds: {} > {around}",
            r.scope()
        );
        self.named.extend(r.named.iter().cloned());
        self.level_params = self.level_params.max(r.level_params);
        self.literal |= r.literal;
        self.nodes += r.tags.len() as u64;
        let binds = |tag: &&u8| matches!(tag, 3 | 6 | 7 | 31..=33 | 35 | 36);
        self.binders += r.tags.iter().filter(binds).count() as u32;
        let edges: usize = r.kids.iter().map(Vec::len).sum();
        self.back_references += (edges + 1 - r.tags.len()) as u64;
        if let Some(trees) = &mut self.trees {
            trees.push(r.tree());
        }
        r
    }
}

fn reader(bytes: &[u8]) -> Reader<'_> {
    Reader { bytes, at: 0 }
}

/// One constructor as the message gives it.
struct ConSaid {
    name: String,
    sort: u32,
    dims: u32,
    ctor_ty: Root,
    /// how many variables each face's term needs, and each side of the computation rule
    faces: Vec<u32>,
    iota: [u32; 2],
}

/// What a data declaration's message says that the fields beside it are held to.
struct DataSaid {
    arity: u32,
    /// each sort's name, number of indices, and formation type
    sorts: Vec<(String, u32, Root)>,
    cons: Vec<ConSaid>,
}

fn data_message(m: &[u8], seen: &mut Seen) -> DataSaid {
    let mut r = reader(m);
    assert_eq!(r.str(), "antt data decl");
    let arity = r.u32();
    assert!(r.level() <= arity);
    let sorts: Vec<_> = (0..r.count())
        .map(|_| {
            let (name, indices) = (r.str(), r.u32());
            let formation = seen.root(r.root(), 0);
            // κ, the motives' level, is the parameter numbered `arity`, in the eliminator's type alone
            let before = seen.level_params;
            assert!(seen.root(r.root(), 0).level_params <= arity + 1);
            seen.level_params = before;
            (name, indices, formation)
        })
        .collect();
    let cons = (0..r.count())
