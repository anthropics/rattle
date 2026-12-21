// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Packs terms as a host sends them, one node at a time and each before its children.

use std::collections::HashMap;
use std::collections::HashSet;
use std::mem;
use std::sync::Arc;

use antt_terms::store::FixedState;

use crate::module::Citation;
use crate::module::Module;
use crate::packed::Packed;
use crate::packed::Shared;
use crate::project::Path;
use crate::term::Fields;
use crate::term::Term;

/// No text has this byte.
const END_OF_WORD: u8 = 0xff;

/// Most nodes have been sent before, so it builds a node only the first time.
pub struct Packer {
    shared: Shared<Term>,
    citations: Shared<Citation>,
    paths: Paths,
    seen: Vec<Seen>,
    /// Indices into `seen`. A node that is sent in both ways has two.
    by_spelling: HashMap<Box<[u8]>, usize, FixedState>,
    by_value: HashMap<Arc<Term>, usize, FixedState>,
    /// The next node's words so far, each with its end.
    spelling: Vec<u8>,
    /// The current term's number.
    term: usize,
    nodes: Vec<Arc<Term>>,
    order: Vec<u32>,
    /// What the unclaimed terms cite.
    cited: Vec<Arc<Citation>>,
    finished: Vec<Packed>,
}

/// A node without its children.
struct Seen {
    node: Arc<Term>,
    cited: Box<[Arc<Citation>]>,
    /// The last term that has it, and its index there.
    last: Option<(usize, u32)>,
}

/// One copy of each path that this packer spells, since many nodes name one module.
#[derive(Default)]
struct Paths(HashSet<Path, FixedState>);

impl Paths {
    fn share(&mut self, names: Vec<String>) -> Path {
        let path = Path::new(names);
        if let Some(known) = self.0.get(&path) {
            return known.clone();
        }
        self.0.insert(path.clone());
        path
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Global,
    Local,
    Innermost,
    Variable,
    Number,
    Apply,
    Lambda,
    Pi,
    Let,
    LetInstance,
    RecordType,
    Telescope,
    Record,
    Project,
    Pair,
    OrElse,
    Tactic,
    Cases,
    InstancePi,
    Opened,
    Data,
    Declared,
}

impl Packer {
    /// Its terms are for this module.
    pub fn of(module: &Module) -> Packer {
        Packer {
            shared: module.nodes.clone(),
            citations: module.citations.clone(),
            paths: Paths::default(),
            seen: Vec::new(),
            by_spelling: HashMap::default(),
            by_value: HashMap::default(),
            spelling: Vec::new(),
            term: 0,
            nodes: Vec::new(),
            order: Vec::new(),
            cited: Vec::new(),
            finished: Vec::new(),
        }
    }

    /// Gives the next node a name of its module's path, or of a field.
    pub fn push_word(&mut self, word: &str) {
        self.spelling.extend_from_slice(word.as_bytes());
        self.spelling.push(END_OF_WORD);
    }

    /// For any node, though the methods for each kind are faster. The nodes that follow replace its children.
    pub fn push(&mut self, node: Term) {
        self.refuse_words();
        let index = self.by_value.get(&node).copied().unwrap_or_else(|| {
            let index = self.add(node);
            self.by_value.insert(self.seen[index].node.clone(), index);
            index
        });
        self.append(index);
    }

    /// Ends a term. If its nodes aren't exactly one term's, it reads as one with a `Term::Missing`.
    pub fn finish(&mut self) {
        self.refuse_words();
        let nodes = mem::take(&mut self.nodes);
        self.finished.push(Packed::new(nodes, &self.order));
        self.order.clear();
        self.term += 1;
    }

    pub fn global(&mut self, item: &str) {
        self.named(Kind::Global, item);
    }

    pub fn local(&mut self, level: usize) {
        self.spelled(Kind::Local, level as u128);
    }

    pub fn innermost(&mut self, index: usize) {
        self.spelled(Kind::Innermost, index as u128);
    }

    pub fn variable(&mut self, name: &str) {
        self.named(Kind::Variable, name);
    }

    pub fn number(&mut self, high: u64, low: u64) {
        self.spelled(Kind::Number, u128::from(high) << 64 | u128::from(low));
    }

    pub fn apply(&mut self) {
        self.spelled(Kind::Apply, 0);
    }

    pub fn lambda(&mut self, name: &str) {
        self.named(Kind::Lambda, name);
    }

    pub fn pi(&mut self, name: &str) {
        self.named(Kind::Pi, name);
    }

    pub fn let_in(&mut self, name: &str) {
        self.named(Kind::Let, name);
    }

    pub fn let_instance(&mut self) {
        self.spelled(Kind::LetInstance, 0);
    }

    pub fn record_type(&mut self) {
        self.spelled(Kind::RecordType, 0);
    }

    pub fn telescope(&mut self) {
        self.spelled(Kind::Telescope, 0);
    }

    pub fn record(&mut self) {
        self.spelled(Kind::Record, 0);
    }

    pub fn project(&mut self, field: &str) {
        self.named(Kind::Project, field);
    }

    pub fn pair(&mut self) {
        self.spelled(Kind::Pair, 0);
    }

    pub fn or_else(&mut self) {
        self.spelled(Kind::OrElse, 0);
