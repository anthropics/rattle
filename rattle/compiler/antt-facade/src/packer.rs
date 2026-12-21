















































                let own = own.expect("an index fits in 32 bits");
                let own = self.nodes.len().try_into();
                own
                seen.last = Some((self.term, own));
                self.cited.extend(seen.cited.iter().cloned());
                self.nodes.push(seen.node.clone());
            _ => {
            by_spelling: HashMap::default(),
            by_value: HashMap::default(),
            cases.iter().map(cite).collect()
            citations: module.citations.clone(),
            cited: cited.map(|it| self.citations.share(it)).collect(),
            cited: Vec::new(),
            fields.push(name, Term::Missing);
            finished: Vec::new(),
            index
            index
            last: None,
            let cite = |(name, _): &(String, Term)| (module.clone(), name.clone(), None);
            let constructors = words.split_off(words.len().min(number as usize));
            let first = pending.len();
            let index = self.add(node);
            let index = self.add(node);
            let item = last(&mut words);
            let name = last(&mut words);
            let node = node_of(kind, number, words_of(&self.spelling[..end]), &mut self.paths);
            node: self.shared.share(node),
            nodes: Vec::new(),
            order: Vec::new(),
            paths: Paths::default(),
            pending.extend(node.children_mut().map(mem::take));
            pending[first..].reverse();
            return known.clone();
            seen: Vec::new(),
            self.by_spelling.insert(self.spelling[..].into(), index);
            self.by_value.insert(self.seen[index].node.clone(), index);
            self.push(node);
            self.push(Term::Missing);
            self.spelling.clear();
            shared: module.nodes.clone(),
            Some((term, own)) if term == self.term => own,
            spelling: Vec::new(),
            term: 0,
            Term::Cases(paths.share(words), fields(constructors))
            Term::Global(paths.share(words), item)
            Term::Tactic(name, fields(words))
            vec![(module.clone(), item.clone(), Some(levels.clone()))]
            }
        (first, second, cited)
        cited.dedup();
        cited.sort_unstable();
        fields
        for name in &names {
        if !self.spelling.is_empty() {
        if let Some(known) = self.0.get(&path) {
        Kind::Apply => Term::Apply(child(), child()),
        Kind::Cases => {
        Kind::Data => Term::Data(fields(words)),
        Kind::Declared => Term::Declared(fields(words)),
        Kind::Global => {
        Kind::Innermost => Term::Innermost(number as usize),
        Kind::InstancePi => Term::InstancePi(last(&mut words), child(), child()),
        Kind::Lambda => Term::Lambda(last(&mut words), child()),
        Kind::Let => Term::Let(last(&mut words), child(), child()),
        Kind::LetInstance => Term::LetInstance(child(), child()),
        Kind::Local => Term::Local(number as usize),
        Kind::Number => Term::Number(number),
        Kind::Opened => Term::Opened(child()),
        Kind::OrElse => Term::OrElse(child(), child()),
        Kind::Pair => Term::Pair(child(), child()),
        Kind::Pi => Term::Pi(last(&mut words), child(), child()),
        Kind::Project => Term::Project(child(), last(&mut words)),
        Kind::Record => Term::Record(fields(words)),
        Kind::RecordType => Term::RecordType(fields(words)),
        Kind::Tactic => {
        Kind::Telescope => Term::Telescope(fields(words)),
        Kind::Variable => Term::Variable(last(&mut words)),
        let [first, second] = mem::take(&mut self.finished).try_into().unwrap_or_default();
        let cited = citations_of(&node).into_iter();
        let end = self.spelling.len();
        let index = known.unwrap_or_else(|| {
        let index = self.by_value.get(&node).copied().unwrap_or_else(|| {
        let known = self.by_spelling.get(&self.spelling[..]).copied();
        let mut cited = mem::take(&mut self.cited);
        let mut fields = Fields::default();
        let mut pending = vec![term];
        let nodes = mem::take(&mut self.nodes);
        let own = match seen.last {
        let path = Path::new(names);
        let seen = &mut self.seen[index];
        Packer {
        path
        self.0.insert(path.clone());
        self.append(index);
        self.append(index);
        self.finish();
        self.finished.push(Packed::new(nodes, &self.order));
        self.named(Kind::Global, item);
        self.named(Kind::InstancePi, name);
        self.named(Kind::Lambda, name);
        self.named(Kind::Let, name);
        self.named(Kind::Pi, name);
        self.named(Kind::Project, field);
        self.named(Kind::Tactic, name);
        self.named(Kind::Variable, name);
        self.order.clear();
        self.order.push(own);
        self.push_word(name);
        self.refuse_words();
        self.refuse_words();
        self.seen.len() - 1
        self.seen.push(Seen {
        self.spelled(kind, 0);
        self.spelled(Kind::Apply, 0);
        self.spelled(Kind::Cases, path_length as u128);
        self.spelled(Kind::Data, 0);
        self.spelled(Kind::Declared, 0);
        self.spelled(Kind::Innermost, index as u128);
        self.spelled(Kind::LetInstance, 0);
        self.spelled(Kind::Local, level as u128);
        self.spelled(Kind::Number, u128::from(high) << 64 | u128::from(low));
        self.spelled(Kind::Opened, 0);
        self.spelled(Kind::OrElse, 0);
        self.spelled(Kind::Pair, 0);
        self.spelled(Kind::Record, 0);
        self.spelled(Kind::RecordType, 0);
        self.spelled(Kind::Telescope, 0);
        self.spelling.clear();
        self.spelling.extend_from_slice(&number.to_le_bytes());
        self.spelling.extend_from_slice(word.as_bytes());
        self.spelling.push(END_OF_WORD);
        self.spelling.push(kind as u8);
        self.term += 1;
        Term::Cases(module, Fields(cases)) => {
        Term::Global(module, item) => vec![(module.clone(), item.clone(), None)],
        Term::GlobalAt(module, item, levels) => {
        Term::Local(_)
        while let Some(mut node) = pending.pop() {
        | Term::Apply(..)
        | Term::Data(_)
        | Term::Declared(_)
        | Term::Innermost(_)
        | Term::InstancePi(..)
        | Term::Lambda(..)
        | Term::Let(..)
        | Term::LetInstance(..)
        | Term::LevelNumber(_)
        | Term::Missing => Vec::new(),
        | Term::Number(_)
        | Term::Opened(_)
        | Term::OrElse(..)
        | Term::OwnUniverse
        | Term::Pair(..)
        | Term::Pi(..)
        | Term::Project(..)
        | Term::Record(_)
        | Term::RecordType(_)
        | Term::Snippet(_)
        | Term::Tactic(..)
        | Term::Telescope(_)
        | Term::Universe(_)
        | Term::UniverseAboveBothLevels
        | Term::UniverseAboveLevel(_)
        | Term::UniverseAt(_)
        | Term::UniverseOfBody
        | Term::Variable(_)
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
        });
        });
        });
        };
    /// Ends a term. If its nodes aren't exactly one term's, it reads as one with a `Term::Missing`.
    /// For any node, though the methods for each kind are faster. The nodes that follow replace its children.
    /// Gives the next node a name of its module's path, or of a field.
    /// Indices into `seen`. A node that is sent in both ways has two.
    /// Its terms are for this module.
    /// Sends a term that is whole already.
    /// The current term's number.
    /// The first so many words are the module's path.
    /// The last term that has it, and its index there.
    /// The next node's words so far, each with its end.
    /// The number and the kind have fixed sizes, so nodes that are spelled alike are equal.
    /// The two finished terms, and the items that they cite, in order. Both are missing unless there are two.
    /// What the unclaimed terms cite.
    /// Words that no node took spoil the term.
    Apply,
    by_spelling: HashMap<Box<[u8]>, usize, FixedState>,
    by_value: HashMap<Arc<Term>, usize, FixedState>,
    Cases,
    citations: Shared<Citation>,
    cited: Box<[Arc<Citation>]>,
    cited: Vec<Arc<Citation>>,
    Data,
    Declared,
    finished: Vec<Packed>,
    fn add(&mut self, node: Term) -> usize {
    fn append(&mut self, index: usize) {
    fn named(&mut self, kind: Kind, name: &str) {
    fn refuse_words(&mut self) {
    fn share(&mut self, names: Vec<String>) -> Path {
    fn spelled(&mut self, kind: Kind, number: u128) {
    Global,
    Innermost,
    InstancePi,
    Lambda,
    last: Option<(usize, u32)>,
    let child = Box::<Term>::default;
    let fields = |names: Vec<String>| {
    let last = |words: &mut Vec<String>| words.pop().unwrap_or_default();
    let text = |word: &[u8]| String::from_utf8_lossy(&word[..word.len() - 1]).into_owned();
    let words = spelling.split_inclusive(|byte| *byte == END_OF_WORD);
    Let,
    LetInstance,
    Local,
    match kind {
    match node {
    node: Arc<Term>,
    nodes: Vec<Arc<Term>>,
    Number,
    Opened,
    order: Vec<u32>,
    OrElse,
    Pair,
    paths: Paths,
    Pi,
    Project,
    pub fn apply(&mut self) {
    pub fn cases(&mut self, path_length: usize) {
    pub fn data(&mut self) {
    pub fn declared(&mut self) {
    pub fn finish(&mut self) {
    pub fn global(&mut self, item: &str) {
    pub fn innermost(&mut self, index: usize) {
    pub fn instance_pi(&mut self, name: &str) {
    pub fn lambda(&mut self, name: &str) {
    pub fn let_in(&mut self, name: &str) {
    pub fn let_instance(&mut self) {
    pub fn local(&mut self, level: usize) {
    pub fn number(&mut self, high: u64, low: u64) {
    pub fn of(module: &Module) -> Packer {
    pub fn opened(&mut self) {
    pub fn or_else(&mut self) {
    pub fn pair(&mut self) {
    pub fn pi(&mut self, name: &str) {
    pub fn project(&mut self, field: &str) {
    pub fn push(&mut self, node: Term) {
    pub fn push_word(&mut self, word: &str) {
    pub fn record(&mut self) {
    pub fn record_type(&mut self) {
    pub fn tactic(&mut self, name: &str) {
    pub fn telescope(&mut self) {
    pub fn variable(&mut self, name: &str) {
    pub(crate) fn push_whole(&mut self, term: Term) {
    pub(crate) fn take_pair(&mut self) -> (Packed, Packed, Vec<Arc<Citation>>) {
    Record,
    RecordType,
    seen: Vec<Seen>,
    shared: Shared<Term>,
    spelling: Vec<u8>,
    Tactic,
    Telescope,
    term: usize,
    Variable,
    words.map(text).collect()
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
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Packs terms as a host sends them, one node at a time and each before its children.
/// A node without its children.
/// Most nodes have been sent before, so it builds a node only the first time.
/// No text has this byte.
/// One copy of each path that this packer spells, since many nodes name one module.
const END_OF_WORD: u8 = 0xff;
enum Kind {
fn citations_of(node: &Term) -> Vec<Citation> {
fn node_of(kind: Kind, number: u128, mut words: Vec<String>, paths: &mut Paths) -> Term {
fn words_of(spelling: &[u8]) -> Vec<String> {
impl Packer {
impl Paths {
pub struct Packer {
struct Paths(HashSet<Path, FixedState>);
struct Seen {
use antt_terms::store::FixedState;
use crate::module::Citation;
use crate::module::Module;
use crate::packed::Packed;
use crate::packed::Shared;
use crate::project::Path;
use crate::term::Fields;
use crate::term::Term;
use std::collections::HashMap;
use std::collections::HashSet;
use std::mem;
use std::sync::Arc;
}
}
}
}
}
}
}
}
