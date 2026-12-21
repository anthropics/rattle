// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generated module.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::hash::Hash;
use std::hash::Hasher;
use std::sync::Arc;
use std::sync::OnceLock;

use antt_elab::artifact::sha256;
use antt_elab::ast::Passes;
use antt_elab::names::Name;
use antt_elab::plugin::BuiltImport;
use antt_elab::plugin::BuiltModule;
use antt_elab::plugin::BuiltUse;
use antt_elab::plugin::Stretch;
use antt_elab::session::entry::LeafForm;
use antt_elab::span::Handle;
use antt_terms::level::Level;
use antt_terms::level::LevelParam;
use antt_terms::store::FixedState;
use antt_text::hash::Sha256;

use crate::floors::Floor;
use crate::imports::Imports;
use crate::levels::Levels;
use crate::levels::Signature;
use crate::order::cycles_in_order;
use crate::packed::Packed;
use crate::packed::Shared;
use crate::packer::Packer;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::term::Snippet;
use crate::term::Term;
use crate::threads;

pub(crate) type Citation = (Path, String, Option<Levels>);

pub(crate) struct Definition {
    pub name: String,
    pub ty: Packed,
    pub body: Packed,
    pub opaque: bool,
    pub location_id: u32,
    pub signature: Signature,
    /// The further levels whose numbers it mentions, and those whose numbers it takes.
    pub numbered: BTreeSet<u32>,
    /// Whether it may name a further level, other than in a citation.
    pub names_levels: bool,
    pub numbers: BTreeMap<u32, String>,
    /// The items that it cites, each with the levels that are written.
    cited: Box<[Arc<Citation>]>,
    snippets: Vec<Snippet>,
    sum_of_terms: OnceLock<Sum>,
}

/// `cited` and `snippets` follow from the terms, for which their sum stands.
impl Hash for Definition {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let Definition {
            name,
            ty,
            body,
            opaque,
            location_id,
            signature,
            numbered,
            names_levels,
            numbers,
            cited: _,
            snippets,
            sum_of_terms: _,
        } = self;
        (name, self.sum_of_terms().digest, opaque, location_id).hash(state);
        (signature, numbered, names_levels, numbers).hash(state);

        // The sum tells how many there are.
        if !snippets.is_empty() {
            let ids = ty.snippet_ids().chain(body.snippet_ids());
            ids.for_each(|location_id| location_id.hash(state));
        }
    }
}

impl Definition {
    /// It leaves out the snippets' location ids, which are all that changes in the terms.
    fn sum_of_terms(&self) -> &Sum {
        self.sum_of_terms.get_or_init(|| {
            let mut bytes = Bytes::default();
            self.ty.hash_unplaced(&mut bytes);
            self.body.hash_unplaced(&mut bytes);
            bytes.sum()
        })
    }

    /// The names of its constructors, if it is a data type.
    pub fn constructors(&self) -> impl Iterator<Item = &String> {
        let fields = match self.body.after_lambdas() {
            Some(Term::Data(fields)) => &fields.0[..],
            _ => &[],
        };
        fields.iter().map(|(name, _)| name)
    }

    pub fn constructors_of_several_fields(&self) -> Vec<String> {
        if self.constructors().next().is_none() {
            return Vec::new();
        }

        let body = self.body.unpack();
        let mut inside = &body;
        while let Term::Lambda(_, rest) = inside {
            inside = rest;
        }
        let Term::Data(fields) = inside else {
            return Vec::new();
        };
        let has_several =
            |ty: &Term| matches!(ty, Term::Pi(_, _, rest) if matches!(**rest, Term::Pi(..)));
        let several = fields.0.iter().filter(|(_, ty)| has_several(ty));
        several.map(|(name, _)| name.clone()).collect()
    }

    /// Whether it has a further level, or a snippet that names the logic's, by a word or through an import.
    pub fn names_a_level(&self, imports: &Imports) -> bool {
        let is_break = |it: char| !it.is_alphanumeric() && it != '_';
        let names = |it: &Snippet| {
            !it.level.is_empty() && it.text.split(is_break).any(|word| word == it.level)
                || imports.give_logic_level(it)
        };
        !self.signature.further.is_empty() || self.snippets.iter().any(names)
    }

    pub fn cited(&self) -> impl Iterator<Item = &Citation> {
        self.cited.iter().map(|it| &**it)
    }

    /// All the names that it declares.
    pub fn names(&self) -> impl Iterator<Item = &String> {
        self.constructors().chain([&self.name])
    }

    pub fn snippet_ids(&self) -> impl Iterator<Item = u32> {
        self.snippets.iter().map(|it| it.location_id)
    }

    /// Gives each snippet another location id.
    pub fn relocate_snippets(&mut self, mut relocate: impl FnMut(u32) -> u32) {
        if self.snippets.is_empty() {
            return;
        }
        self.snippets.clear();
        for term in [&mut self.ty, &mut self.body] {
            self.snippets.extend(term.relocate_snippets(&mut relocate));
        }
    }

    /// It keeps their order, which a fingerprint sees.
    fn shift_locations(&mut self, offset: u32) {
        if self.location_id != NO_LOCATION {
            self.location_id += offset;
        }
        if self.snippets.is_empty() {
            return;
        }
        for snippet in &mut self.snippets {
            snippet.location_id += offset;
        }
        for term in [&mut self.ty, &mut self.body] {
            term.relocate_snippets(|location_id| location_id + offset);
        }
    }

    pub fn cited_in(&self, module: &Path) -> impl Iterator<Item = &String> {
        let cited = self.cited().filter(move |(path, ..)| path == module);
        cited.map(|(_, item, _)| item)
    }
}

/// A set of public definitions, in any order. Only data types, or functions by cases, may cite each other in a cycle.
#[derive(Default, Hash)]
pub struct Module {
    pub(crate) path: Path,
    pub(crate) has_level: bool,
    /// The type of the instance that its definitions take.
    pub(crate) instance: Option<(Path, String)>,
    /// `mod NAME {𝓁 ≥ floor} where`. Only a piece has one.
    pub(crate) floor: u32,
    /// Its definitions have further levels, and each takes the logic's as one of its own.
    pub(crate) has_no_line: bool,
    /// In such a piece, the items that it cites of the pieces below it, each with antt's name for its piece.
    pub(crate) below: BTreeMap<String, String>,
    /// Of each cited item that has further levels.
    pub(crate) cited_floors: BTreeMap<(Path, String), Floor>,
    pub(crate) greater_number: Option<(Path, String)>,
    /// The imports that an author wrote.
    pub(crate) authors: BTreeSet<Path>,
    /// Those that are read from folders.
    pub(crate) folders: BTreeSet<Path>,
    /// Those that are generated in the same project, and have few items.
    pub(crate) small: BTreeSet<Path>,
    signature: Signature,
    /// Each module that this one mentions, with antt's own name for it.
    pub(crate) imports: BTreeMap<Path, String>,
    /// The modules whose items are in scope in snippets.
    pub(crate) opened: Vec<Path>,
    /// The modules that snippets may name.
    pub(crate) used: Vec<Path>,
    /// Other modules' items that this one exports too.
    pub(crate) passed_on: BTreeSet<(Path, String)>,
    /// Those of them that take no level. Their own module may take none either.
    pub(crate) passed_on_with_no_level: BTreeSet<String>,
    /// Other modules' items that each of this one's bodies sees through.
    pub(crate) unfolded: Vec<(Path, String)>,
    /// The names that the snippet with each location id gets from no opened module.
    pub(crate) withheld: BTreeSet<(u32, String)>,
    pub(crate) authors_imports: Arc<Imports>,
    pub(crate) definitions: Vec<Definition>,
    /// Whether one of the parts that it was built from was repeated or missing.
    pub(crate) has_wrong_parts: bool,
    pub(crate) nodes: Shared<Term>,
    pub(crate) citations: Shared<Citation>,
}

impl Module {
    /// Gives the module a level parameter `𝓁`. Built terms pass it on, and snippets have to write it.
    pub fn take_level(&mut self) {
        self.has_level = true;
    }

    /// Gives each definition that takes the level an instance of this type too, unless its signature
    /// leaves that out. antt passes it on, in built terms and in snippets.
    pub fn take_instance(&mut self, module: Path, item: &str) {
        self.imports.entry(module.clone()).or_default();
        self.instance = Some((module, item.to_string()));
    }

    /// Puts the items that `module` exports in scope in every snippet. The module has to be trusted,
    /// since a name in scope can change how any text is read.
    pub fn open(&mut self, module: Path) {
        self.imports.entry(module.clone()).or_default();
        self.opened.push(module);
    }

    /// Lets every snippet write `c.item` for an item of the module `a.b.c`. No item comes into scope.
    ///
    /// So in a pattern, an item without its `c.` is a variable and matches anything. That is usually
    /// refused for a constructor or a `pattern abbrev`, but not for a renamed constructor or a
    /// plain definition.
    pub fn use_module(&mut self, module: Path) {
        self.imports.entry(module.clone()).or_default();
        self.used.push(module);
    }

    /// Exports another module's item too, so that an interface with this module also has that item.
    /// It can't define that name too. If it has a level, it passes the item on at that level.
    pub fn pass_on(&mut self, module: Path, item: &str) {
        self.imports.entry(module.clone()).or_default();
        self.passed_on.insert((module, item.to_string()));
    }

    /// Gives every function of this module the line `unfolding item`. antt refuses that unless the
    /// item is `unfoldable`.
    pub fn unfold(&mut self, module: Path, item: &str) {
        self.imports.entry(module.clone()).or_default();
        self.unfolded.push((module, item.to_string()));
    }

    /// Keeps an opened module's item of this name out of one snippet's scope.
    pub fn withhold(&mut self, location_id: u32, name: &str) {
        self.withheld.insert((location_id, name.to_string()));
    }

    /// The definitions that follow have this signature.
    pub fn set_signature(&mut self, signature: Signature) {
        if !signature.further.is_empty() {
            self.imports.entry(numbers_module()).or_default();
        }
        self.signature = signature;
    }

    pub fn define(&mut self, name: &str, ty: Term, body: Term, opaque: bool, location_id: u32) {
        let mut terms = Packer::of(self);
        terms.push_whole(ty);
        terms.push_whole(body);
        self.define_sent(name, &mut terms, opaque, location_id);
    }

    /// The same, with the two terms that were sent.
    pub fn define_sent(&mut self, name: &str, terms: &mut Packer, opaque: bool, location_id: u32) {
        let (ty, body, cited) = terms.take_pair();
        let (mut snippets, mut numbered, mut names_levels) = (Vec::new(), BTreeSet::new(), false);
        for term in [&body, &ty] {
            self.collect(term, (&mut snippets, &mut numbered, &mut names_levels));
        }
        for same_module in cited.chunk_by(|a, b| a.0 == b.0) {
            self.import(&same_module[0].0);
        }
        for snippet in &snippets {
            Arc::make_mut(&mut self.authors_imports).add_snippet(snippet.location_id);
        }
        self.definitions.push(Definition {
            name: name.to_string(),
            ty,
            body,
            opaque,
            location_id,
            signature: self.signature.clone(),
            names_levels: names_levels || !snippets.is_empty() || !numbered.is_empty(),
            numbered,
            numbers: BTreeMap::new(),
            cited: cited.into(),
            snippets,
            sum_of_terms: OnceLock::new(),
        });
    }

    /// Does most of the work of hashing it now, on this thread.
    pub(crate) fn sum_terms(&self) {
        for definition in &self.definitions {
            definition.sum_of_terms();
        }
    }

