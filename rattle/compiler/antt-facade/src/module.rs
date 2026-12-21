



































































                    self.import(&arithmetic_module());
                    self.import(&tactics_module());
                ..pub_use(module, item)
                .collect()
                .iter()
                .map(|&index| &self.definitions[index])
                _ => None,
                applied: self.passes_level_to(item).then_some(applied),
                Arc::make_mut(&mut self.authors_imports).add_snippet(snippet.location_id);
                by_name.entry(name).or_default().push(index);
                Term::Global(..)
                Term::LevelNumber(level) => numbered.extend(level.above_further.keys()),
                Term::Snippet(_) => has_snippets = true,
                Term::Snippet(snippet) => Some(snippet.clone()),
                Term::Tactic(..) => {
                Term::UniverseAt(level) => *names_levels |= !level.above_further.is_empty(),
                | Term::Apply(..)
                | Term::Cases(..)
                | Term::Data(_)
                | Term::Declared(_)
                | Term::GlobalAt(..)
                | Term::Innermost(_)
                | Term::InstancePi(..)
                | Term::Lambda(..)
                | Term::Let(..)
                | Term::LetInstance(..)
                | Term::Local(_)
                | Term::Missing => {}
                | Term::Number(_)
                | Term::Opened(_)
                | Term::OrElse(..)
                | Term::OwnUniverse
                | Term::Pair(..)
                | Term::Pi(..)
                | Term::Project(..)
                | Term::Record(_)
                | Term::RecordType(_)
                | Term::Telescope(_)
                | Term::Universe(_)
                | Term::UniverseAboveBothLevels
                | Term::UniverseAboveLevel(_)
                | Term::UniverseOfBody
                | Term::Variable(_)
                || imports.give_logic_level(it)
                }
            !it.level.is_empty() && it.text.split(is_break).any(|word| word == it.level)
            *name = module_name(import);
            ..BuiltModule::default()
            ..Module::default()
            .all(|(_, item)| is_name(item) && !own.contains(item))
            .iter()
            _ => &[],
            Arc::make_mut(&mut self.authors_imports).add_snippet(snippet.location_id);
            authors: self.authors.clone(),
            authors_imports: Arc::default(),
            below: BTreeMap::new(),
            body,
            body,
            BuiltImport::new(name, Handle(written.unwrap_or(NO_LOCATION)))
            bytes.sum()
            bytes: snippet.text.clone(),
            citations: self.citations.clone(),
            citations: Shared::default(),
            cited: _,
            cited: cited.into(),
            cited_floors: BTreeMap::new(),
            column: snippet.column,
            cycle
            definition.shift_locations(offset);
            definition.sum_of_terms();
            definitions: Vec::new(),
            digest: hasher.finish().0,
            floor: self.floor,
            folders: self.folders.clone(),
            for name in definition.names() {
            for snippet in &definition.snippets {
            greater_number: self.greater_number.clone(),
            handle: Handle(snippet.location_id),
            has_level: self.has_level,
            has_no_line: self.has_no_line,
            has_wrong_parts: false,
            ids.for_each(|location_id| location_id.hash(state));
            imports: imports.into_iter().map(import).collect(),
            imports: self.imports.clone(),
            inside = rest;
            instance: self.instance.clone(),
            length: self.0.len(),
            let applied = (module.split('.').count() as _, level_of_the_line());
            let ids = ty.snippet_ids().chain(body.snippet_ids());
            let module = self.imports.get(module)?;
            let mut bytes = Bytes::default();
            let mut paths = self.imports.iter().filter(|(_, it)| *it == name);
            let own = definition.cited_in(&self.path);
            let written = paths.find_map(|(path, _)| self.authors_imports.location_id(path));
            location_id,
            location_id,
            match node {
            name,
            name: name.to_string(),
            names_levels,
            names_levels: names_levels || !snippets.is_empty() || !numbered.is_empty(),
            nodes: self.nodes.clone(),
            nodes: Shared::default(),
            numbered,
            numbered,
            numbers,
            numbers: BTreeMap::new(),
            opaque,
            opaque,
            opened: self.opened.clone(),
            passed_on: BTreeSet::new(),
            passed_on_with_no_level: BTreeSet::new(),
            path: self.path.clone(),
            return true;
            return Vec::new();
            return Vec::new();
            return;
            return;
            roots.digest.hash(&mut contents);
            self.body.hash_unplaced(&mut bytes);
            self.collect(term, (&mut snippets, &mut numbered, &mut names_levels));
            self.definitions.push(definition);
            self.import(&same_module[0].0);
            self.imports.entry(import).or_default();
            self.imports.entry(numbers_module()).or_default();
            self.imports.insert(module.clone(), String::new());
            self.location_id += offset;
            self.signature = definition.signature.clone();
            self.snippets.extend(term.relocate_snippets(&mut relocate));
            self.ty.hash_unplaced(&mut bytes);
            signature,
            signature: self.signature.clone(),
            signature: Signature::default(),
            small: self.small.clone(),
            snippet.location_id += offset;
            snippets,
            snippets,
            snippets.extend(term.preorder().rev().filter_map(|node| match node {
            Some(BuiltUse {
            Some(Term::Data(fields)) => &fields.0[..],
            stretches: self.snippets().into_iter().map(stretch).collect(),
            sum_of_terms: _,
            sum_of_terms: OnceLock::new(),
            term.relocate_snippets(|location_id| location_id + offset);
            ty,
            ty,
            unfolded: self.unfolded.clone(),
            used: self.used.clone(),
            uses,
            Vec::from_iter(own.filter_map(|item| by_name.get(item)).flatten().copied())
            withheld: BTreeSet::new(),
            work: sums.map(|it| it.length).sum(),
            |ty: &Term| matches!(ty, Term::Pi(_, _, rest) if matches!(**rest, Term::Pi(..)));
            }
            }
            }
            })
            }));
        !self.authors.contains(import) && !self.folders.contains(import)
        !self.signature.further.is_empty() || self.snippets.iter().any(names)
        &mut self,
        (name, self.sum_of_terms().digest, opaque, location_id).hash(state);
        (signature, numbered, names_levels, numbers).hash(state);
        (snippets, numbered, names_levels): (&mut Vec<Snippet>, &mut BTreeSet<u32>, &mut bool),
        // The sum tells how many there are.
        BTreeSet::from_iter(all).into_iter().collect()
        BuiltModule {
        by_name
        bytes.sum()
        cited.map(|(_, item, _)| item)
        contents
        contents.sha256()
        cycles_in_order(&edges).into_iter().map(members).collect()
        fields.iter().map(|(name, _)| name)
        Fingerprint(self.contents().sha256())
        for (import, name) in &mut self.imports {
        for (index, definition) in self.definitions.iter().enumerate() {
        for definition in &self.definitions {
        for import in part.imports.into_keys() {
        for mut definition in part.definitions {
        for node in term.nodes() {
        for same_module in cited.chunk_by(|a, b| a.0 == b.0) {
        for snippet in &mut self.snippets {
        for snippet in &snippets {
        for term in [&body, &ty] {
        for term in [&mut self.ty, &mut self.body] {
        for term in [&mut self.ty, &mut self.body] {
        hasher.bytes(&self.0);
        if !self.imports.contains_key(module) {
        if !signature.further.is_empty() {
        if !snippets.is_empty() {
        if has_snippets {
        if self.constructors().next().is_none() {
        if self.definitions.iter().any(|it| !it.snippets.is_empty()) {
        if self.location_id != NO_LOCATION {
        if self.passed_on.is_empty() {
        if self.snippets.is_empty() {
        if self.snippets.is_empty() {
        last.fold(0, |bits, byte| bits << 8 | u64::from(byte))
        let (mut snippets, mut numbered, mut names_levels) = (Vec::new(), BTreeSet::new(), false);
        let (ty, body, cited) = terms.take_pair();
        let all = all.chain(self.authors_imports.terms());
        let all = self.definitions.iter().flat_map(|it| &it.snippets);
        let body = self.body.unpack();
        let by_name = self.by_name();
        let cited = self.cited().filter(move |(path, ..)| path == module);
        let cited_by = |definition: &Definition| {
        let Definition {
        let digits = text.chars().filter_map(|digit| digit.to_digit(16));
        let edges = threads::map(&self.definitions, threads, cited_by);
        let fields = match self.body.after_lambdas() {
        let has_several =
        let import = |name: &String| {
        let imports = BTreeSet::from_iter(self.imports.values().chain(self.below.values()));
        let is_break = |it: char| !it.is_alphanumeric() && it != '_';
        let is_name = |item: &str| !item.contains('.') && Name::of_canonical(item).is_ok();
        let last = self.sum().digest.into_iter().skip(24);
        let members = |cycle: Vec<usize>| {
        let mut all = self.definitions.iter();
        let mut by_name = HashMap::<_, Vec<usize>, _>::default();
        let mut bytes = Bytes::default();
        let mut contents = Bytes::default();
        let mut contents = self.contents();
        let mut has_snippets = false;
        let mut hasher = Sha256::new();
        let mut inside = &body;
        let mut terms = Packer::of(self);
        let names = |it: &Snippet| {
        let own = BTreeSet::from_iter(self.definitions.iter().flat_map(Definition::names));
        let own = self.definitions.iter().flat_map(Definition::names);
        let pass_on = |(module, item): &(Path, String)| {
        let several = fields.0.iter().filter(|(_, ty)| has_several(ty));
        let stretch = |snippet: &Snippet| Stretch {
        let sums = self.definitions.iter().map(Definition::sum_of_terms);
        let Term::Data(fields) = inside else {
        let text = self.0.trim_start_matches("sha256:");
        let word = digits.skip(16 * index).take(16);
        Module {
        Module {
        own.count() + self.passed_on.len()
        self.0.extend_from_slice(bytes);
        self.cited.iter().map(|it| &**it)
        self.constructors().chain([&self.name])
        self.define_sent(name, &mut terms, opaque, location_id);
        self.definitions.push(Definition {
        self.has_level && !self.has_no_line && all.any(|it| !it.signature.has_no_level)
        self.has_level && !self.passed_on_with_no_level.contains(passed_on)
        self.has_level = true;
        self.hash(&mut contents);
        self.imports.entry(module.clone()).or_default();
        self.imports.entry(module.clone()).or_default();
        self.imports.entry(module.clone()).or_default();
        self.imports.entry(module.clone()).or_default();
        self.imports.entry(module.clone()).or_default();
        self.imports.remove(path);
        self.instance = Some((module, item.to_string()));
        self.opened.push(module);
        self.passed_on
        self.passed_on.insert((module, item.to_string()));
        self.path = path.clone();
        self.signature = signature;
        self.snippets.clear();
        self.snippets.iter().map(|it| it.location_id)
        self.sum_of_terms.get_or_init(|| {
        self.unfolded.push((module, item.to_string()));
        self.used.push(module);
        self.withheld.insert((location_id, name.to_string()));
        several.map(|(name, _)| name.clone()).collect()
        sha256(&self.0)
        Sum {
        term: &Packed,
        terms.push_whole(body);
        terms.push_whole(ty);
        uses.extend(self.passed_on.iter().filter_map(pass_on));
        value.hash(&mut bytes);
        while let Term::Lambda(_, rest) = inside {
        word.fold(0, |bits, digit| bits << 4 | u64::from(digit))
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
        } = self;
        })
        });
        };
        };
        };
        };
        };
        };
        };
        };
    ) {
    ///
    /// `cited_floors`, `withheld` and `authors_imports`, which are left empty.
    /// `mod NAME {𝓁 ≥ floor} where`. Only a piece has one.
    /// All the names that it declares.
    /// An empty module that shares this one's copies of nodes and citations.
    /// antt reads a passed-on item as a path, and a definition beside it could take its place.
    /// antt takes the module from its cache unless this changes. `roots` stands for how the project's
    /// As if it had been given the part's signatures and definitions, with `offset` added to their location ids.
    /// Does most of the work of hashing it now, on this thread.
    /// Each module that this one mentions, with antt's own name for it.
    /// Exports another module's item too, so that an interface with this module also has that item.
    /// Gives each definition that takes the level an instance of this type too, unless its signature
    /// Gives each snippet another location id.
    /// Gives every function of this module the line `unfolding item`. antt refuses that unless the
    /// Gives the module a level parameter `𝓁`. Built terms pass it on, and snippets have to write it.
    /// Groups the definitions that cite each other, and puts each group after those that it cites.
    /// In sorted order, which is how antt numbers them.
    /// In such a piece, the items that it cites of the pieces below it, each with antt's name for its piece.
    /// It can't define that name too. If it has a level, it passes the item on at that level.
    /// It keeps their order, which a fingerprint sees.
    /// It leaves out the snippets' location ids, which are all that changes in the terms.
    /// item is `unfoldable`.
    /// Its definitions have further levels, and each takes the logic's as one of its own.
    /// Keeps an opened module's item of this name out of one snippet's scope.
    /// leaves that out. antt passes it on, in built terms and in snippets.
    /// Lets every snippet write `c.item` for an item of the module `a.b.c`. No item comes into scope.
    /// Notes a term's snippets, from last to first, and what it says of levels and tactics.
    /// Of each cited item that has further levels.
    /// One of its four words.
    /// Other modules' items that each of this one's bodies sees through.
    /// Other modules' items that this one exports too.
    /// paths begin, which decides what a snippet may say.
    /// plain definition.
    /// Puts the items that `module` exports in scope in every snippet. The module has to be trusted,
    /// Puts the module at `path` in a project.
    /// refused for a constructor or a `pattern abbrev`, but not for a renamed constructor or a
    /// Returns a module in which a definition has the same scope as in this one, but for `below`,
    /// Returns what antt needs to know before it asks for the definitions, with more `use` lines.
    /// since a name in scope can change how any text is read.
    /// So in a pattern, an item without its `c.` is a variable and matches anything. That is usually
    /// The definitions that follow have this signature.
    /// The further levels whose numbers it mentions, and those whose numbers it takes.
    /// The imports that an author wrote.
    /// The indices of the definitions that declare each name. Constructors may share one.
    /// The items that it cites, each with the levels that are written.
    /// The last 64 bits of their SHA-256.
    /// The modules that snippets may name.
    /// The modules whose items are in scope in snippets.
    /// The names of its constructors, if it is a data type.
    /// The names that the snippet with each location id gets from no opened module.
    /// The same, with the two terms that were sent.
    /// The type of the instance that its definitions take.
    /// Those of them that take no level. Their own module may take none either.
    /// Those that are generated in the same project, and have few items.
    /// Those that are read from folders.
    /// Whether any definition is under a `mod NAME {𝓁} where` line.
    /// Whether it has a further level, or a snippet that names the logic's, by a word or through an import.
    /// Whether it may name a further level, other than in a citation.
    /// Whether one of the parts that it was built from was repeated or missing.
    BuiltUse::new(path, None, true, false, Handle(NO_LOCATION)).of_form(LeafForm::Item)
    cited: Box<[Arc<Citation>]>,
    digest: [u8; 32],
    fn collect(
    fn contents(&self) -> Bytes {
    fn finish(&self) -> u64 {
    fn hash<H: Hasher>(&self, state: &mut H) {
    fn import(&mut self, module: &Path) {
    fn shift_locations(&mut self, offset: u32) {
    fn sum(&self) -> Sum {
    fn sum_of_terms(&self) -> &Sum {
    fn write(&mut self, bytes: &[u8]) {
    length: usize,
    let path = format!("{module}.«{item}»");
    Passes::new(vec![Some(Level::param(LevelParam(0), 0))])
    Path::new(["Prim", "Native", "Nat", "Arith"].map(String::from).into())
    Path::new(["Prim", "Native", "Nat"].map(String::from).into())
    Path::new(vec!["Prim".to_string()])
    pub body: Packed,
    pub fn cited(&self) -> impl Iterator<Item = &Citation> {
    pub fn cited_in(&self, module: &Path) -> impl Iterator<Item = &String> {
    pub fn constructors(&self) -> impl Iterator<Item = &String> {
    pub fn constructors_of_several_fields(&self) -> Vec<String> {
    pub fn define(&mut self, name: &str, ty: Term, body: Term, opaque: bool, location_id: u32) {
    pub fn define_sent(&mut self, name: &str, terms: &mut Packer, opaque: bool, location_id: u32) {
    pub fn fingerprint(&self) -> Fingerprint {
    pub fn names(&self) -> impl Iterator<Item = &String> {
    pub fn names_a_level(&self, imports: &Imports) -> bool {
    pub fn open(&mut self, module: Path) {
    pub fn pass_on(&mut self, module: Path, item: &str) {
    pub fn relocate_snippets(&mut self, mut relocate: impl FnMut(u32) -> u32) {
    pub fn set_signature(&mut self, signature: Signature) {
    pub fn snippet_ids(&self) -> impl Iterator<Item = u32> {
    pub fn take_instance(&mut self, module: Path, item: &str) {
    pub fn take_level(&mut self) {
    pub fn unfold(&mut self, module: Path, item: &str) {
    pub fn use_module(&mut self, module: Path) {
    pub fn withhold(&mut self, location_id: u32, name: &str) {
    pub fn word(&self, index: usize) -> u64 {
    pub location_id: u32,
    pub name: String,
    pub names_levels: bool,
    pub numbered: BTreeSet<u32>,
    pub numbers: BTreeMap<u32, String>,
    pub opaque: bool,
    pub signature: Signature,
    pub ty: Packed,
    pub(crate) authors: BTreeSet<Path>,
    pub(crate) authors_imports: Arc<Imports>,
    pub(crate) below: BTreeMap<String, String>,
    pub(crate) citations: Shared<Citation>,
    pub(crate) cited_floors: BTreeMap<(Path, String), Floor>,
    pub(crate) definitions: Vec<Definition>,
    pub(crate) floor: u32,
    pub(crate) fn add_part(&mut self, part: Module, offset: u32) {
    pub(crate) fn by_name(&self) -> HashMap<&String, Vec<usize>, FixedState> {
    pub(crate) fn groups(&self, threads: usize) -> Vec<Vec<&Definition>> {
    pub(crate) fn has_line(&self) -> bool {
    pub(crate) fn header(&self, mut uses: Vec<BuiltUse>) -> BuiltModule {
    pub(crate) fn identity(&self, roots: &Sum) -> String {
    pub(crate) fn is_generated(&self, import: &Path) -> bool {
    pub(crate) fn item_count(&self) -> usize {
    pub(crate) fn new_part(&self) -> Module {
    pub(crate) fn of(value: &impl Hash) -> Sum {
    pub(crate) fn passes_level_to(&self, passed_on: &str) -> bool {
    pub(crate) fn passes_on_only_names(&self) -> bool {
    pub(crate) fn place(&mut self, path: &Path, module_name: impl Fn(&Path) -> String) {
    pub(crate) fn sha256(&self) -> String {
    pub(crate) fn snippets(&self) -> Vec<&Snippet> {
    pub(crate) fn sum_terms(&self) {
    pub(crate) fn with_no_items(&self) -> Module {
    pub(crate) folders: BTreeSet<Path>,
    pub(crate) greater_number: Option<(Path, String)>,
    pub(crate) has_level: bool,
    pub(crate) has_no_line: bool,
    pub(crate) has_wrong_parts: bool,
    pub(crate) imports: BTreeMap<Path, String>,
    pub(crate) instance: Option<(Path, String)>,
    pub(crate) nodes: Shared<Term>,
    pub(crate) opened: Vec<Path>,
    pub(crate) passed_on: BTreeSet<(Path, String)>,
    pub(crate) passed_on_with_no_level: BTreeSet<String>,
    pub(crate) path: Path,
    pub(crate) small: BTreeSet<Path>,
    pub(crate) unfolded: Vec<(Path, String)>,
    pub(crate) used: Vec<Path>,
    pub(crate) withheld: BTreeSet<(u32, String)>,
    signature: Signature,
    snippets: Vec<Snippet>,
    sum_of_terms: OnceLock<Sum>,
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
#[derive(Clone, Copy, Default)]
#[derive(Default)]
#[derive(Default, Hash)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A generated module.
/// `cited` and `snippets` follow from the terms, for which their sum stands.
/// `module` is antt's own name for one.
/// A set of public definitions, in any order. Only data types, or functions by cases, may cite each other in a cycle.
/// It has `arith`, the lemmas that some tactics build their proofs from.
/// Keeps all that is hashed into it.
/// The SHA-256 of all that a module holds.
/// The SHA-256 of some bytes, and how many they are.
impl Bytes {
impl Definition {
impl Fingerprint {
impl Hash for Definition {
impl Hasher for Bytes {
impl Module {
impl Sum {
pub struct Fingerprint(String);
pub struct Module {
pub(crate) fn arithmetic_module() -> Path {
pub(crate) fn level_of_the_line() -> Passes {
pub(crate) fn numbers_module() -> Path {
pub(crate) fn pub_use(module: &str, item: &str) -> BuiltUse {
pub(crate) fn tactics_module() -> Path {
pub(crate) struct Bytes(Vec<u8>);
pub(crate) struct Definition {
pub(crate) struct Sum {
pub(crate) type Citation = (Path, String, Option<Levels>);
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
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::hash::Hash;
use std::hash::Hasher;
use std::sync::Arc;
use std::sync::OnceLock;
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
