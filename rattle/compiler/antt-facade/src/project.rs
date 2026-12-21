
























































                    .any(|(name, _)| path.names().first() == Some(name))
                    .is_some_and(|it| written.contains(it))
                    .iter()
                    .next()
                    None => library.replace(Source::Module(module)),
                    Some(pieces) => library.replace(Source::Pieces(pieces)),
                    written.insert(library.name.clone());
                && !is_computed
                && !self.exports.contains(&library.name)
                && let Some((layers, rest)) = in_layers(&library.name, module, threads)
                && let Some(emptied) = pieces.emptied.take()
                && let Some(pieces) = Pieces::take(&library.name, module, threads)
                && let Some(Source::Pieces(layers)) = self.libraries.pop().map(|it| it.source)
                && self.computed.iter().all(|(own, _)| *own != library.name)
                *layered = Some(library.beside(layers_of(&library.name), layers));
                .all(|it| it.is_ascii_alphanumeric() || it == '_')
                .any(|it| !it.signature.further.is_empty())
                .cloned()
                .collect();
                .definitions
                .filter(|it| is_read(it))
                .imports
                .iter()
                .keys()
                .problems
                .push(format!("`{path}` may not contain `{JOINER}`, or end in `.'`"));
                .push(format!("a part of {path} is repeated or missing"));
                .push(format!("can't read {}: {error}", folder.display()));
                .push(format!("no folder has the library {name}"));
                .push(format!("two files define `{path}{suffix}`"));
                .push(format!("{path} may only pass on items by their names"));
                .push(format!("{} has no modules", folder.display()));
                below.extend(texts.modules().filter_map(|it| Some(it.split('.').nth(1)?.to_string())));
                continue;
                continue;
                if let Source::Files(_) = library.source {
                let (root, _) = library.roots.get_key_value(below.split('.').next()?)?;
                let below = name.strip_prefix(&library.name)?.strip_prefix('.')?;
                let mut module = rejoin(layers, *emptied);
                let mut names = path.split('.').map(String::from);
                let path = name.replace(JOINER, ".");
                let root = names.next().unwrap_or_default();
                library.divide(lines);
                library.divide(pieces);
                library.divide(rest);
                library.source = Source::Pieces(pieces);
                match Pieces::by_level(&library.name, &mut module, false, threads) {
                name.split('.')
                private.insert(module.path.names().to_vec());
                return;
                roots.entry(root).or_default().extend(names.next());
                self.exports.remove(&layers_of(&library.name));
                self.folders
                self.homes.remove(&library.name);
                self.libraries.push(Library::new(name, Source::Interface));
                self.problems.push(given_both_ways(name));
                self.shared.insert(name.to_string());
                small.insert(library.name.clone());
                Some((file.location_id, root.as_str()))
                }
                }
            "{parent}.{}",
            && module
            (library.roots, library.sum_of_roots) = (roots.clone(), sum);
            ..Project::default()
            .filter_map(|library| library.name.split(JOINER).next());
            .is_some_and(|library| self.indirect.contains(library) || is_set_apart(library))
            .iter()
            .libraries
            .next()
            axioms: self.axioms.clone(),
            below.extend(entries.filter_map(stem));
            continue;
            floors.add(module, &self.typed_by, threads);
            folders: self.folders.clone(),
            for name in files.chain([library.name.clone()]) {
            generated,
            hashed: self.hashed.clone(),
            if !self.exports.contains(&library.name) {
            if !self.has_library(name) {
            if is_shared || is_passed_on {
            if let Some(lines) = pass_on_directly(module, &self.homes) {
            if let Some(texts) = self.hashed.libraries.get(name) {
            if let Source::Module(module) = &mut library.source
            if let Source::Pieces(pieces) = &mut library.source
            if module.item_count() <= MANY_ITEMS {
            let all = pieces.passed_on.iter().map(|it| self.homes.follow(it));
            let authors = module.imports.iter().filter(|(_, name)| is_written(name));
            let below = roots.entry(name.clone()).or_default();
            let entries = std::fs::read_dir(folder).into_iter().flatten().flatten();
            let few = module.imports.iter().filter(|(_, name)| small.contains(*name));
            let files = library.files().map(|(name, _)| name);
            let is_computed = self.computed.iter().any(|(own, _)| *own == library.name);
            let is_private = !self.exports.contains(&library.name);
            let is_read = |path: &Path| {
            let is_written = |name: &String| {
            let library = |module: &str| module.split('.').next().unwrap_or_default().to_string();
            let shown = Vec::from_iter(all.filter(|it| self.exports.contains(&library(&it.0))));
            let Source::Module(module) = &mut library.source else {
            let Source::Module(module) = &mut library.source else {
            let stem = |it: DirEntry| Some(it.path().file_stem()?.to_str()?.to_string());
            library.files().find_map(|(name, file)| {
            module.authors = authors.map(|(path, _)| path.clone()).collect();
            module.folders = module
            module.greater_number = self.greater_number.clone();
            module.imports.entry(from.clone()).or_default();
            module.small = few.map(|(path, _)| path.clone()).collect();
            modules.push(child);
            modules.push(parent.clone());
            name.chars()
            None => names.join("."),
            None => self.problems.push(DAMAGED.to_string()),
            None => self.problems.push(format!("the files of {name} don't fit their paths")),
            open.pop();
            open.push((child, std::fs::read_dir(&path)?));
            path.file_stem().unwrap_or_default().display()
            problems: self.problems.clone(),
            project.add_cache(&cache.to_string_lossy());
            return None;
            return self
            return self.problems.push(DAMAGED.to_string());
            return self.problems.push(DAMAGED.to_string());
            return;
            return;
            self.add_layers(index + added, layers);
            self.homes.insert(&owner.name, Listed::new(&owner.name, &shown, &pieces.kept));
            self.libraries.push(library);
            self.module_name(self.redirects.get(import).unwrap_or(import))
            self.passed_on.extend(homes.modules().cloned());
            self.problems
            self.problems
            self.problems
            self.problems
            self.problems
            self.problems
            self.problems.push(DAMAGED.to_string());
            self.problems.push(given_both_ways(&name));
            self.reported_alone.insert(layers.name.clone());
            self.whole.extend(texts.modules().cloned());
            Some((name, rest)) => [&[name], rest].concat().join("."),
            Some(interface) => self.interfaces.push((Arc::new(interface), false)),
            Some(texts) => _ = self.hashed.libraries.insert(name.to_string(), Arc::new(texts)),
            suffix: suffix.to_string(),
            written,
            {
            {
            {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !is_private
            } else if let Some(pieces) = Pieces::by_level(&library.name, module, is_private, threads) {
            } else if self.has_source(name, |it| !matches!(it, Source::Interface)) {
            })
            };
            };
            };
            };
        &mut self,
        &mut self,
        &self.0
        );
        // The link fails unless they reach it, from here or from an interface.
        Arc::make_mut(&mut module.authors_imports).refuse(|from| self.is_indirect(from));
        Arc::make_mut(&mut self.0).push(name.to_string());
        bytes: &impl Bytes,
        checksum: &[u8],
        checksum: Option<&[u8]>,
        f.write_str(&self.0.join("."))
        floors
        floors.retain(|module| !private.contains(module));
        for (added, (index, layers)) in layered.enumerate() {
        for (name, folder) in &self.folders {
        for cache in &self.caches {
        for library in &mut self.libraries {
        for library in &mut self.libraries {
        for library in &mut self.libraries {
        for library in self.libraries.iter().filter(|it| !is_set_apart(&it.name)) {
        for mut library in std::mem::take(&mut self.libraries) {
        for name in head.libraries() {
        for suffix in files.duplicates() {
        if !module.passes_on_only_names() {
        if !self.records.take_from(records).is_empty() || is_cut {
        if is_passed_on {
        if let Some((from, _)) = &self.greater_number
        if let Some(texts) = self.hashed.libraries.get(name) {
        if let Source::Pieces(pieces) = &owner.source {
        if module.has_wrong_parts {
        if path.0.iter().any(|name| name.contains(JOINER)) || is_set_apart(&name) {
        if path.is_dir() {
        if self.has_source(&name, |it| matches!(it, Source::Interface)) {
        if self.reported_alone.contains(&owner.name) {
        if self.whole.len() == earlier {
        is_passed_on: bool,
        is_passed_on: bool,
        is_shared: bool,
        is_shared: bool,
        length: u64,
        let (mut private, mut written) = (BTreeSet::new(), BTreeSet::new());
        let (sum, roots) = (Sum::of(&roots), Arc::new(roots));
        let bytes = self.records.take_from(bytes);
        let child = format!(
        let earlier = self.whole.len();
        let folder = PathBuf::from(folder);
        let interface = Arc::new(head.over(stored));
        let is_cut = records.last().is_some_and(|it| *it != b'\n');
        let is_exported = |it: &String| self.exports.contains(it) || self.passed_on.contains(it);
        let is_plain = |name: &str| {
        let layered = layered.into_iter().enumerate().filter_map(|(index, it)| Some((index, it?)));
        let mut floors = std::mem::take(&mut self.floors);
        let mut layered = Vec::from_iter(self.libraries.iter().map(|_| None));
        let mut libraries = self.libraries.iter();
        let mut library = (1..=names.len()).map(|len| (names[..len].join(JOINER), &names[len..]));
        let mut names = self.folders.iter().map(|(name, _)| name.as_str());
        let mut project = Project {
        let mut roots = Roots::from([(BUILT_IN.to_string(), BTreeSet::new())]);
        let mut small = BTreeSet::new();
        let mut taken = BTreeSet::from_iter(roots.chain([BUILT_IN]));
        let name = path.0.join(JOINER);
        let name = self.module_name(module);
        let owner = &self.libraries[index];
        let path = entry?.path();
        let records = std::fs::read(folder.join(IN_CACHE)).unwrap_or_default();
        let roots = self
        let Some((_, folder)) = self.folders.iter().find(|(library, _)| library == name) else {
        let Some((head, floors, homes)) = Head::read(bytes, checksum) else {
        let Some(entry) = entries.next() else {
        let Some(head) = self.add_head(&bytes, None, false, false) else {
        let Some(head) = self.add_head(&stored, Some(checksum), is_shared, is_passed_on) else {
        let Some(stored) = Stored::open(path, start, length) else {
        libraries.any(|library| library.name == name && is_wanted(&library.source))
        match head.with_all_parts(bytes) {
        match library.rfind(|(name, _)| self.has_library(name)) {
        match Texts::new(name, paths, bytes) {
        module.place(path, |import| {
        name.split('.')
        names.find(|name| !is_plain(name) || !taken.insert(name))
        Path(names.into())
        path: &str,
        project
        records: &[u8],
        self.add_library(path, Source::Files(files));
        self.add_library(path, Source::Module(module));
        self.caches.push(folder);
        self.computed.push((path.0.join(JOINER), item.to_string()));
        self.exports.extend(self.homes.libraries_behind(&self.exports));
        self.exports.insert(layers.name.clone());
        self.exports.insert(path.0.join(JOINER));
        self.floors.extend(floors);
        self.folders.push((name.to_string(), folder.into()));
        self.greater_number = Some((module, item.to_string()));
        self.handles.number(&mut module);
        self.homes.encode(is_exported)
        self.homes.extend(homes);
        self.indirect.insert(path.0.join(JOINER));
        self.interfaces.push((interface, is_passed_on));
        self.libraries.insert(index, layers);
        self.libraries.iter().any(|library| library.name == name)
        self.libraries.iter().find_map(|library| {
        self.libraries.push(Library::new(&name, source));
        self.looking_for_damage.extend(interface.look_for_damage());
        self.records.take_from(&records);
        self.redirects.insert(from, to);
        self.reported_alone.insert(path.0.join(JOINER));
        self.typed_by.push(TypedBy {
        self.whole.sort();
        Some(head)
        start: u64,
        threads::for_each(self.libraries.iter_mut().zip(&mut layered), threads, |(library, layered)| {
        {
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
        } else if let Err(error) = list_modules(name, folder, &mut self.whole) {
        } else if path.ends_with("Lib.antt") {
        } else if path.extension().is_some_and(|it| it == "antt") {
        })
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
    #[allow(clippy::too_many_arguments)]
    ) -> Option<Head> {
    ) {
    ///
    /// `bytes` a zero after each file.
    /// A copy with no file, generated module or interface.
    /// a new definition could rename others, and change the interfaces of later checks that don't use it.
    /// Adds a library of one generated module.
    /// Adds a library that an author wrote.
    /// Adds a library that is read from disk, and checked only as far as it is imported.
    /// Adds the libraries that an earlier check exported. The bytes are trusted.
    /// An exported module isn't divided like this. A piece is part of its items' names in an interface, so
    /// check keeps only what it needs of that.
    /// Checks all of a folder's library, and not only what is imported.
    /// Each with whether the check passes it on.
    /// Fails the check if antt finds that library's folder otherwise. `paths` has blanks between them, and
    /// Has later generated modules find the items of `from` in `to`, which is trusted to pass them on.
    /// Has the check compute a generated definition, whose type is `Option (List ℕ)`.
    /// If it is shared, each later check has its libraries from elsewhere, so this one exports nothing
    /// its bound on the level.
    /// Keeps authors' files, and their imports in later generated modules, from naming a library.
    /// Marks a library that others build on. If a marked one has errors, no unmarked one's are reported.
    /// Names the function that gives the number of the greater of two levels, from their numbers.
    /// Nor is one whose definitions are computed, since those are found by their names.
    /// of them. If it is passed on, this one exports it whole.
    /// Puts a library of files or a generated one in the interface that the check returns.
    /// Puts each module that was divided in layers together again.
    /// Puts them before the library at this index, which passes their items on.
    /// Returns a file that is a module at the top of its library, and would hide another library there.
    /// Returns a folder's name under which antt could find a built-in module, or another library's.
    /// Returns antt's own name for the module at `path`. As in antt, the longest library's path wins.
    /// Returns the bounds that a later check may need.
    /// Says that an author's item `f` in `written` has the type `f` + `suffix` in `generated`, and so
    /// Takes the folders' checked files from an earlier check's cache, which is only read.
    /// Tells each library how all their paths begin.
    /// The accepted axioms, each with where its library is.
    /// The definitions whose bytes are wanted, each after antt's name for its module.
    /// The folders' modules that are checked even if nothing imports them.
    /// The interfaces' libraries that each later check has without this one.
    /// The layered modules that this one exports as they came.
    /// The same, from a range of a file that begins with `checksum`, after its records were cut off. The
    /// their count, and only messages read them.
    /// Those of the interfaces' items.
    /// Those that later checks can use.
    /// What the stand-ins pass on, in antt's form.
    /// What was wrong with the inputs, for the check to report.
    /// Whether a library may name only what it imports. antt's tables of the rest grow with the square of
    /// Whether no author may import from it.
    floors: Floors,
    fn add_head(
    fn add_layers(&mut self, index: usize, layers: Library) {
    fn add_library(&mut self, path: &Path, source: Source) {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn has_library(&self, name: &str) -> bool {
    fn has_source(&self, name: &str, is_wanted: fn(&Source) -> bool) -> bool {
    fn is_indirect(&self, module: &Path) -> bool {
    fn module_name(&self, Path(names): &Path) -> String {
    folder: &std::path::Path,
    format!("the library `{name}` is both checked here and given by an interface")
    greater_number: Option<(Path, String)>,
    let mut open = vec![(root.to_string(), std::fs::read_dir(folder)?)];
    modules: &mut Vec<String>,
    Ok(())
    passed_on: BTreeSet<String>,
    pub fn add_cache(&mut self, folder: &str) {
    pub fn add_files(&mut self, path: &Path, files: Files) {
    pub fn add_folder(&mut self, name: &str, folder: &str) {
    pub fn add_interface(&mut self, bytes: &[u8]) {
    pub fn add_module(&mut self, path: &Path, mut module: Module) {
    pub fn add_stored_interface(
    pub fn check_whole(&mut self, name: &str) {
    pub fn compute(&mut self, path: &Path, item: &str) {
    pub fn export(&mut self, path: &Path) {
    pub fn hold_folder(&mut self, name: &str, paths: &str, bytes: &[u8]) {
    pub fn mark_indirect(&mut self, path: &Path) {
    pub fn number_greater_level_by(&mut self, module: Path, item: &str) {
    pub fn push(&mut self, name: &str) {
    pub fn redirect(&mut self, from: Path, to: Path) {
    pub fn report_alone(&mut self, path: &Path) {
    pub fn type_by(&mut self, written: Path, generated: Path, suffix: &str) {
    pub(crate) axioms: BTreeMap<RestedOn, String>,
    pub(crate) caches: Vec<PathBuf>,
    pub(crate) computed: Vec<(String, String)>,
    pub(crate) exports: BTreeSet<String>,
    pub(crate) fn divide_by_floor(&mut self, threads: usize) -> Floors {
    pub(crate) fn divide_large_modules(&mut self, threads: usize) {
    pub(crate) fn exported_homes(&self) -> String {
    pub(crate) fn find_shadowing_file(&self) -> Option<(u32, &str)> {
    pub(crate) fn find_shadowing_folder(&self) -> Option<&str> {
    pub(crate) fn folders_alone(&self) -> Project {
    pub(crate) fn names(&self) -> &[String] {
    pub(crate) fn new(names: Vec<String>) -> Path {
    pub(crate) fn rejoin_layers(&mut self, threads: usize) {
    pub(crate) fn share_roots(&mut self) {
    pub(crate) folders: Vec<(String, PathBuf)>,
    pub(crate) handles: Handles,
    pub(crate) has_few_mounts: bool,
    pub(crate) hashed: Hashed,
    pub(crate) homes: Homes,
    pub(crate) indirect: BTreeSet<String>,
    pub(crate) interfaces: Vec<(Arc<Interface>, bool)>,
    pub(crate) libraries: Vec<Library>,
    pub(crate) looking_for_damage: Vec<JoinHandle<()>>,
    pub(crate) problems: Vec<String>,
    pub(crate) records: Records,
    pub(crate) reported_alone: BTreeSet<String>,
    pub(crate) shared: BTreeSet<String>,
    pub(crate) stand_in_tables: Vec<Vec<u8>>,
    pub(crate) whole: Vec<String>,
    redirects: BTreeMap<Path, Path>,
    root: &str,
    typed_by: Vec<TypedBy>,
    while let Some((parent, entries)) = open.last_mut() {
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
#[derive(Clone, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Default)]
) -> std::io::Result<()> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A project: the libraries of one check, each of which may import those added before it.
/// A library's own name has one segment in antt. So we join its path with this, and mount the
/// Adds the modules below a folder, which is the module `root`. A folder's own text is in `Lib.antt`.
/// library at the path.
/// Past this many items, having a module in scope takes longer than reading a snippet does.
/// The path by which source names a library or a module, like `Geometry.specs.Shapes`.
/// The two could be of different builds, and a name could then mean one thing in each.
const MANY_ITEMS: usize = 1000;
fn given_both_ways(name: &str) -> String {
fn list_modules(
impl fmt::Display for Path {
impl Path {
impl Project {
pub struct Path(Arc<Vec<String>>);
pub struct Project {
pub(crate) const DAMAGED: &str = "an interface is damaged";
pub(crate) const JOINER: &str = "-";
use antt_elab::session::RestedOn;
use crate::check::BUILT_IN;
use crate::check::hashed::Hashed;
use crate::check::hashed::Texts;
use crate::floors::Floors;
use crate::floors::TypedBy;
use crate::handles::Handles;
use crate::interface::Bytes;
use crate::interface::Head;
use crate::interface::Interface;
use crate::interface::Stored;
use crate::library::Files;
use crate::library::Library;
use crate::library::Roots;
use crate::library::Source;
use crate::module::Module;
use crate::module::Sum;
use crate::pieces::homes::Homes;
use crate::pieces::homes::Listed;
use crate::pieces::layers::in_layers;
use crate::pieces::layers::is_set_apart;
use crate::pieces::layers::layers_of;
use crate::pieces::layers::rejoin;
use crate::pieces::Pieces;
use crate::pieces::stand_ins::pass_on_directly;
use crate::records::IN_CACHE;
use crate::records::Records;
use crate::threads;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt;
use std::fs::DirEntry;
use std::path::PathBuf;
use std::sync::Arc;
use std::thread::JoinHandle;
}
}
}
}
}
}
