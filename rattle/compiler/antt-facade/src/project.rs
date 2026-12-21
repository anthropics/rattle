// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A project: the libraries of one check, each of which may import those added before it.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt;
use std::fs::DirEntry;
use std::path::PathBuf;
use std::sync::Arc;
use std::thread::JoinHandle;

use antt_elab::session::RestedOn;

use crate::check::hashed::Hashed;
use crate::check::hashed::Texts;
use crate::check::BUILT_IN;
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
use crate::pieces::Pieces;
use crate::pieces::homes::Homes;
use crate::pieces::homes::Listed;
use crate::pieces::layers::in_layers;
use crate::pieces::layers::is_set_apart;
use crate::pieces::layers::layers_of;
use crate::pieces::layers::rejoin;
use crate::pieces::stand_ins::pass_on_directly;
use crate::records::IN_CACHE;
use crate::records::Records;
use crate::threads;

/// The path by which source names a library or a module, like `Geometry.specs.Shapes`.
#[derive(Clone, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Path(Arc<Vec<String>>);

impl Path {
    pub(crate) fn new(names: Vec<String>) -> Path {
        Path(names.into())
    }

    pub(crate) fn names(&self) -> &[String] {
        &self.0
    }

    pub fn push(&mut self, name: &str) {
        Arc::make_mut(&mut self.0).push(name.to_string());
    }
}

impl fmt::Display for Path {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.join("."))
    }
}

/// A library's own name has one segment in antt. So we join its path with this, and mount the
/// library at the path.
pub(crate) const JOINER: &str = "-";

/// Past this many items, having a module in scope takes longer than reading a snippet does.
const MANY_ITEMS: usize = 1000;

pub(crate) const DAMAGED: &str = "an interface is damaged";

#[derive(Default)]
pub struct Project {
    pub(crate) folders: Vec<(String, PathBuf)>,
    pub(crate) hashed: Hashed,
    /// The folders' modules that are checked even if nothing imports them.
    pub(crate) whole: Vec<String>,
    /// The accepted axioms, each with where its library is.
    pub(crate) axioms: BTreeMap<RestedOn, String>,
    pub(crate) caches: Vec<PathBuf>,
    /// Each with whether the check passes it on.
    pub(crate) interfaces: Vec<(Arc<Interface>, bool)>,
    pub(crate) looking_for_damage: Vec<JoinHandle<()>>,
    /// The interfaces' libraries that each later check has without this one.
    pub(crate) shared: BTreeSet<String>,
    /// The layered modules that this one exports as they came.
    passed_on: BTreeSet<String>,
    pub(crate) records: Records,
    pub(crate) libraries: Vec<Library>,
    pub(crate) exports: BTreeSet<String>,
    pub(crate) reported_alone: BTreeSet<String>,
    pub(crate) indirect: BTreeSet<String>,
    /// The definitions whose bytes are wanted, each after antt's name for its module.
    pub(crate) computed: Vec<(String, String)>,
    pub(crate) handles: Handles,
    redirects: BTreeMap<Path, Path>,
    /// Those of the interfaces' items.
    floors: Floors,
    pub(crate) homes: Homes,
    /// What the stand-ins pass on, in antt's form.
    pub(crate) stand_in_tables: Vec<Vec<u8>>,
    typed_by: Vec<TypedBy>,
    greater_number: Option<(Path, String)>,
    /// Whether a library may name only what it imports. antt's tables of the rest grow with the square of
    /// their count, and only messages read them.
    pub(crate) has_few_mounts: bool,
    /// What was wrong with the inputs, for the check to report.
    pub(crate) problems: Vec<String>,
}

impl Project {
    /// Adds a library that is read from disk, and checked only as far as it is imported.
    pub fn add_folder(&mut self, name: &str, folder: &str) {
        self.folders.push((name.to_string(), folder.into()));
    }

    /// Fails the check if antt finds that library's folder otherwise. `paths` has blanks between them, and
    /// `bytes` a zero after each file.
    pub fn hold_folder(&mut self, name: &str, paths: &str, bytes: &[u8]) {
        match Texts::new(name, paths, bytes) {
            Some(texts) => _ = self.hashed.libraries.insert(name.to_string(), Arc::new(texts)),
            None => self.problems.push(format!("the files of {name} don't fit their paths")),
        }
    }

    /// Checks all of a folder's library, and not only what is imported.
    pub fn check_whole(&mut self, name: &str) {
        let Some((_, folder)) = self.folders.iter().find(|(library, _)| library == name) else {
            return self
                .problems
                .push(format!("no folder has the library {name}"));
        };

        let earlier = self.whole.len();
        if let Some(texts) = self.hashed.libraries.get(name) {
            self.whole.extend(texts.modules().cloned());
        } else if let Err(error) = list_modules(name, folder, &mut self.whole) {
            self.problems
                .push(format!("can't read {}: {error}", folder.display()));
        }
        if self.whole.len() == earlier {
            self.problems
                .push(format!("{} has no modules", folder.display()));
        }
        self.whole.sort();
    }

    /// Takes the folders' checked files from an earlier check's cache, which is only read.
    pub fn add_cache(&mut self, folder: &str) {
        // The link fails unless they reach it, from here or from an interface.
        let folder = PathBuf::from(folder);
        let records = std::fs::read(folder.join(IN_CACHE)).unwrap_or_default();
        self.records.take_from(&records);
        self.caches.push(folder);
    }

    /// Adds the libraries that an earlier check exported. The bytes are trusted.
    pub fn add_interface(&mut self, bytes: &[u8]) {
        let bytes = self.records.take_from(bytes);
        let Some(head) = self.add_head(&bytes, None, false, false) else {
            return;
        };
        match head.with_all_parts(bytes) {
            Some(interface) => self.interfaces.push((Arc::new(interface), false)),
            None => self.problems.push(DAMAGED.to_string()),
        }
    }

    /// The same, from a range of a file that begins with `checksum`, after its records were cut off. The
    /// check keeps only what it needs of that.
    ///
    /// If it is shared, each later check has its libraries from elsewhere, so this one exports nothing
    /// of them. If it is passed on, this one exports it whole.
    #[allow(clippy::too_many_arguments)]
    pub fn add_stored_interface(
        &mut self,
        records: &[u8],
        path: &str,
        start: u64,
        length: u64,
        checksum: &[u8],
        is_shared: bool,
        is_passed_on: bool,
    ) {
        let is_cut = records.last().is_some_and(|it| *it != b'\n');
        if !self.records.take_from(records).is_empty() || is_cut {
            return self.problems.push(DAMAGED.to_string());
        }
        let Some(stored) = Stored::open(path, start, length) else {
            return self.problems.push(DAMAGED.to_string());
        };
        let Some(head) = self.add_head(&stored, Some(checksum), is_shared, is_passed_on) else {
            return;
        };

        let interface = Arc::new(head.over(stored));
        self.looking_for_damage.extend(interface.look_for_damage());
        self.interfaces.push((interface, is_passed_on));
    }

    fn add_head(
        &mut self,
        bytes: &impl Bytes,
        checksum: Option<&[u8]>,
        is_shared: bool,
        is_passed_on: bool,
    ) -> Option<Head> {
        let Some((head, floors, homes)) = Head::read(bytes, checksum) else {
            self.problems.push(DAMAGED.to_string());
            return None;
        };

        for name in head.libraries() {
            if !self.has_library(name) {
                self.libraries.push(Library::new(name, Source::Interface));
            } else if self.has_source(name, |it| !matches!(it, Source::Interface)) {
                self.problems.push(given_both_ways(name));
            }
            if is_shared || is_passed_on {
                self.shared.insert(name.to_string());
            }
        }
        if is_passed_on {
            self.passed_on.extend(homes.modules().cloned());
        }
        self.floors.extend(floors);
        self.homes.extend(homes);
        Some(head)
    }

    /// Adds a library that an author wrote.
    pub fn add_files(&mut self, path: &Path, files: Files) {
        for suffix in files.duplicates() {
            self.problems
                .push(format!("two files define `{path}{suffix}`"));
        }
        self.add_library(path, Source::Files(files));
    }

    /// Has later generated modules find the items of `from` in `to`, which is trusted to pass them on.
    pub fn redirect(&mut self, from: Path, to: Path) {
        self.redirects.insert(from, to);
    }

    /// Names the function that gives the number of the greater of two levels, from their numbers.
    pub fn number_greater_level_by(&mut self, module: Path, item: &str) {
        self.greater_number = Some((module, item.to_string()));
    }

    /// Says that an author's item `f` in `written` has the type `f` + `suffix` in `generated`, and so
    /// its bound on the level.
    pub fn type_by(&mut self, written: Path, generated: Path, suffix: &str) {
        self.typed_by.push(TypedBy {
            written,
            generated,
            suffix: suffix.to_string(),
        });
    }

    /// Adds a library of one generated module.
    pub fn add_module(&mut self, path: &Path, mut module: Module) {
        if !module.passes_on_only_names() {
            self.problems
                .push(format!("{path} may only pass on items by their names"));
        }
        if module.has_wrong_parts {
            self.problems
                .push(format!("a part of {path} is repeated or missing"));
        }

        if let Some((from, _)) = &self.greater_number
            && module
                .definitions
                .iter()
                .any(|it| !it.signature.further.is_empty())
        {
            module.imports.entry(from.clone()).or_default();
            module.greater_number = self.greater_number.clone();
        }

        Arc::make_mut(&mut module.authors_imports).refuse(|from| self.is_indirect(from));
        module.place(path, |import| {
            self.module_name(self.redirects.get(import).unwrap_or(import))
        });
        self.handles.number(&mut module);
        self.add_library(path, Source::Module(module));
    }
