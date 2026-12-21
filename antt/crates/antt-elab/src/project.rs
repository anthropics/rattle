// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The project file (docs/packaging.md §2.2, §3.3): what an out-of-Bazel `antt` — the command
//! line, the language server — reads to learn which LIBRARIES exist and where their sources
//! are, the moment it has to read a second file. There is no manifest-free mode: a file is checked as the module that the project file found by walking up from it, or else from the
//! working directory ([`Project::locate`]), makes it, or not at all (`crate::session::resolver_for`). Inside a Bazel action
//! nothing here runs (an action gets its inputs on its command line).
//!
//! The format is a few lines of JSON, `antt-project.json`, one file for each project (`project/file.rs`). Any key that antt does not read is ignored, and
//! collected ([`Project::unread_note`]). A file imports modules of its own project and of those that its project mounts; any other is an error that names it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

mod file;

/// The project file's name, looked for in the file's directory and each ancestor, and else in the working directory and each of its ancestors ([`Project::locate`]).
pub const PROJECT_FILE: &str = "antt-project.json";

/// The key under which the file names the native extensions that it enables.
pub const NATIVE_EXTENSIONS: &str = "native-extensions";
/// The key under which the file names the axioms that it accepts.
pub const AXIOMS: &str = "axioms";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Library {
    pub name: String,
    pub source: Source,
    /// its declared dependencies: indices into [`Project::libraries`], in the order written
    pub deps: Vec<usize>,
}

/// Where a library's modules come from. Everything else about a library is the same for both: its name is the first segment
/// of its modules' names, its root module is named as the library, its modules form a tree in which a child that is not `pub`
/// is open to its parent and the modules below that, and they name the modules of the libraries that it declares as
/// dependencies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// From files: the module `A.B` is the file `A/B.antt` under `src`. So it is for every library that is read from a
    /// project file.
    Folder {
        /// the `src/` root, absolute (or as absolute as the project file's own path)
        src: PathBuf,
    },
    /// From code: the plug-in that the host registers for the root of the library's name says what each module's children
    /// are, and supplies each module ([`crate::plugin::Plugin`], [`crate::plugin::WithPlugins`]). No key of the project
    /// file says this: it is for a library that a host adds to a [`Project`] as data.
    Plugin,
    /// From an interface ([`crate::interface`]): its modules come as parts.
    Interface { file: PathBuf },
}

impl Library {
    /// A library of files under `src`, whose `mod` lines say what is a module: what a project file declares.
    pub fn of_files(name: impl Into<String>, src: impl Into<PathBuf>, deps: Vec<usize>) -> Library {
        Library {
            name: name.into(),
            source: Source::Folder { src: src.into() },
            deps,
        }
    }

    /// The `src/` root under which its modules' files lie. `None`: they are no files ([`Source::Plugin`]).
    pub fn src(&self) -> Option<&Path> {
        match &self.source {
            Source::Folder { src } => Some(src),
            Source::Plugin | Source::Interface { .. } => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Project {
    /// where it was read from
    pub file: PathBuf,
    pub libraries: Vec<Library>,
    /// The native extensions that the file enables for every check of this project, as written
    /// (`"native-extensions": ["nat"]`). Whether a program has them, and whether each one's
    /// requirements are named, is asked where a session is opened ([`crate::session::natives_of`]): this crate knows
    /// no extension. The files that govern the project's dependencies are not asked: what is not named here or
    /// by the host is not enabled.
    pub native_extensions: Vec<String>,
    /// The axioms that the file accepts in every check of this project, by their whole names (`"axioms": ["lib.M.f"]`).
    /// The files that govern the project's dependencies are not asked.
    pub axioms: Vec<String>,
    /// where libraries are mounted for the texts of others, or for their own
    pub mounts: Vec<Mount>,
    /// the keys that antt does not read, each with the name of the mounted library in whose file it stands (`None`: in
    /// [`Project::file`]), sorted within each file. They change nothing ([`Project::unread_note`])
    pub unread: Vec<(Option<String>, String)>,
}

/// For the texts of the library `by`, the library `library` is mounted at the path `at`: they write `at` for its name, which they cannot write. It is `by` itself or one of its dependencies. What
/// lies on the way to `at` need be no module. But a path below `by`'s own is a child in its tree, once the module above declares it. The imports and `use` lines that a host states go by names; a leaf that it lends to a term goes by mounts, or by names if no text wrote it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mount {
    pub by: usize,
    pub library: usize,
    pub at: String,
}

/// A module's address: its library (by position in the project) and its dotted name — its path
/// below the library's `src/` with `/` read as `.` and the `.antt` suffix dropped; a file `Lib.antt` ([`ROOT_FILE`]) is named by
/// its folder. So the library's ROOT module, whose file is `src/Lib.antt`, has the empty name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ModuleRef {
    pub library: usize,
    pub name: String,
}

/// The file of a library's root module, less `.antt`: `src/Lib.antt`.
/// The root module is named as the library, and its `mod` lines declare the modules whose
/// files stand beside it. Any other module may have its file in its folder under this name too.
pub const ROOT_FILE: &str = "Lib";

/// The advice for a file that can be no module.
pub(crate) const RENAME_OR_MOVE: &str = "; rename or move the file";

/// Whether `name` is a dotted module name that a text can write: one or more segments, each a name
/// with no path separator in it, so that an import can never name a file outside the library.
/// `Err` says what is wrong.
pub fn check_module_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("an empty module name".into());
    }
    for seg in name.split('.') {
        check_segment(name, seg)?;
    }
    if name.split('.').next() == Some("Prim") {
        return Err(format!(
            "`{name}`: `Prim`, `Prim.Axiom`, `Prim.Derive`, `Prim.Cof` and `Prim.Native.…` are antt's built-in modules; no library module may be named `Prim` or `Prim.…`"
        ));
    }
    Ok(())
}

/// Whether `segment` may stand as one segment of a module's name: what [`check_module_name`] asks of each segment, for a host that builds a name from its own parts and checks
/// each part first. A text with a dot in it is refused. `check_module_name` also refuses `Prim` as a first segment, and this call does not. `Err` says what is wrong.
pub fn check_module_segment(segment: &str) -> Result<(), String> {
    if segment.is_empty() {
        return Err("an empty segment of a module's name".into());
    }
    if segment.contains('.') {
        return Err(format!(
            "`{segment}` is not one segment of a module's name: a dot separates two segments"
        ));
    }
    check_segment(segment, segment)
}

/// [`check_module_name`]'s test of `seg`, one segment of `name`, which holds no dot. The error quotes `name`.
fn check_segment(name: &str, seg: &str) -> Result<(), String> {
    if seg.is_empty() {
        return Err(format!("`{name}` has an empty segment"));
    }
    if seg == "deriving" {
        return Err(format!(
            "`{name}`: `deriving` cannot be a module name segment: it is a reserved word"
        ));
    }
    if seg.contains(antt_text::atoms::HOLE) {
        return Err(format!(
            "`{name}`: `◌` cannot stand in a module name (it marks an operator's argument place)"
        ));
    }
    // (the loader takes the longest beginning of a `use` path that is a module, and would take `a.b.*` for this one)
    if seg == "*" {
        return Err(format!(
            "`{name}`: `*` cannot be a module name segment (`from a.b use *` brings every name of the module `a.b`)"
        ));
    }
    // a segment is a run of the lexer's name characters, so that an `import` can write it, minus
    // `/`, `\` and `:`, which a path could use to leave the library. White space would also break
    // the cache, which writes a constructor as `<data type> <constructor>` (crate::artifact, NAMES)
    if let Some(c) = seg
        .chars()
        .find(|&c| matches!(c, '/' | '\\' | ':') || !crate::token::is_name_char(c))
    {
        return Err(format!(
            "`{name}` is not a module name: the character U+{:04X} cannot stand in a segment (a segment is written like any name, with no white space and none of `( ) {{ }} ; , @ \" « »`, and may not contain `/`, `\\` or `:`): modules are named by dotted path below the library's `src/`, `Data.Vec` for `src/Data/Vec.antt`",
            c as u32
        ));
    }
    // (A text writes a segment as it writes a name, bare or in `« »`. Only these can still be none, and to ask runs the lexer.)
    if (seg == "_" || seg.starts_with('?'))
        && let Err(why) = crate::names::Name::atom(seg)
    {
        return Err(format!("`{name}` is not a module name: {why}"));
    }
    Ok(())
}

/// Whether a reader cannot take `c` in by eye.
fn hidden(c: char) -> bool {
    c == '\n' || antt_text::lexer::is_forbidden(c)
}

/// `text` with each such character, quote and backslash written out.
fn written_out(text: &str) -> String {
    // (not `{text:?}`: that escapes by Rust's notion of what prints, which lets through a blank
    // such as U+2800 and every right-to-left letter)
    (text.chars())
        .map(|c| match c {
            '"' | '\\' => format!("\\{c}"),
            c if hidden(c) => format!("\\u{{{:x}}}", u32::from(c)),
            c => c.to_string(),
        })
        .collect()
}

/// What is wrong with `name`, a file's or a directory's, if a reader cannot take it in by eye: it is
/// not UTF-8, it holds a newline or a character no antt text may hold
/// ([`antt_text::lexer::is_forbidden`]: one that is not drawn, or changes how its neighbors are),
/// or it begins or ends with a space. The name is shown with each such character written out
/// (`"Thm.antt\u{200b}"`).
pub fn unreadable_name(name: &std::ffi::OsStr) -> Option<String> {
    let shown = written_out(&name.to_string_lossy());
    let Some(text) = name.to_str() else {
        return Some(format!(
            "the name \"{shown}\" is not UTF-8 (\u{fffd} stands for what is not)"
        ));
    };
    if let Some(c) = text.chars().find(|&c| hidden(c)) {
        let what = antt_text::lexer::forbidden_what(c).unwrap_or_else(|| "a newline".into());
        return Some(format!(
            "the name \"{shown}\" cannot be read by eye ({what})"
        ));
    }
    (text.starts_with(' ') || text.ends_with(' '))
        .then(|| format!("the name \"{shown}\" begins or ends with a space"))
}

/// Says what stands at a path, as [`what_is_at`] does, or did earlier in the run.
pub(crate) type Look<'a> = dyn FnMut(&Path) -> Option<std::fs::FileType> + 'a;

/// What stands at `p`; a link there is not followed.
pub(crate) fn what_is_at(p: &Path) -> Option<std::fs::FileType> {
    p.symlink_metadata().ok().map(|it| it.file_type())
}

/// What a check goes by at a path: what stands there, of a folder only whether it is a link; and whether a link leads to a file.
type Stood = (Option<std::fs::FileType>, bool);

fn stood(path: &Path, it: Option<std::fs::FileType>) -> Stood {
    let a_link = it.is_some_and(|it| it.is_symlink());
    let counts = a_link || path.extension().is_some();
    (it.filter(|_| counts), a_link && path.is_file())
}

/// For an editor ([`Looked::noted`]): each path that was looked at for a module's file, with the module and what stood there. `None`: not the same at each look. Copies share it.
#[derive(Clone, Default)]
#[allow(clippy::type_complexity)]
pub(crate) struct Looked(Option<Arc<Mutex<BTreeMap<PathBuf, (String, Option<Stood>)>>>>);

impl Looked {
    pub(crate) fn noted() -> Looked {
        Looked(Some(Default::default()))
    }

    /// [`what_is_at`] `path`, looked at for `module`.
    pub(crate) fn at(&self, module: &str, path: &Path) -> Option<std::fs::FileType> {
        let it = what_is_at(path);
        if let Some(all) = &self.0 {
            let now = Some(stood(path, it));
            let mut all = all.lock().unwrap_or_else(PoisonError::into_inner);
            let first = (all.entry(path.into())).or_insert_with(|| (module.into(), now));
            first.1.take_if(|it| Some(*it) != now);
        }
        it
    }

    /// Whether anything stands at the place of the file of the module `name`. `None`: it has no such place.
    pub(crate) fn a_file_of(&self, name: &str, project: &Project) -> Option<bool> {
        let look = &mut |at: &Path| self.at(name, at);
        let path = project.path_by(&project.module_named(name)?, look)?;
        Some(look(&path).is_some())
    }

    /// Notes what `other` has noted.
    pub(crate) fn absorb(&self, other: &Looked) {
        if let (Some(all), Some(more)) = (&self.0, &other.0) {
            let more = (more.lock().unwrap_or_else(PoisonError::into_inner)).clone();
            let mut all = all.lock().unwrap_or_else(PoisonError::into_inner);
            for (path, (module, was)) in more {
                let first = all.entry(path).or_insert((module, was));
                first.1.take_if(|it| Some(*it) != was);
            }
        }
    }

    /// The paths at which something else stands now, each with its module.
    pub(crate) fn changed(&self) -> Vec<(PathBuf, String)> {
        let all = (self.0.iter()).map(|it| it.lock().unwrap_or_else(PoisonError::into_inner));
        let moved = |(path, (module, was)): (&PathBuf, &(String, _))| {
            (*was != Some(stood(path, what_is_at(path)))).then(|| (path.clone(), module.clone()))
        };
        all.flat_map(|all| Vec::from_iter(all.iter().filter_map(moved)))
            .collect()
    }
}

/// `p` as the file system resolves it (symlinks followed) when it exists, else [`normalize`]d —
/// the one notion of "the same root" this module compares by.
fn resolved(p: &Path) -> PathBuf {
    std::fs::canonicalize(p).unwrap_or_else(|_| normalize(p))
}

/// Whether `e` says that nothing lies at a path, and not that the system could not look.
fn nothing_is_there(e: &std::io::Error) -> bool {
    use std::io::ErrorKind::{NotADirectory, NotFound};
    matches!(e.kind(), NotFound | NotADirectory)
}

/// Whether `e` says that a folder on the way may not be searched. Either nothing beneath it opens, or it lies above the working directory, where no author of a project has put it.
fn is_closed(e: &std::io::Error) -> bool {
    e.kind() == std::io::ErrorKind::PermissionDenied
}

/// `Err` if the system cannot say where `place` is, as with a real path that is too long, unless nothing lies there or the way [`is_closed`]. It would be compared as it is written, and could pass for another.
fn has_a_real_path(place: &Path) -> Result<(), String> {
    match std::fs::canonicalize(place) {
        Err(e) if !(nothing_is_there(&e) || is_closed(&e)) => {
            Err(format!("{} has no real path: {e}", place.display()))
        }
        _ => Ok(()),
    }
}

/// The source roots of a project's libraries, in the libraries' order, and the folders asked about so far, each as the
/// file system resolved it when it was first wanted ([`Project::modules_of`]).
struct Roots {
    /// (`None`: the library's modules are no files)
    roots: Vec<Option<PathBuf>>,
    /// for each root the first library that has it
    first_at: crate::hash::Map<PathBuf, usize>,
    folders: crate::hash::Map<PathBuf, PathBuf>,
}

impl Roots {
    fn of(project: &Project) -> Roots {
        let roots: Vec<Option<PathBuf>> =
            (project.libraries.iter().map(|l| l.src().map(Self::real))).collect();
        let mut first_at = crate::hash::Map::default();
        for (k, root) in roots.iter().enumerate() {
            if let Some(root) = root {
                first_at.entry(root.clone()).or_insert(k);
            }
        }
        Roots {
            roots,
            first_at,
            folders: Default::default(),
        }
    }

    /// `p` with its symbolic links followed, or as it is if that cannot be done.
    fn real(p: &Path) -> PathBuf {
        std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
    }

    /// [`Self::real`], once for each folder. One that is no link lies under its own name in the folder above it.
    fn real_folder(&mut self, folder: &Path) -> PathBuf {
        let (mut top, mut below) = (folder, Vec::new());
        while !self.folders.contains_key(top)
            && let Some(above) = top.parent().filter(|it| !it.as_os_str().is_empty())
            && let Some(name) = top.file_name()
            && what_is_at(top).is_some_and(|it| it.is_dir())
        {
            below.push((top, name));
            top = above;
        }
        let known = self.folders.entry(top.to_path_buf());
        let mut real = known.or_insert_with(|| Self::real(top)).clone();
        for (folder, name) in below.into_iter().rev() {
            real.push(name);
            self.folders.insert(folder.to_path_buf(), real.clone());
        }
        real
    }

    /// The first library whose `src/` holds `path`, and `path` below that root ([`Project::module_of`] says how the
    /// two are resolved).
    fn holding(&mut self, path: &Path) -> Option<(usize, PathBuf)> {
        let path = match (path.parent(), path.file_name()) {
            (Some(within), Some(name)) if !within.as_os_str().is_empty() => {
                self.real_folder(within).join(name)
            }
            (_, Some(name)) => self.real_folder(Path::new(".")).join(name),
            _ => Self::real(path),
        };
        // (a root holds `path` if it is `path` or a folder above it, so those are looked up; the empty root holds every path)
        let above = path.ancestors().chain([Path::new("")]);
        let k = above
            .filter_map(|folder| self.first_at.get(folder).copied())
            .min()?;
        let root = self.roots[k].as_ref().expect("found by its root");
        Some((k, path.strip_prefix(root).ok()?.to_path_buf()))
    }
}

/// `p` made absolute and lexically normalized (`.` dropped, `..` folded), for comparing roots.
fn normalize(p: &Path) -> PathBuf {
    use std::path::Component;
    let p = absolute(p);
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}

/// The nearest `antt-project.json` in `folder` or above it. Whatever bears the name is the project file: a folder or
/// a dangling link of that name cannot be read, and is not passed over for a project file further up; nor is a place at which a look fails, unless the way [`is_closed`]. A folder that
/// the rest of the path leaves again by a `..` does not stand above it: `/work`, in `/work/../lone`.
fn project_file_above(folder: &Path) -> Option<PathBuf> {
    let stays_below = |above: &&Path| {
        let rest = folder.strip_prefix(above).expect("one of its ancestors");
        let mut depth = 0_i64;
        rest.components().all(|c| {
            depth += match c {
                Component::ParentDir => -1,
                Component::Normal(_) => 1,
                _ => 0,
            };
            depth >= 0
        })
    };
    (folder.ancestors().filter(stays_below))
        .map(|above| above.join(PROJECT_FILE))
        .find(|candidate| {
            !(candidate.symlink_metadata()).is_err_and(|e| nothing_is_there(&e) || is_closed(&e))
        })
}

/// The text of the project file at `file`. Only a regular file, or a link to one, is opened: to read a pipe of that
/// name would wait for ever.
fn text_of(file: &Path) -> std::io::Result<String> {
    match std::fs::metadata(file)?.is_file() {
        true => std::fs::read_to_string(file),
        false => Err(std::io::Error::other("it is not a regular file")),
    }
}

fn absolute(path: &Path) -> PathBuf {
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

/// The project file to read for `path`, which is absolute so that the search passes the working directory's ancestors. `false`: it was found from the working directory, and may not include `path`.
fn file_for(path: &Path) -> Option<(PathBuf, bool)> {
    let written = match path.is_dir() {
        true => path,
        false => path.parent()?,
    };
    let above = project_file_above(written)
        .or_else(|| project_file_above(&std::fs::canonicalize(written).ok()?));
    let here = || project_file_above(&std::env::current_dir().ok()?);
    (above.map(|it| (it, true))).or_else(|| Some((here()?, false)))
}

impl Project {
    /// The project file governing `path` (a source file or directory): the nearest
    /// `antt-project.json` in its directory or above. `Ok(None)` when there is none; an `Err` names a
    /// project file that exists but cannot be read. The folders above `path` are taken as it is written; if none of
    /// them has a project file, as the file system resolves its folder, so that a file reached through a link that
    /// stands in no project has the project of the folder that it really lies in.
    ///
    /// If no project file stands above `path` either way, the nearest one in the WORKING DIRECTORY or above it is taken, provided that the source root of one of its
    /// libraries holds `path` ([`Project::library_holding`]): a library's `src` may lie outside its project's folder, `"src": "../gen/l"`, and then nothing above its files says which
    /// project they belong to. One that holds `path` in no library is passed over: `path` is not its concern. One that cannot be read is an `Err`, as one above `path` is: antt
    /// cannot tell whose concern `path` is.
    pub fn locate(path: &Path) -> Result<Option<Project>, String> {
        has_a_real_path(path)?;
        let path = &absolute(path);
        let Some((file, above)) = file_for(path) else {
            return Ok(None);
        };
        let project = Project::read(&file)?;
        Ok((above || project.library_holding(path).is_some()).then_some(project))
    }

    /// `Err`: the project file that [`Project::locate`] finds for `path`, or the one above the file that `path` leads to through links, cannot be read or is refused for its own text. Mounts are not followed.
    pub(crate) fn own_file_is_read(path: &Path) -> Result<(), String> {
        has_a_real_path(path)?;
        let found = file_for(&absolute(path)).map(|(file, _)| file);
        let real = std::fs::canonicalize(path).ok();
        let above_the_real = real.and_then(|real| project_file_above(real.parent()?));
        (found.into_iter().chain(above_the_real))
            .try_for_each(|file| file::read_alone(&file, &Project::text(&file)?))
    }

    fn text(file: &Path) -> Result<String, String> {
        text_of(file).map_err(|e| format!("{}: cannot read the project file: {e}", file.display()))
    }

    /// Reads the project file at `file`, and the files of the projects that it mounts.
    pub fn read(file: &Path) -> Result<Project, String> {
        Project::parse(file, &Project::text(file)?)
    }

    /// [`Project::read`], as if `file` held `text`.
    pub fn parse(file: &Path, text: &str) -> Result<Project, String> {
        file::read(file, text)
    }

    /// What to tell whoever wrote the files, if they hold a key that antt does not read: such a key is
    /// ignored, so a mistyped `"mounts"` leaves its library with no dependencies.
    pub fn unread_note(&self) -> Option<String> {
        let unread = self.unread.iter().map(|(library, key)| {
            let key = written_out(key);
            match library {
                Some(l) => format!("the key \"{key}\" in the file of library \"{l}\""),
                None => format!("the key \"{key}\""),
            }
        });
        (!self.unread.is_empty()).then(|| {
            format!(
                "note: antt ignores {} (mistyped?). It reads only {}",
                unread.collect::<Vec<_>>().join(", "),
                file::KEYS.map(|k| format!("\"{k}\"")).join(", ")
            )
        })
    }

    /// `self`, if its libraries' source roots lie apart and their dependencies form no cycle.
    fn held_together(self) -> Result<Project, String> {
        let project = self;
        let bad = |what: String| format!("{}: {what}", project.file.display());
        // no library's source root may equal or contain another's: a file under both would be
        // two modules of one session under two names (roots resolved on disk where they exist,
        // lexically otherwise)
        let of_files: Vec<(&Library, &Path)> =
            (project.libraries.iter().filter_map(|l| Some((l, l.src()?)))).collect();
        let roots: Vec<PathBuf> = (of_files.iter().map(|(_, src)| resolved(src))).collect();
        // (sorted as paths, by component, a root comes right before what lies under it, so neighbors show whether
        // there is such a pair; the walk over all pairs only names the first in the file's order)
        let mut in_order: Vec<&PathBuf> = roots.iter().collect();
        in_order.sort_unstable();
        let nested = in_order.windows(2).any(|w| w[1].starts_with(w[0]));
        let rooted = || of_files.iter().zip(&roots);
        for (i, ((a, a_src), pa)) in rooted().enumerate().filter(|_| nested) {
            for ((b, b_src), pb) in rooted().skip(i + 1) {
                if pa.starts_with(pb) || pb.starts_with(pa) {
                    return Err(bad(format!(
                        "libraries \"{}\" ({}) and \"{}\" ({}) have the same or nested source roots — every module must lie in exactly one library",
                        a.name,
                        a_src.display(),
                        b.name,
                        b_src.display()
                    )));
                }
            }
        }
        // acyclic (a session loads dependencies before dependents; the build will check them so)
        if let Some(cycle) = project.dependency_cycle() {
            return Err(bad(format!(
                "the libraries' dependencies form a cycle: {}",
                cycle.join(" → ")
            )));
        }
        Ok(project)
    }

    /// A cycle among the libraries' declared dependencies, by name (closing on its first), if any. No project file has one
    /// ([`Project::parse`]); a value that a host builds by hand can.
    pub(crate) fn dependency_cycle(&self) -> Option<Vec<String>> {
        // 0 = unvisited, 1 = on the path, 2 = done
        let mut state = vec![0u8; self.libraries.len()];
        for root in 0..self.libraries.len() {
            if state[root] != 0 {
                continue;
            }
            state[root] = 1;
            // the path from `root`: each library, and which of its dependencies comes next
            let mut path = vec![(root, 0)];
            while let Some(&(k, next)) = path.last() {
                let Some(&d) = self.libraries[k].deps.get(next) else {
                    state[k] = 2;
                    path.pop();
                    continue;
                };
                path.last_mut().expect("just read").1 += 1;
                if state[d] == 1 {
                    let start = path.iter().position(|&(x, _)| x == d).unwrap_or(0);
                    let cycle = path[start..].iter().map(|&(i, _)| i).chain([d]);
                    return Some(cycle.map(|i| self.libraries[i].name.clone()).collect());
                }
                if state[d] == 0 {
                    state[d] = 1;
                    path.push((d, 0));
                }
            }
        }
        None
    }

    /// What is wrong with [`Project::mounts`], if anything.
    pub(crate) fn ill_mounted(&self) -> Option<String> {
        let lost = |it: &&Mount| it.by.max(it.library) >= self.libraries.len();
        if let Some(it) = self.mounts.iter().find(lost) {
            return Some(format!("the mount at `{}` names no library", it.at));
        }
        if self.mounts.is_empty() {
            return None;
        }
        let children = self.mounted_children();
        let (mut paths, mut places) = (BTreeSet::new(), BTreeSet::new());
        let mounted = BTreeSet::from_iter(self.mounts.iter().map(|it| (it.by, it.library)));
        let names = self.libraries.iter().map(|it| &*it.name);
        let named = BTreeSet::from_iter(names.zip(0..));
        let sorted = |it: &Library| BTreeSet::from_iter(it.deps.iter().copied());
        let deps = Vec::from_iter(self.libraries.iter().map(sorted));
        // (whether the texts of `by` write `name` for a library of that name: their own or a dependency, which is not mounted for them)
        let in_sight_by_its_name = |by: usize, name: &str| {
            (named.range((name, 0)..=(name, usize::MAX))).any(|&(_, library)| {
                (library == by || deps[by].contains(&library)) && !mounted.contains(&(by, library))
            })
        };
        let all = BTreeSet::from_iter(children.iter().flatten().map(String::as_str));
        let in_a_child = |it: &String| {
            it.match_indices('.')
                .any(|(dot, _)| all.contains(&it[..dot]))
        };
        self.mounts.iter().zip(&children).find_map(|(it, child)| {
            let (by, name) = (&self.libraries[it.by], &self.libraries[it.library].name);
            // (a mount below the library's own path stands among its modules, so that part of the path is held to the rule for modules' names)
            let below = child.iter().map(|child| &child[by.name.len() + 1..]);
            let mut names = std::iter::once(&*it.at).chain(below);
            let why = match names.try_for_each(check_module_name) {
                Err(why) => why,
                _ if child.is_some() && it.library == it.by => {
                    "a library is no child in its own tree".to_string()
                }
                _ if child.as_ref().is_some_and(in_a_child) => {
                    "the path lies in a library that is itself mounted as a child".to_string()
                }
                _ if crate::names::Name::atom(name).is_err() => "its name is no name".to_string(),
                _ if it.by != it.library && !deps[it.by].contains(&it.library) => {
                    "it is no dependency of that library".to_string()
                }
                _ if !paths.insert((it.by, &*it.at))
                    || (child.as_ref()).is_some_and(|child| !places.insert((it.by, child))) =>
                {
                    "something is mounted there already".to_string()
                }
                _ if in_sight_by_its_name(it.by, &it.at) => {
                    "another library stands there under its own name".to_string()
                }
                _ => return None,
            };
            Some(format!(
                "library `{name}` cannot be mounted at `{}` for library `{}`: {why}",
                it.at, by.name
            ))
        })
    }

    /// For each mount, if it lies in the tree of its own library: the whole name of the child that it is.
    pub(crate) fn mounted_children(&self) -> Vec<Option<String>> {
        let mut own = vec![Vec::new(); self.libraries.len()];
        for it in self.mounts.iter().filter(|it| it.by == it.library) {
            own[it.by].push(&it.at);
        }
        let child = |it: &Mount| {
            let name = &self.libraries[it.by].name;
            let by_name = own[it.by].is_empty().then_some(name);
            let below = (own[it.by].iter().copied().chain(by_name))
                .filter_map(|own| it.at.strip_prefix(&**own)?.strip_prefix('.'))
                .min_by_key(|below| below.len())?;
            Some(format!("{name}.{below}"))
        };
        self.mounts.iter().map(child).collect()
    }

    /// The library named `name`, by position.
    pub fn library(&self, name: &str) -> Option<usize> {
        self.libraries.iter().position(|l| l.name == name)
    }

    /// Which module the source file `path` is: the library whose `src/` contains it and its
    /// dotted name there; `None` when it lies in no library of this project. The root, and the FOLDER
    /// `path` stands in, are resolved as the file system allows (so a path given through a link to a
    /// folder is named by the real folder); `path`'s own last name is kept. A module is named by the
    /// place of its entry under the root, as an `import` finds it ([`Project::path_of`]), whether that
    /// entry is a file or a symbolic link to one.
    pub fn module_of(&self, path: &Path) -> Option<ModuleRef> {
        self.modules_of([path]).pop().flatten()
    }

    /// [`Project::module_of`] for each of `paths`, in their order. The libraries' roots are resolved once for all of them,
    /// and a folder once for all the files in it.
    pub fn modules_of<'p>(
        &self,
        paths: impl IntoIterator<Item = &'p Path>,
    ) -> Vec<Option<ModuleRef>> {
        let mut roots = Roots::of(self);
        (paths.into_iter())
            .map(|path| Self::named_below(roots.holding(path)?))
            .collect()
    }

    /// The module whose file lies at `rel` below the root of the library `library`.
    fn named_below((library, rel): (usize, PathBuf)) -> Option<ModuleRef> {
        let stem = rel.to_str()?.strip_suffix(".antt")?;
        let separators = ['/', std::path::MAIN_SEPARATOR];
        if stem.is_empty() || (stem.split(separators)).any(|s| s.is_empty() || s.contains('.')) {
            return None;
        }
        let name = stem.replace(separators, ".");
        let name = match name.strip_suffix(ROOT_FILE) {
            Some(folder) if folder.is_empty() || folder.ends_with('.') => {
                folder.trim_end_matches('.').to_string()
            }
            _ => name,
        };
        Some(ModuleRef { library, name })
    }

    /// The library whose `src/` holds `path`, whether or not its place there gives it a module name.
    pub fn library_holding(&self, path: &Path) -> Option<usize> {
        (Roots::of(self).holding(path)).map(|(library, _)| library)
    }

    /// Where module `m`'s source lives, below the library's `src/` (whether or not the file exists). `None`: the library's
    /// modules are no files ([`Source::Plugin`]).
    ///
    /// # Panics
    /// If `m.name` fails [`check_module_name`] ([`Project::resolve`] never gives such a name).
    pub fn path_of(&self, m: &ModuleRef) -> Option<PathBuf> {
        self.path_by(m, &mut what_is_at)
    }

    /// [`Project::path_of`], by what `look` says.
    pub(crate) fn path_by(&self, m: &ModuleRef, look: &mut Look<'_>) -> Option<PathBuf> {
        let src = self.libraries[m.library].src()?;
        if m.name.is_empty() {
            return Some(src.join(format!("{ROOT_FILE}.antt")));
        }
        if let Err(why) = check_module_name(&m.name) {
            panic!(
                "Project::path_of was given an invalid module name: {why}. Make ModuleRefs with Project::resolve, which checks the name."
            );
        }
        let [beside, inside] = Self::places_below(src, &m.name);
        Some(match look(&beside).is_none() && look(&inside).is_some() {
            true => inside,
            false => beside,
        })
    }

    /// The two places for the file of the module `name`: beside the folder of its children, `A/B.antt`, and in it, `A/B/Lib.antt`.
    fn places_below(src: &Path, name: &str) -> [PathBuf; 2] {
        let folder = name
            .split('.')
            .fold(src.to_path_buf(), |at, it| at.join(it));
        Self::places_at(&folder)
    }

    /// The two places for the file of the module whose children lie in `folder`.
    fn places_at(folder: &Path) -> [PathBuf; 2] {
        let inside = folder.join(format!("{ROOT_FILE}.antt"));
        [folder.with_extension("antt"), inside]
    }

    /// That both places have a file for `m`, if they do. (One behind a link to a folder is none.)
    pub(crate) fn has_two_files(&self, m: &ModuleRef, look: &mut Look<'_>) -> Option<String> {
        let src = self.libraries[m.library]
            .src()
            .filter(|_| !m.name.is_empty())?;
        let [beside, inside] = Self::places_below(src, &m.name);
        let both = look(&beside).is_some() && look(&inside).is_some();
        (both && !look(inside.parent()?).is_some_and(|it| it.is_symlink())).then(|| {
            let (beside, inside) = (beside.display(), inside.display());
            format!(
                "it has two files, {beside} and {inside}: remove one, or rename the second if it is a module of its own (none is called `{ROOT_FILE}`)"
            )
        })
    }

    /// Why module `m` cannot be read, where the reason is what stands on the way to its file or in its
    /// place: a folder between the source root and the file is a symbolic link, or what stands at its
    /// path is no file (a link that leads to none, a FIFO, a socket, a device, a folder). `None`
    /// otherwise: the file is there, or reading it will say what is wrong ("not found", "permission
    /// denied").
    ///
    /// The walk that lists a library's modules ([`crate::session::module_files`]) descends no link to
    /// a folder, so what an import read through one would be part of no library's check; through a
    /// link that leads back up it would have any number of names. Reading a FIFO would wait for ever.
    /// A link to a regular file is a file.
    pub(crate) fn no_module_file(&self, m: &ModuleRef, look: &mut Look<'_>) -> Option<String> {
        let src = self.libraries[m.library].src()?;
        let file = self.path_by(m, look)?;
        let [_, inside] = Self::places_below(src, &m.name);
        let mut folder = src.to_path_buf();
        let folders = match file == inside {
            true => &m.name,
            false => m.name.rsplit_once('.').map_or("", |(folders, _)| folders),
        };
        for seg in folders.split('.').filter(|s| !s.is_empty()) {
            folder.push(seg);
            if look(&folder).is_some_and(|it| it.is_symlink()) {
                return Some(format!(
                    "its file would be reached through {}, a symbolic link: no folder of modules is a link (a module's file stands at its real place under the source root)",
                    folder.display()
                ));
            }
        }
        if let Some(why) = self.has_two_files(m, look) {
            return Some(why);
        }
        match look(&file)? {
            it if it.is_file() || it.is_symlink() && file.is_file() => None,
            it if it.is_symlink() => Some(format!(
                "{} is a symbolic link that leads to no file",
                file.display()
            )),
            it if it.is_dir() => Some(format!("{} is a folder, not a file", file.display())),
            _ => Some(format!(
                "{} is no regular file (a FIFO, a socket or a device)",
                file.display()
            )),
        }
    }

    /// The module that the path `import` names for a module of the library `from`: a path from a library's
    /// name on (docs/packaging.md §2.2). What its first segment may name is decided by `from`'s own
    /// declaration alone — itself and its declared dependencies — so that a module resolves its
    /// imports identically in every session that loads it, whatever else the project file lists.
    /// The rest names the module in that library, so that a module can be imported by its name
    /// ([`Project::name_of`]) wherever it can be imported at all.
