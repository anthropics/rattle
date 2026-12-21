














                        "expected \"{key}\": [ {what} … ], as in [\"{as_in}\"]"
                        .map_err(|e| bad(format!("cannot read its {PROJECT_FILE}: {e}")))?;
                        return Err(string);
                    "expected \"{EDITION}\": a string, as in \"{THIS_EDITION}\""
                    "in \"{key}\", the path, with that of this file, has more than 2,048 bytes: shorten it"
                    "this library is written in edition \"{other}\", and this antt reads only edition \"{THIS_EDITION}\". Use a version of antt that reads that edition, or correct the value if it is mistyped"
                    "{file}: cannot mount {} at \"{at}\": {why}",
                    ))
                    .map_err(|e| bad(format!("cannot read its {PROJECT_FILE}: {e}")))?,
                    bad(format!(
                    folder.display()
                    if !open[depth - 1].insert(string.clone()) {
                    keys.push((depth, string));
                    let depth = open.len();
                    let file = folder.join(PROJECT_FILE);
                    let text = text_of(&file)
                    self.admit(Declared::parse(&file, &text)?)?
                    }
                "expected \"{MOUNTS}\": an object such as {{\"std\": \"../lib\"}}"
                "it is the interface of {}, which is no library: put it in that library's tree",
                "{file}: the project file nearest to the source root {} is {}, so a file there would be checked under that one; a library's sources lie where its own file is the nearest",
                "{file}: {} names its library \"{name}\" too; two libraries that are checked together need different names",
                "{} names its library \"{}\" too; two libraries that are checked together need different names",
                )
                ))),
                )));
                )));
                .and_then(|l| l.iter().map(|n| n.as_str().map(String::from)).collect())
                .ok_or_else(|| bad(format!("expected \"{key}\": a folder's path, a string")))?;
                .ok_or_else(|| {
                // (near the system's limit, what lies below the folder could not be looked at)
                // (with no `.` left inside the path)
                at += strings.byte_offset();
                continue;
                false => std::fs::canonicalize(folder)
                file: file.to_path_buf(),
                format!(
                home.display()
                if json[at..].trim_start().starts_with(':') {
                it.root
                it.root
                it.src.display(),
                let (file, at) = (it.file.display(), written_out(at));
                let mut strings = serde_json::Deserializer::from_str(&json[at..]).into_iter();
                let other = written_out(other);
                let string: String = strings.next().and_then(Result::ok).expect("valid JSON");
                None => Ok(file.with_file_name(written).components().collect()),
                None => {
                None if file.as_os_str().len() + written.len() > 2048 => Err(bad(format!(
                None if folder.is_file() => self.admit_interface(folder).map_err(bad)?,
                other.display()
                other.display(),
                r#"expected one library, as in {{"{NAME}": "app", "{MOUNTS}": {{"base": "../base"}}}}, with such a file in the folder of each library that it mounts (antt's docs/packaging.md §2.2)"#
                return Err(bad(format!(
                return Err(bad(format!(
                Some(&library) => library,
                Some(why) => Err(bad(format!("in \"{key}\", {why}"))),
                true => resolved(folder),
                }
                }
                }),
            ))
            )));
            ));
            ));
            ));
            ));
            *times += 1;
            .collect();
            .collect::<Result<_, String>>()?;
            .filter(|(depth, _)| *depth == 2)
            .filter(|(depth, key)| *depth == 1 && !KEYS.contains(&key.as_str()))
            .map(|(_, at)| Ok((at.clone(), folder(at, &v[MOUNTS][at])?)))
            .map(|(_, key)| key)
            .map_err(|why| bad(format!("\"{NAME}\" is no name for a library: {why}")))?;
            // (a path that reads `src` and is another folder would hide what is checked)
            // (by its real path alone: as it is written, it could be taken for another folder that was met)
            _ => {}
            axioms: names_under(AXIOMS, "whole names of axioms", "lib.M.f")?,
            b'"' => {
            b'{' => open.push(TextSet::default()),
            b'}' => drop(open.pop()),
            bad(format!(
            bad(format!("the key \"{key}\" stands twice in one object"))
            deps.extend((library != by && *times == 1).then_some(library));
            deps: Vec::new(),
            file: file.to_path_buf(),
            format!("{}:{line}:{col}: {}", file.display(), e.message)
            has_a_real_path(place).map_err(|why| format!("{file}: {why}"))?;
            its.push(Mount { by, library, at });
            let (line, col) = e.pos.unwrap_or((1, 1));
            let at = at.clone();
            let bad = |why: String| {
            let deps = &mut self.project.libraries[by].deps;
            let key = written_out(&key);
            let key = written_out(key);
            let library = match self.met.get(&real) {
            let mut names = Path::new(written).components();
            let real = match folder == folder_of(&it.file) {
            let times = times.entry(library).or_default();
            let written = (written.as_str())
            match names.find_map(|c| unreadable_name(c.as_os_str())) {
            mounts,
            name: name.to_string(),
            name: name.to_string(),
            native_extensions: names_under(NATIVE_EXTENSIONS, "extension names", "nat")?,
            None => Ok(Vec::new()),
            None | Some(Some(THIS_EDITION)) => {}
            reading.comes_from(&name, &file);
            return Err(bad(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            serde_json::from_str(text).map_err(|e| bad(format!("not valid JSON: {e}")))?;
            Some(list) => (list.as_array())
            Some(None) => {
            Some(Some(other)) => {
            source: super::Source::Interface {
            src: folder(SRC, v.get(SRC).unwrap_or(&Value::from(SRC)))?,
            unread,
            }
            }
            }
            }
            },
            };
            };
            };
        (check_module_segment(name).and_then(|()| check_module_name(name)))
        (self.carried).extend(carried.map(|name| (name.to_string(), file.to_path_buf())));
        (self.project.libraries).push(Library::of_files(name, &it.src, Vec::new()));
        (self.project.unread).extend(it.unread.iter().map(|key| (of.cloned(), key.clone())));
        // (a library that stands at its own name alone is a plain dependency)
        // (before the other keys: a later edition may give them another form)
        // the folder that the file names under `key`
        antt_text::lexer::check_characters(text).map_err(|e| {
        at += 1;
        axioms: std::mem::take(&mut top.axioms),
        carried: Vec::new(),
        file: file.to_path_buf(),
        files: TextMap::default(),
        for (at, folder) in &it.mounts {
        for place in [&it.file, folder_of(&it.file), &it.src] {
        if it.root.contains('.') {
        if let Some(home) = home.filter(|home| resolved(home) != resolved(&it.file)) {
        if let Some(other) = self.files.insert(it.root.clone(), file.to_path_buf()) {
        if let Some(other) = self.files.insert(name.clone(), it.file.clone()) {
        if reading.project.library(&name).is_none() {
        if v.get(MOUNTS).is_some_and(|it| !it.is_object()) {
        its.retain(|it| it.at != libraries[it.library].name || times.get(&it.library) != Some(&1));
        let (file, name) = (it.file.display(), &it.name);
        let (mut its, mut times) = (Vec::new(), Map::<usize, usize>::new());
        let after = keys.iter().skip_while(|it| **it != (1, MOUNTS.to_string()));
        let bad = |what: String| format!("{}: {what}", file.display());
        let carried = it.libraries().into_iter();
        let folder = |key: &str, written: &Value| {
        let home = project_file_above(&resolved(&it.src));
        let it = crate::interface::Interface::read(file, false)?;
        let keys = keys_in_order(text).map_err(|key| {
        let libraries = &self.project.libraries;
        let library = self.project.libraries.len();
        let library = self.project.libraries.len();
        let mounts = (after.skip(1).take_while(|(depth, _)| *depth > 1))
        let mut unread: Vec<String> = (keys.into_iter())
        let name = v.get(NAME).and_then(Value::as_str).ok_or_else(|| {
        let names_under = |key: &str, what: &str, as_in: &str| match v.get(key) {
        let of = (library > 0).then_some(name);
        let v: Value =
        libraries: Vec::new(),
        match c {
        match v.get(EDITION).map(Value::as_str) {
        met: Map::default(),
        mounts: Vec::new(),
        native_extensions: std::mem::take(&mut top.native_extensions),
        None => Ok(project),
        Ok(())
        Ok(Declared {
        Ok(library)
        Ok(library)
        project,
        reading.follow(by, &it)?;
        self.comes_from(&it.root, file);
        self.met.insert(resolved(file), library);
        self.met.insert(resolved(folder_of(&it.file)), library);
        self.project.libraries.push(Library {
        self.project.mounts.extend(its);
        self.waiting.push_back((library, it));
        Some(why) => Err(format!("{}: {why}", file.display())),
        unread.sort();
        unread: Vec::new(),
        waiting: VecDeque::new(),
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
        })
        });
        })?;
        })?;
        })?;
        };
        };
    // (what an interface carries of a library that nothing mounts: no text can name it)
    /// Each folder that was met, as the file system resolves it, with its library. (The folder, not the file: in a build's sandbox a file may be a link that leads out.)
    /// each library's file, by the library's name
    /// each path with the folder of the project that is mounted there, in the order written
    /// Follows the mounts of `it`, the file of the library `by`.
    /// Takes in the library whose interface is `file`.
    /// Takes in the project that `it` declares, and answers with its library.
    /// the files whose mounts are still to be followed
    /// the libraries of which a mounted interface holds parts, each with the interface
    AXIOMS, Library, Mount, NATIVE_EXTENSIONS, PROJECT_FILE, Project, check_module_name,
    axioms: Vec<String>,
    carried: Vec<(String, PathBuf)>,
    check_module_segment, has_a_real_path, project_file_above, resolved, text_of, unreadable_name,
    Declared::parse(file, text).map(drop)
    file: PathBuf,
    files: TextMap<String, PathBuf>,
    fn admit(&mut self, it: Declared) -> Result<usize, String> {
    fn admit_interface(&mut self, file: &Path) -> Result<usize, String> {
    fn comes_from(&mut self, name: &str, file: &Path) {
    fn follow(&mut self, by: usize, it: &Declared) -> Result<(), String> {
    fn parse(file: &Path, text: &str) -> Result<Declared, String> {
    for (name, file) in std::mem::take(&mut reading.carried) {
    let (mut keys, mut open, mut at) = (Vec::new(), Vec::<TextSet<String>>::new(), 0);
    let mut reading = Reading {
    let mut top = Declared::parse(file, text)?;
    let parent = file.parent().filter(|it| !it.as_os_str().is_empty());
    let project = Project {
    let project = reading.project.held_together()?;
    match project.ill_mounted() {
    met: Map<PathBuf, usize>,
    mounts: Vec<(String, PathBuf)>,
    name: String,
    native_extensions: Vec<String>,
    Ok(keys)
    parent.unwrap_or(Path::new("."))
    project: Project,
    reading.admit(top)?;
    src: PathBuf,
    unread: Vec<String>,
    waiting: VecDeque<(usize, Declared)>,
    while let Some((by, it)) = reading.waiting.pop_front() {
    while let Some(c) = json.as_bytes().get(at) {
    written_out,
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
    };
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// TODO: the key goes once all sources lie under `src/`.
//!
//!
//! ```
//! ```json
//! Reading a project file. It declares one project: its name, and which other projects it mounts, each by its folder.
//! The mounted projects' files are read in turn, and each project becomes a [`Library`] of the one [`Project`].
//! { "name": "seplogic", "mounts": { "collections": "../collections" } }
/// `Err`: why the file's own text is refused.
/// one object, of which a [`Value`] keeps the last alone.
/// the key that names the source root, and the root where the key is absent
/// The keys of the objects of `json`, which is valid JSON, in the order written, each with how deep its object lies. `Err`: a key that stands twice in
/// the nearest first. The axioms and native extensions are this file's alone.
/// the one edition that this antt reads, and the one that a file without the key has
/// The project of the file `file`, whose text is `text`, with all that it mounts at any remove. Its own library comes first, then the others as they are met,
/// The project while its files are read.
/// What one file says.
const EDITION: &str = "edition";
const MOUNTS: &str = "mounts";
const NAME: &str = "name";
const SRC: &str = "src";
const THIS_EDITION: &str = "1";
fn folder_of(file: &Path) -> &Path {
fn keys_in_order(json: &str) -> Result<Vec<(usize, String)>, String> {
impl Declared {
impl Reading {
mod tests;
pub(super) const KEYS: [&str; 6] = [NAME, SRC, MOUNTS, NATIVE_EXTENSIONS, AXIOMS, EDITION];
pub(super) fn read(file: &Path, text: &str) -> Result<Project, String> {
pub(super) fn read_alone(file: &Path, text: &str) -> Result<(), String> {
struct Declared {
struct Reading {
use crate::hash::{Map, TextMap, TextSet};
use serde_json::Value;
use std::collections::VecDeque;
use std::path::{Path, PathBuf};
use super::{
}
}
}
}
}
}
}
}
};
