// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! AN INTERFACE: the parts ([`crate::carried`]) of all that a module and those below it show, in one file. `src/a/b.iantt` of a library `L` stands for the module `L.a.b`, if that has no file;
//! and a project file mounts the interface of a library as it mounts a folder.
//!
//! It is a lower step's output, kept as an [`Archive`]. What it stands for is not at hand, and comes as parts. The part of a module that has a file is not looked at.
//!
//! A HOST that runs the steps itself can hand on interfaces of the modules that its plug-ins make. Every step that hands something on sets [`crate::session::Own::interface`] and [`Taken::Unlinked`], lists the
//! outputs of lower steps in `cache_below`, and keeps its [`record`] apart from its output. A check that hands nothing on gets all the records ([`Taken::LinkedBy`]), and only its verdict counts. An output that is a folder is not taken by an entry, nor by [`crate::session::check_with`].
//! Such a linked check refuses an accepted axiom that is not built in if anything that its library can reach is not at hand.

use crate::plugin::Plugins;
use crate::project::{Project, Source};
use crate::session::{Archive, Below, FileBelow, Lent};
pub use antt_formats::archive::listed;
use antt_formats::archive::{AGAIN, places, summed};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Read as _;
use std::os::unix::fs::FileExt as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// An interface as an [`Archive`]. Its sum is believed: each part has checksums of its own, to which it is held as it is read.
#[derive(Debug)]
pub struct Interface {
    /// the module that it stands for
    pub(crate) root: String,
    lies: Lies,
    /// by module: where its part lies
    parts: BTreeMap<String, std::ops::Range<usize>>,
    /// the file's last bytes: [`sum`] of the others
    sum: [u8; 32],
}

#[derive(Debug)]
enum Lies {
    InMemory(Lent),
    /// a part is read when it is asked for; with the file's length and time when it was last seen to be whole
    In(std::fs::File, Mutex<(u64, std::time::SystemTime)>),
}

fn length_and_time(file: &std::fs::File) -> std::io::Result<(u64, std::time::SystemTime)> {
    let it = file.metadata()?;
    Ok((it.len(), it.modified()?))
}

/// The file for `parts` ([`crate::session::HandedBack::parts`]).
pub fn written(root: &str, parts: &[(String, Vec<u8>)]) -> Vec<u8> {
    antt_formats::archive::written(&crate::artifact::kernel_id(), root, parts)
}

impl Interface {
    /// For a host that has the file in memory, or mapped; it must not change while a check runs. Nothing of it is copied, and a check reads of it what it needs. (A part of another build of antt is refused when it is asked for.)
    pub fn lent(all: Arc<dyn AsRef<[u8]> + Send + Sync>) -> Result<Interface, String> {
        let length = (*all).as_ref().len();
        Ok(Interface::of(Lent::new(all, 0..length).expect("it has them"))?.0)
    }

    /// With the build that wrote it.
    fn of(all: Lent) -> Result<(Interface, String), String> {
        let (by, root, parts, sum) = places(std::io::Cursor::new(&*all), all.len(), true)?;
        let lies = Lies::InMemory(all);
        let it = Interface {
            root,
            lies,
            parts,
            sum,
        };
        Ok((it, by))
    }

    /// `whole`: it is read now, and held to its sum.
    pub(crate) fn read(file: &Path, whole: bool) -> Result<Interface, String> {
        // (a pipe would never end)
        if file.metadata().is_ok_and(|it| !it.is_file()) {
            return Err("it is no file".into());
        }
        let (it, by) = match whole {
            true => {
                let all = Lent::from(std::fs::read(file).map_err(|e| e.to_string())?);
                let it = Interface::of(all.clone())?;
                summed(&all).map(|()| it)?
            }
            false => {
                let open = std::fs::File::open(file).map_err(|e| e.to_string())?;
                let then = length_and_time(&open).map_err(|e| e.to_string())?;
                let (by, root, parts, sum) = places(&open, then.0 as usize, true)?;
                let lies = Lies::In(open, then.into());
                let it = Interface {
                    root,
                    lies,
                    parts,
                    sum,
                };
                (it, by)
            }
        };
        match by == crate::artifact::kernel_id() {
            true => Ok(it),
            false => Err(format!("another build of antt wrote it: {AGAIN}")),
        }
    }

    /// Fills `to` from the byte `at` on. `Err` if the file has been written over since it was opened.
    fn read_at(&self, to: &mut [u8], at: usize) -> std::io::Result<()> {
        let (file, then) = match &self.lies {
            Lies::InMemory(all) => return (&all[at..]).read_exact(to),
            Lies::In(file, then) => (file, then),
        };
        let anew = || Err(std::io::Error::other("the interface was written anew"));
        loop {
            let (mut sum, was) = ([0; 32], *then.lock().expect("no panic"));
            file.read_exact_at(to, at as u64)?;
            file.read_exact_at(&mut sum, was.0 - 32)?;
            let now = length_and_time(file)?;
            if sum != self.sum || now == was {
                return if sum == self.sum { Ok(()) } else { anew() };
            }
            // (it may have the same bytes at another time)
            let mut then = then.lock().expect("no panic");
            if *then != now {
                let mut all = vec![0; was.0 as usize];
                file.read_exact_at(&mut all, 0)?;
                let same = all.ends_with(&self.sum) && summed(&all).is_ok();
                if !same || (now.0, length_and_time(file)?) != (was.0, now) {
                    return anew();
                }
                *then = now;
            }
        }
    }

    /// The libraries of whose modules it holds parts.
    pub fn libraries(&self) -> BTreeSet<&str> {
        (self.parts.keys().map(|it| antt_text::show::first_name(it))).collect()
    }
}

impl Archive for Interface {
    fn open(&self, file: FileBelow<'_>) -> std::io::Result<(u64, Box<dyn std::io::Read + '_>)> {
        match file {
            FileBelow::Part(module) => {
                let at = self.parts.get(module).ok_or(std::io::ErrorKind::NotFound)?;
                Ok((at.len() as u64, Box::new(Stretch(self, at.clone()))))
            }
            FileBelow::Sum => Ok((32, Box::new(&self.sum[..]))),
            _ => Err(std::io::ErrorKind::NotFound.into()),
        }
    }
    fn open_from(
        &self,
        file: FileBelow<'_>,
        from: u64,
    ) -> std::io::Result<Box<dyn std::io::Read + '_>> {
        let at = match file {
            FileBelow::Part(module) => self.parts.get(module),
            _ => None,
        };
        let at = at.ok_or(std::io::ErrorKind::NotFound)?;
        let from = (at.start.saturating_add(from as usize)).min(at.end);
        Ok(Box::new(Stretch(self, from..at.end)))
    }
    fn begins_anywhere(&self) -> bool {
        true
    }
    fn lend(&self, module: &str) -> Option<Lent> {
        let at = self.parts.get(module)?;
        if let Lies::InMemory(all) = &self.lies {
            return Some(all.stretch(at.clone()));
        }
        // (a larger one is read as it is needed)
        (at.len() < 1 << 16).then_some(())?;
        let mut bytes = vec![0; at.len()];
        self.read_at(&mut bytes, at.start).ok()?;
        Some(bytes.into())
    }
    fn parts(&self) -> Vec<String> {
        self.parts.keys().cloned().collect()
    }
    fn has_rests(&self) -> bool {
        false
    }
}

/// Some of its bytes, read by their places: several threads share the file.
struct Stretch<'i>(&'i Interface, std::ops::Range<usize>);

impl std::io::Read for Stretch<'_> {
    fn read(&mut self, to: &mut [u8]) -> std::io::Result<usize> {
        let most = to.len().min(self.1.len());
        self.0.read_at(&mut to[..most], self.1.start)?;
        self.1.start += most;
        Ok(most)
    }
}

/// The files `X.iantt` in and below `src`, the source root of `library`; each with the module that its place names.
fn standing_in(src: &Path, library: &str) -> Vec<(String, PathBuf)> {
    let (mut folders, mut found) = (vec![(library.to_string(), src.to_path_buf())], Vec::new());
    while let Some((module, folder)) = folders.pop() {
        for it in std::fs::read_dir(folder).into_iter().flatten().flatten() {
            let name = it.file_name();
            let Some(name) = name.to_str() else { continue };
            let child = name.strip_suffix(".iantt");
            let plain = child.unwrap_or(name);
            if plain.contains('.') || crate::project::check_module_name(plain).is_err() {
                continue;
            }
            let below = (format!("{module}.{plain}"), it.path());
            match child {
                Some(_) => found.push(below),
                None if it.file_type().is_ok_and(|it| it.is_dir()) => folders.push(below),
                None => {}
            }
        }
    }
    found
}

/// The interfaces that `project` mounts, and those that stand in its libraries' trees if `how` looks for them, with the modules that are then not at hand. `None`: it has none.
/// `writes`: the roots of which the check writes an interface. `is_named`: whether the `mod` lines that can be read lead to a module.
pub(crate) fn of(
    (project, looked): (&Project, &crate::project::Looked),
    (how, writes): (&Taken, &[&String]),
    is_named: &mut dyn FnMut(&str) -> bool,
) -> Result<Option<Plugins>, String> {
    let has_a_file = |name: &str| looked.a_file_of(name, project) == Some(true);
    let (mut files, mut absent) = (BTreeMap::new(), BTreeSet::new());
    for library in &project.libraries {
        if let Source::Interface { file } = &library.source {
            files.insert(file.clone(), None);
            absent.insert(library.name.clone());
        }
        let src = library
            .src()
            .filter(|_| !matches!(how, Taken::No | Taken::Mounted));
        for (module, file) in src.map_or(Vec::new(), |src| standing_in(src, &library.name)) {
            // (Once a folder's interface replaces its texts, the checks above read this file. The file of another module may be mounted.)
            let below =
                |root: &&String| root.contains('.') && module.starts_with(&format!("{root}."));
            let its_own = || Interface::read(&file, false).map_or(true, |it| it.root == module);
            if !has_a_file(&module) && is_named(&module) {
                files.insert(file, Some(module));
            } else if writes.iter().any(below) && its_own() {
                let file = file.display();
                return Err(format!(
                    "{file} is left over: its module has a text, or no `mod` line leads to it. Delete it"
                ));
            }
        }
    }
    if files.is_empty() {
        return Ok(None);
    }
    let mut below = Vec::new();
    for (file, module) in files {
        let bad = |why| format!("{}: {why}", file.display());
        // (an editor outlives the file, and a link goes by the sums)
        let whole = matches!(how, Taken::Mounted) || how.is_linked();
        let it = Interface::read(&file, whole).map_err(bad)?;
        if module.is_some_and(|module| module != it.root) {
            let root = &it.root;
            return Err(bad(format!(
                "it is the interface of {root}: put it where that module's file would be"
            )));
        }
        // (of each part in a library of files, the highest module on the way down to it that has no file)
        for name in it.parts.keys() {
            let first = antt_text::show::first_name(name);
            let Some(library) = project.library(first) else {
                return Err(bad(format!(
                    "it shows something of library `{first}`: mount that library or its interface"
                )));
            };
            if project.libraries[library].src().is_some() {
                let above = name.match_indices('.').map(|(dot, _)| &name[..dot]);
                let mut down = above.chain([&**name]).skip(1);
                absent.extend(down.find(|it| !has_a_file(it)).map(str::to_string));
            }
        }
        below.push(Below {
            dir: file,
            modules: Default::default(),
            under: Vec::new(),
            archive: Some(Arc::new(it)),
        });
    }
