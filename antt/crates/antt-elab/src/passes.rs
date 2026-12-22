



































                        it.read(&names, stack, &mut |_| {});
                        it.take_the_lines();
                    "{module} {item:?}"
                    Box::new(move |it, stack| {
                    files,
                    tables.rows_for((&module, item), "z", &Within::default()),
                    walked,
                    }),
                (from, near) = (middle + 1, line.starts_with(library));
                );
                );
                .collect(),
                .filter(|&k| it.libraries[k].src().is_some())
                _ = give.send(files);
                all.extend((!all.contains(&row)).then_some(row));
                assert_eq!(
                files = worker.does(
                items.map(|item| row(it.clone(), item, holder))
                let file = std::fs::File::open(file)?;
                let file = std::io::BufReader::with_capacity(AT_ONCE as usize, file);
                let items = [None, Some("x".to_string()), Some("xy".to_string())];
                let its = |it: &&Row| it.module == module && it.item.as_deref() == item;
                let mut walked: Vec<Row> = all.iter().filter(its).cloned().collect();
                libraries: files.onward(first.collect(), |k| &all[k].deps),
                library.deps.iter().for_each(|&dep| by[dep].push(k));
                read_for: Default::default(),
                rows_in(file, at.clone(), key, known)
                rows_in(std::io::Cursor::new(all), 0..all.len() as u64, key, known)
                todo.extend(next(k).iter().filter(|it| !met[**it]));
                Vec::from_iter(new.iter().map(|&&k| self.project.libraries[k].name.clone()));
                walked.dedup();
                work(&mut files, stack);
                || (files.of_files.iter()).any(|&k| files.reach(its)[k] && other(k))
            ""
            &row.spelling
            *made += 1;
            .collect()
            .flat_map(modules);
            .into_iter()
            // (Dependencies as a rule stand after the libraries that declare them. Read first, their headers are not read twice.)
            _ => to = middle,
            all
            asks,
            below.chain([library.to_string()])
            by
            declared_by: OnceLock::new(),
            files = worker.does(Box::new(move |it, stack| it.follow(&names, stack)), files);
            files.project.libraries[its].src().is_some() && other(its)
            files.texts = texts.into();
            files: project.map(files),
            for (k, library) in self.project.libraries.iter().enumerate() {
            for (mut files, work) in asked {
            for item in [None, Some("x"), Some("y")] {
            for row in self.named.iter().zip(known).flat_map(rows) {
            gives,
            gives_its_levels: false,
            gives_its_levels: marks.contains('l'),
            holder: holder.to_string(),
            holder: holder.to_string(),
            hosts: (plugins.iter().map(|plugin| plugin.root().to_string())).collect(),
            if !new.is_empty() {
            if !std::mem::replace(&mut met[k], true) {
            item,
            item: some(item),
            known.behind.insert(middle, behind(middle)?.1);
            let (worker, none) = (Worker::new()?, vec![false; within.len()]);
            let all = &files.project.libraries;
            let below = (0..400).map(move |k| format!("{library}.M{k}"));
            let ended = self.thread.take().expect("it ends once").join();
            let files = passed_on_beside(&self.hosts, &self.project, texts);
            let first = (0..all.len()).filter(|&k| first(&all[k].name));
            let first = |it: &str| it != first_name(from) && (!self.named.is_empty() || first(it));
            let library = self.project.library(first_name(holder));
            let modules = libraries.into_iter().flat_map(modules);
            let mut all = Vec::new();
            let mut by = vec![Vec::new(); self.project.libraries.len()];
            let mut texts = self.texts.lock().unwrap_or_else(PoisonError::into_inner);
            let names =
            let names = names.clone();
            let new = (self.of_files.iter().rev()).filter(|&&k| within[k] && reach[k] && !read[k]);
            let new = Vec::from_iter(new);
            let reach = self.reach(its);
            let stack = StackBudget::at_thread_entry(STACK);
            let texts = std::mem::take(&mut *texts);
            library.is_some_and(|k| within[k])
            line if !line.is_empty() && **line < *key => {
            line.trim_end_matches('\n').split('\t').collect::<Vec<_>>()[..]
            module,
            module: module.to_string(),
            named: named.to_vec(),
            new.into_iter().for_each(|&k| read[k] = true);
            of_files: (0..it.libraries.len())
            private_to: None,
            private_to: some(private_to),
            project: Indexed::new(it.clone()),
            reach: it.libraries.iter().map(|_| OnceLock::new()).collect(),
            read: Default::default(),
            read_for.clear();
            read_for.push(its);
            return false;
            return Ok(Vec::new());
            return Vec::new();
            return Vec::new();
            return Vec::new();
            seen: Default::default(),
            Some((none.into(), files, worker))
            spelling: item.clone().unwrap_or("m".into()),
            spelling: some(spelling).unwrap_or(item.to_string()),
            std::panic::resume_unwind(ended.expect_err("only a panic ends it here"))
            table(modules.flat_map(|it| {
            table.rows(Some(&key), known).unwrap_or_default()
            Table::Bytes(all) => {
            Table::Bytes(other.into()),
            Table::InAFile(file, at) => {
            Table::InAFile(file.clone(), 6..6 + one.len() as u64),
            text.read_line(&mut line)?;
            text.read_line(&mut line)?;
            text.read_line(&mut line)?;
            texts: Default::default(),
            thread,
            unfoldable: false,
            unfoldable: marks.contains('u'),
            Within {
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
            }))
        && let [module, item, holder, private_to, marks, spelling] =
        &self,
        (files.project.library(first_name(whole))).is_some_and(|its| {
        (module, item): (&str, Option<&str>),
        (self.rows(Some(""), &mut Known::default())).unwrap_or_default()
        *held = Some((read, files, worker));
        // (taken out meanwhile, so that a panic leaves nothing half read)
        ];
        _ = self.asks.send((files, work));
        _ = self.rows(None, &mut known);
        _ = self.thread.take().map(std::thread::JoinHandle::join);
        begins += line.len() as u64;
        begins += line.len() as u64;
        const STACK: usize = 64 << 20;
        for module in asked.chain(["a.M", "c.M4000"].map(String::from)) {
        format!("{}\t{unfoldable}{levels}\t{spelling}\n", fields.join("\t"))
        from: &str,
        if !files.knows(&names) {
        if !known.behind.contains_key(&middle) {
        if !read_for.iter().any(|&it| self.reach(it)[its]) {
        if begins < at.end {
        if begins < at.end {
        if begins < at.end {
        if key.is_some_and(|key| known.lacks.contains(library_in(key))) {
        if let Some(files) = &mut self.files {
        if self.named.is_empty() {
        if std::mem::replace(by, *made) != *made {
        known.first = Some(first);
        known.first.unwrap_or_default()
        known.lacks.insert(library.to_string());
        known.resize_with(self.named.len(), Known::default);
        let ((asks, asked), (give, gives)) = (mpsc::channel::<(OfFiles, Work)>(), mpsc::channel());
        let ((made, held), (by, read_for)) = (&mut *held, &mut *read_for);
        let (begins, mut line) = (from + text.skip_until(b'\n')? as u64, String::new());
        let (item, private_to) = (row.item.unwrap_or_default(), row.private_to);
        let (known, found) = &mut *seen;
        let (mut met, mut todo) = (vec![false; self.project.libraries.len()], first);
        let (one, other) = (of(["a", "a-b"], "f.A"), of(["a-b", "c"], "f.A"));
        let _ = std::fs::remove_file(file);
        let all: Vec<Row> = named.iter().flat_map(Table::all).collect();
        let asked = ["a", "a-b", "b", "c", "d", "0"]
        let counts = |holder: &str| {
        let declared_by = self.declared_by.get_or_init(|| {
        let fields = [row.module, item, row.holder, private_to.unwrap_or_default()];
        let file = std::env::temp_dir().join(format!("antt-passes-{}", std::process::id()));
        let files = |(it, plugins): (&Project, Plugins)| Files {
        let its = |row: &&Row| row.module == module && row.item.as_deref() == item;
        let key = format!("{module}\t{}\t", item.unwrap_or_default());
        let levels = if row.gives_its_levels { "l" } else { "" };
        let made = (self.files.iter()).flat_map(|files| files.rows_for(module, item, within));
        let made: Vec<Row> = made.collect();
        let middle = from + (to - from) / 2;
        let modules = |library: &'static str| {
        let mut first = String::new();
        let mut held = self.read.lock().unwrap_or_else(PoisonError::into_inner);
        let mut known = Known::default();
        let mut read_for = (within.read_for.lock()).unwrap_or_else(PoisonError::into_inner);
        let mut seen = self.seen.lock().unwrap_or_else(PoisonError::into_inner);
        let named = [
        let named = found.entry(key.clone()).or_insert_with(|| {
        let names = files.may_denote((module, item), counts);
        let of = |libraries: [&'static str; 2], holder: &'static str| {
        let other = |k: usize| files.project.libraries[k].name != first_name(from);
        let reader = held.take().or_else(|| {
        let row = |module: String, item: Option<String>, holder: &str| Row {
        let rows = files.rows(&names).filter(its).cloned().collect();
        let rows = rows.filter(|row| row.gives_its_levels && row.spelling == item);
        let rows = self.named_rows(module, item).into_iter().chain(made);
        let rows = self.named_rows(module, Some(item)).into_iter();
        let rows = |(table, known): (&Table, &mut Known)| {
        let some = |field: &str| (!field.is_empty()).then(|| field.to_string());
        let Some((mut read, mut files, mut worker)) = reader else {
        let Some(files) = &self.files else {
        let Some(its) = self.project.library(first_name(module)) else {
        let spelling = if row.spelling == item {
        let tables = Tables::new(&named, None);
        let thread = Some(thread.spawn(works).ok()?);
        let thread = std::thread::Builder::new().stack_size(STACK);
        let unfoldable = if row.unfoldable { "u" } else { "" };
        let within = &within.libraries;
        let works = move || {
        line.clear();
        line.clear();
        match &known.behind[&middle] {
        match self {
        met.into()
        named.clone()
        near = line.starts_with(library);
        Ok((begins, line))
        return Ok(Vec::new());
        rows
        rows.filter(|row| first_name(&row.holder) != first_name(from))
        rows.map(|row| row.holder).collect()
        rows.push(Row {
        self
        self.asks = mpsc::channel().0;
        self.files.as_ref().map_or_else(Default::default, |files| {
        self.gives.recv().unwrap_or_else(|_| {
        self.reach[it].get_or_init(|| self.onward(vec![it], |k| &declared_by[k]))
        Some(Worker {
        std::fs::write(&file, [b"before", &one[..], b"a\t\tafter"].concat()).expect("written");
        Tables {
        text.by_ref().take(64).read_line(&mut first)?;
        text.seek(SeekFrom::Start(at.start))?;
        text.seek(SeekFrom::Start(from))?;
        while let Some(k) = todo.pop() {
        within: &Within,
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
        } else {
        })
        })
        })
        })
        });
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
        };
        };
        };
    #[test]
    ) -> Vec<Row> {
    // the first line that begins behind the byte `from`, and where it begins
    // whether the last line before the key's place begins as the key does
    /// `holder` takes the levels of the `module` line of the item's module, and the row gives the item just those, and no terms: under `use (holder {ℓ}).{x}`, `x` is the item at `ℓ`. The host
    /// A panic of the thread is raised again here.
    /// A search finds the rows that a walk over the whole table finds, whatever was searched before it, in a file and in memory.
    /// All its rows.
    /// answers for it; antt sets it on no row of its own. It counts only where `module` declares the item
    /// beginnings ([`library_in`]) that no line has
    /// by library, once asked: [`Files::reach`]
    /// by library: those that declare it
    /// by place: the first line that begins behind it
    /// For the module `from`, whose paths can begin in a library if `first` holds of its name. Those libraries count, and all that they reach, since a row of a file leads into no other. Its own
    /// how many readers have been made, and the last
    /// Its first line, by which a table is told from another.
    /// Libraries for which nothing is left to read: each of `libraries` that reaches one has been read. With the number of the reader that did so ([`Files::read`]).
    /// library is no beginning. If a host named a table, every other library is one: a host need not list what a library depends on.
    /// of each of those what has been read; and the rows that they have
    /// The holders of the rows in a host's tables that have [`Row::gives_its_levels`] for the item under its own name.
    /// the item's name there; `None`: the row denotes the module
    /// The libraries `first`, and all to which `next` leads from them.
    /// the libraries of files
    /// the lowest module above `holder` whose `mod` line on the way down to it is not `pub`
    /// the module that has the row
    /// the module that it denotes; or that declares the item, or has a row for it in another table
    /// the roots of the run's plug-ins
    /// the row passes on the right to unfold the item
    /// the row's name
    /// The rows for the module, or for its item, in the tables that the host named.
    /// The rows that denote `module`, or its item `item`, in the libraries of files among `within`.
    /// The rows that denote the module `module`, or its item `item`, in other libraries than that of `from`. Of libraries of files, only those `within` count.
    /// The rows whose lines begin with `key`.
    /// the texts that the check has read, for the first reader
    /// these bytes of the file
    /// Whether how `from` writes the item `whole` may go by the headers of files that it does not reach: a library of files other than its own reaches the item's.
    /// Which libraries reach the library `it` through what they declare. It counts itself.
    /// With the texts that the check has read ([`Kept::lent`]).
    asks: mpsc::Sender<(OfFiles, Work)>,
    at: std::ops::Range<u64>,
    behind: crate::hash::Map<u64, String>,
    Bytes(std::sync::Arc<[u8]>),
    declared_by: OnceLock<Vec<Vec<usize>>>,
    files: Option<Files>,
    first: Option<String>,
    fn a_search_finds_what_a_walk_finds() {
    fn does(&mut self, work: Work, files: OfFiles) -> OfFiles {
    fn drop(&mut self) {
    fn named_rows(&self, module: &str, item: Option<&str>) -> Vec<Row> {
    fn new() -> Option<Worker> {
    fn onward<'s>(&self, first: Vec<usize>, next: impl Fn(usize) -> &'s [usize]) -> ByLibrary {
    fn reach(&self, it: usize) -> &ByLibrary {
    fn rows(&self, key: Option<&str>, known: &mut Known) -> std::io::Result<Vec<Row>> {
    fn rows_for(&self, module: &str, item: Option<&str>, within: &Within) -> Vec<Row> {
    format!("{FIRST}{:016x}\n{lines}", sum.finish()).into_bytes()
    gives: mpsc::Receiver<OfFiles>,
    hosts: Vec<String>,
    if !near && !line.starts_with(library) {
    if known.first.is_none() {
    InAFile(std::path::PathBuf, std::ops::Range<u64>),
    key.split_inclusive(['.', '\t']).next().unwrap_or(key)
    key: Option<&str>,
    known: &mut Known,
    lacks: crate::hash::TextSet<String>,
    let ((mut begins, mut line), mut rows) = (behind(from)?, Vec::new());
    let (library, mut near) = (library_in(key), false);
    let (mut from, mut to) = (at.start, at.end);
    let line = |row: Row| {
    let lines: std::collections::BTreeSet<String> = rows.into_iter().map(line).collect();
    let lines: String = lines.into_iter().collect();
    let mut behind = |from: u64| -> std::io::Result<(u64, String)> {
    let mut sum = crate::checksum::Xxh64::new();
    let ours = (known.first.as_ref()).is_some_and(|first| first.starts_with(FIRST));
    let Some(key) = key.filter(|_| ours) else {
    libraries: ByLibrary,
    mut text: impl BufRead + Seek,
    named: Vec<Table>,
    of_files: Vec<usize>,
    Ok(rows)
    project: Indexed,
    pub fn all(&self) -> Vec<Row> {
    pub gives_its_levels: bool,
    pub holder: String,
    pub item: Option<String>,
    pub module: String,
    pub private_to: Option<String>,
    pub spelling: String,
    pub unfoldable: bool,
    pub(crate) fn files_may_tell(&self, whole: &str, from: &str) -> bool {
    pub(crate) fn give_its_levels(&self, module: &str, item: &str) -> Vec<String> {
    pub(crate) fn mark(&self) -> String {
    pub(crate) fn new(named: &[Table], project: Option<(&Project, Plugins)>) -> Tables {
    pub(crate) fn over(mut self, texts: Kept) -> Tables {
    pub(crate) fn reached_from(&self, from: &str, first: impl Fn(&str) -> bool) -> Within {
    pub(crate) fn rows_for(
    reach: Vec<OnceLock<ByLibrary>>,
    read: Mutex<(u32, Option<Reader>)>,
    read_for: Mutex<(u32, Vec<usize>)>,
    seen: Mutex<(Vec<Known>, RowsByKey)>,
    sum.update(lines.as_bytes());
    texts: Mutex<Kept>,
    thread: Option<std::thread::JoinHandle<()>>,
    use super::*;
    while !line.is_empty() && *line < *key {
    while line.starts_with(key)
    while to.saturating_sub(from) > AT_ONCE / 2 {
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
    };
    };
    };
#[cfg(test)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
) -> std::io::Result<Vec<Row>> {
// (Closing `asks` ends the thread's loop. It is joined and not detached, as `crate::session::Helpers` are.)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! A table is text: a line with [`FIRST`] and a checksum of the rest, then a line for each row, its six fields with a tab between two, sorted. (The fifth has `u` for [`Row::unfoldable`] and `l` for [`Row::gives_its_levels`]; the row's name is left out where it is the item's.) It is searched where it lies. The build of antt that reads a table is to be the one that wrote it.
//! An item that a text cannot write by its own path is written through a module that passes it on. Where no module that the text reaches does, antt looks in these tables. A host
//! has one written when it builds a library, and names it to the checks of what depends on that library ([`crate::session::CheckOptions::passes`]). For libraries of files antt finds the rows that it
//! Tables of what a library's modules pass on, for what antt prints.
//! wants from the headers. No verdict goes by a table.
/// `key` up to its first dot or tab, with that: the lines that begin so stand together.
/// A `pub` row of a module's table that denotes another module, or an item of one. Its name is to mean no other item in the module that has the row.
/// A project, for what its libraries of files pass on.
/// A thread that reads, so that what is found does not go by the stack that the asker has left. It ends when this is dropped.
/// Each row once. (A table that could not be read gave none, and is not asked again for that key.)
/// How many bytes of a table are read in one piece. A search halves the table down to about half of that, and then reads on.
/// Modules go by their whole names, from a library's name on.
/// Says something of each library of the project, by its place there.
/// The libraries through which a way may lead for one asker ([`Tables::reached_from`]).
/// The table of `rows`. The same rows give the same bytes, in whatever order they come.
/// The tables of a check.
/// What earlier searches have read of a table: all searches halve it at the same places.
/// Where the bytes of a [`table`] lie. One that cannot be read, or is of another form, has no rows.
/// Which libraries it has read, what they say, and its thread.
const AT_ONCE: u64 = 8192;
const FIRST: &str = "antt passes 2 ";
fn library_in(key: &str) -> &str {
fn rows_in(
impl Drop for Worker {
impl Files {
impl Table {
impl Tables {
impl Worker {
mod tests {
pub enum Table {
pub fn table(rows: impl IntoIterator<Item = Row>) -> Vec<u8> {
pub struct Row {
pub(crate) struct Tables {
pub(crate) struct Within {
struct Files {
struct Known {
struct Worker {
type ByLibrary = Box<[bool]>;
type Reader = (ByLibrary, OfFiles, Worker);
type RowsByKey = crate::hash::TextMap<String, Vec<Row>>;
type Work = Box<dyn FnOnce(&mut OfFiles, StackBudget) + Send>;
use antt_terms::StackBudget;
use antt_text::show::first_name;
use crate::plugin::Plugins;
use crate::project::{Indexed, Project};
use crate::session::tree::afar::OfFiles;
use crate::session::{Kept, passed_on_beside};
use std::io::{BufRead, Read, Seek, SeekFrom};
use std::sync::{Mutex, OnceLock, PoisonError, mpsc};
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
