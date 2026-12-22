































                        "{root} and {} did not read the same text or mounts for {module}. Run the older step again, and each step that read its file, or delete their files and records",
                        by.unwrap_or("this check")
                    "it shows something of library `{first}`: mount that library or its interface"
                    "the record of {root} does not list the texts that it read. Run that step again with `antt interface`"
                    "{file} is left over: its module has a text, or no `mod` line leads to it. Delete it"
                    "{root} read a text of {module} that nothing here can confirm. Mount the folder of that module, or add the record of the step that checks it"
                    )
                    format!(
                    if now != hash && (by.is_some() || below.contains(root)) =>
                    lies,
                    parts,
                    return anew();
                    root,
                    sum,
                "it is the interface of {root}: put it where that module's file would be"
                "{first} lies below itself, or over a step that does"
                "{root} and {other} did not read the same mount or `mod` line for {child}. Run the older step and those that read its file again, or delete their files and records"
                "{} is an interface: give `--interfaces` to take it on trust, or `--recheck-links` with the folder of all steps' records",
                (it, by)
                )));
                ));
                ),
                );
                *then = now;
                .map_err(|_| format!("{at}: it is no record of a step that was accepted"))?;
                // (any step's record can show that the owner's record is old)
                _ => continue,
                _ => continue,
                absent.extend(down.find(|it| !has_a_file(it)).map(str::to_string));
                continue;
                file.display()
                file.read_exact_at(&mut all, 0)?;
                files.insert(file, Some(module));
                if !same || (now.0, length_and_time(file)?) != (was.0, now) {
                let (by, root, parts, sum) = places(&open, then.0 as usize, true)?;
                let above = name.match_indices('.').map(|(dot, _)| &name[..dot]);
                let all = Lent::from(std::fs::read(file).map_err(|e| e.to_string())?);
                let at = it.map_err(|e| bad(folder, e))?.path();
                let at = self.parts.get(module).ok_or(std::io::ErrorKind::NotFound)?;
                let bytes = std::fs::read(&at).map_err(|e| bad(&at, e))?;
                let file = file.display();
                let it = Interface {
                let it = Interface::of(all.clone())?;
                let lies = Lies::In(open, then.into());
                let mut all = vec![0; was.0 as usize];
                let mut down = above.chain([&**name]).skip(1);
                let open = std::fs::File::open(file).map_err(|e| e.to_string())?;
                let same = all.ends_with(&self.sum) && summed(&all).is_ok();
                let then = length_and_time(&open).map_err(|e| e.to_string())?;
                let why = format!(
                None => {}
                None if it.file_type().is_ok_and(|it| it.is_dir()) => folders.push(below),
                None if its.get(child) != Some(line) => other,
                Ok((at.display().to_string(), bytes))
                Ok((at.len() as u64, Box::new(Stretch(self, at.clone()))))
                return Err(bad(format!(
                return Err(format!(
                return if sum == self.sum { Ok(()) } else { anew() };
                return no(axiom, why);
                Some((_, None)) => format!(
                Some((_, Some((by, now))))
                Some(_) => found.push(below),
                Some(true) => "this check",
                summed(&all).map(|()| it)?
                todo.extend(steps[root].iter().flat_map(|sum| &by[sum]));
                {
                |root: &&String| root.contains('.') && module.starts_with(&format!("{root}."));
                }
                }
                };
            "{} states no sum of 32 bytes or more, by which a step's record could name it: run that step again, or have its archive give one",
            && sums(below.steps().map(|it| it.0)).is_ok_and(|now| now == self.files)
            )));
            ));
            ));
            ));
            .filter(|_| !matches!(how, Taken::No | Taken::Mounted));
            .filter(|it| !waits(it.1))
            .iter()
            .map(|it| it.0.clone());
            .src()
            // (it may have the same bytes at another time)
            // (Once a folder's interface replaces its texts, the checks above read this file. The file of another module may be mounted.)
            _ => Err(std::io::ErrorKind::NotFound.into()),
            _ => None,
            absent.insert(library.name.clone());
            archive: Some(Arc::new(it)),
            beneath.extend(its.keys().map(|module| (module, axiom)));
            dir: file,
            false => Err(format!("another build of antt wrote it: {AGAIN}")),
            false => {
            file.read_exact_at(&mut sum, was.0 - 32)?;
            file.read_exact_at(to, at as u64)?;
            FileBelow::Part(module) => self.parts.get(module),
            FileBelow::Part(module) => {
            FileBelow::Sum => Ok((32, Box::new(&self.sum[..]))),
            files.insert(file.clone(), None);
            if !has_a_file(&module) && is_named(&module) {
            if *then != now {
            if all.insert(root) {
            if plain.contains('.') || crate::project::check_module_name(plain).is_err() {
            if project.libraries[library].src().is_some() {
            if sum != self.sum || now == was {
            it.dir.display()
            let (mut sum, was) = ([0; 32], *then.lock().expect("no panic"));
            let (other, its) = &trees[*owner.unwrap_or(met.entry(child).or_insert(at))];
            let all = &mut all.iter().enumerate().map(named);
            let all = std::fs::read_dir(folder).map_err(|e| bad(folder, e))?;
            let among = format!("in {}", folder.display());
            let bad = |at: &Path, why: std::io::Error| format!("{}: {why}", at.display());
            let below =
            let below = (format!("{module}.{plain}"), it.path());
            let child = name.strip_suffix(".iantt");
            let first = antt_text::show::first_name(name);
            let its_own = || Interface::read(&file, false).map_or(true, |it| it.root == module);
            let mut then = then.lock().expect("no panic");
            let name = it.file_name();
            let named = |(n, it): (usize, &Vec<u8>)| Ok((format!("record {n}"), it.clone()));
            let now = length_and_time(file)?;
            let other = match differs(child, line, is_read) {
            let owner = &trees[*modules.get(module)?].0;
            let owner = child.rsplit_once('.').and_then(|it| modules.get(it.0));
            let plain = child.unwrap_or(name);
            let read = |it: std::io::Result<std::fs::DirEntry>| {
            let root = &it.root;
            let Some(its) = &texts[root] else {
            let Some(library) = project.library(first) else {
            let Some(name) = name.to_str() else { continue };
            let why = match beneath.get(module) {
            lies,
            Lies::In(file, then) => (file, then),
            Lies::InMemory(all) => return (&all[at..]).read_exact(to),
            linked(("that were given", all), &files, differs)?
            linked((&among, &mut all.map(read)), &files, differs)?
            match child {
            modules: Default::default(),
            parts,
            return Err("it is no file".into());
            return Err(bad(format!(
            return Err(format!(
            return mixed(format!(
            return mixed(format!(
            return mixed(format!("there are two records for {root}"));
            return mixed(format!("two steps checked {module}"));
            return no(beneath[module].0, why);
            return Some(all.stretch(at.clone()));
            root,
            serde_json::from_value(fields.into())
            Some((Some(&**owner), texts[owner].as_ref()?.get(module)?.clone()))
            sum,
            true => Ok(it),
            true => {
            under: Vec::new(),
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
            } else if writes.iter().any(below) && its_own() {
            };
            };
            };
            };
            };
        &self,
        (at.len() < 1 << 16).then_some(())?;
        (file.read_exact_at(&mut it, length.saturating_sub(32))).map(|()| it)
        (self.parts.keys().map(|it| antt_text::show::first_name(it))).collect()
        (Taken::Linked(folder), _) => {
        (Taken::LinkedBy(all), _) => {
        (Taken::No, Some((file, _))) => {
        )),
        ..Met::default()
        // (a larger one is read as it is needed)
        // (a pipe would never end)
        // (an editor outlives the file, and a link goes by the sums)
        // (of each part in a library of files, the highest module on the way down to it that has no file)
        // (where several steps wrote the same, one of them is enough)
        _ => Err(format!(
        _ => {}
        all
        below.folders_have_stayed(false)
        below.push(Below {
        BTreeMap::<_, Names>::new(),
        BTreeMap::<String, Names>::new(),
        by.entry(wrote).or_default().insert(root);
        false
        file: FileBelow<'_>,
        files,
        for (child, line) in lines.iter().filter(|_| below.contains(root)) {
        for (module, file) in src.map_or(Vec::new(), |src| standing_in(src, &library.name)) {
        for (module, hash) in its.iter().flatten() {
        for it in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        for name in it.parts.keys() {
        for root in with_those_below(had.collect()) {
        from: u64,
        if file.metadata().is_ok_and(|it| !it.is_file()) {
        if let Lies::InMemory(all) = &self.lies {
        if let Some(module) = checked.iter().find(|it| modules.contains_key(*it)) {
        if let Source::Interface { file } = &library.source {
        if lowest.is_empty() {
        if module.is_some_and(|module| module != it.root) {
        if steps.insert(root.clone(), its).is_some() {
        it["texts"] = serde_json::json!(texts);
        let (at, bytes) = it?;
        let (by, root, parts, sum) = places(std::io::Cursor::new(&*all), all.len(), true)?;
        let (file, then) = match &self.lies {
        let (it, by) = match whole {
        let (mut it, length) = ([0; 32], file.metadata()?.len());
        let (root, wrote, its, checked, lines): (String, String, Names, Names, Lines) =
        let anew = || Err(std::io::Error::other("the interface was written anew"));
        let at = at.ok_or(std::io::ErrorKind::NotFound)?;
        let at = match file {
        let at = self.parts.get(module)?;
        let bad = |why| format!("{}: {why}", file.display());
        let fields = ["root", "wrote", "read", "checked", "lines"].map(|key| it[key].clone());
        let from = (at.start.saturating_add(from as usize)).min(at.end);
        let had = (below.iter().copied()).filter(|root| texts[*root].as_ref().is_none_or(had));
        let had = |its: &Texts| its.keys().any(|it| is_reached(it, reached));
        let is_read = read.iter().any(|it| by[&it.1].contains(root));
        let it = Interface {
        let it = Interface::read(&file, whole).map_err(bad)?;
        let length = (*all).as_ref().len();
        let lies = Lies::InMemory(all);
        let listed = serde_json::from_value::<Texts>(it["texts"].take());
        let lowest = Names::from_iter(lowest);
        let lowest = steps
        let most = to.len().min(self.1.len());
        let mut all = BTreeSet::new();
        let mut bytes = vec![0; at.len()];
        let mut it: serde_json::Value = serde_json::from_slice(&bytes).unwrap_or_default();
        let src = library
        let to_come = |sum: &String| by[sum].iter().all(|root| steps.contains_key(root));
        let waits = |its: &Names| its.iter().any(to_come);
        let whole = matches!(how, Taken::Mounted) || how.is_linked();
        linked,
        loop {
        match by == crate::artifact::kernel_id() {
        match file {
        matches!(self, Taken::Linked(_) | Taken::LinkedBy(_))
        modules.extend(checked.into_iter().map(|it| (it, trees.len())));
        None => {
        Ok((it, by))
        Ok(Box::new(Stretch(self, from..at.end)))
        Ok(Interface::of(Lent::new(all, 0..length).expect("it has them"))?.0)
        Ok(most)
        Ok(sum) if sum.len() >= 32 => Ok((it.dir.clone(), last_of(&sum))),
        return mixed(format!("no step wrote {}", file.display()));
        return mixed(format!("{root} read an interface that no step wrote"));
        return Ok(None);
        self.0.read_at(&mut to[..most], self.1.start)?;
        self.1.start += most;
        self.parts.keys().cloned().collect()
        self.read_at(&mut bytes, at.start).ok()?;
        Some(bytes.into())
        Some(here) => Some((None, here)),
        steps.retain(|root, _| !lowest.contains(root));
        texts.insert(root.clone(), listed.ok());
        trees.push((root.clone(), lines));
        true
        while let Some(root) = todo.pop() {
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
        });
        };
        };
        };
        };
    #[default]
    (all.as_ref()).is_none_or(|all| all.contains(antt_text::show::first_name(module)))
    (among, records): (&str, &mut dyn Iterator<Item = Result<Record, String>>),
    (differs, witness): (Differs<'_>, Witness<'_>),
    (how, writes): (&Taken, &[&String]),
    (project, looked): (&Project, &crate::project::Looked),
    ) -> std::io::Result<Box<dyn std::io::Read + '_>> {
    );
    // (Only the steps below this check count. Its own texts and mounts decide first. Else the step that checked a module states all its lines.)
    /// [`Taken::Linked`], [`Taken::LinkedBy`]
    /// `whole`: it is read now, and held to its sum.
    /// a part is read when it is asked for; with the file's length and time when it was last seen to be whole
    /// accepted axioms whose statements may rest on a part, each with the libraries that the texts of its library can reach
    /// and the `mod` lines that it read in those modules, and those on which its parts rest
    /// and the texts that it read, if `lists_texts`
    /// As they are. The outputs of steps that a host lists are taken so only by a check that writes an interface.
    /// by module: where its part lies
    /// Fills `to` from the byte `at` on. `Err` if the file has been written over since it was opened.
    /// For a host that has the file in memory, or mapped; it must not change while a check runs. Nothing of it is copied, and a check reads of it what it needs. (A part of another build of antt is refused when it is asked for.)
    /// for an editor: none is looked for, and what is mounted is taken as it is
    /// if the records in this folder ([`record`]) show them to be of one build
    /// if these records do
    /// In these it takes no checked file of a lower step that was made over parts or reaches a part here, because nothing holds such a file to what its names meant.
    /// it is a session for a whole project of files and interface files ([`crate::session::check_project`])
    /// none is looked for, and a project that mounts one is refused
    /// of a session that wrote one and refused nothing: the modules under its root that it checked itself, and the named blocks in them at whose bodies a hash has ended
    /// the entry of [`Texts`] for a module at hand. `None`: it is not at hand.
    /// the file's last bytes: [`sum`] of the others
    /// The libraries of whose modules it holds parts.
    /// The libraries that the axioms of a linked session over a host's steps can reach.
    /// the module that it stands for
    /// those that it read, each with its [`sum`]
    /// Whether all that was read in `below` is of the outputs that [`taken`] was asked about. A folder is read by and by, and its step may run meanwhile.
    /// With the build that wrote it.
    antt_formats::archive::written(&crate::artifact::kernel_id(), root, parts)
    at.is_file() && (std::fs::File::open(at).and_then(last)).is_ok_and(|it| last_of(&it) == sum)
    below.map(sum).collect()
    below: impl Iterator<Item = &'b Below>,
    below: impl Iterator<Item = &'b Below>,
    differs: (Differs<'_>, Witness<'_>),
    fn begins_anywhere(&self) -> bool {
    fn has_rests(&self) -> bool {
    fn lend(&self, module: &str) -> Option<Lent> {
    fn of(all: Lent) -> Result<(Interface, String), String> {
    fn open(&self, file: FileBelow<'_>) -> std::io::Result<(u64, Box<dyn std::io::Read + '_>)> {
    fn open_from(
    fn parts(&self) -> Vec<String> {
    fn read(&mut self, to: &mut [u8]) -> std::io::Result<usize> {
    fn read_at(&self, to: &mut [u8], at: usize) -> std::io::Result<()> {
    for (at, (root, lines)) in trees.iter().enumerate() {
    for (axiom, reached) in &witness.axioms {
    for (file, module) in files {
    for (root, its) in &texts {
    for it in records {
    for library in &project.libraries {
    found
    how: &Taken,
    if files.is_empty() {
    if let Some((file, _)) = read.iter().find(|it| !by.contains_key(&it.1)) {
    if let Some((root, _)) = steps.iter().find(|it| unwritten(it.1)) {
    if let Some(texts) = met.texts.get() {
    In(std::fs::File, Mutex<(u64, std::time::SystemTime)>),
    InMemory(Lent),
    is_named: &mut dyn FnMut(&str) -> bool,
    it.to_string().into_bytes()
    last.iter().map(|byte| format!("{byte:02x}")).collect()
    let (mut files, mut absent) = (BTreeMap::new(), BTreeSet::new());
    let (mut folders, mut found) = (vec![(library.to_string(), src.to_path_buf())], Vec::new());
    let (mut modules, mut trees, mut texts) = (BTreeMap::new(), Vec::new(), BTreeMap::new());
    let (mut steps, mut by) = (
    let (wrote, checked, lines) = (last_of(file), met.checked.get(), met.lines.get());
    let below = with_those_below(read.iter().flat_map(|it| &by[&it.1]).collect());
    let beneath = BTreeMap::from_iter(beneath.into_iter().map(|it| (it.0, (it.1, now(it.0)))));
    let files = sums(below)?;
    let has_a_file = |name: &str| looked.a_file_of(name, project) == Some(true);
    let it = file.metadata()?;
    let last = &sum[sum.len().saturating_sub(32)..];
    let last = |file: std::fs::File| {
    let linked = how.is_linked();
    let mixed = |why: String| Err(format!("the records {among} do not show one build: {why}"));
    let mut below = Vec::new();
    let mut beneath = BTreeMap::new();
    let mut it = serde_json::json!({"root": root, "wrote": wrote, "read": read, "checked": checked, "lines": lines});
    let mut met = BTreeMap::new();
    let mut now = |module: &String| match (witness.here)(module) {
    let no = |axiom, why| mixed(format!("the axiom {axiom} is allowed by name, but {why}"));
    let read = BTreeSet::from_iter(met.files.iter().map(|it| &it.1));
    let sum = |it: &Below| match it.bytes(FileBelow::Sum) {
    let unwritten = |its: &Names| its.iter().any(|it| !by.contains_key(it));
    let with_those_below = |mut todo: Vec<_>| {
    lies: Lies,
    Linked(PathBuf),
    LinkedBy(Vec<Vec<u8>>),
    match (how, files.first()) {
    modules.retain(|_, at| below.contains(&trees[*at].0));
    Mounted,
    No,
    Ok(())
    Ok((it.len(), it.modified()?))
    Ok(Met {
    Ok(Some(Plugins::none_over(below, absent)))
    parts: BTreeMap<String, std::ops::Range<usize>>,
    pub axioms: Vec<(String, Reached)>,
    pub files: Vec<(PathBuf, String)>,
    pub fn lent(all: Arc<dyn AsRef<[u8]> + Send + Sync>) -> Result<Interface, String> {
    pub fn libraries(&self) -> BTreeSet<&str> {
    pub here: &'w mut dyn FnMut(&str) -> Option<String>,
    pub linked: bool,
    pub(crate) by_texts: Vec<Reached>,
    pub(crate) checked: std::sync::OnceLock<BTreeSet<String>>,
    pub(crate) fn have_stayed(&self, below: &crate::session::Lower) -> bool {
    pub(crate) fn is_linked(&self) -> bool {
    pub(crate) fn read(file: &Path, whole: bool) -> Result<Interface, String> {
    pub(crate) lines: std::sync::OnceLock<Lines>,
    pub(crate) lists_texts: bool,
    pub(crate) root: String,
    pub(crate) texts: std::sync::OnceLock<Texts>,
    read: &[(PathBuf, String)],
    sum: [u8; 32],
    type Names = BTreeSet<String>;
    Unlinked,
    while let Some((module, folder)) = folders.pop() {
    while let Some(first) = steps.keys().next().cloned() {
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
    })
    };
    };
    };
    };
#[derive(Clone, Debug, Default)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug, Default)]
) -> Result<(), String> {
) -> Result<Met, String> {
) -> Result<Option<Plugins>, String> {
) -> Result<Vec<(PathBuf, String)>, String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! A HOST that runs the steps itself can hand on interfaces of the modules that its plug-ins make. Every step that hands something on sets [`crate::session::Own::interface`] and [`Taken::Unlinked`], lists the
//! AN INTERFACE: the parts ([`crate::carried`]) of all that a module and those below it show, in one file. `src/a/b.iantt` of a library `L` stands for the module `L.a.b`, if that has no file;
//! and a project file mounts the interface of a library as it mounts a folder.
//! It is a lower step's output, kept as an [`Archive`]. What it stands for is not at hand, and comes as parts. The part of a module that has a file is not looked at.
//! outputs of lower steps in `cache_below`, and keeps its [`record`] apart from its output. A check that hands nothing on gets all the records ([`Taken::LinkedBy`]), and only its verdict counts. An output that is a folder is not taken by an entry, nor by [`crate::session::check_with`].
//! Such a linked check refuses an accepted axiom that is not built in if anything that its library can reach is not at hand.
/// `among`: where the records are, in words; then each with its name.
/// `mod` lines, by the child's whole name: whether it is `pub`, and the library that is mounted there.
/// `writes`: the roots of which the check writes an interface. `is_named`: whether the `mod` lines that can be read lead to a module.
/// An axiom is accepted by its name, so its statement must be the one that the texts give.
/// An interface as an [`Archive`]. Its sum is believed: each part has checksums of its own, to which it is held as it is read.
/// And under an axiom ([`Witness`]) that state is of one set of texts: those at hand, or else those that the steps which check them have read.
/// By module: one hash of its text, the libraries at which its paths may begin and, for a library's root, the mounts in its tree.
/// leaves out under a hash of its type alone is one step's, and putting the bodies in, from the lowest step up, gives one state of which all that was proved holds.
/// Libraries, by name. `None`: any.
/// no such file. `root` must be unique. The record of a step that refused something links with nothing.
/// On what terms a check takes interfaces. What it proves over them holds of every state of the sources that has them all, and there may be no such state.
/// Some of its bytes, read by their places: several threads share the file.
/// The file for `parts` ([`crate::session::HandedBack::parts`]).
/// The files `X.iantt` in and below `src`, the source root of `library`; each with the module that its place names.
/// The interfaces `below`, if they may be taken. `differs`: whether what is at hand has another line for a child that comes as a part, or of a step whose file is read (the flag); `None`: it does not say.
/// The interfaces that `project` mounts, and those that stand in its libraries' trees if `how` looks for them, with the modules that are then not at hand. `None`: it has none.
/// The last 32 bytes, in hexadecimal.
/// THE LINK. One step wrote for each root, and one checked each module or named block; each interface that was read was written by one of them; no step lies below itself; and those on which the check rests have read one tree of modules. Then every body that a file
/// What a session that reads or writes interfaces tells of them.
/// What the step that wrote `file` read and checked. It moves when they do, so it is an input of the link alone. `file`: what [`written`] gave, or the [`FileBelow::Sum`] of a step whose output is
/// Whether the file `at` ends in that sum.
enum Lies {
fn last_of(sum: &[u8]) -> String {
fn length_and_time(file: &std::fs::File) -> std::io::Result<(u64, std::time::SystemTime)> {
fn linked(
fn standing_in(src: &Path, library: &str) -> Vec<(String, PathBuf)> {
impl Archive for Interface {
impl Interface {
impl Met {
impl std::io::Read for Stretch<'_> {
impl Taken {
pub enum Taken {
pub fn record(root: &str, file: &[u8], met: &Met) -> Vec<u8> {
pub fn written(root: &str, parts: &[(String, Vec<u8>)]) -> Vec<u8> {
pub struct Interface {
pub struct Met {
pub use antt_formats::archive::listed;
pub(crate) fn is_reached(module: &str, all: &Reached) -> bool {
pub(crate) fn of(
pub(crate) fn still_has(at: &Path, sum: &str) -> bool {
pub(crate) fn sums<'b>(
pub(crate) fn taken<'b>(
pub(crate) struct Witness<'w> {
pub(crate) type Lines = BTreeMap<String, (bool, Option<String>)>;
pub(crate) type Reached = Option<BTreeSet<String>>;
pub(crate) type Texts = BTreeMap<String, String>;
struct Stretch<'i>(&'i Interface, std::ops::Range<usize>);
type Differs<'d> = &'d mut dyn FnMut(&str, &(bool, Option<String>), bool) -> Option<bool>;
type Record = (String, Vec<u8>);
use antt_formats::archive::{AGAIN, places, summed};
use crate::plugin::Plugins;
use crate::project::{Project, Source};
use crate::session::{Archive, Below, FileBelow, Lent};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Read as _;
use std::os::unix::fs::FileExt as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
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
