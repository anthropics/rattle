


















                        "{file} is not a checked file of format {FORMAT}: check its project with this build's antt"
                        format!("{file} is a second file of the module {module}, with other items");
                    "{file} is of {}: no input may declare a module under Prim",
                    "{file} stands for a module that has no checked file"
                    ),
                    1,
                    format!(
                    let all = Vec::from_iter(all.iter().copied()).join(",");
                    let module = text_name(module);
                    let why =
                    let why = format!("{at:?} has files that use native extensions which are not enabled, so pass --allow-native-ext {all} ({e})");
                    missing.whole.insert(module.clone(), head.items.clone());
                    modules.insert(module.clone(), all.len());
                    return (1, why);
                    return Err((1, why));
                    text_name(module)
                "{file} says that its module has holes, or declarations that were not admitted"
                (missing.said).push(format!(
                (name.strip_prefix(&head.module)).is_some_and(|it| it.starts_with('.'))
                ));
                ));
                ),
                .and_then(|it| names.get(it.parse().ok()?..));
                .collect()
                .filter_map(|it| place.get(it).copied())
                .for_each(|it| declares.entry(it).or_default().push(k));
                .iter()
                1,
                _ => take(Found::of(member), name)?,
                false if is_beside => others += 1,
                false if place == 8 && short == b"//" => names = member.to_vec(),
                folders.insert(path);
                format!(
                height[k] = Some(0);
                height[k] = Some(its);
                if let Some(all) = natives.as_ref().filter(|_| e.kind == FrontErrorKind::Parse) {
                let above = |&j: &usize| height[j].map_or(0, |it| it + 1);
                let its = below[k].iter().map(above).max().unwrap_or(0);
                let owner = (e.definition.as_ref()).and_then(|it| declares.get(&**it)?.last());
                let why = format!("is damaged, or has a line that format {FORMAT} does not allow");
                natives.extend(it.requires().iter().copied().chain([it.name()]));
                None => {
                order.push((its, k));
                others += 1;
                refused(owner.map_or(&format!("{at:?}"), |&k| &all[k].1), e)
                return Err((
                return Err((1, format!("{file} {why}")));
                return Ok(());
                Some(_) => {
                Some(first) if *first == head.items => copies += 1,
                todo.push(path);
                work.extend(below[k].iter().map(|&j| (j, false)));
                work.push((k, true));
                }
                }
                }
            ""
            ", but for the proofs named below"
            "import" => imports.push(value.split(' ').next()?.into()),
            "not checked: {parts} with statements alone, {copies} with the same items; not read: {not_read}"
            "saw" => saw.push(value.split(' ').next()?.into()),
            "stands" | "written" | "passes" | "applies" | "covers" | "asked" | "limits" => {}
            (folder.read_dir()).and_then(|all| all.map(|it| Ok(it?.path())).collect());
            (missing.said).push(format!(
            (own.into_iter().filter(is_under))
            (read(path)?.read_to_end(&mut bytes)).map_err(|e| unread(path, e))?;
            ));
            ));
            .collect()
            .extend((head.is_a_part).then_some((&head.module, (file, "has its statements alone"))));
            .filter(|(m, _)| !is_under_prim(m) && !self.whole.contains_key(*m))
            .map(|(m, why)| format!("the module {} has no whole file: {why}", text_name(m)));
            .ok_or_else(bad)?;
            .then_some(())
            // (a first member `//` holds long names, and `/N` is the name at its byte N)
            // (steps that share a library each have its files)
            // (under the BSD name `#1/N`, or another end of the header, ar reads other bytes as the file)
            // (what Rattle's driver keeps beside the checked files)
            0 => String::new(),
            _ => return None,
            _ if LINE_KEYS.split(' ').any(|it| it == key) && lines.insert(key, value).is_none() => {
            archive.read_exact(&mut header[1..]).map_err(|_| bad())?;
            below.dedup();
            below.extend(named.flatten().filter(|&&j| j != k));
            below.sort_unstable();
            bytes.clear();
            bytes: &all[k].0.items,
            called: &all[k].1,
            Found::Checked(it) => it,
            Found::Damaged => {
            Found::OfAnotherFormat
            Found::OfAnotherFormat => {
            Found::SourceOnly
            Found::SourceOnly => {
            gnu.then_some(()).ok_or_else(bad)?;
            got.map_err(|e| unread(at, e))?;
            HashMap::<_, usize>::from_iter(self.modules.iter().map(|it| &it.0.module).zip(0..));
            head(bytes).map_or(Found::Damaged, |it| Found::Checked(it.into()))
            head.items = Arc::default();
            if head.natives.split(' ').any(|named| named == it.name()) {
            if path == at.join("long") {
            if ready {
            it.imports
            items: all[k].0.count,
            let (own, named) = names_in(&head.items).map_err(|e| (1, format!("{file}: {e}")))?;
            let beside = ["rests/", "sum/all.oantt/", "/passes.oantt/"];
            let gnu = !short.starts_with(b"#1/") && header.ends_with(b"`\n");
            let got = ((&mut archive).take(size.next_multiple_of(2))).read_to_end(&mut bytes);
            let is_beside = beside.iter().any(|it| name.starts_with(it.as_bytes()));
            let is_under = |name: &&str| {
            let long = (String::from_utf8_lossy(short).strip_prefix('/'))
            let member = bytes.get(..size as usize).ok_or_else(bad)?;
            let mut bytes = Vec::new();
            let mut s = Session::on_globals(&mut *g).taking_bodyless(Bodyless::Assumed);
            let name = format!("{at:?}, the member {:?}", String::from_utf8_lossy(&name));
            let name = long.unwrap_or(short).iter().take(200);
            let name = Vec::from_iter(name.copied().take_while(|&b| b != b'\n'));
            let named = uses[k].iter().filter_map(|it| declares.get(&**it));
            let short = header[..16].trim_ascii_end();
            let size = String::from_utf8_lossy(&header[48..58]).trim().parse();
            let size: u64 = size.map_err(|_| bad())?;
            match member.starts_with(b"--@ ") {
            match missing.whole.get(module) {
            n => format!("; left for last: {}", counted(n, "large proof")),
            Ok(Found::of(&bytes))
            parts += 1;
            paths.partition(|it| it.extension().is_some_and(|it| it == "oantt"));
            place += 60 + bytes.len();
            return Err((
            s.load_bodies(&Vec::from_iter(layer.iter().map(body)), pool).map_err(|e| {
            sum.update(&bytes[at..=end]);
            take(it?, format!("{path:?}"))?;
            under: format!("{}.", all[k].0.module),
            uses.push(named);
            || ["skipped", "refused"].map(|it| lines.contains_key(it)) != [false; 2],
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if height[k].is_none() {
            } else if path.is_dir() {
            } else {
            })?;
            };
        (header[..8] == *b"!<arch>\n")
        (natives.iter_mut()).for_each(|it| it.extend(g.natives().iter().map(|it| it.1.name())));
        ),
        // (by name, so that the output doesn't turn on the disk's order)
        // (the order is a guess: under a wrong one a name is not found, and the load is refused)
        ["complete", _, bytes] => bytes.parse().ok()?,
        ["incomplete"] => 0,
        _ => return None,
        all.map(|(it, below)| (format!("{}.", it.module), &*it.items, it.count, below))
        all.push((head, file));
        archive.read_exact(&mut header[..8]).map_err(|_| bad())?;
        at = end + 1;
        at,
        but: format!(
        count: number("items")?,
        false => Err((2, format!("{path:?} is not a regular file"))),
        for (k, (head, file)) in all.iter().enumerate() {
        for (k, below) in below.iter_mut().enumerate() {
        for (path, it) in files.iter().zip(on_threads(threads, &files, whole)) {
        for it in antt_native::ALL {
        for layer in in_order(&below).chunk_by(|a, b| a.0 == b.0) {
        for path in rest {
        format!("{at:?}: {modules} checked{left}{last}; {}", self.but)
        if bytes.is_empty() || bytes.starts_with(b"--@ antt-source-only ") {
        if head.is_a_part {
        if is_under_prim(module) {
        if key != "digest" {
        if modules.get(module) != Some(&all.len()) {
        imports,
        is_a_part,
        is_unfinished: *lines.get("holes")? != "[]"
        items: items.into(),
        let (at, all) = (self.at, &self.modules);
        let (at, modules) = (self.at, counted(self.modules.len(), "module"));
        let (files, rest): (Vec<_>, Vec<_>) =
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        let (mut declares, mut uses) = (HashMap::<_, Vec<_>>::new(), Vec::new());
        let (mut header, mut place, mut names) = ([0; 60], 8, Vec::new());
        let all = self.modules.iter().map(|it| &it.0).zip(self.imports());
        let bad = || (1, format!("{at:?} is not a GNU archive, or is cut short"));
        let begin = |_| std::thread::Builder::new().spawn_scoped(s, some).ok();
        let body = |&(_, k): &(usize, usize)| Body {
        let end = at + bytes[at..].iter().position(|&b| b == b'\n')?;
        let its = |(it, _): &(Box<Head>, _)| {
        let join = |it: ScopedJoinHandle<_>| it.join().unwrap_or_else(|it| resume_unwind(it));
        let lacks = |it: &&str| !g.natives().iter().any(|on| on.1.name() == *it);
        let last = match last {
        let left = if left {
        let line = std::str::from_utf8(bytes[at..end].strip_prefix(b"--@ ")?).ok()?;
        let module = &head.module;
        let mut archive = std::io::BufReader::new(read(at)?);
        let mut below = self.imports();
        let mut head = match found {
        let mut natives = self.natives.iter().any(lacks).then(|| self.natives.clone());
        let mut others = 0;
        let mut work = vec![(root, false)];
        let named = head.imports.iter().chain(&head.saw);
        let no_file = (self.wanted.iter())
        let others = Vec::from_iter((1..threads).filter_map(begin));
        let paths = paths.map_err(|e| unread(&folder, e))?.into_iter();
        let paths: Result<BTreeSet<_>, _> =
        let place =
        let taken = std::iter::repeat_with(|| next.fetch_add(1, Relaxed));
        let whole = |path: &PathBuf| {
        let why = "is no folder, and is not named X.core.antt or X.a";
        match key {
        module: lines.get("module")?.to_string(),
        modules: modules.values().filter_map(|&k| all[k].take()).collect(),
        natives,
        natives: lines.get("natives").copied().unwrap_or_default().into(),
        no_file.chain(self.said).collect()
        Ok(())
        Ok(())
        return Err((2, format!("{at:?} {why}")));
        return Ok(counted(others, "other member"));
        saw,
        self.modules.iter().map(its).collect()
        true => std::fs::File::open(path).map_err(|e| unread(path, e)),
        Vec::from_iter(named.filter(|it| !missing.whole.contains_key(*it)))
        Vec::from_iter(some().into_iter().chain(others.into_iter().flat_map(join)))
        Vec::from_iter(taken.map_while(|k| Some((k, work(all.get(k)?)))))
        wanted
        wanted.extend(lacked.into_iter().map(|it| (it, (file, "names it"))));
        while archive.read(&mut header[..1]).map_err(|e| unread(at, e))? == 1 {
        while let Some((k, ready)) = work.pop() {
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
        } else if !bytes.starts_with(format!("--@ antt-checked {FORMAT}\n").as_bytes()) {
        } else if head.is_unfinished {
        } else {
        } else {
        } else {
        };
        };
        };
        };
        };
        };
    (*lines.get("digest")? == format!("xxh64:{:016x}", sum.finish())).then_some(())?;
    (if no_room { 3 } else { 2 }, format!("{path:?}: {e}"))
    // (the body: items, directory, what the module shows, reads; the digest leaves the third out)
    /// Has the session check the modules, each after those that it names, up to the first fault.
    /// Of each module, those of this input that it imports.
    /// The line to print. `left`: whether a proof met a limit. `last`: how many waited to the end.
    /// what was not checked, or not read
    all: &'a [A],
    at: &'a str,
    at: &Path,
    but: String,
    Checked(Box<Head>),
    count: usize,
    Damaged,
    done.sort_by_key(|it| it.0);
    fn imports(&self) -> Vec<Vec<usize>> {
    fn of(bytes: &[u8]) -> Found {
    for ((head, file), lacked) in all.iter().zip(lacked) {
    for root in 0..below.len() {
    if at.extension().is_some_and(|it| it == "a") {
    if at.is_file() {
    imports: Vec<String>,
    is_a_part: bool,
    is_unfinished: bool,
    items: Arc<[u8]>,
    let (mut at, mut sum) = (0, Xxh64::new());
    let (mut folders, mut others, mut todo) = (BTreeSet::new(), 0, vec![at.to_path_buf()]);
    let (mut height, mut order) = (vec![None; below.len()], Vec::new());
    let (mut imports, mut saw, mut lines) = (Vec::new(), Vec::new(), BTreeMap::new());
    let (mut modules, mut parts, mut copies) = (BTreeMap::new(), 0, 0);
    let (mut natives, mut all) = (BTreeSet::new(), Vec::new());
    let (parts, copies) = (counted(parts, "file"), counted(copies, "second file"));
    let (rest, reads) = body.split_at(body.len().checked_sub(reads)?);
    let body = Some(&bytes[at..]).filter(|it| Some(it.len()) == number("body"))?;
    let directory = if is_a_part { 0 } else { number("directory")? };
    let folders = String::from_iter(folders.iter().map(|it| format!(", the folder {it:?}")));
    let is_a_part = lines.contains_key("part");
    let items = &rest[..rest.len().checked_sub(directory)?];
    let lacked = on_threads(threads, &all, |(head, _)| {
    let mut all = Vec::from_iter(all.into_iter().map(Some));
    let mut bytes = Vec::new();
    let mut done = std::thread::scope(|s| {
    let mut wanted = BTreeMap::new();
    let next = AtomicUsize::new(0);
    let no_room = e.kind() == std::io::ErrorKind::OutOfMemory;
    let not_read = each_file(Path::new(at), threads, |found, file| {
    let number = |key| lines.get(key)?.parse::<usize>().ok();
    let reads = match lines.get("reads")?.split(' ').collect::<Vec<_>>()[..] {
    let rest = &rest[..rest.len().checked_sub(number("shows")?)?];
    let said = |(it, (file, why)): (&String, _)| (it.clone(), format!("{file} {why}"));
    let some = || {
    match path.metadata().map_err(|e| unread(path, e))?.is_file() {
    missing.wanted.extend(wanted.into_iter().map(said));
    module: String,
    modules: Vec<(Box<Head>, String)>,
    mut take: impl FnMut(Found, String) -> Result<(), Failed>,
    natives: BTreeSet<&'static str>,
    natives: String,
    OfAnotherFormat,
    Ok(counted(others, "other file") + &folders)
    Ok(Input {
    order
    order.sort_by_key(|it| it.0);
    pub fn check_in_layers(&self, g: &mut Globals, pool: &Pool) -> Result<(), Failed> {
    pub fn line(&self, left: bool, last: usize) -> String {
    pub fn told(self) -> Vec<String> {
    pub fn wholes(&self) -> Vec<Whole<'_>> {
    said: Vec<String>,
    saw: Vec<String>,
    Some(Head {
    SourceOnly,
    sum.update(reads);
    sum.update(rest);
    threads: usize,
    threads: usize,
    Vec::from_iter(done.into_iter().map(|it| it.1))
    wanted: BTreeMap<String, String>,
    while !lines.contains_key("body") {
    while let Some(folder) = todo.pop() {
    whole: BTreeMap<String, Arc<[u8]>>,
    work: impl Fn(&'a A) -> B + Sync,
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
    })
    });
    });
    })?;
    };
    };
#[derive(Default)]
) -> Result<String, Failed> {
) -> Vec<B> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The checked files (`.oantt`) of a folder or an archive: what each says of itself, and their check by a session.
/// `work` of each, on so many threads, in the order of `all`.
/// A second reader of the format of `antt-elab/src/artifact.rs`. `None`: the file is damaged, has a kind of line that is not among [`LINE_KEYS`], or repeats a line that may stand once.
/// Each number after those `below` it, with its height. A circle is cut.
/// Hands `take` each checked file of a folder (and of `long/` in it) or of an `ar` archive, with what to call it. The result says what was not read.
/// Over all inputs: the modules that have a whole file, with its items, the modules that should have one and why, and what else the files say is missing.
/// The whole files of a folder or an archive, by the names of their modules, each with what to call it.
/// What a checked file says of itself.
enum Found {
fn each_file(
fn head(bytes: &[u8]) -> Option<Head> {
impl Found {
impl Input<'_> {
impl Missing {
pub fn in_order(below: &[Vec<usize>]) -> Vec<(usize, usize)> {
pub fn input<'a>(at: &'a str, threads: usize, missing: &mut Missing) -> Result<Input<'a>, Failed> {
pub fn on_threads<'a, A: Sync, B: Send>(
pub fn read(path: &Path) -> Result<std::fs::File, Failed> {
pub fn unread(path: &Path, e: std::io::Error) -> Failed {
pub struct Input<'a> {
pub struct Missing {
struct Head {
use antt_terms::Globals;
use antt_text::binary::{Bodyless, names_in};
use antt_text::checksum::Xxh64;
use antt_text::names::text_name;
use antt_text::session::Body;
use antt_text::{FrontErrorKind, Pool, Session};
use crate::built_in::{FORMAT, LINE_KEYS};
use crate::direct::Whole;
use crate::{Failed, counted, is_under_prim, refused};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::Read;
use std::panic::resume_unwind;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::thread::ScopedJoinHandle;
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
