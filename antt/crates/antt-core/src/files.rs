// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checked files (`.oantt`) of a folder or an archive: what each says of itself, and their check by a session.

use crate::built_in::{FORMAT, LINE_KEYS};
use crate::direct::Whole;
use crate::{Failed, counted, is_under_prim, refused};
use antt_terms::Globals;
use antt_text::binary::{Bodyless, names_in};
use antt_text::checksum::Xxh64;
use antt_text::names::text_name;
use antt_text::session::Body;
use antt_text::{FrontErrorKind, Pool, Session};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::Read;
use std::panic::resume_unwind;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::thread::ScopedJoinHandle;

/// What a checked file says of itself.
struct Head {
    module: String,
    imports: Vec<String>,
    saw: Vec<String>,
    natives: String,
    is_a_part: bool,
    is_unfinished: bool,
    count: usize,
    items: Arc<[u8]>,
}

/// A second reader of the format of `antt-elab/src/artifact.rs`. `None`: the file is damaged, has a kind of line that is not among [`LINE_KEYS`], or repeats a line that may stand once.
fn head(bytes: &[u8]) -> Option<Head> {
    let (mut at, mut sum) = (0, Xxh64::new());
    let (mut imports, mut saw, mut lines) = (Vec::new(), Vec::new(), BTreeMap::new());
    while !lines.contains_key("body") {
        let end = at + bytes[at..].iter().position(|&b| b == b'\n')?;
        let line = std::str::from_utf8(bytes[at..end].strip_prefix(b"--@ ")?).ok()?;
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        if key != "digest" {
            sum.update(&bytes[at..=end]);
        }
        at = end + 1;
        match key {
            "import" => imports.push(value.split(' ').next()?.into()),
            "saw" => saw.push(value.split(' ').next()?.into()),
            "stands" | "written" | "passes" | "applies" | "covers" | "asked" | "limits" => {}
            _ if LINE_KEYS.split(' ').any(|it| it == key) && lines.insert(key, value).is_none() => {
            }
            _ => return None,
        }
    }
    let number = |key| lines.get(key)?.parse::<usize>().ok();
    let reads = match lines.get("reads")?.split(' ').collect::<Vec<_>>()[..] {
        ["complete", _, bytes] => bytes.parse().ok()?,
        ["incomplete"] => 0,
        _ => return None,
    };
    // (the body: items, directory, what the module shows, reads; the digest leaves the third out)
    let body = Some(&bytes[at..]).filter(|it| Some(it.len()) == number("body"))?;
    let (rest, reads) = body.split_at(body.len().checked_sub(reads)?);
    let rest = &rest[..rest.len().checked_sub(number("shows")?)?];
    sum.update(rest);
    sum.update(reads);
    (*lines.get("digest")? == format!("xxh64:{:016x}", sum.finish())).then_some(())?;
    let is_a_part = lines.contains_key("part");
    let directory = if is_a_part { 0 } else { number("directory")? };
    let items = &rest[..rest.len().checked_sub(directory)?];
    Some(Head {
        module: lines.get("module")?.to_string(),
        imports,
        saw,
        natives: lines.get("natives").copied().unwrap_or_default().into(),
        is_a_part,
        is_unfinished: *lines.get("holes")? != "[]"
            || ["skipped", "refused"].map(|it| lines.contains_key(it)) != [false; 2],
        count: number("items")?,
        items: items.into(),
    })
}

/// Over all inputs: the modules that have a whole file, with its items, the modules that should have one and why, and what else the files say is missing.
#[derive(Default)]
pub struct Missing {
    whole: BTreeMap<String, Arc<[u8]>>,
    wanted: BTreeMap<String, String>,
    said: Vec<String>,
}

impl Missing {
    pub fn told(self) -> Vec<String> {
        let no_file = (self.wanted.iter())
            .filter(|(m, _)| !is_under_prim(m) && !self.whole.contains_key(*m))
            .map(|(m, why)| format!("the module {} has no whole file: {why}", text_name(m)));
        no_file.chain(self.said).collect()
    }
}

enum Found {
    SourceOnly,
    OfAnotherFormat,
    Damaged,
    Checked(Box<Head>),
}

impl Found {
    fn of(bytes: &[u8]) -> Found {
        if bytes.is_empty() || bytes.starts_with(b"--@ antt-source-only ") {
            Found::SourceOnly
        } else if !bytes.starts_with(format!("--@ antt-checked {FORMAT}\n").as_bytes()) {
            Found::OfAnotherFormat
        } else {
            head(bytes).map_or(Found::Damaged, |it| Found::Checked(it.into()))
        }
    }
}

pub fn unread(path: &Path, e: std::io::Error) -> Failed {
    let no_room = e.kind() == std::io::ErrorKind::OutOfMemory;
    (if no_room { 3 } else { 2 }, format!("{path:?}: {e}"))
}

pub fn read(path: &Path) -> Result<std::fs::File, Failed> {
    match path.metadata().map_err(|e| unread(path, e))?.is_file() {
        true => std::fs::File::open(path).map_err(|e| unread(path, e)),
        false => Err((2, format!("{path:?} is not a regular file"))),
    }
}

/// Hands `take` each checked file of a folder (and of `long/` in it) or of an `ar` archive, with what to call it. The result says what was not read.
fn each_file(
    at: &Path,
    threads: usize,
    mut take: impl FnMut(Found, String) -> Result<(), Failed>,
) -> Result<String, Failed> {
    let mut bytes = Vec::new();
    if at.extension().is_some_and(|it| it == "a") {
        let mut archive = std::io::BufReader::new(read(at)?);
        let bad = || (1, format!("{at:?} is not a GNU archive, or is cut short"));
        let (mut header, mut place, mut names) = ([0; 60], 8, Vec::new());
        let mut others = 0;
        archive.read_exact(&mut header[..8]).map_err(|_| bad())?;
        (header[..8] == *b"!<arch>\n")
            .then_some(())
            .ok_or_else(bad)?;
        while archive.read(&mut header[..1]).map_err(|e| unread(at, e))? == 1 {
            archive.read_exact(&mut header[1..]).map_err(|_| bad())?;
            let size = String::from_utf8_lossy(&header[48..58]).trim().parse();
            let size: u64 = size.map_err(|_| bad())?;
            bytes.clear();
            let got = ((&mut archive).take(size.next_multiple_of(2))).read_to_end(&mut bytes);
            got.map_err(|e| unread(at, e))?;
            let member = bytes.get(..size as usize).ok_or_else(bad)?;
            // (a first member `//` holds long names, and `/N` is the name at its byte N)
            let short = header[..16].trim_ascii_end();
            // (under the BSD name `#1/N`, or another end of the header, ar reads other bytes as the file)
            let gnu = !short.starts_with(b"#1/") && header.ends_with(b"`\n");
            gnu.then_some(()).ok_or_else(bad)?;
            let long = (String::from_utf8_lossy(short).strip_prefix('/'))
                .and_then(|it| names.get(it.parse().ok()?..));
            let name = long.unwrap_or(short).iter().take(200);
            let name = Vec::from_iter(name.copied().take_while(|&b| b != b'\n'));
            // (what Rattle's driver keeps beside the checked files)
            let beside = ["rests/", "sum/all.oantt/", "/passes.oantt/"];
            let is_beside = beside.iter().any(|it| name.starts_with(it.as_bytes()));
            let name = format!("{at:?}, the member {:?}", String::from_utf8_lossy(&name));
            match member.starts_with(b"--@ ") {
                false if place == 8 && short == b"//" => names = member.to_vec(),
                false if is_beside => others += 1,
                _ => take(Found::of(member), name)?,
            }
            place += 60 + bytes.len();
        }
        return Ok(counted(others, "other member"));
    }
    if at.is_file() {
        let why = "is no folder, and is not named X.core.antt or X.a";
        return Err((2, format!("{at:?} {why}")));
    }
    let (mut folders, mut others, mut todo) = (BTreeSet::new(), 0, vec![at.to_path_buf()]);
    while let Some(folder) = todo.pop() {
        // (by name, so that the output doesn't turn on the disk's order)
        let paths: Result<BTreeSet<_>, _> =
            (folder.read_dir()).and_then(|all| all.map(|it| Ok(it?.path())).collect());
        let paths = paths.map_err(|e| unread(&folder, e))?.into_iter();
        let (files, rest): (Vec<_>, Vec<_>) =
            paths.partition(|it| it.extension().is_some_and(|it| it == "oantt"));
        let whole = |path: &PathBuf| {
            let mut bytes = Vec::new();
            (read(path)?.read_to_end(&mut bytes)).map_err(|e| unread(path, e))?;
            Ok(Found::of(&bytes))
        };
        for (path, it) in files.iter().zip(on_threads(threads, &files, whole)) {
            take(it?, format!("{path:?}"))?;
        }
        for path in rest {
            if path == at.join("long") {
                todo.push(path);
            } else if path.is_dir() {
                folders.insert(path);
            } else {
                others += 1;
            }
        }
    }
    let folders = String::from_iter(folders.iter().map(|it| format!(", the folder {it:?}")));
    Ok(counted(others, "other file") + &folders)
}

/// `work` of each, on so many threads, in the order of `all`.
pub fn on_threads<'a, A: Sync, B: Send>(
    threads: usize,
    all: &'a [A],
    work: impl Fn(&'a A) -> B + Sync,
) -> Vec<B> {
