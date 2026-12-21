// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! THE INDEX of a part, and its SHELF: so that a check pays for what it reaches of a part, and not for all that the part holds.
//!
//! The index stands behind the clusters, where a checked file has its directory. It follows from the clusters and from the table that the part shows ([`index_of`]). Its entries have a
//! fixed width, so each is read where it lies: where a cluster begins, with a checksum of its bytes and the clusters that must enter with it; the names of the items, sorted, with what each rests on;
//! and the part's list, each entry once. Whoever opens a part holds the head and the index to their checksums, and a cluster to its own when it is read.
//!
//! The rows of definitions and of records stay ON THE SHELF. They have their ids from the opening on. A row is read when it is first looked at, on any thread, and waits for its
//! cluster as a cached definition's row does ([`KernelRef::Waiting`]). So do the rows of the shown table that name them. All other rows enter at the opening.

use crate::artifact::{HeadAlone, Header, head_of};
use crate::ast::GlobalId;
use crate::elab::parts::Shelved;
use crate::elab::{Global, KernelRef, Waiting};
use crate::scope::{FileId, GlobalEntry, GlobalKind, Import, Site};
use crate::session::{Archive, FileBelow, Lent, Lower};
pub(crate) use antt_formats::parts::index::*;
use antt_text::hash::Digest;
use serde_json::Value;
use std::io::Read;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};

impl<'b> From<&'b Lent> for Held<'b> {
    fn from(part: &'b Lent) -> Held<'b> {
        Held(part, part.2.as_deref().map(|it| it as _))
    }
}

/// The clusters of a part that are left in its archive ([`Archive::begins_anywhere`]), each read when it is first asked for.
pub(crate) struct Afar {
    archive: Arc<dyn Archive>,
    module: String,
    /// to be told of a read that fails, but not while the part is only read ahead
    below: Lower,
    tells: AtomicBool,
    /// where the clusters lie in the file, and how long that is
    body: std::ops::Range<usize>,
    length: usize,
    read: Cells<Box<[u8]>>,
    whole: OnceLock<Result<(Vec<u8>, Header), String>>,
}

pub(crate) const UNREAD: &str = "the rest can no longer be read";

impl Afar {
    /// The part as a file with no clusters and an empty interface line, which the index holds too. `None`: it is to be read whole.
    pub(crate) fn part(archive: &Arc<dyn Archive>, module: &str, below: &Lower) -> Option<Lent> {
        const DIGEST_LINE: usize = "--@ digest xxh64:0123456789abcdef\n".len();
        archive.begins_anywhere().then_some(())?;
        let (length, reader) = archive.open(FileBelow::Part(module)).ok()?;
        let (length, mut bytes) = (usize::try_from(length).ok()?, head_of(reader).ok()?);
        let behind = HeadAlone::parse(&bytes).ok()?.behind_the_items();
        let index = stretch(&**archive, module, length.checked_sub(behind)?..length).ok()?;
        // (the last entry of the first table says where the clusters end)
        let entries = word(index.get(..48)?, 12) as usize;
        let end = index.get(48 + entries.checked_sub(WIDTHS[0])?..)?;
        let clusters = usize::try_from(u64::from_le_bytes(*end.first_chunk()?)).ok()?;
        let begins = (length - behind).checked_sub(clusters)?;
        let last = format!("--@ body {}\n", length - begins);
        let lines = begins.checked_sub(DIGEST_LINE + last.len())?..begins;
        let lines = stretch(&**archive, module, lines).ok()?;
        // (the file may have been written anew between these reads; the index's checksum stands near its end)
        let end = stretch(&**archive, module, length - behind.min(64)..length).ok()?;
        let head = head_of(archive.open(FileBelow::Part(module)).ok()?.1).ok()?;
        (head == bytes && index.ends_with(&end)).then_some(())?;
        bytes.extend(b"--@ interface \n");
        bytes.extend(lines.strip_suffix(last.as_bytes())?);
        bytes.extend(format!("--@ body {behind}\n").bytes());
        bytes.extend(&*index);
        let mut part = Lent::from(bytes);
        part.2 = Some(Arc::new(Afar {
            archive: Arc::clone(archive),
            module: module.into(),
            below: below.clone(),
            tells: false.into(),
            body: begins..length - behind,
            length,
            read: Cells::new(entries / WIDTHS[0]),
            whole: OnceLock::new(),
        }));
        Some(part)
    }

    fn unread(&self, e: std::io::Error) -> String {
        if self.tells.load(Relaxed) {
            (self.below).could_not_read(&format_args!("a part of module {} ({e})", self.module));
        }
        format!("{UNREAD}: {e}")
    }

    pub(crate) fn tells_from_now_on(&self) {
        self.tells.store(true, Relaxed);
    }

    /// The file itself, if it still has the `content` of its head, which ends in its digest.
    pub(super) fn read_whole(&self, content: &str) -> Result<(Vec<u8>, Header), String> {
        let bytes = stretch(&*self.archive, &self.module, 0..self.length);
        let bytes = bytes.map_err(|e| self.unread(e))?.into_vec();
        let header = super::held(&bytes)?;
        match header.content == content {
            true => Ok((bytes, header)),
            false => Err("it was written anew while the check ran".into()),
        }
    }

    /// The same, read once.
    pub(crate) fn whole(&self, content: &str) -> Result<&(Vec<u8>, Header), String> {
        let read = self.whole.get_or_init(|| self.read_whole(content));
        read.as_ref().map_err(String::clone)
    }
}

impl antt_formats::parts::index::Afar for Afar {
    fn cluster(&self, k: usize, at: std::ops::Range<usize>) -> Result<&[u8], String> {
        let (cell, from) = (self.read.at(k), self.body.start);
        if cell.get().is_none() {
            let read = stretch(&*self.archive, &self.module, from + at.start..from + at.end);
            _ = cell.set(read.map_err(|e| self.unread(e))?);
        }
        Ok(cell.get().expect("just set"))
    }

    fn lengths(&self) -> (usize, usize) {
        (self.length, self.body.len())
    }
}

fn stretch(
    archive: &dyn Archive,
    module: &str,
    at: std::ops::Range<usize>,
) -> std::io::Result<Box<[u8]>> {
    let (mut bytes, file) = (Vec::new(), FileBelow::Part(module));
    bytes.try_reserve_exact(at.len())?;
    let reader = archive.open_from(file, at.start as u64)?;
    match reader.take(at.len() as u64).read_to_end(&mut bytes)? == at.len() {
        true => Ok(bytes.into()),
        false => Err(std::io::ErrorKind::UnexpectedEof.into()),
    }
}

/// Cells by number, each written once. Room is made for 64 of them when the first is written.
struct Cells<T>(Box<[OnceLock<Room<T>>]>);

type Room<T> = Box<[OnceLock<T>; 64]>;

impl<T> Cells<T> {
    fn new(n: usize) -> Cells<T> {
        Cells((0..n.div_ceil(64)).map(|_| OnceLock::new()).collect())
    }

    #[inline]
    fn at(&self, n: usize) -> &OnceLock<T> {
        &self.0[n / 64].get_or_init(|| Box::new([const { OnceLock::new() }; 64]))[n % 64]
    }
}

/// An open part, with the rows that stay on its shelf (the module doc).
pub(crate) struct Shelf {
    pub part: crate::session::tree::Part,
    at: Laid,
    /// the module's number in the graph
    module: usize,
    /// the id of the first row, and how many there are
    first: u32,
    count: u32,
    rows: Cells<Box<Shelved>>,
    /// the rows of the table, by the rows that they name: as they are, and with [`Import::own`]
    shown: [Cells<Box<Import>>; 2],
    /// why a row could not be read
    pub damaged: OnceLock<String>,
}

/// (Each cell is written whole or not at all.)
impl std::panic::RefUnwindSafe for Shelf {}

impl std::fmt::Debug for Shelf {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the shelf of {}", self.part.1.module)
    }
}

/// The rows of one table on a shelf: the module's, or those of the named block whose path and a dot are given.
#[derive(Debug)]
pub(crate) struct Shown(pub Arc<Shelf>, pub Box<str>);

/// By the rows that they name.
impl antt_text::show::Many for Shown {
    fn places(&self) -> usize {
        self.0.count as usize
    }

    fn place(&self, name: &str) -> Option<usize> {
        Some((self.spelled(name, false)?.global.0 - self.0.first) as usize)
    }

    fn name(&self, place: usize) -> Option<&str> {
        let index = self.0.index();
        let name = index.text(Of::Names, index.name_of(place), 0);
        (name.strip_prefix(&*self.1))
            .filter(|it| index.marks(place) & SHOWN != 0 && !it.contains('.'))
    }

    fn number(&self, place: usize) -> u32 {
        self.0.first + place as u32
    }

    fn takes(&self, place: usize, passes: &crate::ast::Passes) -> bool {
        let row = || &self.0.row(GlobalId(self.number(place))).row;
        !passes.all_given() || row().module.take(passes)
    }
}

impl Shown {
    /// The row of that spelling.
    pub(crate) fn spelled(&self, spelling: &str, own: bool) -> Option<&Import> {
        let index = self.0.index();
        let place = match self.1.is_empty() {
            true => index.place(spelling.as_bytes(), &mut 0),
            false => index.place([&self.1, spelling].concat().as_bytes(), &mut 0),
        };
        (self.0).shown_row(&index, place.filter(|_| !spelling.contains('.'))?, own)
    }

    /// All of them, in the order of their spellings; with `sealed`, those alone that name a sealed definition, and with `unfold`, those alone that may unfold it.
