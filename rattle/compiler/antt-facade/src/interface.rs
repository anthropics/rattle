





















































                has_failed,
                head: &self.head,
                is_damaged.store(true, Ordering::Relaxed);
                left,
                let mut part = vec![0; place.len()];
                let place = self.place_of(module)?;
                Ok((place.len() as u64, self.reader(place)))
                self.reader(place).read_exact(&mut part).ok()?;
                Some(part.into())
                stored,
            *sum = checksum(&[block]).to_le_bytes();
            _ => Err(io::ErrorKind::NotFound.into()),
            at = next;
            body,
            Body::ByNeed(..) => None,
            Body::ByNeed(..) if place.len() <= SMALL => {
            Body::ByNeed(stored, has_failed) => Box::new(Blocks {
            Body::Whole(body) => Box::new(&body[left]),
            Body::Whole(body) => Lent::new(body.clone(), place),
            file,
            FileBelow::Part(module) => {
            FileBelow::Sum => Ok((HASH_LENGTH as u64, Box::new(&self.head.hash[..]))),
            hash,
            if !self.read_blocks(&bytes, share, index * (SHARE / BLOCK)) {
            length,
            let (mut all, mut share) = (it.reader(0..it.head.body.len()), vec![0; SHARE]);
            let length = take_number(&mut rest)?;
            let module = str::from_utf8(rest.split_off(..length)?).ok()?;
            let mut blocks = vec![0; whole];
            let next = at.checked_add(take_number(&mut rest)?)?;
            Part::PassedOn(_, place) => place.len(),
            Part::PassedOn(from, place) => _ = from.reader(place).read_exact(to),
            Part::Written(bytes) => bytes.len(),
            Part::Written(bytes) => to.copy_from_slice(&bytes),
            places,
            places.insert(module.to_string(), at..next);
            return Err(io::ErrorKind::NotFound.into());
            return None;
            return Ok(());
            self.read_blocks(&mut blocks, first)?;
            self.read_blocks(&mut to[..length], first)?;
            start,
            sums,
            to[..length].copy_from_slice(&blocks[offset..offset + length]);
            while let Ok(1..) = all.read(&mut share) {}
            }
            }
            }
            }),
        (!is_damaged.into_inner()).then_some(Interface { head: self, body })
        *hash = Sha256::digest(share).0;
        bytes.read(&mut hash, end).ok()?;
        bytes.read(&mut head, numbers.len()).ok()?;
        bytes.read(&mut numbers, 0).ok()?;
        bytes: &impl Bytes,
        Err(io::ErrorKind::InvalidData.into())
        expected: Option<&[u8]>,
        false
        fits.then_some((head, floors, homes))
        for (block, sum) in share.chunks(BLOCK).zip(sums) {
        for _ in 0..take_number(&mut rest)? {
        head.extend((module.len() as u64).to_le_bytes());
        head.extend((part.len() as u64).to_le_bytes());
        head.extend(module.as_bytes());
        if self.head.read_blocks(self.stored, to, first) {
        if sum != found.as_bytes() || expected.is_some_and(|it| it != sum) {
        if whole == length {
        Interface { head: self, body }
        is_within.then_some(Stored {
        let (first, offset) = (self.left.start / BLOCK, self.left.start % BLOCK);
        let (first, rest) = to.split_at_mut(part.len());
        let (floors, homes) = (Floors::decode(floors)?, Homes::decode(homes)?);
        let (floors, homes) = text.split_at(text.find(homes::START).unwrap_or(text.len()));
        let (mut body, is_damaged) = (vec![0; self.body.len()], AtomicBool::new(false));
        let (mut numbers, mut hash) = ([0; 2 * NUMBER_LENGTH], [0; HASH_LENGTH]);
        let (mut rest, mut places, mut at) = (halves.next()?, BTreeMap::new(), 0usize);
        let (sum, head_length) = numbers.split_at(NUMBER_LENGTH);
        let body = Body::ByNeed(stored, AtomicBool::new(false));
        let body = Body::Whole(Arc::new(body));
        let body = numbers.len().checked_add(length).filter(|it| *it <= end)?..end;
        let end = bytes.length().checked_sub(HASH_LENGTH)?;
        let file = File::open(path).ok()?;
        let FileBelow::Part(module) = file else {
        let fits = at == body.len() && sums.len() == at.div_ceil(BLOCK);
        let found = in_hexadecimal(checksum(&[head_length, &head, &hash]));
        let from = self.get(at..).and_then(|rest| rest.get(..to.len()));
        let go_through = |it: Arc<Interface>| {
        let head = Head {
        let is_within = start.checked_add(length)? <= file.metadata().ok()?.len();
        let length = to.len().min(self.left.len()).min(SHARE);
        let length = usize::from_str_radix(str::from_utf8(head_length).ok()?, 16).ok()?;
        let length = usize::try_from(length).ok()?;
        let mut blocks = to.chunks(BLOCK).zip(&self.sums[first..]);
        let mut halves = head.splitn(2, |&byte| byte == 0);
        let mut head = vec![0; length];
        let place = self.head.places.get(module).cloned();
        let place = self.place_of(module).ok()?;
        let place = self.place_of(module)?;
        let places = self.head.places.iter();
        let shared = self.clone();
        let skipped = usize::try_from(from).map_or(place.len(), |it| it.min(place.len()));
        let sums = rest.as_chunks().0.to_vec();
        let text = str::from_utf8(halves.next()?).ok()?;
        let thread = Builder::new().spawn(move || go_through(shared));
        let was_read = bytes.read(to, self.body.start + first * BLOCK).is_ok();
        let whole = (offset + length).next_multiple_of(BLOCK);
        let whole = whole.min(self.head.body.len() - first * BLOCK);
        match &self.body {
        match &self.body {
        match file {
        match self {
        match self {
        matches!(&self.body, Body::ByNeed(_, has_failed) if has_failed.load(Ordering::Relaxed))
        moves.push((first, part));
        Ok(())
        Ok(length)
        Ok(self.reader(place.start + skipped..place.end))
        place.ok_or(io::ErrorKind::NotFound.into())
        places.map(|(module, at)| (module.clone(), Part::PassedOn(self, at.clone())))
        self.file.read_exact_at(to, self.start + at as u64)
        self.has_failed.store(true, Ordering::Relaxed);
        self.head.places.keys().cloned().collect()
        self.left.start += length;
        self.len()
        self.length
        self.places.keys().map(|it| first_name(it)).collect()
        shares::for_each(body.chunks_mut(SHARE).enumerate(), |(index, share)| {
        thread.inspect_err(|_| go_through(self.clone())).ok()
        to = rest;
        to.copy_from_slice(from.ok_or(io::ErrorKind::UnexpectedEof)?);
        true
        was_read && blocks.all(|(block, sum)| checksum(&[block]).to_le_bytes() == *sum)
        write!(f, "an interface of {} parts", self.head.places.len())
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
        } else if length > 0 {
        })
        });
        };
        };
        };
    (floors, homes): (&Floors, &str),
    ) -> Option<(Head, Floors, Homes)> {
    // The parts go straight to their final place, since any hash gives records of one length.
    /// Fills `to` from that position on.
    /// Fills `to` with whole blocks from that one on. Returns whether they are as they were written.
    /// Goes through all its parts on another thread, and keeps nothing. So damage is found even where
    /// If that fails, the earlier interface counts as damaged.
    /// Its checksum has to be `expected`, if that is given.
    /// Leaves each block in the file until it is needed.
    /// no check looks.
    /// Nothing that was made from it counts then.
    /// Of a range of its parts.
    /// Returns nothing if a block isn't as it was written.
    /// The libraries of whose modules it has parts.
    /// This range of an earlier interface's parts.
    /// Where each module's part is among the parts.
    /// Where the parts are in the interface.
    /// With whether some read failed.
    all
    all.splice(..start, before.concat());
    body: Body,
    body: Range<usize>,
    ByNeed(Stored, AtomicBool),
    file: File,
    fn begins_anywhere(&self) -> bool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn has_rests(&self) -> bool {
    fn len(&self) -> usize {
    fn lend(&self, module: &str) -> Option<Lent> {
    fn length(&self) -> usize {
    fn length(&self) -> usize {
    fn length(&self) -> usize;
    fn move_to(self, to: &mut [u8]) {
    fn open(&self, file: FileBelow<'_>) -> io::Result<(u64, Box<dyn Read + '_>)> {
    fn open_from(&self, file: FileBelow<'_>, from: u64) -> io::Result<Box<dyn Read + '_>> {
    fn parts(&self) -> Vec<String> {
    fn place_of(&self, module: &str) -> io::Result<Range<usize>> {
    fn read(&mut self, to: &mut [u8]) -> io::Result<usize> {
    fn read(&self, to: &mut [u8], at: usize) -> io::Result<()> {
    fn read(&self, to: &mut [u8], at: usize) -> io::Result<()> {
    fn read(&self, to: &mut [u8], at: usize) -> io::Result<()>;
    fn read_blocks(&self, bytes: &impl Bytes, to: &mut [u8], first: usize) -> bool {
    fn read_blocks(&self, to: &mut [u8], first: usize) -> io::Result<()> {
    fn reader(&self, left: Range<usize>) -> Box<dyn Read + '_> {
    for (module, part) in &parts {
    for part in parts.into_values() {
    format!("{number:0NUMBER_LENGTH$x}")
    has_failed: &'a AtomicBool,
    hash.bytes(&head);
    hash.bytes(hashes.as_flattened());
    hash: [u8; HASH_LENGTH],
    head.extend((parts.len() as u64).to_le_bytes());
    head.extend(sums.as_flattened());
    head: &'a Head,
    head: Head,
    last.copy_from_slice(&hash);
    left: Range<usize>,
    length: usize,
    let (body, last) = all[start..].split_at_mut(length);
    let (hash, head_length) = (hash.finish().0, in_hexadecimal(head.len() as u64));
    let before = [records(&hash), sum.into(), head_length.into(), head];
    let length = parts.values().map(|part| part.len()).sum::<usize>();
    let mut all = vec![0; start + length + HASH_LENGTH];
    let mut hash = Sha256::new();
    let mut hashes = vec![[0; HASH_LENGTH]; length.div_ceil(SHARE)];
    let mut head = (floors.encode() + homes + "\0").into_bytes();
    let mut moves = Vec::new();
    let mut sum = Xxh64::new();
    let mut sums = vec![[0; 8]; length.div_ceil(BLOCK)];
    let number = bytes.split_off(..8)?.first_chunk()?;
    let start = records(&[0; HASH_LENGTH]).len() + 2 * NUMBER_LENGTH + head.len() + 8 * sums.len();
    let sum = in_hexadecimal(checksum(&[head_length.as_bytes(), &head, &hash]));
    let wanted = sums.chunks_mut(SHARE / BLOCK).zip(&mut hashes);
    move_parts(parts, body);
    parts: Parts<'_>,
    PassedOn(&'a Interface, Range<usize>),
    pieces.iter().for_each(|piece| sum.update(piece));
    places: BTreeMap<String, Range<usize>>,
    pub(crate) fn libraries(&self) -> BTreeSet<&str> {
    pub(crate) fn look_for_damage(self: &Arc<Self>) -> Option<JoinHandle<()>> {
    pub(crate) fn open(path: &str, start: u64, length: u64) -> Option<Stored> {
    pub(crate) fn over(self, stored: Stored) -> Interface {
    pub(crate) fn parts(&self) -> impl Iterator<Item = (String, Part<'_>)> {
    pub(crate) fn read(
    pub(crate) fn was_found_damaged(&self) -> bool {
    pub(crate) fn with_all_parts(self, bytes: &[u8]) -> Option<Interface> {
    records: impl Fn(&[u8]) -> Vec<u8>,
    shares::for_each(body.chunks(SHARE).zip(wanted), |(share, (sums, hash))| {
    shares::for_each(moves.into_iter(), |(to, part)| part.move_to(to));
    start: u64,
    stored: &'a Stored,
    sum.finish()
    sums: Vec<[u8; 8]>,
    usize::try_from(u64::from_le_bytes(*number)).ok()
    Whole(Arc<Vec<u8>>),
    Written(Vec<u8>),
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
    });
) -> Vec<u8> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! 1. A checksum of 2, 3, 4 and 6.
//! 2. The length of 3 and 4 together.
//! 3. The [`Floors`], the [`Homes`] if there are any, and a zero byte.
//! 4. Each part's module and length, and then a checksum of each block of 5.
//! 5. The parts.
//! 6. A hash of 3, 4 and 5, by which antt tells interfaces apart.
//! antt gives a *part* for each module. It reads only what a check needs of a part, so by itself it
//! others, but for those that later checks share.
//! What a check exports: its exported libraries, without opaque bodies, and what they mention of the
//! wouldn't notice a mix of two interfaces' bytes. So the bytes are:
/// `homes` is encoded. `records` gives what comes before the interface, from its hash.
/// A part up to this length is read at once, since antt would read it in several pieces.
/// A range of a file.
/// All of an interface but its floors, homes and parts.
/// By module.
/// Each is freed once it is copied.
/// Of the checksum, and of the length after it. Both are in hexadecimal.
/// Where an interface's bytes are.
const BLOCK: usize = 1 << 12;
const HASH_LENGTH: usize = 32;
const NUMBER_LENGTH: usize = 16;
const SMALL: usize = 1 << 17;
enum Body {
fn checksum(pieces: &[&[u8]]) -> u64 {
fn in_hexadecimal(number: u64) -> String {
fn move_parts(parts: Parts<'_>, mut to: &mut [u8]) {
fn take_number(bytes: &mut &[u8]) -> Option<usize> {
impl Archive for Interface {
impl Blocks<'_> {
impl Bytes for &[u8] {
impl Bytes for Stored {
impl Head {
impl Interface {
impl Part<'_> {
impl Read for Blocks<'_> {
impl std::fmt::Debug for Interface {
impl Stored {
pub(crate) enum Part<'a> {
pub(crate) fn encode_interface(
pub(crate) struct Head {
pub(crate) struct Interface {
pub(crate) struct Stored {
pub(crate) trait Bytes: Sync {
pub(crate) type Parts<'a> = BTreeMap<String, Part<'a>>;
struct Blocks<'a> {
use antt_elab::session::Archive;
use antt_elab::session::FileBelow;
use antt_elab::session::Lent;
use antt_text::checksum::Xxh64;
use antt_text::hash::Sha256;
use antt_text::show::first_name;
use crate::floors::Floors;
use crate::pieces::homes::Homes;
use crate::pieces::homes;
use crate::shares::SHARE;
use crate::shares;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs::File;
use std::io::Read;
use std::io;
use std::ops::Range;
use std::os::unix::fs::FileExt;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::thread::Builder;
use std::thread::JoinHandle;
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
