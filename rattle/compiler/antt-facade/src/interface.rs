// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check exports: its exported libraries, without opaque bodies, and what they mention of the
//! others, but for those that later checks share.
//!
//! antt gives a *part* for each module. It reads only what a check needs of a part, so by itself it
//! wouldn't notice a mix of two interfaces' bytes. So the bytes are:
//!
//! 1. A checksum of 2, 3, 4 and 6.
//! 2. The length of 3 and 4 together.
//! 3. The [`Floors`], the [`Homes`] if there are any, and a zero byte.
//! 4. Each part's module and length, and then a checksum of each block of 5.
//! 5. The parts.
//! 6. A hash of 3, 4 and 5, by which antt tells interfaces apart.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs::File;
use std::io;
use std::io::Read;
use std::ops::Range;
use std::os::unix::fs::FileExt;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::thread::Builder;
use std::thread::JoinHandle;

use antt_elab::session::Archive;
use antt_elab::session::FileBelow;
use antt_elab::session::Lent;
use antt_text::checksum::Xxh64;
use antt_text::hash::Sha256;
use antt_text::show::first_name;

use crate::floors::Floors;
use crate::pieces::homes;
use crate::pieces::homes::Homes;
use crate::shares;
use crate::shares::SHARE;

/// Of the checksum, and of the length after it. Both are in hexadecimal.
const NUMBER_LENGTH: usize = 16;
const HASH_LENGTH: usize = 32;
const BLOCK: usize = 1 << 12;

/// A part up to this length is read at once, since antt would read it in several pieces.
const SMALL: usize = 1 << 17;

fn checksum(pieces: &[&[u8]]) -> u64 {
    let mut sum = Xxh64::new();
    pieces.iter().for_each(|piece| sum.update(piece));
    sum.finish()
}

fn in_hexadecimal(number: u64) -> String {
    format!("{number:0NUMBER_LENGTH$x}")
}

/// By module.
pub(crate) type Parts<'a> = BTreeMap<String, Part<'a>>;

pub(crate) enum Part<'a> {
    Written(Vec<u8>),
    /// This range of an earlier interface's parts.
    PassedOn(&'a Interface, Range<usize>),
}

impl Part<'_> {
    fn len(&self) -> usize {
        match self {
            Part::Written(bytes) => bytes.len(),
            Part::PassedOn(_, place) => place.len(),
        }
    }

    /// If that fails, the earlier interface counts as damaged.
    fn move_to(self, to: &mut [u8]) {
        match self {
            Part::Written(bytes) => to.copy_from_slice(&bytes),
            Part::PassedOn(from, place) => _ = from.reader(place).read_exact(to),
        }
    }
}

/// `homes` is encoded. `records` gives what comes before the interface, from its hash.
pub(crate) fn encode_interface(
    parts: Parts<'_>,
    (floors, homes): (&Floors, &str),
    records: impl Fn(&[u8]) -> Vec<u8>,
) -> Vec<u8> {
    let mut head = (floors.encode() + homes + "\0").into_bytes();
    head.extend((parts.len() as u64).to_le_bytes());
    for (module, part) in &parts {
        head.extend((module.len() as u64).to_le_bytes());
        head.extend(module.as_bytes());
        head.extend((part.len() as u64).to_le_bytes());
    }

    // The parts go straight to their final place, since any hash gives records of one length.
    let length = parts.values().map(|part| part.len()).sum::<usize>();
    let mut sums = vec![[0; 8]; length.div_ceil(BLOCK)];
    let start = records(&[0; HASH_LENGTH]).len() + 2 * NUMBER_LENGTH + head.len() + 8 * sums.len();
    let mut all = vec![0; start + length + HASH_LENGTH];
    let (body, last) = all[start..].split_at_mut(length);
    move_parts(parts, body);

    let mut hashes = vec![[0; HASH_LENGTH]; length.div_ceil(SHARE)];
    let wanted = sums.chunks_mut(SHARE / BLOCK).zip(&mut hashes);
    shares::for_each(body.chunks(SHARE).zip(wanted), |(share, (sums, hash))| {
        for (block, sum) in share.chunks(BLOCK).zip(sums) {
            *sum = checksum(&[block]).to_le_bytes();
        }
        *hash = Sha256::digest(share).0;
    });
    head.extend(sums.as_flattened());

    let mut hash = Sha256::new();
    hash.bytes(&head);
    hash.bytes(hashes.as_flattened());
    let (hash, head_length) = (hash.finish().0, in_hexadecimal(head.len() as u64));
    last.copy_from_slice(&hash);

    let sum = in_hexadecimal(checksum(&[head_length.as_bytes(), &head, &hash]));
    let before = [records(&hash), sum.into(), head_length.into(), head];
    all.splice(..start, before.concat());
    all
}

/// Each is freed once it is copied.
fn move_parts(parts: Parts<'_>, mut to: &mut [u8]) {
    let mut moves = Vec::new();
    for part in parts.into_values() {
        let (first, rest) = to.split_at_mut(part.len());
        moves.push((first, part));
        to = rest;
    }
    shares::for_each(moves.into_iter(), |(to, part)| part.move_to(to));
}

/// Where an interface's bytes are.
pub(crate) trait Bytes: Sync {
    fn length(&self) -> usize;

    /// Fills `to` from that position on.
    fn read(&self, to: &mut [u8], at: usize) -> io::Result<()>;
}

impl Bytes for &[u8] {
    fn length(&self) -> usize {
        self.len()
    }

    fn read(&self, to: &mut [u8], at: usize) -> io::Result<()> {
        let from = self.get(at..).and_then(|rest| rest.get(..to.len()));
        to.copy_from_slice(from.ok_or(io::ErrorKind::UnexpectedEof)?);
        Ok(())
    }
}

/// A range of a file.
pub(crate) struct Stored {
    file: File,
    start: u64,
    length: usize,
}

impl Stored {
    pub(crate) fn open(path: &str, start: u64, length: u64) -> Option<Stored> {
        let file = File::open(path).ok()?;
        let is_within = start.checked_add(length)? <= file.metadata().ok()?.len();
        let length = usize::try_from(length).ok()?;
        is_within.then_some(Stored {
            file,
            start,
            length,
        })
    }
}

impl Bytes for Stored {
    fn length(&self) -> usize {
        self.length
    }

    fn read(&self, to: &mut [u8], at: usize) -> io::Result<()> {
        self.file.read_exact_at(to, self.start + at as u64)
    }
}

/// All of an interface but its floors, homes and parts.
pub(crate) struct Head {
    /// Where each module's part is among the parts.
    places: BTreeMap<String, Range<usize>>,
    /// Where the parts are in the interface.
    body: Range<usize>,
    sums: Vec<[u8; 8]>,
    hash: [u8; HASH_LENGTH],
}

impl Head {
    /// Its checksum has to be `expected`, if that is given.
    pub(crate) fn read(
        bytes: &impl Bytes,
        expected: Option<&[u8]>,
    ) -> Option<(Head, Floors, Homes)> {
        let (mut numbers, mut hash) = ([0; 2 * NUMBER_LENGTH], [0; HASH_LENGTH]);
        let end = bytes.length().checked_sub(HASH_LENGTH)?;
        bytes.read(&mut numbers, 0).ok()?;
        bytes.read(&mut hash, end).ok()?;

