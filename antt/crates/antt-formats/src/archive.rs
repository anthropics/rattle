// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An interface: the parts of all that a module and those below it show, in one file.

use crate::bytes::{Reader, put_bytes, put_str, put_uint};
use std::collections::BTreeMap;
use std::io::Read as _;

const MAGIC: &[u8] = b"antt-interface 2\n";

pub fn sum(bytes: &[u8]) -> [u8; 32] {
    let mut h = crate::hash::Sha256::new();
    h.bytes(bytes);
    h.finish().0
}

/// The file for `parts`, each under its module's name, as the build `kernel` writes it.
pub fn written(kernel: &str, root: &str, parts: &[(String, Vec<u8>)]) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    put_str(&mut out, kernel);
    put_str(&mut out, root);
    put_uint(&mut out, parts.len() as u64);
    for (module, bytes) in parts {
        put_str(&mut out, module);
        put_bytes(&mut out, bytes);
    }
    out.extend(sum(&out));
    out
}

/// Of the interface `all`, whichever build of antt wrote it: the module that it stands for, and its parts by module. It is held to its sum.
pub fn listed(all: &[u8]) -> Result<(String, BTreeMap<String, Vec<u8>>), String> {
    let (_, root, parts, _) = places(std::io::Cursor::new(all), all.len(), false)?;
    summed(all)?;
    let parts = parts.into_iter().map(|(name, at)| (name, all[at].to_vec()));
    Ok((root, parts.collect()))
}

pub const AGAIN: &str = "write it again with `antt interface`";

fn damaged<T>(_: T) -> String {
    format!("the interface is damaged: {AGAIN}")
}

pub fn summed(all: &[u8]) -> Result<(), String> {
    let holds = |(bytes, last): &(&[u8], &[u8; 32])| sum(bytes) == **last;
    (all.split_last_chunk().filter(holds).map(|_| ())).ok_or_else(|| damaged(()))
}

pub type Places = BTreeMap<String, std::ops::Range<usize>>;

/// Of a file of `length` bytes: the build that wrote it, its root, where its parts lie, and its sum. Of each part only the first lines are read.
