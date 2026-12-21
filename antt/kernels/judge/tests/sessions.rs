// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sessions of frames, each with the answer that is due (tests/sessions.txt).

use antt_judge::Kernel;
use std::collections::HashMap;

fn number(r: &mut &[u8]) -> u64 {
    let end = r.iter().position(|&b| b < 128).expect("a number");
    let n = (r[..=end].iter().rev()).fold(0, |n, &b| n << 7 | u64::from(b & 127));
    *r = &r[end + 1..];
    n
}

/// The class, the kind or limit, and the reads.
fn words(answer: &[u8]) -> Vec<String> {
    let (class, r) = (usize::from(answer[0]), &mut &answer[1..]);
    let mut all = vec![["yes", "differ", "no", "limit"][class].to_string()];
    if class == 2 {
        let (kind, rest) = r[1..].split_at(r[0].into());
        all.push(String::from_utf8_lossy(kind).into());
        *r = rest;
    } else if class == 3 {
        all.push([(); 4].map(|()| number(r))[0].to_string());
    }
    (0..4).for_each(|_| _ = number(r));
    while !r.is_empty() {
        let (what, id) = (number(r), number(r));
        all.push(format!("{}.{id}.{}", what >> 2, what & 3));
    }
    all
}

fn sessions() {
