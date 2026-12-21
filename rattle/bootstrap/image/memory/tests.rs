// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares each function with a loop over bytes, at every short length and around each boundary.

use super::*;

const ROOM: usize = 3 * LONG;

fn lengths() -> impl Iterator<Item = usize> {
    (0..300).chain(LONG - 70..LONG + 70)
}

fn pattern() -> Vec<u8> {
    (0..ROOM).map(|it| (it * 31 + it / 251) as u8).collect()
}

#[test]
fn copies() {
    let from = pattern();
    for len in lengths() {
        for (source, target) in [(0, 0), (1, 7), (15, 3), (33, 64)] {
            let (mut got, mut want) = (vec![0xaa; ROOM], vec![0xaa; ROOM]);
            unsafe { memcpy(got.as_mut_ptr().add(target), from.as_ptr().add(source), len) };
            (0..len).for_each(|it| want[target + it] = from[source + it]);
            assert!(got == want, "{len} {source} {target}");
        }
    }
}

#[test]
fn moves() {
    let before = pattern();
    for len in lengths() {
        for distance in (0..140).chain([len.saturating_sub(1), len, len + 1]) {
            for (source, target) in [(5, 5 + distance), (5 + distance, 5)] {
                let (mut got, mut want) = (before.clone(), before.clone());
                let start = got.as_mut_ptr();
                unsafe { memmove(start.add(target), start.add(source), len) };
