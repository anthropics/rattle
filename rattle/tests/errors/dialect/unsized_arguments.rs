// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `?Sized` parameter can't be a slice or text, and a plain mismatch isn't blamed on that.

struct Note {
    beats: u32,
}

trait Melody {
    fn beats(&self) -> u32;
}

impl Melody for [Note] {
    fn beats(&self) -> u32 {
        self.iter().map(|note| note.beats).sum()
    }
}

impl Melody for str {
    fn beats(&self) -> u32 {
        self.split(' ').count() as u32
    }
}

struct OnStand<Sheet> {
