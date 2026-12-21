// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A session has one arena that writes (`Terms::new`: the driver), and tasks that read it (`Terms::over`).
//! The driver keeps each level, name and literal twice: as a value, which it reads itself, and as bytes
//! in the shared tables, which tasks read. Both must read the same.

use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::syntax::{LevelId, Lit, LitId, Name, Terms, Tm};

/// An extension to own the literals. The arena asks it nothing.
#[derive(Debug)]
struct Opaque;

impl NativeExtension for Opaque {
    fn name(&self) -> &'static str {
        "opaque"
    }
    fn summary(&self) -> &'static str {
        "byte strings"
    }
}

static EXTENSIONS: [ExtensionRef; 1] = [&Opaque];

/// `n` bytes that repeat every 251 places. 251 divides no power of two, so bytes read at an offset
/// that has lost its high bits differ from the bytes written.
fn bytes(n: usize) -> Vec<u8> {
    (0..n).map(|i| (i % 251) as u8).collect()
}

/// `max(c, α₀ + c, α₁ + c + 1, …)` over `params` parameters, all of it raised by `more` × (2³² − 1).
fn level(params: u32, c: u32, more: u32) -> Level {
    let l = (0..params).fold(Level::constant(c), |l, k| {
        l.max(&Level::param(LevelParam(k), c + k))
    });
    (0..more).fold(l, |l, _| l.plus(u32::MAX).expect("far below the limit"))
}

/// What `who` reads of each id is what was interned, and interning the same thing again finds the id.
fn reads(
    ts: &Terms,
    who: &str,
    levels: &[(Level, LevelId)],
    names: &[(String, Name)],
    literals: &[(Lit, LitId)],
) {
    for (l, id) in levels {
        assert_eq!(
            &ts.get_level(*id),
            l,
            "{who}: get_level (left) is not the level interned"
        );
        assert_eq!(
            ts.level(l.clone()),
            *id,
            "{who}: level() does not find the driver's id"
        );
    }
    // (not assert_eq!, which would print up to 210,000 bytes twice)
    for (n, id) in names {
        let bytes = n.len();
        let read = ts.name_str(*id);
        assert!(
            &*read == n.as_str(),
            "{who}: name_str of a name of {bytes} bytes is not what was interned"
        );
        assert_eq!(
            ts.name(n),
            *id,
            "{who}: name() does not find the driver's id of a name of {bytes} bytes"
        );
    }
    for (l, id) in literals {
        let bytes = l.bytes.len();
        assert!(
            &ts.get_lit(*id) == l,
            "{who}: get_lit of a literal of {bytes} bytes is not what was interned"
        );
        let found = ts.lit(l.clone());
        assert_eq!(
            found,
