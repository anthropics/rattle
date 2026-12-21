



                    .number(*least)
                    .number(*most)
                    .number(*most);
                    .words(" for written levels");
                    .words(" here, and the kernel takes none above ")
                to.words("a universe level beyond the kernel's bound of ")
                to.words("antt infers a universe level of at least ")
            Finding::BeyondTheBoundForWrittenLevels { most } => {
            Finding::InferredBeyondTheBound { least, most } => {
            }
            }
        match self {
        }
    /// A level that the text leaves to antt comes out at `least` or more, which is above `most`, the kernel's bound.
    /// A written level, or a part of one, comes out above `most`, the kernel's bound for written levels.
    BeyondTheBoundForWrittenLevels = "level-beyond-the-bound-for-written-levels" { most: u64 },
    fn word(&self, to: &mut Wording) {
    InferredBeyondTheBound = "inferred-level-beyond-the-bound" { least: u64, most: u64 },
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `LevelTooLarge`: a universe level, written or inferred, is beyond the kernel's bound.
/// What is found.
impl Worded for Finding {
pub enum Finding in LevelTooLarge {
shaped! {
use super::{Worded, Wording};
}
}
}
