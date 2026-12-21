// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A builder of terms over a session.

pub(crate) use crate::common::{self, Words};
pub use crate::judged::{Decides, judged};
pub use antt_terms::globals::Globals;
pub use antt_terms::level::Level;
pub use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
use antt_terms::{globals::ItemRef, trace::ReadKind, trace::Trace};

pub trait Reads {
    fn contains(&self, item: ItemRef, kind: ReadKind) -> bool;
}

impl Reads for Trace {
    fn contains(&self, item: ItemRef, kind: ReadKind) -> bool {
        (self.reads.iter()).any(|it| it.item() == item && it.kind == kind)
    }
}

pub struct B {
    pub g: Globals,
}

pub const LIMITS: antt_terms::store::Limits =
    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);

pub fn globals() -> Globals {
    judged(Globals::with_limits(LIMITS))
}

impl B {
    pub fn new() -> B {
        B { g: globals() }
    }
    /// How many definitions, data declarations and records the session holds.
    pub fn held(&self) -> [usize; 3] {
        let g = &self.g;
        [
            g.defs().iter().flatten().count(),
            g.datas().iter().flatten().count(),
            g.records().iter().flatten().count(),
        ]
    }
    /// How many ids of each kind are spent: issued to a candidate that was refused, abandoned or
    /// withdrawn. Each keeps an empty row, and is not issued again.
    pub fn spent(&self) -> [usize; 3] {
        let (g, held) = (&self.g, self.held());
        [
            g.defs().len() - held[0],
