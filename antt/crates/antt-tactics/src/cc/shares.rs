// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds on what is computed, and how often each was met.

use crate::no::Part;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Bound {
    OneForm,
    ALaterType,
    FormsInBetween,
    NormalForms,
    ConstructorsPutIn,
    KernelsLook,
    Sides,
    StepsOfLaws,
}

const ALL: [(&str, u64); 8] = [
    ("OneForm", 50_000),
    ("ALaterType", 10_000),
    ("FormsInBetween", 550_000),
    ("NormalForms", 1_000_000),
    ("ConstructorsPutIn", 250_000),
    ("KernelsLook", 1_000_000),
    ("Sides", 500_000),
    ("StepsOfLaws", 250_000),
];

/// The share of each kind of computing in the first, short try.
pub const SMALL: u64 = 10_000;

impl Bound {
    pub fn most(self) -> u64 {
        ALL[self as usize].1
    }
}

#[derive(Clone, Default)]
pub struct Shares {
    spent: [u64; 8],
    met: [u32; 8],
    /// the shares are those of the short try, and one of them has run out
    pub small: bool,
    pub ran_out: bool,
    /// the steps of one evaluation, where cheap ones come first, and whether one has taken more
    pub patience: Option<u64>,
    pub lost_patience: bool,
    /// the cheap means are over
    pub reads_long_types: bool,
    given_anew: bool,
    types_in_vain: u32,
}

impl Shares {
    /// The three kinds of computing begin anew.
    pub fn anew(&mut self, small: bool) {
        for it in [
            Bound::FormsInBetween,
            Bound::NormalForms,
            Bound::ConstructorsPutIn,
        ] {
            self.spent[it as usize] = 0;
        }
        self.small = small;
    }

    pub fn left(&self, it: Bound) -> u64 {
        use Bound::*;
        let small = self.small && matches!(it, FormsInBetween | NormalForms | ConstructorsPutIn);
        let most = if small { SMALL } else { it.most() };
        most.saturating_sub(self.spent[it as usize])
    }
