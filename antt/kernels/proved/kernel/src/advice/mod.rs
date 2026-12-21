// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Strategy, limits and bookkeeping. The proof assumes nothing of what these functions answer, so they are any safe Rust.
//! They make, keep and hand back no tree, and what one answers depends on its arguments alone, unless it takes `&mut Advice`.
use crate::prelude::*;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

pub mod check;
pub mod code;
pub mod cof;
pub mod conv;
pub mod data;
pub mod door;
pub mod eval;
pub mod kan;
pub mod native;

#[derive(Default)]
pub struct Advice {
    /// the work of this task, its limit, and the work at which the innermost trial is cut short
    pub spent: u64,
    pub most: u64,
    pub until: u64,
    /// the lowest address of the stack that may be used
    pub floor: usize,
    pub door: door::State,
    pub cof: cof::State,
    pub eval: eval::State,
    pub code: code::State,
    pub kan: kan::State,
    pub native: native::State,
    pub conv: conv::State,
    pub check: check::State,
}

/// A table by words or their hashes. It forgets by count alone, so that steps do not turn on addresses.
#[derive(Default)]
pub struct Jotter<X>(HashMap<u64, X, BuildHasherDefault<Spread>>);

#[derive(Default)]
struct Spread(u64);

impl Hasher for Spread {
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, key: u64) {
        self.0 = key
    }
    fn finish(&self) -> u64 {
        let p = u128::from(self.0) * 0x9E37_79B9_7F4A_7C15;
        p as u64 ^ (p >> 64) as u64
    }
}

impl<X: Copy> Jotter<X> {
    #[inline(always)]
    pub fn get(&self, key: u64) -> Option<X> {
        self.0.get(&key).copied()
    }

    pub fn replace(&mut self, key: u64, x: X) -> Option<X> {
        if self.0.len() >= 1 << 20 {
            self.0.clear();
        }
        self.0.insert(key, x)
    }

    pub fn clear(&mut self) {
        if !self.0.is_empty() {
            self.0.clear();
            self.0.shrink_to(400);
        }
    }
}

/// What unwinds.
#[derive(Debug)]
pub enum Stop {
    No(u8),
    /// as wire.md numbers them
    Limit(u8),
}

pub const KINDS: &[&str] = &[
    "AnnotationMismatch",
    "BoundaryMismatch",
    "CannotInfer",
    "CofibrationNotEntailed",
    "ConstructorArity",
    "DuplicateDefinition",
    "ExpectedCofibration",
    "ExpectedComposite",
    "ExpectedDataType",
    "ExpectedDimension",
    "ExpectedFunction",
    "ExpectedPath",
    "ExpectedRecord",
    "ExpectedType",
    "ExpectedVType",
    "ExtBoundaryScope",
    "FieldMismatch",
    "IllSorted",
    "IndexMismatch",
    "InvalidLiteral",
    "InvalidRecordType",
    "InvalidSeal",
    "InvalidSignature",
    "LevelArity",
    "LevelScope",
    "LevelTooLarge",
    "NotKan",
    "TypeMismatch",
    "UnboundVariable",
    "UnknownData",
    "UnknownDefinition",
    "UnknownField",
    "Internal",
