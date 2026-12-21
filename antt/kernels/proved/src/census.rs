// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether items meet the premises of the theorems (`Cone` and `AxiomFree` in the proof). Not proved.
use crate::*;
use std::collections::HashSet;
use store::{aux, kid, len, tag};

type Met = HashSet<u64, std::hash::BuildHasherDefault<advice::cof::Mix>>;

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Census {
    /// how many parts of the session came on trust
    pub on_trust: usize,
    /// how many of the items the kernel does not have
    pub absent: usize,
    /// the definitions with no body among the items and all that they rest on, in order
    pub without_a_body: Vec<u32>,
}

impl Kernel {
    /// `items`: by table and id, as on the wire.
    pub fn census(&self, items: &[(u8, u32)]) -> Census {
        let Some(shared) = &self.0 else {
            let absent = items.len();
            return Census {
                absent,
                ..Census::default()
            };
