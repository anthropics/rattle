// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `==` infers one array's types from the other's, even if the crate compares an array with a type of its own.

struct Vacant;

impl PartialEq<Vacant> for [Option<char>; 2] {
    fn eq(&self, _: &Vacant) -> bool {
        self[0].is_none() && self[1].is_none()
    }
