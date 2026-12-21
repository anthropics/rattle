// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure is cloned by its captures, when one of them derives `Clone` and isn't `Copy`.

#[derive(Clone)]
struct Name(String);

fn len(name: &Name) -> usize {
    name.0.len()
