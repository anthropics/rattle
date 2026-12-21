



        "a name only so far: it binds no type and computes nothing (planned: lists with a native spine)"
        "list"
        &["nat"]
        true
    fn comes_with_antt(&self) -> bool {
    fn name(&self) -> &'static str {
    fn requires(&self) -> &'static [&'static str] {
    fn summary(&self) -> &'static str {
    }
    }
    }
    }
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `list` — lists with a native spine over kernel elements (the design note's §5.5: "native
//! natively on list literals; a length is a native natural, hence the requirement. So far: its identity.
//! structure, kernel elements" — the element type is a parameter native code never inspects).
//! Will bind a list type of a module of its own and compute length, append, reverse and map
/// The `list` extension.
impl NativeExtension for List {
pub struct List;
use antt_terms::native::NativeExtension;
}
