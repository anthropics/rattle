





#![no_main]
#[global_allocator]
#[link(name = "rattle.imports", kind = "static", modifiers = "+verbatim")]
#[path = "antt.shims"]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// This object has `main`, and a table of the shims.
//! Gathers what the compiler calls. Stage 1 writes the two files that this names.
mod allocator;
mod memory;
mod shims;
static ALLOCATOR: allocator::Allocator = allocator::Allocator;
unsafe extern "C" {}
