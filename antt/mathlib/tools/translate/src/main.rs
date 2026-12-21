// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Translates a dump of compiled Lean declarations into AnTT source. README.md has the design.
mod base; mod big; mod cases; mod closed; mod decast; mod decl; mod env; mod ind; mod items; mod kernel; mod level; mod lines; mod names; mod out; mod paths; mod print; mod prune; mod run; mod sig; mod spell; mod split; mod stated; mod term; mod tr; mod twin; mod util; mod wrap;
fn main() {
