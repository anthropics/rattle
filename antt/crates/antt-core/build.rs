// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses a release build under another workspace's profile.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
