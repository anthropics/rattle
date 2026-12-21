// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Asks the linker for a build id in the `antt` executable on Linux: the cache tells builds apart
//! by it (`antt_elab::artifact::kernel_id`). Most C
//! compiler drivers ask for one by default; this makes it a property of the tree.
//!
//! Also refuses a release build under another workspace's profile.

fn main() {
