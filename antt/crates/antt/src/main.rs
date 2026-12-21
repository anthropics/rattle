// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt`, with the judge as its kernel. `antt-cli` has the commands.

#![forbid(unsafe_code)]

/// The process allocator: mimalloc, measured against glibc's on bench/,
/// built so that it does not ask the kernel for transparent huge pages
