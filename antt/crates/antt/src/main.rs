



    antt_cli::run(None)
#![forbid(unsafe_code)]
#[global_allocator]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt`, with the judge as its kernel. `antt-cli` has the commands.
/// (asking made run time depend on the node's memory
/// allocates through whatever its host installs.
/// built so that it does not ask the kernel for transparent huge pages
/// fragmentation by an order of magnitude). A property of this binary, not of the kernel, which
/// The process allocator: mimalloc, measured against glibc's on bench/,
fn main() -> std::process::ExitCode {
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
}
