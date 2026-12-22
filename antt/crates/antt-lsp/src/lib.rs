




    deny(clippy::print_stderr, clippy::print_stdout, clippy::dbg_macro)
    not(test),
#![cfg_attr(
#![forbid(unsafe_code)]
#[cfg(test)]
)]
// (these macros panic when a write fails: a line for standard error goes through `server::log`)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (3.17) rather than through a protocol-types crate: the server answers seven message kinds, each
//! (`docs/tooling.md`, "Dependencies"). Single-threaded: one message at a time, analysis
//! [`antt_ide::FrontEnd`] the binary hands in (the surface language's and the core text
//! `antt lsp`: the Language Server Protocol over stdio (`docs/tooling.md`). This crate is the
//! and change (and again, with a note, when a file the analysis read has changed on disk),
//! and token encoding — and knows nothing about antt's languages: every answer comes from an
//! format's). What it serves: document sync (full text), diagnostics published after each open
//! inline — adequate for the file sizes antt has and the simplest thing that is correct.
//! literal mirrors the specification text, and the editor is the conformance test
//! Messages are built and read as `serde_json::Value`s against the specification's JSON shapes
//! protocol side only — message framing, the request loop, the open-document store, position
//! Requests it does not know get `MethodNotFound`; notifications it does not know are ignored, as
//! semantic tokens (full), hover, go-to-definition, whole-document formatting, shutdown/exit.
//! the protocol asks.
mod framing;
mod position;
mod tests;
pub mod info;
pub mod server;
pub use framing::{read_message, write_message};
pub use position::LineIndex;
pub use server::{Server, run};
