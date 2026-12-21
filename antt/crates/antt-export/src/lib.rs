// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session's kernel holds, written out for checkers outside antt
//! (`docs/export-format.md`).
//!
//! antt hashes every item, outside the kernel (`antt_text::digest::Hashed`: `iface_hash`, `body_hash`,
//! `data_hash`, `record_hash`). Each digest is the SHA-256 of a MESSAGE: a
//! tagged, self-delimiting encoding of the item's terms as the kernel shares them. This crate
//! writes those messages out, so that a reader can hash each as it stands, compare it with
//! that digest, and then decode it.
//!
//! | module | what it is | is it believed? |
//! |---|---|---|
//! | [`lister`] | which items there are, each one's kind, name, admission and digests, whether the trust report is clean, and which native extensions are enabled: read off the kernel's public API, the digests asked of `antt_text::digest` | YES, but for the kind and a declaration's name, which a reader checks through the message. No reader of a file can check most of the rest; `tests/asks_the_kernel.rs` holds the items to the kernel, and `tests/command.rs` the extensions' names to the items. It is kept small enough to read |
