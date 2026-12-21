// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The whole path of a name of another module, for a name that the file can write in no other way.

pub(super) struct WholePaths {
    /// what the file's own scope covers
    own_scope: crate::message::OwnScope,
}

impl WholePaths {
    pub(super) fn of(
        req: &super::Request<'_>,
        toks: &crate::token::Tokens,
        cst: &crate::cst::Cst,
        mounts: &antt_text::show::Mounts,
    ) -> Self {
