// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names for digests of terms within one session.

use antt_terms::syntax::DefId;

/// What a term refers to, written by its number.
pub(crate) struct ByNumber;

impl antt_text::digest::RefNames for ByNumber {
    fn def_name(&self, d: DefId) -> std::sync::Arc<str> {
        d.0.to_string().into()
    }
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
        format!("{}.{}", s.data.0, s.sort).into()
