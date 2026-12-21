


    Vec<Option<ImplicitBinder>>,
    Vec<Option<super::determined::How>>,
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The implicit places of a type former.
/// A type former's implicit structure as a global: its skeleton (parameters, then a data type's
/// determined (spec §4.11).
/// indices — `Some` at an implicit position) and, per position, how an implicit one is
pub(crate) type FormerSkeleton = (
use crate::ast::ImplicitBinder;
