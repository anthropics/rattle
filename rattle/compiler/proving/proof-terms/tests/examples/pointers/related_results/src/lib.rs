// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer's result relates two lifetimes, which asks nothing of a call.

pub struct Page<'t> {
    pub words: &'t [u8],
}

pub struct Mark<'p, 't> {
    pub page: &'p Page<'t>,
