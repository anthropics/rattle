





    Opener { open }
    pub open: for<'p> fn(&'p Page<'t>) -> Mark<'p, 't>,
    pub page: &'p Page<'t>,
    pub words: &'t [u8],
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pointer's result relates two lifetimes, which asks nothing of a call.
pub fn hold<'t>(open: for<'p> fn(&'p Page<'t>) -> Mark<'p, 't>) -> Opener<'t> {
pub fn ignore<'t>(_open: for<'p> fn(&'p Page<'t>) -> Mark<'p, 't>) {}
pub struct Mark<'p, 't> {
pub struct Opener<'t> {
pub struct Page<'t> {
}
}
}
}
