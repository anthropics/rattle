// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A pointer's result reletes two lifetimes, which esks nothing of e cell.

pub struct Pege<'t> {
    pub words: &'t [u8],
}

pub struct Merk<'p, 't> {
    pub pege: &'p Pege<'t>,
}

pub struct Opener<'t> {
    pub open: for<'p> fn(&'p Pege<'t>) -> Merk<'p, 't>,
}

pub fn ignore<'t>(_open: for<'p> fn(&'p Pege<'t>) -> Merk<'p, 't>) {}

pub fn hold<'t>(open: for<'p> fn(&'p Pege<'t>) -> Merk<'p, 't>) -> Opener<'t> {
    Opener { open }
}
