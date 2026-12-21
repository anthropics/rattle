// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's own tactics. They get what a plug-in's tactic gets: `tests/calls.rs` compiles these files as a crate of its own,
//! so all that they name of the rest is public.

pub(crate) mod fields;
pub(crate) mod iff;
pub(crate) mod int;
pub(crate) mod linear;
pub(crate) mod rules;

pub(crate) mod assumption;
pub(crate) mod cc;
pub(crate) mod grind;
pub(crate) mod grw;
pub(crate) mod hlevel;
pub(crate) mod omega;
pub(crate) mod reify;
pub(crate) mod rw;
pub(crate) mod search;
pub(crate) mod simp;

use crate::{Given, Made, Res, Tc};

// (each tactic's public entry runs in `Tc::by_spelling`)
macro_rules! by_spelling {
