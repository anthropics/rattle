// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A proof, with what was taken for it. Notes go by that, since two entries may have one value.

use super::State;
use antt_values::{Cx, Name, Tm, Val};
use std::cell::Cell;
use std::rc::Rc;

#[derive(Clone, Copy)]
pub struct Proof {
    pub val: Val,
    pub by: By,
}

#[derive(Clone, Copy)]
pub enum By {
    /// it is shown as it reads back
    Value,
    /// by its place among the givens
    Given(usize),
    /// a hypothesis, by its level
    Variable(u32),
    /// by its place in `State::makings`
    Made(usize),
}

impl Proof {
    pub fn plain(val: Val) -> Proof {
        Proof { val, by: By::Value }
    }
}

/// What takes a rule's arguments. Its term is of the context in which the rule was fitted; a [`Making`] has the depth of that beside it.
#[derive(Clone, Copy)]
pub enum Head {
    /// a function; the given that it is, if it is one
    Function(Tm, Option<usize>),
    /// a term under one variable for each argument
    Body(Tm),
}

/// How a proof was made.
pub enum Making {
    /// each argument with its type; the givens that serve besides
    Applied((Head, u32), Vec<(Proof, Val)>, Vec<usize>),
    /// the function whose body, of this type, stands in the context under its binder
    Under(Cx, Name, Proof, Val),
    Field(Proof, Vec<Name>),
    /// a listed constant that closes a premise, and its `Fact::fitted`
