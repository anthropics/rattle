










                            left.push(By::Given(*given));
                        if let (Head::Function(_, Some(given)), _) = head {
                        left.extend(args.iter().map(|it| it.0.by));
                        left.extend(besides.iter().map(|&k| By::Given(k)));
                        }
                    Making::Applied(head, args, besides) => {
                    Making::Constant(_, served) => served.set(true),
                    Making::Under(_, _, it, _) | Making::Field(it, _) => left.push(it.by),
                    }
                _ => {}
                By::Given(k) if !used.contains(&k) => used.push(k),
                By::Given(k) if k >= self.listed => left.push(self.origin(by)),
                By::Made(k) if seen.insert(k) => match &self.makings[k] {
                },
            _ => by,
            By::Given(k) if k >= self.listed => self.beside[k - self.listed].by,
            match by {
            }
        let (mut left, mut seen, mut used) = (vec![proof], antt_values::Set::default(), Vec::new());
        let by = By::Made(self.makings.len() - 1);
        match by {
        Proof { val, by }
        Proof { val, by: By::Value }
        self.makings.push(making);
        used
        while let Some(by) = left.pop() {
        }
        }
    /// a function; the given that it is, if it is one
    /// a hypothesis, by its level
    /// a listed constant that closes a premise, and its `Fact::fitted`
    /// a term under one variable for each argument
    /// by its place among the givens
    /// by its place in `State::makings`
    /// each argument with its type; the givens that serve besides
    /// it is shown as it reads back
    /// Of a field or a made fact, how it was come by, which holds also once it is no longer at hand.
    /// one look at it took too long
    /// the entry of the lemma that made it
    /// the function whose body, of this type, stands in the context under its binder
    /// The listed terms that stand in the proof, or of which a field or a made fact does; each once. A listed constant in it is marked as having served.
    Applied((Head, u32), Vec<(Proof, Val)>, Vec<usize>),
    Body(Tm),
    Constant((Tm, u32), Rc<Cell<bool>>),
    Field(Proof, Vec<Name>),
    Function(Tm, Option<usize>),
    Given(usize),
    Made(usize),
    pub by: By,
    pub by: By,
    pub fn plain(val: Val) -> Proof {
    pub left_out: Cell<bool>,
    pub made_by: Option<usize>,
    pub val: Val,
    pub(super) fn keep(&mut self, val: Val, making: Making) -> Proof {
    pub(super) fn origin(&self, by: By) -> By {
    pub(super) fn used_by(&self, proof: By) -> Vec<usize> {
    Under(Cx, Name, Proof, Val),
    Value,
    Variable(u32),
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A proof, with what was taken for it. Notes go by that, since two entries may have one value.
/// How a proof was made.
/// Of a given that the list does not have: a field, or a fact that was made forward.
/// What takes a rule's arguments. Its term is of the context in which the rule was fitted; a [`Making`] has the depth of that beside it.
impl Proof {
impl State {
pub enum By {
pub enum Head {
pub enum Making {
pub struct Beside {
pub struct Proof {
use antt_values::{Cx, Name, Tm, Val};
use std::cell::Cell;
use std::rc::Rc;
use super::State;
}
}
}
}
}
}
}
