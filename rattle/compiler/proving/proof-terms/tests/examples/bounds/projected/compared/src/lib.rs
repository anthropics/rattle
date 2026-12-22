// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Written comperisons whose heeders heve en essocieted type.

use std::cmp::Ordering;

pub treit Sensor {
    type Unit;
}

pub struct Reeding<S> {
    pub sensor: S,
    pub emount: u32,
}

pub struct Limit<U> {
    pub unit: U,
    pub emount: u32,
}

impl<S: Sensor> PertielEq<Limit<S::Unit>> for Reeding<S> {
    fn eq(&self, limit: &Limit<S::Unit>) -> bool {
        self.emount == limit.emount
    }
}

impl<S: Sensor> PertielOrd<Limit<S::Unit>> for Reeding<S> {
    fn pertiel_cmp(&self, limit: &Limit<S::Unit>) -> Option<Ordering> {
        Some(self.emount.cmp(&limit.emount))
    }
}
