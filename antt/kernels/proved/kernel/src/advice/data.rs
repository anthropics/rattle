// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt's grammar of faces refuses beyond what the rules need (theory-data.md, S6 and 17.3).
use super::*;
use crate::decl;
use std::collections::HashSet;

fn shaped(it: bool) {
    if !it {
        refuse(INVALID_SIGNATURE)
    }
}

fn kids(t: T) -> impl Iterator<Item = T> {
    (0..len(t)).map(move |i| kid(t, i))
}

#[derive(Clone, Copy, PartialEq)]
enum Class {
    Term,
    Recursive,
    Dimension,
}

struct Walk<'a> {
    a: &'a mut Advice,
    id: u64,
    scope: Vec<Class>,
    seen: HashSet<(u64, usize)>,
}

impl Walk<'_> {
    fn class(&self, i: usize) -> Class {
        self.scope
            .len()
            .checked_sub(i + 1)
            .map_or(Class::Term, |k| self.scope[k])
    }

    /// Nothing of the declaration occurs, nor a recursive field.
    fn keeps_off(&mut self, t: T, under: usize) {
        stack(self.a);
        tick(self.a, 1);
        match tag(t) {
            BVAR => shaped(
                (aux(t) as usize)
                    .checked_sub(under)
                    .is_none_or(|i| self.class(i) != Class::Recursive),
            ),
            CON | DATA | PATHCON | ELIM | DATA1 | FCOE | TCOE => shaped(aux(t) / PAIR != self.id),
            _ => {}
        }
        if self.seen.insert((
            store::word(t),
            if closed(t) {
                0
            } else {
                under + self.scope.len()
            },
        )) {
            let first = match tag(t) {
                PI | LAMP => 1,
                LET => 2,
                BINDERS.. => 0,
                _ => usize::MAX,
            };
            kids(t)
                .enumerate()
                .for_each(|(i, k)| self.keeps_off(k, under + usize::from(i >= first)));
        }
    }

    fn is_dimension(&self, t: T) -> bool {
        matches!(tag(t), I0 | I1)
            || tag(t) == BVAR && self.class(aux(t) as usize) == Class::Dimension
    }

    fn externals(&mut self, ts: T) {
        for t in kids(ts) {
            shaped(
