// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is done before the search: variables that differ by a constant become one, rows that have no part in what fails are dropped, and
//! the variables are put in order. The last is made least first: that with the longest coefficient, then one that stands for several
//! and that equations alone name, then that which most rows name beside another.

use super::tableau::{Go, Work, at, collected};
use super::{Answer, Constraint, Refutation};
use crate::int::Int;

const NONE: usize = usize::MAX;

/// The question over fewer variables.
pub struct Front {
    pub rows: Vec<Constraint>,
    /// of each row, the given one
    from: Vec<usize>,
    /// of each new variable, the least of those that it stands for
    pub least: Vec<usize>,
    /// of each given variable: the new one, unless it has none, and what is to be added
    of: Vec<(usize, i128)>,
    /// the equations by which variables were joined, each with its two; the place after the last variable stands for 0
    joins: Vec<(usize, [usize; 2])>,
}

/// The root of the variable's class, and by how much the variable is greater.
fn root(up: &mut [(usize, i128)], x: usize) -> (usize, i128) {
    let (mut at, mut more) = (x, 0);
    while up[at].0 != at {
        (more, at) = (more + up[at].1, up[at].0);
    }
    // (all on the way now hang on the root itself)
    let (mut on, mut left) = (x, more);
    while on != at {
        let (next, by) = std::mem::replace(&mut up[on], (at, left));
        (on, left) = (next, left - by);
    }
    (at, more)
}

impl Front {
    pub fn of(all: &[Constraint], vars: usize, work: &mut Work) -> Go<Front> {
        let alone = || Vec::from_iter((0..=vars).map(|x| (x, 0)));
        // (of each root: the least difference in its class, and its size)
        let (mut up, mut class, mut joins) = (alone(), vec![(0, 1); vars + 1], Vec::new());
        work.pay((vars + 4 * all.len()) as u64)?;
        for (i, row) in all
            .iter()
            .enumerate()
            .filter(|it| it.1.eq && it.1.c.bits() < 96)
        {
            let (x, y, k) = match &row.a[..] {
                [(x, k)] if k.bits() == 1 => (*x, vars, k),
                [(x, k), (y, l)] if k.bits() == 1 && (k + l).is_zero() => (*x, *y, k),
                _ => continue,
            };
            let ((x_root, x_more), (y_root, y_more)) = (root(&mut up, x), root(&mut up, y));
            let by = y_more - x_more - (&row.c * k).to_i128().expect("it is short");
            let (under, over, by) =
                match y_root == vars || x_root != vars && class[x_root].1 <= class[y_root].1 {
                    true => (x_root, y_root, by),
                    false => (y_root, x_root, -by),
                };
            let least = class[under].0 + by;
            if under != over && (over != vars || least >= 0) {
                class[over] = (least.min(class[over].0), class[over].1 + class[under].1);
                up[under] = (over, by);
                joins.push((i, [x, y]));
            }
        }
        let lowered = |x| {
            let (at, more) = root(&mut up, x);
            (at, more - class[at].0)
        };
        let mut of = Vec::from_iter((0..vars).map(lowered));
        // (of each class: its longest coefficient, whether it joins several that only equations name, how often rows name it beside another, and its first variable;
        // and the classes that rows tie)
        let (mut rank, mut tied, mut constants) =
            (vec![(0, true, 0, NONE); vars + 1], alone(), Vec::new());
        for row in all {
            work.pay(2 + 3 * row.a.len() as u64)?;
            let (mut more, mut group) = (Int::ZERO, vars);
            for (x, k) in &row.a {
                let (at, by) = of[*x];
                let (bits, tied_only, named, first) = rank[at];
                rank[at] = (
                    bits.max(k.bits()),
                    tied_only && row.eq && class[at].1 > 1,
                    named + usize::from(row.a.len() > 1),
                    first.min(*x),
                );
                if by != 0 {
                    more = &more + &work.times(k, &Int::from(by))?;
                }
                if at != vars {
                    let its = root(&mut tied, at).0;
                    group = if group == vars { its } else { group };
                    tied[its].0 = group;
                }
            }
            constants.push((more, group));
        }
        let mut live = vec![false; vars + 1];
        for (row, (more, group)) in all.iter().zip(&mut constants) {
            let sign = if more.is_zero() {
                row.c.signum()
            } else {
                (&row.c + more).signum()
            };
            *group = root(&mut tied, *group).0;
