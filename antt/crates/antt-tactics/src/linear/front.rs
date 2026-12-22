






                        *over = &*over + &its;
                    (k, *over) = (&k - &stays, &*over - &stays);
                    a.clear();
                    bits.max(k.bits()),
                    clash.push((i, -work.times(own, &k)?));
                    false => (y_root, x_root, -by),
                    first.min(*x),
                    from.push(i);
                    group = if group == vars { its } else { group };
                    if let Some(over) = over.get_mut(self.of[*x].0) {
                    k.is_zero() || !row.eq && k.is_pos()
                    let (a, eq) = (std::mem::take(&mut a), row.eq);
                    let its = root(&mut tied, at).0;
                    let its = work.times(k, its)?;
                    let own = at(&all[i].a, x).expect("it is named");
                    let stays = k.clone().max(over.clone());
                    more = &more + &work.times(k, &Int::from(by))?;
                    named + usize::from(row.a.len() > 1),
                    over.get_mut(self.of[x].0),
                    plain && self.of[x].1 == 0 && k.is_neg(),
                    rows.push(Constraint { c, a, eq });
                    sum[*x] = &sum[*x] + &its;
                    sum[toward] = &sum[toward] + &k;
                    tied[its].0 = group;
                    tied_only && row.eq && class[at].1 > 1,
                    true => (x_root, y_root, by),
                    |&(x, more): &(usize, i128)| at.get(x).unwrap_or(&Int::ZERO) + &Int::from(more);
                    }
                (&row.c + more).signum()
                (claim.a.iter_mut()).for_each(|it| it.0 = self.least[it.0]);
                ) {
                );
                *fact = (self.from.get(*fact)).map_or(*fact + all.len() - given, |it| *it);
                // (what is left over may stay where it is)
                [(x, k), (y, l)] if k.bits() == 1 && (k + l).is_zero() => (*x, *y, k),
                [(x, k)] if k.bits() == 1 => (*x, vars, k),
                _ => continue,
                a = collected(a);
                a.extend(named.map(|(x, k)| (of[*x].0, k.clone())));
                claim.a.sort_unstable_by_key(|it| it.0);
                class[over] = (least.min(class[over].0), class[over].1 + class[under].1);
                for (x, its) in all.get(*fact).iter().flat_map(|it| &it.a) {
                if !k.is_zero() {
                if at != vars {
                if by != 0 {
                if holds(&c) && a.iter().all(|it| holds(&it.1)) {
                if let (Some(over), true) = (
                joins.push((i, [x, y]));
                least[it.0] = x;
                let (at, by) = of[*x];
                let (bits, tied_only, named, first) = rank[at];
                let (c, holds) = (&row.c + &more, |k: &Int| {
                let mut k = std::mem::replace(&mut sum[x], Int::ZERO);
                let named = row.a.iter().filter(|it| of[it.0].0 != NONE);
                let value =
                match y_root == vars || x_root != vars && class[x_root].1 <= class[y_root].1 {
                rank[at] = (
                return Ok(Answer::Values(self.of.iter().map(value).collect()));
                row.c.signum()
                todo.push((y, i));
                up[under] = (over, by);
                way.push((y, x, i));
                work.pay((8 + row.c.words() / 8 + 4 * row.a.len()) as u64)?;
                }
                }
                }
                }
                }
                }
                } else {
                });
                };
            (at, more - class[at].0)
            (sum.iter_mut().chain(&mut over)).for_each(|it| *it = Int::ZERO);
            (vec![(0, true, 0, NONE); vars + 1], alone(), Vec::new());
            *group = root(&mut tied, *group).0;
            .enumerate()
            .filter(|it| it.1.eq && it.1.c.bits() < 96)
            .iter()
            Answer::Refuted(it) => it,
            Answer::Stopped => return Ok(answer),
            Answer::Values(at) => {
            block.clash = collected(clash);
            constants.push((more, group));
            first[x] = next.len() - 1;
            for &(x, toward, i) in way.iter().rev() {
            for &(y, i, _) in all.filter(|it| it.1 != by) {
            for (claim, _) in &mut block.claims {
            for (fact, k) in &mut clash {
            for (x, k) in &row.a {
            from,
            if it.0 != NONE && it.1 == 0 {
            if live[group] {
            if under != over && (over != vars || least >= 0) {
            it.0 = place[it.0];
            joins,
            least,
            let ((x_root, x_more), (y_root, y_more)) = (root(&mut up, x), root(&mut up, y));
            let (at, more) = root(&mut up, x);
            let (mut more, mut group) = (Int::ZERO, vars);
            let (under, over, by) =
            let (x, y, k) = match &row.a[..] {
            let all = std::iter::successors(next.get(first[x]), |it| next.get(it.2));
            let by = y_more - x_more - (&row.c * k).to_i128().expect("it is short");
            let least = class[under].0 + by;
            let mut clash = std::mem::take(&mut block.clash);
            let plain = clash.iter().all(|it| it.0 < given);
            let sign = if more.is_zero() {
            live[*group] |= sign < 0 || row.eq && sign > 0;
            next.push((y, i, first[x]));
            of,
            rows,
            Vec::from_iter((0..vars).filter(|&x| rank[x].3 != NONE && live[root(&mut tied, x).0]));
            work.pay((way.len() + 4 * block.clash.len()) as u64)?;
            work.pay(2 + 3 * row.a.len() as u64)?;
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else {
            };
            };
        (more, at) = (more + up[at].1, up[at].0);
        (on, left) = (next, left - by);
        (roots.iter().enumerate()).for_each(|(k, &x)| place[x] = k);
        // (each joined variable with the equation that leads toward the least of its class, those farthest from it last)
        // (of each class: its longest coefficient, whether it joins several that only equations name, how often rows name it beside another, and its first variable;
        // (of each root: the least difference in its class, and its size)
        // (of each variable its coefficient in a sum; of each new one, what is left over)
        // and the classes that rows tie)
        for (i, (row, (more, group))) in all.iter().zip(constants).enumerate() {
        for (i, row) in all
        for (row, (more, group)) in all.iter().zip(&mut constants) {
        for (x, it) in of.iter_mut().enumerate() {
        for (x, y, i) in (self.joins.iter()).flat_map(|&(i, [x, y])| [(x, y, i), (y, x, i)]) {
        for block in &mut blocks {
        for row in all {
        let (mut first, mut next) = (vec![NONE; vars + 1], Vec::new());
        let (mut place, mut least) = (vec![NONE; vars + 1], vec![0; roots.len()]);
        let (mut rank, mut tied, mut constants) =
        let (mut rows, mut from, mut a) = (Vec::new(), Vec::new(), Vec::new());
        let (mut sum, mut over) = (vec![Int::ZERO; vars + 1], vec![Int::ZERO; self.least.len()]);
        let (mut up, mut class, mut joins) = (alone(), vec![(0, 1); vars + 1], Vec::new());
        let (next, by) = std::mem::replace(&mut up[on], (at, left));
        let (vars, mut way) = (self.of.len(), Vec::new());
        let alone = || Vec::from_iter((0..=vars).map(|x| (x, 0)));
        let given = all.len();
        let lowered = |x| {
        let mut live = vec![false; vars + 1];
        let mut of = Vec::from_iter((0..vars).map(lowered));
        let mut roots =
        let mut todo = Vec::from_iter(self.least.iter().chain([&vars]).map(|&x| (x, NONE)));
        let Refutation { given, mut blocks } = match answer {
        Ok(Answer::Refuted(Refutation { given, blocks }))
        Ok(Front {
        roots.sort_unstable_by_key(|&x| rank[x]);
        while let Some((x, by)) = todo.pop() {
        work.pay((vars + 4 * all.len()) as u64)?;
        {
        }
        }
        }
        }
        }
        }
        }
        }
        })
        };
        };
    (at, more)
    // (all on the way now hang on the root itself)
    /// of each given variable: the new one, unless it has none, and what is to be added
    /// of each new variable, the least of those that it stands for
    /// of each row, the given one
    /// The answer to the question as it was given.
    /// the equations by which variables were joined, each with its two; the place after the last variable stands for 0
    from: Vec<usize>,
    joins: Vec<(usize, [usize; 2])>,
    let (mut at, mut more) = (x, 0);
    let (mut on, mut left) = (x, more);
    of: Vec<(usize, i128)>,
    pub fn back(&self, all: &[Constraint], answer: Answer, work: &mut Work) -> Go<Answer> {
    pub fn of(all: &[Constraint], vars: usize, work: &mut Work) -> Go<Front> {
    pub least: Vec<usize>,
    pub rows: Vec<Constraint>,
    while on != at {
    while up[at].0 != at {
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and that equations alone name, then that which most rows name beside another.
//! the variables are put in order. The last is made least first: that with the longest coefficient, then one that stands for several
//! What is done before the search: variables that differ by a constant become one, rows that have no part in what fails are dropped, and
/// The question over fewer variables.
/// The root of the variable's class, and by how much the variable is greater.
const NONE: usize = usize::MAX;
fn root(up: &mut [(usize, i128)], x: usize) -> (usize, i128) {
impl Front {
pub struct Front {
use crate::int::Int;
use super::tableau::{Go, Work, at, collected};
use super::{Answer, Constraint, Refutation};
}
}
}
