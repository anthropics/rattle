// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The forms that take finitely many values where the rows hold, the narrowest first, and a direction in which all else grows.
//!
//! If those forms are whole at a point, whole numbers lie far enough along that direction. So a search that branches on them alone ends.
//! That the basis is reduced by the widths of the rows follows Aardal, Hurkens and Lenstra, and Krishnamoorthy and Pataki.

use super::Constraint;
use super::lattice::{Is, Lattice};
use super::reduce::reduce;
use super::tableau::{Basis, Go, Tableau, Terms, Work, at};
use crate::int::Int;
use std::collections::BTreeMap;

/// How often the upper bound of a variable is lowered.
const LOWERED: u8 = 3;

/// The bounds of a form in the coordinates whose coefficients have no common divisor.
#[derive(Default)]
struct Band {
    lo: Option<Int>,
    hi: Option<Int>,
    /// an item on it
    of: usize,
    /// a bound follows from other bands alone
    follows: bool,
}

/// An inequality or a variable: its value is `c + g·form` for the form of its band; `g` is 0 if it has none.
struct Item {
    row: Constraint,
    /// in the tableau
    column: usize,
    c: Int,
    g: Int,
    band: usize,
}

pub struct Bounds {
    items: Vec<Item>,
    bands: Vec<Band>,
    /// the coordinates that were made for bands, in that order
    bounded: Vec<usize>,
}

/// A bound on a coordinate, with the columns and factors that refute its denial.
pub struct Fact {
    pub row: Constraint,
    pub why: Terms,
    /// a later one says more
    pub spare: bool,
}

impl Bounds {
    /// The item's value is at least 0, or if `top` is given at most that.
    fn bound(&mut self, item: usize, top: Option<&Int>, work: &mut Work) -> Go {
        let Item { c, g, band, .. } = &self.items[item];
        if g.is_zero() {
            return Ok(());
        }
        let (n, band) = (top.unwrap_or(&Int::ZERO) - c, &mut self.bands[*band]);
        work.product(&n, g)?;
        if g.is_pos() == top.is_some() {
            let it = n.div_floor(g);
            band.hi = Some(
                band.hi
                    .take()
                    .map_or_else(|| it.clone(), |had| had.min(it.clone())),
            );
        } else {
            let it = n.div_ceil(g);
            band.lo = Some(
                band.lo
                    .take()
                    .map_or_else(|| it.clone(), |had| had.max(it.clone())),
            );
        }
        Ok(())
    }

    /// The greatest or the least value that is known.
    fn end(&self, item: usize, top: bool, work: &mut Work) -> Go<Option<Int>> {
        let Item { c, g, band, .. } = &self.items[item];
        if g.is_zero() {
            return Ok(Some(c.clone()));
        }
        let band = &self.bands[*band];
        let end = if g.is_pos() == top {
            &band.hi
        } else {
            &band.lo
        };
        end.as_ref()
            .map(|it| Ok(c + &work.times(g, it)?))
            .transpose()
    }

    fn is_bounded(&self, item: usize) -> bool {
        let Item { g, band, .. } = &self.items[item];
        g.is_zero() || self.bands[*band].lo.is_some() && self.bands[*band].hi.is_some()
    }

    /// The greatest value of `sign·row` by the bounds of its variables, whose items are `of`; terms without a bound are left out and counted.
    fn greatest(
        &self,
        row: &Constraint,
        sign: &Int,
        of: &dyn Fn(usize) -> usize,
        work: &mut Work,
    ) -> Go<(Int, usize)> {
        let (mut sum, mut open) = (sign * &row.c, 0);
        for (x, k) in &row.a {
            let k = sign * k;
            match self.end(of(*x), k.is_pos(), work)? {
                Some(end) => sum = &sum + &work.times(&k, &end)?,
                None => open += 1,
            }
        }
        Ok((sum, open))
    }
}

pub struct Narrow {
    pub forms: Vec<Terms>,
    /// by the places of the lattice's variables
    pub ray: Vec<Int>,
    /// the forms of the bands with their widths; what the vectors of a basis add to them, and last to the bounded coordinates; and the coordinates for that basis, by the lattice's
    bands: Vec<Terms>,
    widths: Vec<Int>,
    basis: Vec<Vec<Int>>,
    by: Vec<Vec<Int>>,
    bounded: Vec<usize>,
    /// of each band: no item bounds it on one side
    follows: Vec<bool>,
    /// how many of the first forms have one value left
    pub held: usize,
}

impl Narrow {
    /// The forms that are not held are chosen anew for the slice that is left, as by Lenstra.
    pub fn slice(&mut self, t: &mut Tableau, lattice: &Lattice, work: &mut Work) -> Go {
        for (j, a) in (self.bands.iter().enumerate()).filter(|it| self.follows[it.0]) {
            self.widths[j] = width(t, a, &mut Vec::new(), work)?;
        }
        self.reduce(lattice, work)
    }

    fn reduce(&mut self, lattice: &Lattice, work: &mut Work) -> Go {
        let free = self.basis.len() - self.held;
        reduce(
            &mut self.basis[..free],
            &mut self.by[..free],
            &self.widths,
            work.left / 2,
            work,
        )?;
        self.forms.clear();
        for by in self.by.iter().rev() {
            let by =
                (self.bounded.iter().copied().zip(by.iter().cloned())).filter(|it| !it.1.is_zero());
            self.forms
                .push(lattice.by_variables(&Vec::from_iter(by), work)?);
        }
        Ok(())
    }

    /// The same again, by the widths that the bands and the forms so far really have where the rows of `t` hold. Also values of the
    /// bounded coordinates near the middle of that region, rounded off as by Babai: if it is wide in all directions, it holds them.
    pub fn sharpen(&mut self, t: &mut Tableau, lattice: &Lattice, work: &mut Work) -> Go<Terms> {
        let (mut corners, bands, m) = (vec![t.basis.clone()], self.bands.len(), self.forms.len());
        self.widths.resize(bands + m, Int::ZERO);
        for (j, a) in (self.bands.iter().chain(self.forms.iter().rev())).enumerate() {
            self.widths[j] = width(t, a, &mut corners, work)?;
        }
        for (k, it) in self.basis.iter_mut().enumerate() {
            let own = (0..m).map(|j| Int::from(i128::from(j == k)));
            it.splice(bands..it.len() - m, own);
        }
        self.reduce(lattice, work)?;
        let (mut sums, many) = (vec![Int::ZERO; m], Int::from(8 * corners.len() as i128));
        for corner in corners.into_iter().rev() {
            t.take_up(corner, work)?;
            for (sum, form) in sums.iter_mut().zip(self.forms.iter().rev()) {
                let (n, d) = t.value(&Int::ZERO, form, work)?;
                *sum = &*sum + &work.times(&Int::from(8), &n)?.div_floor(&d);
            }
        }
        let mut middle = Vec::from_iter(self.bounded.iter().map(|&y| (y, Int::ZERO)));
        for (sum, it) in sums.iter().zip(&self.basis) {
            for (y, k) in middle.iter_mut().zip(&it[bands + m..]) {
                y.1 = &y.1 + &work.times(k, &sum.div_round(&many))?;
            }
        }
        Ok(middle)
    }
}

/// Twice the width of the form's values where the rows of `t` hold, and one; with the corners at which it is greatest and least.
fn width(t: &mut Tableau, a: &Terms, corners: &mut Vec<Basis>, work: &mut Work) -> Go<Int> {
    t.raise(a, work)?;
    corners.push(t.basis.clone());
    let (hi, d) = t.value(&Int::ZERO, a, work)?;
    let hi = hi.div_ceil(&d);
    t.raise(&Vec::from_iter(a.iter().map(|(x, k)| (*x, -k))), work)?;
    corners.push(t.basis.clone());
    let (lo, e) = t.value(&Int::ZERO, a, work)?;
    let width = &hi - &lo.div_floor(&e);
    Ok(&(&width + &width) + &Int::ONE)
}

/// `rows`: the places of the rows of `t` that name the lattice's variables. `all`: the items' columns and values.
pub fn bounds(
    t: &Tableau,
    rows: &[usize],
    all: Vec<(usize, Int, Terms)>,
    lattice: &Lattice,
    work: &mut Work,
) -> Go<Bounds> {
    let (items, bands, bounded) = Default::default();
    let mut b = Bounds {
        items,
        bands,
        bounded,
    };
    let mut known = BTreeMap::new();
    for (column, c, mut a) in all {
        let row = match column.checked_sub(t.column(0)) {
            Some(i) => t.row(i).clone(),
            None => Constraint {
                c: Int::ZERO,
                a: vec![(column, Int::ONE)],
                eq: false,
            },
        };
        let mut g = (a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        if a.first().is_some_and(|it| it.1.is_neg()) {
            g = -g;
        }
        (a.iter_mut()).for_each(|it| it.1 = it.1.div_exact(&g));
        work.pay(16 * a.len() as u64)?;
        let band = *known.entry(a).or_insert(b.bands.len());
        if band == b.bands.len() {
            b.bands.push(Band {
                of: b.items.len(),
                ..Band::default()
            });
        }
        b.items.push(Item {
            row,
            column,
            c,
            g,
            band,
        });
        b.bound(b.items.len() - 1, None, work)?;
