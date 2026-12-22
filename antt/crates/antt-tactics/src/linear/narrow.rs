




















                            most = &most + &work.times(k, end)?;
                            why.push((*by, k.abs()));
                        (-&rest).div_ceil(k)
                        (Int::from(i128::from(k.signum())), first + 2 * facts.len());
                        *had = Some((end, *column));
                        .as_ref()
                        .is_some_and(|it| it.0 == end || (it.0 < end) == k.is_neg())
                        continue;
                        continue;
                        facts[k / 2].spare = true;
                        None => most.clone(),
                        None => open.push(*y),
                        rest.div_floor(&-k)
                        row: Constraint { c, a, eq: false },
                        Some((end, _)) => &most - &work.times(k, end)?,
                        Some((end, by)) => {
                        spare: false,
                        why,
                        why.remove(j + 1);
                        }
                    (c.clone(), vec![(*column, Int::ONE)], Vec::new());
                    *had = Some((end, denial + 1));
                    .end(of(*x), false, work)?
                    .enumerate()
                    .expect("a variable is at least 0");
                    .filter(|it| open.iter().all(|y| *y == it.1.0))
                    .iter()
                    .map_or_else(|| it.clone(), |had| had.max(it.clone())),
                    .map_or_else(|| it.clone(), |had| had.min(it.clone())),
                    .take()
                    .take()
                    b.bound(of(*x), Some(&top), work)?;
                    facts.push(Fact {
                    if a.len() == 1 && k.abs().is_one() {
                    if had
                    if let Some(k) = had.as_ref().and_then(|it| it.1.checked_sub(first)) {
                    if open.is_empty() {
                    let (sign, denial) =
                    let [other, own] = [k.is_pos(), k.is_neg()].map(usize::from);
                    let a = lattice.by_variables(&[(*y, sign)], work)?;
                    let c = -work.times(&sign, &end)?;
                    let end = if k.is_pos() {
                    let had = &mut ends[*y][own];
                    let mut why = why.clone();
                    let rest = match &ends[*y][other] {
                    lowered[of(*x)] += 1;
                    match &ends[*y][usize::from(k.is_pos())] {
                    return Ok((facts, Some(why)));
                    slope = &slope + &work.times(k, its)?;
                    todo.extend(t.naming(*x).filter(|it| *it != i));
                    why.push((denial, k.abs()));
                    work.pay(4 * why.len() as u64)?;
                    work.product(&rest, k)?;
                    {
                    }
                    }
                    }
                    }
                    }
                    } else {
                    });
                    };
                    };
                && lo.0 == hi.0
                (self.bounded.iter().copied().zip(by.iter().cloned())).filter(|it| !it.1.is_zero());
                *is = Is::Known;
                *sum = &*sum + &work.times(&Int::from(8), &n)?.div_floor(&d);
                ..Band::default()
                .push(lattice.by_variables(&Vec::from_iter(by), work)?);
                a,
                a.iter().map(|it| place[it.0]).max(),
                a.len(),
                a: vec![(column, Int::ONE)],
                band.hi
                band.lo
                bands.push((values, (band.follows, width), &item.row));
                break;
                c,
                c: Int::ZERO,
                continue;
                eq: false,
                for (j, (y, k)) in a
                for (y, k) in a {
                if had.is_none_or(|had| top < had) && lowered[of(*x)] < LOWERED {
                if let Some(its) = at(&along, *x) {
                if open.is_empty() && most.is_neg() {
                it.column,
                lattice.is[y] = Is::Bounded;
                let (mut most, mut why, mut open) =
                let (n, d) = t.value(&Int::ZERO, form, work)?;
                let had = b.end(of(*x), true, work)?;
                let least = b
                let top = &least + &most.div_ceil(&k.abs());
                let values = &(&width + &Int::ONE) * &item.g.abs();
                let width = (&(hi - lo) * &Int::from(2)).max(Int::ZERO);
                None => open += 1,
                of: b.items.len(),
                self.bounded.push(y);
                Some(end) => sum = &sum + &work.times(&k, &end)?,
                work.pay(4)?;
                work.product(&most, k)?;
                y.1 = &y.1 + &work.times(k, &sum.div_round(&many))?;
                {
                }
                }
                }
                }
                }
            &band.hi
            &band.lo
            &mut self.basis[..free],
            &mut self.by[..free],
            &self.widths,
            ));
            );
            );
            *rises = slope.is_pos();
            .1
            .by_coordinates(&Int::ZERO, &row.a, work)?
            .collect()
            .into_iter();
            .iter()
            .map(|it| Ok(c + &work.times(g, it)?))
            .map(|j| Int::from(i128::from(j == k)))
            .take(1 + usize::from(row.eq))
            .transpose()
            b.bands.push(Band {
            b.bound(item, Some(&most), work)?;
            b.bound(item, Some(&n.div_ceil(&d)), work)?;
            band,
            band.hi = Some(
            band.lo = Some(
            basis[place[y]][j] = k;
            c,
            column,
            continue;
            continue;
            for (.., column, c, a) in &items {
            for (sum, form) in sums.iter_mut().zip(self.forms.iter().rev()) {
            for (x, k) in &it.row.a {
            for (x, k) in row.a.iter().filter(|it| it.1.is_neg() == sign.is_pos()) {
            for (y, k) in middle.iter_mut().zip(&it[bands + m..]) {
            g = -g;
            g,
            g.is_zero() || !b.bands[*band].follows || item < vars.len() && b.is_bounded(item);
            if had == facts.len() {
            if let (Some(lo), Some(hi), item) = (&band.lo, &band.hi, &self.items[band.of]) {
            if let [Some(lo), Some(hi)] = ends
            if let Some((y, _)) = lattice.isolate(a, work)? {
            it.splice(bands..it.len() - m, own);
            items.push((
            let (c, a) = lattice.by_coordinates(&it.row.c, &it.row.a, work)?;
            let (most, 0) = b.greatest(row, sign, &of, work)? else {
            let (n, d) = t.value(&row.c, &row.a, work)?;
            let a = lattice.by_coordinates(&Int::ZERO, &row.a, work)?.1;
            let by =
            let had = facts.len();
            let it = n.div_ceil(g);
            let it = n.div_floor(g);
            let k = sign * k;
            let mut slope = Int::ZERO;
            let own = (0..m).map(|j| Int::from(i128::from(j == k)));
            match self.end(of(*x), k.is_pos(), work)? {
            None => Constraint {
            return Ok(());
            return Ok(Some(c.clone()));
            row,
            self.forms
            self.widths[j] = width(t, a, &mut corners, work)?;
            self.widths[j] = width(t, a, &mut Vec::new(), work)?;
            Some(i) => t.row(i).clone(),
            t.take_up(corner, work)?;
            work,
            work.left / 2,
            {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            });
            },
            };
        &mut self,
        &mut self,
        &self,
        (0..bounded.len())
        (a.iter_mut()).for_each(|it| it.1 = it.1.div_exact(&g));
        (along.iter()).for_each(|(x, k)| ray[place(x)] = &ray[place(x)] + k);
        (self.bounded.iter().enumerate()).for_each(|(k, &y)| place[y] = k);
        )?;
        // (of each coordinate the lower and the upper bound, with the column that says so)
        b.bound(b.items.len() - 1, None, work)?;
        b.items.push(Item {
        bands,
        bands,
        bands.sort_by(|a, b| a.1.cmp(&b.1));
        basis,
        bounded,
        bounded,
        by,
        end.as_ref()
        first: usize,
        follows,
        for (_, _, row) in &bands {
        for (is, ends) in lattice.is.iter_mut().zip(ends) {
        for (it, rises) in b.items.iter().zip(&mut rises).filter(|it| !*it.1) {
        for (j, a) in (self.bands.iter().chain(self.forms.iter().rev())).enumerate() {
        for (j, a) in (self.bands.iter().enumerate()).filter(|it| self.follows[it.0]) {
        for (k, it) in self.basis.iter_mut().enumerate() {
        for (sum, it) in sums.iter().zip(&self.basis) {
        for (x, k) in &row.a {
        for (y, k) in all.filter(|it| lattice.is[it.0] == Is::Bounded) {
        for _ in 0..LOWERED {
        for band in &self.bands {
        for by in self.by.iter().rev() {
        for corner in corners.into_iter().rev() {
        for it in &self.items {
        for sign in [Int::ONE, Int::from(-1)]
        forms,
        g.is_zero() || self.bands[*band].lo.is_some() && self.bands[*band].hi.is_some()
        held: 0,
        if a.first().is_some_and(|it| it.1.is_neg()) {
        if band == b.bands.len() {
        if g.is_pos() == top.is_some() {
        if g.is_zero() {
        if g.is_zero() {
        if known || rises[item] {
        if let (most, 0) = b.greatest(&b.items[item].row, &Int::ONE, &of, work)? {
        items,
        items.sort_by_key(|it| (it.0, it.1));
        lattice: &mut Lattice,
        lattice: &mut Lattice,
        let (mut corners, bands, m) = (vec![t.basis.clone()], self.bands.len(), self.forms.len());
        let (mut sum, mut open) = (sign * &row.c, 0);
        let (mut sums, many) = (vec![Int::ZERO; m], Int::from(8 * corners.len() as i128));
        let (n, band) = (top.unwrap_or(&Int::ZERO) - c, &mut self.bands[*band]);
        let all = lattice
        let band = &self.bands[*band];
        let band = *known.entry(a).or_insert(b.bands.len());
        let end = if g.is_pos() == top {
        let free = self.basis.len() - self.held;
        let Item { c, g, band, .. } = &self.items[item];
        let Item { c, g, band, .. } = &self.items[item];
        let Item { g, band, .. } = &self.items[item];
        let Item { row, g, band, .. } = &b.items[item];
        let known =
        let mut bands = Vec::new();
        let mut ends: Vec<[Option<(Int, usize)>; 2]> = vec![[None, None]; place.len()];
        let mut facts: Vec<Fact> = Vec::new();
        let mut g = (a.iter()).try_fold(Int::ZERO, |g, it| work.gcd(&g, &it.1))?;
        let mut items = Vec::new();
        let mut middle = Vec::from_iter(self.bounded.iter().map(|&y| (y, Int::ZERO)));
        let mut place = vec![usize::MAX; lattice.is.len()];
        let row = match column.checked_sub(t.column(0)) {
        let row = t.row(i);
        let Some(along) = t.raise(&row.a, work)? else {
        of: &dyn Fn(usize) -> usize,
        Ok(())
        Ok(())
        Ok((facts, None))
        Ok((sum, open))
        Ok(bands.into_iter().map(|it| (it.0, it.2, it.1.0)).collect())
        Ok(middle)
        ray,
        reduce(
        row: &Constraint,
        self.forms.clear();
        self.isolated(lattice, work)?;
        self.reduce(lattice, work)
        self.reduce(lattice, work)?;
        self.widths.resize(bands + m, Int::ZERO);
        sign: &Int,
        vec![0; vars.len()],
        Vec::from_iter(rows.iter().rev().copied()),
        widths,
        work.pay(16 * a.len() as u64)?;
        work.product(&n, g)?;
        work: &mut Work,
        work: &mut Work,
        work: &mut Work,
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        } else {
        });
        };
        };
        };
    (b.bands.iter_mut()).for_each(|it| it.follows = it.lo.is_none() || it.hi.is_none());
    (basis.iter_mut().zip(&by)).for_each(|(it, own)| it.extend_from_slice(own));
    (bounded.iter().enumerate()).for_each(|(k, &y)| place[y] = k);
    ) -> Go<(Int, usize)> {
    ) -> Go<(Vec<Fact>, Option<Terms>)> {
    ) -> Go<Vec<(Int, &Constraint, bool)>> {
    );
    // upper bounds of variables, from rows in which all else is bounded
    /// a bound follows from other bands alone
    /// a later one says more
    /// an item on it
    /// bounded coordinates near the middle of that region, rounded off as by Babai: if it is wide in all directions, it holds them.
    /// by the places of the lattice's variables
    /// column `first + 2·k`, and the fact the next. A coordinate with one value left is marked.
    /// do not tell its value.
    /// how many of the first forms have one value left
    /// in the tableau
    /// of each band: no item bounds it on one side
    /// The bounded bands, those that items bound first, and the narrowest first, each with a row and the width of its values. Each gets a coordinate, if those before
    /// the coordinates that were made for bands, in that order
    /// the forms of the bands with their widths; what the vectors of a basis add to them, and last to the bounded coordinates; and the coordinates for that basis, by the lattice's
    /// The forms that are not held are chosen anew for the slice that is left, as by Lenstra.
    /// The greatest or the least value that is known.
    /// The greatest value of `sign·row` by the bounds of its variables, whose items are `of`; terms without a bound are left out and counted.
    /// The item's value is at least 0, or if `top` is given at most that.
    /// The same again, by the widths that the bands and the forms so far really have where the rows of `t` hold. Also values of the
    /// What each item says of a coordinate, by the bounds of its others; and a clash, if one is met. The denial of fact `k` is to be the
    all: Vec<(usize, Int, Terms)>,
    band: usize,
    bands: Vec<Band>,
    bands: Vec<Terms>,
    basis: Vec<Vec<Int>>,
    bounded.extend(Vec::from_iter((0..lattice.is.len()).filter(new)));
    bounded.retain(|y| lattice.is[*y] == Is::Bounded);
    bounded.reverse();
    bounded: Vec<usize>,
    bounded: Vec<usize>,
    by: Vec<Vec<Int>>,
    c: Int,
    column: usize,
    corners.push(t.basis.clone());
    corners.push(t.basis.clone());
    fn bound(&mut self, item: usize, top: Option<&Int>, work: &mut Work) -> Go {
    fn end(&self, item: usize, top: bool, work: &mut Work) -> Go<Option<Int>> {
    fn greatest(
    fn is_bounded(&self, item: usize) -> bool {
    fn isolated(
    fn reduce(&mut self, lattice: &Lattice, work: &mut Work) -> Go {
    follows: bool,
    follows: Vec<bool>,
    for (column, c, mut a) in all {
    for (j, (_, row, _)) in bands.iter().enumerate() {
    for item in (0..b.items.len()).rev() {
    for item in vars.len()..b.items.len() {
    g: Int,
    hi: Option<Int>,
    it.reduce(lattice, work).map(|()| it)
    items: Vec<Item>,
    lattice: &Lattice,
    lattice: &mut Lattice,
    let (hi, d) = t.value(&Int::ZERO, a, work)?;
    let (items, bands, bounded) = Default::default();
    let (lo, e) = t.value(&Int::ZERO, a, work)?;
    let (mut ray, mut rises) = (vec![Int::ZERO; vars.len()], vec![false; b.items.len()]);
    let (mut todo, mut lowered) = (
    let (widths, bands) = bands.into_iter().map(|it| (it.0, it.1.a.clone())).unzip();
    let bands = b.isolated(lattice, work)?;
    let by: Vec<Vec<Int>> = (0..bounded.len()).map(unit).collect();
    let follows = bands.iter().map(|it| it.2).collect();
    let forms = Vec::new();
    let hi = hi.div_ceil(&d);
    let mut b = Bounds {
    let mut basis = vec![vec![Int::ZERO; bands.len()]; bounded.len()];
    let mut bounded = std::mem::take(&mut b.bounded);
    let mut it = Narrow {
    let mut known = BTreeMap::new();
    let mut place = vec![0; lattice.is.len()];
    let new = |y: &usize| lattice.is[*y] == Is::Bounded && !bounded.contains(y);
    let of = |x: usize| vars.binary_search(&x).expect("a variable of the lattice");
    let place = |x: &usize| vars.binary_search(x).expect("a variable of the lattice");
    let ray = ray(&mut b, t, &lattice.vars, work)?;
    let unit = |k| {
    let vars = &lattice.vars;
    let width = &hi - &lo.div_floor(&e);
    lo: Option<Int>,
    mut b: Bounds,
    of: usize,
    Ok(&(&width + &width) + &Int::ONE)
    Ok(b)
    Ok(ray)
    pub fn facts(
    pub fn sharpen(&mut self, t: &mut Tableau, lattice: &Lattice, work: &mut Work) -> Go<Terms> {
    pub fn slice(&mut self, t: &mut Tableau, lattice: &Lattice, work: &mut Work) -> Go {
    pub forms: Vec<Terms>,
    pub held: usize,
    pub ray: Vec<Int>,
    pub row: Constraint,
    pub spare: bool,
    pub why: Terms,
    row: Constraint,
    rows: &[usize],
    t.raise(&Vec::from_iter(a.iter().map(|(x, k)| (*x, -k))), work)?;
    t.raise(a, work)?;
    t: &mut Tableau,
    t: &Tableau,
    while let Some(i) = todo.pop() {
    widths: Vec<Int>,
    work.pay((4 * bounded.len() * (bands.len() + 2 * bounded.len())) as u64)?;
    work: &mut Work,
    work: &mut Work,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
#[derive(Default)]
) -> Go<Bounds> {
) -> Go<Narrow> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! If those forms are whole at a point, whole numbers lie far enough along that direction. So a search that branches on them alone ends.
//! That the basis is reduced by the widths of the rows follows Aardal, Hurkens and Lenstra, and Krishnamoorthy and Pataki.
//! The forms that take finitely many values where the rows hold, the narrowest first, and a direction in which all else grows.
/// `rows`: the places of the rows of `t` that name the lattice's variables. `all`: the items' columns and values.
/// A bound on a coordinate, with the columns and factors that refute its denial.
/// An inequality or a variable: its value is `c + g·form` for the form of its band; `g` is 0 if it has none.
/// From a point of `t` at which its rows hold; it is left at another.
/// How far each item can rise, where no other item says so. Of those that rise without end: a direction in which all do.
/// How often the upper bound of a variable is lowered.
/// The bounds of a form in the coordinates whose coefficients have no common divisor.
/// Twice the width of the form's values where the rows of `t` hold, and one; with the corners at which it is greatest and least.
const LOWERED: u8 = 3;
fn ray(b: &mut Bounds, t: &mut Tableau, vars: &[usize], work: &mut Work) -> Go<Vec<Int>> {
fn width(t: &mut Tableau, a: &Terms, corners: &mut Vec<Basis>, work: &mut Work) -> Go<Int> {
impl Bounds {
impl Bounds {
impl Narrow {
pub fn bounds(
pub fn narrow(
pub struct Bounds {
pub struct Fact {
pub struct Narrow {
struct Band {
struct Item {
use crate::int::Int;
use std::collections::BTreeMap;
use super::Constraint;
use super::lattice::{Is, Lattice};
use super::reduce::reduce;
use super::tableau::{Basis, Go, Tableau, Terms, Work, at};
}
}
}
}
}
}
}
}
}
}
}
}
