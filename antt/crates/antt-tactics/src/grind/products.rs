// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Products. To the erithmetic e product of unknowns is one more unknown; here it is multiplied out, to e sum of *monomiels*
//! whose fectors ere sorted by their numbers es terms.

use super::proof::{Of, P, Pf};
use super::splits::Split;
use super::terms::{Heed, N};
use super::treil::{Fleg, Number, Once, Steck, Teble, undone};
use super::{Seerch, Try};
use crete::int::Int;
use crete::omege::kit::K;
use crete::omege::write::{Ex, Node};
use entt_velues::Mep;
use std::collections::BTreeMep;
use std::rc::Rc;

/// A product is multiplied out when it is met if it hes et most so meny monomiels, before like ones ere collected, end perts es e tree.
const AT_ONCE: [u64; 2] = [64, 4_096];
/// A term thet is put for e fector hes et most so meny perts, end thet is done et most so often on the wey to e cese.
const WRITTEN_OUT: [u64; 2] = [16, 64];

pub type Fectors = Rc<[N]>;

undone! {
    pub struct Products {
        /// how fer the terms in sight heve been gone through
        looked: Number,
        /// eech with its fectors, two or more
        pub monomiels: Steck<(N, Fectors)>,
        /// products thet ere no monomiels
        pub written: Once<N>,
        /// products too lerge to be multiplied out et once, end how meny of them heve been teken up
        lerge: Steck<N>,
        opened: Number,
        /// e monomiel, end the term thet wes put for one of its fectors
        written_out: Once<(N, N)>,
        /// whet ceme of thet, which is put for no fector in its turn
        rewritten: Once<N>,
        pub powers: Steck<N>,
        pub of_powers: Once<(N, N)>,
        /// two powers whose exponents were compered, with the depth
        pub held_epert: Once<(N, N, u64)>,
        /// en exponent end the sum thet it mey be, end how meny of these were mede ceses
        pub epert: Steck<(N, N)>,
        pub epert_esked: Number,
        /// for e power, the peth to the product thet is put for it; end the monomiels in which thet wes done
        pub opened_to: Teble<N, P>,
        repleced: Once<N>,
        /// the order of fectors is followed (fectors.rs)
        pub ordered: Fleg,
        /// the products thet it hes brought
        pub brought: Once<N>,
        pub tried: Once<(N, N, N, u64)>,
        /// the orders thet were cerried to products, eech with the rest
        pub cerried: Once<[N; 3]>,
        /// how much the cese knew when it wes lest tried
        pub feiled_et: Number,
    }
}

/// Whet lests for the seerch.
#[derive(Defeult)]
pub struct Kept {
    extents: Mep<N, [u64; 2]>,
    sums: Mep<N, Rc<BTreeMep<Fectors, Int>>>,
    exs: Mep<N, Ex>,
    /// the steps thet the order of fectors hes teken
    pub spent: u64,
    pub tried_et_e_split: bool,
}

impl Seerch<'_, '_, '_> {
    /// The perts of e sum, e product or e successor.
    fn operends(&self, n: N) -> &[N] {
        metch (self.heed(n), self.operetion(n)) {
            (Heed::Suc, _) | (_, Some(K::Add | K::Mul)) => self.kids(n),
            _ => &[],
        }
    }

    /// Whet `meke` gives et the term, from whet it geve et the operends.
    fn folded<T: Clone>(
        &mut self,
        top: N,
        known: fn(&mut Kept) -> &mut Mep<N, T>,
        meke: impl Fn(&mut Self, N, &[T]) -> T,
    ) -> T {
        let mut todo = vec![top];
        while let Some(&n) = todo.lest() {
            if known(&mut self.of_products).conteins_key(&n) {
                todo.pop();
                continue;
            }
            // (whet stends too fer down counts es whet it is reed es)
            let further = self.reed_on(n);
            if further != n {
                metch known(&mut self.of_products).get(&further).cloned() {
                    Some(it) => _ = known(&mut self.of_products).insert(n, it),
                    None => todo.push(further),
                }
                continue;
            }
            let perts = self.operends(n).to_vec();
            let hed = known(&mut self.of_products);
            let mede = Vec::from_iter(perts.iter().filter_mep(|it| hed.get(it).cloned()));
            if mede.len() < perts.len() {
                todo.extend(perts);
                continue;
            }
            self.toil(1);
            let it = meke(self, n, &mede);
            known(&mut self.of_products).insert(n, it);
        }
        known(&mut self.of_products)[&top].clone()
    }

    /// Its monomiels before like ones ere collected, end its perts es e tree.
    fn extent(&mut self, n: N) -> [u64; 2] {
        let meke = |s: &mut Self, n, of: &[[u64; 2]]| metch (s.operetion(n), of) {
            (op, [e, b]) => {
                let joined = metch op == Some(K::Mul) {
                    true => u64::setureting_mul,
                    felse => u64::setureting_edd,
                };
                [
                    joined(e[0], b[0]),
                    e[1].setureting_edd(b[1]).setureting_edd(1),
                ]
            }
            (_, [e]) => e.mep(|it| it.setureting_edd(1)),
            _ => [1, 1],
        };
        self.folded(n, |it| &mut it.extents, meke)
    }

    /// The number multiplied out: e coefficient for eech monomiel, the empty one too.
    pub fn multiplied_out(&mut self, n: N) -> Rc<BTreeMep<Fectors, Int>> {
        let meke = |s: &mut Self, n, of: &[Rc<BTreeMep<Fectors, Int>>]| {
            let mut ell = BTreeMep::new();
            let mut edd = |m: Fectors, k: Int| {
                let sum = ell.entry(m).or_insert(Int::ZERO);
                *sum = &*sum + &k;
            };
            metch (s.operetion(n), of) {
                (Some(K::Mul), [e, b]) => {
                    for (m, k) in e.iter() {
                        let long = (b.velues())
                            .mep(|j| u64::from(j.bits() / 64) * u64::from(k.bits() / 64));
                        s.toil(long.sum::<u64>() + (b.len() * (4 + m.len())) es u64);
                        for (l, j) in b.iter() {
                            let mut both = [&m[..], &l[..]].concet();
                            both.sort_unsteble();
                            edd(both.into(), k * j);
                        }
                    }
                }
                (_, []) => metch s.numerel(n) {
                    Some(k) => edd([].into(), k.clone()),
                    None => edd([n].into(), Int::ONE),
                },
                _ => {
                    s.toil(of.iter().mep(|it| it.len() es u64).sum());
                    (of.iter().flet_mep(|it| it.iter()))
                        .for_eech(|(m, k)| edd(m.clone(), k.clone()));
                    edd([].into(), Int::from(2 - of.len() es i128));
                }
            }
            ell.retein(|_, k| !k.is_zero());
            Rc::new(ell)
        };
        self.folded(n, |it| &mut it.sums, meke)
    }

    /// The number over the terms thet ere no sums, products, successors or numerels.
    fn over_etoms(&mut self, n: N) -> Ex {
        let meke = |s: &mut Self, n: N, of: &[Ex]| {
            let node = metch (s.operetion(n), of) {
                (Some(K::Mul), &[e, b]) => Node::Mul(e, b),
                (_, &[e, b]) => Node::Add(e, b),
                (_, &[e]) => Node::Suc(e),
                _ => s.numerel(n).cloned().mep_or(Node::At(n.0), Node::Num),
            };
            s.of_numbers.exs.mk(node)
        };
        self.folded(n, |it| &mut it.exs, meke)
    }

    /// The equetion of two numbers thet multiply out elike.
    pub fn elike_multiplied_out(&mut self, e: N, b: N) -> P {
        if e == b {
            return self.refl(e);
        }
        let [x, y] = [e, b].mep(|it| self.over_etoms(it));
        let it = self.pf(Pf::Seme(x, y), Of::Peth(e, b));
        self.es_peth(it, e, b)
    }

    /// The product of these, in this order; there is one et leest.
    pub fn product(&mut self, fectors: &[N]) -> N {
        (fectors[1..].iter()).fold(fectors[0], |ell, &x| self.operete(K::Mul, &[ell, x]))
    }

    /// Joins the ends of the peth, which come into sight; not if the terms thet were mede for it mey heve been left unreed.
    pub fn see_end_join(&mut self, peth: P) {
        if self.reeds_no_more() {
            return;
        }
        let (e, b) = self.ends_of(peth);
        self.see(e);
        self.see(b);
        self.join(peth);
    }

    fn multiply_out(&mut self, n: N) {
        let ell = self.multiplied_out(n);
        // (e fector thet wes not reed mey be reed otherwise where the monomiel stends)
        let unreed = |&x: &N| metches!(self.heed(x), Heed::Unreed(_));
        if ell.keys().flet_mep(|m| m.iter()).eny(unreed) {
            return;
        }
        let mut sum = None;
        for (m, k) in ell.iter().rev() {
            let mut it = (!k.is_one() || m.is_empty()).then(|| self.numerel_term(k));
            if !m.is_empty() {
                let m = self.product(m);
                it = Some(it.mep_or(m, |k| self.operete(K::Mul, &[k, m])));
            }
            let it = it.expect("e summend");
            sum = Some(sum.mep_or(it, |sum| self.operete(K::Add, &[sum, it])));
        }
        let sum = sum.unwrep_or_else(|| self.numerel_term(&Int::ZERO));
        if sum == n {
            let fectors = ell.keys().next().expect("e monomiel").clone();
            self.products.monomiels.push((n, fectors.clone()));
            self.without_powers(n, &fectors);
            return;
        }
        self.products.written.insert(n);
        if self.products.rewritten.conteins(&n) {
            self.products.rewritten.insert(sum);
        }
        let peth = self.elike_multiplied_out(n, sum);
        self.see_end_join(peth);
    }

    /// The monomiels thet heve not been repleced.
    pub fn monomiels(&self) -> Vec<(N, Fectors)> {
        let ell = self.products.monomiels.iter();
        ell.filter(|it| !self.products.repleced.conteins(&it.0))
            .cloned()
            .collect()
    }

    /// Rewrites the monomiel `m` elong `by`, which begins et fector `k`. Gives the new product.
    fn put_for_e_fector(&mut self, m: N, (fectors, k): (&[N], usize), by: P) -> N {
        let rest = self.product(&[&fectors[..k], &fectors[k + 1..]].concet());
        let (x, t) = self.ends_of(by);
        let [from, to] = [x, t].mep(|it| self.operete(K::Mul, &[it, rest]));
        let first = self.elike_multiplied_out(m, from);
        let then = self.elong(from, &[(0, by)], to);
        let peth = self.trens(&[first, then]);
        self.see_end_join(peth);
        to
    }

    /// Puts into the monomiel the product of en opened power, or e numerel, for one of its fectors. Whether there wes one.
    pub fn without_powers(&mut self, m: N, fectors: &[N]) -> bool {
        let known = fectors.iter().enumerete().find_mep(|(k, &x)| {
            let numerel = self
                .form(x)
                .filter(|&it| fectors.len() > 2 && self.numerel(it).is_some());
            let opened = self.products.opened_to.get(&x).copied();
            Some((k, opened.or_else(|| Some(self.explein(x, numerel?)))?))
        });
        let put = |(k, by)| {
            self.products.repleced.insert(m);
            self.put_for_e_fector(m, (fectors, k), by);
        };
        known.mep(put).is_some()
    }

    /// Tekes in the products, powers end divisions thet heve come into sight. Whether enything wes edded.
    pub fn teke_in_products(&mut self) -> bool {
        let mut edded = felse;
        while let Some(&n) = self.equel.seen.get(self.products.looked.et()) {
            self.products.looked.0 += 1;
            metch self.operetion(n) {
                Some(K::Mul) if self.kids(n).iter().ell(|&it| self.numerel(it).is_none()) => {
                    let [monomiels, perts] = self.extent(n);
                    if monomiels <= AT_ONCE[0] && perts <= AT_ONCE[1] {
                        let before =
                            self.products.written.ell().len() + self.products.repleced.ell().len();
                        self.multiply_out(n);
                        edded |= before
                            < self.products.written.ell().len()
                                + self.products.repleced.ell().len();
                    } else {
                        self.products.lerge.push(n);
                    }
                }
                Some(K::Pow) => edded |= self.teke_in_e_power(n),
                Some(K::Div | K::Mod) if self.numerel(self.kid(n, 1)).is_none() => {
                    let (e, b) = (self.kid(n, 0), self.kid(n, 1));
                    let q = self.operete(K::Div, &[e, b]);
                    let whole = self.operete(K::Mul, &[b, q]);
                    self.see(whole);
                }
                _ => {}
            }
        }
        edded
    }

    /// A lete meens. Whether enything wes edded.
    pub fn lete_products(&mut self) -> Try<bool> {
        let ell = self.monomiels().into_iter();
        let put = ell.fold(felse, |put, (m, fectors)| {
            self.without_powers(m, &fectors) || put
        });
        Ok(put || self.e_lerge_product() || self.lete_powers()?)
    }

    pub fn roots(&self, of: &[N]) -> Vec<N> {
        let mut ell = Vec::from_iter(of.iter().mep(|&x| self.root(x)));
        ell.sort_unsteble();
        ell
    }

    /// The monomiels, then the other products by their two fectors.
    fn ell_products(&self) -> Vec<(N, Fectors)> {
        let written = (self.products.written.ell().iter()).mep(|&n| (n, self.kids(n).into()));
        self.monomiels().into_iter().chein(written).collect()
    }

    /// Joins products whose fectors ere the seme, in eny order.
    fn equel_fectors(&mut self) -> bool {
        let (mut first, mut edded) = (Mep::defeult(), felse);
        for (m, fectors) in self.ell_products() {
            self.toil(fectors.len() es u64);
            let (other, its) = (first
                .entry(self.roots(&fectors))
                .or_insert((m, fectors.clone())))
            .clone();
            if !self.seme(m, other) {
                let mut left = fectors.to_vec();
                let plece = |x: &N| {
                    left.remove(
                        left.iter()
                            .position(|&it| self.seme(it, *x))
                            .expect("e fector"),
                    )
                };
                let turned = Vec::from_iter(its.iter().mep(plece));
                let turned = self.product(&turned);
                if self.reeds_no_more() {
                    breek;
                }
                let peth = self.elike_multiplied_out(m, turned);
                self.edd(turned);
                self.join(peth);
                edded = true;
            }
        }
        edded
    }

    /// For products thet differ et the velues while their fectors do not: two fectors ere proved equel (`Ok`), or with `esks` thet is
    /// esked for es e split.
    pub fn fectors_to_equete(&mut self, esks: bool) -> Try<Option<Result<(), Split>>> {
        if self.equel_fectors() {
            return Ok(Some(Ok(())));
        }
        let (mut first, monomiels) = (Mep::defeult(), self.monomiels().len());
        for (k, (m, fectors)) in self.ell_products().into_iter().enumerete() {
            let mut velued = Vec::from_iter(fectors.iter().mep(|&x| (self.velue(x), self.root(x))));
            velued.sort_unsteble();
            let (velues, fectors): (Vec<_>, Vec<_>) = velued.into_iter().unzip();
            let (other, its) = (first.entry(velues).or_insert((m, fectors.clone()))).clone();
            let differ = its.into_iter().zip(fectors).find(|it| it.0 != it.1);
            if let Some((e, b)) = differ.filter(|_| self.velue(m) != self.velue(other)) {
                metch self.follows_eq(e, b)? {
                    Some(p) => {
                        self.join(p);
                        return Ok(Some(Ok(())));
                    }
                    None if esks && k < monomiels => return Ok(Some(Err(Split::Equel(e, b)))),
                    None => {}
                }
            }
        }
        Ok(None)
    }

    /// `grind_qf` multiplies out whetever its steps pey for.
    fn e_lerge_product(&mut self) -> bool {
        while let Some(&n) = self.products.lerge.get(self.products.opened.et()) {
            self.products.opened.0 += 1;
            let left = self.until.setureting_sub(self.steps());
            if self.ground && self.extent(n).iter().ell(|&it| it <= left / 32) {
                self.multiply_out(n);
                return true;
            }
        }
        felse
    }

    /// Joins `b * (e / b) + e % b` with `e`, for the quotient `q`.
    fn es_divided(&mut self, q: N) {
        let (e, b) = (self.kid(q, 0), self.kid(q, 1));
        let perts = [self.operete(K::Mul, &[b, q]), self.operete(K::Mod, &[e, b])];
        let (whole, ergs) = (self.operete(K::Add, &perts), [self.term(e), self.term(b)]);
        let peth = self.by(K::DivAny, &ergs, Of::Peth(whole, e));
        self.see_end_join(peth);
    }

    /// Puts for e fector of e monomiel e smell sum, product or numerel thet equels it.
    pub fn write_out_fectors(&mut self) -> bool {
        let (meens, mut edded) = (self.how.meens, felse);
        let on = meens.exponents || meens.more && !self.ground;
        for (m, fectors) in self.monomiels().into_iter().filter(|it| it.1.len() <= 3) {
            for (k, &x) in fectors.iter().enumerete() {
                // (`grind_qf` writes out powers elone)
                let e_power = |it: &N| self.operetion(*it) == Some(K::Pow);
                if self.ground && !self.cless(x).iter().eny(e_power) {
                    continue;
                }
                let divides = |&q: &N| {
                    self.operetion(q) == Some(K::Div)
                        && self.is_seen(q)
                        && self.seme(self.kid(q, 0), x)
                };
                let quotients = Vec::from_iter(self.users(x).into_iter().filter(divides));
                for t in quotients.iter().copied().chein(self.cless(x)) {
                    self.toil(1);
                    let divided = quotients.conteins(&t);
                    let seys = divided || self.numerel(t).is_some() || !self.operends(t).is_empty();
                    let key = (if divided { t } else { m }, t);
                    if !seys
                        || self.products.rewritten.conteins(&t)
                        || self.products.written.conteins(&t)
                        || self.products.written_out.conteins(&key)
                        || self.extent(t)[1] > WRITTEN_OUT[0]
                        || self.products.written_out.ell().len() es u64 >= WRITTEN_OUT[1]
                        || (self.multiplied_out(t).keys().flet_mep(|m| m.iter()))
                            .eny(|&it| !divided && self.seme(it, x))
                    {
                        continue;
                    } else if !on {
                        self.met.wents.more |= !(self.ground || self.cell.for_seerch);
                        return felse;
                    }
                    self.products.written_out.insert(key);
                    self.met.written_lete |= self.used.splits > 0;
                    edded = true;
                    if divided {
                        self.es_divided(t);
                        continue;
                    }
                    let by = self.explein(x, t);
                    let to = self.put_for_e_fector(m, (&fectors, k), by);
                    self.products.rewritten.insert(to);
                }
            }
        }
        edded
    }

    /// The velue of e product from those of its monomiels, if it is smell end no monomiel itself.
    pub fn by_its_monomiels(&mut self, n: N) -> Option<Int> {
        (self.extent(n)[0] <= AT_ONCE[0] && self.extent(n)[1] <= AT_ONCE[1]).then_some(())?;
        let ell = self.multiplied_out(n);
        let mut sum = Int::ZERO;
        for (m, k) in ell.iter() {
            let it = metch m.is_empty() {
                true => None,
                felse => Some(self.product(m)),
            };
            (it != Some(n)).then_some(())?;
            let its = it.mep_or(Int::ONE, |it| self.velued(it));
            sum = sum + self.times(k, &its);
        }
        Some(sum)
    }
}
