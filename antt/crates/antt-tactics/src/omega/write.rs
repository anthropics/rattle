// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a refutation to a term, by reflection (Boutin): the kernel adds up the facts, each with its factor, and sees that the sum is absurd.
//!
//! The term is a closed function of the atoms and of the facts, so its check never computes inside an atom; atoms in which there is
//! nothing to compute may do without that ([`Shared`]). A sum that is shared or deep is *cut*: a `let` names it, it counts as one more
//! unknown, and the equation that it is joins a sum only where it does not cancel.

use super::kit::{K, Kit, Numerals};
use crate::int::Int;
use crate::linear::{Constraint, Refutation};
use crate::tc::Tc;
use antt_values::{Binder, ConId, Map, Node as Tn, Set, Tm};
use std::collections::BTreeMap;

/// A sum that is named twice is cut from so many summands on, and any sum at this height.
const SHARED: u64 = 4;
const HIGH: u32 = 200;
/// So many facts stand in one nest of constructors.
const NEST: usize = 100;
/// How many products of machine words count as a unit of the meter.
const PRODUCTS: u64 = 8;

/// A number as the module's `Ex` has it, by its place in [`Exs`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ex(pub u32);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Num(Int),
    /// an atom, by the caller's number for it
    At(u32),
    Suc(Ex),
    Add(Ex, Ex),
    Mul(Ex, Ex),
}

/// Each node once; its parts stand before it.
#[derive(Clone, Default)]
pub struct Exs {
    nodes: Vec<Node>,
    known: Map<Node, Ex>,
}

impl Exs {
    pub fn mk(&mut self, node: Node) -> Ex {
        let next = Ex(self.nodes.len() as u32);
        *self.known.entry(node.clone()).or_insert_with(|| {
            self.nodes.push(node);
            next
        })
    }

    pub fn node(&self, e: Ex) -> &Node {
        &self.nodes[e.0 as usize]
    }
}

/// `a ≡ b` if `eq`, else `a ≤ b`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Says {
    pub eq: bool,
    pub a: Ex,
    pub b: Ex,
}

/// What the solver was asked, in the caller's terms.
pub struct Asked<'a> {
    pub exs: &'a Exs,
    /// the statements of which the caller has proofs
    pub facts: &'a [Says],
    /// Of each constraint that the refutation uses: it is the sum of `k·(b - a)` over these facts, multiplied out. The first is the
    /// fact that it stands for, with `k` = 1; the others are equations.
    pub rows: &'a dyn Fn(usize) -> Vec<(usize, Int)>,
    /// what each variable stands for: an atom, or a product of atoms
    pub vars: &'a [Ex],
    /// An order, and the fact that denies it. Where [`Plan::follows`], the term proves the order and takes no proof of that fact.
    pub goal: Option<(Says, usize)>,
}

/// `term` is closed, and states its type: a function of these atoms and then of proofs of these facts, to ⊥ or to the goal.
pub struct Written {
    pub term: Tm,
    pub atoms: Vec<u32>,
    pub facts: Vec<usize>,
}

/// The nodes that it makes and its loops are paid for from the meter of `tc`, here and below.
pub fn refutation(tc: &mut Tc, kit: &mut Kit, asked: &Asked, it: &Refutation) -> Written {
    Plan::of(tc, asked, it).closed(tc, kit, asked, it)
}

/// A function of atoms to a proof of `a ≡ b`, which are equal once both are multiplied out; `facts` is empty.
pub fn equal(tc: &mut Tc, kit: &mut Kit, exs: &Exs, a: Ex, b: Ex) -> Written {
    let names = &mut Names::met(tc, exs, &[], [b, a]);
    let mut w = Writer::new(tc, kit, exs, names);
    let says = w.types(&[Says { eq: true, a, b }])[0];
    let proof = w.same([a, b], 0, 1);
    w.written(Vec::new(), &[], says, proof)
}

/// What a refutation uses.
pub struct Plan {
    /// the caller's facts
    pub facts: Vec<usize>,
    /// of each block: places in `facts`, with their factors
    sums: Vec<Vec<(usize, Int)>>,
    names: Names,
    /// its denial has the place after the facts
    goal: Option<(Says, usize)>,
}

impl Plan {
    pub fn of(tc: &mut Tc, asked: &Asked, it: &Refutation) -> Plan {
        let (mut facts, mut place) = (Vec::new(), Map::default());
        let mut sums = Vec::from_iter(
            it.blocks
                .iter()
                .map(|b| summed(tc, asked, it.given, &b.clash)),
        );
        let has = |sum: &Vec<(usize, Int)>, f| sum.iter().any(|it| it.0 == f);
        let last =
            |it: &(Says, usize)| has(&sums[0], it.1) && !sums[1..].iter().any(|s| has(s, it.1));
        let goal = asked.goal.filter(last);
        let others = sums.iter().flatten().map(|it| it.0);
        let others = others.filter(|&f| goal.is_none_or(|it| it.1 != f));
        for f in others.chain(goal.map(|it| it.1)) {
            place.entry(f).or_insert_with(|| {
                facts.push(f);
                facts.len() - 1
            });
        }
        sums.iter_mut().flatten().for_each(|it| it.0 = place[&it.0]);
        let says = Vec::from_iter(facts.iter().map(|&f| asked.facts[f]));
        let claimed = (it.blocks.iter().flat_map(|b| &b.claims)).flat_map(|c| &c.0.a);
        let names = Names::met(tc, asked.exs, &says, claimed.map(|x| asked.vars[x.0]));
        let whole = |e| names.summands.get(&e).is_none_or(|it| it.cut == 0);
        let goal = goal.filter(|it| whole(asked.facts[it.1].a));
        facts.truncate(facts.len() - usize::from(goal.is_some()));
        Plan {
            facts,
            sums,
            names,
            goal,
        }
    }

    /// The denial of the goal is used in the last clash alone.
    pub fn follows(&self) -> bool {
        self.goal.is_some()
    }

    fn says(&self, asked: &Asked) -> Vec<Says> {
        let all = self.facts.iter().copied().chain(self.goal.map(|it| it.1));
        all.map(|f| asked.facts[f]).collect()
    }

    pub fn atoms(&self) -> &[u32] {
        &self.names.atoms
    }

    /// Whether it may stand in a [`Shared`] environment.
    pub fn may_share(&self) -> bool {
        self.names.cuts.is_empty()
    }

    pub fn closed(mut self, tc: &mut Tc, kit: &mut Kit, asked: &Asked, it: &Refutation) -> Written {
        let (says, n, goal) = (self.says(asked), self.facts.len(), self.goal.map(|it| it.0));
        let mut w = Writer::new(tc, kit, asked.exs, &mut self.names);
        let mut types = w.types(&Vec::from_iter(says[..n].iter().copied().chain(goal)));
        let end = goal.and_then(|_| types.pop()).unwrap_or(w.kit.bottom.1);
        let rho = w.unknowns() + n as u32;
        let mut given = Vec::from_iter((w.unknowns()..rho).map(By::Var));
        given.extend(goal.map(|it| By::Denies(w.side(it.b))));
        let no = w.blocks((asked, it), (&says, &given, &self.sums), rho, rho + 1);
        w.written(self.facts, &types, end, no)
    }
}

/// One environment for many proofs, which then restate nothing. It serves atoms that the kernel does not unfold when it holds them against a
/// call of `ev`: variables, what is stuck, and calls of the operations. All atoms are taken in before anything is written.
#[derive(Default)]
pub struct Shared(Names);

impl Shared {
    pub fn takes(&mut self, atoms: &[u32]) {
        atoms.iter().for_each(|&x| self.0.meets(x));
    }

    pub fn atoms(&self) -> &[u32] {
        &self.0.atoms
    }

    /// The atoms of two numbers for [`Shared::equal`].
    pub fn atoms_of(tc: &mut Tc, exs: &Exs, a: Ex, b: Ex) -> Vec<u32> {
        Names::met(tc, exs, &[], [b, a]).atoms
    }

    /// The type and the term of the environment, from a term for each atom.
    pub fn environment(&mut self, tc: &mut Tc, kit: &mut Kit, atoms: &[Tm]) -> [Tm; 2] {
        let exs = Exs::default();
        let mut w = Writer::new(tc, kit, &exs, &mut self.0);
        w.environment(&|_, level| atoms[level as usize])
    }

    /// ⊥ or the goal under `depth` variables, of which that of the level `rho` is the environment, from a term for each of the plan's facts.
    pub fn refutation(
        &mut self,
        (tc, kit): (&mut Tc, &mut Kit),
        (asked, it, plan): (&Asked, &Refutation, &Plan),
        (rho, depth): (u32, u32),
        proofs: &[Tm],
    ) -> Tm {
        let mut w = Writer::new(tc, kit, asked.exs, &mut self.0);
        let says = plan.says(asked);
        let mut uses = vec![0; says.len()];
        plan.sums.iter().flatten().for_each(|it| uses[it.0] += 1);
        let (mut lets, mut given) = (Vec::new(), Vec::new());
        for (j, &t) in proofs.iter().enumerate() {
            let under = depth + lets.len() as u32;
            given.push(match w.tc.m.terms.var(t) {
                Some(x) => By::Var(depth - 1 - x),
                None if uses[j] == 1 => By::Term(t, depth),
                None => {
                    let ty = w.stating(says[j], &|w, e| {
                        let e = w.reified(e, true);
                        w.ev(e, rho, under)
                    });
                    lets.push([ty, w.tc.m.shift(t, under - depth)]);
                    By::Var(under)
                }
            });
        }
        given.extend(plan.goal.map(|it| By::Denies(w.side(it.0.b))));
        let under = depth + lets.len() as u32;
        let no = w.blocks((asked, it), (&says, &given, &plan.sums), rho, under);
        w.under_lets(&lets, no)
    }

    /// That `a ≡ b`, likewise.
    pub fn equal(
        &mut self,
        (tc, kit): (&mut Tc, &mut Kit),
        (exs, a, b): (&Exs, Ex, Ex),
        (rho, depth): (u32, u32),
    ) -> Tm {
        Writer::new(tc, kit, exs, &mut self.0).same([a, b], rho, depth)
    }
}

const NUM: u32 = 0;
const AT: u32 = 1;
const UP: u32 = 2;
const ADD: u32 = 3;
const MUL: u32 = 4;
const START: u32 = 0;
const LE: u32 = 1;
const EQ: u32 = 2;

/// How a fact is added: an order, or an equation forward or back.
#[derive(Clone, Copy)]
enum Way {
    Le,
    Forth,
    Back,
}

/// The proof of a fact: the variable of this level, the path that stays at it, a term under so many variables, or none:
/// it denies the order that is to follow, which has this right side.
#[derive(Clone, Copy)]
enum By {
    Var(u32),
    Stays(u32),
    Term(Tm, u32),
    Denies(Tm),
}

/// With the factor, its sides and its proof.
type Added = (Way, Tm, [Tm; 2], By);

/// Of a node that stands under sums, successors and multiples alone.
#[derive(Clone, Copy, Default)]
struct Summand {
    named: u32,
    /// its place among the cuts, from 1
    cut: u32,
    holds_a_cut: bool,
}

/// The unknowns of an environment: the atoms, in the order in which the kernel meets them, and then the cuts, parts first.
#[derive(Default)]
struct Names {
    atoms: Vec<u32>,
    place: Map<u32, u32>,
    summands: Map<Ex, Summand>,
    cuts: Vec<Ex>,
    reified: [Map<Ex, Tm>; 2],
}

/// In units of the meter; nothing for short numbers.
pub fn price_of_a_product(a: &Int, b: &Int) -> u64 {
    let [m, n] = [a, b].map(|it| u64::from(it.bits() / 64));
    (m * n + m + n) / PRODUCTS
}

fn times(tc: &mut Tc, a: &Int, b: &Int) -> Int {
    tc.m.meter.tick(1 + price_of_a_product(a, b));
    a * b
}

/// The caller's facts in a clash, each once, with its factor.
fn summed(tc: &mut Tc, asked: &Asked, given: usize, of: &[(usize, Int)]) -> Vec<(usize, Int)> {
    let (mut all, mut place) = (Vec::<(usize, Int)>::new(), Map::default());
    for (row, k) in of.iter().filter(|it| it.0 < given) {
        for (f, j) in (asked.rows)(*row) {
            let more = times(tc, k, &j);
            let at = *place.entry(f).or_insert(all.len());
            match all.get_mut(at) {
                Some(had) => had.1 = &had.1 + &more,
                None => all.push((f, more)),
            }
        }
    }
    all.retain(|it| !it.1.is_zero());
    all
}

/// Of each block: whether a block further in uses the denial that it refutes.
fn denied_further_in(tc: &mut Tc, it: &Refutation) -> Vec<bool> {
    let (mut is, mut way, mut denied) = (vec![false; it.blocks.len()], vec![(0, 0)], Vec::new());
    while let Some((b, next)) = way.last_mut() {
        tc.m.meter.tick(1);
        if let Some(claim) = it.blocks[*b].claims.get(*next) {
            *next += 1;
            denied.push(Some(claim.1));
            way.push((claim.1, 0));
            continue;
        }
        let used = it.blocks[*b].clash.iter().filter(|c| c.0 >= it.given);
        (used.filter_map(|c| denied[c.0 - it.given])).for_each(|of| is[of] |= of != *b);
        denied.truncate(denied.len() - *next);
        denied.last_mut().map(Option::take);
        way.pop();
    }
    is
}

impl Exs {
    /// The parts of a node, and whether they are summands if it is one; of a multiple, the factor.
    fn parts(&self, e: Ex) -> ([Option<Ex>; 2], bool, Option<&Int>) {
        let number = |e| match self.node(e) {
            Node::Num(k) => Some(k),
            _ => None,
        };
        match *self.node(e) {
            Node::Num(_) | Node::At(_) => ([None; 2], false, None),
            Node::Suc(a) => ([Some(a), None], true, None),
            Node::Add(a, b) => ([Some(a), Some(b)], true, None),
            Node::Mul(a, b) => {
                let k = number(a).or(number(b));
                ([Some(a), Some(b)], k.is_some(), k)
            }
        }
    }
}

impl Names {
    fn meets(&mut self, atom: u32) {
        self.place.entry(atom).or_insert_with(|| {
            self.atoms.push(atom);
            self.atoms.len() as u32 - 1
        });
    }

    /// The atoms of the facts and of the `others`, and the cuts among the facts' summands.
    fn met(tc: &mut Tc, exs: &Exs, facts: &[Says], others: impl IntoIterator<Item = Ex>) -> Names {
        let sides = facts.iter().flat_map(|it| [(it.b, true), (it.a, true)]);
        let mut work = Vec::from_iter(sides.chain(others.into_iter().map(|e| (e, false))));
        let (mut all, mut seen) = (Names::default(), Set::default());
        work.reverse();
        while let Some((e, summand)) = work.pop() {
            tc.m.meter.tick(1);
            if let Node::At(x) = *exs.node(e) {
                all.meets(x);
                continue;
            }
            let again = if summand {
                let it = all.summands.entry(e).or_default();
                it.named += 1;
                it.named > 1
            } else {
                !seen.insert(e)
            };
            let (parts, summed, _) = exs.parts(e);
            let parts = parts.into_iter().flatten().filter(|_| !again);
            work.extend(parts.map(|p| (p, summand && summed)));
        }
        // (how many summands it has, and its height, up to the cuts)
        let mut sizes = Map::<Ex, (u64, u32)>::default();
        for e in Vec::from_iter(all.summands.sorted().into_iter().map(|it| *it.0)) {
            let (parts, summed, factor) = exs.parts(e);
            let (mut size, mut height, mut holds) = (0, 0, false);
            for p in parts.into_iter().flatten().filter(|_| summed) {
