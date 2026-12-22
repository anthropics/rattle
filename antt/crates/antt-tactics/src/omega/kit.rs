























                let bytes = Vec::from_iter(limbs.iter().flat_map(|w| w.0.to_le_bytes()));
                let limbs = self.m.words_of(v);
                self.m.meter.tick(limbs.len() as u64 / 4);
                Some(Int::from_le_bytes(false, &bytes))
                Some(pi(tc, ty)?.1)
                Some(ty)
            _ => None,
            absurd: tc.m.closed(Lenv::NONE, bottom.1),
            bottom,
            defs,
            heads: [None; KIT],
            if second {
            le,
            nat,
            numbers: tc.m.closed(Lenv::NONE, nat.1),
            return self.m.nat_node(n);
            return Val::nat(n);
            suc: ConId(tc.m.data(nat.0).first_con.0 + 1),
            ty = rest;
            View::Big => {
            View::Nat(n) => Some(Int::from(i128::from(n))),
            }
            }
            } else {
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
        (former, tc.m.data(d).first_con)
        (it, entry)
        (tc.sort_id(bound).0 == nat.0).then_some(())?;
        // (a b : ℕ) → (b < a → ⊥) → a ≤ b
        // (a b : ℕ) → Path Ordering (compare a b) lt → a < b
        /// Each with its name, bare and whole.
        /// The members, in the order of the set.
        _ => None,
        _ => None,
        const ALL: &[(K, &str, &str)] = &[$((K::$k, $name, concat!("Prim.Native.Nat.", $module, $name))),*];
        if let Some(n) = n.to_i128().and_then(|n| u64::try_from(n).ok()) {
        if let Some(n) = small.filter(|&n| n <= Val::MAX_NAT) {
        is_whole(pieces).then_some(())?;
        let (bottom, le) = (pi(tc, denial)?.1, tc.m.terms.head_of(order));
        let (denial, order) = pi(tc, pi(tc, ty)?.1)?;
        let (former, d) = it.expect("the type of a member");
        let (nat, le, bottom) = (nat?, le?, bottom?);
        let (nat, ty) = pi(tc, ty)?;
        let [nat, le, bottom] = [nat, le, bottom].map(|t| Some((data(tc, t)?, t)));
        let answer = tc.path(less.expect("the type of a member"));
        let bound = tc.looks.literals("nat")?;
        let d = self.def(k);
        let digit = |c: &[u8]| c.iter().rev().fold(0, |d, &b| d << 8 | u32::from(b));
        let digits = Vec::from_iter(n.to_le_bytes().chunks(4).map(digit));
        let former = || Some(tc.m.terms.head_of(pi(tc, rest()?)?.0));
        let head = *self.heads[k as usize].get_or_insert_with(|| tc.def(d, &[]));
        let it = former().and_then(|t| Some((t, data(tc, t)?)));
        let it = piece(tc, &entry, likely);
        let k = self.defs[..OPERATIONS].iter().position(|&it| it == d)?;
        let less = premise().and_then(|t| tc.m.terms.children(t).last().copied());
        let mut defs = [pieces[0].1; KIT];
        let mut ty = tc.m.type_text(self.def(K::BothWays));
        let premise = || Some(pi(tc, pi(tc, pi(tc, ty)?.1)?.1)?.0);
        let rest = || {
        let small = n.to_i128().and_then(|n| u64::try_from(n).ok());
        let ty = tc.m.type_text(defs[K::ByContra as usize]);
        let ty = tc.m.type_text(self.def(k));
        let ty = tc.m.type_text(self.def(K::CompareLt));
        likely = it.map_or(likely, |it| it.0 as usize + 1);
        match self.m.view(v) {
        Node::Data(d, ..) => Some(d),
        Node::Pi(a, b) => Some((a, b)),
        pieces.iter().for_each(|it| defs[it.0 as usize] = it.1);
        pub enum K { $($k),* }
        return None;
        return None;
        return None;
        self.call(tc, K::CompareLt, &[a, b, answer])
        self.defs[k as usize]
        self.m.meter.tick(u64::from(n.bits()) / 256);
        self.m.meter.tick(u64::from(n.bits()) / 256);
        self.m.of_wide(&BigUint::from_bytes_le(&n.to_le_bytes()))
        self.mk(Node::Big(&digits))
        Some(ALL[k].0)
        Some(Kit {
        tc.app(head, args)
        tc.app(tc.m.terms.head_of(ty), &[self.nat.1, a, b])
        while let Some((_, rest)) = pi(tc, ty) {
        }
        }
        }
        }
        })
        };
    ($($k:ident $module:literal $name:literal)*) => {
    (pieces, others.map(|it| it.1).collect())
    (tc.looks.built_in(it.2) == Some(d)).then(|| (it.0, tc.m.def_id(d)))
    /// `n` is not below 0.
    /// `None`: a member is missing, or the theorems' ℕ is not the type of the native numerals.
    /// `None`: it is no numeral as it stands.
    /// A call of the member.
    /// That `a < b`, of two numerals for which it holds.
    /// The data type of the member's first or second argument: its former, and its first constructor.
    /// the references that have been written
    /// the three data types of which statements are made, as items and as terms
    /// The type `a ≡ b`, as the theorems write it.
    /// the values of `nat` and `bottom`
    /// Which of the set's operations this is.
    Add "" "◌+◌" Mul "" "◌*◌" Sub "" "◌-◌" Div "" "◌/◌" Mod "" "◌%◌" Min "" "min" Max "" "max" Pred "" "pred" Pow "" "◌^◌"
    BothWays "Arith." "both_ways" ByContra "Arith." "by_contra" NotLe "Arith." "not-le" FromFalse "Arith." "from_false"
    CompareLt "Arith." "compare-lt" CompareEq "Arith." "compare-eq" CompareGt "Arith." "compare-gt"
    defs: [DefId; KIT],
    DivFact "Arith." "div_fact" ModFact "Arith." "mod_fact" DivAny "Arith." "div_any"
    Ev "Arith." "ev" Clash "Arith." "clash" Follows "Arith." "follows" Same "Arith." "same"
    fn number(&mut self, v: Val) -> Option<Int> {
    fn number(&mut self, v: Val) -> Option<Int>;
    fn numeral(&mut self, n: &Int) -> Tm {
    fn numeral(&mut self, n: &Int) -> Tm;
    fn numeral_value(&mut self, n: &Int) -> Val {
    fn numeral_value(&mut self, n: &Int) -> Val;
    had.count_ones() as usize == KIT
    heads: [Option<Tm>; KIT],
    LeCases "Arith." "le_cases" NeCases "Arith." "ne_cases" SubCases "Arith." "sub_cases" PredCases "Arith." "pred_cases"
    LeMul "Arith." "le_mul"
    let ([head], false) = (&heads[..], entry.back) else {
    let (Kernel::Def(d) | Kernel::Sealed(d)) = row.kernel else {
    let all = Vec::from_iter(all.into_iter().map(|entry| {
    let had = pieces.iter().fold(0u64, |had, it| had | 1 << it.0 as u32);
    let Is::Name(heads) = &entry.is else {
    let it = (ALL.get(likely).filter(named)).or_else(|| ALL.iter().find(named))?;
    let mut likely = 0;
    let named = |it: &&(K, &str, &str)| it.1 == row.name;
    let others = all.into_iter().filter(|it| it.0.is_none());
    let pieces = Vec::from_iter(all.iter().filter_map(|it| it.0));
    let row = tc.row(head);
    match tc.m.node(t) {
    match tc.m.node(t) {
    MinCases "Arith." "min_cases" MaxCases "Arith." "max_cases" ModCases "Arith." "mod_cases"
    PowNone "Arith." "pow_none" PowStep "Arith." "pow_step" PowSum "Arith." "pow_sum" PowPos "Arith." "pow_pos"
    pub absurd: Val,
    pub bottom: (DataId, Tm),
    pub fn below(&mut self, tc: &mut Tc, a: Tm, b: Tm) -> Tm {
    pub fn call(&mut self, tc: &mut Tc, k: K, args: &[Tm]) -> Tm {
    pub fn data_of(&self, tc: &mut Tc, k: K, second: bool) -> (Tm, ConId) {
    pub fn def(&self, k: K) -> DefId {
    pub fn of(tc: &mut Tc, pieces: &[Piece]) -> Option<Kit> {
    pub fn operation(&self, d: DefId) -> Option<K> {
    pub fn path(&self, tc: &mut Tc, a: Tm, b: Tm) -> Tm {
    pub le: (DataId, Tm),
    pub nat: (DataId, Tm),
    pub numbers: Val,
    pub suc: ConId,
    SubSplit "Arith." "sub_split" MinSplit "Arith." "min_split" MaxSplit "Arith." "max_split"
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
    }));
    };
    };
    };
    };
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The set `arith` in a call's hands: which entry is which member, and terms that apply them. Also numerals.
/// `None`: the entry is no bare name of a member. The place `likely` in `K` is tried first, since a set comes in its order.
/// Between `Int` and the machine's numerals. A long one is paid for by its length.
/// None is missing.
/// Sorts the members out.
/// The operations stand first.
/// The size of the set.
/// Which member it is, and the item.
const OPERATIONS: usize = K::Pow as usize + 1;
fn data(tc: &Tc, t: Tm) -> Option<DataId> {
fn pi(tc: &Tc, t: Tm) -> Option<(Tm, Tm)> {
impl Kit {
impl Numerals for Tc<'_, '_> {
macro_rules! members {
members! {
pub const KIT: usize = ALL.len();
pub fn apart(tc: &mut Tc, all: impl IntoIterator<Item = Entry>) -> (Vec<Piece>, Vec<Entry>) {
pub fn is_whole(pieces: &[Piece]) -> bool {
pub fn piece(tc: &mut Tc, entry: &Entry, likely: usize) -> Option<Piece> {
pub struct Kit {
pub trait Numerals {
pub type Piece = (K, DefId);
use antt_tree::rows::Kernel;
use antt_values::{ConId, DataId, DefId, Lenv, Node, Tm, Val, View};
use crate::int::Int;
use crate::list::{Entry, Is};
use crate::tc::Tc;
use num_bigint::BigUint;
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
