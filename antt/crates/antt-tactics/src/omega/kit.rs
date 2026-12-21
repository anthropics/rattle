// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The set `arith` in a call's hands: which entry is which member, and terms that apply them. Also numerals.

use crate::int::Int;
use crate::list::{Entry, Is};
use crate::tc::Tc;
use antt_tree::rows::Kernel;
use antt_values::{ConId, DataId, DefId, Lenv, Node, Tm, Val, View};
use num_bigint::BigUint;

macro_rules! members {
    ($($k:ident $module:literal $name:literal)*) => {
        /// The members, in the order of the set.
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
        pub enum K { $($k),* }

        /// Each with its name, bare and whole.
        const ALL: &[(K, &str, &str)] = &[$((K::$k, $name, concat!("Prim.Native.Nat.", $module, $name))),*];
    };
}

members! {
    Add "" "◌+◌" Mul "" "◌*◌" Sub "" "◌-◌" Div "" "◌/◌" Mod "" "◌%◌" Min "" "min" Max "" "max" Pred "" "pred" Pow "" "◌^◌"
    BothWays "Arith." "both_ways" ByContra "Arith." "by_contra" NotLe "Arith." "not-le" FromFalse "Arith." "from_false"
    LeCases "Arith." "le_cases" NeCases "Arith." "ne_cases" SubCases "Arith." "sub_cases" PredCases "Arith." "pred_cases"
    MinCases "Arith." "min_cases" MaxCases "Arith." "max_cases" ModCases "Arith." "mod_cases"
    SubSplit "Arith." "sub_split" MinSplit "Arith." "min_split" MaxSplit "Arith." "max_split"
    DivFact "Arith." "div_fact" ModFact "Arith." "mod_fact" DivAny "Arith." "div_any"
    PowNone "Arith." "pow_none" PowStep "Arith." "pow_step" PowSum "Arith." "pow_sum" PowPos "Arith." "pow_pos"
    LeMul "Arith." "le_mul"
    CompareLt "Arith." "compare-lt" CompareEq "Arith." "compare-eq" CompareGt "Arith." "compare-gt"
    Ev "Arith." "ev" Clash "Arith." "clash" Follows "Arith." "follows" Same "Arith." "same"
}

/// The size of the set.
pub const KIT: usize = ALL.len();
/// The operations stand first.
const OPERATIONS: usize = K::Pow as usize + 1;

/// Which member it is, and the item.
pub type Piece = (K, DefId);

#[derive(Clone)]
pub struct Kit {
    /// the three data types of which statements are made, as items and as terms
    pub nat: (DataId, Tm),
    pub le: (DataId, Tm),
    pub bottom: (DataId, Tm),
    pub suc: ConId,
    /// the values of `nat` and `bottom`
    pub numbers: Val,
    pub absurd: Val,
    defs: [DefId; KIT],
    /// the references that have been written
    heads: [Option<Tm>; KIT],
}

/// `None`: the entry is no bare name of a member. The place `likely` in `K` is tried first, since a set comes in its order.
pub fn piece(tc: &mut Tc, entry: &Entry, likely: usize) -> Option<Piece> {
    let Is::Name(heads) = &entry.is else {
        return None;
    };
    let ([head], false) = (&heads[..], entry.back) else {
        return None;
    };
    let row = tc.row(head);
    let (Kernel::Def(d) | Kernel::Sealed(d)) = row.kernel else {
        return None;
    };
    let named = |it: &&(K, &str, &str)| it.1 == row.name;
    let it = (ALL.get(likely).filter(named)).or_else(|| ALL.iter().find(named))?;
    (tc.looks.built_in(it.2) == Some(d)).then(|| (it.0, tc.m.def_id(d)))
}

/// Sorts the members out.
pub fn apart(tc: &mut Tc, all: impl IntoIterator<Item = Entry>) -> (Vec<Piece>, Vec<Entry>) {
    let mut likely = 0;
    let all = Vec::from_iter(all.into_iter().map(|entry| {
        let it = piece(tc, &entry, likely);
        likely = it.map_or(likely, |it| it.0 as usize + 1);
        (it, entry)
    }));
    let pieces = Vec::from_iter(all.iter().filter_map(|it| it.0));
    let others = all.into_iter().filter(|it| it.0.is_none());
    (pieces, others.map(|it| it.1).collect())
}

/// None is missing.
pub fn is_whole(pieces: &[Piece]) -> bool {
    let had = pieces.iter().fold(0u64, |had, it| had | 1 << it.0 as u32);
    had.count_ones() as usize == KIT
}

impl Kit {
    /// `None`: a member is missing, or the theorems' ℕ is not the type of the native numerals.
    pub fn of(tc: &mut Tc, pieces: &[Piece]) -> Option<Kit> {
        is_whole(pieces).then_some(())?;
        let mut defs = [pieces[0].1; KIT];
        pieces.iter().for_each(|it| defs[it.0 as usize] = it.1);
        // (a b : ℕ) → (b < a → ⊥) → a ≤ b
        let ty = tc.m.type_text(defs[K::ByContra as usize]);
        let (nat, ty) = pi(tc, ty)?;
        let (denial, order) = pi(tc, pi(tc, ty)?.1)?;
        let (bottom, le) = (pi(tc, denial)?.1, tc.m.terms.head_of(order));
        let [nat, le, bottom] = [nat, le, bottom].map(|t| Some((data(tc, t)?, t)));
        let (nat, le, bottom) = (nat?, le?, bottom?);
        let bound = tc.looks.literals("nat")?;
        (tc.sort_id(bound).0 == nat.0).then_some(())?;
        Some(Kit {
            suc: ConId(tc.m.data(nat.0).first_con.0 + 1),
            numbers: tc.m.closed(Lenv::NONE, nat.1),
            absurd: tc.m.closed(Lenv::NONE, bottom.1),
            nat,
            le,
