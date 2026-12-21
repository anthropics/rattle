// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms that compute once an equation tells the form of a part.

use super::equal::COMPUTED;
use super::facts::From;
use super::says::Says;
use super::terms::{Brought, Head, N};
use super::told::Count;
use super::trail::{Number, Once, Row, Stack, undone};
use super::{Search, Try};
use crate::omega::kit::K;
use antt_values::{Tag, Val};

/// The greatest numeral, told by an equation, at which a recursion runs at once.
const RUNS: i128 = 1_000;

/// How many terms a row of computations may bring at once, and how often that is doubled while other means wait.
const ROW: u32 = 64;
const DOUBLED: u64 = 2;
/// How many terms all rows together may bring at once, since a row may branch.
const WIDE: u64 = 2_000;
/// The steps that one turn of a recursion is taken to cost.
const A_TURN: i128 = 2;

/// The steps within which a term computes at once.
const QUICK: u64 = 10_000;

/// The terms that stand for parts, each with the position of the part.
type By = [Option<(u32, N)>; 2];

undone! {
    pub struct Computed {
        /// applications, each with a function at which it was computed
        applied: Once<(N, N)>,
        /// for a term that has computed to an application: the number of that, plus one
        came_to: Row<u32>,
        /// values whose proofs have been taken in as facts
        held: Once<N>,
        /// for a term: how many terms were brought by the row of computations that led to it, each on what the one before had brought;
        /// one step counts for a quarter of `ROW` at most
        after: Row<u32>,
        /// for a term: how many turns of recursions, at values that cases gave, have led to it
        pub(super) turns: Row<u8>,
        /// how often the length allowed to such a row has been doubled
        doubled: Number,
        /// how many terms computing had brought when the equations were last taken up
        pub(super) began: Number,
        /// terms whose turn has not come, and how many of them have been taken up again
        put_off: Stack<N>,
        taken_up: Number,
        /// recursions at long numerals, likewise
        long: Stack<(N, N)>,
        run: Number,
        /// and computations that were not quick
        slow: Stack<(N, By)>,
        resumed: Number,
    }
}

impl Search<'_, '_, '_> {
    pub(super) fn look_again(&mut self, n: N) {
        let may = matches!(
            self.head(n),
            Head::App | Head::Op(_) | Head::Suc | Head::Proj(_) | Head::Elim(_)
        );
        if may && !self.is(n, COMPUTED) {
            self.equal.may_compute.push(n);
        }
    }

    pub(super) fn compute(&mut self, n: N) -> Try {
        if self.is(n, COMPUTED) {
            return Ok(());
        }
        if self.may_wait() && self.waits_its_turn(n) {
            self.computed.put_off.push(n);
            return Ok(());
        }
        let first = self.form(self.kid(n, 0));
        match (self.head(n), first.map(|it| (it, self.head(it)))) {
            (Head::App, Some((it, _))) if self.node(it).val.tag() == Tag::Lam => {
                for f in self.class(self.kid(n, 0)) {
                    let lam = self.node(f).val.tag() == Tag::Lam;
                    if lam && self.computed.applied.insert((n, f)) {
                        self.computes_at(n, [Some((0, f)), None]);
                    }
                }
            }
            // (a function has computed to a call that is short of this argument)
            (Head::App, None)
                if let Some(f) = self.computed.came_to.get(self.kid(n, 0).0).checked_sub(1)
                    && self.computed.applied.insert((n, N(f))) =>
            {
                self.computes_at(n, [Some((0, N(f))), None])
            }
            (Head::Suc, Some((it, Head::Num(_)))) => self.once(n, [Some((0, it)), None]),
            (Head::Op(_), _) => self.operates(n),
            (Head::Proj(_), Some((it, Head::Rec(_))))
            | (Head::Elim(_), Some((it, Head::Con(_) | Head::Num(_) | Head::Suc | Head::Lit(_)))) =>
            {
                let long = (self.numeral(it)).is_some_and(|k| k.to_i128().is_none_or(|k| k > RUNS));
                if long && self.recurs(n) {
                    self.computed.long.push((n, it));
                    return Ok(());
                } else if self.is_leaned_on(n, 0) {
                    self.becomes(n, COMPUTED);
                    return self.computes_across(n, it);
                }
                self.once(n, [Some((0, it)), None]);
                return self.know_what_it_holds(it);
            }
            _ if self.lines.some_move.0 => return self.carry(n),
            _ => {}
        }
        Ok(())
    }

    pub(super) fn waits_its_turn(&self, n: N) -> bool {
        let (after, doubled) = (
            self.computed.after.get(n.0),
            self.computed.doubled.0.min(31),
        );
        let wide = (self.equal.computed.0 - self.computed.began.0) >> doubled >= WIDE;
        after >> doubled >= ROW || wide && after >= ROW / 4
    }

    /// Joins a call of a function with the call of each function that is known equal to it and written otherwise, which keys may fit.
    pub fn call_equal_functions(&mut self) -> bool {
        let mut more = false;
        for n in self.equal.seen.so_far() {
            self.toil(1);
            let f = (self.head(n) == Head::App).then(|| self.kid(n, 0));
            for g in f.map_or(Vec::new(), |f| self.class(f)).into_iter().skip(1) {
                let named = matches!(self.head(g), Head::App | Head::Const(..) | Head::Var(..));
                let own = self.kid(n, 0);
                let other = self.top(own) != self.top(g) || !self.congruent(own, g);
                if named && other && self.computed.applied.insert((n, g)) {
                    self.computes_at(n, [Some((0, g)), None]);
                    more = true;
                }
            }
        }
        more
    }

    /// Takes in the proofs that a value of a sum of statements, such as a decision, holds of its side.
    fn know_what_it_holds(&mut self, it: N) -> Try {
        let Head::Con(c) = self.head(it) else {
            return Ok(());
        };
        let written = |&n: &N| !matches!(self.head(n), Head::Var(..) | Head::Num(_) | Head::Con(_));
        if !(self.typed(c) && self.fields(it).iter().any(written) && self.computed.held.insert(it))
        {
            return Ok(());
        }
        let ty = self.type_of(it);
        let says = ty.some().map(|ty| self.stated(ty));
        let sides = says
            .filter(|&it| self.says(it) == Says::Sum)
            .map(|it| self.sides(it));
        let at = self.tc.m.con_ref(c).at as usize;
        let side = sides.and_then(|it| it[at].clone()).unwrap_or_default();
        for (&says, field) in side.iter().zip(self.fields(it).to_vec()) {
            if let Says::Eq(..) | Says::Le(..) | Says::Implies(..) = self.says(says) {
                let by = self.val(self.shown(field), self.ty(says));
                self.know(says, by, From::Case)?;
            }
        }
        Ok(())
    }

    fn once(&mut self, n: N, by: [Option<(u32, N)>; 2]) {
        self.becomes(n, COMPUTED);
        self.computes_at(n, by);
    }

    /// The value of the term with these terms in place of its parts.
    pub(super) fn with_parts(&mut self, n: N, by: &[(u32, N)]) -> Val {
        let mut parts = Vec::from_iter(self.kids(n).iter().map(|&it| self.shown(it)));
        (by.iter()).for_each(|&(k, it)| parts[k as usize] = self.shown(it));
        self.rebuilt(n, &parts)
    }

    /// Reads a value to which the terms `n` have led, at the longest of their chains of instances.
    pub(super) fn read_from(&mut self, n: &[N], v: Val, ty: Val) -> N {
