// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blanks of recursive calls, read as text where they are forced (matches §11.2a).

use super::calls::{Met, Serving, Step};
use super::witness::{Barred, Walk};
use super::{Judge, K};
use crate::{Cx, El, Res};
use antt_matches::rec;
use antt_matches::sem::{Ask, LeafName};
use antt_matches::text::{Body, Call, CallArg, Clause, Function, Pat, PatVar};
use antt_tree::Finding;
use antt_tree::finding::{Aside, Thing};
use antt_tree::syntax::TmId;
use antt_values::hash::Map;
use antt_values::limit::Meter;
use antt_values::{ConId, Entry, Held, Kind, Machine, Open, Subst, Tag, Tm, Val, View};

/// The price, in steps, of looking at a part of a value.
const A_PART: u64 = 64;

/// What the run has found.
pub struct Reading {
    /// by call and column
    texts: Map<(TmId, u32), CallArg<K>>,
    /// of those that the cases of a catch-all read: whether they read otherwise, and what may serve them all
    copied: Map<(TmId, u32), (bool, Vec<Near>)>,
    /// the refusal of the recursion
    pub first: Finding,
    /// a text rests on what an instance can move
    unstable: bool,
    /// the body at hand is read for one case of a catch-all
    pub in_a_copy: bool,
    /// the run has served calls before it came to read them
    pub turned: bool,
}

/// A text of the clause whose value may be the blank's, and whether it is.
type Near = (CallArg<K>, bool);

impl Reading {
    pub fn after(first: Finding) -> Reading {
        let (texts, copied, unstable, in_a_copy, turned) = Default::default();
        Reading {
            texts,
            copied,
            first,
            unstable,
            in_a_copy,
            turned,
        }
    }

    /// What the cases of a catch-all read otherwise is "anything else", if no text serves them all.
    fn note(&mut self, blank: (TmId, u32), text: CallArg<K>, near: Vec<Near>) {
        let known = self.texts.entry(blank).or_insert_with(|| text.clone());
        let all = (self.copied.entry(blank)).or_insert_with(|| (false, near.clone()));
        all.1.retain_mut(|(it, fits)| {
            let here = near.iter().find(|here| same(it, &here.0));
            here.inspect(|here| *fits &= here.1).is_some()
        });
        if !same(known, &text) {
            (*known, all.0) = (CallArg::Other, true);
        }
    }

    /// The refusal, and whether it stands.
    pub fn put_into(mut self, calls: &mut [Vec<(TmId, Call<K>)>]) -> (Finding, bool) {
        for (e, call) in calls.iter_mut().flatten() {
            for (arg, j) in call.args.iter_mut().zip(0..) {
                *arg = self.texts.get(&(*e, j)).unwrap_or(arg).clone();
                let otherwise = self.copied.get(&(*e, j)).filter(|it| it.0);
                match otherwise.and_then(|it| it.1.first()) {
                    Some((text, true)) => *arg = text.clone(),
                    near => self.unstable |= near.is_some(),
                }
            }
        }
        let unread = |it| matches!(self.texts.get(&it), None | Some(CallArg::Blank));
        let stands = self.unstable || self.first.blank_of_a_call.is_some_and(unread);
        (self.first, stands)
    }
}

fn same(a: &CallArg<K>, b: &CallArg<K>) -> bool {
    use CallArg::*;
    let mut todo = vec![(a, b)];
    while let Some(pair) = todo.pop() {
        match pair {
            (Blank, Blank) | (Other, Other) => {}
            (Variable(x, _), Variable(y, _)) if x == y => {}
            (
                Con {
                    cons,
                    explicit,
                    named,
                },
                Con {
                    cons: c,
                    explicit: e,
                    named: n,
                },
            ) if cons == c && explicit.len() == e.len() => {
                todo.extend(explicit.iter().zip(e));
                todo.extend(named.iter().zip(n).map(|(a, b)| (&a.1, &b.1)));
            }
            (Tuple(a, _), Tuple(b, _)) if a.len() == b.len() => todo.extend(a.iter().zip(b)),
            _ => return false,
        }
    }
    true
}

fn written_again(meter: &Meter, p: &Pat<K>) -> CallArg<K> {
    meter.probe();
    let again = |p| written_again(meter, p);
    match p {
        Pat::Variable { name, .. }
        | Pat::Dimension {
            name: Some(name), ..
        } => CallArg::Variable(*name, 0),
        Pat::Blank { .. } | Pat::Dimension { .. } => CallArg::Blank,
        Pat::Con {
            cons,
            explicit,
            named,
            ..
        } => CallArg::Con {
            cons: cons.clone(),
            explicit: explicit.iter().map(again).collect(),
            named: (named.iter().filter(|it| !it.passed_over))
                .map(|it| (it.positions.clone(), again(&it.pat)))
                .collect(),
        },
        Pat::Tuple { parts, labels, .. } => {
            CallArg::Tuple(parts.iter().map(again).collect(), labels.clone())
        }
        Pat::WithHypothesis { field, .. } => again(field),
    }
}

/// A value and its type.
type Typed = (Val, Val);

/// A call in one branch of the faces above it.
struct Branch {
    cx: Cx,
    face: Subst,
    /// all that is assumed there
    assumed: Val,
    /// how many variables that fixes
    fixed: usize,
    /// the call, and where it was met
    tm: Tm,
    met: Cx,
    args: Vec<Typed>,
}

impl El<'_, '_> {
    /// Each blank that has been solved is looked at where its call stands.
    pub fn read_the_blanks(
        &mut self,
        leaf: &Serving,
        names: &[LeafName<K>],
        mut met: Vec<Met>,
    ) -> Res {
        met.sort_by_key(|it| it.0);
        for all in met.chunk_by(|a, b| a.0 == b.0) {
            let mut j = Judge::new(self, leaf.leaf, &leaf.text);
            (j.base, j.own) = (leaf.base, leaf.own.clone());
            let mut reading = leaf.block.reading.take().expect("this run");
            reading.unstable |= j.read_one(leaf, names, all, &mut reading).is_err();
            leaf.block.reading.replace(Some(reading));
            j.refusal.take().map_or(Ok(()), Err)?;
        }
        Ok(())
    }
}

impl Judge<'_, '_, '_> {
    /// The answer in each branch.
    fn in_each<B, R>(
        &mut self,
        all: &[(&Branch, B)],
        mut ask: impl FnMut(&mut Self, &B) -> Ask<R>,
    ) -> Ask<Vec<R>> {
        let each = |(branch, it): &(&Branch, B)| {
            (self.cx, self.face) = (branch.cx, branch.face);
            ask(self, it)
        };
        all.iter().map(each).collect()
    }

    fn read_one(
        &mut self,
        leaf: &Serving,
        names: &[LeafName<K>],
        met: &[Met],
        reading: &mut Reading,
    ) -> Ask<()> {
        let call = &leaf.block.calls[leaf.clause][&met[0].0];
        let mut all = leaf
            .block
            .functions
            .iter()
            .flat_map(|f| f.clauses.iter().map(move |c| (f, c)));
        let (f, clause) = all.nth(leaf.clause).expect("its clause");
        let (outer, mut branches) = (self.cx, Vec::new());
        for &(_, cx, tm) in met {
            (self.cx, self.face) = (cx, self.el.faces_since(outer, cx));
            let (face, m) = (self.face, &mut *self.el.m);
            let new = |m: &Machine, l| {
                m.entry_at(cx.k, l) == Entry::Fixed
                    && (l >= outer.depth() || m.entry_at(outer.k, l) != Entry::Fixed)
            };
            let mut map = Vec::from_iter(
                (m.cube_levels(cx.k))
                    .filter(|&l| new(m, l))
                    .map(|l| (l, m.at_level(cx.k.env, l))),
            );
            let assumed = m.substitution(&mut map, Held::NONE);
            let (fixed, assumed) = (m.entries(assumed).count(), m.clause(assumed));
            let args = self
                .arguments(call, tm)?
                .args
                .iter()
                .map(|it| (it.value.val, it.ty.val))
                .collect();
            branches.push(Branch {
                cx: self.cx,
                face,
                assumed,
                fixed,
                tm,
                met: cx,
                args,
            });
        }
        // (a branch that lies within another is no branch of its own; it fixes more)
        let within = |m: &mut Machine, a: &Branch, b: &Branch| {
            b.fixed < a.fixed && m.entails(a.assumed, b.assumed) && !m.entails(b.assumed, a.assumed)
        };
        let own = Vec::from_iter(
            branches
                .iter()
                .filter(|a| !branches.iter().any(|b| within(self.el.m, a, b))),
        );
        let outside = (0..self.base).map(|l| self.el.m.at_level(outer.k.env, l));
        let outside = Barred::of(
            self.el.m,
            outside.filter(|x| x.tag() <= Tag::Dim && x.flags() != 0),
        );
        let moves = own
            .iter()
            .any(|it| Walk::new(self.el.m, &mut self.el.matches.reach, &outside).names(it.assumed));
        for j in (0..call.args.len()).filter(|&j| matches!(call.args[j], CallArg::Blank)) {
            let told = Vec::from_iter(own.iter().filter(|it| self.el.is_told(it.tm, j)));
            let solved = told
                .into_iter()
                .map(|&it| (it, (self.el.m.open(it.args[j].0), it.args[j].1)));
            let solved = Vec::from_iter(solved);
            let solved = Vec::from_iter(
                solved
                    .into_iter()
                    .filter(|it| self.kind(it.1.0) != Some(Kind::Blank) && it.1.0 != Val::DEAD),
            );
            // (what hangs on a hole is not forced yet)
            let waits = |it: &(_, Typed)| self.el.m.open_in(it.1.0) == Open::Terms;
            if solved.is_empty() || self.el.sketch && solved.iter().any(waits) {
                continue;
            }
            // (nor is what hangs on a blank that went with a tactic's entry)
            if solved.iter().any(|it| self.holds_what_is_gone(it.0, j)) {
                continue;
            }
            // (behind all that is matched no node reads its text)
            let plain = |c: &Clause<K>| {
                c.body == Body::Term
                    && (j..call.args.len()).all(|k| rec::names_beneath(f, c, k).is_none())
            };
            let data =
                |j: &mut Self, r: &Typed| j.head(r.1).map(|ty| j.kind(ty) == Some(Kind::Data));
            let behind = !moves
                && leaf.block.members.len() == 1
                && f.clauses.iter().all(plain)
                && (self.in_each(&solved, data).inspect_err(|_| self.go_on()))
                    .is_ok_and(|all| !all.contains(&false));
            (self.cx, self.face) = (outer, Subst::ID);
            let at = ((f, clause, j), met[0].0, [moves, behind]);
            match self.read_a_blank(leaf, names, at, &solved, reading) {
                Err(_) if behind && self.drive.waited.is_some() => self.go_on(),
                read => read?,
            }
        }
        Ok(())
    }

    fn holds_what_is_gone(&mut self, it: &Branch, j: usize) -> bool {
        let steps = self.el.spine(it.tm).1;
        let mut plain = steps.iter().take_while(|it| matches!(it, Step::Arg(_)));
        let Some(&Step::Arg(arg)) = plain.nth(j) else {
            return false;
        };
        self.el.m.given_up_met = None;
        self.el.m.zonk(it.met.k, arg);
        self.el.m.given_up_met.take().is_some()
    }

    /// Notes the text for the blank of call `e` at column `j`. `moves`: the faces above it may; `behind`: no node reads that text.
    fn read_a_blank(
        &mut self,
        leaf: &Serving,
        names: &[LeafName<K>],
