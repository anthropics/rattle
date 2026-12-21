// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursive call in a case of an `elim` on a name, which there means the value that was not matched (s4 §4.10).

use super::calls::{Arguments, Step};
use super::witness::{Barred, Ended, Walk};
use super::{Judge, K, V};
use crate::unify::Compared;
use crate::wait::{Because, Late, On, Role, Site};
use crate::{Cx, El, Named, Res};
use antt_matches::rec;
use antt_matches::sem::{Ask, Typed};
use antt_matches::state::Nodes;
use antt_matches::text::{Call, PatStep};
use antt_tree::finding::{BlankOrigin, ScrutineeInCase};
use antt_tree::rows::Kernel;
use antt_tree::syntax::{ArgKind, Tm as Written, TmId};
use antt_values::{BlankId, Entry, Node, Open, Tag, Tm, Val, View};

impl El<'_, '_> {
    /// Where the cases are entered again, every call stands at a name that is bound outside the function.
    pub fn not_at_a_subject(&mut self, cx: Cx, e: TmId, base: u32) -> Res {
        for k in 0..self.matches.hidden.len() as u32 {
            let it = self.matches.hidden[k as usize];
            let outside = match it.outside {
                Named::Level(l) => l < base,
                Named::Term { depth, .. } => depth <= base,
                _ => false,
            };
            if it.entered_again
                && outside
                && matches!(self.named(cx, it.x), Some(Named::Subject(j)) if j == k)
            {
                let case = self.the_case(k);
                return Err(ScrutineeInCase::CallStandsAtTheScrutinee { case }.at(self.tree.at(e)));
            }
        }
        Ok(())
    }

    /// The written uses of such names, each with its number, but for those in a recursive call, which answers for its own.
    fn subjects_in(&mut self, cx: Cx, e: TmId) -> Vec<(TmId, u32)> {
        self.subjects_of(cx, e, None)
    }

    fn subjects_of(&mut self, cx: Cx, e: TmId, call: Option<TmId>) -> Vec<(TmId, u32)> {
        let (tree, mut all, mut unread) = (self.tree, Vec::new(), Vec::new());
        tree.walk(e, |t| {
            if let (Written::App(head, _) | Written::Section(head, _), true) =
                (tree[t], Some(t) != call)
                && matches!(tree[head], Written::Sibling(d) if self.being_compiled(cx, d).is_some())
            {
                return false;
            }
            if let (Written::App(_, args), true) = (tree[t], self.is_printed_blank(t)) {
                unread.extend(tree[args].iter().map(|it| it.kind));
            }
            if let Written::Var(x) = tree[t]
                && !unread
                    .iter()
                    .any(|it| matches!(*it, ArgKind::Explicit(a) if a == t))
                && self.matches.hidden.iter().any(|it| it.x == x)
                && let Some(Named::Subject(k)) = self.named(cx, x)
            {
                all.push((t, k));
            }
            true
        });
        all
    }

    /// The blanks from outside a recursive call that are open before a text that has waited in it is read, if it names a subject.
    pub fn open_before_a_late_text(&mut self, cx: Cx, e: TmId) -> Option<Vec<BlankId>> {
        let compared = self.ambient(cx).compared;
        let names = self.subjects_in(cx, e).iter().any(|it| it.1 < compared);
        let mut all = names.then(|| self.free_and_open())?;
        all.retain(|&b| self.ambient(self.origin(b).cx).compared < compared);
        Some(all)
    }

    /// The text of the part to which the step leads, if it is written so.
    fn text_at(&mut self, e: TmId, step: PatStep<K>) -> Option<TmId> {
        let tree = self.tree;
        match (tree[e], step) {
            (Written::Tuple(parts), PatStep::Tuple(k, _)) => tree[parts].get(k).copied(),
            (Written::RecordLit(fields), PatStep::Tuple(_, label)) => {
                let it = tree[fields].iter().find(|it| {
                    let name = self.name(it.0.name);
                    super::pats::label(self, name) == label
                });
                it.map(|it| it.1)
            }
            (Written::App(head, args), PatStep::Con(c, k)) => {
                let (Written::Con(items), own) = (tree[head], Kernel::Con(self.wire_con(c))) else {
                    return None;
                };
                let row = tree[items]
                    .iter()
                    .map(|&it| self.looks.row(it))
                    .find(|it| it.kernel == own)?;
                let before = (0..k)
                    .filter(|&j| !matches!(row.telescope.get(j), Some(Some(_))))
                    .count();
                let mut explicit = 0..;
                tree[args]
                    .iter()
                    .find_map(|arg| match (arg.kind, row.telescope.get(k)) {
                        (ArgKind::Named(by, a), Some(Some(it))) => {
                            (tree.name(by.label.name) == it.name).then_some(a)
                        }
                        (ArgKind::Explicit(a), None | Some(None)) => {
                            (explicit.next() == Some(before)).then_some(a)
                        }
                        _ => None,
                    })
            }
            _ => None,
        }
    }

    /// Err: that waits. `tm`: the term of the value, in which a name that a `let` defines is read as a variable. `written`: its text
    /// names the subject; a term that does not tell its type has none at another subject.
    fn hangs_on(
        &mut self,
        mut cx: antt_values::Cx,
        hidden: u32,
        (tm, written): (Option<Tm>, bool),
        [mut v, ty]: [Val; 2],
    ) -> Result<bool, BlankId> {
        let level = self.matches.outside(hidden).entry(self.m.terms);
        let Some(l) = level.filter(|&l| l < cx.depth) else {
            return Ok(true);
        };
        let mut x = self.m.at_level(cx.env, l);
        let text = tm;
        let mut tm = tm.map(|tm| self.m.zonk(cx, tm));
        if self.m.entry_at(cx, l) == Entry::Let {
            let (depth, last) = (cx.depth, |it| Some(if it == l { cx.depth } else { it }));
            if text.is_some_and(|t| !self.by_its_name(cx, l, t).1) {
                tm = tm.map(|t| self.by_its_name(cx, l, t).0);
            }
            tm = tm.and_then(|tm| self.m.renamed(tm, [depth, depth + 1], &last));
            let Some(tm) = tm else {
                return Ok(true);
            };
            (cx, x) = self.m.assume(cx, self.m.type_at(cx, l));
            if written && !self.m.terms.hole(tm) && self.m.check_in(cx, tm, ty).is_err() {
                return Ok(true);
            }
            v = self.m.eval_in(cx.env, tm);
        }
        if written && tm.is_some_and(|t| !self.m.infers(t)) {
            return Ok(true);
        }
        let barred = Barred::of(self.m, [x]);
        let mut walk = Walk::new(self.m, &mut self.matches.reach, &barred);
        let typed = if written {
            walk.witness(cx, ty, None)
        } else {
            Ok(ty)
        };
        match typed.and_then(|_| walk.witness(cx, v, Some(ty))) {
            Err(Ended::Waits(b)) => Err(b),
            found => Ok(found.is_err()),
        }
    }

    /// The term with the name of the `let` at level `l` for its value, which a solution holds in its place; and whether it is met.
    fn by_its_name(&mut self, cx: antt_values::Cx, l: u32, t: Tm) -> (Tm, bool) {
        let (mut bare, value) = (cx, self.m.value_at(cx, l));
        bare.lets = Val::NONE;
        let (value, mut met) = (self.m.quote(bare, value), false);
        let t = self.m.rewrite(t, &mut |m, t, under| match m.node(t) {
            Node::Blank(_) => Some(t),
            _ if t == m.shift(value, under) => {
                met = true;
                Some(m.out().var(cx.depth - 1 - l + under))
            }
            _ => None,
        });
        (t, met)
    }

    /// The blanks that are open before a recursive call is read, if it names a subject in an argument that leaves something to be found.
    pub fn open_before_a_call(&mut self, cx: Cx, e: TmId) -> Option<Vec<BlankId>> {
        (!self.matches.hidden.is_empty()).then_some(())?;
        let (tree, mut args) = (self.tree, Vec::new());
        tree.kids(e, |a| args.push(a));
        let call = |t| matches!(tree[t], Written::Call(_));
        let leaves = |&a: &TmId| {
            !self.subjects_in(cx, a).is_empty()
                && (self.leaves_a_blank(cx, a) || self.find_text(a, call).is_some())
                && !matches!(tree[a], Written::Var(_))
        };
        args.iter().any(leaves).then_some(())?;
        Some(self.free_and_open())
    }

    fn free_and_open(&mut self) -> Vec<BlankId> {
        self.m.meter.walk(self.mark().blanks.into());
        let free = |&b: &BlankId| self.is_open(b) && self.role(b) == Role::Free;
        (0..self.mark().blanks).map(BlankId).filter(free).collect()
    }

    /// None of them has come to hang on a subject that the text names.
    pub fn no_subject_has_left(&mut self, cx: Cx, e: TmId, all: Vec<BlankId>) -> Res {
        let uses = self.subjects_of(cx, e, Some(e));
        self.none_hangs(cx, all, &uses)
    }

    fn none_hangs(&mut self, cx: Cx, all: Vec<BlankId>, uses: &[(TmId, u32)]) -> Res {
        for b in all {
            self.m.meter.walk(1);
            let (Some(found), k, ty) = (self.m.solution(b), self.m.row(b).cx, self.m.row(b).ty)
            else {
                continue;
            };
            for &(at, hidden) in uses {
                let level = self.matches.outside(hidden).entry(self.m.terms);
                let x = level.map(|l| self.m.at_level(cx.k.env, l));
                let barred = Barred::of(self.m, x.filter(|x| x.tag() == Tag::Var));
                let mut walk = Walk::new(self.m, &mut self.matches.reach, &barred);
                let hangs = matches!(walk.witness(k, found, Some(ty)), Err(Ended::At(..)));
                let level = level.filter(|&l| l < k.depth && self.m.entry_at(k, l) == Entry::Let);
                let named = |l: u32| {
                    let t = self.m.quote_at(k, found, ty);
