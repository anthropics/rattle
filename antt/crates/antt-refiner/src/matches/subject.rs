















                            && !tied.contains(&On::Blank(b)) => {}
                            && !written
                            (explicit.next() == Some(before)).then_some(a)
                            (tree.name(by.label.name) == it.name).then_some(a)
                            || self.m.open_in(ty) != Open::Nothing
                        (ArgKind::Explicit(a), None | Some(None)) => {
                        (ArgKind::Named(by, a), Some(Some(it))) => {
                        _ => None,
                        continue;
                        if self.el.role(b) == Role::Free
                        let ty = self.m.type_at(cx.k, l);
                        self.m.entry_at(cx.k, l) == Entry::Let
                        }
                        }
                    && blanks.contains(&it.at)
                    && it.cx.depth() >= cx.depth()
                    (self.m.terms).mentions(t, k.depth - 1 - l, k.depth - l)
                    .any(|it| matches!(*it, ArgKind::Explicit(a) if a == t))
                    .count();
                    .filter(|&j| !matches!(row.telescope.get(j), Some(Some(_))))
                    .filter(|it| it.1.depth == cx.depth())
                    .find(|it| it.kernel == own)?;
                    .find_map(|arg| match (arg.kind, row.telescope.get(k)) {
                    .iter()
                    .iter()
                    .iter()
                    .map(|&it| self.looks.row(it))
                    .map(|it| it.0);
                    .text_of(part.value)
                    _ => false,
                    blanks.extend(matches!(tree[t], Written::Blank).then(|| tree.at(t)));
                    break;
                    Err(b)
                    Err(b) => return self.waits(On::Blank(b)),
                    further.push(Typed { value, ty });
                    if !self.el.m.terms.mentions(t, cx.index(l), cx.index(l) + 1) {
                    let (value, ty) = (self.written_at(a, cx.k), self.el.m.pi_dom(former).into());
                    let case = self.the_case(hidden);
                    let dims = self.el.m.run_of(&dims);
                    let dims = Vec::from_iter(dims.iter().map(|&r| self.el.eval(cx, r)));
                    let name = self.name(it.0.name);
                    let t = self.by_its_name(k, l, t).0;
                    let t = self.el.m.zonk(cx.k, t);
                    let t = self.m.quote_at(k, found, ty);
                    named.push(self.el.name(by.label.name));
                    None => open.push(On::Blank(b)),
                    Ok(false) => {}
                    Ok(true) => return refused(self, it),
                    return Err(ScrutineeInCase::ScrutineeUsedInACase { case }.at(self.tree.at(at)));
                    return None;
                    self.el.m.family(former, dims)
                    self.el.m.pi_cod(former, value.val)
                    Some(found) => self.el.open_in_value(found, &mut open),
                    Some(Named::Level(l)) => {
                    super::pats::label(self, name) == label
                    true
                    }
                    }
                    })
                && !matches!(tree[a], Written::Var(_))
                && !open.iter().any(|it| tied.contains(it))
                && !unread
                && (self.el).told_by_the_result(cx, e, member.level, (&all_given, place.column), ty)
                && (self.leaves_a_blank(cx, a) || self.find_text(a, call).is_some())
                && let Some(Named::Subject(k)) = self.named(cx, x)
                && matches!(self.named(cx, it.x), Some(Named::Subject(j)) if j == k)
                && matches!(tree[head], Written::Sibling(d) if self.being_compiled(cx, d).is_some())
                && outside
                && self.matches.hidden.iter().any(|it| it.x == x)
                && text.is_none_or(|t| self.el.subjects_in(cx, t).is_empty())
                (text, part) = (Some(inner), self.part_as_written(part, step)?);
                (tree[t], Some(t) != call)
                .flat_map(|it| parts.iter().map(move |&part| (it, part)))
                _ => false,
                _ => self.el.open_in_value(it.ty.val, &mut tied),
                all.push((t, k));
                continue;
                continue;
                if hangs || level.is_some_and(named) {
                if let (true, Some(t), Some(l)) = (written, tm, level) {
                if let ArgKind::Named(by, _) = it.kind {
                it => matches!(it, Written::Blank),
                it.map(|it| it.1)
                it.what == BlankOrigin::Written
                let (Written::Con(items), own) = (tree[head], Kernel::Con(self.wire_con(c))) else {
                let barred = Barred::of(self.m, x.filter(|x| x.tag() == Tag::Var));
                let before = (0..k)
                let case = self.the_case(k);
                let hangs = matches!(walk.witness(k, found, Some(ty)), Err(Ended::At(..)));
                let it = self.el.origin(b);
                let it = tree[fields].iter().find(|it| {
                let level = level.filter(|&l| l < k.depth && self.m.entry_at(k, l) == Entry::Let);
                let level = self.el.matches.outside(it.1).entry(self.el.m.terms);
                let level = self.matches.outside(hidden).entry(self.m.terms);
                let mut explicit = 0..;
                let mut walk = Walk::new(self.m, &mut self.matches.reach, &barred);
                let named = |l: u32| {
                let row = tree[items]
                let Some(inner) = text.and_then(|t| self.el.text_at(t, step)) else {
                let text = (tm, written && tm.is_some());
                let tm = self
                let x = level.map(|l| self.m.at_level(cx.k.env, l));
                match (self.el).hangs_on(cx.k, it.1, text, [part.value.val, part.ty.val]) {
                match self.el.m.solution(b) {
                met = true;
                Named::Level(l) => l < base,
                Named::Term { depth, .. } => depth <= base,
                return Err(ScrutineeInCase::CallStandsAtTheScrutinee { case }.at(self.tree.at(e)));
                return false;
                return Ok(true);
                return Ok(true);
                return refused(self, uses[0]);
                return self.waits(on);
                return Some(self.m.pi_cod(pi, arg));
                ScrutineeInCase::ScrutineeUsedInACase { case }.at(tree.at(at))
                Some(m.out().var(cx.depth - 1 - l + under))
                Step::Arg(a) => {
                Step::Dims(dims) => {
                Step::Field(_) => unreachable!("a call ends before a projection"),
                Step::Out => self.el.m.part(former, 0),
                tm = tm.map(|t| self.by_its_name(cx, l, t).0);
                tree.walk(text, |t| {
                tree[args]
                unread.extend(tree[args].iter().map(|it| it.kind));
                View::Blank(b, _) if untold(b) => {}
                View::Var(l) if l >= own => {}
                Written::Var(x) => match self.named(cx, x) {
                }
                }
                }
                }
                }
                }
                }
                });
                });
                },
                };
                };
                };
            !found
            !self.subjects_in(cx, a).is_empty()
            (cx, x) = self.m.assume(cx, self.m.type_at(cx, l));
            (Written::App(head, args), PatStep::Con(c, k)) => {
            (Written::RecordLit(fields), PatStep::Tuple(_, label)) => {
            (Written::Tuple(parts), PatStep::Tuple(k, _)) => tree[parts].get(k).copied(),
            ))
            // (a form that has waited has no copy at another subject)
            _ => None,
            _ => None,
            _ if t == m.shift(value, under) => {
            blank = Some(b);
            else {
            Err(Ended::Waits(b)) => Err(b),
            for &(at, hidden) in uses {
            for &b in &some {
            for &step in place.path.iter() {
            for &text in &texts {
            for (&it, part) in (if written { &uses } else { &all }.iter())
            for it in &tree[args] {
            found => Ok(found.is_err()),
            found |= match tree[t] {
            if it.entered_again
            if j != k {
            if let (Written::App(_, args), true) = (tree[t], self.is_printed_blank(t)) {
            if let (Written::App(head, _) | Written::Section(head, _), true) =
            if let Some(&on) = open.iter().find(|it| tied.contains(it)) {
            if let Written::Var(x) = tree[t]
            if plain
            if text.is_some_and(|t| !self.by_its_name(cx, l, t).1) {
            if uses.iter().any(in_one) {
            if written && !self.m.terms.hole(tm) && self.m.check_in(cx, tm, ty).is_err() {
            j.outside(Err(
            let (b, out) = self.blank(cx, dom, at, BlankOrigin::Written, Role::Free);
            let (depth, last) = (cx.depth, |it| Some(if it == l { cx.depth } else { it }));
            let (mut text, mut part) = (columns[place.column], args[place.column]);
            let (Some(found), k, ty) = (self.m.solution(b), self.m.row(b).cx, self.m.row(b).ty)
            let case = j.el.the_case(k);
            let dom = self.m.pi_dom(pi);
            let down = |t: Option<_>, &step| self.el.text_at(t?, step).or(t);
            let former = self.el.m.force(ty);
            let found = self.el.none_hangs(cx, some, &all);
            let in_one = |it: &(TmId, u32)| late.iter().any(|&form| within(it.0, form));
            let it = self.matches.hidden[k as usize];
            let late = &self.el.matches.late_forms;
            let met = self.compare(Site::new(cx, at, Late::Types), None, its, ty, false);
            let mut blanks = Vec::new();
            let mut open = Vec::new();
            let mut open = Vec::new();
            let outside = match it.outside {
            let pi = Some(self.m.force(of)).filter(|it| it.tag() == Tag::Pi)?;
            let some = (0..self.el.mark().blanks).filter(|_| !blanks.is_empty());
            let some = Vec::from_iter(some.map(BlankId).filter(written));
            let Some(tm) = tm else {
            let text = place.path.iter().fold(columns[place.column], down);
            let untold = |b| matches!(self.el.role(b), Role::Free | Role::Hole);
            let uses = Vec::from_iter(texts.iter().flat_map(|&t| self.el.subjects_in(cx, t)));
            let value = self.el.m.open(it.value.val);
            let within = |a: TmId, b: TmId| self.el.find_text(b, |t| t == a).is_some();
            let written = !texts.is_empty();
            let written = |&b: &BlankId| {
            match self.el.m.view(value) {
            matches!(met, Ok(Compared::Held | Compared::Waits)) && !self.is_open(b)
            Node::Blank(_) => Some(t),
            Ok(ty)
            own -= tree[places].iter().filter(|it| it.is_none()).count() as u32;
            return Ok(());
            return Ok(true);
            return Ok(true);
            self.el.open_in_value(part.value.val, &mut open);
            self.m.meter.walk(1);
            self.outside(found)?;
            Some(self.m.pi_cod(pi, out.val))
            taken.push((Vec::from_iter(text), applied.to_vec()));
            taken.push((Vec::from_iter(text), vec![part]));
            tm = tm.and_then(|tm| self.m.renamed(tm, [depth, depth + 1], &last));
            true
            ty = match *step {
            v = self.m.eval_in(cx.env, tm);
            walk.witness(cx, ty, None)
            {
            {
            {
            {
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
            };
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        (!self.matches.hidden.is_empty()).then_some(())?;
        (0..self.mark().blanks).map(BlankId).filter(free).collect()
        (args, k): (&[Val], usize),
        (given, [checked, told]): (&Arguments, [bool; 2]),
        (t, met)
        (tm, written): (Option<Tm>, bool),
        // (a later binder may show only at the argument's value)
        // (what the call leaves open is for later text to tell, but not through the type of an argument)
        // Texts, and the values that go into the term for them.
        [mut v, ty]: [Val; 2],
        all
        all.retain(|&b| self.ambient(self.origin(b).cx).compared < compared);
        applied: &[Typed<V>],
        args.iter().any(leaves).then_some(())?;
        bare.lets = Val::NONE;
        call: &Call<K>,
        cx: Cx,
        cx: Cx,
        e: TmId,
        e: TmId,
        for (texts, parts) in taken {
        for b in all {
        for it in (args[..args.len() - given.binders.len()].iter()).chain(&further) {
        for k in 0..self.matches.hidden.len() as u32 {
        for place in rec::takes_by_the_calls_choice(nodes, call.id).unwrap_or_default() {
        for step in &given.rest {
        found
        hidden: u32,
        if all.is_empty() {
        if let (Written::Section(_, places), false) = (tree[e], checked) {
        if let Some((place, _, 1..)) = rec::descends_at(nodes, call.id) {
        if let Written::App(_, args) = tree[e] {
        if self.m.entry_at(cx, l) == Entry::Let {
        if written && tm.is_some_and(|t| !self.m.infers(t)) {
        let ((columns, beyond), tree) = (self.el.by_column(member, e), self.el.tree);
        let (args, mut ty, mut further) = (&given.args, given.ty, Vec::new());
        let (mut bare, value) = (cx, self.m.value_at(cx, l));
        let (mut blank, whole) = (None, self.m.type_at(cx.k, level));
        let (mut tied, mut own) = (Vec::new(), cx.depth());
        let (tree, mut all, mut unread) = (self.tree, Vec::new(), Vec::new());
        let (tree, mut args) = (self.tree, Vec::new());
        let (tree, mut found) = (self.tree, false);
        let (trial, at) = (self.begin_trial(), self.tree.at(e));
        let (value, mut met) = (self.m.quote(bare, value), false);
        let ahead = self.el.past(ahead, member.columns.len() as u32);
        let ahead = self.el.skeleton_of(member.decl);
        let all = self.el.subjects_of(cx, e, Some(e));
        let all_given = Vec::from_iter(args.iter().chain(&further).map(|it| it.value.val));
        let barred = Barred::of(self.m, [x]);
        let call = |t| matches!(tree[t], Written::Call(_));
        let compared = self.ambient(cx).compared;
        let free = |&b: &BlankId| self.is_open(b) && self.role(b) == Role::Free;
        let its = args.iter().enumerate().try_fold(whole, |of, (j, &arg)| {
        let leaves = |&a: &TmId| {
        let left_out = left_out.filter(|it| it.0.is_some_and(|it| !named.contains(&it.name)));
        let left_out = self.el.places(ahead).zip(&further);
        let left_out = Vec::from_iter(left_out.map(|it| *it.1));
        let level = self.matches.outside(hidden).entry(self.m.terms);
        let member = &serving.block.members[call.of.0 as usize];
        let mut all = names.then(|| self.free_and_open())?;
        let mut named = Vec::new();
        let mut taken = vec![(Vec::new(), left_out), (beyond, further)];
        let mut tm = tm.map(|tm| self.m.zonk(cx, tm));
        let mut walk = Walk::new(self.m, &mut self.matches.reach, &barred);
        let mut x = self.m.at_level(cx.env, l);
        let names = self.subjects_in(cx, e).iter().any(|it| it.1 < compared);
        let plain = checked && told && given.rest.len() == further.len();
        let refused = |j: &mut Self, (at, k)| {
        let serving = self.el.serving(cx).expect("a call in a clause").clone();
        let Some(l) = level.filter(|&l| l < cx.depth) else {
        let t = self.m.rewrite(t, &mut |m, t, under| match m.node(t) {
        let text = tm;
        let told = its.zip(blank).is_some_and(|(its, b)| {
        let tree = self.tree;
        let typed = if written {
        let uses = self.subjects_of(cx, e, Some(e));
        level: u32,
        match (tree[e], step) {
        match typed.and_then(|_| walk.witness(cx, v, Some(ty))) {
        mut cx: antt_values::Cx,
        nodes: &Nodes<K>,
        Ok(())
        Ok(())
        Ok(())
        self.drop_trial(trial).does_not_count(Because::AskedAgain);
        self.m.meter.walk(self.mark().blanks.into());
        self.none_hangs(cx, all, &uses)
        self.subjects_of(cx, e, None)
        Some(all)
        Some(self.free_and_open())
        told
        tree.kids(e, |a| args.push(a));
        tree.walk(e, |t| {
        tree.walk(e, |t| {
        ty: Val,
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
        });
        });
        });
        });
        });
        };
        };
        };
        };
    ) -> Ask<()> {
    ) -> bool {
    ) -> Result<bool, BlankId> {
    /// Err: that waits. `tm`: the term of the value, in which a name that a `let` defines is read as a variable. `written`: its text
    /// names the subject; a term that does not tell its type has none at another subject.
    /// None of them has come to hang on a subject that the text names.
    /// The blanks from outside a recursive call that are open before a text that has waited in it is read, if it names a subject.
    /// The blanks that are open before a recursive call is read, if it names a subject in an argument that leaves something to be found.
    /// The term with the name of the `let` at level `l` for its value, which a solution holds in its place; and whether it is met.
    /// The text leaves something to be found: by a blank, or by a name that a `let` binds or whose type is open.
    /// The text of the part to which the step leads, if it is written so.
    /// The type `ty` of the call forces argument `k` of the function of that level, whatever the other arguments write.
    /// The written uses of such names, each with its number, but for those in a recursive call, which answers for its own.
    /// What goes into the term that serves the call does not hang on a name that is written in the call.
    /// Where the cases are entered again, every call stands at a name that is bound outside the function.
    fn by_its_name(&mut self, cx: antt_values::Cx, l: u32, t: Tm) -> (Tm, bool) {
    fn free_and_open(&mut self) -> Vec<BlankId> {
    fn hangs_on(
    fn leaves_a_blank(&mut self, cx: Cx, e: TmId) -> bool {
    fn none_hangs(&mut self, cx: Cx, all: Vec<BlankId>, uses: &[(TmId, u32)]) -> Res {
    fn subjects_in(&mut self, cx: Cx, e: TmId) -> Vec<(TmId, u32)> {
    fn subjects_of(&mut self, cx: Cx, e: TmId, call: Option<TmId>) -> Vec<(TmId, u32)> {
    fn text_at(&mut self, e: TmId, step: PatStep<K>) -> Option<TmId> {
    fn told_by_the_result(
    pub fn no_subject_has_left(&mut self, cx: Cx, e: TmId, all: Vec<BlankId>) -> Res {
    pub fn not_at_a_subject(&mut self, cx: Cx, e: TmId, base: u32) -> Res {
    pub fn open_before_a_call(&mut self, cx: Cx, e: TmId) -> Option<Vec<BlankId>> {
    pub fn open_before_a_late_text(&mut self, cx: Cx, e: TmId) -> Option<Vec<BlankId>> {
    pub fn takes_no_subject(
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A recursive call in a case of an `elim` on a name, which there means the value that was not matched (s4 §4.10).
impl El<'_, '_> {
impl Judge<'_, '_, '_> {
use antt_matches::rec;
use antt_matches::sem::{Ask, Typed};
use antt_matches::state::Nodes;
use antt_matches::text::{Call, PatStep};
use antt_tree::finding::{BlankOrigin, ScrutineeInCase};
use antt_tree::rows::Kernel;
use antt_tree::syntax::{ArgKind, Tm as Written, TmId};
use antt_values::{BlankId, Entry, Node, Open, Tag, Tm, Val, View};
use crate::unify::Compared;
use crate::wait::{Because, Late, On, Role, Site};
use crate::{Cx, El, Named, Res};
use super::calls::{Arguments, Step};
use super::witness::{Barred, Ended, Walk};
use super::{Judge, K, V};
}
}
