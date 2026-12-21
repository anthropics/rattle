

























                        return Ok(true);
                        || !fixed(m, &mut self.el.matches.reach, &moved, ty, None) =>
                        || recursion.contains(&l)
                    && (j..call.args.len()).all(|k| rec::names_beneath(f, c, k).is_none())
                    && (l >= outer.depth() || m.entry_at(outer.k, l) != Entry::Fixed)
                    .filter(|&l| new(m, l))
                    .filter(|it| self.kind(it.1.0) != Some(Kind::Blank) && it.1.0 != Val::DEAD),
                    .into_iter()
                    .is_ok_and(|all| !all.contains(&false));
                    .map(|l| (l, m.at_level(cx.k.env, l))),
                    CallArg::Blank => CallArg::Other,
                    cons,
                    cons: c,
                    explicit,
                    explicit: e,
                    if l < self.base
                    if self.apart(xs[k], ys[k], deep - 1)? {
                    j.el.m.view(ty),
                    moved.push(x)
                    named,
                    named: n,
                    near => self.unstable |= near.is_some(),
                    Some((text, true)) => *arg = text.clone(),
                    text => text,
                    Type(_) | Pi(..) | Ext(..) | Record(..) | RecTy(..)
                    }
                && (self.in_each(&solved, data).inspect_err(|_| self.go_on()))
                && f.clauses.iter().all(plain)
                && leaf.block.members.len() == 1
                (m.cube_levels(cx.k))
                (shaped, apart) = (all.iter().flatten().next().cloned(), true);
                )
                *arg = self.texts.get(&(*e, j)).unwrap_or(arg).clone();
                .args
                .arguments(call, tm)?
                .collect(),
                .collect();
                .contains(&false),
                .filter(|a| !branches.iter().any(|b| within(self.el.m, a, b))),
                .in_each(solved, |j, &r| j.apart(r, p, 0))?
                .into_iter()
                .iter()
                .iter()
                .map(|&it| (it, (self.el.m.open(it.args[j].0), it.args[j].1)));
                .map(|it| (it.positions.clone(), again(&it.pat)))
                .map(|it| (it.value.val, it.ty.val))
                .map(|it| it.0),
                _ => {}
                all.extend((!matches!(text, CallArg::Blank)).then_some((text, fields[k])));
                args,
                assumed,
                c.body == Body::Term
                Con {
                Con {
                continue;
                continue;
                cx: self.cx,
                Entry::Dim | Entry::Cof if l < self.base => moved.push(x),
                Entry::Var
                Err(_) if behind && self.drive.waited.is_some() => self.go_on(),
                face,
                false
                false => explicit.push(text),
                fixed,
                for k in self.parts_of(c).filter(|_| deep > 0) {
                judge.by_its_shape((f, clause, j), r, p, deep)
                let again = |p| match written_again(&self.el.m.meter, p) {
                let otherwise = self.copied.get(&(*e, j)).filter(|it| it.0);
                let text = written_again(&self.el.m.meter, text);
                m.entry_at(cx.k, l) == Entry::Fixed
                match otherwise.and_then(|it| it.1.first()) {
                matches!(
                met: cx,
                near.push((text, fits));
                read => read?,
                return false;
                return Ok(CallArg::Variable(name, 0));
                return Ok(found);
                return Ok(Some(fields[k]));
                self.parts_written((f, clause, j), fields[k], way, all)?;
                solved
                Some(rec::part_written(f, clause, j, &way).map_or(CallArg::Other, again))
                tm,
                todo.extend(explicit.iter().zip(e));
                todo.extend(named.iter().zip(n).map(|(a, b)| (&a.1, &b.1)));
                true => named.push((vec![Some(k)], text)),
                use View::*;
                v.tag() == Tag::Var && j.el.m.aux(v) >= j.base && j.kind(ty) == Some(Kind::Data);
                {
                |j: &mut Self, r: &Typed| j.head(r.1).map(|ty| j.kind(ty) == Some(Kind::Data));
                }
                }
                }
                },
                },
                };
            && matches!(before, None | Some(CallArg::Blank));
            (
            (*known, all.0) = (CallArg::Other, true);
            (Blank, Blank) | (Other, Other) => {}
            (j.base, j.own) = (leaf.base, leaf.own.clone());
            (None, None) => x.is_some() && y.is_some() && x != y,
            (None, Some(_)) => x.is_some(),
            (self.cx, self.face) = (branch.cx, branch.face);
            (self.cx, self.face) = (cx, self.el.faces_since(outer, cx));
            (self.cx, self.face) = (outer, Subst::ID);
            (Some((c, xs)), Some((d, ys))) if c == d => {
            (Some(_), None) => y.is_some(),
            (Some(_), Some(_)) => true,
            (Some(p), Some(_)) if !apart && refused => !self
            (Tuple(a, _), Tuple(b, _)) if a.len() == b.len() => todo.extend(a.iter().zip(b)),
            (Variable(x, _), Variable(y, _)) if x == y => {}
            ) if cons == c && explicit.len() == e.len() => {
            );
            );
            ..
            .1
            .any(|it| Walk::new(self.el.m, &mut self.el.matches.reach, &outside).names(it.assumed));
            .block
            .collect::<Option<Vec<_>>>();
            .con(c)
            .enumerate()
            .expect("a constructor of its own type")
            .fields
            .flat_map(|f| f.clauses.iter().map(move |c| (f, c)));
            .functions
            .in_each(all, |j, &r| j.taken_apart(r))?
            .into_iter()
            .iter()
            .iter()
            .iter()
            .then(|| label.read(self, label.columns[j]))
            .transpose()?;
            // (at a name, one reading that is apart from it moves the argument for all)
            // (behind all that is matched no node reads its text)
            // (nor is what hangs on a blank that went with a tactic's entry)
            // (what hangs on a hole is not forced yet)
            _ => None,
            _ => return false,
            _ => shaped.is_some(),
            _ if leaf.case.is_empty() || apart || left.is_some_and(Vec::is_empty) => {}
            ask(self, it)
            b.fixed < a.fixed && m.entails(a.assumed, b.assumed) && !m.entails(b.assumed, a.assumed)
            branches
            branches.push(Branch {
            c,
            CallArg::Tuple(parts.iter().map(again).collect(), labels.clone())
            cons,
            cons,
            cons: cons.clone(),
            copied,
            explicit,
            explicit,
            explicit: explicit.iter().map(again).collect(),
            fields.iter().map(|it| (it.value.val, it.ty.val)).collect(),
            first,
            fixed(m, reach, &moved, ty, None) && fixed(m, reach, &moved, v, Some(ty))
            for (arg, j) in call.args.iter_mut().zip(0..) {
            here.inspect(|here| *fits &= here.1).is_some()
            if !self.apart(r, fields[k], deep)? {
            if !self.in_each(all, |j, &r| j.equal(r, it))?.contains(&false) {
            if beneath.is_none() {
            if fits || lasts && self.in_each(solved, apart)?.contains(&false) {
            if let found @ Some(_) = self.first_part_like(r, fields[k], way, deep - 1)? {
            if let Some(text) = rec::part_written(f, clause, j, way) {
            if m.open_in(v).max(m.open_in(ty)) != Open::Nothing {
            if solved.is_empty() || self.el.sketch && solved.iter().any(waits) {
            if solved.iter().any(|it| self.holds_what_is_gone(it.0, j)) {
            in_a_copy,
            j.refusal.take().map_or(Ok(()), Err)?;
            leaf.block.reading.replace(Some(reading));
            let (at, of) = (self.el.tree.at(e), Thing::Decl(member.decl));
            let (face, m) = (self.face, &mut *self.el.m);
            let (fixed, assumed) = (m.entries(assumed).count(), m.clause(assumed));
            let (v, ty) = (j.head(it.0)?, j.head(it.1)?);
            let (v, ty) = (m.subst(v, self.face), m.subst(ty, self.face));
            let (x, ty) = (m.at_level(cx.env, l), m.type_at(cx, l));
            let alike = |it: &Option<_>| matches!((it, &all[0]), (Some(a), Some(b)) if same(a, b));
            let all = self.in_each(solved, |judge, &r| {
            let apart = |j: &mut Self, &r: &Typed| j.apart(r, it, deep);
            let args = self
            let assumed = m.substitution(&mut map, Held::NONE);
            let at = ((f, clause, j), met[0].0, [moves, behind]);
            let barred = Barred::of(m, moved.iter().copied()).and_constants(looks);
            let behind = !moves
            let beneath = rec::names_beneath(f, clause, j);
            let data =
            let fields = Vec::from_iter(all.iter().zip(&heads).map(|(it, head)| (it.0, head.1[k])));
            let fits = !(self.in_each(solved, |j, &r| j.equal(r, it))?).contains(&false);
            let here = near.iter().find(|here| same(it, &here.0));
            let it = Aside::BlankIsNotFixed(at, of, left_out, j as u32 + 1);
            let left_out = member.columns[j].map_or(Thing::None, |it| Thing::Label(it.0, it.1));
            let member = &leaf.block.members[call.of.0 as usize];
            let mut j = Judge::new(self, leaf.leaf, &leaf.text);
            let mut map = Vec::from_iter(
            let mut reading = leaf.block.reading.take().expect("this run");
            let new = |m: &Machine, l| {
            let own =
            let plain = |c: &Clause<K>| {
            let reach = &mut self.el.matches.reach;
            let solved = told
            let solved = Vec::from_iter(
            let solved = Vec::from_iter(solved);
            let text = self.as_text(&fields, names, deep - 1)?;
            let told = Vec::from_iter(own.iter().filter(|it| self.el.is_told(it.tm, j)));
            let waits = |it: &(_, Typed)| self.el.m.open_in(it.1.0) == Open::Terms;
            match decl.implicit {
            match m.entry_at(cx, l) {
            match self.read_a_blank(leaf, names, at, &solved, reading) {
            name: Some(name), ..
            named,
            named,
            named: (named.iter().filter(|it| !it.passed_over))
            names.retain(|it| beneath.iter().flatten().any(|x| *x == it.0));
            None => j.head(r.1).map(|ty| {
            None => self.as_text(solved, &names, deep)?,
            None => written.extend(names.iter().map(|it| (CallArg::Variable(it.0, 0), it.1))),
            Ok(j.out_of_reach(&leaf.recursion, &[&looked_at[..], &[r]].concat()))
            Ok(own.then(|| j.el.m.aux(v)))
            outside.filter(|x| x.tag() <= Tag::Dim && x.flags() != 0),
            reading.first = reading.first.clone().aside(it);
            reading.note((e, j as u32), CallArg::Blank, Vec::new());
            reading.unstable |= j.read_one(leaf, names, all, &mut reading).is_err();
            recs.filter(|it| it.1.as_ref().is_some_and(|r| r.doms == 0))
            return false;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(CallArg::Other);
            return Ok(false);
            return Ok(None);
            return Ok(None);
            return Ok(self.apart(r, p, deep)?.then_some(CallArg::Other));
            self.el.m,
            shaped = all[0].clone().filter(|_| all.iter().all(alike));
            Some(p) => j.equal(r, p),
            Some(p) => self.parts_written((f, clause, j), p, &mut Vec::new(), &mut written)?,
            Some(part) if self.equal(r, part)? => {
            Some(text) => text,
            texts,
            turned,
            ty => self.converts(None, a.1, ty)? && self.converts(Some(ty), a.0, b.0)?,
            unstable,
            Val::INTERVAL => self.amb(a.0) == self.amb(b.0),
            Walk::new(m, reach, &barred).if_any(cx, v, ty).is_some()
            way.pop();
            way.pop();
            way.push((c, decl.fields[..k].iter().filter(|it| !it.implicit).count()));
            way.push((c, decl.fields[..k].iter().filter(|it| !it.implicit).count()));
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
            }),
            });
            })?;
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        ((f, clause, j), e, [moves, behind]): ((&Function<K>, &Clause<K>, usize), TmId, [bool; 2]),
        (f, clause, j): (&Function<K>, &Clause<K>, usize),
        (f, clause, j): (&Function<K>, &Clause<K>, usize),
        (self.cx, self.face) = (outer, Subst::ID);
        (self.first, stands)
        )
        )))
        );
        );
        .into_iter()
        // (a branch that lies within another is no branch of its own; it fixes more)
        // (a case may have one value for two parts, and has taken the first)
        // (as it stands at the leaf)
        // (the refusal is that of the first case in which the blank does not stay)
        all.1.retain_mut(|(it, fits)| {
        all.iter().all(|&(v, ty)| {
        all.iter().map(each).collect()
        all: &[(&Branch, B)],
        all: &[(&Branch, Typed)],
        all: &mut Vec<(CallArg<K>, Typed)>,
        deep: usize,
        deep: usize,
        deep: usize,
        else {
        for &(_, cx, tm) in met {
        for &(name, it) in names {
        for (e, call) in calls.iter_mut().flatten() {
        for (k, decl) in declared
        for (text, it) in written {
        for all in met.chunk_by(|a, b| a.0 == b.0) {
        for j in (0..call.args.len()).filter(|&j| matches!(call.args[j], CallArg::Blank)) {
        for k in self.parts_of(c) {
        for k in self.parts_of(c) {
        for l in 0..cx.depth {
        if !same(known, &text) {
        if !self.in_each(solved, stays)?.contains(&false) {
        if !stable && behind {
        if !stable {
        if a == b {
        if let Some(p) = p {
        if rec::names_beneath(f, clause, j).is_none() {
        if self.kind(ty) != Some(Kind::Data) || v.neutral() || v.tag() == Tag::Obj {
        leaf: &Serving,
        leaf: &Serving,
        leaf: &Serving,
        let (c, fields) = self.el.m.as_con(v).expect("a constructor");
        let (cons, explicit, named) = (vec![c], explicit.into(), named.into());
        let (cx, m, looks) = (self.cx.k, &mut *self.el.m, self.el.looks);
        let (f, clause) = all.nth(leaf.clause).expect("its clause");
        let (mut explicit, mut named) = (Vec::new(), Vec::new());
        let (mut shaped, mut apart) = (None, false);
        let (mut written, mut near) = (Vec::new(), Vec::new());
        let (outer, call) = (self.cx, &leaf.block.calls[leaf.clause][&e]);
        let (outer, mut branches) = (self.cx, Vec::new());
        let (texts, copied, unstable, in_a_copy, turned) = Default::default();
        let (v, ty) = (self.head(v)?, self.head(ty)?);
        let (x, y) = (variable(self, a)?, variable(self, b)?);
        let all = (self.copied.entry(blank)).or_insert_with(|| (false, near.clone()));
        let before = reading.texts.get(&(e, j as u32));
        let c = heads[0].0;
        let call = &leaf.block.calls[leaf.clause][&met[0].0];
        let decl = declared.con(c).expect("a constructor of its own type").1;
        let decl = declared.con(c).expect("a constructor of its own type").1;
        let declared = self.facts_by(c)?;
        let declared = self.facts_by(c)?;
        let declared = self.facts_by(c)?;
        let deep = label.rows.len();
        let each = |(branch, it): &(&Branch, B)| {
        let face = std::mem::replace(&mut self.face, Subst::ID);
        let fields = self.fields_at(c, ty, &fields.to_vec());
        let fixed = |j: &mut Self, &r: &Typed| {
        let fixed = |m: &mut antt_values::Machine, reach: &mut _, moved: &[Val], v, ty| {
        let heads = self
        let known = self.texts.entry(blank).or_insert_with(|| text.clone());
        let label = &leaf.nodes.as_ref().expect("it has calls").label;
        let lasts = match (p, &shaped) {
        let left = reading.copied.get(&(e, j as u32)).map(|it| &it.1);
        let looked_at = p.map_or_else(|| Vec::from_iter(names.iter().map(|it| it.1)), |p| vec![p]);
        let moves = own
        let mut all = leaf
        let mut moved = Vec::new();
        let mut names = Vec::from_iter(names.iter().filter_map(typed));
        let mut plain = steps.iter().take_while(|it| matches!(it, Step::Arg(_)));
        let mut way = Vec::new();
        let outside = (0..self.base).map(|l| self.el.m.at_level(outer.k.env, l));
        let outside = Barred::of(
        let own = Vec::from_iter(
        let p = (call.of == f.id)
        let p = p.map(|(p, ty)| (p.val, ty.map_or(Val::INTERVAL, |ty| ty.val)));
        let recs = self.el.m.con_of(c).3.recs.iter().enumerate();
        let refused = reading.first.blank_of_a_call == Some((e, j as u32))
        let Some(&Step::Arg(arg)) = plain.nth(j) else {
        let Some((c, fields)) = self.taken_apart(p)? else {
        let Some((c, fields)) = whole?.filter(|_| deep > 0) else {
        let Some(heads) = heads.filter(|all| deep > 0 && all.iter().all(|it| it.0 == all[0].0))
        let stable = !moves && (lasts || !self.in_each(solved, fixed)?.contains(&false));
        let stands = self.unstable || self.first.blank_of_a_call.is_some_and(unread);
        let stays = |j: &mut Self, &r: &Typed| match p {
        let steps = self.el.spine(it.tm).1;
        let text = match shaped {
        let tree = self.el.tree;
        let typed = |it: &LeafName<K>| Some((it.name, (it.value.val, it.ty?.val)));
        let unread = |it| matches!(self.texts.get(&it), None | Some(CallArg::Blank));
        let variable = |j: &mut Self, it: Typed| -> Ask<_> {
        let whole = self.taken_apart(p);
        let within = |m: &mut Machine, a: &Branch, b: &Branch| {
        match p {
        match pair {
        met.sort_by_key(|it| it.0);
        met: &[Met],
        mut ask: impl FnMut(&mut Self, &B) -> Ask<R>,
        mut met: Vec<Met>,
        names.sort_by_key(|it| super::pats::var(tree, it.0).map(|x| tree[x].slot));
        names: &[(PatVar, Typed)],
        names: &[LeafName<K>],
        names: &[LeafName<K>],
        names: &[LeafName<K>],
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(CallArg::Con {
        Ok(match (self.taken_apart(a)?, self.taken_apart(b)?) {
        Ok(match b.1 {
        Ok(match self.first_part_like(r, p, &mut way, deep)? {
        Ok(None)
        Ok(Some((
        p: Typed,
        p: Typed,
        p: Typed,
        Pat::Blank { .. } | Pat::Dimension { .. } => CallArg::Blank,
        Pat::Con {
        Pat::Tuple { parts, labels, .. } => {
        Pat::Variable { name, .. }
        Pat::WithHypothesis { field, .. } => again(field),
        r: Typed,
        r: Typed,
        Reading {
        reading.note((e, j as u32), text, near);
        reading.unstable |= !stable;
        reading: &mut Reading,
        reading: &mut Reading,
        self.el.m.given_up_met = None;
        self.el.m.given_up_met.take().is_some()
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.el.m.meter.tick_steps(A_PART);
        self.el.m.meter.tick_steps(A_PART);
        self.el.m.zonk(it.met.k, arg);
        self.face = face;
        solved: &[(&Branch, Typed)],
        Vec::from_iter(
        way: &mut Vec<(ConId, usize)>,
        way: &mut Vec<(ConId, usize)>,
        written.retain(|it| left.is_none_or(|all| all.iter().any(|x| same(&x.0, &it.0))));
        {
        | Pat::Dimension {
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
        } => CallArg::Con {
        } => CallArg::Variable(*name, 0),
        })
        })
        })
        })
        })
        });
        },
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Ask<()> {
    ) -> Ask<()> {
    ) -> Ask<()> {
    ) -> Ask<CallArg<K>> {
    ) -> Ask<Option<CallArg<K>>> {
    ) -> Ask<Option<Typed>> {
    ) -> Ask<Vec<R>> {
    ) -> Res {
    /// a text rests on what an instance can move
    /// all that is assumed there
    /// by call and column
    /// Each blank that has been solved is looked at where its call stands.
    /// how many variables that fixes
    /// No instance of Γ, of the functions in hand or of what does not unfold here moves these.
    /// Notes the text for the blank of call `e` at column `j`. `moves`: the faces above it may; `behind`: no node reads that text.
    /// Of a value at a data type whose head is a point constructor: that, and the fields.
    /// of those that the cases of a catch-all read: whether they read otherwise, and what may serve them all
    /// The answer in each branch.
    /// the body at hand is read for one case of a catch-all
    /// the call, and where it was met
    /// The first proper part of `p` that is not apart from `r`, with the way to it.
    /// The proper parts of `p` for which the clause has a text, in the same order.
    /// The recursive fields that take no argument.
    /// the refusal of the recursion
    /// The refusal, and whether it stands.
    /// the run has served calls before it came to read them
    /// What the cases of a catch-all read otherwise is "anything else", if no text serves them all.
    args: Vec<Typed>,
    assumed: Val,
    copied: Map<(TmId, u32), (bool, Vec<Near>)>,
    cx: Cx,
    face: Subst,
    fixed: usize,
    fn apart(&mut self, a: Typed, b: Typed, deep: usize) -> Ask<bool> {
    fn as_text(
    fn by_its_shape(
    fn equal(&mut self, a: Typed, b: Typed) -> Ask<bool> {
    fn first_part_like(
    fn holds_what_is_gone(&mut self, it: &Branch, j: usize) -> bool {
    fn in_each<B, R>(
    fn note(&mut self, blank: (TmId, u32), text: CallArg<K>, near: Vec<Near>) {
    fn out_of_reach(&mut self, recursion: &[u32], all: &[Typed]) -> bool {
    fn parts_of(&mut self, c: ConId) -> impl Iterator<Item = usize> + use<> {
    fn parts_written(
    fn read_a_blank(
    fn read_one(
    fn taken_apart(&mut self, (v, ty): Typed) -> Ask<Option<(ConId, Vec<Typed>)>> {
    let again = |p| written_again(meter, p);
    let mut todo = vec![(a, b)];
    match p {
    met: Cx,
    meter.probe();
    pub first: Finding,
    pub fn after(first: Finding) -> Reading {
    pub fn put_into(mut self, calls: &mut [Vec<(TmId, Call<K>)>]) -> (Finding, bool) {
    pub fn read_the_blanks(
    pub in_a_copy: bool,
    pub turned: bool,
    texts: Map<(TmId, u32), CallArg<K>>,
    tm: Tm,
    true
    unstable: bool,
    use CallArg::*;
    while let Some(pair) = todo.pop() {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The blanks of recursive calls, read as text where they are forced (matches §11.2a).
/// A call in one branch of the faces above it.
/// A text of the clause whose value may be the blank's, and whether it is.
/// A value and its type.
/// The price, in steps, of looking at a part of a value.
/// What the run has found.
const A_PART: u64 = 64;
fn same(a: &CallArg<K>, b: &CallArg<K>) -> bool {
fn written_again(meter: &Meter, p: &Pat<K>) -> CallArg<K> {
impl El<'_, '_> {
impl Judge<'_, '_, '_> {
impl Reading {
pub struct Reading {
struct Branch {
type Near = (CallArg<K>, bool);
type Typed = (Val, Val);
use antt_matches::rec;
use antt_matches::sem::{Ask, LeafName};
use antt_matches::text::{Body, Call, CallArg, Clause, Function, Pat, PatVar};
use antt_tree::finding::{Aside, Thing};
use antt_tree::Finding;
use antt_tree::syntax::TmId;
use antt_values::hash::Map;
use antt_values::limit::Meter;
use antt_values::{ConId, Entry, Held, Kind, Machine, Open, Subst, Tag, Tm, Val, View};
use crate::{Cx, El, Res};
use super::calls::{Met, Serving, Step};
use super::witness::{Barred, Walk};
use super::{Judge, K};
}
}
}
}
}
}
}
