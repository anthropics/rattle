
















































                    abstracted(tc, names, step.proof),
                    false => (term, tc.m.eval_in(cx.env, term)),
                    false => Some(had).filter(|&v| self.holds(tc, cx, v, dom))?,
                    false if was.looked_up.contains(&k) => self.look_up(tc, cx, dom)?,
                    instance.leaves(tc, k, dom),
                    instance.looked_up.push(k);
                    None => (here.head != there.head).then_some(())?,
                    return Some(());
                    self.look_up(tc, cx, dom).ok_or(Unfit::NotShown(k))?
                    Some(more) => unread.extend(more),
                    true => (term, step.new),
                    true => had,
                (
                (!notes.lack_more_than(&[])).then_some(())?;
                (self.reflexivity(tc, cx, dom)?, instance.leaves(tc, k, dom))
                (tc.m.conv_ty(cx.depth as usize, instance.end, ty)).then_some(instance)
                (tc.m.conv_ty(inner.depth as usize, ty, step.states)).then_some(())?;
                (tc.m.quote_at(cx, value, dom), value)
                (Tm::default(), instance.leaves(tc, k, dom))
                (ty == part.ty || is_of(tc, inner, step.new, ty)).then_some(())?;
                )
                .map(|()| instance)
                break;
                if self.is_whole() {
                instance.values[k] = tc.m.later_in(cx.env, args[k]);
                let body = tc.m.quote_at(inner, step.new, ty);
                let instance = self.settled(tc, cx, (k, notes), None).ok()?;
                let notes = self.fits_all_of(tc, cx, law, ty)?;
                let pairs = here.beside(tc, &there);
                let term = abstracted(tc, names, body);
                let ty = beneath(tc, dom, by.bound)?;
                let ty = beneath(tc, dom, by.bound)?;
                let value = match dom == was.types[k] {
                match names.is_empty() {
                match self.reads(tc, cx, pairs, false) {
                None => return Err(Unfit::NotShown(k)),
                None if it.is_an_instance(k) => {
                None if it.is_proved(k) => instance.leaves(tc, k, dom),
                once.extend((!once.contains(&it)).then_some(it));
                self.b.terms.extend(terms);
                self.by_types(tc, cx);
                self.by_types(tc, cx);
                self.guesses.extend(levels);
                self.note(far, v);
                Some(_) => return Err(Unfit::OfAnotherType(k)),
                Some(v) if self.holds(tc, cx, v, dom) => v,
                |had: &Vec<_>| Vec::from_iter(once.iter().map(|&it| [had, &[it][..]].concat()));
                }
                }
                }
                }
                };
            && self.holds(tc, cx, far?, at.ty)
            && tc.m.conv_ty(depth, of?, its?);
            (cx, ty) = (inner, tc.m.pi_cod(pi, x));
            (laws.filter(|it| it.1.kind == Kind::Reflexivity)).find_map(|(k, law)| {
            (left != right).then_some((link, right))
            (looks.instance(tc, cx, law.pattern(), pair, &mut notes.b)).then_some(())?;
            *read = true;
            ..LooksUp::default()
            _ => {}
            _ if tc.m.first_open(v).is_some() => return false,
            all = all.iter().flat_map(with).take(GUESSES).collect();
            args.push(term);
            b: Binds::default(),
            continue;
            end: ty,
            false => (self.b).levels_at_last(tc, cx, function.ty, &function.levels, &[]),
            false => tc.type_of_lemma(cx, head).ok_or(Unfit::Untold)?,
            fired,
            fired: HeldBack::default(),
            fit = fit && tc.instance(cx, self.law.pattern(), pair, &mut more);
            fits.then_some(())?;
            for &it in self.guesses.iter().filter(|it| it.0 == p) {
            for &k in instance.open.iter().filter(|&&k| left != Some(k)) {
            for here in own.iter().filter(|it| it.is_like(&there)) {
            guesses: Vec::new(),
            head,
            if !misfit {
            if let (Some(v), None) = (self.value(near), self.value(far)) {
            if self.is_whole() {
            inner: cx,
            instance.end = beneath(tc, instance.ty, &instance.values)?;
            instance.inner,
            instance.takes(tc, (dom, pi), value);
            instance.takes(tc, (dom, pi), value);
            law,
            law,
            laws,
            let (dom, pi) = self.next(tc, cx, &instance).ok_or(Unfit::Untold)?;
            let (dom, pi) = self.next(tc, cx, &instance)?;
            let (inner, x) = tc.m.assume(cx, dom);
            let (term, value) = if k == by.far {
            let (terms, levels, misfit) = tc.beneath(cx, self.law.pattern(), pair, &self.b);
            let [left, right] = link.ends.map(|k| self.value(k).is_some());
            let [near, far] = link.ends_from(*back);
            let instance = self.held(tc, cx, law, &levels, &values).ok()?;
            let mut once = Vec::new();
            let value = match found {
            let with =
            looked_up: Vec::new(),
            missed: false,
            more.unread
            more.unread = false;
            names.push(name);
            notes.by_types(tc, cx);
            notes.by_what_is_wanted(tc, cx, at.wanted.statement)?;
            open: Vec::new(),
            read: 0,
            relations,
            return self.held(tc, cx, law, &levels, &values);
            return Some(it.0);
            return whole;
            self.states_what_is_wanted(tc, &instance, at?)
            self.written.of(tc, instance.inner, it, How::From(0)),
            true => it.function.ty,
            true => self.b.levels.clone(),
            ty,
            typed: Map::default(),
            types: Vec::new(),
            values: Vec::new(),
            View::App(f, _) if matches!(tc.m.view(f), View::Blank(..)) => {}
            View::Blank(..) => {}
            View::Con(_, parts) | View::Rec(_, parts) => todo.extend(parts.iter()),
            written: Written::default(),
            }
            }
            }
            }
            }
            }
            } else if k == by.premise {
            } else if left == Some(k) {
            } else if was.open.contains(&k) {
            } else {
            })?;
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (0..self.law.vars.len()).all(found) && self.b.has_each_of(&self.law.function.levels)
        (0..self.law.vars.len()).any(|k| !aside(k) && self.value(k).is_none())
        (at, right): (&Site, bool),
        (known, all)
        (law, mut notes): (usize, Notes),
        (more.in_a_type, more.unread) = (false, self.b.unread);
        (notes, right): (&mut Notes, bool),
        (part, step): (&Site, Step),
        (self, args)
        );
        all
        at: &Site,
        at: Option<(&Site, bool)>,
        Call {
        choices.find_map(serves).ok_or(Unfit::Untold)
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        fit.then(|| self.b = more).map(|()| pairs)
        for &p in self.law.function.levels.iter().filter(open) {
        for &pair in pairs {
        for (k, &found) in found.iter().enumerate() {
        for (k, &had) in was.values.iter().enumerate() {
        for (link, back) in &parts {
        for pair in unread {
        for there in stages(tc, wanted) {
        found
        found: &[Option<Val>],
        if !(self.laws[instance.law].names_a_premise && self.written.may_name(tc, it.0, cx.depth)) {
        if !notes.is_whole() && tc.read_on_late(cx, law.pattern(), side, &mut notes.b) {
        if !notes.is_whole() {
        if !v.meta() || !seen.insert(v) {
        if all {
        if self.laws[instance.law].names_a_premise {
        if whole.is_some() || !law.is_of_its_instance() {
        Instance {
        instance: &Instance,
        is_open_in_sight(tc, v) && tc.held_in_turn(cx, (v, ty), &mut self.typed, true)
        law: usize,
        left: Option<usize>,
        let &(key, v) = self.b.terms.get(self.read)?;
        let ([a, b], [x, y]) = (law.end.sides, self.relations.read(tc, goal)?.sides);
        let (cx, depth) = (at.cx, at.cx.depth as usize);
        let (cx, law) = (at.cx, notes.law);
        let (dom, pi) = tc.term_pi(instance.end)?;
        let (inner, by, was, names) = (part.cx, &part.wanted, part.wanted.of, part.wanted.names);
        let (inner, proof) = tc.m.assume(self.inner, dom);
        let (instance, args) = instance.applied(tc, cx);
        let (levels, all) = notes.levels(tc, cx);
        let (mut instance, mut args) = (Instance::of(was.law, was.head, was.ty, cx), Vec::new());
        let (mut more, mut fit) = (self.b.clone(), true);
        let (mut notes, fired) = (Notes::of(law), Some(&self.fired));
        let (own, mut unread) = (stages(tc, self.law.end.whole), Vec::new());
        let (tm, inner) = (
        let [near, far] = [right, !right].map(|it| freed(tc, end.sides[usize::from(it)]));
        let [of, its] = [relation, wanted.relation(tc, cx)?].map(|it| tc.type_in(cx, it));
        let all = (function.levels.iter()).all(|p| known.iter().any(|it| it.0 == *p));
        let args = both.map(|(&v, &ty)| tc.m.quote_at(cx, v, ty)).collect();
        let aside = |k| these.contains(&k) || self.law.is_an_instance(k);
        let both = self.values.iter().zip(&self.types);
        let end = self.relations.read(tc, instance.end)?;
        let found = tc.look_up(cx, ty);
        let found = |k| self.law.is_proved(k) || linked(k) || self.value(k).is_some();
        let function = &self.law.function;
        let had = self.b.terms.len();
        let head = tc.lemma_term(&it.lemma, cx.depth, &own);
        let instance =
        let it = &self.laws[law];
        let its = tc.type_in(cx, v);
        let known = match self.b.has_each_of(&function.levels) {
        let laws = self.laws.iter().enumerate();
        let level = |p: &u32| levels.iter().find(|it| it.0 == *p).expect("a level").1;
        let linked = |k| self.law.links.iter().any(|it| it.ends.contains(&k));
        let looks = LooksUp {
        let mut all = vec![known.to_vec()];
        let mut choices = notes.choices(&levels).into_iter();
        let mut freed = |tc: &mut Tc, v| self.freed(tc, cx, instance, (v, Val::NONE));
        let mut instance = Instance::of(law, head, ty, cx);
        let mut names = Vec::new();
        let open = |p: &&u32| known.iter().all(|it| it.0 != **p);
        let own = Vec::from_iter(it.function.levels.iter().map(level));
        let part = |&link: &Link| {
        let parts = Vec::from_iter(self.law.links.iter().filter_map(part));
        let proof = tc.app(instance.head, &args);
        let relation = end.relation(tc, cx).and_then(|it| freed(tc, it))?;
        let serves = |levels: Vec<_>| {
        let side = (law.end.sides[usize::from(right)], at.old);
        let side = law.end.sides[usize::from(right)];
        let states = typed.then(|| tc.m.apps(relation, wanted.sides))?;
        let t = tc.m.strengthen(At { tm, cx: inner }, cx.depth)?;
        let ty = match own.is_empty() {
        let typed = self.stands_at(tc, near?, at)
        let v = tc.m.force(v);
        let values = Vec::from_iter((0..notes.law.vars.len()).map(|k| notes.value(k)));
        let var = self.law.vars.iter().find(|it| it.key == key)?;
        let wanted = self.relations.read(tc, at.wanted.statement)?;
        let whole = self.fits(tc, cx, law, &[(law.end.whole, goal)]);
        levels: &[(u32, Level)],
        match tc.m.view(v) {
        more.in_a_type = types;
        mut pairs: Vec<(Val, Val)>,
        Notes {
        notes.by_types(tc, cx);
        notes.by_types(tc, cx);
        Ok(instance)
        pairs.retain(|&pair| {
        parts
        proof
        read: &mut bool,
        self.b.of(self.law.vars[k].key)
        self.b.terms.push((self.law.vars[k].key, v));
        self.b.terms.retain(|it| it.0 != self.law.vars[k].key);
        self.end = tc.m.pi_cod(pi, v);
        self.fits(tc, at.cx, law, &[(side, at.old)])
        self.fits(tc, cx, law, &[(a, x), (b, y)])
        self.holds(tc, at.cx, v, at.ty) && tc.m.conv(at.cx.depth as usize, at.ty, v, at.old)
        self.inner = inner;
        self.missed |= found.is_none();
        self.open.push(k);
        self.read += 1;
        self.read -= had - self.b.terms.len();
        self.types.push(dom);
        self.values.push(v);
        self.written.of(tc, cx, (v, ty), How::Folded)
        Some(())
        Some(())
        Some((instance, args))
        Some((self.freed(tc, cx, instance, (dom, Val::NONE))?, pi))
        Some(abstracted(tc, &names, proof))
        Some(its.is_none_or(|its| self.reads(tc, cx, vec![(var.ty, its)], true).is_some()))
        Some(notes)
        Some(self.relations.read(tc, instance.end)?.sides[usize::from(right)])
        Some(tc.m.eval_in(cx.env, t))
        tc.m.conv_ty(depth, states, wanted.whole).then_some(())
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        types: bool,
        while !self.is_whole() && self.next_type_fits(tc, cx).is_some() {}
        while let Some((name, dom, pi)) = written_binder(tc, ty) {
        while let Some(fits) = notes.next_type_fits(tc, cx) {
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
        });
        };
        };
        };
        };
        };
    (names.iter().rev()).fold(body, |t, &x| tc.m.out().lam(x, Binder::Term, t))
    ) -> Option<()> {
    ) -> Option<()> {
    ) -> Option<Applied> {
    ) -> Option<Vec<(Val, Val)>> {
    ) -> Result<Instance, Unfit> {
    ) -> Result<Instance, Unfit> {
    /// a level is not found, or it states something else than is wanted
    /// A proof by the first listed reflexivity that serves, under the binders of the type.
    /// A side as the conclusion writes it.
    /// A side of a rule or congruence at a place.
    /// A transitivity or reflexivity at a statement. A law that is stated of a field of its instance may fit side by side.
    /// an instance was looked up in vain
    /// As [`is_of`], for what a match proposes: the parts of a value that has been held need no second check.
    /// Each argument and level is found, but for premises that are to be proved and the ends of links.
    /// entry state what is wanted there; with no place, no guess serves.
    /// Goes on to what the side at the place has not shown at first. None: the entry states something else than is wanted there. `read` is
    /// how many notes have had their types read
    /// In normal form, with calls folded.
    /// In their order, each value is held to its type, and each instance that is not found is looked up.
    /// it is the right side of what is wanted
    /// its `wanted` is raised if a fit at the recursive call that a fired clause has left was refused
    /// levels are guesses. None if it differs.
    /// raised if the answer turns on that.
    /// the argument that is its other side
    /// The choices for the levels that are open, the first guesses first.
    /// The entry at what the notes hold. `at`: the place, and whether the entry's right side stands there. A guessed level has to make the
    /// The entry in `cx`, once a part of it has taken this step. The premise `left` stays to be proved, and a reflexivity proves each other one.
    /// The first reading of pairs of a pattern and a value, and of the types of what it finds.
    /// the instances that were looked up
    /// The levels that are noted, or that joins show; and whether these are all.
    /// The links of which just one end is noted, each with whether that is the right one. Until a part is rewritten, its other end is the same.
    /// the premise with the old side at both ends
    /// The premises that are to be proved. Each has for its value a variable of `inner`, which `end` may name where that computes away.
    /// The type of the next argument, and the function type.
    /// The type of the next note against its argument's, if the value tells one. None: all have been read.
    /// The value, or one that converts with it, that names no premise which is to be proved.
    /// What pairs tell, if all of them fit; then those of them that have binders unread.
    /// What stands before the sides, at each unfolding at which both apply one relation; then what shows under binders there, of which the
    /// Whether an argument has no note that is neither among these nor an instance.
    /// Whether the value is what stands at the place.
    /// Whether this side stands at the place, the other has the place's type, and the relation says of the wanted sides what is wanted.
    /// With each value written as it stands.
    b: Binds,
    bound.iter().try_fold(ty, next)
    fn by_types(&mut self, tc: &mut Tc, cx: Cx) {
    fn by_what_is_wanted(&mut self, tc: &mut Tc, cx: Cx, wanted: Val) -> Option<()> {
    fn choices(&self, known: &[(u32, Level)]) -> Vec<Vec<(u32, Level)>> {
    fn fits(&self, tc: &mut Tc, cx: Cx, law: &'l Law, pairs: &[(Val, Val)]) -> Option<Notes<'l>> {
    fn freed(&mut self, tc: &mut Tc, cx: Cx, instance: &Instance, it: (Val, Val)) -> Option<Val> {
    fn held(
    fn holds(&mut self, tc: &mut Tc, cx: Cx, v: Val, ty: Val) -> bool {
    fn is_whole(&self) -> bool {
    fn leaves(&mut self, tc: &mut Tc, k: usize, dom: Val) -> Val {
    fn look_up(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
    fn next(&mut self, tc: &mut Tc, cx: Cx, instance: &Instance) -> Option<(Val, Val)> {
    fn next_type_fits(&mut self, tc: &mut Tc, cx: Cx) -> Option<bool> {
    fn of(law: usize, head: Tm, ty: Val, cx: Cx) -> Instance {
    fn reads(
    fn states_what_is_wanted(
    fn takes(&mut self, tc: &mut Tc, (dom, pi): (Val, Val), v: Val) {
    guesses: Vec<(u32, Level)>,
    inner: Cx,
    is_open_in_sight(tc, v) && tc.is_of(cx, v, ty)
    law: &'l Law,
    let (mut todo, mut seen) = (vec![v], Set::default());
    let next = |ty, &x| tc.term_pi(ty).map(|it| tc.m.pi_cod(it.1, x));
    looked_up: Vec<usize>,
    NotShown(usize),
    OfAnotherType(usize),
    pub back: bool,
    pub bound: &'w [Val],
    pub cx: Cx,
    pub end: Val,
    pub far: usize,
    pub fired: HeldBack,
    pub fn applied(self, tc: &mut Tc, cx: Cx) -> Applied {
    pub fn completed(
    pub fn fits_all_of(&self, tc: &mut Tc, cx: Cx, law: &'l Law, goal: Val) -> Option<Notes<'l>> {
    pub fn fits_at(&self, tc: &mut Tc, law: &'l Law, right: bool, at: &Site) -> Option<Notes<'l>> {
    pub fn forget(&mut self, k: usize) {
    pub fn lack_more_than(&self, these: &[usize]) -> bool {
    pub fn levels(&self, tc: &mut Tc, cx: Cx) -> (Vec<(u32, Level)>, bool) {
    pub fn new(laws: &'l [Law], relations: &'l Relations) -> Self {
    pub fn note(&mut self, k: usize, v: Val) {
    pub fn of(law: &'l Law) -> Self {
    pub fn parts(&mut self) -> Vec<(Link, bool)> {
    pub fn reflexivity(&mut self, tc: &mut Tc, mut cx: Cx, mut ty: Val) -> Option<Tm> {
    pub fn seek(
    pub fn settled(
    pub fn side(&self, tc: &mut Tc, instance: &Instance, right: bool) -> Option<Val> {
    pub fn stands_at(&mut self, tc: &mut Tc, v: Val, at: &Site) -> bool {
    pub fn value(&self, k: usize) -> Option<Val> {
    pub fn write(&mut self, tc: &mut Tc, cx: Cx, v: Val, ty: Val) -> Tm {
    pub head: Tm,
    pub law: usize,
    pub laws: &'l [Law],
    pub missed: bool,
    pub names: &'w [Name],
    pub new: Val,
    pub of: &'w Instance,
    pub old: Val,
    pub open: Vec<usize>,
    pub premise: usize,
    pub proof: Tm,
    pub statement: Val,
    pub states: Val,
    pub ty: Val,
    pub types: Vec<Val>,
    pub values: Vec<Val>,
    pub wanted: Wanted<'w>,
    read: usize,
    relations: &'l Relations,
    true
    ty: Val,
    typed: Map<Val, Val>,
    Untold,
    while let Some(v) = todo.pop() {
    written: Written,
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
#[derive(Clone)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An entry at a place or a statement: what its arguments are, held to their types before anything is computed with them.
/// A part of a goal that a rule or congruence may rewrite.
/// A premise that is to be proved by rewriting one of its sides, under the binders that have been entered.
/// A rewriting of one part: the new part, and the proof that relates it to the old one.
/// An entry with terms for its arguments.
/// An instance of a listed law: its head with levels chosen, and a value for each argument.
/// How many choices of levels that stand under binders are tried.
/// What a function type ends in at these arguments.
/// What is known of an entry's arguments and levels while they are sought.
/// What lasts for a call.
/// Whether `v` has the type, and what is open in it is in sight. For what a step has built; what a match proposes goes through `holds`.
/// Whether what is open in the value stands bare, applied, or under constructors and records. For any other value the call waits.
/// Why an entry that fits in shape does not apply.
const GUESSES: usize = 4;
fn abstracted(tc: &mut Tc, names: &[Name], body: Tm) -> Tm {
fn beneath(tc: &mut Tc, ty: Val, bound: &[Val]) -> Option<Val> {
fn is_open_in_sight(tc: &mut Tc, v: Val) -> bool {
impl Instance {
impl<'l> Call<'l> {
impl<'l> Notes<'l> {
pub enum Unfit {
pub fn is_of(tc: &mut Tc, cx: Cx, v: Val, ty: Val) -> bool {
pub struct Call<'l> {
pub struct Instance {
pub struct Notes<'l> {
pub struct Site<'w> {
pub struct Step {
pub struct Wanted<'w> {
pub type Applied = (Instance, Vec<Tm>);
use antt_values::{At, Binder, Cx, Level, Map, Name, Set, Tm, Val, View};
use crate::matcher::{Binds, HeldBack, LooksUp};
use crate::tc::Tc;
use crate::written::{How, Written};
use super::laws::{Kind, Law, Link, Relations, stages, written_binder};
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
