




































                        .iter()
                        .map(|&it| self.m.later_with(at, &all, it)),
                    (Arg::Open(Var { key, own, ty }), x)
                    .eval_with(at, &[&all[..], &[i]].concat(), path.target);
                    .m
                    info.target
                    let (key, own, ty) = (Key::Rigid(level), 0, dom);
                    let (level, x) = self.rigid(dom);
                    let all = self.m.run_of(&[&all[..], &[r]].concat());
                    let it = self.m.path_con(c, lv, all);
                    self.m.quote_at(cx, it, family)
                (cx, x) = self.m.assume(cx, dom);
                (self.m.quote(inner, ty), self.mk(Node::Con(c, &own)))
                (self.path_type(family, from, to), self.path(body))
                );
                .collect()
                .fold(0, |bits, &it| bits << 1 | u64::from(it));
                .iter()
                .iter()
                .map(|&p| shown_as(p).unwrap_or_else(|| self.m.level_param(p)));
                .map(|k| bits >> k & 1 == 1)
                .rev()
                args.extend(
                let (under, i) = self.m.assume(inner, Val::INTERVAL);
                let [from, to, body] = ends.map(|(cx, r)| {
                let ends = [(inner, Val::ZERO), (inner, Val::ONE), (under, i)];
                let family = self
                let family = self.m.quote(under, family);
                let mut args = all[..data.params.len()].to_vec();
                let own = Vec::from_iter((0..fields as u32).rev().map(|x| self.m.out().var(x)));
                let ty = self.m.data_value(d, con.sort, lv, &args);
                let x;
                None => {
                return None;
                Some(v) => (Arg::Settled(v), v),
                x
                }
                });
            && let Some(&value) = settled.get(wait.len())
            && let Some((dom, pi)) = self.term_pi(ty)
            (args.len() as u64..count)
            (cx, x) = m.assume(cx, dom);
            (cx, x) = self.m.assume(cx, ty);
            (self.row(head).telescope.iter()).map(|it| it.as_ref().is_some_and(|it| it.instance));
            [all.len() as u64, bits]
            [self.mk(Node::Eq(i, end)), self.m.shift(it, 1)]
            all.push((name, self.m.quote(cx, ty)));
            all.push(asked && !(mentions_its_variable(m, pi) && is_read_with_it(m, cx, pi)));
            Arg::Open(var) => Some(var),
            Arg::Settled(_) => None,
            args.push(arg);
            body = self.m.out().lam(x, Binder::Term, body);
            earlier.push(x);
            if waits && self.reading(base, dom).is_some() && !a_level_is_open {
            in_brackets: std::iter::repeat_n(false, params).chain(marks).collect(),
            Lemma::Con(_) => return None,
            Lemma::Con(head) => self.con_at(head, own).expect("one dimension at most").0,
            Lemma::Def(head, d) => (*d, &head.args[..]),
            Lemma::Def(head, d) => self.def_at(head, *d, own),
            Lemma::Term(t) => (self.m.terms.def(*t)?.0, &[][..]),
            Lemma::Term(t) => self.at_levels(*t, own),
            let (arg, x) = match value_of(settled, args.len()) {
            let (ty, x);
            let all = premises(m, Cx::empty(lv), ty, &[]);
            let asked = asked.get(all.len()).is_some_and(|&it| it);
            let bits = all
            let end = self.mk(end);
            let held = value.filter(|&v| self.held(cx, v, dom));
            let level = self.m.terms.var(*t).map(|x| cx.depth - 1 - x);
            let lv = Lenv::new(Levels::NONE, held);
            let own = levels
            let own = Vec::from_iter(own);
            let term = self.lemma_term(lemma, cx.depth, &own);
            let ty = m.def_type(d, lv);
            let waits = value.is_some() && held.is_none();
            let x = held.unwrap_or_else(|| {
            let x;
            level.is_some_and(|l| self.m.entry_at(cx, l) == Entry::Var && seen.insert(l))
            levels,
            None => {
            return (t, ty);
            return None;
            return Some(self.m.eval_in(cx.env, ty));
            Some(path) => {
            term,
            ty = self.infer(cx, term).unwrap_or(ty);
            ty = self.m.eval_with(at, earlier, t);
            ty = self.m.out().pi(x, dom, ty);
            ty = self.m.pi_cod(pi, x);
            ty = self.m.pi_cod(pi, x);
            ty: self.type_of_lemma(self.cx, term)?,
            wait.push(waits);
            x
            }
            }
            }
            });
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (args, ty)
        (args.iter().all(&mut a_new_variable) && !self.locals.contains(&d)).then_some(())?;
        (at, earlier): (Scope, &mut Vec<Val>),
        (con.dims < 2).then_some(())?;
        (count <= u64::BITS.into()).then(|| {
        (cx, all)
        (lemma, mut ty): (&Lemma, Val),
        (self.mk(Node::The(ty, body)), ty)
        (t, self.m.eval_in(cx.env, ty))
        a_level_is_open: bool,
        all
        all.extend(head.args.iter().map(|&x| self.m.eval_in(cx.env, x)));
        all.push(value_of(settled, all.len()).is_none() && nothing_depends_on_it(m, cx, pi));
        at: Scope,
        base: Cx,
        cx: Cx,
        cx: Cx,
        each(m, cx, pi);
        each_argument(self.m, (cx, ty), &[], |m, cx, pi| {
        each_argument(self.m, (cx, ty), settled, |_, _, _| ())
        for &(x, dom) in doms.iter().rev() {
        for (&t, &name) in tele.iter().zip(names) {
        if !levels.is_empty() {
        if let Node::The(ty, _) = self.m.node(t) {
        if levels.is_empty() {
        k += 1;
        kept.unwrap_or_else(|| self.premises(self.cx, ty, settled))
        let (at, mut all) = (Scope::empty(lv), Vec::new());
        let (cx, given, fields) = (self.cx, head.args.len(), info.fields.len());
        let (cx, mut seen) = (self.cx, Set::default());
        let (d, args) = match lemma {
        let (d, data, con, info) = self.m.con_of(c);
        let (from, to) = (self.m.on_a_face(ty, zero)?, self.m.on_a_face(ty, one)?);
        let (inner, doms) = self.telescope_after(cx, (at, &mut all), &tele, &names);
        let (mut cx, mut wait) = (base, Vec::new());
        let (term, params) = self.con_at(head, &own)?;
        let (ty, body) = match &info.path {
        let (zero, ty) = (self.m.level_nat(0), self.m.quote(cx, ty));
        let [count, bits] = of_item(self.m, |m| m, (PREMISES, d, cx.held()), find)?;
        let [t, ty] = [t, ty].map(|t| self.with_levels(t, &zeros));
        let [zero, one] = [Val::ZERO, Val::ONE].map(|r| self.m.run_of(&[r]));
        let bare = settled.iter().all(Option::is_none);
        let c = self.constructor(head)?;
        let faces = [(Node::Zero, from), (Node::One, to)].map(|(end, it)| {
        let find = |m: &mut Machine, held| {
        let i = self.m.out().var(0);
        let it = self.m.eval_in(cx.env, t);
        let kept = bare.then(|| self.kept_premises(lemma)).flatten();
        let levels = self.levels_of(head, own);
        let levels = self.m.levels(&levels);
        let levels = self.pattern_levels(head);
        let lv = Lenv::new(levels, cx.held());
        let marks =
        let mut a_new_variable = |t: &Tm| {
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut args = Vec::new();
        let name = self.m.name("i");
        let name = self.m.name("i");
        let names = [&data.names[given..], &con.names[..fields]].concat();
        let open = levels.iter().any(|&p| shown_as(p).is_none());
        let own = Vec::from_iter(levels.iter().map(|&p| self.m.level_param(p)));
        let shown_as = |p: u32| Some(shown.iter().find(|it| it.0 == p)?.1);
        let t = match lemma {
        let tele = [&data.params[given..], &info.fields].concat();
        let ty = self.m.force(ty);
        let View::Ext(1, ..) = self.m.view(ty) else {
        let x = value_of(settled, k).unwrap_or_else(|| {
        let zeros = Vec::from_iter(levels.iter().map(|&p| (p, zero)));
        levels: &[u32],
        match *self {
        matches!(dom, Val::INTERVAL | Val::COF_SORT) || m.kind_of(dom) == Some(Kind::ProofSort);
        mentions_its_variable(self.m, pi)
        most: usize,
        mut cx: Cx,
        mut ty: Val,
        mut ty: Val,
        names: &[Name],
        names: &[Name],
        nothing_depends_on_it(self.m, cx, pi)
        premises(self.m, cx, ty, settled)
        return true;
        self.m.out().named(Node::Ext(1, family, &faces), &[name])
        self.m.out().named(Node::ExtLam(body), &[name])
        self.m.shift(t, depth - self.cx.depth)
        self.m.small_levels(self.m.terms.head_of(t)).ok()?;
        self.own_type(it).or_else(|| self.infer(cx, t).ok())
        self.telescope_after(cx, (at, &mut Vec::new()), tele, names)
        self.which_wait(cx, ty, settled, open)
        settled: &[Option<Val>],
        settled: &[Option<Val>],
        settled: &[Option<Val>],
        shown: &[(u32, Level)],
        Some((from, to, self.m.family(ty, zero)))
        Some((self.ascribed(&doms, ty, body).0, data.params.len() - given))
        Some(Function {
        Some(wait)
        tele: &[Tm],
        tele: &[Tm],
        term_pi(self.m, ty)
        ty = m.pi_cod(pi, x);
        unreachable!("a function type")
        while args.len() < most
        while let Some((dom, pi)) = self.term_pi(ty)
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
        })
        })
        });
        });
        });
        };
        };
        };
        };
        };
        };
    (!of_the_cube).then_some((dom, pi))
    (args.iter()).position(|it| it.open().is_some_and(|var| var.key == key))
    (cx, ty)
    (m.read(&Ren::own(inner), rest)).map_or(true, |it| m.terms.mentions(it, 0, 1))
    (mut cx, mut ty): (Cx, Val),
    (pi.tag() == Tag::Pi).then_some(())?;
    ) -> (Cx, Vec<(Name, Tm)>) {
    ) -> (Cx, Vec<(Name, Tm)>) {
    ) -> (Vec<Arg>, Val) {
    ) -> Option<Vec<bool>> {
    ) -> Option<Vec<bool>> {
    *settled.get(k)?
    /// [`Tc::which_wait`] on the lemma's type with the levels `shown` put in (inferred anew if it has levels; `ty` if that fails). A level counts as open if it is not shown.
    /// A constructor as an ascribed function, at pattern levels, of the parameters that `head.args` leaves and of its fields, under their declared names.
    /// A constructor at these levels of its own: the ascribed function, and how many parameters it takes.
    /// a constructor, as [`Tc::con_function`] makes it a function
    /// a term where the call stands, whose own levels are the pattern levels from the first on
    /// Closes `body : ty` over the binders: the λ with its function type ascribed, and that type.
    /// depends on what, so its declared type tells. None also past 64 arguments, or if the type takes long to read.
    /// Evaluates the types `tele`, which are written in the scope `at`, each at variables for the earlier ones. Gives `cx` extended by all, and each as a term of the context before it.
    /// For each argument, whether it is a premise: it has no value in `settled`, and [`Tc::nothing_depends_on_it`].
    /// For each argument: it is `asked`, and the rest of the type does not mention it, as written or as read back at a variable.
    /// Holds each settled value to its argument's type, in order, as far as `settled` goes. One that is not held is marked as waiting, and its argument is
    /// If the type computes to a function type whose argument is a term (no dimension, cofibration or proof of one): the domain, and the head form.
    /// its declared type, on a machine aside and at no cost to the call, if nothing is settled.
    /// left open, if a level is open or its type names an argument that is open; otherwise the answer is `None`.
    /// Of a path type with both ends: the end at 0, the end at 1, and the family at 0.
    /// One with a dimension ends in a path; `None` with two or more. `in_brackets` is false of the parameters and follows the row's telescope for the fields.
    /// Opens all such arguments, those with no value at variables that extend `cx`.
    /// Opens up to `most` such arguments, each at its value in `settled` or at a new rigid variable (`own` 0), made in order. Also what is left of the type.
    /// The lemma at the levels `own`, shifted to a context of `depth` entries that extends the call's.
    /// The path whose body, under the dimension (named `i`), is given.
    /// The premises of a definition that is not local and is given distinct variables or nothing: these change nothing in what
    /// The same in the call's context. Large sets ask this of every member at every call, so the answer for a definition is found from
    /// The same, where `tele` stands under the values `earlier` too; the new variables join them.
    /// The term and its type with 0 for these level parameters.
    /// The text does not name it, or the codomains at two new variables convert, by spelling.
    /// The type of paths: `family` is a term under the dimension (named `i`), and the ends are terms outside it.
    /// The type of such a term, without checking the term again where its head or an ascription tells it. `None` if its head's levels are too large to write (`Machine::small_levels`).
    /// Whether the text of the codomain names the bound variable, or may (`Terms::rooted`). `pi` is a head form.
    all
    args.iter().filter_map(Arg::open).collect()
    Binder, Cx, DefId, Entry, Kind, Lenv, Level, Levels, Machine, Name, Node, Ren, Scope, Set, Tag,
    Con(Head),
    Def(Head, DefId),
    each_argument(m, (cx, ty), settled, |m, cx, pi| {
    fn con_at(&mut self, head: &Head, own: &[Level]) -> Option<(Tm, usize)> {
    fn kept_premises(&mut self, lemma: &Lemma) -> Option<Vec<bool>> {
    fn telescope_after(
    if !mentions_its_variable(m, pi) {
    let (inner, x) = m.assume(cx, dom);
    let [a, b] = both.map(|x| m.pi_cod(pi, x));
    let both = [depth, depth + 1].map(|l| m.var(l, dom));
    let depth = cx.depth as usize;
    let dom = m.pi_dom(pi);
    let dom = m.pi_dom(pi);
    let dom = m.pi_dom(pi);
    let marked = args.iter().zip(in_brackets).filter(|it| *it.1);
    let mut all = Vec::new();
    let mut k = 0;
    let of_the_cube =
    let pi = m.force(ty);
    let rest = m.pi_cod(pi, x);
    let View::Pi(_, cod) = m.view(pi) else {
    m.by_spelling(|m| m.conv_ty(depth + 2, a, b))
    m.terms.rooted(cod) || m.terms.mentions(cod, 0, 1)
    m: &mut Machine<'h>,
    marked.filter_map(|it| Some(it.0.open()?.key)).collect()
    mut each: impl FnMut(&mut Machine<'h>, Cx, Val),
    Open(Var),
    pub fn ascribed(&mut self, doms: &[(Name, Tm)], mut ty: Tm, mut body: Tm) -> (Tm, Tm) {
    pub fn at_level_0(&mut self, cx: Cx, (t, ty): (Tm, Val), levels: &[u32]) -> (Tm, Val) {
    pub fn con_function(&mut self, head: &Head) -> Option<Function> {
    pub fn ends(&mut self, ty: Val) -> Option<(Val, Val, Val)> {
    pub fn lemma_term(&mut self, lemma: &Lemma, depth: u32, own: &[Level]) -> Tm {
    pub fn looked_over(
    pub fn mentions_its_variable(&mut self, pi: Val) -> bool {
    pub fn named_by_nothing_after(&mut self, cx: Cx, ty: Val, asked: &[bool]) -> Vec<bool> {
    pub fn nothing_depends_on_it(&mut self, cx: Cx, pi: Val) -> bool {
    pub fn open(&self) -> Option<Var> {
    pub fn open_some(
    pub fn path(&mut self, body: Tm) -> Tm {
    pub fn path_type(&mut self, family: Tm, from: Tm, to: Tm) -> Tm {
    pub fn premises(&mut self, cx: Cx, ty: Val, settled: &[Option<Val>]) -> Vec<bool> {
    pub fn premises_of(&mut self, lemma: &Lemma, ty: Val, settled: &[Option<Val>]) -> Vec<bool> {
    pub fn telescope(
    pub fn term_pi(&mut self, ty: Val) -> Option<(Val, Val)> {
    pub fn type_of_lemma(&mut self, cx: Cx, t: Tm) -> Option<Val> {
    pub fn under_its_arguments(&mut self, cx: Cx, ty: Val, settled: &[Option<Val>]) -> (Cx, Val) {
    pub fn which_wait(
    Settled(Val),
    settled: &[Option<Val>],
    Term(Tm),
    Tm, Val, View,
    while let Some((dom, pi)) = term_pi(m, ty) {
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
    });
    };
#[derive(Clone, Copy, Debug)]
#[derive(Clone, PartialEq)]
) -> (Cx, Val) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Telescopes of lemmas, constructors as functions, and paths.
/// An argument of an opened telescope.
/// Goes along the telescope as [`Tc::under_its_arguments`] does, and shows each function type in its context.
/// The head of a lemma, before its levels are chosen.
/// The keys of the open arguments that are marked.
/// The open arguments, in order.
/// The position of the open argument with this key.
/// Whether the codomain at a variable, read back, names it or has no reading.
fn each_argument<'h>(
fn is_read_with_it(m: &mut Machine, cx: Cx, pi: Val) -> bool {
fn mentions_its_variable(m: &Machine, pi: Val) -> bool {
fn nothing_depends_on_it(m: &mut Machine, cx: Cx, pi: Val) -> bool {
fn premises(m: &mut Machine, cx: Cx, ty: Val, settled: &[Option<Val>]) -> Vec<bool> {
fn term_pi(m: &mut Machine, ty: Val) -> Option<(Val, Val)> {
fn value_of(settled: &[Option<Val>], k: usize) -> Option<Val> {
impl Arg {
impl Tc<'_, '_> {
pub enum Arg {
pub enum Lemma {
pub fn argument_of(args: &[Arg], key: Key) -> Option<usize> {
pub fn open_of(args: &[Arg]) -> Vec<Var> {
pub fn those_in_brackets(args: &[Arg], in_brackets: &[bool]) -> Vec<Key> {
use antt_values::kept::{PREMISES, of_item};
use antt_values::{
use crate::list::{Function, Head};
use crate::matcher::{Key, Var};
use crate::tc::Tc;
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
