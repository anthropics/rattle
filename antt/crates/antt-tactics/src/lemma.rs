// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Telescopes of lemmas, constructors as functions, and paths.

use crate::list::{Function, Head};
use crate::matcher::{Key, Var};
use crate::tc::Tc;
use antt_values::kept::{PREMISES, of_item};
use antt_values::{
    Binder, Cx, DefId, Entry, Kind, Lenv, Level, Levels, Machine, Name, Node, Ren, Scope, Set, Tag,
    Tm, Val, View,
};

/// The head of a lemma, before its levels are chosen.
#[derive(Clone, PartialEq)]
pub enum Lemma {
    Def(Head, DefId),
    /// a constructor, as [`Tc::con_function`] makes it a function
    Con(Head),
    /// a term where the call stands, whose own levels are the pattern levels from the first on
    Term(Tm),
}

/// An argument of an opened telescope.
#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Open(Var),
    Settled(Val),
}

impl Arg {
    pub fn open(&self) -> Option<Var> {
        match *self {
            Arg::Open(var) => Some(var),
            Arg::Settled(_) => None,
        }
    }
}

/// The position of the open argument with this key.
pub fn argument_of(args: &[Arg], key: Key) -> Option<usize> {
    (args.iter()).position(|it| it.open().is_some_and(|var| var.key == key))
}

/// The open arguments, in order.
pub fn open_of(args: &[Arg]) -> Vec<Var> {
    args.iter().filter_map(Arg::open).collect()
}

/// The keys of the open arguments that are marked.
pub fn those_in_brackets(args: &[Arg], in_brackets: &[bool]) -> Vec<Key> {
    let marked = args.iter().zip(in_brackets).filter(|it| *it.1);
    marked.filter_map(|it| Some(it.0.open()?.key)).collect()
}

fn value_of(settled: &[Option<Val>], k: usize) -> Option<Val> {
    *settled.get(k)?
}

fn term_pi(m: &mut Machine, ty: Val) -> Option<(Val, Val)> {
    let pi = m.force(ty);
    (pi.tag() == Tag::Pi).then_some(())?;
    let dom = m.pi_dom(pi);
    let of_the_cube =
        matches!(dom, Val::INTERVAL | Val::COF_SORT) || m.kind_of(dom) == Some(Kind::ProofSort);
    (!of_the_cube).then_some((dom, pi))
}

/// Goes along the telescope as [`Tc::under_its_arguments`] does, and shows each function type in its context.
fn each_argument<'h>(
    m: &mut Machine<'h>,
    (mut cx, mut ty): (Cx, Val),
    settled: &[Option<Val>],
    mut each: impl FnMut(&mut Machine<'h>, Cx, Val),
) -> (Cx, Val) {
    let mut k = 0;
    while let Some((dom, pi)) = term_pi(m, ty) {
        each(m, cx, pi);
        let x = value_of(settled, k).unwrap_or_else(|| {
            let x;
            (cx, x) = m.assume(cx, dom);
            x
        });
        ty = m.pi_cod(pi, x);
        k += 1;
    }
    (cx, ty)
}

fn mentions_its_variable(m: &Machine, pi: Val) -> bool {
    let View::Pi(_, cod) = m.view(pi) else {
        unreachable!("a function type")
    };
    m.terms.rooted(cod) || m.terms.mentions(cod, 0, 1)
}

/// Whether the codomain at a variable, read back, names it or has no reading.
fn is_read_with_it(m: &mut Machine, cx: Cx, pi: Val) -> bool {
    let dom = m.pi_dom(pi);
    let (inner, x) = m.assume(cx, dom);
    let rest = m.pi_cod(pi, x);
    (m.read(&Ren::own(inner), rest)).map_or(true, |it| m.terms.mentions(it, 0, 1))
}

fn nothing_depends_on_it(m: &mut Machine, cx: Cx, pi: Val) -> bool {
    if !mentions_its_variable(m, pi) {
        return true;
    }
    let dom = m.pi_dom(pi);
    let depth = cx.depth as usize;
    let both = [depth, depth + 1].map(|l| m.var(l, dom));
    let [a, b] = both.map(|x| m.pi_cod(pi, x));
    m.by_spelling(|m| m.conv_ty(depth + 2, a, b))
}

fn premises(m: &mut Machine, cx: Cx, ty: Val, settled: &[Option<Val>]) -> Vec<bool> {
    let mut all = Vec::new();
    each_argument(m, (cx, ty), settled, |m, cx, pi| {
        all.push(value_of(settled, all.len()).is_none() && nothing_depends_on_it(m, cx, pi));
    });
    all
}

impl Tc<'_, '_> {
    /// A constructor at these levels of its own: the ascribed function, and how many parameters it takes.
    fn con_at(&mut self, head: &Head, own: &[Level]) -> Option<(Tm, usize)> {
        let c = self.constructor(head)?;
        let (d, data, con, info) = self.m.con_of(c);
        (con.dims < 2).then_some(())?;
        let (cx, given, fields) = (self.cx, head.args.len(), info.fields.len());
        let levels = self.levels_of(head, own);
        let levels = self.m.levels(&levels);
        let lv = Lenv::new(levels, cx.held());
        let (at, mut all) = (Scope::empty(lv), Vec::new());
        all.extend(head.args.iter().map(|&x| self.m.eval_in(cx.env, x)));
        let tele = [&data.params[given..], &info.fields].concat();
        let names = [&data.names[given..], &con.names[..fields]].concat();
        let (inner, doms) = self.telescope_after(cx, (at, &mut all), &tele, &names);
        let (ty, body) = match &info.path {
            None => {
                let mut args = all[..data.params.len()].to_vec();
                args.extend(
                    info.target
                        .iter()
                        .map(|&it| self.m.later_with(at, &all, it)),
                );
                let ty = self.m.data_value(d, con.sort, lv, &args);
                let own = Vec::from_iter((0..fields as u32).rev().map(|x| self.m.out().var(x)));
                (self.m.quote(inner, ty), self.mk(Node::Con(c, &own)))
            }
            Some(path) => {
                let (under, i) = self.m.assume(inner, Val::INTERVAL);
                let family = self
                    .m
                    .eval_with(at, &[&all[..], &[i]].concat(), path.target);
                let ends = [(inner, Val::ZERO), (inner, Val::ONE), (under, i)];
                let [from, to, body] = ends.map(|(cx, r)| {
                    let all = self.m.run_of(&[&all[..], &[r]].concat());
                    let it = self.m.path_con(c, lv, all);
                    self.m.quote_at(cx, it, family)
                });
                let family = self.m.quote(under, family);
                (self.path_type(family, from, to), self.path(body))
            }
        };
        Some((self.ascribed(&doms, ty, body).0, data.params.len() - given))
    }

    /// The premises of a definition that is not local and is given distinct variables or nothing: these change nothing in what
    /// depends on what, so its declared type tells. None also past 64 arguments, or if the type takes long to read.
    fn kept_premises(&mut self, lemma: &Lemma) -> Option<Vec<bool>> {
        let (d, args) = match lemma {
            Lemma::Def(head, d) => (*d, &head.args[..]),
            Lemma::Term(t) => (self.m.terms.def(*t)?.0, &[][..]),
            Lemma::Con(_) => return None,
        };
        let (cx, mut seen) = (self.cx, Set::default());
        let mut a_new_variable = |t: &Tm| {
            let level = self.m.terms.var(*t).map(|x| cx.depth - 1 - x);
            level.is_some_and(|l| self.m.entry_at(cx, l) == Entry::Var && seen.insert(l))
        };
        (args.iter().all(&mut a_new_variable) && !self.locals.contains(&d)).then_some(())?;
        let find = |m: &mut Machine, held| {
            let lv = Lenv::new(Levels::NONE, held);
            let ty = m.def_type(d, lv);
            let all = premises(m, Cx::empty(lv), ty, &[]);
            let bits = all
                .iter()
                .rev()
                .fold(0, |bits, &it| bits << 1 | u64::from(it));
            [all.len() as u64, bits]
        };
        let [count, bits] = of_item(self.m, |m| m, (PREMISES, d, cx.held()), find)?;
        (count <= u64::BITS.into()).then(|| {
            (args.len() as u64..count)
                .map(|k| bits >> k & 1 == 1)
                .collect()
        })
    }

    /// The lemma at the levels `own`, shifted to a context of `depth` entries that extends the call's.
    pub fn lemma_term(&mut self, lemma: &Lemma, depth: u32, own: &[Level]) -> Tm {
        let t = match lemma {
            Lemma::Def(head, d) => self.def_at(head, *d, own),
            Lemma::Con(head) => self.con_at(head, own).expect("one dimension at most").0,
            Lemma::Term(t) => self.at_levels(*t, own),
        };
        self.m.shift(t, depth - self.cx.depth)
    }

    /// The type of such a term, without checking the term again where its head or an ascription tells it. `None` if its head's levels are too large to write (`Machine::small_levels`).
    pub fn type_of_lemma(&mut self, cx: Cx, t: Tm) -> Option<Val> {
        if let Node::The(ty, _) = self.m.node(t) {
            return Some(self.m.eval_in(cx.env, ty));
        }
        self.m.small_levels(self.m.terms.head_of(t)).ok()?;
