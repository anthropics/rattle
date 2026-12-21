// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random contexts of variables and lets, with blanks that are pruned, moved and solved: whatever way a term goes from one context
//! to another, and whenever its blanks are solved, it has the value that it had.

use antt_values::{
    At, Binder, BlankId, Cx, Entry, Exact, Late, Lenv, Levels, Limits, Machine, Name, Node, Ren,
    Scope, Session, Source, Tm, Val, Worker,
};

/// data T where o : T; n : T → T → T
const T: [&[u8]; 3] = [
    &[2, 7, 0, 0, 0, 0, 0, 1, 0, 2],
    &[0, 0, 0, 0, 0],
    &[2, 1, 1, b'l', 0, 0, 0, 1, 1, b'r', 0, 0, 0, 0, 0, 0, 0],
];

struct One(Vec<u8>);

impl Source for One {
    fn has_holes(&self, _: u32) -> bool {
        false
    }

    fn item(&self, _: u8, _: u32) -> &[u8] {
        &self.0
    }

    fn late(&self, _: u32) -> Late<'_> {
        Late::NotYet
    }

    fn bindings(&self, _: usize) -> Vec<Vec<u8>> {
        Vec::new()
    }
}

fn function(m: &mut Machine, ty: Tm, body: Tm) -> Tm {
    let f = m.out().lam(Name(0), Binder::Term, body);
    let of = m.out().pi(Name(0), ty, ty);
    m.out().mk(Node::The(of, f))
}

fn line(m: &mut Machine, ty: Tm) -> Tm {
    let interval = m.out().mk(Node::Interval);
    m.out().pi(Name(0), interval, ty)
}

/// p : 𝕀 → T, h : (φ : 𝔽) → ([φ] → T) → T, F : T → Type, mk : (t : T) → F t, ix : (t : T) → F t → T
fn first(m: &mut Machine, ty: Tm) -> Cx {
    let (p, phi) = (line(m, ty), m.out().var(0));
    let proofs = m.out().mk(Node::PrfSort(phi));
    let partial = m.out().pi(Name(0), proofs, ty);
    let h = m.out().pi(Name(0), partial, ty);
    let cofs = m.out().mk(Node::CofSort);
    let h = m.out().pi(Name(0), cofs, h);
    let zero = m.level_nat(0);
    let universe = m.out().mk(Node::Type(zero));
    let family = m.out().pi(Name(0), ty, universe);
    let [near, far] = [1, 2].map(|f| {
        let f = m.out().var(f);
        m.out().app(f, &[phi])
    });
    let mk = m.out().pi(Name(0), ty, near);
    let ix = m.out().pi(Name(0), far, ty);
    let ix = m.out().pi(Name(0), ty, ix);
    let all = [p, h, family, mk, ix];
    all.into_iter().fold(Cx::empty(Lenv::NONE), |cx, t| {
        let of = m.eval_in(cx.env, t);
        m.assume(cx, of).0
    })
}

const FIRST: u32 = 5;

struct Made {
    seed: u64,
    ty: Tm,
    /// with the text that is to solve each, in the context where it was made, and what it may lose first
    owed: Vec<(BlankId, At, Vec<u32>)>,
}

impl Made {
    fn roll(&mut self, n: u32) -> u32 {
        self.seed = (self.seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
        (self.seed >> 33) as u32 % n
    }

    fn con(&mut self, m: &mut Machine, fields: &[Tm]) -> Tm {
        let c = m.con_id(7, fields.len() as u32 / 2);
        m.out().mk(Node::Con(c, fields))
    }

    fn more(&mut self, m: &mut Machine, cx: Cx, size: u32) -> (Cx, Option<Tm>) {
        let of = m.eval_in(cx.env, self.ty);
        if self.roll(2) == 0 {
            return (m.assume(cx, of).0, None);
        }
        let t = self.term(m, cx, size, &|_| true);
        let v = m.later_in(cx.env, t);
        (m.define(cx, of, v), Some(t))
    }

    /// Of type T, naming the levels that `may` lets through.
    fn term(&mut self, m: &mut Machine, cx: Cx, size: u32, may: &dyn Fn(u32) -> bool) -> Tm {
        let dead = Vec::from_iter((0..cx.depth).filter(|&l| m.entry_at(cx, l) == Entry::Dead));
        let (ty, all) = (self.ty, (0..cx.depth).all(|l| may(l) || dead.contains(&l)));
        let term = |m: &Machine, l| m.entry_at(cx, l) <= Entry::Let;
        let dim = |m: &Machine, l| m.type_at(cx, l) == Val::INTERVAL;
        let dims = Vec::from_iter((0..cx.depth).filter(|&l| may(l) && dim(m, l)));
        match self.roll(if size == 0 { 2 } else { 12 }) {
            7 if !dims.is_empty() && may(0) => {
                let i = dims[self.roll(dims.len() as u32) as usize];
                let [p, i] = [0, i].map(|l| m.out().var(cx.depth - 1 - l));
                m.out().app(p, &[i])
            }
            // h φ (λ [φ]. t)
            8 if !dims.is_empty() && all => {
                let i = dims[self.roll(dims.len() as u32) as usize];
                let [h, i] = [1, i].map(|l| m.out().var(cx.depth - 1 - l));
                let zero = m.out().mk(Node::Zero);
                let face = m.out().mk(Node::Eq(i, zero));
                let proofs = m.out().mk(Node::PrfSort(face));
                let (phi, proofs) = (m.eval_in(cx.env, face), m.eval_in(cx.env, proofs));
                let s = m.clauses(phi).next().expect("it is 0, or may be");
                let inner = m.assume(cx, proofs).0;
                let inner = m.under(inner, s);
                let body = self.term(m, inner, size - 1, &|_| true);
                let u = m.out().lam(Name(0), Binder::Proof(face), body);
                m.out().app(h, &[face, u])
            }
            // ix t ?, where ? : F t is to be mk t
            10 if all => {
                let [family, mk, ix] = [2, 3, 4].map(|l| m.out().var(cx.depth - 1 - l));
                let t = self.term(m, cx, size - 1, may);
                let [of, tm] = [family, mk].map(|f| m.out().app(f, &[t]));
                let of = m.eval_in(cx.env, of);
                let (id, _) = m.new_blank(m.outer(cx, cx.bound), of, 0);
                self.owed.push((id, At { tm, cx }, Vec::new()));
                let node = m.blank_node(id, cx);
                m.out().app(ix, &[t, node])
            }
            // a field of a blank that is split
            11 if all => {
                let names = ["l", "r"].map(|it| m.name(it));
                let (home, labels) = (m.outer(cx, cx.bound), m.out().labels(&names));
                let pair = m.out().mk(Node::RecTy(labels, &[ty; 2]));
                let [pair, of] = [pair, ty].map(|t| m.eval_in(cx.env, t));
                let whole = m.new_blank(home, pair, 0).0;
                let parts = [0; 2].map(|_| {
                    let (part, tm) = (
                        m.new_blank(home, of, 0).0,
                        self.term(m, home, size - 1, may),
                    );
                    self.owed.push((part, At { tm, cx: home }, Vec::new()));
                    m.blank_node(part, home)
                });
                let tm = m.out().mk(Node::Rec(labels, &parts));
                self.owed.push((whole, At { tm, cx: home }, Vec::new()));
                let node = m.blank_node(whole, cx);
                m.out().mk(Node::Proj(node, names[self.roll(2) as usize]))
            }
            // (λ i. t) 0, at its type
            9 if all => {
                let inner = m.assume(cx, Val::INTERVAL).0;
                let body = self.term(m, inner, size - 1, &|_| true);
                let f = m.out().lam(Name(0), Binder::Dim, body);
                let (line, zero) = (line(m, ty), m.out().mk(Node::Zero));
                let f = m.out().mk(Node::The(line, f));
                m.out().app(f, &[zero])
            }
            0 | 1 => match (FIRST..cx.depth)
                .filter(|&l| may(l) && term(m, l))
                .nth(self.roll(6) as usize)
            {
                Some(l) => m.out().var(cx.depth - 1 - l),
                None => self.con(m, &[]),
            },
            2 | 3 => {
                let both = [0, 1].map(|_| self.term(m, cx, size - 1, may));
                self.con(m, &both)
            }
            4 if all => {
                let (inner, value) = self.more(m, cx, size - 1);
                let body = self.term(m, inner, size - 1, &|_| true);
                let Some(value) = value else {
                    let (f, x) = (function(m, ty, body), self.term(m, cx, size - 1, may));
                    return m.out().app(f, &[x]);
                };
                m.out().let_in(Name(0), ty, value, body)
            }
            5 | 6 if all => {
                let (guard, of) = (self.roll(3) == 0, m.eval_in(cx.env, ty));
                let home = if guard { cx } else { m.outer(cx, cx.bound) };
                let (id, _) = m.new_blank(home, of, 0);
                m.row_mut(id).guard = guard;
                let node = m.blank_node(id, cx);
                // what it loses, with every let that may rest on that
                let from = self.roll(2 * home.depth + 1);
                let from =
                    if from >= FIRST && from < home.depth && m.entry_at(home, from) <= Entry::Let {
                        from
                    } else {
                        home.depth
                    };
                let lost = |l: &u32| *l == from || *l > from && m.entry_at(home, *l) == Entry::Let;
                let lost = Vec::from_iter((0..home.depth).filter(lost));
                let tm = self.term(m, home, size - 1, &|l| !lost.contains(&l));
                self.owed.push((id, At { tm, cx: home }, lost));
                node
            }
            _ => self.con(m, &[]),
        }
    }

    fn solve_some(&mut self, m: &mut Machine, all: bool) {
        for (id, it, mut lost) in std::mem::take(&mut self.owed) {
            if !lost.is_empty() && self.roll(2) == 0 {
                let (first, depth) = (lost[0], it.cx.depth);
                match first + lost.len() as u32 == depth && !m.row(id).guard {
                    true => m.prune_from(id, first),
