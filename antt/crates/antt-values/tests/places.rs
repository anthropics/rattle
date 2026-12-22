




















                        from
                        home.depth
                        m.new_blank(home, of, 0).0,
                        self.term(m, home, size - 1, may),
                    !m.terms.hole(finished),
                    "{seed}: {} from {} open {:?}",
                    );
                    cx,
                    cx,
                    cx,
                    cx,
                    cx,
                    false => m.prune(id, &lost),
                    if from >= FIRST && from < home.depth && m.entry_at(home, from) <= Entry::Let {
                    let (f, x) = (function(m, ty, body), self.term(m, cx, size - 1, may));
                    let (part, tm) = (
                    let v = m.later_in(it.cx.env, it.tm);
                    m.blank_node(part, home)
                    m.open_blanks()
                    m.show(finished, 400),
                    m.show(it.tm, 400),
                    m.solve(id, v, None)
                    return m.out().app(f, &[x]);
                    self.owed.push((part, At { tm, cx: home }, Vec::new()));
                    tm: m.out().app(f, &[x]),
                    tm: m.put_for(tm, depth, &[x]),
                    tm: m.quote(cx, v),
                    tm: m.shared_again(tm, depth),
                    tm: m.weaken(it, cx),
                    true => m.prune_from(id, first),
                    } else {
                    };
                );
                .expect("all go");
                .expect("all go");
                .expect("it names none of them");
                .expect("not the first");
                .expect("not the new one");
                .filter(|&l| may(l) && term(m, l))
                .moved_by(tm, [to.depth, depth, 0], &back)
                .nth(self.roll(6) as usize)
                .relocate(it.tm, depth, &r, &mut Exact::new())
                .renamed(it.tm, [depth, more.depth], &swap)
                .renamed(tm, [depth + 1, depth], &back)
                .strengthen(At { tm, cx: far }, depth)
                // what it loses, with every let that may rest on that
                0 => m.assume(cx, Val::INTERVAL).0,
                0 => made.more(m, cx, 0).0,
                0 if !all => self.owed.push((id, it, lost)),
                1 if !m.row(id).guard => {
                _ => m.assume(cx, Val::INTERVAL).0,
                _ => m.solve_by(id, it),
                _ => made.more(m, cx, 2).0,
                assert!(
                assert!(m.check_in(it.cx, finished, of).is_ok(), "{seed}");
                assert_eq!(same, [true; 2], "{seed}: {}", m.show(it.tm, 400));
                At {
                At {
                At {
                At {
                At {
                cx,
                it,
                it,
                it,
                it,
                it,
                let (first, depth) = (lost[0], it.cx.depth);
                let (guard, of) = (self.roll(3) == 0, m.eval_in(cx.env, ty));
                let (home, labels) = (m.outer(cx, cx.bound), m.out().labels(&names));
                let (id, _) = m.new_blank(home, of, 0);
                let (id, _) = m.new_blank(m.outer(cx, cx.bound), of, 0);
                let (inner, value) = self.more(m, cx, size - 1);
                let (line, zero) = (line(m, ty), m.out().mk(Node::Zero));
                let (phi, proofs) = (m.eval_in(cx.env, face), m.eval_in(cx.env, proofs));
                let [family, mk, ix] = [2, 3, 4].map(|l| m.out().var(cx.depth - 1 - l));
                let [h, i] = [1, i].map(|l| m.out().var(cx.depth - 1 - l));
                let [of, tm] = [family, mk].map(|f| m.out().app(f, &[t]));
                let [p, i] = [0, i].map(|l| m.out().var(cx.depth - 1 - l));
                let [pair, of] = [pair, ty].map(|t| m.eval_in(cx.env, t));
                let body = self.term(m, inner, size - 1, &|_| true);
                let body = self.term(m, inner, size - 1, &|_| true);
                let body = self.term(m, inner, size - 1, &|_| true);
                let both = [0, 1].map(|_| self.term(m, cx, size - 1, may));
                let both: [Val; 2] = [it.tm, finished].map(|t| m.eval_in(it.cx.env, t));
                let f = m.out().lam(Name(0), Binder::Dim, body);
                let f = m.out().mk(Node::The(line, f));
                let face = m.out().mk(Node::Eq(i, zero));
                let finished = m.zonk(it.cx, it.tm);
                let from =
                let from = self.roll(2 * home.depth + 1);
                let home = if guard { cx } else { m.outer(cx, cx.bound) };
                let i = dims[self.roll(dims.len() as u32) as usize];
                let i = dims[self.roll(dims.len() as u32) as usize];
                let inner = m.assume(cx, proofs).0;
                let inner = m.assume(cx, Val::INTERVAL).0;
                let inner = m.under(inner, s);
                let lost = Vec::from_iter((0..home.depth).filter(lost));
                let lost = |l: &u32| *l == from || *l > from && m.entry_at(home, *l) == Entry::Let;
                let names = ["l", "r"].map(|it| m.name(it));
                let node = m.blank_node(id, cx);
                let node = m.blank_node(id, cx);
                let node = m.blank_node(whole, cx);
                let of = m.eval_in(cx.env, of);
                let pair = m.out().mk(Node::RecTy(labels, &[ty; 2]));
                let parts = [0; 2].map(|_| {
                let proofs = m.out().mk(Node::PrfSort(face));
                let s = m.clauses(phi).next().expect("it is 0, or may be");
                let same = both.map(|v| m.conv(it.cx.depth as usize, of, v, first));
                let Some(value) = value else {
                let t = self.term(m, cx, size - 1, may);
                let tm = m.out().mk(Node::Rec(labels, &parts));
                let tm = self.term(m, home, size - 1, &|l| !lost.contains(&l));
                let u = m.out().lam(Name(0), Binder::Proof(face), body);
                let whole = m.new_blank(home, pair, 0).0;
                let zero = m.out().mk(Node::Zero);
                lost.clear();
                m.eval_in(cx.env, tm),
                m.eval_in(Scope::empty(Lenv::NONE), ty),
                m.out().app(f, &[zero])
                m.out().app(h, &[face, u])
                m.out().app(ix, &[t, node])
                m.out().app(p, &[i])
                m.out().let_in(Name(0), ty, value, body)
                m.out().mk(Node::Proj(node, names[self.roll(2) as usize]))
                m.row_mut(id).guard = guard;
                made.solve_some(m, false);
                match first + lost.len() as u32 == depth && !m.row(id).guard {
                node
                None => self.con(m, &[]),
                self.con(m, &both)
                self.owed.push((id, At { tm, cx }, Vec::new()));
                self.owed.push((id, At { tm, cx: home }, lost));
                self.owed.push((whole, At { tm, cx: home }, Vec::new()));
                Some(l) => m.out().var(cx.depth - 1 - l),
                Some(m.out().var(depth - 1 - bound[l.checked_sub(1)? as usize]))
                steps.push(moved(made, m, steps[steps.len() - 1].1));
                tm: m.zonk(cx, it.tm),
                }
                }
                });
                },
                },
                },
                },
                },
                };
            &mut Made { seed: 0, ty, owed },
            (
            (
            (
            (
            (
            (it, At { tm, cx })
            (it, At { tm, cx })
            (it, At { tm, cx })
            (r.prefix, r.dst, r.stamp) = (0, to.depth, m.stamp());
            (r.prefix, r.dst, r.stamp) = (at, depth + 1, m.stamp());
            )
            )
            )
            )
            )
            );
            // (a variable is left behind, with the lets after it)
            // (λ i. t) 0, at its type
            // a field of a blank that is split
            // h φ (λ [φ]. t)
            // ix t ?, where ? : F t is to be mk t
            0 | 1 => match (FIRST..cx.depth)
            10 if all => {
            11 if all => {
            2 | 3 => {
            4 if all => {
            5 | 6 if all => {
            7 if !dims.is_empty() && may(0) => {
            8 if !dims.is_empty() && all => {
            9 if all => {
            _ => self.con(m, &[]),
            assert!(m.offends(&r, v, home.depth) && m.read(&r, v).is_err());
            At {
            bound.retain(|&l| m.entry_at(cx, l) != Entry::Dead);
            for (_, it) in steps {
            for _ in 0..4 {
            if !lost.is_empty() && self.roll(2) == 0 {
            it,
            let (f, x) = (m.weaken(At { tm, cx: outer }, cx), m.out().var(0));
            let (of, first) = (
            let (outer, tm) = (m.outer(cx, depth - 1), function(m, made.ty, it.tm));
            let (ty, owed) = (m.reference(Node::Data(d, 0, Levels::NONE)), Vec::new());
            let (v, of) = (m.later_in(cx.env, it.tm), m.eval_in(cx.env, made.ty));
            let at = FIRST + made.roll(depth - FIRST);
            let back = |l: u32| (l != at).then(|| l - u32::from(l > at));
            let back = |m: &mut Machine, l: u32| {
            let cx = (0..made.roll(3)).fold(cx, |cx, _| made.more(m, cx, 1).0);
            let cx = (0..made.roll(5)).fold(cx, |cx, _| match made.roll(4) {
            let cx = first(m, ty);
            let cx = if terms { m.restate(cx, &left) } else { cx };
            let d = m.data_id(7);
            let far = (0..70).fold(cx, |cx, k| match k % 9 {
            let gone = FIRST + made.roll(9);
            let left = Vec::from_iter((FIRST..cx.depth).filter(left));
            let left = |&l: &u32| l == gone || l > gone && m.entry_at(cx, l) == Entry::Let;
            let made = &mut Made { seed, ty, owed };
            let more = m.assume(cx, of).0;
            let mut bound = m.bound_from(cx, 0);
            let mut r = Ren::bare(cx);
            let mut r = Ren::own(cx);
            let mut steps = vec![(At { tm, cx }, At { tm, cx })];
            let of = m.type_at(cx, depth - 1);
            let size = 3 + made.roll(3);
            let swap = |l: u32| Some(if l == depth - 1 { depth } else { l });
            let terms = left.iter().all(|&l| m.entry_at(cx, l) <= Entry::Let);
            let tm = m
            let tm = m
            let tm = m
            let tm = m
            let tm = m
            let tm = m.read(&r, v).expect("all are taken");
            let tm = m.substitute(it.tm, &|m, x| m.out().var(x));
            let tm = m.weaken(it, far);
            let tm = made.term(m, cx, size, &|_| true);
            let to = (bound.iter()).fold(to, |to, _| m.assume(to, of).0);
            let to = m.assume(Cx::empty(Lenv::NONE), of).0;
            let v = m.eval_in(beside.env, t);
            let v = m.eval_in(cx.env, it.tm);
            let x = m.out().var(0);
            m.eval_in(Scope::empty(Lenv::NONE), ty),
            made.solve_some(m, true);
            match self.roll(3) {
            r.extra = (at..depth).map(|l| (l, l + 1)).collect();
            r.extra = bound.iter().copied().zip(1..).collect();
            return (m.assume(cx, of).0, None);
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
            });
            });
            },
            },
            };
        &self.0
        (m.define(cx, of, v), Some(t))
        (r.occurs, r.bars, r.stamp) = (Some(id), Some(Vec::new()), m.stamp());
        (self.seed >> 33) as u32 % n
        ),
        );
        // as a value, and in a closure
        // closed over its last variable, and applied again
        // past a new variable in the middle, and back
        // read where its lets are gone, under another variable
        // under many more variables, and back
        // with a variable put for itself
        // written out, and shared again
        0 => {
        1 => {
        2 => {
        4 => {
        5 if depth > FIRST && m.entry_at(cx, depth - 1) == Entry::Var => {
        6 => {
        7 if depth > FIRST => {
        _ => (
        _ if depth > FIRST && m.entry_at(cx, depth - 1) == Entry::Var => {
        bytes: 1 << 30,
        bytes: 1 << 30,
        false
        floor: 0,
        floor: 0,
        for (id, it, mut lost) in std::mem::take(&mut self.owed) {
        for t in [near, f] {
        if self.roll(2) == 0 {
        Late::NotYet
        let (c, [near, far]) = (m.con_id(7, 1), [0, 1].map(|x| m.out().var(x)));
        let (id, beside) = (m.new_blank(home, of, 0).0, m.assume(outer, of).0);
        let (made, of) = (
        let (outer, x) = m.assume(Cx::empty(Lenv::NONE), of);
        let (ty, all) = (self.ty, (0..cx.depth).all(|l| may(l) || dead.contains(&l)));
        let (ty, owed) = (m.reference(Node::Data(d, 0, Levels::NONE)), Vec::new());
        let body = made.con(m, &[near, far]);
        let c = m.con_id(7, fields.len() as u32 / 2);
        let d = m.data_id(7);
        let dead = Vec::from_iter((0..cx.depth).filter(|&l| m.entry_at(cx, l) == Entry::Dead));
        let dim = |m: &Machine, l| m.type_at(cx, l) == Val::INTERVAL;
        let dims = Vec::from_iter((0..cx.depth).filter(|&l| may(l) && dim(m, l)));
        let f = m.out().lam(Name(0), Binder::Term, body);
        let f = m.out().var(f);
        let home = m.assume(home, of).0;
        let home = m.define(outer, of, value);
        let mut r = Ren::bare(home);
        let of = m.eval_in(cx.env, self.ty);
        let of = m.eval_in(cx.env, t);
        let t = self.term(m, cx, size, &|_| true);
        let term = |m: &Machine, l| m.entry_at(cx, l) <= Entry::Let;
        let v = m.later_in(cx.env, t);
        let value = m.con_value(c, &[x, x]);
        m.assume(cx, of).0
        m.out().app(f, &[phi])
        m.out().mk(Node::Con(c, fields))
        match self.roll(if size == 0 { 2 } else { 12 }) {
        self.seed = (self.seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
        steps: u64::MAX,
        steps: u64::MAX,
        Vec::new()
        worker.task(&One(T.concat()), limits, |m| {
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
    &[0, 0, 0, 0, 0],
    &[2, 1, 1, b'l', 0, 0, 0, 1, 1, b'r', 0, 0, 0, 0, 0, 0, 0],
    &[2, 7, 0, 0, 0, 0, 0, 1, 0, 2],
    /// Of type T, naming the levels that `may` lets through.
    /// with the text that is to solve each, in the context where it was made, and what it may lose first
    all.into_iter().fold(Cx::empty(Lenv::NONE), |cx, t| {
    At, Binder, BlankId, Cx, Entry, Exact, Late, Lenv, Levels, Limits, Machine, Name, Node, Ren,
    fn bindings(&self, _: usize) -> Vec<Vec<u8>> {
    fn con(&mut self, m: &mut Machine, fields: &[Tm]) -> Tm {
    fn has_holes(&self, _: u32) -> bool {
    fn item(&self, _: u8, _: u32) -> &[u8] {
    fn late(&self, _: u32) -> Late<'_> {
    fn more(&mut self, m: &mut Machine, cx: Cx, size: u32) -> (Cx, Option<Tm>) {
    fn roll(&mut self, n: u32) -> u32 {
    fn solve_some(&mut self, m: &mut Machine, all: bool) {
    fn term(&mut self, m: &mut Machine, cx: Cx, size: u32, may: &dyn Fn(u32) -> bool) -> Tm {
    for seed in 0..30_000 {
    let (cx, depth) = (it.cx, it.cx.depth);
    let (p, phi) = (line(m, ty), m.out().var(0));
    let [near, far] = [1, 2].map(|f| {
    let all = [p, h, family, mk, ix];
    let cofs = m.out().mk(Node::CofSort);
    let f = m.out().lam(Name(0), Binder::Term, body);
    let family = m.out().pi(Name(0), ty, universe);
    let h = m.out().pi(Name(0), cofs, h);
    let h = m.out().pi(Name(0), partial, ty);
    let interval = m.out().mk(Node::Interval);
    let ix = m.out().pi(Name(0), far, ty);
    let ix = m.out().pi(Name(0), ty, ix);
    let limits = Limits {
    let limits = Limits {
    let mk = m.out().pi(Name(0), ty, near);
    let mut worker = Worker::new(&Session::new());
    let of = m.out().pi(Name(0), ty, ty);
    let partial = m.out().pi(Name(0), proofs, ty);
    let proofs = m.out().mk(Node::PrfSort(phi));
    let universe = m.out().mk(Node::Type(zero));
    let zero = m.level_nat(0);
    m.out().mk(Node::The(of, f))
    m.out().pi(Name(0), interval, ty)
    match made.roll(8) {
    owed: Vec<(BlankId, At, Vec<u32>)>,
    Scope, Session, Source, Tm, Val, Worker,
    seed: u64,
    ty: Tm,
    Worker::new(&Session::new()).task(&One(T.concat()), limits, |m| {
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
    })
    });
    });
    };
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Random contexts of variables and lets, with blanks that are pruned, moved and solved: whatever way a term goes from one context
//! to another, and whenever its blanks are solved, it has the value that it had.
/// data T where o : T; n : T → T → T
/// p : 𝕀 → T, h : (φ : 𝔽) → ([φ] → T) → T, F : T → Type, mk : (t : T) → F t, ix : (t : T) → F t → T
/// The ways from a context to another, each with the environment there in which the new term is to have the old value.
];
const FIRST: u32 = 5;
const T: [&[u8]; 3] = [
fn a_term_keeps_its_value_wherever_it_goes() {
fn another_contexts_variable_is_not_taken_for_a_let() {
fn first(m: &mut Machine, ty: Tm) -> Cx {
fn function(m: &mut Machine, ty: Tm, body: Tm) -> Tm {
fn line(m: &mut Machine, ty: Tm) -> Tm {
fn moved(made: &mut Made, m: &mut Machine, it: At) -> (At, At) {
impl Made {
impl Source for One {
struct Made {
struct One(Vec<u8>);
use antt_values::{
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
