// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dead positions: text under faces that cannot hold together. The kernel types nothing there, and holds what stands
//! there to the grammar of raw terms, as it holds all text (`docs/kernel/cubical.md`, "Dead positions").
//!
//! Two tests with fixed seeds, which ask a door of the
//! kernel's, `Globals::judge`:
//!
//! 1. `deadness_agrees_with_an_oracle`: random towers of faces, carried by `hcom` tubes and by `λ[φ]` / `[φ] →`,
//!    whose every proper prefix can hold, so that only the leaf can be dead. Whether the faces can hold together is
//!    decided here by an oracle that shares nothing with the kernel (disjunctive normal form, then union-find over
//!    {0, 1, i, j, l}). Where they can: honest text is accepted, and ill-typed text, `[]` and `*` are refused. Where they
//!    cannot: all of those are accepted but `*`, which is no term.
//! 2. `junk_is_refused_wherever_it_is_put`: every definition of a small session (the built-in prelude and a few
//!    definitions of this file), with a subterm of its type or of its body (up to 40 of each, all of them in a small one) replaced by something that fits
//!    only at its own sort (`*`, `0`, `⊤`; a universe where a dimension or a cofibration stands). An accepted mutant is a
//!    position that the kernel does not look at. `dead` and `tube` hold `[]` in dead positions, where the walk alone looks.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "a test reads what it likes"
)]

use antt_terms::globals::Statement;
use antt_terms::level::Level;
use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
use antt_terms::{ErrorKind, Globals};

const SOURCE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev one : ℕ
one = suc zero

abbrev dead : (i : 𝕀) → [ i = 0 ] → ℕ
dead i = [ i = 0 ↦ zero | i = 1 ↦ [ ] ]

abbrev tube : ℕ
tube = hcom 0 1 zero [ 0 = 1 ↦ z. [ ] ]
";

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % (n as u64)) as usize
    }
}

/// Whether the kernel says that `t : ty`, both closed, at the level names given. `None`: a resource limit.
fn accepted(g: &Globals, names: &[std::sync::Arc<str>], t: TmId, ty: TmId) -> Option<bool> {
    let names: Vec<&str> = names.iter().map(|name| &**name).collect();
    match g.judge(&names, Statement::Holds { ty, tm: t }) {
        Ok(judged) => Some(judged.is_some()),
        Err(e) if e.kind == ErrorKind::ResourceLimit => None,
        Err(_) => Some(false),
    }
}

/// The kernel's name for the item `name` of [`SOURCE`].
fn own(name: &str) -> String {
    format!("{}.{name}", antt_elab::session::TEXT_MODULE)
}

fn session() -> antt_elab::session::Checked {
    let c = antt_elab::session::check_file(SOURCE, antt_terms::StackBudget::UNLIMITED);
    for name in ["one", "dead", "tube"] {
        assert!(
            c.globals.lookup(&own(name)).is_some(),
            "`{name}`, of the test's own source, is admitted"
        );
    }
    c
}

// ---------------------------------------------------------------- the oracle

#[derive(Clone, Debug)]
enum Face {
    Eq(u8, u8), // 0: the endpoint 0, 1: the endpoint 1, 2..=4: the three dimension variables
    And(Box<Face>, Box<Face>),
    Or(Box<Face>, Box<Face>),
    Top,
    Bot,
    CofVar,
}

fn random_face(rng: &mut Rng, depth: u32) -> Face {
    match rng.below(if depth == 0 { 7 } else { 10 }) {
        0..=4 => {
            let a = 2 + rng.below(3) as u8;
            let mut b = rng.below(5) as u8;
            if b == a {
                b = rng.below(2) as u8;
            }
            if rng.below(2) == 0 {
                Face::Eq(a, b)
            } else {
                Face::Eq(b, a)
            }
        }
        5 => Face::CofVar,
        6 => match rng.below(4) {
            0 => Face::Top,
            1 => Face::Bot,
            _ => Face::Eq(rng.below(2) as u8, rng.below(2) as u8),
        },
        7 | 8 => Face::Or(
            Box::new(random_face(rng, depth - 1)),
            Box::new(random_face(rng, depth - 1)),
        ),
        _ => Face::And(
            Box::new(random_face(rng, depth - 1)),
            Box::new(random_face(rng, depth - 1)),
        ),
    }
}

/// disjunctive normal form: each clause a list of equations (a cofibration variable constrains nothing)
fn dnf(f: &Face) -> Vec<Vec<(u8, u8)>> {
    match f {
        Face::Eq(a, b) => vec![vec![(*a, *b)]],
        Face::Top | Face::CofVar => vec![vec![]],
        Face::Bot => vec![],
        Face::Or(a, b) => {
            let mut v = dnf(a);
            v.extend(dnf(b));
            v
        }
        Face::And(a, b) => {
            let (x, y) = (dnf(a), dnf(b));
            x.iter()
                .flat_map(|p| {
                    y.iter()
                        .map(move |q| p.iter().chain(q.iter()).copied().collect())
                })
                .collect()
        }
    }
}

/// can all the faces hold together? (some clause of the conjunction's normal form does not identify 0 with 1)
fn satisfiable(chain: &[Face]) -> bool {
    let mut clauses: Vec<Vec<(u8, u8)>> = vec![vec![]];
    for f in chain {
        let d = dnf(f);
        clauses = clauses
            .iter()
            .flat_map(|p| {
                d.iter()
                    .map(move |q| p.iter().chain(q.iter()).copied().collect::<Vec<_>>())
            })
            .collect();
    }
    clauses.iter().any(|c| {
        let mut rep: [u8; 5] = [0, 1, 2, 3, 4];
        fn find(rep: &[u8; 5], mut x: u8) -> u8 {
            while rep[x as usize] != x {
                x = rep[x as usize];
            }
            x
        }
        for &(a, b) in c {
            let (x, y) = (find(&rep, a), find(&rep, b));
            if x != y {
                rep[x.max(y) as usize] = x.min(y);
            }
        }
        find(&rep, 0) != find(&rep, 1)
    })
}

/// the face as a term under the four outer binders (i j l : I) (a : F) and extra tube binders
fn face_term(ts: &Terms, f: &Face, extra: u32) -> TmId {
    let dim = |d: u8| match d {
        0 => ts.add(Tm::I0),
        1 => ts.add(Tm::I1),
        v => ts.add(Tm::Var(Ix(extra + 3 - u32::from(v - 2)))),
    };
    match f {
        Face::Eq(a, b) => {
            let (x, y) = (dim(*a), dim(*b));
            ts.add(Tm::CofEq(x, y))
        }
        Face::And(a, b) => {
            let (x, y) = (face_term(ts, a, extra), face_term(ts, b, extra));
            ts.add(Tm::CofAnd(x, y))
        }
        Face::Or(a, b) => {
            let (x, y) = (face_term(ts, a, extra), face_term(ts, b, extra));
            ts.add(Tm::CofOr(x, y))
        }
        Face::Top => ts.add(Tm::CofTop),
        Face::Bot => ts.add(Tm::CofBot),
        Face::CofVar => ts.add(Tm::Var(Ix(extra))),
    }
}

#[test]
fn deadness_agrees_with_an_oracle() {
    antt_terms::with_large_stack(|_| {
        let c = session();
        let g = &c.globals;
        let ts = g.terms();
        let e = g.lookup(&own("one")).expect("admitted");
        let no_levels = ts.level_args(&[]);
        let (e_ref, a_ty) = (
            ts.add(Tm::Def(e, no_levels)),
            g.def(e).expect("admitted").ty,
        );
        let (it, ct) = (ts.add(Tm::IType), ts.add(Tm::CofType));
        let nm = |s: &str| ts.name(s);
        let empty = {
            let a = ts.args(&[]);
            ts.add(Tm::Sys(a))
        };
        let star = ts.add(Tm::Prf);
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let mut rng = Rng(0xDEAD);
        let (mut live_towers, mut dead_towers) = (0, 0);
        for _ in 0..3000 {
            let len = 1 + rng.below(4);
            let mut chain: Vec<Face> = Vec::new();
            let mut tries = 0;
            while chain.len() < len && tries < 200 {
                tries += 1;
                chain.push(random_face(&mut rng, 2));
                if chain.len() < len && !satisfiable(&chain) {
                    chain.pop(); // every proper prefix can hold: only the leaf may be dead
                }
            }
            if chain.len() < len {
                continue;
            }
            let live = satisfiable(&chain);
            if live {
                live_towers += 1;
            } else {
