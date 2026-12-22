





















                                "{}: {jn} at {part} path {p:?} is accepted: the kernel does not look there",
                                def.name
                            "*" => matches!(here, Tm::Prf),
                            "0" => is_var || is_dim,
                            "⊤" => is_var || is_cof,
                            ),
                            _ => !(is_dim || is_cof),
                            accepted(g, &names, body, m)
                            accepted(g, &names, m, def.ty)
                            continue;
                            None => undecided += 1,
                            Some(false) => {}
                            Some(true) => panic!(
                        .map(move |q| p.iter().chain(q.iter()).copied().collect())
                        a_ty,
                        at = ts.children_under(at)[k].0;
                        break;
                        e_ref,
                        face_term(ts, f, lev as u32),
                        here,
                        if fits {
                        let fits = match jn {
                        let m = replace_at(ts, root, p, j);
                        let mut q = p.clone();
                        let v = if part == "body" {
                        match v {
                        mutants += 1;
                        q.push(k);
                        s,
                        Tm::CofEq(..) | Tm::CofAnd(..) | Tm::CofOr(..) | Tm::CofTop | Tm::CofBot
                        ts.add(Tm::I0),
                        ts.add(Tm::I1)
                        ts.add(Tm::Var(Ix(0)))
                        tube,
                        work.push((child, q));
                        }
                        }
                        } else {
                        };
                        };
                    "hcom tubes, leaf {ln}, the faces {} hold together: {chain:?}",
                    "hypotheses, term leaf {ln}, type leaf {tl}, the faces {} hold together: {chain:?}",
                    (n, f(c))
                    );
                    .map(move |q| p.iter().chain(q.iter()).copied().collect::<Vec<_>>())
                    ];
                    accepted(g, &[], body, ty),
                    accepted(g, &[], body, ty),
                    body = ts.add(Tm::HCom(args));
                    body = ts.add(Tm::ILam(nm(x), body));
                    body = ts.add(Tm::LamP(phi, body));
                    chain.pop(); // every proper prefix can hold: only the leaf may be dead
                    for &k in p {
                    for (jn, j) in junks {
                    for (k, (child, _)) in ts.children_under(x).into_iter().enumerate() {
                    if live { "can" } else { "cannot" }
                    if live { "can" } else { "cannot" }
                    if paths.len() >= 4000 {
                    let (n, c) = ts.field(fs, k);
                    let args = ts.args(&run);
                    let dom = ts.add(Tm::PrfType(phi));
                    let here = ts.get(at);
                    let is_cof = matches!(
                    let is_dim = matches!(here, Tm::I0 | Tm::I1);
                    let is_var = matches!(here, Tm::Var(_));
                    let mut at = root;
                    let phi = face_term(ts, f, lev as u32);
                    let run = [
                    let s = if lev == 0 {
                    let tube = ts.add(Tm::Bind(nm("z"), body));
                    paths.push(p);
                    paths.swap(k, rng.below(k + 1));
                    Some(if live { want_live } else { want_dead }),
                    Some(if live { want_live } else { want_dead }),
                    ty = ts.add(Tm::Pi(nm("*"), dom, ty));
                    ty = ts.add(Tm::Pi(nm(x), it, ty));
                    y.iter()
                    }
                    }
                    }
                    }
                    } else {
                    };
                ("*", star, "[]", empty, false, false),
                ("*", star, false, false),
                ("[]", empty, "*", star, false, false),
                ("[]", empty, "[]", empty, false, true),
                ("[]", empty, false, true),
                ("one", e_ref, "one", e_ref, false, true),
                ("one", e_ref, true, true),
                ("Type 0", type0, false, true),
                ("ℕ", a_ty, "*", star, false, false),
                ("ℕ", a_ty, "[]", empty, false, true),
                ("ℕ", a_ty, "one", e_ref, true, true),
                ("ℕ", a_ty, "Type 0", type0, false, true),
                (body, ty)
                );
                );
                .collect()
                .collect();
                .flat_map(|p| {
                .map(|k| {
                assert_eq!(
                assert_eq!(
                b = rng.below(2) as u8;
                body = ts.add(Tm::CLam(nm("a"), body));
                chain.push(random_face(&mut rng, 2));
                continue;
                continue;
                d.iter()
                dead_towers += 1;
                Face::Eq(a, b)
                Face::Eq(b, a)
                for (lev, f) in chain.iter().enumerate().rev() {
                for (lev, f) in chain.iter().enumerate().rev() {
                for k in (1..paths.len()).rev() {
                for p in paths.iter().take(40) {
                for x in ["l", "j", "i"] {
                if chain.len() < len && !satisfiable(&chain) {
                let (body, ty) = close(body, a_ty);
                let (body, ty) = close(body, ty);
                let (mut body, mut ty) = (leaf, tleaf);
                let mut body = leaf;
                let mut paths: Vec<Vec<usize>> = Vec::new();
                let mut work: Vec<(TmId, Vec<usize>)> = vec![(root, Vec::new())];
                live_towers += 1;
                rep[x.max(y) as usize] = x.min(y);
                Tm::Rec(fs2)
                Tm::RecTy(fs2)
                tries += 1;
                ty = ts.add(Tm::Pi(nm("a"), ct, ty));
                while let Some((x, p)) = work.pop() {
                x = rep[x as usize];
                }
                }
                }
                }
                }
                }
                }
                })
                })
            "`{name}`, of the test's own source, is admitted"
            "only {mutants} mutants: the session has shrunk"
            "{live_towers} live, {dead_towers} dead"
            "{undecided} of {mutants} mutants hit a resource limit"
            ("*", ts.add(Tm::Prf)),
            ("0", ts.add(Tm::I0)),
            ("Type 0", ts.add(Tm::Type(z))),
            ("⊤", ts.add(Tm::CofTop)),
            .collect();
            .flat_map(|p| {
            .iter()
            // hcom 0 1 ℕ [f1 ↦ z. hcom 0 z ℕ [f2 ↦ z'. … LEAF] one] one
            // λ[f1]. λ[f2]. … LEAF : [f1] → [f2] → … → TYPE-LEAF
            0 => Face::Top,
            1 => Face::Bot,
            ] {
            ] {
            _ => Face::Eq(rng.below(2) as u8, rng.below(2) as u8),
            Box::new(random_face(rng, depth - 1)),
            Box::new(random_face(rng, depth - 1)),
            Box::new(random_face(rng, depth - 1)),
            Box::new(random_face(rng, depth - 1)),
            c
            c.globals.lookup(&own(name)).is_some(),
            for (ln, leaf, want_live, want_dead) in [
            for (part, root) in [("type", def.ty), ("body", body)] {
            for (tl, tleaf, ln, leaf, want_live, want_dead) in [
            g.def(e).expect("admitted").ty,
            if b == a {
            if chain.len() < len {
            if live {
            if rng.below(2) == 0 {
            if x != y {
            let (a, b) = (f(a), f(b));
            let (a, d, u) = (f(a), f(d), f(u));
            let (a, u) = (f(a), f(u));
            let (a, u) = (f(a), f(u));
            let (x, y) = (dim(*a), dim(*b));
            let (x, y) = (dnf(a), dnf(b));
            let (x, y) = (face_term(ts, a, extra), face_term(ts, b, extra));
            let (x, y) = (face_term(ts, a, extra), face_term(ts, b, extra));
            let (x, y) = (find(&rep, a), find(&rep, b));
            let a = 2 + rng.below(3) as u8;
            let a = ts.args(&[]);
            let a2 = ts.args(&v);
            let b = f(b);
            let close = |mut body: TmId, mut ty: TmId| {
            let def = g.def(DefId(i as u32)).expect("in range");
            let fs2 = ts.fields(&v);
            let len = 1 + rng.below(4);
            let live = satisfiable(&chain);
            let mut b = rng.below(5) as u8;
            let mut chain: Vec<Face> = Vec::new();
            let mut tries = 0;
            let mut v = dnf(a);
            let names = def.level_names.to_vec();
            let Some(body) = def.body.term() else {
            let u = f(u);
            let v: Vec<(Name, TmId)> = (0..fs.len())
            let v: Vec<TmId> = (0..args.len()).map(|k| f(ts.arg(args, k))).collect();
            live_towers > 1000 && dead_towers > 200,
            mutants > 5000,
            replace_at(ts, c, rest, new)
            ts.add(if matches!(tm, Tm::RecTy(_)) {
            ts.add(Tm::App(a, u))
            ts.add(Tm::CofAnd(x, y))
            ts.add(Tm::CofEq(x, y))
            ts.add(Tm::CofOr(x, y))
            ts.add(Tm::Con(c, a2))
            ts.add(Tm::Def(e, no_levels)),
            ts.add(Tm::Lam(x, b))
            ts.add(Tm::Let(x, a, d, u))
            ts.add(Tm::Pi(x, a, b))
            ts.add(Tm::Proj(u, n))
            ts.add(Tm::Sys(a))
            ts.add(Tm::The(a, u))
            undecided * 100 < mutants,
            v
            v.extend(dnf(b));
            while chain.len() < len && tries < 200 {
            while rep[x as usize] != x {
            x
            x.iter()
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
            } else {
            } else {
            })
            })
            };
            };
        (self.next() % (n as u64)) as usize
        ),
        ),
        );
        );
        );
        );
        );
        // junk that fits nowhere but at its own sort. What stands at a position is read off its syntax; a variable may be
        // of any sort, so it only gets `*`.
        // the generator still makes both kinds in number
        0 => ts.add(Tm::I0),
        0..=4 => {
        1 => ts.add(Tm::I1),
        5 => Face::CofVar,
        6 => match rng.below(4) {
        7 | 8 => Face::Or(
        ];
        _ => Face::And(
        _ => ts.map_shape(t, &mut |c, _| f(c)).unwrap_or(t),
        assert!(
        assert!(
        assert!(
        assert!(
        clauses = clauses
        Err(_) => Some(false),
        Err(e) if e.kind == ErrorKind::ResourceLimit => None,
        Face::And(a, b) => {
        Face::And(a, b) => {
        Face::Bot => ts.add(Tm::CofBot),
        Face::Bot => vec![],
        Face::CofVar => ts.add(Tm::Var(Ix(extra))),
        Face::Eq(a, b) => vec![vec![(*a, *b)]],
        Face::Eq(a, b) => {
        Face::Or(a, b) => {
        Face::Or(a, b) => {
        Face::Top => ts.add(Tm::CofTop),
        Face::Top | Face::CofVar => vec![vec![]],
        find(&rep, 0) != find(&rep, 1)
        fn find(rep: &[u8; 5], mut x: u8) -> u8 {
        for &(a, b) in c {
        for _ in 0..3000 {
        for i in 0..g.defs().len() {
        i += 1;
        let (e_ref, a_ty) = (
        let (it, ct) = (ts.add(Tm::IType), ts.add(Tm::CofType));
        let (mut live_towers, mut dead_towers) = (0, 0);
        let (mut mutants, mut undecided) = (0u32, 0u32);
        let c = session();
        let c = session();
        let d = dnf(f);
        let e = g.lookup(&own("one")).expect("admitted");
        let empty = {
        let g = &c.globals;
        let g = &c.globals;
        let junks = [
        let mut rep: [u8; 5] = [0, 1, 2, 3, 4];
        let mut rng = Rng(0x7A7A);
        let mut rng = Rng(0xDEAD);
        let mut z = self.0;
        let nm = |s: &str| ts.name(s);
        let no_levels = ts.level_args(&[]);
        let r = if i == first {
        let star = ts.add(Tm::Prf);
        let ts = g.terms();
        let ts = g.terms();
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let z = ts.level(Level::constant(0));
        Ok(judged) => Some(judged.is_some()),
        r
        return new;
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        tm @ (Tm::RecTy(fs) | Tm::Rec(fs)) => {
        Tm::App(a, u) => {
        Tm::Con(c, args) => {
        Tm::Lam(x, b) => {
        Tm::Let(x, a, d, u) => {
        Tm::Pi(x, a, b) => {
        Tm::Proj(u, n) => {
        Tm::The(a, u) => {
        Tm::Var(_)
        v => ts.add(Tm::Var(Ix(extra + 3 - u32::from(v - 2)))),
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z ^ (z >> 31)
        | Tm::DataTy(..)
        | Tm::Def(..)
        | Tm::Elim(..)
        | Tm::Lit(_) => t,
        | Tm::Meta(_)
        | Tm::PathCon(..)
        | Tm::RecordTy(..)
        | Tm::Type(_)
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
        } else {
        },
        };
        };
    And(Box<Face>, Box<Face>),
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    Bot,
    c
    clauses.iter().any(|c| {
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    CofVar,
    Eq(u8, u8), // 0: the endpoint 0, 1: the endpoint 1, 2..=4: the three dimension variables
    fn below(&mut self, n: usize) -> usize {
    fn next(&mut self) -> u64 {
    for f in chain {
    for name in ["one", "dead", "tube"] {
    format!("{}.{name}", antt_elab::session::TEXT_MODULE)
    let c = antt_elab::session::check_file(SOURCE, antt_terms::StackBudget::UNLIMITED);
    let dim = |d: u8| match d {
    let mut clauses: Vec<Vec<(u8, u8)>> = vec![vec![]];
    let mut i = 0usize;
    let names: Vec<&str> = names.iter().map(|name| &**name).collect();
    let Some((&first, rest)) = path.split_first() else {
    map_children(ts, t, &mut |c| {
    match f {
    match f {
    match g.judge(&names, Statement::Holds { ty, tm: t }) {
    match rng.below(if depth == 0 { 7 } else { 10 }) {
    match ts.get(t) {
    Or(Box<Face>, Box<Face>),
    reason = "a test reads what it likes"
    Top,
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
    })
    });
    });
    };
    };
  suc : ℕ → ℕ
  zero : ℕ
";
#![allow(
#[derive(Clone, Debug)]
#[test]
#[test]
)]
// ---------------------------------------------------------------- junk
// ---------------------------------------------------------------- the oracle
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!    cannot: all of those are accepted but `*`, which is no term.
//!    decided here by an oracle that shares nothing with the kernel (disjunctive normal form, then union-find over
//!    definitions of this file), with a subterm of its type or of its body (up to 40 of each, all of them in a small one) replaced by something that fits
//!    only at its own sort (`*`, `0`, `⊤`; a universe where a dimension or a cofibration stands). An accepted mutant is a
//!    position that the kernel does not look at. `dead` and `tube` hold `[]` in dead positions, where the walk alone looks.
//!    whose every proper prefix can hold, so that only the leaf can be dead. Whether the faces can hold together is
//!    {0, 1, i, j, l}). Where they can: honest text is accepted, and ill-typed text, `[]` and `*` are refused. Where they
//! 1. `deadness_agrees_with_an_oracle`: random towers of faces, carried by `hcom` tubes and by `λ[φ]` / `[φ] →`,
//! 2. `junk_is_refused_wherever_it_is_put`: every definition of a small session (the built-in prelude and a few
//! Dead positions: text under faces that cannot hold together. The kernel types nothing there, and holds what stands
//! kernel's, `Globals::judge`:
//! there to the grammar of raw terms, as it holds all text (`docs/kernel/cubical.md`, "Dead positions").
//! Two tests with fixed seeds, which ask a door of the
/// can all the faces hold together? (some clause of the conjunction's normal form does not identify 0 with 1)
/// disjunctive normal form: each clause a list of equations (a cofibration variable constrains nothing)
/// t's children rebuilt by f, in the order of Terms::children_under.
/// the face as a term under the four outer binders (i j l : I) (a : F) and extra tube binders
/// The kernel's name for the item `name` of [`SOURCE`].
/// Whether the kernel says that `t : ty`, both closed, at the level names given. `None`: a resource limit.
abbrev dead : (i : 𝕀) → [ i = 0 ] → ℕ
abbrev one : ℕ
abbrev tube : ℕ
const SOURCE: &str = "\
data ℕ : Type 0 where
dead i = [ i = 0 ↦ zero | i = 1 ↦ [ ] ]
enum Face {
fn accepted(g: &Globals, names: &[std::sync::Arc<str>], t: TmId, ty: TmId) -> Option<bool> {
fn deadness_agrees_with_an_oracle() {
fn dnf(f: &Face) -> Vec<Vec<(u8, u8)>> {
fn face_term(ts: &Terms, f: &Face, extra: u32) -> TmId {
fn junk_is_refused_wherever_it_is_put() {
fn map_children(ts: &Terms, t: TmId, f: &mut dyn FnMut(TmId) -> TmId) -> TmId {
fn own(name: &str) -> String {
fn random_face(rng: &mut Rng, depth: u32) -> Face {
fn replace_at(ts: &Terms, t: TmId, path: &[usize], new: TmId) -> TmId {
fn satisfiable(chain: &[Face]) -> bool {
fn session() -> antt_elab::session::Checked {
impl Rng {
one = suc zero
struct Rng(u64);
tube = hcom 0 1 zero [ 0 = 1 ↦ z. [ ] ]
use antt_terms::globals::Statement;
use antt_terms::level::Level;
use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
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
