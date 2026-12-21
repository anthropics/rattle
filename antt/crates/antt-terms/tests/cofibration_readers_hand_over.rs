






















                    format!("a fork {d1}/{d2} under a {name} chain of {links}"),
                    h
                    let h = mix(and, a, b);
                    log.borrow_mut().push((2, h));
                    sunk(d1, Shape::Atom, side),
                    sunk(d2, Shape::Atom, |k| !side(k)),
                    sunk(links, fork, side),
                    true,
                !under_and
                "{name}, atom {bad} of {atoms} bad: the calls differ"
                "{name}, atom {bad} of {atoms} bad: the result"
                "{name}, round {round}: an atom a recursion leaves alone was looked at"
                "{name}, round {round}: the atom that decides it was not looked at"
                ));
                );
                by_recursion(&ts, t, bad, &mut expected),
                CofF::And(a, b)
                CofF::And(a, b)
                CofF::Or(a, b)
                CofF::Or(a, b)
                folded,
                format!("a full tree of depth 5 under a {name} chain of {links}"),
                format!("{name} chain of {links}"),
                h
                h
                id
                id
                let fork = node(
                let h = mix(and, a, b);
                let h = mix(matches!(f, CofF::And(..)), x, y);
                let h = mix(matches!(ts.get(t), Tm::CofAnd(..)), x, y);
                let id = atom_id(atom);
                let id = atom_id(x);
                let x = by_recursion(ts, a, bad, log)?;
                let x = calls(a, log);
                let y = by_recursion(ts, b, bad, log)?;
                let y = calls(b, log);
                log.borrow_mut().push((1, id));
                log.borrow_mut().push((2, h));
                log.into_inner() == expected,
                log.push((1, id));
                log.push((2, h));
                log.push((2, h));
                None,
                Ok(h)
                out.push((
                quietly(&wired(&f, &keep)),
                quietly(&wired(&f, &keep)),
                Some(want),
                sunk(links, full(5), side),
                sunk(links, Shape::Atom, side),
                t,
                Tm::CofAnd(a, b)
                Tm::CofOr(a, b)
                under_and
                |and, a, b| {
                |t| atom(&ts, t, bad, &mut log.borrow_mut()),
                },
            "{name}: {} calls made, {} expected, first difference at {first:?}",
            ));
            ));
            );
            );
            );
            );
            );
            *next += 1;
            *next += 1;
            _ => atom(ts, t, bad, log),
            assert!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            atom => {
            CofF::And(a, b) | CofF::Or(a, b) => {
            CofF::Eq(I::var(*next), I::ZERO)
            expected.len()
            false
            for (d1, d2) in [(1usize, 40usize), (40, 1), (34, 40), (3, 3)] {
            if *and {
            if *and {
            if holds { CofF::Top } else { CofF::Bot }
            keep.remove(seen.last().expect("some atom is looked at"));
            let a = Rc::new(formula(a, next));
            let a = Rc::new(valued(a, *and, seed));
            let a = term(ts, a, next);
            let b = Rc::new(formula(b, next));
            let b = Rc::new(valued(b, *and, seed));
            let b = term(ts, b, next);
            let f = valued(&shape, true, &mut seed);
            let folded = ts.fold_cof(
            let holds = if next(seed).is_multiple_of(16) {
            let log: RefCell<Vec<(u8, u64)>> = RefCell::new(Vec::new());
            let mut expected = Vec::new();
            let mut keep: HashSet<usize> = seen.iter().copied().collect();
            let mut seen = Vec::new();
            let want = looks(&f, &mut seen);
            made == expected,
            made.len(),
            node(and, rest, Shape::Atom)
            node(and, Shape::Atom, rest)
            node(k % 2 == 0, rest, tooth)
            node(k % 2 == 0, tooth, rest)
            out.push((
            out.push((
            panic!("not one of these atoms: {:?}", ts.get(t))
            seen.push(addr(f));
            seen.push(addr(f));
            Tm::CofAnd(a, b) | Tm::CofOr(a, b) => {
            true
            ts.add(if *and {
            ts.add(Tm::Var(Ix(*next)))
            |and, a, b| {
            |x| log.borrow_mut().push((0, addr(x) as u64)),
            |x| {
            }
            }
            }
            }
            }
            }
            } else {
            } else {
            } else {
            } else {
            })
            },
            },
            };
        ("left", |_| true),
        ("right", |_| false),
        ("zigzag", |k| k % 2 == 0),
        );
        );
        // bad = 0: no atom is an error
        ^ b.wrapping_mul(0xc2b2_ae3d_27d4_eb4f).rotate_left(29)
        ^ u64::from(and)
        _ => CofF::Eq(I::var(1_000_000), I::ZERO),
        assert!(
        assert_eq!(whole, want, "{name}: the result");
        atom if keep.contains(&addr(atom)) => atom.clone(),
        CofF::And(a, b) => CofF::And(Rc::new(wired(a, keep)), Rc::new(wired(b, keep))),
        CofF::And(a, b) => looks(a, seen) && looks(b, seen),
        CofF::Bot => {
        CofF::Eq(i, _) => u64::from(i.as_var().expect("a variable")),
        CofF::Or(a, b) => CofF::Or(Rc::new(wired(a, keep)), Rc::new(wired(b, keep))),
        CofF::Or(a, b) => looks(a, seen) || looks(b, seen),
        CofF::Top => {
        for bad in (0..=atoms).step_by(if atoms > 200 { 37 } else { 1 }) {
        for links in (0usize..=3).chain(29..=36).chain([64, 70]) {
        for round in 0..10 {
        if k == bad { Err(k) } else { Ok(u64::from(k)) }
        if side(k) {
        if side(k) {
        let and = k % 3 != 0;
        let f = formula(&shape, &mut 0);
        let first = made.iter().zip(&expected).position(|(x, y)| x != y);
        let log: RefCell<Vec<(u8, u64)>> = RefCell::new(Vec::new());
        let made = log.into_inner();
        let mut atoms = 0;
        let mut expected = Vec::new();
        let t = term(&ts, &shape, &mut atoms);
        let Tm::Var(Ix(k)) = ts.get(t) else {
        let tooth = sunk(teeth, Shape::Atom, |j| (j + k) % 2 == 0);
        let want = calls(&f, &mut expected);
        let whole = f.fold(
        log.push((0, addr(f) as u64));
        log.push((1, u64::from(k)));
        match f {
        match ts.get(t) {
        node(depth.is_multiple_of(2), full(depth - 1), full(depth - 1))
        other => panic!("not one of these atoms: {other:?}"),
        other => panic!("not one of these atoms: {other:?}"),
        out.push((format!("{name} comb"), comb(40, 40, side)));
        Shape::Atom
        Shape::Atom => {
        Shape::Atom => {
        Shape::Atom => {
        Shape::Node(and, a, b) => {
        Shape::Node(and, a, b) => {
        Shape::Node(and, a, b) => {
        |f: &CofF| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| theta.entails(f))).ok();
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
        } else {
        };
    (0..links).fold(bottom, |rest, k| {
    (0..links).fold(Shape::Atom, |rest, k| {
    *seed
    *seed ^= *seed << 13;
    *seed ^= *seed << 17;
    *seed ^= *seed >> 7;
    ];
    a.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(7)
    Atom,
    fn atom(ts: &Terms, t: TmId, bad: u32, log: &mut Vec<(u8, u64)>) -> Result<u64, u32> {
    fn by_recursion(ts: &Terms, t: TmId, bad: u32, log: &mut Vec<(u8, u64)>) -> Result<u64, u32> {
    fn calls(f: &CofF, log: &mut Vec<(u8, u64)>) -> u64 {
    for (name, shape) in shapes() {
    for (name, shape) in shapes() {
    for (name, shape) in shapes() {
    for (name, side) in sides {
    if depth == 0 {
    let mut out = Vec::new();
    let mut seed = 0x2545_f491_4f6c_dd1d_u64;
    let quietly =
    let sides: [(&str, Side); 3] = [
    let theta = Cof::top(ILvl(0));
    let ts = Terms::new();
    match f {
    match f {
    match f {
    match s {
    match s {
    match s {
    Node(bool, Box<Shape>, Box<Shape>),
    out
    Shape::Node(and, Box::new(a), Box::new(b))
    std::ptr::from_ref(f).addr()
    type Side = fn(usize) -> bool;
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
    })
    })
#[derive(Clone, Debug)]
#[test]
#[test]
#[test]
// Cof::entails: looks at exactly the atoms a recursion with && and || looks at
// CofF::fold: enter / atom / join, each node once, in a recursion's order
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Terms::fold_cof: the same, and an Err at any atom ends it there
//! either side, two arms that both pass it, a comb whose every tooth crosses it.
//! makes, in its order. The shapes here are chosen around it: every chain length from 29 to 36 on
//! The readers of a cofibration formula read its first levels by recursion and hand what is deeper
//! to a loop (`interval.rs`, `SHALLOW`). Across that hand-over they make the calls a plain recursion
/// A nesting of connectives (true: a conjunction), made once and turned into a value or a term.
/// A spine of links links whose other operands are chains of teeth links each.
/// bottom under links links; side(k) says whether link k has the rest on its left.
/// Cof::rep panics on it, so looking at it is noticed.
/// f with every atom that is not in keep replaced by an equation on a variable that is not in scope:
/// stand under, so that the walk goes deep and is settled at a random place.
/// The atoms are i1 = 0, i2 = 0, ... from left to right.
/// The atoms are the variables of index 1, 2, ... from left to right.
/// The atoms are ⊤ and ⊥. Fifteen in sixteen are the value that does NOT settle the connective they
/// What a recursion answers, and the atoms it looks at.
enum Shape {
fn addr(f: &CofF) -> usize {
fn atom_id(f: &CofF) -> u64 {
fn comb(links: usize, teeth: usize, side: impl Fn(usize) -> bool) -> Shape {
fn entails_looks_at_the_atoms_a_recursion_looks_at() {
fn fold_cof_stops_at_any_atom_as_a_recursion_does() {
fn fold_makes_a_recursions_calls_at_the_hand_over() {
fn formula(s: &Shape, next: &mut u32) -> CofF {
fn full(depth: usize) -> Shape {
fn looks(f: &CofF, seen: &mut Vec<usize>) -> bool {
fn mix(and: bool, a: u64, b: u64) -> u64 {
fn next(seed: &mut u64) -> u64 {
fn node(and: bool, a: Shape, b: Shape) -> Shape {
fn shapes() -> Vec<(String, Shape)> {
fn sunk(links: usize, bottom: Shape, side: impl Fn(usize) -> bool) -> Shape {
fn term(ts: &Terms, s: &Shape, next: &mut u32) -> TmId {
fn valued(s: &Shape, under_and: bool, seed: &mut u64) -> CofF {
fn wired(f: &CofF, keep: &HashSet<usize>) -> CofF {
use antt_terms::interval::{Cof, CofF, I, ILvl};
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;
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
