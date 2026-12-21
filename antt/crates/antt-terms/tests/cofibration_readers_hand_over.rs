// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The readers of a cofibration formula read its first levels by recursion and hand what is deeper
//! to a loop (`interval.rs`, `SHALLOW`). Across that hand-over they make the calls a plain recursion
//! makes, in its order. The shapes here are chosen around it: every chain length from 29 to 36 on
//! either side, two arms that both pass it, a comb whose every tooth crosses it.

use antt_terms::interval::{Cof, CofF, I, ILvl};
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

/// A nesting of connectives (true: a conjunction), made once and turned into a value or a term.
#[derive(Clone, Debug)]
enum Shape {
    Atom,
    Node(bool, Box<Shape>, Box<Shape>),
}

fn node(and: bool, a: Shape, b: Shape) -> Shape {
    Shape::Node(and, Box::new(a), Box::new(b))
}

/// bottom under links links; side(k) says whether link k has the rest on its left.
fn sunk(links: usize, bottom: Shape, side: impl Fn(usize) -> bool) -> Shape {
    (0..links).fold(bottom, |rest, k| {
        let and = k % 3 != 0;
        if side(k) {
            node(and, rest, Shape::Atom)
        } else {
            node(and, Shape::Atom, rest)
        }
    })
}

fn full(depth: usize) -> Shape {
    if depth == 0 {
        Shape::Atom
    } else {
        node(depth.is_multiple_of(2), full(depth - 1), full(depth - 1))
    }
}

/// A spine of links links whose other operands are chains of teeth links each.
fn comb(links: usize, teeth: usize, side: impl Fn(usize) -> bool) -> Shape {
    (0..links).fold(Shape::Atom, |rest, k| {
        let tooth = sunk(teeth, Shape::Atom, |j| (j + k) % 2 == 0);
        if side(k) {
            node(k % 2 == 0, rest, tooth)
        } else {
            node(k % 2 == 0, tooth, rest)
        }
    })
}

fn shapes() -> Vec<(String, Shape)> {
    type Side = fn(usize) -> bool;
    let sides: [(&str, Side); 3] = [
        ("left", |_| true),
        ("right", |_| false),
        ("zigzag", |k| k % 2 == 0),
    ];
    let mut out = Vec::new();
    for (name, side) in sides {
        for links in (0usize..=3).chain(29..=36).chain([64, 70]) {
            out.push((
                format!("{name} chain of {links}"),
                sunk(links, Shape::Atom, side),
            ));
            out.push((
                format!("a full tree of depth 5 under a {name} chain of {links}"),
                sunk(links, full(5), side),
            ));
            for (d1, d2) in [(1usize, 40usize), (40, 1), (34, 40), (3, 3)] {
                let fork = node(
                    true,
                    sunk(d1, Shape::Atom, side),
                    sunk(d2, Shape::Atom, |k| !side(k)),
                );
                out.push((
                    format!("a fork {d1}/{d2} under a {name} chain of {links}"),
                    sunk(links, fork, side),
                ));
            }
        }
        out.push((format!("{name} comb"), comb(40, 40, side)));
    }
    out
}

fn mix(and: bool, a: u64, b: u64) -> u64 {
    a.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(7)
        ^ b.wrapping_mul(0xc2b2_ae3d_27d4_eb4f).rotate_left(29)
        ^ u64::from(and)
}

fn addr(f: &CofF) -> usize {
    std::ptr::from_ref(f).addr()
}

// CofF::fold: enter / atom / join, each node once, in a recursion's order

/// The atoms are i1 = 0, i2 = 0, ... from left to right.
fn formula(s: &Shape, next: &mut u32) -> CofF {
    match s {
        Shape::Atom => {
            *next += 1;
            CofF::Eq(I::var(*next), I::ZERO)
        }
        Shape::Node(and, a, b) => {
            let a = Rc::new(formula(a, next));
            let b = Rc::new(formula(b, next));
            if *and {
                CofF::And(a, b)
            } else {
                CofF::Or(a, b)
            }
        }
    }
}

fn atom_id(f: &CofF) -> u64 {
    match f {
        CofF::Eq(i, _) => u64::from(i.as_var().expect("a variable")),
        other => panic!("not one of these atoms: {other:?}"),
    }
}

#[test]
fn fold_makes_a_recursions_calls_at_the_hand_over() {
    fn calls(f: &CofF, log: &mut Vec<(u8, u64)>) -> u64 {
        log.push((0, addr(f) as u64));
        match f {
            CofF::And(a, b) | CofF::Or(a, b) => {
                let x = calls(a, log);
                let y = calls(b, log);
                let h = mix(matches!(f, CofF::And(..)), x, y);
                log.push((2, h));
                h
            }
            atom => {
                let id = atom_id(atom);
                log.push((1, id));
                id
            }
        }
    }
    for (name, shape) in shapes() {
        let f = formula(&shape, &mut 0);
        let log: RefCell<Vec<(u8, u64)>> = RefCell::new(Vec::new());
        let whole = f.fold(
            |x| log.borrow_mut().push((0, addr(x) as u64)),
            |x| {
                let id = atom_id(x);
                log.borrow_mut().push((1, id));
                id
            },
            |and, a, b| {
                let h = mix(and, a, b);
                log.borrow_mut().push((2, h));
                h
            },
        );
        let mut expected = Vec::new();
        let want = calls(&f, &mut expected);
        assert_eq!(whole, want, "{name}: the result");
        let made = log.into_inner();
