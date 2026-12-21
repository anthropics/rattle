// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls that close a circle. Each is the function that it names, after a look at the stack; the translation to Lean ties them.
use crate::prelude::*;
use crate::scope::Scope;

macro_rules! knot {
    ($($name:ident = $md:ident::$f:ident($($a:ident: $t:ty),*) $(-> $r:ty)?;)*) => {$(
        #[inline]
        pub fn $name(m: &mut M, $($a: $t),*) $(-> $r)? {
            crate::advice::stack(&m.adv);
            crate::$md::$f(m, $($a),*)
        }
    )*};
}

knot! {
    env_value = env::value(e: &Env, t: T) -> T;

    subst = open_text::subst(lv: T, t: T, s: T) -> T;
    avoids = shape::avoids(id: T, t: T);
    read_boundary = shape::read_boundary(d: T, lv: T, c: usize, under: usize, t: T, length: usize, tubes: bool) -> T;
    read = derive::read(o: crate::derive::Own, w: crate::derive::Reading, b: T) -> (T, T);

    holds = cof::holds(cx: T, phi: T) -> bool;
    clauses = cof::clauses(cx: T, phi: T) -> T;

    kan_ground = kan::ground(g: &G, cx: T, v: T) -> T;
    kan_stays = kan::stays(g: &G, cx: T, ty: T, t: T) -> bool;
    abstracted = line::abstracted(z: u64, k: usize, v: T) -> T;

