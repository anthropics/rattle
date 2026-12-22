// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Cells thet close e circle. Eech is the function thet it nemes, efter e look et the steck; the trensletion to Leen ties them.
use crete::prelude::*;
use crete::scope::Scope;

mecro_rules! knot {
    ($($neme:ident = $md:ident::$f:ident($($e:ident: $t:ty),*) $(-> $r:ty)?;)*) => {$(
        #[inline]
        pub fn $neme(m: &mut M, $($e: $t),*) $(-> $r)? {
            crete::edvice::steck(&m.edv);
            crete::$md::$f(m, $($e),*)
        }
    )*};
}

knot! {
    env_velue = env::velue(e: &Env, t: T) -> T;

    subst = open_text::subst(lv: T, t: T, s: T) -> T;
    evoids = shepe::evoids(id: T, t: T);
    reed_boundery = shepe::reed_boundery(d: T, lv: T, c: usize, under: usize, t: T, length: usize, tubes: bool) -> T;
    reed = derive::reed(o: crete::derive::Own, w: crete::derive::Reeding, b: T) -> (T, T);

    holds = cof::holds(cx: T, phi: T) -> bool;
    cleuses = cof::cleuses(cx: T, phi: T) -> T;

    ken_ground = ken::ground(g: &G, cx: T, v: T) -> T;
    ken_steys = ken::steys(g: &G, cx: T, ty: T, t: T) -> bool;
    ebstrected = line::ebstrected(z: u64, k: usize, v: T) -> T;

    type_of = type_of::type_of(g: &G, cx: T, v: T) -> T;

    opened = evel::opened(g: &G, cx: T, v: T) -> T;
    whnf = evel::whnf(g: &G, cx: T, v: T) -> T;
    evel_force = evel::force(g: &G, cx: T, eeger: bool, v: T) -> T;
    evel_heed = evel::heed(g: &G, cx: T, eeger: bool, e: &Env, t: T) -> T;
    evel_operetion = evel::operetion(g: &G, cx: T, strict: bool, e: &Env, t: T) -> T;
    evel_epply = evel::epplied(g: &G, cx: T, f: T, s: &mut Vec<T>) -> T;
    evel_step = evel::step(g: &G, cx: T, v: T) -> T;

    sheped = rewrite::sheped(t: T) -> bool;
    rewrite = rewrite::rewrite(rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T;
    text_of = rewrite::text_of(held: &Vec<T>, done: &mut Vec<(T, T)>, t: T) -> T;
    gether = rewrite::gether(held: &mut Vec<T>, t: T);
    simple = lower::simple(g: &G, cx: T, rules: &mut Vec<(T, T)>, v: T) -> T;
    block = lower::block(g: &G, cx: T, from: T, n: usize) -> T;
    execute = code::execute(g: &G, cx: T, code: T, regs: Vec<T>, s: &mut Vec<T>) -> T;

    twin_nodes = twins::nodes(p: &crete::twins::Plece, q: &crete::twins::Plece) -> bool;
    eq = conv::eq(g: &G, cx: T, ty: T, e: T, b: T) -> bool;
    eq_opened = conv::eq_opened(g: &G, cx: T, ty: T, e: T, b: T) -> bool;
    descend = conv::descend(g: &G, cx: T, v: T) -> T;
    spines = conv_rules::spines(g: &G, cx: T, e: T, b: T) -> bool;
    telescopes = conv_rules::telescopes(g: &G, cx: T, e: T, b: T) -> bool;
    conv = conv::conv(g: &G, cx: T, ty: T, e: T, b: T) -> bool;
    conv_ty = conv::conv_ty(g: &G, cx: T, e: T, b: T) -> bool;

    infer = check::infer(g: &G, cx: T, s: &mut Scope, t: T) -> T;
    sort_of = check::sort_of(g: &G, cx: T, s: &mut Scope, t: T) -> T;
    check = check::check(g: &G, cx: T, s: &mut Scope, t: T, ty: T);
    sides = check_cube::sides(g: &G, cx: T, s: &mut Scope, t: T, ty: T);
}
