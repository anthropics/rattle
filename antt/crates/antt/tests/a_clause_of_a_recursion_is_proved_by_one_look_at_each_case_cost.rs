// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: functions over a type of many constructors that recurse through `Y.rec_below`: two constructors down, beneath a split of an earlier argument, and in a `mutual` block. To prove a
//! clause by `refl`, as a user does and as antt does for every clause, conversion compares two memos of the recursion. The compiler of matches admits the recursion's step once and binds its
//! eliminator by a `let` (matches §9.8a), so the steps are compared as calls. Written in place, the step is run in each case of the memo, and the cost grows with a power of the type's width.

use std::fmt::Write as _;
use std::path::Path;

const WIDTH: usize = 24;

fn text() -> String {
    let mut t = String::from(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata T : Type 0 where\n  l : T\n  neg : T → T\n",
    );
    let each = |t: &mut String, line: &dyn Fn(usize) -> String| {
        for k in 0..WIDTH {
            let _ = writeln!(t, "{}", line(k));
        }
    };
    each(&mut t, &|k| format!("  n{k} : T → T → T"));
    t.push_str("\ntwo-down : T → T\ntwo-down l = l\ntwo-down (neg l) = l\ntwo-down (neg (neg a)) = two-down a\n");
    each(&mut t, &|k| {
        format!("two-down (neg (n{k} a b)) = neg (two-down (n{k} a b))")
    });
    each(&mut t, &|k| {
        format!("two-down (n{k} a b) = n{k} (two-down a) (two-down b)")
    });
    t.push_str("\nbeneath : ℕ → T → T\nbeneath zero t = l\nbeneath (suc k) l = l\nbeneath (suc k) (neg a) = beneath (suc k) a\n");
    each(&mut t, &|k| {
        format!("beneath (suc k) (n{k} a b) = n{k} (beneath (suc k) a) (beneath (suc k) b)")
    });
    t.push_str("\nmutual\n  one : T → T\n  one l = l\n  one (neg a) = neg (other a)\n");
    each(&mut t, &|k| {
