




                "`{name}` took {kernel} kernel steps (bound 500,000): the step of its recursion is probably run wherever two memos are compared"
                .unwrap_or_else(|| panic!("no declaration {name}"));
                kernel <= 500_000,
            );
            .canonicalize()
            .expect("the fixture beside crates/");
            .join("../../fixtures/surface/accept/clauses/AMatchComesToItsClauseInOneLayer.antt")
            // (with the step written in place: 3 to 9 million)
            assert!(
            assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
            eprintln!("`{name}`: {kernel} kernel steps");
            let _ = writeln!(t, "{}", line(k));
            let d = (checked.decls.iter().find(|d| d.name == name))
            let kernel = d.steps.kernel;
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata T : Type 0 where\n  l : T\n  neg : T → T\n",
        // (a fixture's path, for its project; the text is made here)
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        for k in 0..WIDTH {
        for name in ["two-down", "beneath", "one"] {
        format!("  one (n{k} a b) = n{k} (one a) (other b)")
        format!("  other (n{k} a b) = n{k} (other a) (one b)")
        format!("beneath (suc k) (n{k} a b) = n{k} (beneath (suc k) a) (beneath (suc k) b)")
        format!("two-down (neg (n{k} a b)) = neg (two-down (n{k} a b))")
        format!("two-down (n{k} a b) = n{k} (two-down a) (two-down b)")
        let checked = antt_elab::session::check_path(&path, &text(), opts);
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        }
        }
    );
    antt_terms::with_large_stack(|stack| {
    each(&mut t, &|k| format!("  n{k} : T → T → T"));
    each(&mut t, &|k| {
    each(&mut t, &|k| {
    each(&mut t, &|k| {
    each(&mut t, &|k| {
    each(&mut t, &|k| {
    let each = |t: &mut String, line: &dyn Fn(usize) -> String| {
    let mut t = String::from(
    t
    t.push_str("  other : T → T\n  other l = l\n  other (neg a) = one a\n");
    t.push_str("\nbeneath : ℕ → T → T\nbeneath zero t = l\nbeneath (suc k) l = l\nbeneath (suc k) (neg a) = beneath (suc k) a\n");
    t.push_str("\nmutual\n  one : T → T\n  one l = l\n  one (neg a) = neg (other a)\n");
    t.push_str("\ntwo-down : T → T\ntwo-down l = l\ntwo-down (neg l) = l\ntwo-down (neg (neg a)) = two-down a\n");
    });
    });
    });
    });
    });
    });
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! clause by `refl`, as a user does and as antt does for every clause, conversion compares two memos of the recursion. The compiler of matches admits the recursion's step once and binds its
//! Cost guard: functions over a type of many constructors that recurse through `Y.rec_below`: two constructors down, beneath a split of an earlier argument, and in a `mutual` block. To prove a
//! eliminator by a `let` (matches §9.8a), so the steps are compared as calls. Written in place, the step is run in each case of the memo, and the cost grows with a power of the type's width.
const WIDTH: usize = 24;
fn text() -> String {
fn the_clauses_of_a_recursion_over_a_wide_type_are_cheap_to_prove() {
use std::fmt::Write as _;
use std::path::Path;
}
}
