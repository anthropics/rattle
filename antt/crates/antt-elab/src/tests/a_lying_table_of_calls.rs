
















                    !is_false,
                    "lie {k}: {}",
                    c.con += 9;
                    d.name
                    d.status == Status::Admitted,
                );
                assert_eq!(
                if let ArgumentFrom::Con(c, _) = from {
                let is_false = d.name.starts_with('f') || d.name == "hole";
                }
            ..it
            assert!(checked.stopped.is_none(), "lie {k}: {:?}", checked.stopped);
            EliminatorOf { function, ..it }
            for d in &checked.decls {
            for from in &mut it.args {
            function: DefId(u32::MAX / 2),
            it
            it
            it
            it
            it
            it
            it.after += 1;
            it.args.insert(0, ArgumentFrom::After(7));
            it.args.push(ArgumentFrom::After(it.after));
            it.args.reverse();
            it.args.truncate(1);
            it.args[0] = ArgumentFrom::Env(u32::MAX);
            let checked = check_file(TEXT, stack);
            let function = DefId(items.defs().iter().position(yes).expect("declared") as u32);
            let yes = |d: Option<&Def>| d.is_some_and(|d| d.name.ends_with(".Yes"));
            LIE.set(lie);
            }
            }
        antt_terms::with_large_stack(move |stack| {
        |_, it| EliminatorOf {
        |_, it| it,
        |_, mut it| {
        |_, mut it| {
        |_, mut it| {
        |_, mut it| {
        |_, mut it| {
        |_, mut it| {
        |items, it| {
        });
        },
        },
        },
        },
        },
        },
        },
        },
    ];
    for (k, lie) in lies.into_iter().enumerate() {
    let lies: [fn(Items<'_>, EliminatorOf) -> EliminatorOf; 9] = [
    }
  fork : Act → Act → Act
  goto : ℕ → Act
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (An ill-typed call can stop the evaluator, which ends that declaration as an internal error, and no other.)
//! What a session carries for its read-back serves what is shown alone. So a table that lies gets nothing false admitted.
/// Each `f…` is false, and `f1` to `f3` would pass if `No`'s call could be taken for `Yes`'s.
abbrev No : (ℕ → Act) → ℕ → Act → Type 0
abbrev same : {A : Type 0} → A → A
abbrev Yes : (ℕ → Act) → ℕ → Act → Type 0
after : ℕ
after = zero
const TEXT: &str = "\
data Act : Type 0 where
data ℕ : Type 0 where
data ⊥ : Type 0 where
f1 : (f : ℕ → Act) → Yes f 3 (f 0) → No f 5 (fork (goto 0) (goto 0))
f1 f p = (same p, same p)
f2 : (f : ℕ → Act) → Yes f 3 (f 0) → No f 5 (fork (goto 0) (goto 0))
f2 f p = let q : Yes f 3 (f 0) = p in (assumption, assumption)
f3 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → Yes f 3 (f 0)
f3 f p = let q = p.0 in q
f4 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → ⊥
f4 f p = same p.0
f5 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → ℕ
f5 f p = p.now
f6 : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0)) → ℕ
f6 f (p, q, r) = zero
fn a_table_that_lies_gets_nothing_false_admitted() {
hole : (f : ℕ → Act) → No f 5 (fork (goto 0) (goto 0))
hole f = (?, ?)
No f (suc k) (fork x y) = No f k x × No f k y
No f (suc k) (goto n) = No f k (f n)
No f zero x = ⊥
same u = u
use antt_terms::globals::Def;
use antt_terms::published::Items;
use antt_terms::syntax::DefId;
use antt_text::readback::{ArgumentFrom, EliminatorOf};
use crate::elab::shown_calls::LIE;
use crate::session::{Status, check_file};
Yes f (suc k) (fork x y) = Yes f k x × Yes f k y
Yes f (suc k) (goto n) = Yes f k (f n)
Yes f zero x = ℕ
}
