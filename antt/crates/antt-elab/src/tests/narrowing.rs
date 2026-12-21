// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A solved metavariable's solution is recorded over its support (spec §5.9).
//!
//! A metavariable is applied to the whole context that it was made in. Where its solution drops an argument, and the call comes to stand
//! in another solution that is applied, the dead argument is a term, which can hold such calls itself. In a nest of calls each with
//! an inferred argument they doubled with each level.

use crate::session::{Checked, DeclReport, Status, check_file};

fn checked(src: String) -> Checked {
    super::with_large_stack(move |_| check_file(&src, antt_terms::StackBudget::UNLIMITED))
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no declaration {name}"))
}

/// The elaboration steps of `name`, which is admitted.
fn elaboration(c: &Checked, name: &str) -> u64 {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
    d.steps.elaboration
}

/// The shape of a contract's reading in a program logic: each `ask` leaves `f` and
/// `Post` to be inferred, and states its type by `Post (f a) a`. `t` is a nest of `links` of them.
fn asks(links: usize) -> String {
    let each = |f: &dyn Fn(usize) -> String| (0..links).map(f).collect::<Vec<_>>().join(" ");
    let mut body = format!("done (Q {})", each(&|i| format!("x{i}")));
    for i in (0..links).rev() {
        body = format!("ask h{i} (λ x{i}. {body})");
    }
    format!(
        "\
data N : Type 0 where
  z : N

mod _ (I Res A : Type 0) (Ans : (I → A) → Type 0) {fs} (Q : {args} → Res → Type 0) where
  data Says (Post : I → Res → Type 0) : Type 1 where
    mk : Says Post

  ask : {{f : I → A}} {{Post : A → I → Res → Type 0}} → Ans f → ((x : A) → Says (Post x)) → Says (λ a. Post (f a) a)
  ask h k = mk

  done : (P : Res → Type 0) → Says (λ a r. P r)
  done P = mk

  test : {{Post : I → Res → Type 0}} → Says Post → N
  test w = z

  t : N
  t = test ({body})
",
        fs = each(&|i| format!("(f{i} : I → A) (h{i} : Ans f{i})")),
        args = vec!["A"; links].join(" → "),
    )
}
