// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal whose type holds a nest of calls whose implicit arguments hold one another.
//!
//! In `step {n} {t} w` each of `n`, `t` and `w` holds the level below. So a nest of N steps is a small graph (508 nodes at ten) and a tree of
//! some 3ᴺ nodes. Its text leaves `n` and `t` out, since the type of `w` tells them, and has seven bytes a level. What a goal costs to show goes by the graph and by the
//! text: the tree is never written.

use crate::report::Goal;
use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tag : ℕ → Type 0 where
  tag : (n : ℕ) → Tag n

data One : Type 0 where
  one : One

data Way : (n : ℕ) → Tag n → Type 0 where
  base : Way zero (tag zero)
  more : (n : ℕ) (t : Tag n) → Way n t → (k : ℕ) (u : Tag k) → Way k u

done : {n : ℕ} {t : Tag n} → Way n t → One
done _ = one

mod _ {n : ℕ} {t : Tag n} (w : Way n t) where
  up : ℕ
  up = suc n

  upt : Tag up
  upt = tag up

  step : Way up upt
  step = more n t w up upt

data Q : One → Type 0 where
  q : (o : One) → Q o

same : {o : One} → Q o → Q o → One
same _ _ = one

";

/// `done (step (… (step inner)))`, with `deep` steps.
fn nest(deep: usize, inner: &str) -> String {
    let steps = (0..deep).fold(inner.to_string(), |w, _| format!("(step {w})"));
    format!("done {steps}")
}

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
        )
    })
}

fn a(c: &Checked) -> &DeclReport {
    (c.decls.iter().find(|d| d.name == "a")).unwrap_or_else(|| panic!("no a: {:?}", c.stopped))
}

/// The one goal of `a`, which is whole.
fn goal(c: &Checked) -> (&Goal, &str) {
    let [goal] = &a(c).goals[..] else {
        panic!("one goal: {:#?}", a(c).goals)
    };
    let shown = goal.goal.as_ref().expect("a type");
    assert!(!shown.cut, "cut at {} bytes", shown.glued.len());
    (goal, &shown.glued)
}

/// `text`, in which `?` stands once, with `print` read at the hole as the hole's type: whether antt takes it.
fn reads_back(text: &str, print: &str) -> bool {
    let pasted = text.replacen('?', &format!("{{! let hh : {print} = ?rest in hh !}}"), 1);
    let c = check(&pasted);
    let probes: Vec<bool> = (a(&c).goals.iter())
        .filter_map(|g| Some(g.probe.as_ref()?.fits))
        .collect();
    probes == [true]
}

/// The texts: the nest is solved before the hole is met; after it, so that the record is filled in when the task ends; it is written in a `let`'s annotation; and it stands
/// over variables of the context, so that each solution is put in at arguments that it mentions. With each, what stands innermost in the print: a constructor of an
/// indexed family does not tell its indices, a variable with a line in the record does.
fn texts(deep: usize) -> [(String, &'static str); 4] {
    let (closed, open) = (nest(deep, "base"), nest(deep, "b"));
    let over = "a : (k : ℕ) (u : Tag k) → Way k u → One\na k u b";
    [
        (
            format!("a : ℕ → One\na w = same (q ({closed})) ?\n"),
            "base",
        ),
        (
            format!("a : ℕ → One\na w = same ? (q ({closed}))\n"),
            "base",
        ),
        (
            format!("a : ℕ → One\na w = let v : Q ({closed}) = ? in one\n"),
            "base",
        ),
        (format!("{over} = same ? (q ({open}))\n"), "b"),
    ]
}

/// At 24 steps the tree has 3²⁴ nodes, so every implicit argument but the innermost few is too large to copy (`antt_text::show::Node::Uncopied`). It stands only in what the
