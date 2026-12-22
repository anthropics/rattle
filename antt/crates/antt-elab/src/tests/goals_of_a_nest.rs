

























             a : ℕ → One\na k =\n  let w1 : ℕ = k in\n{sums}  let h : P w{deep} = ? in one\n"
             data P (n : ℕ) : Type 0 where\n  mkP : P n\n\n\
            !shown.cut && shown.glued.ends_with(&ends),
            "a : ℕ → One\na w = same ? (q ({}))\n",
            "base",
            "base",
            "base",
            "infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
            "lib.App",
            "{at_12} steps at 12, {at_24} at 24:\n{deep}"
            "{}",
            &mut MemoryModules(Default::default()),
            &src,
            ..CheckOptions::on(stack)
            .collect();
            .map(|k| format!("  let w{} : ℕ = w{k} + w{k} in\n", k + 1))
            allow_holes: true,
            assert!(reads_back(&text, shown), "{text}");
            assert_eq!(shown, format!("Q ({})", nest(deep, innermost)), "{text}");
            at_24 < 4 * at_12 && at_24 < 150_000,
            format!("a : ℕ → One\na w = let v : Q ({closed}) = ? in one\n"),
            format!("a : ℕ → One\na w = same (q ({closed})) ?\n"),
            format!("a : ℕ → One\na w = same ? (q ({closed}))\n"),
            let (_, shown) = goal(&c);
            let c = check(&text);
            nest(deep, "?in")
            options,
            shown.glued
         let w : ℕ = zero in\n  let h : Q t = ? in one\n",
        "c2 : ℕ → One → One\nc2 _ o = o\n\na : ℕ → One\na w =\n  let t : One = c2 w ({}) in\n  \
        (
        (
        (
        (&*format!("q ({written})"), false)
        (&*value.glued, value.cut),
        (format!("{over} = same ? (q ({open}))\n"), "b"),
        )
        ));
        ),
        ),
        ),
        );
        );
        );
        .collect();
        .collect();
        .filter_map(|g| Some(g.probe.as_ref()?.fits))
        .map(|k| format!("  let v{k} = q ({}) in\n", nest(10, "base")))
        assert!(
        assert!(
        assert!(steps < crate::elab::SHOWN_STEPS + 10_000, "{steps}");
        assert_eq!(goal(&c).1, format!("P w{deep}"));
        check_with(
        for (text, innermost) in texts(deep) {
        let (at_12, at_24) = (steps(&shallow), steps(&deep));
        let c = check(&format!(
        let c = check(&text);
        let ends = format!("Q ({})", nest(deep, "b''"));
        let options = CheckOptions {
        let shown = a(&c).goals[0].goal.as_ref().expect("a type");
        let steps = a(&c).steps.elaboration;
        let steps = |text: &str| a(&check(text)).steps.elaboration;
        let sums: String = (1..deep)
        let text = format!(
        nest(10, "base")
        panic!("one goal: {:#?}", a(c).goals)
        v.ty.as_ref().expect("a type"),
        v.value.as_ref().expect("a value"),
        }
        };
    (c.decls.iter().find(|d| d.name == "a")).unwrap_or_else(|| panic!("no a: {:?}", c.stopped))
    (goal, &shown.glued)
    );
    );
    );
    // (two tries that stop at `SHOWN_STEPS` are in it: at the tree, and at the tree with the `let`s above `v` named, of which there are none)
    [
    ]
    antt_terms::with_large_stack(move |stack| {
    assert!(!shown.cut, "cut at {} bytes", shown.glued.len());
    assert!(reads_back(&text, shown));
    assert!(steps < 2 * crate::elab::SHOWN_STEPS + 60_000, "{steps}");
    assert!(steps < 40 * crate::elab::SHOWN_STEPS, "{steps}");
    assert_eq!(
    assert_eq!((&*ty.glued, ty.cut), (&*format!("Q ({written})"), false));
    assert_eq!(goal(&c).1, "One");
    assert_eq!(shown, "One");
    assert_eq!(shown, "Q t");
    for ((shallow, _), (deep, _)) in texts(12).into_iter().zip(texts(24)) {
    for deep in [16, 24] {
    for deep in [6, 12, 24] {
    for deep in [6, 24] {
    format!("done {steps}")
    let (_, shown) = goal(&c);
    let (closed, open) = (nest(deep, "base"), nest(deep, "b"));
    let (goal, shown) = goal(&c);
    let (ty, value) = (
    let [goal] = &a(c).goals[..] else {
    let c = check(&format!("a : ℕ → One\na w =\n{lets}  ?\n"));
    let c = check(&pasted);
    let c = check(&text);
    let c = check(&text);
    let lets: String = (0..40)
    let over = "a : (k : ℕ) (u : Tag k) → Way k u → One\na k u b";
    let pasted = text.replacen('?', &format!("{{! let hh : {print} = ?rest in hh !}}"), 1);
    let probes: Vec<bool> = (a(&c).goals.iter())
    let shown = goal.goal.as_ref().expect("a type");
    let src = format!("{PRE}{text}");
    let steps = (0..deep).fold(inner.to_string(), |w, _| format!("(step {w})"));
    let steps = a(&c).steps.elaboration;
    let steps = a(&c).steps.elaboration;
    let text = format!(
    let text = format!("a : ℕ → One\na w = let v = q ({}) in ?\n", nest(24, "base"));
    let v = goal.context.iter().find(|e| e.name == "v").expect("v");
    let written = nest(24, "base");
    probes == [true]
    }
    }
    }
    }
    })
    };
  base : Way zero (tag zero)
  more : (n : ℕ) (t : Tag n) → Way n t → (k : ℕ) (u : Tag k) → Way k u
  one : One
  q : (o : One) → Q o
  step : Way up upt
  step = more n t w up upt
  suc : ℕ → ℕ
  tag : (n : ℕ) → Tag n
  up : ℕ
  up = suc n
  upt : Tag up
  upt = tag up
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A goal whose type holds a nest of calls whose implicit arguments hold one another.
//! In `step {n} {t} w` each of `n`, `t` and `w` holds the level below. So a nest of N steps is a small graph (508 nodes at ten) and a tree of
//! some 3ᴺ nodes. Its text leaves `n` and `t` out, since the type of `w` tells them, and has seven bytes a level. What a goal costs to show goes by the graph and by the
//! text: the tree is never written.
/// `done (step (… (step inner)))`, with `deep` steps.
/// `text`, in which `?` stands once, with `print` read at the hole as the hole's type: whether antt takes it.
/// A written `let` that names the nest is shown by its name, as it is without the graph: the graph is tried after the `let`s. What the name stands
/// are granted less. So the showing of a goal does not cost a sketch the step limit.
/// At 24 steps the tree has 3²⁴ nodes, so every implicit argument but the innermost few is too large to copy (`antt_text::show::Node::Uncopied`). It stands only in what the
/// first, with nothing before it.
/// for mentions `w`, which a later binder hides here: written out, it would not read back.
/// Forty written `let`s that each hold a nest, and a hole. Each line's type loses a try at its tree before it comes to its graph, where without the graph the first of
/// indexed family does not tell its indices, a variable with a line in the record does.
/// it is granted, most of them to compute the sums: read AFTER the graph, which has computed them, it is written within the grant, and its text is cut. So the tree is tried
/// met after the nest is solved, the steps hold one try at writing the tree out, which stops at `SHOWN_STEPS`.
/// named. That costs one reading of the graph, beside the try at writing the tree out. At 16 levels the tree takes just more steps to write out than
/// Over a hole, the blanks that the nest holds are bound once, and the rest is left out beside their variables.
/// over variables of the context, so that each solution is put in at arguments that it mentions. With each, what stands innermost in the print: a constructor of an
/// text leaves out: the text is whole, and antt reads it back at the hole as the hole's type.
/// The nest in a hypothesis: its line shows the type and the value as one would write them, and the goal beside it is shown.
/// The one goal of `a`, which is whole.
/// The texts: the nest is solved before the hole is met; after it, so that the record is filled in when the task ends; it is written in a `let`'s annotation; and it stands
/// them ends the record. The graphs of one record have one grant among them: when it is spent the next such line says that its type is too large to write out, and the lines after it
/// Twice as deep a nest costs less than four times as much. (As a tree it is 3¹² times as large: walked so, the first text took 2.7 million steps at 12.) Where the hole is
/// Where what is large is WRITTEN, the graph does not help: its text would be cut. It is not taken, and the record is made as it is without it: here the written `let`s are
const PRE: &str = "\
data One : Type 0 where
data Q : One → Type 0 where
data Tag : ℕ → Type 0 where
data Way : (n : ℕ) → Tag n → Type 0 where
data ℕ : Type 0 where
done : {n : ℕ} {t : Tag n} → Way n t → One
done _ = one
fn a(c: &Checked) -> &DeclReport {
fn a_goal_whose_text_would_be_cut_names_the_lets() {
fn a_hypothesis_that_holds_the_nest_is_shown() {
fn a_let_that_names_the_nest_is_shown_by_its_name() {
fn a_nest_over_a_hole_is_shown_whole() {
fn check(text: &str) -> Checked {
fn goal(c: &Checked) -> (&Goal, &str) {
fn nest(deep: usize, inner: &str) -> String {
fn reads_back(text: &str, print: &str) -> bool {
fn texts(deep: usize) -> [(String, &'static str); 4] {
fn the_goal_is_the_text_that_one_would_write_and_reads_back() {
fn the_graphs_of_one_record_have_one_grant() {
fn the_steps_grow_with_the_graph_and_not_with_the_tree() {
mod _ {n : ℕ} {t : Tag n} (w : Way n t) where
same : {o : One} → Q o → Q o → One
same _ _ = one
use crate::report::Goal;
use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, check_with};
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
