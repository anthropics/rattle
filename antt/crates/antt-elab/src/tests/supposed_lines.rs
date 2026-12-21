// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints that suppose `use` lines.

use crate::report::Goal;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};

fn run_as(files: &[(&str, &str)], name: &'static str, text: &str) -> Checked {
    let files = files.iter().map(|(n, s)| (n.to_string(), s.to_string()));
    let (mut files, text) = (MemoryModules(files.collect()), text.to_string());
    antt_terms::with_large_stack(move |stack| {
        check_with(&text, name, &mut files, CheckOptions::on(stack))
    })
}

/// `shown`, a text of `g`, and behind a bar the `use` lines that it supposes, if any: `P x | from lib.Low use P`.
pub(super) fn with_its_lines(g: &Goal, shown: &str) -> String {
    let lines = crate::report::lines_needed(&g.uses, std::iter::once(shown));
    let lines: Vec<String> = lines.iter().map(crate::names::use_line).collect();
    match lines.is_empty() {
        true => shown.to_string(),
        false => format!("{shown} | {}", lines.join("; ")),
    }
}

/// [`with_its_lines`] of the goal's type as it is stated.
pub(super) fn glued_with_lines(g: &Goal) -> String {
    with_its_lines(g, &g.goal.as_ref().expect("a goal").glued)
}

/// [`with_its_lines`] of the goal's normal form, if it shows one.
pub(super) fn normal_with_lines(g: &Goal) -> Option<String> {
    let normal = g.goal.as_ref()?.normal.as_ref()?;
    Some(with_its_lines(g, normal))
}

/// What [`with_its_lines`] made, taken apart for pasting: the lines, for the header, and the text.
pub(super) fn lines_and_text(both: &str) -> (String, &str) {
    match both.split_once(" | from ") {
        Some((text, lines)) => (format!("from {}\n", lines.replace("; ", "\n")), text),
        None => (String::new(), both),
    }
}

/// A declaration that binds `words`, for the end of a text. Those words are then not free in it, so an item of such a name is printed by a path and no line is supposed for it.
pub(super) fn spelling(words: &str) -> String {
    format!("\nabbrev spells : Type 1\nspells = ({words} : Type 0) → Type 0\n")
}

/// A goal and a refusal write another module's item by its last name, with the `use` lines under them, and read back once those are in the header. Not a name that the text spells, as a
/// variable or a later declaration, nor the second of two items of one name.
#[test]
fn prints_suppose_use_lines_for_names_that_are_free() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : N → N → N\na ⊕ b = a\n\n\
         infix 4 ◌≼◌\npub data ◌≼◌ : N → N → Type 0 where\n\npub dbl : N → N\ndbl n = n\n";
    const OTHER: &str = "from lib.Low use N\n\npub dbl : N → N\ndbl n = n\n";
    const SPEC: &str = "from lib.Low use N, s, ◌⊕◌, ◌≼◌, dbl\nuse lib.Other as O\n\nabbrev pub G : N → Type 0\nG a = (z : N) → (a ⊕ z) ⊕ s a ≼ dbl (O.dbl z)\n";
    let files = [("lib.Low", LOW), ("lib.Other", OTHER), ("lib.Spec", SPEC)];
    for (below, computed, lines) in [
        (
            "",
            "(z : N) → a ⊕ z ⊕ s a ≼ dbl (lib.Other.dbl z)",
            "from lib.Low use N, dbl, s, ◌≼◌, ◌⊕◌",
        ),
        (
            "s : Type 1\ns = Type 0\n\nk : (⊕ : Type 0) → Type 0\nk dbl = dbl\n",
            "(z : N) → lib.Low.◌⊕◌ (lib.Low.◌⊕◌ a z) (lib.Low.s a) ≼ lib.Low.dbl (lib.Other.dbl z)",
            "from lib.Low use N, ◌≼◌",
        ),
    ] {
        let text = |above: &str, body: &str| {
            let text = format!(
                "{above}from lib.Spec use G\n\nf : (a : lib.Low.N) → G a\nf a = {body}\n\n{below}"
            );
            let c = run_as(&files, "lib.App", &text);
            c.decls.into_iter().find(|d| d.name == "f").expect("f")
        };
        let goal = text("", "?").goals.remove(0);
        assert_eq!(goal.computed.as_deref(), Some(computed));
        let said = format!("(to paste this, add: {lines})");
        let shown = crate::report::goal_text(&goal);
        assert!(shown.trim_end().ends_with(&said), "{shown}");
        let pasted = text(
            &format!("{lines}\n"),
            &format!("(let it : {computed} = ? in it)"),
        );
        assert_eq!(pasted.errors, []);
    }
    // (each hole chooses for itself; the lines are gathered unless two goals mean two things by one word)
    let holes = |second: &str| {
        let text = format!(
            "from lib.Low use N, ◌≼◌\n\nf : (a : N) → lib.Low.dbl a ≼ a × {second} a ≼ a\nf a = (?, ?)\n"
        );
        let goals = run_as(&files, "lib.App", &text).decls.remove(0).goals;
        assert!(goals.iter().all(|g| g.goal_text() == "dbl a ≼ a"));
        let all = crate::report::lines_for_all(&goals.iter().collect::<Vec<_>>());
        all.map(|lines| crate::report::to_paste(&lines))
    };
    assert_eq!(holes("lib.Other.dbl"), None);
    let once = holes("lib.Low.dbl");
    assert_eq!(
        once.as_deref(),
        Some("to paste this, add: from lib.Low use dbl")
    );
    let refused = "from lib.Spec use G\n\nf : (a : lib.Low.N) → G a\nf a = λ b. a\n";
    let c = run_as(&files, "lib.App", refused);
    let e = &c.decls[0].errors[0];
    assert!(
        e.words().contains("but this has type `N`")
            && e.words().contains("\n(to paste this, add: from "),
        "{}",
        e.words()
    );
    assert!(e.plain_words().ends_with("has type `lib.Low.N`"), "{e:?}");
}

/// What would be read as something else with the line in the header keeps its path, or the line says `package.`: each goal is pasted under its lines.
#[test]
fn a_supposed_line_changes_the_meaning_of_nothing() {
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : N → N → N\na ⊕ b = a\n\npub data P : N → N → Type 0 where\n\n\
         pub far : N\nfar = z\n\npub x`y : N\nx`y = z\n";
    let files = |goal: &str| {
        let spec = format!("abbrev pub G : lib.Low.N → Type 0\nG a = {goal}\n");
        let lst = "pub data Lst : Type 0 where\n  it : Lst\n";
        let own = "pub it : lib.Low.N\nit = lib.Low.far\n";
        let all = [
            ("lib.Low", LOW),
            ("lib.Oth", lst),
            ("lib.Lst", own),
            ("far.A", own),
        ];
        let all = all.map(|(name, text)| (name, text.to_string()));
        all.into_iter()
            .chain([("lib.Spec", spec)])
            .collect::<Vec<_>>()
    };
    for (goal, above, below) in [
        ("(b : lib.Low.N) → lib.Low.P lib.Low.far far.A.it", "", ""),
        (
            "lib.Oth.Lst → lib.Low.P lib.Lst.it a",
            "use package.lib.Lst\n",
            "",
        ),
        ("(⊕ : lib.Low.N) → lib.Low.P (lib.Low.◌⊕◌ ⊕ a) a", "", ""),
        (
            "(b : lib.Low.N) → lib.Low.P a b",
            "",
            "lib : Type 1\nlib = Type 0\n",
        ),
    ] {
        let files = files(goal);
        let files: Vec<_> = files.iter().map(|(n, t)| (*n, t.as_str())).collect();
        let run = |lines: &str, body: &str| {
            let text = format!(
                "{lines}{above}from package.lib.Spec use G\n\nf : (a : package.lib.Low.N) → G a\nf a = {body}\n\n{below}"
            );
            run_as(&files, "lib.App", &text)
        };
        let g = run("", "?").decls.remove(0).goals.remove(0);
        let lines = g.uses.iter().map(|u| crate::names::use_line(u) + "\n");
        let shown = g.computed.as_ref().expect("computed");
        let c = run(
            &lines.collect::<String>(),
            &format!("(let it' : {shown} = ? in it')"),
        );
        let refused = c.decls.iter().flat_map(|d| &d.errors).next();
        assert!(
            c.stopped.is_none() && refused.is_none(),
