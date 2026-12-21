// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The maker of `built-in/`, and what holds `src/built_in.rs` to the elaborator.

use super::*;
use antt_elab::session::kernel::judged;
use antt_terms::globals::DataName;
use antt_text::names::text_name;
use antt_text::session::{print_items, with_what_they_mention};

const HEAD: &str = "-- Made by tests/with_elab/made.rs from the elaborator's terms. Do not edit.\n\n\
    -- First, what native code is bound to, and what that mentions. That native code computes as these items do is trusted.\n\n";
const REST: &str = "-- The rest. Native code is bound to none of it.\n\n";

/// A check of a project that names each module of each extension.
fn elaborated(folder: &str, stack: StackBudget) -> LibraryChecked {
    let modules = (antt_native::ALL.iter())
        .flat_map(|it| it.module().into_iter().chain(it.children().iter().copied()))
        // (a module's core text is no module)
        .filter(|it| !it.name.ends_with(".core"));
    let lines =
        (modules.clone().enumerate()).map(|(k, it)| format!("pub use {} as m{k}\n", it.name));
    let dir = Scratch::new(folder);
    dir.put("antt-project.json", "{\"name\": \"b\"}");
    dir.put("src/Lib.antt", String::from_iter(lines));
    let checked = check(&dir.0, None, stack);
    assert!(antt_elab::session::Verdict::of_file(&[], None, &checked.modules).builds());
    for module in modules.map(|it| it.name).chain(["Prim.Axiom"]) {
        let (g, under) = (&checked.globals, format!("{module}."));
        let mut names = g.item_refs().filter_map(|it| item_name(g, it));
        assert!(
            names.any(|it| it.starts_with(&under)),
            "{module} has no item"
        );
    }
    checked
}

/// `line`, broken at spaces to fit 120 columns where it can. What a bracket holds stays on one line if it fits, and is indented by its depth if not.
fn laid_out(line: &str) -> String {
    let first = line.len() - line.trim_start().len();
    // (each word, with the depth of brackets before it and after it; `\nat 5` and `λ x y.` are one word each)
    let (mut words, mut from, mut depth, mut quoted) = (Vec::new(), first, (0, 0), false);
    let is_whole = |it: &str| match it.trim_start_matches('(').chars().next() {
        Some('\\') => it.contains(' '),
        Some('λ') => it.ends_with('.'),
        _ => true,
    };
    for (at, c) in line.char_indices().skip(first).chain([(line.len(), ' ')]) {
        match c {
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth.1 += 1,
            ')' | ']' | '}' if !quoted => depth.1 -= 1,
            ' ' if !quoted && is_whole(&line[from..at]) => {
                words.push((&line[from..at], depth));
                (from, depth.0) = (at + 1, depth.1);
            }
            _ => {}
        }
    }
    let width = |it: &[(&str, _)]| it.iter().map(|it| it.0.chars().count() + 1).sum::<usize>();
    let (mut out, mut column, mut at) = (" ".repeat(first), first, 0);
    while at < words.len() {
        let depth = words[at].1.0;
        let closed = words[at..].iter().position(|it| it.1.1 <= depth);
        let group = &words[at..=at + closed.expect("brackets are closed")];
        let after_in = at > 0 && words[at - 1].0 == "in" && width(&words) > 120;
        if at > 0 && (after_in || column + width(group) > 120) {
            column = first + 2 + 2 * depth;
            out += &format!("\n{}", " ".repeat(column));
        } else if at > 0 {
            out.push(' ');
        }
        let fits = column + width(group) <= 120;
        let taken = &group[..if fits { group.len() } else { 1 }];
        out += &Vec::from_iter(taken.iter().map(|it| it.0)).join(" ");
        (column, at) = (column + width(taken), at + taken.len());
    }
    out + "\n"
}

/// The text of each file of `built-in/`.
fn texts(g: &Globals, stack: StackBudget) -> Vec<(&'static str, String)> {
    let is_the_kernels = |it: &ItemRef| matches!(*it, ItemRef::Def(d) if g.is_prelude(d));
    let all = Vec::from_iter(g.item_refs().filter(|it| !is_the_kernels(it)));
    let all = with_what_they_mention(g, &all, &|_| true, &|_| None);
    let mut bound = Vec::new();
    for scalar in antt_native::ALL.iter().filter_map(|it| it.scalar()) {
        let Some(DataName::Sort(sort)) = g.lookup_data(scalar.sort()) else {
            panic!("no data type {}", scalar.sort());
        };
        bound.push(ItemRef::Data(sort.data));
        bound.extend((scalar.ops().iter()).map(|it| ItemRef::Def(g.lookup(it).expect("held"))));
    }
    let bound = with_what_they_mention(g, &bound, &|_| true, &|_| None);
    let modules = (antt_native::ALL.iter()).filter_map(|it| Some((it.name(), it.module()?.name)));
    let files = Vec::from_iter([("prim", "Prim")].into_iter().chain(modules));
    let is_under = |it: &ItemRef, module: &str| {
        let name = item_name(g, *it).expect("held");
        (name.strip_prefix(module)).is_some_and(|it| it.starts_with('.'))
    };
    let file_of = |it: &ItemRef| files.iter().rposition(|file| is_under(it, file.1));
    // (antt-native's core text of the item's module)
    let shipped = |it: &ItemRef| {
        let mut children = antt_native::ALL.iter().flat_map(|it| it.children());
        children.find(|c| (c.name.strip_suffix(".core")).is_some_and(|of| is_under(it, of)))
    };
    let text = |k| {
