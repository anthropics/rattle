










                    .all(|it| it.is_empty() || it.starts_with("-- "))
                    .lines()
                "{at} is not what the elaborator makes of its source. To write it anew: ANTT_WRITE_BUILT_IN=1 cargo test -p antt-core built_in"
                (from, depth.0) = (at + 1, depth.1);
                assert!(said.expect(&def.name).is_some(), "{}", def.name);
                assert!(said.expect(name).is_some(), "{name}");
                continue;
                let (a, def) = (ts.add(Tm::Def(d, own)), g.def(d).expect("built in"));
                let (d, ts) = (g.lookup(name).expect("built in"), g.terms());
                let (ty, b) = (def.ty, def.body.term().expect("a body"));
                let (ty, tm) = (def.ty, def.body.term().expect("a body"));
                let levels = Vec::from_iter(def.level_names.iter().map(|it| &**it));
                let own = ts.level_args(&[ts.level(Level::param(LevelParam(0), 0))]);
                let said = g.judge(&["α"], Statement::Equal { ty, a, b });
                let said = g.judge(&levels, Statement::Holds { ty, tm });
                license
                std::fs::write(at, format!("{license}{text}")).expect("it is written");
                text == below,
                words.push((&line[from..at], depth));
            ""
            "{module} has no item"
            ' ' if !quoted && is_whole(&line[from..at]) => {
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth.1 += 1,
            ')' | ']' | '}' if !quoted => depth.1 -= 1,
            );
            );
            // (the lines on the file's license stay as they are)
            [first, rest, last].map(|it| print_items(g, &it, stack).expect("printed"));
            _ => {}
            assert!(
            assert!(
            built_in::SHIPPED
            column = first + 2 + 2 * depth;
            false => laid_out(it),
            for def in (0..BUILT_IN).map(|d| g.def(DefId(d)).expect("built in")) {
            for name in antt_terms::prelude::NAMES {
            if std::env::var_os("ANTT_WRITE_BUILT_IN").is_some() {
            let (license, below) = held.split_at(held.find(HEAD).expect("it has its head"));
            let at = format!("{}/built-in/{file}.core.antt", env!("CARGO_MANIFEST_DIR"));
            let held = std::fs::read_to_string(&at).expect("it is there");
            names.any(|it| it.starts_with(&under)),
            out += &format!("\n{}", " ".repeat(column));
            out.push(' ');
            panic!("no data type {}", scalar.sort());
            return;
            true => format!("{it}\n"),
            }
            }
            }
            }
        "the format of checked files has moved: hold `head` in src/files.rs against the new one, then renew these two constants in src/built_in.rs"
        (antt_elab::artifact::FORMAT, &*keys),
        (built_in::FORMAT, built_in::LINE_KEYS),
        (column, at) = (column + width(taken), at + taken.len());
        (modules.clone().enumerate()).map(|(k, it)| format!("pub use {} as m{k}\n", it.name));
        (name.strip_prefix(module)).is_some_and(|it| it.starts_with('.'))
        );
        .filter(|it| !it.name.ends_with(".core"));
        .flat_map(|it| it.module().into_iter().chain(it.children().iter().copied()))
        // (a module's core text is no module)
        _ => true,
        assert!(
        assert_eq!(hashes(&read), hashes(&made));
        bound.extend((scalar.ops().iter()).map(|it| ItemRef::Def(g.lookup(it).expect("held"))));
        bound.push(ItemRef::Data(sort.data));
        built_in::load(&mut read, &antt_text::Pool::new(0)).expect("it is checked");
        children.find(|c| (c.name.strip_suffix(".core")).is_some_and(|of| is_under(it, of)))
        for (file, text) in texts(&made, stack) {
        for g in under_each_kernel(stack) {
        for g in under_each_kernel(stack) {
        if at > 0 && (after_in || column + width(group) > 120) {
        if std::env::var_os("ANTT_WRITE_BUILT_IN").is_some() {
        let (first, rest): (Vec<_>, Vec<_>) = items.into_iter().partition(|it| bound.contains(it));
        let (g, under) = (&checked.globals, format!("{module}."));
        let (last, items): (Vec<_>, Vec<_>) = items.partition(|it| shipped(it).is_some());
        let [first, rest, last] =
        let after_in = at > 0 && words[at - 1].0 == "in" && width(&words) > 120;
        let closed = words[at..].iter().position(|it| it.1.1 <= depth);
        let depth = words[at].1.0;
        let fits = column + width(group) <= 120;
        let group = &words[at..=at + closed.expect("brackets are closed")];
        let is_derived = |it: &ItemRef| !shipped(it).expect("it is").source.contains(&*name(it));
        let items = all.iter().copied().filter(|it| file_of(it) == Some(k));
        let last = Vec::from_iter(last.into_iter().filter(is_derived));
        let line = if last.is_empty() {
        let made = elaborated("built-in", stack).globals;
        let mut children = antt_native::ALL.iter().flat_map(|it| it.children());
        let mut names = g.item_refs().filter_map(|it| item_name(g, it));
        let mut read = judged(Globals::on(stack).with_natives(made.natives()));
        let name = item_name(g, *it).expect("held");
        let name = |it: &ItemRef| text_name(item_name(g, *it).expect("held"));
        let Some(DataName::Sort(sort)) = g.lookup_data(scalar.sort()) else {
        let taken = &group[..if fits { group.len() } else { 1 }];
        let text = format!("{HEAD}{first}{REST}{rest}{line}\n{last}");
        let text = text.trim_end();
        match c {
        out += &Vec::from_iter(taken.iter().map(|it| it.0)).join(" ");
        Some('\\') => it.contains(' '),
        Some('λ') => it.ends_with('.'),
        String::from_iter(text.lines().map(|it| match it.starts_with("--") {
        }
        }
        }
        }
        }
        }
        } else if at > 0 {
        } else {
        }))
        };
        };
    );
    -- First, what native code is bound to, and what that mentions. That native code computes as these items do is trusted.\n\n";
    // (antt-native's core text of the item's module)
    // (each word, with the depth of brackets before it and after it; `\nat 5` and `λ x y.` are one word each)
    [judged(fresh()), fresh().before(grant, proved)]
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(antt_elab::session::Verdict::of_file(&[], None, &checked.modules).builds());
    assert_eq!(
    checked
    dir.put("antt-project.json", "{\"name\": \"b\"}");
    dir.put("src/Lib.antt", String::from_iter(lines));
    for (at, c) in line.char_indices().skip(first).chain([(line.len(), ' ')]) {
    for module in modules.map(|it| it.name).chain(["Prim.Axiom"]) {
    for scalar in antt_native::ALL.iter().filter_map(|it| it.scalar()) {
    let (mut out, mut column, mut at) = (" ".repeat(first), first, 0);
    let (mut words, mut from, mut depth, mut quoted) = (Vec::new(), first, (0, 0), false);
    let all = Vec::from_iter(g.item_refs().filter(|it| !is_the_kernels(it)));
    let all = with_what_they_mention(g, &all, &|_| true, &|_| None);
    let bound = with_what_they_mention(g, &bound, &|_| true, &|_| None);
    let checked = check(&dir.0, None, stack);
    let dir = Scratch::new(folder);
    let file_of = |it: &ItemRef| files.iter().rposition(|file| is_under(it, file.1));
    let files = Vec::from_iter([("prim", "Prim")].into_iter().chain(modules));
    let first = line.len() - line.trim_start().len();
    let fresh = || Globals::on(stack);
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let is_the_kernels = |it: &ItemRef| matches!(*it, ItemRef::Def(d) if g.is_prelude(d));
    let is_under = |it: &ItemRef, module: &str| {
    let is_whole = |it: &str| match it.trim_start_matches('(').chars().next() {
    let keys = antt_elab::artifact::LINE_KEYS.map(|it| it.0);
    let keys = Vec::from_iter(keys.into_iter().filter(of_a_file)).join(" ");
    let lines =
    let modules = (antt_native::ALL.iter())
    let modules = (antt_native::ALL.iter()).filter_map(|it| Some((it.name(), it.module()?.name)));
    let mut bound = Vec::new();
    let of_a_file = |it: &&str| !["antt-source-only", "why"].contains(it);
    let proved = antt_text::door::client::Client::of(proved).whole();
    let proved = Box::new(antt_core::Far(antt_proved::Kernel::open()));
    let shipped = |it: &ItemRef| {
    let text = |k| {
    let width = |it: &[(&str, _)]| it.iter().map(|it| it.0.chars().count() + 1).sum::<usize>();
    out + "\n"
    use antt_terms::level::{Level, LevelParam};
    use antt_terms::{globals::Statement, prelude::BUILT_IN, syntax::DefId};
    use antt_terms::{globals::Statement, syntax::Tm};
    Vec::from_iter(files.iter().enumerate().map(|(k, it)| (it.0, text(k))))
    while at < words.len() {
    }
    }
    }
    }
    });
    });
    });
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The maker of `built-in/`, and what holds `src/built_in.rs` to the elaborator.
/// `line`, broken at spaces to fit 120 columns where it can. What a bracket holds stays on one line if it fits, and is indented by its depth if not.
/// A check of a project that names each module of each extension.
/// A session takes them unchecked.
/// Each kernel has its own text of them, and goes by that.
/// The text of each file of `built-in/`.
const HEAD: &str = "-- Made by tests/with_elab/made.rs from the elaborator's terms. Do not edit.\n\n\
const REST: &str = "-- The rest. Native code is bound to none of it.\n\n";
fn elaborated(folder: &str, stack: StackBudget) -> LibraryChecked {
fn laid_out(line: &str) -> String {
fn texts(g: &Globals, stack: StackBudget) -> Vec<(&'static str, String)> {
fn the_built_in_items_are_the_elaborators() {
fn the_format_is_the_elaborators() {
fn the_kernels_have_the_built_in_definitions_as_the_session_writes_them() {
fn the_kernels_type_all_built_in_definitions() {
fn under_each_kernel(stack: StackBudget) -> [Globals; 2] {
use antt_elab::session::kernel::judged;
use antt_terms::globals::DataName;
use antt_text::names::text_name;
use antt_text::session::{print_items, with_what_they_mention};
use super::*;
}
}
}
}
}
}
}
}
