// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Faults of the facade that would change what a term means, or leave a stale result.

use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Level;
use antt_facade::Module;
use antt_facade::Packer;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Report;
use antt_facade::Signature;
use antt_facade::Term;

const LOGIC: &str = "from Prim.Native.Nat use ℕ, ◌+◌
pub data Two : Type 0 where
  left : Two
  right : Two
pub data Bytes : Type 0 where
  end : Bytes
  more : ℕ → Bytes → Bytes
pub data Found : Type 0 where
  nothing : Found
  found : Bytes → Found
abbrev pub Same : ℕ → ℕ → Type 0
Same a b = Id ℕ a b
pub same : {a : ℕ} → Same a a
same = refl
abbrev pub one : ℕ
one = 1
";

fn path(name: &str) -> Path {
    let mut path = Path::default();
    name.split('.').for_each(|part| path.push(part));
    path
}

fn global(module: &str, item: &str) -> Term {
    Term::global(path(module), item)
}

fn natural() -> Term {
    global("Prim.Native.Nat", "ℕ")
}

fn applied(head: Term, arguments: impl IntoIterator<Item = Term>) -> Term {
    arguments.into_iter().fold(head, Term::apply)
}

fn add_file(project: &mut Project, library: &str, text: &str) {
    let mut files = Files::default();
    files.add("Lib.antt", text, 1000);
    project.add_files(&path(library), files);
}

/// The module is `Own`, between the logic and an author's file.
fn project_of(module: Module, file: &str) -> Project {
    let mut project = Project::default();
    add_file(&mut project, "Logic", LOGIC);
    add_file(&mut project, "Other", "from Prim.Native.Nat use ℕ\nabbrev pub one : ℕ\none = 2\n");
    project.add_module(&path("Own"), module);
    add_file(&mut project, "User", file);
    project
}

/// A test's checks share a cache.
fn check(project: Project, test: &str) -> Report {
    let cache = std::env::temp_dir().join(format!("antt-facade-{}-faults-{test}", std::process::id()));
    antt_facade::check(project, cache.to_str().unwrap(), 2)
}

fn fingerprint(define: impl FnOnce(&mut Module)) -> u64 {
    let mut module = Module::default();
    define(&mut module);
    module.fingerprint().word(0)
}

#[test]
fn a_fingerprint_has_each_part_of_a_definition() {
    let sum = |last| applied(natural(), [Term::Number(2), Term::Number(1), Term::Number(last)]);
    let text = |text, column, id, level| Term::snippet(text, column, id, level);
    let both = |first, second| Term::pair(text("a", 0, first, ""), text("b", 0, second, ""));
    let plain = |ty: Term, body: Term| fingerprint(|it| it.define("x", ty, body, false, 0));
    let all = [
        plain(natural(), sum(1)),
        plain(natural(), sum(2)),
        plain(natural(), sum(3)),
        plain(sum(1), natural()),
        plain(sum(2), natural()),
        plain(natural(), text("1", 0, 5, "")),
        plain(natural(), text("2", 0, 5, "")),
        plain(natural(), text("1", 1, 5, "")),
        plain(natural(), text("1", 0, 5, "l")),
        plain(natural(), both(5, 6)),
        plain(natural(), both(6, 5)),
        fingerprint(|it| it.define("y", natural(), sum(1), false, 0)),
        fingerprint(|it| it.define("x", natural(), sum(1), true, 0)),
        fingerprint(|it| {
            let mut signature = Signature::above(Level::number(0));
            signature.allow_empty();
            it.set_signature(signature);
            it.define("x", natural(), sum(1), false, 0);
            it.set_signature(Signature::above(Level::number(0)));
        }),
    ];
    let distinct = std::collections::BTreeSet::from(all);
    assert_eq!(distinct.len(), all.len(), "{all:?}");
}

/// So many nodes don't fit the narrower indices.
#[test]
fn a_term_with_many_nodes_has_its_value() {
    for count in [300, 70_000] {
        let mut level = Vec::from_iter((0..count).map(Term::Number));
        while level.len() > 1 {
            let mut rest = level.into_iter();
            let mut next = Vec::new();
            while let Some(first) = rest.next() {
                next.push(match rest.next() {
                    Some(second) => applied(global("Prim.Native.Nat", "◌+◌"), [first, second]),
                    None => first,
                });
            }
            level = next;
        }
        let expected = Term::Number(count * (count - 1) / 2);
        let mut module = Module::default();
        let claim = applied(global("Logic", "Same"), [level.remove(0), expected]);
        module.define("sum", claim, global("Logic", "same"), true, 0);
        assert!(check(project_of(module, ""), "many").is_accepted(), "{count}");
    }
}

#[test]
fn a_sent_word_keeps_its_last_character() {
    let whole = fingerprint(|it| it.define("x", Term::variable("a'"), Term::variable("a"), false, 0));
    let sent = fingerprint(|it| {
        let mut terms = Packer::of(it);
        for name in ["a'", "a"] {
            terms.variable(name);
            terms.finish();
        }
        it.define_sent("x", &mut terms, false, 0);
    });
    assert_eq!(whole, sent);
}

#[test]
fn cases_import_the_module_of_their_constructors() {
    let mut cases = Fields::default();
    cases.push("left", Term::Number(0));
    cases.push("right", Term::Number(1));
    let mut types = Module::default();
    types.define("T", Term::Universe(0), Term::pi("_", global("Logic", "Two"), natural()), false, 0);
    let mut module = Module::default();
    module.define("f", global("Types", "T"), Term::cases(path("Logic"), cases), false, 0);

    let mut project = Project::default();
    add_file(&mut project, "Logic", LOGIC);
    project.add_module(&path("Types"), types);
    project.add_module(&path("Own"), module);
    assert!(check(project, "cases").is_accepted());
}

#[test]
fn a_level_has_its_name_in_one_text() {
    let is_accepted = |second| {
        let mut module = Module::default();
        module.take_level();
        let text = |id, level| Term::snippet("Type l", 0, id, level);
        let both = Term::pi("_", text(1, "l"), text(2, second));
        module.define("T", Term::UniverseAboveLevel(1), both, false, 0);
        check(project_of(module, ""), "level").is_accepted()
    };
    assert!(is_accepted("l"));
    assert!(!is_accepted(""));
}

#[test]
fn only_bytes_are_computed() {
    let computed = |number| {
        let mut module = Module::default();
        let list = applied(global("Logic", "more"), [Term::Number(number), global("Logic", "end")]);
        let code = Term::apply(global("Logic", "found"), list);
        module.define("code", global("Logic", "Found"), code, false, 0);
        let mut project = project_of(module, "");
        project.compute(&path("Own"), "code");
        check(project, "bytes").computed(0).to_vec()
    };
