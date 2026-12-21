// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module that several threads build.

use antt_facade::Fields;
use antt_facade::Level;
use antt_facade::Module;
use antt_facade::NO_LOCATION;
use antt_facade::Packer;
use antt_facade::Parts;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Signature;
use antt_facade::Term;

const PARTS: u32 = 16;
const IN_A_PART: u32 = 8;

/// It takes two location ids from `first` on. Neighbors differ in their imports and signatures.
fn define(module: &mut Module, number: u32, first: u32) {
    let mut from = Path::default();
    from.push(&format!("Library{}", number % 5));
    let body = Term::apply(
        Term::global(from.clone(), "f"),
        Term::snippet("x", 0, first, ""),
    );
    let own = if number % 3 == 0 { NO_LOCATION } else { first + 1 };

    let mut signature = Signature::above(Level::number(number % 2));
    if number == 70 {
        signature.push("m", 1, Level::number(0));
    }
    module.set_signature(signature);
    module.define(&format!("n{number}"), Term::global(from, "T"), body, false, own);
}

fn words(module: &Module) -> [u64; 4] {
    [0, 1, 2, 3].map(|index| module.fingerprint().word(index))
}

#[test]
fn parts_make_the_module_that_one_thread_would() {
    let (mut alone, mut together) = (Module::default(), Module::default());
    for number in 0..=PARTS * IN_A_PART {
        define(&mut alone, number, 100 + 2 * number);
    }

    define(&mut together, 0, 100);
    let parts = Parts::of(&together, (PARTS * IN_A_PART) as usize);
    std::thread::scope(|scope| {
        for position in (0..PARTS).rev() {
            let parts = &parts;
            scope.spawn(move || {
                let mut part = parts.begin();
                for index in 0..IN_A_PART {
                    define(&mut part, 1 + position * IN_A_PART + index, 2 * index);
                }
                parts.finish((position * IN_A_PART) as usize, part, 2 * IN_A_PART);
            });
        }
    });
    parts.add_to(&mut together, 102);

    assert_eq!(words(&alone), words(&together));
}

/// Checks a module of `total` definitions whose parts have these positions, and one definition each.
fn is_accepted(positions: [usize; 3], total: usize) -> bool {
    let mut module = Module::default();
    let parts = Parts::of(&module, total);
    for (number, position) in positions.into_iter().enumerate() {
        let [ty, body] = ["Type 1", "Type 0"].map(|it| Term::snippet(it, 0, NO_LOCATION, ""));
        let mut part = parts.begin();
        part.define(&format!("n{number}"), ty, body, false, NO_LOCATION);
        parts.finish(position, part, 0);
    }
    parts.add_to(&mut module, 0);

    let (mut project, mut path) = (Project::default(), Path::default());
    path.push("Host");
    project.add_module(&path, module);

    let cache = std::env::temp_dir().join(format!("antt-facade-parts-{}", std::process::id()));
    antt_facade::check(project, cache.to_str().unwrap(), 1).is_accepted()
}

#[test]
fn rejects_a_repeated_or_missing_part() {
    assert!(is_accepted([2, 0, 1], 3));
    assert!(!is_accepted([0, 1, 1], 3));
    assert!(!is_accepted([0, 1, 3], 3));
    assert!(!is_accepted([1, 2, 3], 3));
    assert!(!is_accepted([0, 1, 2], 4));
}

#[test]
fn nodes_that_are_sent_make_the_term_that_they_spell() {
    let from = || {
        let mut path = Path::default();
        path.push("Library");
        path.push("Inner");
        path
    };
    let fields = |a: Term, b: Term| {
        let mut fields = Fields::default();
