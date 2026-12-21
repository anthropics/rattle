// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the elaborator wrote: checked files, and prints.

use super::*;
use antt_elab::session::kernel::judged;
use antt_text::session::{print_items, with_what_they_mention};
use antt_text::{Pool, Session};

const TWO: &str = "pub data Two : Type 0 where\n  a : Two\n  b : Two\n";

fn in_the_tree(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

impl Scratch {
    /// Checks a library `l` with these modules into the cache folder `into`.
    fn checked(&self, into: &str, modules: &[(&str, &str)]) -> String {
        let project = format!("{into}.project");
        self.put(&format!("{project}/antt-project.json"), "{\"name\": \"l\"}");
        let lines = modules.iter().map(|it| format!("pub mod {}\n", it.0));
        self.put(&format!("{project}/src/Lib.antt"), String::from_iter(lines));
        for (name, text) in modules {
            self.put(&format!("{project}/src/{name}.antt"), text);
        }
        filled(self.0.join(project), self.at(into))
    }
}

#[test]
fn libraries_are_checked_again() {
    let dir = Scratch::new("lib");
    let into = filled(in_the_tree("lib"), dir.at("lib"));
    let words = [
        "\"std.Nat.add_comm\" : (",
        "data \"std.Nat.ℕ\"",
        "axioms: none",
    ];
    ends(&["--show", "std.Nat.add_comm", &into], 0, &words);
    let into = filled(in_the_tree("fixtures/native/accept"), dir.at("native"));
    ends(&["--allow-native-ext", "nat,char,string", &into], 0, &[]);
    ends(&[&into], 1, &["pass --allow-native-ext char,nat,string"]);
}

/// Compared part by part, the two calls go down to the end of their fuel.
#[test]
fn two_calls_on_much_fuel_are_computed() {
    let text = "from Prim.Native.Nat use suc, zero, ℕ\n\ndata B : Type 0 where\n  yes no : B\n\n\
        abbrev some : ℕ → B\nsome zero = no\nsome (suc _) = yes\n\n\
        abbrev climb : ℕ → B → ℕ → ℕ → ℕ\nclimb zero b j n = j\nclimb (suc d) yes j n = j\n\
        climb (suc d) no j n = climb d (some j) (suc j) n\n\n\
        abbrev size : ℕ → ℕ\nsize n = climb n no 0 n\n\n\
        t : Path ℕ (size 100000000) (size 100000001)\nt = λ _. size 100000000\n";
    let dir = Scratch::new("fuel");
    let into = dir.checked("fuel", &[("M", text)]);
    let args = ["--allow-native-ext", "nat", "--memory-limit", "512MiB"];
    ends(&[&args[..], &[&into]].concat(), 0, &["passed"]);
}

/// The type of `p` is cheap to check while `F` is shut, and has no end where it is open.
#[test]
fn the_type_of_a_body_that_is_opened_is_checked_apart() {
    let twice = |k| {
        format!(
            "abbrev k{k} : Type 0 → Type 0\nk{k} A = k{0} (k{0} A)\n\n",
            k - 1
        )
    };
    let text =
        String::from("data N : Type 0 where\n  z : N\n\nabbrev k0 : Type 0 → Type 0\nk0 A = A\n\n")
            + &String::from_iter((1..=40).map(twice))
            + "F : Type 0\nF = k40 N\n\nabbrev w : F → F\nw a = a\n\n\
           abbrev R : (x y : F) → Id F x y → Type 0\nR x y e = N\n\n\
           p : (a : F) → R (w (coe 0 1 (_. F) a)) (coe 0 1 (_. F) a) refl\nunfolding F\np a = z\n\n\
           q : (a : F) → Id N (p a) z\nunfolding p\nq a = refl\n";
    let dir = Scratch::new("apart");
    let into = dir.checked("apart", &[("M", &text)]);
    ends(
        &["--kernel", "new", "--step-limit", "1000000", &into],
        0,
        &["passed"],
    );
}

#[test]
fn a_statement_that_is_too_long_as_a_tree_is_not_shown() {
    let hash = |leaf: &str| {
        let nest = format!("{}{leaf}{}", "(dup ".repeat(40), ")".repeat(40));
        let text = format!(
            "data U : Type 0 where\n  tt uu : U\n\ndata Q {{A : Type 0}} (a : A) : Type 0 where\n  q : Q a\n\n\
             abbrev dup : {{A : Type 0}} → A → A × A\ndup a = (a, a)\n\nrecord R : Type 0 where\n  it : Q {nest}\n\n\
             t : R → Q {nest}\nt _ = q\n"
        );
        let dir = Scratch::new("tree");
