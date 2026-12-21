











                .filter(|it| it.starts_with("-- content hash of "));
                .filter(|it| read.get(it.0) != Some(&it.1)),
                .into_iter()
                .lines()
             abbrev dup : {{A : Type 0}} → A → A × A\ndup a = (a, a)\n\nrecord R : Type 0 where\n  it : Q {nest}\n\n\
             t : R → Q {nest}\nt _ = q\n"
            "abbrev k{k} : Type 0 → Type 0\nk{k} A = k{0} (k{0} A)\n\n",
            "data U : Type 0 where\n  tt uu : U\n\ndata Q {{A : Type 0}} (a : A) : Type 0 where\n  q : Q a\n\n\
            "part",
            "statements alone",
            "{all:?}"
            + "F : Type 0\nF = k40 N\n\nabbrev w : F → F\nw a = a\n\n\
            + &String::from_iter((1..=40).map(twice))
            .expect("it is checked");
            .load(&text)
            1,
            [before, b"--@ part 0\n", &file[before.len()..]],
            assert!(text.contains(it), "{it}");
            cut.len() == 2 && all.len() == 5 && all.ends_with(&cut),
            hashes(&made)
            k - 1
            let all = said
            let said = core(args).1;
            self.put(&format!("{project}/src/{name}.antt"), text);
            Vec::from_iter(all.map(String::from))
           abbrev R : (x y : F) → Id F x y → Type 0\nR x y e = N\n\n\
           p : (a : F) → R (w (coe 0 1 (_. F) a)) (coe 0 1 (_. F) a) refl\nunfolding F\np a = z\n\n\
           q : (a : F) → Id N (p a) z\nunfolding p\nq a = refl\n";
        "\"std.Nat.add_comm\" : (",
        "axioms: none",
        "data \"std.Nat.ℕ\"",
        &["--kernel", "new", "--step-limit", "1000000", &into],
        &["passed"],
        (
        ("none", [before, b"--@ reads incomplete", rest], 0, "passed"),
        )
        ),
        );
        );
        );
        .join("../..")
        .join(path)
        .map(str::parse);
        .next()
        .rsplit(' ')
        0,
        abbrev climb : ℕ → B → ℕ → ℕ → ℕ\nclimb zero b j n = j\nclimb (suc d) yes j n = j\n\
        abbrev size : ℕ → ℕ\nsize n = climb n no 0 n\n\n\
        abbrev some : ℕ → B\nsome zero = no\nsome (suc _) = yes\n\n\
        all
        assert!(
        assert!(other.is_empty(), "{other:?}");
        built_in::load(&mut read, &Pool::new(0)).expect("it is checked");
        climb (suc d) no j n = climb d (some j) (suc j) n\n\n\
        dir.put(&format!("{tag}/l.A.oantt"), sealed.expect("it has a body"));
        ends(&[&dir.at(tag)], status, &[words]);
        ends(&[&into], 0, &["3 modules checked"]);
        ends(&[&into], 1, &["l.B.oantt"]);
        ends(&args, 3, &["as a tree", "it rests on", "all was accepted"]);
        ends(&asked, 0, &["it rests on", "passed"]);
        filled(self.0.join(project), self.at(into))
        for (name, text) in modules {
        for it in ["\\nat ", "\\char ", "\\string "] {
        format!(
        let (cut, all) = (hashes(&args), hashes(&asked));
        let all = Vec::from_iter(made.item_refs().filter(|it| !is_the_kernels(it)));
        let args = ["--show", "l.M.t", &into];
        let asked = [&["--hashes"], &args[..]].concat();
        let dir = Scratch::new("tree");
        let hashes = |args: &[&str]| {
        let into = dir.checked("tree", &[("M", &text)]);
        let into = dir.checked(tag, &[("A", TWO), ("B", text)]);
        let is_own = |it| !item_name(&made, it).expect("held").starts_with("Prim.");
        let is_the_kernels = |it: &ItemRef| matches!(*it, ItemRef::Def(d) if made.is_prelude(d));
        let lines = modules.iter().map(|it| format!("pub mod {}\n", it.0));
        let made = check(&in_the_tree("fixtures/native/accept"), None, stack).globals;
        let mut read = judged(Globals::on(stack).with_natives(made.natives()));
        let nest = format!("{}{leaf}{}", "(dup ".repeat(40), ")".repeat(40));
        let other = Vec::from_iter(
        let own = with_what_they_mention(&made, &all, &is_own, &|_| None);
        let project = format!("{into}.project");
        let read = hashes(&read);
        let sealed = antt_elab::artifact::resealed(&parts.concat());
        let text = format!(
        let text = print_items(&made, &own, stack).expect("it is printed");
        self.put(&format!("{project}/antt-project.json"), "{\"name\": \"l\"}");
        self.put(&format!("{project}/src/Lib.antt"), String::from_iter(lines));
        Session::on_globals(&mut read)
        std::fs::remove_file(format!("{into}/l.A.oantt")).expect("it is there");
        String::from("data N : Type 0 where\n  z : N\n\nabbrev k0 : Type 0 → Type 0\nk0 A = A\n\n")
        t : Path ℕ (size 100000000) (size 100000001)\nt = λ _. size 100000000\n";
        }
        }
        };
    );
    /// Checks a library `l` with these modules into the cache folder `into`.
    ] {
    ];
    antt_terms::with_large_stack(|stack| {
    assert!(tt[..3] == uu[..3] && tt[3] != uu[3] && tt[4] != uu[4]);
    ends(
    ends(&["--allow-native-ext", "nat,char,string", &into], 0, &[]);
    ends(&["--show", "std.Nat.add_comm", &into], 0, &words);
    ends(&[&args[..], &[&into]].concat(), 0, &["passed"]);
    ends(&[&into], 1, &["pass --allow-native-ext char,nat,string"]);
    ends(&args, 1, &["missing: ", "has holes", "not whole"]);
    fn checked(&self, into: &str, modules: &[(&str, &str)]) -> String {
    for (tag, parts, status, words) in [
    for (tag, text) in [("use", above), ("path", by_path)] {
    let (before, rest) = file.split_at(from.expect("it is there"));
    let (line, rest) = rest.split_at(rest.iter().position(|&b| b == b'\n').expect("an end"));
    let (tt, uu) = (hash("tt"), hash("uu"));
    let above = "from l.A use Two, a\n\npub t : Two\nt = a\n";
    let args = ["--allow-axioms", "l.A.h", &into];
    let args = ["--allow-native-ext", "nat", "--memory-limit", "512MiB"];
    let by_path = "pub t : Type 1\nt = Type 0\n\nu : l.A.Two\nu = l.A.a\n";
    let dir = Scratch::new("apart");
    let dir = Scratch::new("fuel");
    let dir = Scratch::new("lib");
    let dir = Scratch::new("sealed");
    let dir = Scratch::new("unfinished");
    let file = std::fs::read(format!("{into}/l.A.oantt")).expect("it is there");
    let from = file.windows(key.len()).position(|it| it == key);
    let hash = |leaf: &str| {
    let hole = format!("{TWO}\npub h : Two\nh = ?\n");
    let into = dir.checked("apart", &[("M", &text)]);
    let into = dir.checked("c", &[("A", TWO)]);
    let into = dir.checked("fuel", &[("M", text)]);
    let into = dir.checked("hole", &[("A", &hole)]);
    let into = filled(in_the_tree("fixtures/native/accept"), dir.at("native"));
    let into = filled(in_the_tree("lib"), dir.at("lib"));
    let key = b"--@ reads complete ";
    let reads = String::from_utf8_lossy(line)
    let rest = &rest[..rest.len() - reads.expect("a word").unwrap_or(0)];
    let text =
    let text = "from Prim.Native.Nat use suc, zero, ℕ\n\ndata B : Type 0 where\n  yes no : B\n\n\
    let twice = |k| {
    let words = [
    Path::new(env!("CARGO_MANIFEST_DIR"))
    }
    }
    }
    });
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the elaborator wrote: checked files, and prints.
/// Compared part by part, the two calls go down to the end of their fuel.
/// tests/core seals its files by its own copy of the rule. These two kinds are sealed by the elaborator's.
/// The type of `p` is cheap to check while `F` is shut, and has no end where it is open.
const TWO: &str = "pub data Two : Type 0 where\n  a : Two\n  b : Two\n";
fn a_part_and_a_file_with_no_reads_are_sealed_as_the_elaborator_seals_them() {
fn a_print_with_literals_reads_back_as_the_same_trees() {
fn a_statement_that_is_too_long_as_a_tree_is_not_shown() {
fn in_the_tree(path: &str) -> PathBuf {
fn libraries_are_checked_again() {
fn the_type_of_a_body_that_is_opened_is_checked_apart() {
fn two_calls_on_much_fuel_are_computed() {
fn what_a_check_left_unfinished_is_told_as_missing() {
impl Scratch {
use antt_elab::session::kernel::judged;
use antt_text::session::{print_items, with_what_they_mention};
use antt_text::{Pool, Session};
use super::*;
}
}
}
}
}
}
}
}
}
