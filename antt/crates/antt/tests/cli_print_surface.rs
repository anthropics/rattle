// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt print FILE.antt [NAME]`: what the kernel holds of a surface file, as core text (`crates/antt-text/src/lib.rs`). It is for whoever wants
//! to see which term antt took a text for. What it prints is only text, so the tests hand it back: to antt's reader
//! of core text here, and by trees over a whole library in `crates/antt-export/tests/reads_back.rs`.

mod common;

use std::path::PathBuf;
use std::process::Command;

struct Project {
    dir: PathBuf,
}

const BASE: &str = "\
pub data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev pub not : Bool → Bool
not b = elim b [ true ↦ false | false ↦ true ]
";

const MAIN: &str = "\
from pr.Base use Bool, true, false, not

and : Bool → Bool → Bool
and true b = b
and false b = false

record Pt : Type 0 where
  x : Bool
  y : Bool

swap : Pt → Pt
swap p = go p.x where
  go : Bool → Pt
  go b = record { x = not p.y ; y = b }
";

impl Project {
    fn new(tag: &str) -> Project {
        let dir =
            std::env::temp_dir().join(format!("antt-print-surface-{tag}-{}", common::unique()));
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        let p = Project { dir };
        p.write("antt-project.json", "{ \"name\": \"pr\" }\n");
        p.write("src/Base.antt", BASE);
        p.write("src/Main.antt", MAIN);
        p
    }
    fn write(&self, file: &str, text: &str) {
        common::write(self.dir.join(file), text).expect("write");
    }
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(common::antt_program())
            .args(args)
            .current_dir(&self.dir)
            .env("ANTT_CACHE_DIR", self.dir.join("cache"))
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    fn printed(&self, args: &[&str]) -> String {
        let (code, text, err) = self.antt(&[&["print", "--no-cache"], args].concat());
        assert_eq!(code, 0, "{args:?}: {err}");
        assert_eq!(err, "", "{args:?}");
        text
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Of one declaration: its item as the kernel holds it, nothing unfolded and nothing left out, with what antt made beside it.
/// An abstract definition is a symbol, its body under a name of its own, and a sealed constant that equals the body where the symbol holds.
/// A function by clauses binds its eliminator by a `let`, `and.elim`, whose motive and cases bind again what stands after the matched argument, and is
/// `λ x̄.` that eliminator applied. An `elim b [ … ]` with no motive binds its scrutinee by a `let`.
#[test]
fn one_declaration_is_printed_as_the_kernel_holds_it() {
    let p = Project::new("one");
    assert_eq!(
        p.printed(&["src/Main.antt", "and"]),
        "\
symbol \"pr.Main.@{and}\" ≤ ⊤

\"pr.Main.and.@unfolding\" : \"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\"
\"pr.Main.and.@unfolding\" = let \"and.@elim\" : \"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\" = elim \"pr.Base.Bool\" {0} (λ x. \"pr.Base.Bool\" → \"pr.Base.Bool\") (λ b. b) (λ b. \"pr.Base.false\") in λ x b. \"and.@elim\" x b

sealed \"pr.Main.and\" : Sub (\"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\") [Υ \"pr.Main.@{and}\" ↦ \"pr.Main.and.@unfolding\"]

"
    );
    // (`not` is not unfolded, and the `where` function is an item of its own)
    let swap = p.printed(&["src/Main.antt", "swap"]);
    assert!(
        swap.contains(
            "\"pr.Main.swap.@where.go\" = λ p b. record {x = \"pr.Base.not\" p.y; y = b}\n"
        ),
        "{swap}"
    );
    assert_eq!(
        p.printed(&["src/Main.antt", "Pt"]),
        "record \"pr.Main.Pt\" : Type 0 where\n  x : \"pr.Base.Bool\"\n  y : \"pr.Base.Bool\"\n\n"
    );
    // another module's, by the name that is printed
    assert_eq!(
        p.printed(&["src/Main.antt", "pr.Base.not"]),
        "\"pr.Base.not\" : \"pr.Base.Bool\" → \"pr.Base.Bool\"\n\"pr.Base.not\" = λ b. let x : \"pr.Base.Bool\" = b in elim \"pr.Base.Bool\" {0} (λ x'. \"pr.Base.Bool\") \"pr.Base.false\" \"pr.Base.true\" x\n\n"
    );
}

/// NAME may be written as the end of the file could write it: as it is imported, behind a qualifier, or by a path through modules that pass it on.
#[test]
fn a_name_is_read_as_the_file_reads_it() {
    let p = Project::new("names");
    p.write(
        "src/Face.antt",
        "pub from pr.Base use Bool, not as flip\npub use pr.Base as B\nfrom pr.Base use true\n",
    );
    p.write("src/Far.antt", "pub use pr.Face as F\n");
    // (a module spelled like the type, whose `true` the constructor covers)
    p.write("src/Bool.antt", "abbrev pub true : Type 1\ntrue = Type 0\n");
    p.write(
        "src/Lv.antt",
        "mod Lv {l} where\n\nabbrev pub U : Type (l + 1)\nU = Type l\n",
    );
    p.write(
        "src/Top.antt",
        "from pr.Face use Bool, flip as turn\nuse pr.Face\nuse pr.Bool\nfrom pr.Lv {0} use U\n\nabbrev u : Type 1\nu = U\n",
    );
    let asked = |cmd, name| p.antt(&[cmd, "--no-cache", "src/Top.antt", name]);
    for cmd in ["type", "nf", "print"] {
        let not = asked(cmd, "pr.Base.not");
        assert_eq!(not.0, 0, "{cmd}: {}", not.2);
        // (the last through a module that the file does not import)
        for name in ["turn", "Face.flip", "pr.Face.B.not", "pr.Far.F.B.not"] {
            assert_eq!(asked(cmd, name), not, "{cmd} {name}");
        }
        // (another module's name for it, a private row, a module, a name at the levels of its line, and no name)
        for name in ["flip", "pr.Face.true", "Face", "U", "turn turn"] {
            assert_eq!(asked(cmd, name).0, 2, "{cmd} {name}");
        }
    }
    assert_eq!(asked("print", "Bool.true"), asked("print", "pr.Base.Bool"));
    assert_eq!(asked("type", "Bool.true").0, 2);
    let (_, _, private) = asked("type", "pr.Face.true");
    assert!(private.contains("private"), "{private}");
}

/// Over the cache `antt type` answers as without it: where imports are elaborated on threads, and of a child's private definition.
#[test]
fn a_type_is_the_same_over_the_cache() {
    let p = Project::new("type-cached");
    let refused = "pub no : Bool\nno = Bool\n";
    for m in ["One", "Two"] {
        let text = format!("from pr.Base use Bool, true\n\npub a : Bool\na = true\n\n{refused}");
        p.write(&format!("src/{m}.antt"), &text);
    }
    p.write(
        "src/Top.antt",
        "from pr.Base use Bool\nuse pr.One\nuse pr.Two\n\nb : Bool → Bool\nb _ = One.a\n\nc : Bool\nc = Two.a\n",
    );
    p.write("src/Par.antt", "from pr.Par.Kid use a\n");
    std::fs::create_dir(p.dir.join("src/Par")).expect("mkdir");
    p.write(
        "src/Par/Kid.antt",
        "pub a : Type 1\na = Type 0\n\nhidden : Type 1\nhidden = Type 0\n",
    );
    for (file, name) in [("src/Top.antt", "b"), ("src/Par.antt", "Kid.hidden")] {
        let fresh = p.antt(&["type", "--no-cache", file, name]);
        assert_eq!(fresh.0, 0, "{name}: {}", fresh.2);
        for run in ["cold", "warm"] {
            let over = p.antt(&["type", "-j", "4", file, name]);
            assert_eq!((over.0, &over.1), (0, &fresh.1), "{run} {name}: {}", over.2);
        }
    }
}

/// So does `antt print` of a name: of a type over a definition that is named after it, and of what only an import imports.
#[test]
fn a_print_is_the_same_over_the_cache() {
    let p = Project::new("print-cached");
    p.write("src/Deep.antt", "pub x : Type 1\nx = Type 0\n");
    p.write(
        "src/Low.antt",
        "from pr.Deep use x\n\npub data P (a : Type 1) : Type 0 where\n  p0 : P a\n\npub mk : P x\nmk = p0\n\n\
         pub mod V where\n  pub s : Type 1\n  s = Type 0\n\npub data V : Type 0 where\n  v0 : P V.s → V\n",
    );
    p.write(
        "src/Top.antt",
        "from pr.Low use mk, V, v0\n\npub b : V → V\nb v = let m = mk in v\n",
    );
    for name in ["V", "v0", "mk", "b", "pr.Deep.x"] {
        let fresh = p.printed(&["src/Top.antt", name]);
        for run in ["cold", "warm"] {
            let over = p.antt(&["print", "src/Top.antt", name]);
            assert_eq!((over.0, &over.1), (0, &fresh), "{run} {name}: {}", over.2);
        }
    }
}

/// Two texts that differ in one case of an `elim` have two prints: the print is of the term, and shows which case got which side.
#[test]
fn what_a_case_was_read_as_shows() {
    let p = Project::new("cases");
    let as_written = p.printed(&["src/Base.antt", "not"]);
    p.write(
        "src/Base.antt",
        &BASE.replace("true ↦ false | false ↦ true", "true ↦ true | false ↦ false"),
    );
    let other = p.printed(&["src/Base.antt", "not"]);
    assert!(
        as_written.contains("\"pr.Base.false\" \"pr.Base.true\" x"),
        "{as_written}"
    );
    assert!(
        other.contains("\"pr.Base.true\" \"pr.Base.false\" x"),
        "{other}"
    );
}

/// Of a file: the items of its own declarations, and not those of the modules that it imports. With `--standalone`: those too, as far
/// as the file's rest on them, first; and then the text is a core file that antt checks by itself, and prints as it stands.
#[test]
fn a_file_is_printed_alone_or_with_all_that_it_rests_on() {
    let p = Project::new("file");
    let own = p.printed(&["src/Main.antt"]);
    assert!(
        own.contains("sealed \"pr.Main.swap\" : ") && !own.contains("data \"pr.Base.Bool\""),
        "{own}"
    );
    for asked in [&["src/Main.antt"][..], &["src/Main.antt", "swap"]] {
        let whole = p.printed(&[&["--standalone"], asked].concat());
        assert!(
            whole.starts_with("data \"pr.Base.Bool\" : Type 0 where\n"),
            "{whole}"
        );
        assert!(whole.ends_with(&p.printed(asked)), "{whole}");
