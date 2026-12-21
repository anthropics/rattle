// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `docs/primer.md`, with the pages `docs/primer-*.md` that hold its fine print, is true of this antt: its snippets stand in files
//! that antt admits, the output it quotes is what antt prints, the slips it warns of get the errors it names, and the library names
//! it mentions are declared where it says. A change to the language or to a message that fails here
//! is a change to make in the primer too.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("workspace root")
}

/// The primer, and the pages that it points to for the fine print. A sentence may stand on any of them.
fn primer() -> String {
    let read = |file: &str| std::fs::read_to_string(root().join(file)).expect(file);
    [
        "docs/primer.md",
        "docs/primer-goals.md",
        "docs/primer-language.md",
        "docs/primer-tactics.md",
        "docs/primer-pitfalls.md",
        "docs/primer-cubes.md",
    ]
    .map(read)
    .concat()
}

/// An agent searches the primer and sees one line at a time, so its first screen is short and no line of prose is long.
#[test]
fn the_primer_is_made_to_be_searched() {
    let main = std::fs::read_to_string(root().join("docs/primer.md")).expect("the primer");
    let first_screen = main.split("\n## 1. ").next().expect("a head");
    assert!(
        first_screen.chars().count() <= 3000,
        "the first screen has {} characters",
        first_screen.chars().count()
    );
    let mut fenced = false;
    for line in primer().lines() {
        if line.starts_with("```") {
            fenced = !fenced;
        } else if !fenced {
            assert!(line.len() <= 200, "{} bytes: {line}", line.len());
        }
    }
}

/// The text of a library's file with its long lines unbroken, for the tests that look for a declaration by its line.
fn unbroken(file: &str) -> Option<String> {
    let text = std::fs::read_to_string(root().join(file)).ok()?;
    let laid_out = antt_terms::with_large_stack(move |stack| {
        antt_elab::fmt::format_among(&text, stack, &Default::default(), &[], usize::MAX / 2)
    });
    Some(laid_out.expect("it parses"))
}

fn source(name: &str) -> String {
    std::fs::read_to_string(root().join("docs/primer/src").join(name)).expect("a primer source")
}

/// A copy of `docs/primer` that a test may write to. The copies share one cache, this run's own.
struct Scratch {
    dir: PathBuf,
}

impl Scratch {
    fn new(name: &str) -> Scratch {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-primer-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("directories");
        for file in ["Toy.antt", "Holes.antt", "Snippets.antt", "Cubes.antt"] {
            common::write(dir.join("src").join(file), source(file)).expect("a file");
        }
        let std = root().join("lib");
        let project = serde_json::json!({ "name": "toy", "mounts": { "std": std } });
        common::write(dir.join("antt-project.json"), project.to_string()).expect("a file");
        Scratch { dir }
    }

    fn antt(&self, args: &[&str]) -> Output {
        Command::new(common::antt_program())
            .current_dir(&self.dir)
            .env(
                "ANTT_CACHE_DIR",
                self.dir
                    .with_file_name(format!("antt-primer-cache-{}", std::process::id())),
            )
            .args(args)
            .output()
            .expect("antt runs")
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn said(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

/// The fenced blocks of the primer that open with `fence`, without the fences.
fn blocks(fence: &str) -> Vec<String> {
    let mut found = Vec::new();
    // the block being read, and whether it opened with `fence`
    let mut open: Option<(bool, String)> = None;
    for line in primer().lines() {
        match open.take() {
            Some((wanted, block)) if line == "```" => found.extend(wanted.then_some(block)),
            Some((wanted, mut block)) => {
                block.push_str(line);
                block.push('\n');
                open = Some((wanted, block));
            }
            None if line.starts_with("```") => open = Some((line == fence, String::new())),
            None => {}
        }
    }
    found
}

#[test]
fn the_project_the_primer_ships_is_the_copy_s_and_checks() {
    // the project file as shipped differs from a copy's only in how it reaches the library
    let json = |path: PathBuf| -> serde_json::Value {
        serde_json::from_str(&std::fs::read_to_string(path).expect("a project file")).expect("JSON")
    };
    let mut shipped = json(root().join("docs/primer/antt-project.json"));
    assert_eq!(shipped["mounts"]["std"], "../../lib");
    let copied = json(Scratch::new("project").dir.join("antt-project.json"));
    shipped["mounts"] = copied["mounts"].clone();
    assert_eq!(shipped, copied);
    assert!(primer().contains("`src/Toy.antt` (28 declarations, all admitted)"));
    // (file by file: a check of the directory would go through all that it mounts)
    let copy = Scratch::new("checks");
    // (§8 gives Toy.antt's count)
    for (file, counts) in [
        (
            "src/Toy.antt",
            ": 28 declaration(s) admitted, 0 rejected, 0 with holes",
        ),
        ("src/Snippets.antt", " admitted, 0 rejected, 0 with holes"),
        ("src/Cubes.antt", " admitted, 0 rejected, 0 with holes"),
    ] {
        let out = copy.antt(&["check", file]);
        assert_eq!(out.status.code(), Some(0), "{}", said(&out));
        assert!(said(&out).contains(counts), "{file}: {}", said(&out));
    }
    // Holes.antt is unfinished: fine under the flag, not at the finishing line
    assert_eq!(
        copy.antt(&["check", "--allow-holes", "src/Holes.antt"])
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        copy.antt(&["check", "src/Holes.antt"]).status.code(),
        Some(1)
    );
    let formatted = copy.antt(&[
        "fmt",
        "--check",
        "src/Toy.antt",
        "src/Holes.antt",
        "src/Snippets.antt",
        "src/Cubes.antt",
    ]);
    assert_eq!(formatted.status.code(), Some(0), "{}", said(&formatted));
}

/// §2's filter for a check of a directory, on a small project of two libraries.
#[test]
fn the_directory_filter_keeps_what_is_unfinished_and_the_library_lines() {
    let (unchanged, finished) = ("admitted (unchanged", " 0 rejected, 0 with holes");
    assert!(
        primer().contains(&format!("grep -v -e '{unchanged}' -e '{finished}'")),
        "the primer no longer shows this filter"
    );
    let copy = Scratch::new("filter");
    let write = |path: &str, text: &str| {
        let path = copy.dir.join(path);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("directories");
        common::write(path, text).expect("a file");
    };
    write(
        "two/antt-project.json",
        r#"{"name": "app", "src": "app/src", "mounts": {"base": "base"}}"#,
    );
    write("two/base/antt-project.json", r#"{"name": "base"}"#);
    write(
        "two/base/src/Base.antt",
        "abbrev pub b : Type 1\nb = Type 0\n",
    );
    write(
        "two/app/src/Done.antt",
        "from base.Base use b\n\nabbrev pub d : Type 1\nd = b\n",
    );
    write("two/app/src/Open.antt", "abbrev o : Type 1\no = ?\n");
    // the first run elaborates everything, the second takes what is finished from the cache
    for run in ["first", "second"] {
        let text = said(&copy.antt(&["check", "two"]));
        let kept: Vec<&str> = (text.lines())
            .filter(|l| !l.contains(unchanged) && !l.contains(finished))
            .collect();
        assert!(
            text.contains("Done.antt") && text.contains("Base.antt"),
            "{run}: {text}"
        );
        assert!(
            (kept.iter()).all(|l| {
                // (and the run's own line, the last)
                l.contains("Open.antt")
                    || l.contains(": library `")
                    || l.contains(" checked together: ")
            }),
            "{run}: {kept:#?}"
        );
        assert!(
            kept.iter().any(|l| l.contains("Open.antt")),
            "{run}: {kept:#?}"
        );
        assert_eq!(
            kept.iter().filter(|l| l.contains(": library `")).count(),
            2,
            "{run}: {kept:#?}"
        );
    }
}

#[test]
fn every_antt_snippet_stands_in_a_checked_file() {
    let files = [
        source("Snippets.antt"),
        source("Toy.antt"),
        source("Holes.antt"),
        source("Cubes.antt"),
    ];
    let snippets = blocks("```antt");
    assert!(snippets.len() >= 9, "{}", snippets.len());
    for snippet in snippets {
        assert!(
            files.iter().any(|file| file.contains(&snippet)),
            "in no file under docs/primer/src:\n{snippet}"
        );
    }
}

#[test]
fn every_native_snippet_is_a_file_that_checks() {
    let snippets = blocks("```antt native");
    assert!(!snippets.is_empty());
    let scratch = Scratch::new("native");
    let project = serde_json::json!({
        "name": "toy",
        "mounts": { "std": root().join("lib"), "native": root().join("lib/native") },
        "native-extensions": ["nat"],
    });
    common::write(scratch.dir.join("antt-project.json"), project.to_string()).expect("a file");
    for snippet in snippets {
        common::write(scratch.dir.join("src/Native.antt"), &snippet).expect("a file");
        let out = scratch.antt(&["check", "src/Native.antt"]);
        assert!(out.status.success(), "{snippet}\n{}", said(&out));
        let formatted = scratch.antt(&["fmt", "--check", "src/Native.antt"]);
        assert!(formatted.status.success(), "{}", said(&formatted));
    }
}

#[test]
fn the_goal_block_quoted_is_what_antt_prints() {
    let copy = Scratch::new("goal");
    let printed = said(&copy.antt(&["check", "--allow-holes", "src/Holes.antt"]));
    let quoted = (blocks("```").into_iter())
        .find(|block| block.starts_with("src/Holes.antt:19:49: goal"))
        .expect("the quoted block");
    assert!(
        printed.contains(&quoted),
        "quoted:\n{quoted}\nprinted:\n{printed}"
    );
}

#[test]
fn each_slip_gets_the_error_the_primer_names() {
    const HEAD: &str = "from std.Path use ◌≡◌, refl, sym, ◌∙◌, ap, subst\n\
                        from std.Nat use ℕ, zero, suc, ◌+◌\n\
                        from std.Option use Option, none, some\n";
    let copy = Scratch::new("slips");
    let primer = primer();
    // (what the primer calls it; the text after the imports, or the whole text; what antt must say)
    for (kind, own_imports, text, says) in [
        (
            "TypeMismatch",
            false,
            "abbrev w : (n : ℕ) → n ≡ suc n\nw n = sym (refl {a = n})\n",
            "TypeMismatch: expected type `n ≡ suc n`, but this has type `n ≡ n`",
        ),
        (
            "unsolved ?k",
            false,
            "abbrev n1 : Type 0\nn1 = none ≡ none\n",
            "to decide it, write: ◌≡◌ {A = ▢}",
        ),
        (
            "ImplicitNotDetermined",
            false,
            "abbrev h : {_ : ℕ} → ℕ\nh = zero\n",
            "ImplicitNotDetermined:",
        ),
        (
            "ExpectedFunctionType",
            false,
            "abbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' a = a\n\nabbrev k : ℕ\nk = id' (λ x. x) zero\n",
            "give it as `id' {A = …}`",
        ),
        (
            "helps where the message offers it",
            false,
            "abbrev use' : {A : Type 0} → (A → ℕ) → ℕ\nuse' f = zero\n\nabbrev fp : ℕ\nfp = use' (λ r. r.0)\n",
            "annotate its binder",
        ),
        (
            "not where the λ itself has no function type to meet",
            false,
            "abbrev id' {ℓ} : {A : Type ℓ} → A → A\nid' a = a\n\nabbrev k : ℕ\nk = id' (λ (x : ℕ). x) zero\n",
            "ExpectedFunctionType:",
        ),
        (
            "`CannotInfer`",
            false,
            "abbrev ci : ℕ\nci = (λ x. x) zero\n",
            "CannotInfer:",
        ),
        (
            "Left out, the case is missing (`MissingCases`)",
            false,
            "data Fin : ℕ → Type 0 where\n  fz : {n : ℕ} → Fin (suc n)\n  fs : {n : ℕ} → Fin n → Fin (suc n)\n\nroom : (n : ℕ) → Fin n → ℕ\nroom (suc n) i = n\n",
            "MissingCases: ⋯write the clause `room zero",
        ),
        (
            "the function below is refused (`NotStructural`): `A` is to be declared before `n`",
            false,
            "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nvmap : {n : ℕ} {A B : Type 0} → (A → B) → Vec A n → Vec B n\nvmap f nil = nil\nvmap f (cons a v) = cons (f a) (vmap f v)\n",
            "NotStructural: ⋯declare argument 2 (`A`) before argument 1 (`n`)",
        ),
        (
            "and `refl` does not fit (`TypeMismatch`)",
            false,
            "is_zero : (n : ℕ) → Option (n ≡ zero)\nis_zero n = elim n [ zero ↦ some refl | suc m ↦ none ]\n",
            "TypeMismatch: ⋯expected type `n ≡ 0`, but this has type `n ≡ n`⋯With no motive that type stays as it is in every case",
        ),
        (
            "`zero = n` cannot be solved (`IndexEquationNotSolved`)",
            false,
            "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ\nlen v = elim v [ nil ↦ zero | cons a (w → h) ↦ suc h ]\n",
            "IndexEquationNotSolved: ⋯cannot solve the index equation `0` = `n`",
        ),
        (
            "a call of the function itself in a case is on no part of a pattern (`NotStructural`)",
            false,
            "count : ℕ → ℕ\ncount = elim [ zero ↦ zero | suc n ↦ suc (count n) ]\n",
            "NotStructural:",
        ),
        (
            "`fold 3 ≡ 9` by `refl` is refused",
            false,
            "fold : ℕ → ℕ\nfold m = let j = m in elim m [ zero ↦ zero | suc (k → hk) ↦ suc (hk + j) ]\n\nnine : fold 3 ≡ 9\nunfolding fold\nnine = refl\n",
            "TypeMismatch:",
        ),
        (
            "`ScrutineeInCase`",
            false,
            "fold : ℕ → ℕ\nfold m = elim m [ zero ↦ zero | suc (k → hk) ↦ suc (hk + m) ]\n",
            "ScrutineeInCase:",
        ),
        (
            "so it cannot be applied to `h` directly",
            false,
            "abbrev pp : (n : ℕ) → ¬ (n ≡ zero) → ℕ\npp n h = elim n [ zero ↦ λ k. absurd (k refl) | suc m ↦ λ k. m ] h\n",
            "CannotInfer:",
        ),
        (
            "One that binds the value does not serve",
            false,
            "abbrev hf : ℕ → ℕ\nhf zero = zero\nhf (suc n) = n\n\nabbrev hp : (n : ℕ) → ¬ (hf n ≡ zero) → ℕ\nhp n h =\n    let x : ℕ = hf n in\n    let e : hf n ≡ x = refl in\n    elim x [ zero ↦ absurd (h e) | suc m ↦ m ]\n",
            "Slip.antt:12:31: TypeMismatch: ⋯computed as far as they go, the two types are `Path ℕ (hf n) 0` (expected) and `Path ℕ (hf n) (hf n)` (found)",
        ),
        (
            "or a projection the type does not have",
            false,
            "abbrev fl : ℕ × ℕ × ℕ → ℕ\nfl t = t.1.0\n",
            "ExpectedRecord:",
        ),
        (
            "`RewriteNoOccurrence`",
            false,
            "abbrev rn : (n m : ℕ) → n ≡ m → zero ≡ zero\nrn n m p = rw p refl\n",
            "RewriteNoOccurrence:",
        ),
        (
            "`BoundaryMismatch`",
            false,
            "abbrev bm : zero ≡ suc zero\nbm = λ i. zero\n",
            "BoundaryMismatch:",
        ),
        // docs/primer-cubes.md
        (
            "there is no `∧`, `∨` or reversal on dimensions",
            false,
            "abbrev mm : (p : zero ≡ zero) → (i j : 𝕀) → ℕ\nmm p i j = p (i ∧ j)\n",
            "a dimension (`0`, `1` or an interval variable) is expected here",
        ),
        (
            "Each tube must start at the cap",
            false,
            "abbrev tb : (p : zero ≡ zero) → zero ≡ zero\ntb p = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. suc zero | i = 1 ↦ k. p k ]\n",
            "BoundaryMismatch: ⋯where `i = 0` this tube starts with",
        ),
        (
            "The family is a binder `(k. A)`, not a λ",
            false,
            "lf : (A : 𝕀 → Type 0) → A 0 → A 1\nlf A a = coe 0 1 (λ k. A k) a\n",
            "expected the line's dimension binder, `(i. A)`",
        ),
        (
            "but at a variable `A` it is not `a`",
            false,
            "abbrev st {ℓ} : {A : Type ℓ} (a : A) → coe 0 1 (_. A) a ≡ a\nst a = refl\n",
            "TypeMismatch:",
        ),
        (
            "at its ends it must compute to the clauses for the points",
            false,
            "data Ring : Type 0 where\n  here : Ring\n  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]\n\nabbrev bk : Ring → ℕ\nbk here = zero\nbk (round i) = suc zero\n",
            "BoundaryMismatch: ⋯on the face `i = 0` the case `bk (round i)` gives `1`, where `0` is wanted",
        ),
        (
            "all the dimensions of the path or square, or none (`ExpectedFunctionType`)",
            false,
            "sq : ℕ → (i j : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]\nsq zero i = λ j. zero\nsq (suc n) i = λ j. zero\n",
            "ExpectedFunctionType:",
        ),
        (
            "On the left each clause must itself meet the ends that the type states (`BoundaryMismatch` if not)",
            false,
            "tw : ℕ → zero ≡ zero\ntw zero i = zero\ntw (suc n) i = suc zero\n",
            "BoundaryMismatch: ⋯on the face `i = 0` the case `tw (suc n) i` gives `1`, where `0` is wanted (at type `ℕ`): the result type demands that value there",
        ),
        (
            "`(λ i. …) ≡ (λ i. …)` is refused (`ExpectedFunctionType`)",
            false,
            "abbrev sl : (p : zero ≡ zero) → (λ i. p i) ≡ (λ i. p i)\nsl p = refl\n",
            "ExpectedFunctionType:",
        ),
        (
            "of a data type that has a parameter is not read in this way (`CannotInfer`)",
            false,
            "data Glued (A : Type 0) : Type 0 where\n  at : A → Glued A\n  glued : (x y : A) → (i : 𝕀) → Glued A [ i = 0 ↦ at x | i = 1 ↦ at y ]\n\nabbrev rr : (x y : ℕ) → glued x y ≡ glued x y\nrr x y = refl\n",
            "CannotInfer:",
        ),
        (
            "tubes must agree where their faces overlap",
            false,
            "abbrev ov : (p : zero ≡ suc zero) → (i j : 𝕀) → ℕ\nov p = λ i j. hcom 0 1 zero [ i = 0 ↦ k. p k | j = 0 ↦ _. zero ]\n",
            "BoundaryMismatch:",
        ),
        (
            "voids the whole file",
            false,
            "ok : ℕ\nok = zero\n\np : ℕ × ℕ → ℕ\np t = record {}.0\n",
            "0 declaration(s) admitted, 0 rejected, 0 with holes; stopped before the end of the file",
        ),
        (
            "NotStructural",
            false,
            "abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = f (suc n)\n",
            "NotStructural:",
        ),
        (
            "NotExactSplit",
            false,
            "abbrev c : ℕ → ℕ → ℕ\nc zero = λ m. m\nc (suc n) m = n\n",
            "NotExactSplit:",
        ),
        (
            "MissingCases",
            false,
            "abbrev g : ℕ → ℕ\ng zero = zero\n",
            "MissingCases: ⋯write the clause `g (suc ",
        ),
        (
            "`Scope`",
            true,
            "from std.Nat use ℕ, zero\n\nabbrev pub s : ℕ\ns = suc zero\n",
            "add `from std.Nat use suc`, or add `suc` to a list of names from `std.Nat` that is there",
        ),
        (
            "`ConstructorOfWrongType` on `refl`",
            true,
            "from std.Path use ◌≡◌\nfrom std.Nat use ℕ, zero\n\nabbrev pub r : zero ≡ zero\nr = refl\n",
            "it is a constructor of `Prim.Id`",
        ),
        (
            "with the argument left out the call is refused",
            true,
            "from std.Nat use ℕ, zero, ◌+◌, zero-add\n\nabbrev pub z : (P : ℕ → Type 0) (n : ℕ) → P (zero + n) → P n\nz P n t = rw (← zero-add) t\n",
            "is a bare variable, which every part of the goal fits",
        ),
        (
            "DependsOnUnadmitted",
            false,
            "abbrev a : refl\na = zero\n\nabbrev b : ℕ\nb = a\n",
            "DependsOnUnadmitted: 1 declaration that depends on `a`",
        ),
        (
            "`n+n` is one name",
            false,
            "abbrev o : ℕ → ℕ\no n = n+n\n",
            "`n+n` is not in scope: it was read as one name",
        ),
        (
            "each part is itself a name",
            false,
            "abbrev x◌2 : ℕ\nx◌2 = zero\n",
            "the name `x◌2` has the part `2`, which is a numeral",
        ),
        (
            "places and parts alternate",
            false,
            "abbrev z : ℕ\nz = ◌\n",
            "`◌` is no operator's name",
        ),
        (
            "`_+_`, Agda's name of an operator: write `◌+◌`",
            true,
            "from std.Nat use ℕ, _+_\n\nabbrev z : Type 0\nz = ℕ\n",
            "`_+_`⋯`◌+◌`",
        ),
        (
            "`_+_`, Agda's name of an operator: write `◌+◌`",
            false,
            "infixl 6 _⊕_\n",
