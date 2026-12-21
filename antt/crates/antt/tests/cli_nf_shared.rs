// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt nf --shared FILE NAME`: a closed value of first-order data printed as a module of definitions
//! that keeps the sharing the value has in memory (`crates/antt-elab/src/shared.rs`). What it prints is
//! only text, so each test hands the text back to antt: it must check, and `refl` must prove it equal
//! to the definition that it was printed from.

mod common;

use std::path::PathBuf;
use std::process::Command;

struct Project {
    dir: PathBuf,
}

const DATA: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree

pub data Vecℕ : ℕ → Type 0 where
  vnil : Vecℕ zero
  vcons : {n : ℕ} → ℕ → Vecℕ n → Vecℕ (suc n)

pub data Sized : Type 0 where
  sized : {n : ℕ} → Vecℕ n → Tree → Sized

pub data Mark : Type 0 where
  m- : Mark

pub data Marked : Mark → Type 0 where
  marked : (k : Mark) → Marked k

pub data Dashed : Type 0 where
  dashed : { -n : ℕ } { !k : Mark } { «in» : ℕ } → Vecℕ -n → Marked !k → Vecℕ «in» → Tree → Dashed

pub data T (A : Type 0) : Type 0 where
  stub : T A
  tip : A → T A
  fork : T A → T A → T A

pub data Both : Type 0 where
  both : T ℕ → T Tree → Both

pub data Ix : T ℕ → Type 0 where
  ix : (t : T ℕ) → Ix t

pub data At : Tree → Type 0 where
  at : (t : Tree) → At t

pub data Bx {A : Type 0} (a : A) : Type 0 where
  bx : Bx a

data Hidden : Type 0 where
  hid : Hidden

abbrev hidden : Hidden
hidden = hid

abbrev pub forty : ℕ
forty = ten+ (ten+ (ten+ (ten+ zero)))
  where
    ten+ : ℕ → ℕ
    ten+ n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
";

/// A second `leaf`, so that the bare name says too little.
const OTHER: &str = "\
pub data Twig : Type 0 where
  leaf : Twig
  twig : Twig → Twig → Twig
";

const VALUES: &str = "\
from sh.Data use ℕ, zero, suc, Tree, leaf, node, Vecℕ, vnil, vcons, Sized, sized, T, stub, tip, fork, Both, both, Ix, ix, At, at, Bx, bx, forty, m-, marked, Dashed, dashed
use sh.Other
from sh.Other use Twig, twig

abbrev pub grow : ℕ → Tree → Tree
grow zero t = t
grow (suc n) t = grow n (node t t)

abbrev pub big : Tree
big = grow forty leaf

abbrev pub one : Sized
one = sized (vcons zero vnil) big

abbrev pub dash : Dashed
dash = dashed vnil (marked m-) vnil big

abbrev pub growᵗ : ℕ → Twig → Twig
growᵗ zero t = t
growᵗ (suc n) t = growᵗ n (twig t t)

abbrev pub twigs : Twig
twigs = growᵗ forty Other.leaf

abbrev pub growᵀ : ℕ → T ℕ → T ℕ
growᵀ zero t = t
growᵀ (suc n) t = growᵀ n (fork t t)

abbrev pub small : T ℕ
small = growᵀ (suc (suc zero)) (tip zero)

abbrev pub large : T ℕ
large = growᵀ forty (tip zero)

abbrev pub indexed : Ix large
indexed = ix large

abbrev pub growᴾ : (A : Type 0) → ℕ → T A → T A
growᴾ A zero t = t
growᴾ A (suc n) t = growᴾ A n (fork t t)

abbrev pub twice : Both
twice = both (growᴾ ℕ forty stub) (growᴾ Tree forty stub)

abbrev pub placed : At big
placed = at big

abbrev pub boxed : Bx (suc zero)
boxed = bx

abbrev pub function : ℕ → ℕ
function = λ n. suc n
";

impl Project {
    fn new(tag: &str) -> Project {
        let dir = std::env::temp_dir().join(format!("antt-nf-shared-{tag}-{}", common::unique()));
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        let p = Project { dir };
        p.write("antt-project.json", "{ \"name\": \"sh\" }\n");
        p.write("src/Data.antt", DATA);
        p.write("src/Other.antt", OTHER);
        p.write("src/Values.antt", VALUES);
        p
    }
    fn write(&self, file: &str, text: &str) {
        common::write(self.dir.join(file), text).expect("write");
    }
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(common::antt_program())
            .args(args)
            .arg("--no-cache")
            .current_dir(&self.dir)
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    /// Prints `name` of `Values` with its sharing, puts the text beside it as the module `Printed`, and
    /// has antt check that `Printed.name` is `Values.name`, at `ty`, by `refl`. Gives back the text.
    fn round_trip(&self, name: &str, ty: &str) -> String {
        let (code, text, err) = self.antt(&["nf", "--shared", "src/Values.antt", name]);
        assert_eq!(code, 0, "{name}: {err}");
        self.write("src/Printed.antt", &text);
        self.write(
            "src/Same.antt",
            &format!(
                "use sh.Data\nuse sh.Other\nuse sh.Values\nuse sh.Printed\n\nabbrev pub same : Id ({ty}) Values.{name} Printed.{name}\nsame = refl\n"
            ),
        );
        let (code, out, err) = self.antt(&["check", "src/Same.antt"]);
        assert_eq!(code, 0, "{name}: the printed text:\n{text}\n{out}{err}");
        text
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// 2⁴¹ nodes as a tree, 41 as a graph. `antt nf` cannot print it, and `--shared` prints a definition at
/// every fourth depth: there a name saves 30 written nodes, and one depth lower it would save 14.
#[test]
fn a_value_that_is_small_only_as_a_graph_is_printed_and_is_the_value() {
    let p = Project::new("big");
    let (code, _, err) = p.antt(&["nf", "src/Values.antt", "big"]);
    assert_eq!(code, 3, "as a tree it is beyond printing: {err}");
    let text = p.round_trip("big", "Data.Tree");
    assert!(text.len() < 4_000, "{text}");
    // (`leaf` is declared twice, so it is written `Data.leaf`)
    assert!(
        text.starts_with("use sh.Data\nfrom sh.Data use Tree, node\n"),
        "{text}"
    );
    let named = (text.lines()).filter(|l| l.starts_with("abbrev big·") && l.ends_with(" : Tree"));
    assert_eq!(named.count(), 9, "{text}");
    assert!(
        text.contains("\nabbrev pub big : Tree\nbig = node (node (node (node big·37 big·37) "),
        "{text}"
    );
    let (_, _, err) = p.antt(&["nf", "--shared", "src/Values.antt", "big"]);
    assert!(
        err.contains(
            "src/Values.antt: big: printed as 10 definition(s); as a graph the value has 41 node(s)"
        ),
        "{err}"
    );
}

/// Of a normal form over 1 MiB a beginning is printed, with exit status 3, and `--whole` prints all of it. A short print stays whole, though it leaves out as much.
#[test]
fn a_long_normal_form_is_cut_unless_all_of_it_is_asked_for() {
    let p = Project::new("cut");
    let seventeen = format!("{}zero{}", "(suc ".repeat(17), ")".repeat(17));
    let text = format!(
        "from sh.Data use At, T, Tree, fork, leaf, stub, suc, tip, zero, ℕ\nfrom sh.Values use grow\n\nabbrev pub t : Tree\nt = grow {seventeen} leaf\n\n\
         abbrev first : {{A : Type 0}} → T A → ℕ\nfirst stub = zero\nfirst (tip a) = zero\nfirst (fork l r) = first l\n\nabbrev pub short : T (At t) → ℕ\nshort x = first x\n"
    );
    p.write("src/Long.antt", &text);
    let (code, short, err) = p.antt(&["nf", "src/Long.antt", "short"]);
    assert!(code == 0 && short.len() < 200, "{short}{err}");
    let (code, beginning, err) = p.antt(&["nf", "src/Long.antt", "t"]);
    assert_eq!(code, 3, "{err}");
    assert!(err.contains("`--whole` prints all of it"), "{err}");
    let (code, whole, err) = p.antt(&["nf", "--whole", "src/Long.antt", "t"]);
    assert_eq!((code, whole.matches("leaf").count()), (0, 1 << 17), "{err}");
    let shown = beginning.trim_end().strip_suffix('…').expect("a mark");
    assert!(
        shown.len() == 4096 && whole.starts_with(shown),
        "{beginning}"
    );
}

#[test]
fn an_implicit_field_is_written_by_its_name() {
    let p = Project::new("implicit");
    let text = p.round_trip("one", "Data.Sized");
    assert!(
        text.contains("one = sized {n = suc zero} (vcons {n = zero} zero vnil) (node "),
        "{text}"
    );
}

/// `{-` opens a block comment and `{!` a probe, `-}` closes a comment, and a name may begin or end so: a space keeps the brace from it.
/// Unspaced, the printed text did not read back. And a name that is a word of the language is written escaped.
#[test]
fn a_brace_is_kept_from_an_implicit_fields_name_and_from_a_value_that_ends_with_a_dash() {
    let p = Project::new("dashed");
    let text = p.round_trip("dash", "Data.Dashed");
    assert!(
        text.contains(
            "dash = dashed { -n = zero} { !k = m- } {«in» = zero} vnil (marked m-) vnil (node "
        ),
        "{text}"
    );
}

/// `leaf` is declared twice in what the session holds, so it is written after its module's name, which a `use` line
/// brings; `twig` is not.
#[test]
fn a_name_that_is_declared_twice_is_written_after_its_module() {
    let p = Project::new("twice");
    let text = p.round_trip("twigs", "Other.Twig");
    assert!(text.contains("twig Other.leaf Other.leaf"), "{text}");
    assert!(text.starts_with("use sh.Other\n"), "{text}");
