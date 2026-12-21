




















































                "use sh.Data\nuse sh.Other\nuse sh.Values\nuse sh.Printed\n\nabbrev pub same : Id ({ty}) Values.{name} Printed.{name}\nsame = refl\n"
            "\nabbrev pub small : T ℕ\nsmall = fork (fork (tip zero) (tip zero)) (fork (tip zero) (tip zero))"
            "dash = dashed { -n = zero} { !k = m- } {«in» = zero} vnil (marked m-) vnil (node "
            "src/Same.antt",
            "src/Values.antt: big: printed as 10 definition(s); as a graph the value has 41 node(s)"
            && err.contains("its module is private to this file's module and the modules below it"),
            && err.ends_with("not printed [NotShared]\n"),
            &format!(
            ),
            .arg("--no-cache")
            .args(args)
            .current_dir(&self.dir)
            .env_remove("XDG_RUNTIME_DIR")
            .expect("antt runs");
            .output()
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
         abbrev first : {{A : Type 0}} → T A → ℕ\nfirst stub = zero\nfirst (tip a) = zero\nfirst (fork l r) = first l\n\nabbrev pub short : T (At t) → ℕ\nshort x = first x\n"
        "abbrev pub mine : lib.Give.M\nmine = lib.Give.one\n",
        "abbrev pub two : lib.Open.K.N\ntwo = lib.Open.K.s (lib.Open.K.s lib.Open.K.z)\n",
        "abbrev pub two : lib.Ren.M\ntwo = lib.Ren.ss (lib.Ren.ss lib.Ren.zz)\n",
        "abbrev pub two : lib.Ty.D\ntwo = lib.Ty.d\n",
        "antt-project.json",
        "data B : Type 0 where\n  t f : B\n\nabbrev x : B\nx = t\n",
        "from lib.Hid.K use N, z, s\n\nabbrev pub M : Type 0\nM = N\n\nabbrev pub one : M\none = s z\n",
        "from lib.Ty use N\n\nabbrev pub two : N\ntwo = N.s (N.s N.z)\n",
        "from sh.Data use At, T, Tree, fork, leaf, stub, suc, tip, zero, ℕ\nfrom sh.Values use grow\n\nabbrev pub t : Tree\nt = grow {seventeen} leaf\n\n\
        "lib/Give.antt",
        "lib/Hid/K.antt",
        "lib/Lib.antt",
        "lib/Ren.antt",
        "mod Sec\n\nabbrev pub two : sh.Values.Sec.W\ntwo = sh.Values.Sec.w\n",
        "mod Sec\npub from sh.Values.Sec use W, w\n\nabbrev pub two : W\ntwo = w\n",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data D : Type 0 where\n  below : D\n\nabbrev pub d : D\nd = below\n",
        "pub data W : Type 0 where\n  w : W\n",
        "pub from lib.Hid.K use N as M, z as zz, s as ss\n",
        "pub mod Open\npub mod Ty\npub mod Ren\npub mod Give\nmod Hid\n",
        "src/Far.antt",
        "src/Values.antt",
        "src/Values.antt",
        "src/Values.antt",
        "src/Values.antt",
        "src/Values.antt",
        "src/Values.antt",
        "src/Values/Sec.antt",
        "{beginning}"
        "{err}"
        "{err}"
        "{err}"
        "{err}"
        "{err}"
        "{err}"
        "{out}{err}"
        "{text}"
        "{text}"
        "{text}"
        "{text}"
        "{text}"
        "{text}"
        "{text}"
        "{text}"
        "{text}"
        &alone,
        (
        )
        ),
        ),
        ),
        );
        .filter(|l| l.starts_with("abbrev large·") && l.ends_with(" : T ℕ"));
        .lines()
        assert_eq!(code, 0, "{name}: the printed text:\n{text}\n{out}{err}");
        assert_eq!(code, 0, "{name}: {err}");
        code == 0 && out.ends_with("\nmine = Ren.ss Ren.zz\n"),
        common::write(self.dir.join(file), text).expect("write");
        err.contains(
        err.contains("`sh.Data.Hidden` is private to its module (it is not marked `pub`)"),
        err.contains("antt found no way to write `lib.Hid.K."),
        err.contains("antt found no way to write `sh.Values.Sec.")
        err.contains("no admitted definition named `nothing`"),
        err.contains("the text would have over 5 million nodes (the value has 42 as a graph)")
        let (code, out, err) = self.antt(&["check", "src/Same.antt"]);
        let (code, text, err) = self.antt(&["nf", "--shared", "src/Values.antt", name]);
        let _ = std::fs::remove_dir_all(&self.dir);
        let dir = std::env::temp_dir().join(format!("antt-nf-shared-{tag}-{}", common::unique()));
        let out = Command::new(common::antt_program())
        let p = Project { dir };
        p
        p.write("antt-project.json", "{ \"name\": \"sh\" }\n");
        p.write("src/Data.antt", DATA);
        p.write("src/Other.antt", OTHER);
        p.write("src/Values.antt", VALUES);
        r#"{ "name": "sh", "mounts": { "lib": "lib" } }"#,
        self.write(
        self.write("src/Printed.antt", &text);
        shown.len() == 4096 && whole.starts_with(shown),
        std::env::temp_dir().join(format!("antt-nf-shared-alone-{}.antt", std::process::id()));
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        text
        text.contains(
        text.contains(
        text.contains("\nabbrev pub big : Tree\nbig = node (node (node (node big·37 big·37) "),
        text.contains("\nabbrev pub boxed : Bx {A = ℕ} (suc zero)\nboxed = bx\n"),
        text.contains("\nabbrev pub placed : At placed·41\nplaced = at placed·41\n"),
        text.contains("one = sized {n = suc zero} (vcons {n = zero} zero vnil) (node "),
        text.starts_with("from lib.Ty use N\n") && text.ends_with("\ntwo = N.s (N.s N.z)\n"),
        text.starts_with("use lib.Ren\n") && text.ends_with("\ntwo = Ren.ss (Ren.ss Ren.zz)\n"),
        text.starts_with("use sh.Data\nfrom sh.Data use Tree, node\n"),
        |lhs: &str, tree: &str| format!("f {lhs} = h\n  where\n    h : Tree\n    h = {tree}\n");
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .expect("write");
    // (`leaf` is declared twice, so it is written `Data.leaf`)
    // (`sh.Values` itself sees its `mod Sec`, which is not `pub`. A module beside it does not, but can take from it what it passes on.)
    // (a constructor that is spelled like a definition derived for its type is written behind the type like any other)
    // (depths 3, 7, … 39)
    // (only the data type is passed on: a constructor is written behind it)
    // (passed on under other names: each is written behind a qualifier for the module that passes it on)
    // a file that no project makes a module is not checked at all
    // the same where the value's own type has a parameter
    /// has antt check that `Printed.name` is `Values.name`, at `ty`, by `refl`. Gives back the text.
    /// Prints `name` of `Values` with its sharing, puts the text beside it as the module `Printed`, and
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(code == 0 && short.len() < 200, "{short}{err}");
    assert!(code == 0 && text.contains("word = \"ab\""), "{text}{err}");
    assert!(code == 0 && text.contains(says), "{text}{err}");
    assert!(code == 1 && err.contains("it holds a stuck term"), "{err}");
    assert!(err.contains(":1:1: NoModule: "), "{err}");
    assert!(err.contains("`--whole` prints all of it"), "{err}");
    assert!(err.contains("it holds a function or a path"), "{err}");
    assert!(p.round_trip("big", "Data.Tree").contains("big··37"));
    assert!(text.contains("from sh.Other use Twig, twig"), "{text}");
    assert!(text.contains("twig Other.leaf Other.leaf"), "{text}");
    assert!(text.ends_with("\ntwo = D.below\n"), "{text}");
    assert!(text.ends_with(wanted), "{text}");
    assert!(text.len() < 4_000, "{text}");
    assert!(text.len() < 4_000, "{text}");
    assert!(text.len() < 4_000, "{text}");
    assert!(text.starts_with("from lib.Open.K use N, s, z\n"), "{text}");
    assert!(text.starts_with("from sh.Values use W, w\n"), "{text}");
    assert!(text.starts_with("use sh.Other\n"), "{text}");
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert_eq!((code, whole.matches("leaf").count()), (0, 1 << 17), "{err}");
    assert_eq!(code, 0, "{err}");
    assert_eq!(code, 0, "{err}");
    assert_eq!(code, 0, "{text}\n{out}{err}");
    assert_eq!(code, 0, "{text}\n{out}{err}");
    assert_eq!(code, 0, "{text}\n{out}{err}");
    assert_eq!(code, 2, "{err}");
    assert_eq!(code, 3, "as a tree it is beyond printing: {err}");
    assert_eq!(code, 3, "{err}");
    assert_eq!(named.count(), 10, "{text}");
    assert_eq!(named.count(), 9, "{text}");
    common::write(
    dir: PathBuf,
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Project {
    fn round_trip(&self, name: &str, ty: &str) -> String {
    fn write(&self, file: &str, text: &str) {
    let (_, _, err) = p.antt(&["nf", "--shared", "src/Values.antt", "big"]);
    let (code, _, err) = p.antt(&["nf", "--shared", "src/Stuck.antt", "above"]);
    let (code, _, err) = p.antt(&["nf", "--shared", "src/Values.antt", "nothing"]);
    let (code, _, err) = p.antt(&["nf", "src/Values.antt", "big"]);
    let (code, beginning, err) = p.antt(&["nf", "src/Long.antt", "t"]);
    let (code, out, err) = p.antt(&["check", "src/Printed.antt"]);
    let (code, out, err) = p.antt(&["check", "src/Printed.antt"]);
    let (code, out, err) = p.antt(&["check", "src/Printed.antt"]);
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Data.antt", "hidden"]);
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Far.antt", "mine"]);
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Far.antt", "mine"]);
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Values.antt", "function"]);
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Values.antt", "twice"]);
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Values.antt", "two"]);
    let (code, out, err) = p.antt(&["nf", "--shared", outside.to_str().expect("utf-8"), "x"]);
    let (code, short, err) = p.antt(&["nf", "src/Long.antt", "short"]);
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "f.@where.h.@again-2"]);
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "two"]);
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "v"]);
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "word"]);
    let (code, whole, err) = p.antt(&["nf", "--whole", "src/Long.antt", "t"]);
    let (first, second) = (clause("zero", "leaf"), clause("(suc n)", "node leaf leaf"));
    let _ = common::remove_file(&outside);
    let alone = p.dir.join("Alone.antt");
    let clause =
    let data = "pub data sh : Type 0 where\n  x : sh\n  ◌x◌ : sh → sh → sh\n";
    let head = "from sh.Data use ℕ, zero, suc, Tree, leaf, node\n\nabbrev pub f : ℕ → Tree\n";
    let named = (text.lines()).filter(|l| l.starts_with("abbrev big·") && l.ends_with(" : Tree"));
    let named = text
    let outside =
    let p = Project::new("big");
    let p = Project::new("cut");
    let p = Project::new("dashed");
    let p = Project::new("implicit");
    let p = Project::new("index");
    let p = Project::new("made");
    let p = Project::new("numbered");
    let p = Project::new("numbers");
    let p = Project::new("parameters");
    let p = Project::new("part");
    let p = Project::new("refused");
    let p = Project::new("through");
    let p = Project::new("too-large");
    let p = Project::new("twice");
    let p = Project::new("type");
    let project = "{ \"name\": \"sh\", \"native-extensions\": [\"nat\", \"char\", \"string\"] }\n";
    let says = "two : Vec 2\ntwo = more {n = 1} 5 (more {n = 0} 0 end)\n";
    let seventeen = format!("{}zero{}", "(suc ".repeat(17), ")".repeat(17));
    let shown = beginning.trim_end().strip_suffix('…').expect("a mark");
    let stuck = "from Prim.Native.Nat use ℕ, suc\n\naxiom given : ℕ\n\nabove : ℕ\nabove = suc (suc given)\n";
    let text = format!(
    let text = p.round_trip("big", "Data.Tree");
    let text = p.round_trip("boxed", "Data.Bx (Data.suc Data.zero)");
    let text = p.round_trip("dash", "Data.Dashed");
    let text = p.round_trip("indexed", "Data.Ix Values.large");
    let text = p.round_trip("large", "Data.T Data.ℕ");
    let text = p.round_trip("one", "Data.Sized");
    let text = p.round_trip("placed", "Data.At Values.big");
    let text = p.round_trip("small", "Data.T Data.ℕ");
    let text = p.round_trip("twigs", "Other.Twig");
    let text = p.round_trip("two", "lib.Open.K.N");
    let text = p.round_trip("two", "lib.Ren.M");
    let text = p.round_trip("two", "lib.Ty.D");
    let text = p.round_trip("two", "lib.Ty.N");
    let text = p.round_trip("two", "Values.W");
    let value = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌
    let value = "use sh.Part\n\nabbrev pub v : Part.sh\nv = Part.◌x◌ Part.x Part.x\n";
    let wanted = "\nabbrev pub shared : Tree\nshared = node leaf leaf\n";
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write("antt-project.json", project);
    p.write("lib/antt-project.json", r#"{ "name": "lib", "src": "." }"#);
    p.write("lib/Hid.antt", "pub mod K\n");
    p.write("lib/Open.antt", "");
    p.write("lib/Open.antt", "pub use lib.Hid.K\n");
    p.write("lib/Ren.antt", "");
    p.write("lib/Ren.antt", "");
    p.write("lib/Ty.antt", "pub from lib.Hid.K use D, d\n");
    p.write("lib/Ty.antt", "pub from lib.Hid.K use N, D, d\n");
    p.write("src/Long.antt", &text);
    p.write("src/Other.antt", &format!("{OTHER}  big·37 : Twig\n"));
    p.write("src/Part.antt", data);
    p.write("src/Printed.antt", &text);
    p.write("src/Printed.antt", &text);
    p.write("src/Printed.antt", &text);
    p.write("src/Stuck.antt", stuck);
    p.write("src/Two.antt", &format!("{head}{first}{second}"));
    p.write("src/Two.antt", value);
    p.write("src/Two.antt", value);
    std::fs::create_dir_all(p.dir.join("lib/Hid")).expect("mkdir");
    std::fs::create_dir_all(p.dir.join("src/Values")).expect("mkdir");
    std::fs::rename(&alone, &outside).expect("move");
    ten+ : ℕ → ℕ
    ten+ n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
    }
    }
    }
    }
    }
  at : (t : Tree) → At t
  both : T ℕ → T Tree → Both
  bx : Bx a
  dashed : { -n : ℕ } { !k : Mark } { «in» : ℕ } → Vecℕ -n → Marked !k → Vecℕ «in» → Tree → Dashed
  fork : T A → T A → T A
  hid : Hidden
  ix : (t : T ℕ) → Ix t
  leaf : Tree
  leaf : Twig
  m- : Mark
  marked : (k : Mark) → Marked k
  node : Tree → Tree → Tree
  sized : {n : ℕ} → Vecℕ n → Tree → Sized
  stub : T A
  suc : ℕ → ℕ
  tip : A → T A
  twig : Twig → Twig → Twig
  vcons : {n : ℕ} → ℕ → Vecℕ n → Vecℕ (suc n)
  vnil : Vecℕ zero
  where
  zero : ℕ
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt nf --shared FILE NAME`: a closed value of first-order data printed as a module of definitions
//! only text, so each test hands the text back to antt: it must check, and `refl` must prove it equal
//! that keeps the sharing the value has in memory (`crates/antt-elab/src/shared.rs`). What it prints is
//! to the definition that it was printed from.
/// 2⁴¹ nodes as a tree, 41 as a graph. `antt nf` cannot print it, and `--shared` prints a definition at
/// `leaf` is declared twice in what the session holds, so it is written after its module's name, which a `use` line
/// `pub` in `lib`, and `lib.Open` passes that module on. `Far` reaches no module that does. Its text goes by the modules of `lib` all the same, and is refused once none passes the items on.
/// `{-` opens a block comment and `{!` a probe, `-}` closes a comment, and a name may begin or end so: a space keeps the brace from it.
/// A `use` line names its module as a new module beside the checked file can write it. No path leads from `sh` to `lib.Hid.K`, since `mod Hid` is not
/// A name that is a part of an operator's is written after its module's, and a library that a name of the text hides behind `package`.
/// A native number or text is printed as a literal, however it was made: in a value, and in the type of one.
/// A second `leaf`, so that the bare name says too little.
/// A value of a type with parameters gets a definition too, at its type as the walk found it.
/// A value that stands in a type is defined like any other, and the signature names it.
/// brings; `twig` is not.
/// Equal values are one node. One that is met at two types has no one type, so it gets no definition;
/// every fourth depth: there a name saves 30 written nodes, and one depth lower it would save 14.
/// No text can declare a name that ends in a segment which antt made, so such a definition's value is printed under another.
/// Of a normal form over 1 MiB a beginning is printed, with exit status 3, and `--whole` prints all of it. A short print stays whole, though it leaves out as much.
/// The definitions that the text makes keep off a constructor's name.
/// The root's type is written from its value: an implicit argument by its name, and the module of
/// Unspaced, the printed text did not read back. And a name that is a word of the language is written escaped.
/// whatever stands in it imported.
/// where the sharing lies in such nodes, the text is refused and not written.
abbrev hidden : Hidden
abbrev pub big : Tree
abbrev pub boxed : Bx (suc zero)
abbrev pub dash : Dashed
abbrev pub forty : ℕ
abbrev pub function : ℕ → ℕ
abbrev pub grow : ℕ → Tree → Tree
abbrev pub growᴾ : (A : Type 0) → ℕ → T A → T A
abbrev pub growᵀ : ℕ → T ℕ → T ℕ
abbrev pub growᵗ : ℕ → Twig → Twig
abbrev pub indexed : Ix large
abbrev pub large : T ℕ
abbrev pub one : Sized
abbrev pub placed : At big
abbrev pub small : T ℕ
abbrev pub twice : Both
abbrev pub twigs : Twig
abbrev pub two : Vec (suc (suc zero))\ntwo = more (suc (2 + 2)) (more zero end)\n
abbrev pub word : String\nword = char 97 tt ∷ char 98 tt ∷ []\n";
big = grow forty leaf
boxed = bx
const DATA: &str = "\
const OTHER: &str = "\
const VALUES: &str = "\
dash = dashed vnil (marked m-) vnil big
data Hidden : Type 0 where
fn a_brace_is_kept_from_an_implicit_fields_name_and_from_a_value_that_ends_with_a_dash() {
fn a_large_value_in_the_type_is_named_there() {
fn a_long_normal_form_is_cut_unless_all_of_it_is_asked_for() {
fn a_made_name_keeps_off_a_declared_one() {
fn a_name_is_kept_from_an_operators_part_and_a_library_from_a_name() {
fn a_name_that_is_declared_twice_is_written_after_its_module() {
fn a_native_number_or_text_is_a_literal() {
fn a_text_that_would_be_too_large_is_refused() {
fn a_use_line_names_its_module_as_a_module_beside_the_file_can_write_it() {
fn a_value_of_a_type_with_parameters_is_defined_at_its_type() {
fn a_value_that_is_small_only_as_a_graph_is_printed_and_is_the_value() {
fn an_implicit_field_is_written_by_its_name() {
fn the_type_is_written_so_that_it_reads_back() {
fn the_value_of_a_definition_that_antt_numbered_is_called_shared() {
fn what_is_no_first_order_data_is_refused_in_words() {
forty = ten+ (ten+ (ten+ (ten+ zero)))
from Prim.Native.Char use char\nfrom Prim.Native.String use String, [], ◌∷◌\n
from sh.Data use ℕ, zero, suc, Tree, leaf, node, Vecℕ, vnil, vcons, Sized, sized, T, stub, tip, fork, Both, both, Ix, ix, At, at, Bx, bx, forty, m-, marked, Dashed, dashed
from sh.Other use Twig, twig
function = λ n. suc n
grow (suc n) t = grow n (node t t)
grow zero t = t
growᴾ A (suc n) t = growᴾ A n (fork t t)
growᴾ A zero t = t
growᵀ (suc n) t = growᵀ n (fork t t)
growᵀ zero t = t
growᵗ (suc n) t = growᵗ n (twig t t)
growᵗ zero t = t
hidden = hid
impl Drop for Project {
impl Project {
indexed = ix large
large = growᵀ forty (tip zero)
mod common;
one = sized (vcons zero vnil) big
placed = at big
pub data At : Tree → Type 0 where
pub data Both : Type 0 where
pub data Bx {A : Type 0} (a : A) : Type 0 where
pub data Dashed : Type 0 where
pub data Ix : T ℕ → Type 0 where
pub data Mark : Type 0 where
pub data Marked : Mark → Type 0 where
pub data Sized : Type 0 where
pub data T (A : Type 0) : Type 0 where
pub data Tree : Type 0 where
pub data Twig : Type 0 where
pub data Vec : ℕ → Type 0 where\n  end : Vec zero\n  more : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n
pub data Vecℕ : ℕ → Type 0 where
pub data ℕ : Type 0 where
small = growᵀ (suc (suc zero)) (tip zero)
struct Project {
twice = both (growᴾ ℕ forty stub) (growᴾ Tree forty stub)
twigs = growᵗ forty Other.leaf
use sh.Other
use std::path::PathBuf;
use std::process::Command;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
