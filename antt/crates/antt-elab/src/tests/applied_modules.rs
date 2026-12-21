// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file's `mod … where` line, and `use` lines that apply a module.

use super::nm;
use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, Stretch,
    WithPlugins,
};
use crate::session::entry::{GuestScope, GuestUse, LeafForm, UseLine};
use crate::session::{
    CheckOptions, Checked, Child, MemoryModules, Status, check_with, print_modules,
};
use crate::span::Span;
use std::sync::Arc;

const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {a} : {A : Type a} → A → A → Type a\n◌≡◌ {A = A} x y = Path A x y\n\nabbrev pub refl {a} : {A : Type a} → {x : A} → x ≡ x\nrefl {x = x} = λ i. x\n\npub record Some : Type 0 where\n  pub n : ℕ\n";
/// `Holds` and `holds` show their level nowhere. `count` is shut, and `count-zero` is all that is known of it.
const OWN: &str = "mod Own {ℓ} where\nfrom lib.Base use ℕ, zero, ◌≡◌, refl, Some\n\ninstance pub some : Some\nsome = record { n = zero }\n\npub data Fml : Type (ℓ + 1) where\n  emp : Fml\n  all : (A : Type ℓ) → (A → Fml) → Fml\n  sep : Fml → Fml → Fml\n\ninfixl 6 ◌∗◌\nabbrev pub ◌∗◌ : Fml → Fml → Fml\na ∗ b = sep a b\n\nabbrev pub at {κ} : Type κ → Fml → Type κ\nat A f = A\n\npub record Box : Type (ℓ + 1) where\n  pub it : Fml\n\npub Holds : Type 0\nHolds = ℕ\n\npub holds : Holds\nunfolding Holds\nholds = zero\n\npub count : ℕ\ncount = zero\n\npub count-zero : count ≡ zero\nunfolding count\ncount-zero = refl\n\npub ruleset counts = count-zero\n";
const FACE: &str = "mod Face {κ} where\npub from lib.Own {κ} use Fml, Holds, holds\npub from lib.Own {κ + 1} use Holds as HoldsUp, count, counts\npub use lib.Own {κ + 1} as Up\n";
const FAR: &str =
    "mod Far {κ} where\npub use lib.Face {κ + 1} as Up\npub use lib.Face {κ} as Same\n";
const PATHS: &str = "mod Paths {k} where\n\nabbrev pub P : {A : Type k} → A → A → Type k\nP {A = A} x y = Path A x y\n";
const MON: &str = "from lib.Base use ℕ, zero, ◌≡◌, refl\n\npub record Mon {ℓ} (A : Type ℓ) : Type ℓ where\n  pub e : A\n  pub op : A → A → A\n  pub left : (x : A) → op e x ≡ x\n\nabbrev pub nat : Mon ℕ\nnat = record { e = zero; op = λ a b. b; left = λ x. refl }\n\npub other {ℓ} : {A : Type ℓ} → Mon A → Mon A\nother m = m\n";
const PROPS: &str = "from lib.Base use ◌≡◌, Some, zero\nfrom lib.Mon use Mon\nmod Props {ℓ} {A : Type ℓ} (M : Mon A) where\n\ninfixl 7 ◌·◌\npub ◌·◌ : A → A → A\nx · y = M.op x y\n\npub ε : A\nε = M.e\n\npub ε-left : (x : A) → ε · x ≡ x\nunfolding ◌·◌ ε\nε-left x = M.left x\n\npub data W : Type ℓ where\n  w : A → W\n\npub record R : Type ℓ where\n  pub it : A\n\nabbrev pub twice {κ} : {B : Type κ} → B → A → A\ntwice b x = x · x\n\ninstance pub any : Some\nany = record { n = zero }\n\npub ruleset laws = ε-left\n";
const NOTE: &str = "from lib.Mon use Mon, other\nmod Note {k} {Y : Type k} (T : Mon Y) where\npub from lib.Props (other T) use ε, ε-left, laws, ◌·◌ as ◌⋆◌\npub use lib.Props T as P\n\ninfixr 3 ◌⋆◌\n";
const SETS: &str = "mod Sets {κ} where\nfrom lib.Own {κ + 1} use count-zero\nuse lib.Own {3} as T\n\npub ruleset up = count-zero\n\npub ruleset three = T.count-zero\n";

fn run(entry: &str) -> Checked {
    run_for(entry, false)
}

fn modules() -> Vec<(&'static str, &'static str)> {
    vec![
        ("lib.Base", BASE),
        (
            "lib.False",
            "from lib.Base use ℕ\nmod False (j : ℕ) where\n\nabbrev pub ⊥ : Type 0\n⊥ = ℕ\n",
        ),
        ("lib.Own", OWN),
        ("lib.Face", FACE),
        ("lib.Far", FAR),
        ("lib.Paths", PATHS),
        ("lib.Sets", SETS),
        (
            "lib.Inst",
            "from lib.Base use Some\nmod Inst ⦃c : Some⦄ (A : Type 0) where\n\npub T : Type 0\nT = A\n",
        ),
        (
            "lib.App.Over",
            "from lib.Base use ℕ\npub use lib.Base as N\nmod Over (j : ℕ) where\npub from lib.First j j use first\n\npub f : ℕ\nf = j\n\npub data D : Type 0 where\n  d : D\n",
        ),
        (
            "lib.Zero",
            "from lib.Base use zero\npub from lib.First zero zero use first\n",
        ),
        (
            "lib.Both",
            "from lib.Base use ℕ\nmod Both (j : ℕ) where\npub from lib.First j j use first\npub use lib.First j j as Q\n",
        ),
        (
            "lib.Shut",
            "from lib.Base use ℕ\nmod In\nmod Shut (j : ℕ) where\npub from In j use T, t, U\nunfoldable pub from In j use v\n",
        ),
        (
            "lib.Shut.In",
            "from lib.Base use ℕ\nmod In (j : ℕ) where\n\npub data T : Type 0 where\n  mk : T\n\nabbrev pub t : T\nt = mk\n\npub data U : Type 0 where\n  up : ℕ → U\n\nunfoldable pub v : ℕ\nv = j\n",
        ),
        (
            "lib.Hid",
            "from lib.Base use ℕ, suc\nmod In\nmod Hid {k} (j : ℕ) where\npub from In {k + 1} (suc j) use L, [], ◌∷◌, len, f, K, k, Law\n",
        ),
        (
            "lib.Hid.In",
            "from lib.Base use ℕ, zero, suc, ◌≡◌\nmod In {l} (j : ℕ) where\n\ninfixr 5 ◌∷◌\npub data L : Type l where\n  [] : L\n  ◌∷◌ : ℕ → L → L\n\nabbrev pub len : L → ℕ\nlen [] = j\nlen (_ ∷ xs) = suc (len xs)\n\npub f : L → L\nf xs = xs\n\nabbrev pub K : ℕ → ℕ → ℕ\nK x y = x\n\npub k : ℕ\nk = j\n\nabbrev pub Law : Type 0\nLaw = K zero k ≡ zero\n",
        ),
        (
            "lib.Veil",
            "mod In\nmod Veil {k} where\npub from In {k + 1} use T\npub from In {k + 2} use S as Up\npub from In {0} use S as Zero\n",
        ),
        (
            "lib.Veil.In",
            "mod In {l} where\n\npub data T : Type l where\n  mk : T\n\npub data S : Type l where\n  s : S\n",
        ),
        (
            "lib.Over",
            "from lib.Base use ℕ, zero\nmod Over {k} where\nuse lib.Veil {k} as V\n\npub t : V.T\nt = V.T.mk\n\npub asks : (V.T → V.T.Below (λ _. ℕ) V.T.mk → V.Up → V.Zero → ℕ) → ℕ\nasks _ = zero\n",
        ),
        (
            "lib.One",
            "from lib.Base use ℕ, zero\n\npub one : ℕ\none = zero\n",
        ),
        ("lib.Pass", "mod Pass {k} where\npub from lib.One use one\n"),
        ("lib.Via", "mod Via {k} where\npub use lib.Pass {k} as P\n"),
        (
            "lib.Rows",
            "mod Rows {k} where\npub use lib.Boxed {k + 1} as Up\n",
        ),
        (
            "lib.Plain",
            "from lib.Mon use nat\npub use lib.Zero as Z\npub use lib.Props nat as N\n",
        ),
        (
            "lib.Boxed",
            "mod Boxed {k} where\npub use lib.At (Type k) as A\n",
        ),
        (
            "lib.At",
            "mod At {k} (A : Type k) where\n\npub it : Type k\nit = A\n",
        ),
        (
            "lib.Laws",
            "mod Laws {k} where\nfrom lib.Base use ℕ, zero, ◌≡◌, refl\nfrom lib.Own {0} use count, count-zero\n\npub none : count ≡ zero\nnone = count-zero\n\npub it {j} : {A : Type j} → A → A\nit x = x\n\npub is {j} : {A : Type j} (x : A) → it x ≡ x\nunfolding it\nis x = refl\n\npub ruleset back = (← none)\n\npub ruleset all = (none, is)\n",
        ),
        (
            "lib.Given",
            "from lib.Base use ℕ, ◌≡◌\nmod Given (f : ℕ → ℕ) (law : (n : ℕ) → f n ≡ n) where\n\npub once : {n : ℕ} → f n ≡ n\nonce {n = n} = law n\n\npub ruleset given = once\n",
        ),
        (
            "lib.Sole",
            "from lib.Base use zero, Some\n\ninstance pub sole : Some\nsole = record { n = zero }\n",
        ),
        (
            "lib.Classed",
            "from lib.Base use ℕ, ◌≡◌, refl, Some\nmod Classed (k : ℕ) ⦃c : Some⦄ where\n\npub get : ℕ\nget = c.n\n\npub got : get ≡ c.n\nunfolding get\ngot = refl\n\npub ruleset classed = got\n",
        ),
        (
            "lib.Past",
            "mod Past (i : 𝕀) where\npub from lib.Zero use first\n",
        ),
        (
            "lib.First",
            "from lib.Base use ℕ\nmod First (a b : ℕ) where\n\nabbrev pub first : ℕ\nfirst = a\n",
        ),
        (
            "lib.Swap",
            "from lib.Base use ℕ\nmod Swap (x y : ℕ) where\npub from lib.First y x use first as submodule\n",
        ),
        (
            "lib.Twice",
            "from lib.Base use ℕ\nmod Twice (p q : ℕ) (i : 𝕀) where\npub from lib.Swap p q use submodule\n",
        ),
        ("lib.Mon", MON),
        ("lib.Props", PROPS),
        ("lib.Note", NOTE),
        ("lib.App.Kid", "mod Kid {a} where\n"),
        ("lib.Ax", "from lib.Base use ℕ\n\naxiom pub ax : ℕ\n"),
        (
            "lib.OnAx",
            "pub from lib.First lib.Ax.ax lib.Ax.ax use first\npub use lib.First lib.Ax.ax lib.Ax.ax as F\n",
        ),
        (
            "lib.Bind",
            "mod Bind (S : Type 0) where\n\ninfixl 1 ◌>>=◌\npub ◌>>=◌ : {A B : Type 0} → (S → A) → (A → S → B) → S → B\n◌>>=◌ m k s = k (m s) s\n",
        ),
        (
            "lib.Odd",
            "from package.lib.Base use ℕ\nmod Odd (j : ℕ) where\n\npub lib : ℕ\nlib = j\n\npub Prim : ℕ\nPrim = j\n",
        ),
        (
            "lib.Two",
            "from lib.Base use ℕ\nfrom lib.Mon use Mon, other\nmod Two (G : Mon ℕ) where\npub use lib.Props G as P\npub use lib.Props (other G) as Q\n",
        ),
        (
            "lib.Far0",
            "from lib.Base use zero\npub use lib.First zero zero as F\n",
        ),
        (
            "lib.Unf",
            "from lib.Base use ℕ, zero\nmod Unf {k} where\n\nunfoldable pub e : ℕ\ne = zero\n",
        ),
        (
            "lib.UnfF",
            "mod UnfF {k} where\npub from lib.Unf {k} use e\n",
        ),
        (
            "lib.Dots",
            "pub from lib.Props .. use ◌·◌, ε, ε-left, W, w, R, twice, any, laws\n",
        ),
        (
            "lib.NoteDots",
            "pub from lib.Note .. use ε, ◌⋆◌, laws\npub use lib.Note .. as It\npub use It.P\npub from lib.Own {0} use count\n",
        ),
        (
            "lib.DotsTwice",
            "pub from lib.Dots .. use ε\npub from lib.Props .. use ε-left\npub use lib.Dots .. as D\n",
        ),
        (
            "lib.Levels",
            "mod Levels {a b} where\npub from lib.Own {b} use holds\n\nabbrev pub T : Type ((a ⊔ b) + 1)\nT = Type (a ⊔ b)\n",
        ),
        ("lib.LevelsDots", "pub from lib.Levels .. use T, holds\n"),
        ("lib.Holder", "use lib.Note .. as It\npub use It.P as Way\n"),
        ("lib.Brought", "pub from lib.Holder .. use Way.ε\n"),
        ("lib.Few", "pub from lib.Props .. use ε\n"),
        ("lib.Brings", "pub use lib.Brought .. as P\n"),
        (
            "lib.Lift",
            "from lib.Mon use Mon, nat\nmod Lift {k} where\npub from lib.Props nat use R, ◌·◌ as ◌⋆◌\n",
        ),
    ]
}

fn run_for(entry: &str, record_info: bool) -> Checked {
    let root = "from lib.Base use ℕ\nmod root (j : ℕ) where\n\nabbrev pub f : ℕ\nf = j\n";
    let row = "from lib.Base use zero\npub use root zero\n";
    let modules = modules().into_iter();
    let modules = modules.chain([("root", root), ("lib.Row", row)]);
    let map = Map::from_iter(modules.map(|(name, text)| (name.to_string(), text.to_string())));
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        let mut resolve = MemoryModules(map);
        let opts = CheckOptions {
            record_info,
            ..CheckOptions::on(stack)
        };
        check_with(&entry, "lib.App", &mut resolve, opts)
    })
}

/// The kind of the first refusal among the declarations of `header` and `text`; empty if all are admitted.
#[track_caller]
fn refusal(header: &str, text: &str) -> String {
    let c = run(&format!("{header}\n{text}"));
    assert!(c.stopped.is_none(), "{header}{text}: {:?}", c.stopped);
    let refused = c.decls.iter().find(|d| d.status != Status::Admitted);
    refused.map_or(String::new(), |d| d.errors[0].kind.name())
}

const MISMATCH: &str = "TypeMismatch";

const TWO: &str = "from lib.Base use ℕ, zero, ◌≡◌, refl\nmod App {a b} where\nfrom lib.Own {a} use Fml, emp, ◌∗◌, at, Box, Holds, holds, count, count-zero, counts\nuse lib.Own {b} as B\n";

#[test]
fn a_name_means_its_item_at_the_levels_of_the_line_that_brought_it() {
    for (text, is) in [
        ("h : Holds\nh = holds\n", ""),
        ("h : lib.Own.Holds {a}\nh = holds\n", ""),
        ("h : B.Holds\nh = B.holds\n", ""),
        ("h : B.Holds\nh = lib.Own.holds {b}\n", ""),
        ("h : B.Holds\nh = holds\n", MISMATCH),
        ("h : lib.Own.Holds {0}\nh = holds\n", MISMATCH),
        ("f : Fml → Fml\nf x = x ∗ emp\n", ""),
        ("f : B.Fml → B.Fml\nf x = x ∗ x\n", MISMATCH),
        // (its own levels are inferred, or written alone)
        ("t : at ℕ emp\nt = zero\n", ""),
        ("t : at {0} ℕ emp\nt = zero\n", ""),
        ("t : at {a, 0} ℕ emp\nt = zero\n", MISMATCH),
        ("f : Box → Fml\nf = Box.it\n", ""),
        ("f : B.Box → B.Fml\nf = B.Box.it\n", ""),
        ("f : B.Box → B.Fml\nf = Box.it\n", MISMATCH),
    ] {
        assert_eq!(refusal(TWO, text), is, "{text}");
    }
}

#[test]
fn a_whole_path_means_the_same_below_a_line() {
    let header = "from lib.Base use ℕ, zero\n\nabove : ℕ\nabove = zero\n";
    let last = |text: &str| {
        let c = run(&format!("{header}\n{text}"));
        let kinds = c
            .decls
            .iter()
            .flat_map(|d| &d.errors)
            .map(|e| e.kind.name());
        Vec::from_iter(kinds).join(" ")
    };
    for (text, is) in [
        (
            "use lib.False zero as Prim\n\nt : package.Prim.⊥\nt = zero\n",
            "Scope ConstructorOfWrongType",
        ),
        (
            "from lib.False zero use ⊥ as Prim\n\nt : package.Prim.⊥ → Prim\nt = absurd\n",
            "",
        ),
        ("use root zero\n\nt : ℕ → ℕ\nt = package.root.f\n", ""),
        ("use root zero\n\nt : ℕ\nt = root.f\n", ""),
    ] {
        assert_eq!(last(text), is, "{text}");
    }
    let through_a_row = "from lib.Base use ℕ\nuse lib.Row.root\n";
    let both = "t : ℕ → ℕ\nt = package.root.f\n\nu : ℕ\nu = root.f\n";
    assert_eq!(refusal(through_a_row, both), "");
}

#[test]
fn a_tactic_takes_a_lemma_and_a_set_at_those_levels() {
    for (text, is) in [
        ("p : count ≡ zero\np = rw count-zero refl\n", ""),
        ("p : count ≡ zero\np = simp counts\n", ""),
        ("p : count ≡ zero\np = search count-zero\n", ""),
        ("p : B.count ≡ zero\np = simp B.counts\n", ""),
        ("p : B.count ≡ zero\np = simp (counts, B.counts)\n", ""),
        (
            "p : B.count ≡ zero\np = search (count-zero, B.count-zero)\n",
            "",
        ),
        (
            "p : B.count ≡ zero\np = rw count-zero refl\n",
            "RewriteNoOccurrence",
        ),
        (
            "p : B.count ≡ zero\np = simp counts\n",
            "RewriteNoOccurrence",
        ),
        (
            "p : B.count ≡ zero\np = search count-zero\n",
            "NoProofFound",
        ),
    ] {
        assert_eq!(refusal(TWO, text), is, "{text}");
    }
    let base = "from lib.Base use zero, ◌≡◌\n";
    for (line, level, is) in [
        ("from lib.Sets {1} use up as s", 2, ""),
        ("from lib.Sets {1} use up as s", 1, "RewriteNoOccurrence"),
        // (a number stays where the set is taken with no levels)
        ("from lib.Sets use three as s", 3, ""),
        ("from lib.Sets use three as s", 2, "RewriteNoOccurrence"),
    ] {
        let text = format!("p : lib.Own.count {{{level}}} ≡ zero\np = simp s\n");
        assert_eq!(
            refusal(&format!("{base}{line}\n"), &text),
            is,
            "{line} {level}"
        );
    }
}

#[test]
fn the_members_that_simp_used_are_shown_at_what_the_line_passes_and_read_back() {
    const LAWS: &str = "from lib.Base use zero, ◌≡◌, refl\nfrom lib.Mon use nat, other\nmod App {a} where\nfrom lib.Own {0} use count\nfrom lib.Laws {a} use it, all, back\nuse lib.Laws {a + 1} as Up\nuse lib.Props nat as N\nfrom lib.Props (other nat) use ◌·◌, ε, laws\n";
    const OVER: &str = "from lib.Base use ℕ, ◌≡◌\nfrom lib.Mon use Mon\nmod App (G : Mon ℕ) where\nfrom lib.Props G use ◌·◌, ε, laws\n";
    let reads_back = |header: &str, head: &str, set: &str, used: &str| {
        let text = |list: &str| format!("{head} = simp {list}\n");
        let c = run_for(&format!("{header}\n{}", text(set)), true);
        let shown = c.info.iter().find(|i| i.ty.starts_with("`simp`: "));
        let shown = &shown.expect("what simp used").ty;
        assert!(shown.ends_with(&format!("`{used}`")), "{shown}");
        assert_eq!(refusal(header, &text(used)), "", "{used}");
    };
    // (a variable hides the argument, so it is left for the match to find)
    let hidden = "p : (G : ℕ) → ε · G ≡ G\np G";
    reads_back(OVER, hidden, "laws", "(lib.Props.ε-left)");
    let given = "from lib.Base use ℕ, zero, ◌≡◌\nmod App (g : ℕ → ℕ) (l : (n : ℕ) → g n ≡ n) where\nfrom lib.Given g l use given\n";
    let twice = "p : g (g zero) ≡ zero\np";
    reads_back(given, twice, "given", "(lib.Given.once g l)");
    // (at an entry's end an instance that is left out is matched, not looked up)
    let classed = "from lib.Base use zero, ◌≡◌\nfrom lib.Sole use sole\nfrom lib.Classed zero use get, classed\n";
    let used = "(lib.Classed.got 0 ⦃c = sole⦄)";
    reads_back(classed, "p : get ≡ sole.n\np", "classed", used);
    for (goal, set, used) in [
        (
            "it count ≡ zero",
            "all",
            "(lib.Laws.none {a}, lib.Laws.is {a, _})",
        ),
        ("Up.it count ≡ zero", "Up.all", "(Up.none, Up.is)"),
        ("it zero ≡ it count", "back", "(← lib.Laws.none {a})"),
        ("N.◌·◌ N.ε zero ≡ zero", "N.laws", "(N.ε-left)"),
        ("ε · zero ≡ zero", "laws", "(lib.Props.ε-left (other nat))"),
    ] {
        reads_back(LAWS, &format!("p : {goal}\np"), set, used);
    }
}

#[test]
fn a_refusal_names_a_constructor_behind_its_type_where_no_path_leads_to_it() {
    for text in ["f : U → ℕ\nf (U.up x y) = zero\n", "f : U\nf = U.up\n"] {
        let c = run(&format!(
            "from lib.Base use ℕ, zero\nfrom lib.Shut zero use U\n\n{text}"
        ));
        let said = c.decls.last().expect("f").errors[0].words().into_owned();
        assert!(said.contains("`U.up`") && !said.contains('‹'), "{said}");
    }
}

#[test]
fn what_a_module_passes_on_is_taken_at_the_levels_that_its_lines_compose_to() {
    let applied = "mod App {ℓ} where\nuse F.Up\nfrom Up use holds as up\nuse lib.Face {ℓ ⊔ 2} as F\nfrom lib.Face {ℓ} use Holds, HoldsUp\n";
    let far = "use lib.Far {0} as G\nfrom lib.Far.Same {5} use HoldsUp\n";
    let plain = "from lib.Face use Holds, holds\nuse lib.Face\n";
    for (header, text, is) in [
        (applied, "h : Holds\nh = lib.Own.holds {ℓ}\n", ""),
        (applied, "h : HoldsUp\nh = lib.Own.holds {ℓ + 1}\n", ""),
        (applied, "h : HoldsUp\nh = lib.Own.holds {ℓ}\n", MISMATCH),
        (
            applied,
            "h : F.Up.Holds\nh = lib.Own.holds {(ℓ + 1) ⊔ 3}\n",
            "",
        ),
        (applied, "h : Up.Holds\nh = up\n", ""),
        (applied, "h : F.Holds\nh = up\n", MISMATCH),
        (far, "h : G.Up.Holds\nh = lib.Own.holds {1}\n", ""),
        (far, "h : G.Up.HoldsUp\nh = lib.Own.holds {2}\n", ""),
        (far, "h : G.Up.Up.Holds\nh = lib.Own.holds {2}\n", ""),
        (far, "h : HoldsUp\nh = lib.Own.holds {6}\n", ""),
        (far, "h : HoldsUp\nh = lib.Own.holds {7}\n", MISMATCH),
        // (with no levels given, what is passed on as it is takes its own)
        (plain, "h : Holds {1}\nh = holds {1}\n", ""),
        (plain, "h : lib.Own.Holds {1}\nh = Face.Up.holds\n", "Scope"),
    ] {
        assert_eq!(refusal(header, text), is, "{header}{text}");
    }
}

#[test]
fn a_module_with_two_dots_is_given_what_the_module_behind_it_is_given() {
    const HEAD: &str =
        "from lib.Base use ℕ, zero, ◌≡◌, refl, Some\nfrom lib.Mon use Mon, nat, other\n";
    // (the module with `..`, the module behind it, what is given, the names, the text)
    let admitted = [
        "Dots|Props|nat|ε, ◌·◌, ε-left, laws, W, w, R|p : (x : ℕ) → ε · x ≡ x\np = ε-left\n\nq : ε · (ε · zero) ≡ zero\nq = simp laws\n\nf : R → W\nf r = w (R.it r)\n\ne : ε ≡ lib.Props.ε nat\ne = refl",
        "Dots|Props|nat|any|k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k",
        "Dots|Props|{0}|ε|e : ℕ\ne = ε nat",
        "Dots|Props||ε, twice|e : ℕ\ne = twice {0, 0} nat zero (ε nat)",
        "NoteDots|Note|nat|ε, ◌⋆◌, laws, P.ε as ε'|p : (ε ⋆ ε ⋆ ε') ≡ lib.Props.ε nat\np = simp laws\n\nq : ε ≡ lib.Props.ε (other nat)\nq = refl",
        "NoteDots.It|Note|nat|ε-left|p : ℕ → ℕ\np x = ε-left x 0",
        "DotsTwice|Props|nat|ε, ε-left|p : lib.Props.◌·◌ nat ε zero ≡ zero\np = ε-left zero",
        "DotsTwice|Props||ε|e : ℕ\ne = ε nat",
        "DotsTwice.D|Props|nat|ε|e : ℕ\ne = ε",
        "LevelsDots|Levels|{0, 1}|T|t : T\nt = Type 0",
        "LevelsDots|Levels||T|t : T {1, 0}\nt = Type 0",
        "LevelsDots|Levels|{0, 1}|holds|h : lib.Own.Holds {1}\nh = holds",
        "Brings|Note|nat|P.ε|e : ε ≡ lib.Props.ε nat\ne = refl",
    ];
    let refused = [
        "Dots|Props|{1}|ε|e : ℕ\ne = ε nat",
        "Dots|Props|zero|ε|",
        "Dots|Props|nat nat|ε|",
        "Dots|Props|{0, 0}|ε|",
        "NoteDots|Note|nat|ε, P.ε as ε'|no : ε ≡ ε'\nno = refl",
        "NoteDots|Note||ε|",
        "NoteDots|Note|{0}|P.ε|",
        "LevelsDots|Levels|{0, 0}|T|t : T\nt = Type 0",
        "LevelsDots|Levels|{0}|T|",
        "LevelsDots|Levels|{1, 0}|holds|h : lib.Own.Holds {1}\nh = holds",
        "LevelsDots|Levels||holds|",
        "Brings|Note||P.ε|",
    ];
    for row in admitted.iter().chain(&refused) {
        let [module, behind, given, names, text] = Vec::from_iter(row.split('|'))[..] else {
            panic!("{row}");
        };
        let outcome = |module: &str| {
            let path = match given {
                "" => format!("lib.{module}"),
                _ => format!("lib.{module} {given}"),
            };
            let c = run(&format!("{HEAD}from {path} use {names}\n\n{text}\n"));
            let kind = |d: &crate::session::DeclReport| Some(d.errors.first()?.kind.name());
            let kinds = Vec::from_iter(c.decls.iter().filter_map(kind));
            (c.stopped.is_some(), kinds)
        };
        let is = outcome(module);
        assert_eq!(is, outcome(behind), "{row}");
        assert_eq!(
            is == (false, vec![]),
            admitted.contains(row),
            "{row}: {is:?}"
        );
    }
    // (one thing by two ways is one name; what other lines give stays as it is)
    for (header, text) in [
        (
            "use lib.Dots nat as D\nfrom lib.DotsTwice nat use D.ε\n",
            "e : ε ≡ D.ε\ne = refl\n",
        ),
        (
            "from lib.Dots use ε\nfrom lib.Props use ε\n",
            "e : ℕ\ne = ε nat\n",
        ),
        (
            "from lib.NoteDots nat use count\nuse lib.NoteDots as N\n",
            "e : count ≡ N.count\ne = refl\n",
        ),
    ] {
        assert_eq!(refusal(&format!("{HEAD}{header}"), text), "", "{header}");
    }
}

#[test]
fn a_goal_is_written_by_the_names_that_pass_its_levels_and_reads_back() {
    for (stated, shown) in [
        ("lib.Own.Holds {a}", "Holds"),
        ("lib.Own.Holds {b}", "B.Holds"),
        ("lib.Own.Holds {1}", "lib.Own.Holds {1}"),
        ("at B.Holds (emp ∗ emp)", "at B.Holds (emp ∗ emp)"),
        ("B.at ℕ (B.◌∗◌ B.emp B.emp)", "B.at ℕ (B.◌∗◌ emp emp)"),
        (
            "(Holds : Type 0) → Holds → lib.Own.Holds {a}",
            "(Holds : Type 0) → Holds → lib.Own.Holds {a}",
        ),
    ] {
        let c = run(&format!("{TWO}\ng : ({stated}) → {stated}\ng x = ?\n"));
        let goal = c.decls[0].goals[0].goal.as_ref().expect("a type");
        assert_eq!(goal.glued, shown);
        let back = format!("g : ({stated}) → {shown}\ng x = x\n");
        assert_eq!(refusal(TWO, &back), "", "{back}");
    }
}

#[test]
fn a_goal_is_not_written_by_a_name_that_lacks_its_arguments() {
    let stated = "lib.First.first zero zero ≡ zero";
    for line in ["use lib.Both\n", "use lib.Both.Q\n"] {
        let header = format!("from lib.Base use zero, ◌≡◌\n{line}");
        let c = run(&format!("{header}\ng : {stated}\ng = ?g\n"));
        let goal = &c.decls[0].goals[0];
        let lines = goal.uses.iter().map(crate::names::use_line);
        let header = lines.fold(header, |all, line| format!("{all}{line}\n"));
        let shown = &goal.goal.as_ref().expect("a type").glued;
        let back = format!("g : {stated} → {shown}\ng x = x\n");
        assert_eq!(refusal(&header, &back), "", "{header}{back}");
    }
    // (a constructor gets nothing from such a name, so it can stand behind one)
    for (lines, by) in [
        ("use lib.Shut\nfrom lib.Shut zero use t\n", "Shut.T.mk"),
        ("from lib.Shut zero use t, T as U\n", "U.mk"),
    ] {
        let c = run(&format!(
            "from lib.Base use zero, ◌≡◌\n{lines}\ng : t ≡ t\ng = ?g\n"
        ));
        let goal = c.decls.iter().find_map(|d| d.goals.first()?.goal.as_ref());
        let shown = format!("{:?}", goal.expect("a type"));
        assert!(shown.contains(by), "{shown}");
    }
}

#[test]
fn what_a_goal_computes_to_is_written_by_the_names_of_its_lines() {
    const HEAD: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌\nfrom lib.Mon use nat\nfrom lib.Props nat use ε, ◌·◌\n\nabbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\nmod _ (n : ℕ) where\n  from lib.Hid {0} (pred (suc n)) use L, ◌∷◌, len, f\n\n";
    for (stated, computed, normal) in [
        (
            "len (n ∷ xs) ≡ len (f xs)",
            Some("suc (len xs) ≡ len (f xs)"),
            "Path ℕ (suc (len xs)) (len (f xs))",
        ),
        ("f (n ∷ xs) ≡ xs", None, "Path L (f (n ∷ xs)) xs"),
        ("ε · n ≡ n", None, "Path ℕ (ε · n) n"),
    ] {
        let c = run(&format!("{HEAD}  g : (xs : L) → {stated}\n  g xs = ?\n"));
        let goal = &c.decls.last().expect("g").goals[0];
        let shown = goal.goal.as_ref().expect("a type");
        let forms = (
            &*shown.glued,
            goal.computed.as_deref(),
            shown.normal.as_deref(),
        );
        assert_eq!(forms, (stated, computed, Some(normal)));
        for form in computed.into_iter().chain([normal]) {
            let back = format!("  g : (xs : L) → {stated} → {form}\n  g xs p = p\n");
            assert_eq!(refusal(HEAD, &back), "", "{back}");
        }
    }
    // (an inner line brings the constructor with another fixity; a name as written goes before one as computed; an argument that has no text is unfolded away)
    for (lines, stated, shown) in [
        (
            "from lib.Hid {0} m use ◌∷◌\n    infixl 5 ◌∷◌",
            "len (◌∷◌ n (◌∷◌ n xs)) ≡ n",
            "len (n ∷ (n ∷ xs)) ≡ n",
        ),
        (
            "from lib.Hid {0} n use f as h",
            "h xs ≡ xs",
            "Path L (h xs) xs",
        ),
        ("from lib.Hid {0} m use K, k", "K n k ≡ n", "K n k ≡ n"),
        ("from lib.Hid {0} m use K, Law", "Law", "Path ℕ 0 0"),
        (
            "from lib.Hid {0} m use K",
            "{y : ℕ} → K n y ≡ n",
            "glued: \"n ≡ n\"",
        ),
    ] {
        let c = run(&format!(
            "{HEAD}  mod _ (m : ℕ) where\n    {lines}\n\n    g : (xs : L) → {stated}\n    g xs = ?\n"
        ));
        let goal = format!("{:?}", c.decls.last().expect("g").goals[0]);
        assert!(goal.contains(shown) && !goal.contains('‹'), "{goal}");
    }
    // (at other arguments the line's name means something else)
    let c = run(&format!(
        "{HEAD}  use lib.Hid {{0}} zero as Z\n\n  g : (xs : Z.L) (Z : ℕ) → ℕ\n  g xs Z = ?\n"
    ));
    let shown = format!("{:?}", c.decls.last().expect("g").goals[0].context);
    assert!(shown.contains("‹out of reach lib.Hid.In.L›"), "{shown}");
}

#[test]
fn what_a_private_module_has_is_written_by_a_line_that_applies_whoever_passes_it_on() {
    let header = "from lib.Base use ℕ, zero, ◌≡◌\nmod App {a} where\nfrom lib.Over {a} use asks\n";
    let c = run(&format!("{header}\ng : ℕ\ng = asks ?\n"));
    let goal = &c.decls[0].goals[0];
    let shown = &goal.goal.as_ref().expect("a type").glued;
    let types = "T → T.Below (λ x. ℕ) lib.Veil.T.mk → Up → lib.Veil.Zero → ℕ";
    assert_eq!(shown, types);
    let lines = Vec::from_iter(goal.uses.iter().map(crate::names::use_line));
    assert_eq!(lines, ["from lib.Veil {a} use T, Up"]);
    let back = format!("g : ({shown}) → ℕ\ng = asks\n");
    assert_eq!(refusal(&format!("{header}{}\n", lines[0]), &back), "");
    // (no line can name a definition's own level; a missing clause names the constructor behind its type)
    let c = run(
        "from lib.Base use ℕ\nfrom lib.Over use asks, t\n\ng {b} : ℕ\ng = asks {b} ?\n\nh : ℕ\nh = elim (t {0}) [ ]\n",
    );
    let said = format!("{:?}{}", c.decls[0].goals[0], c.decls[1].errors[0].words());
    assert!(
        said.contains("‹out of reach lib.Veil.In.T› {b + 1}"),
        "{said}"
    );
    assert!(said.contains("lib.Veil.T.mk"), "{said}");
}

#[test]
fn the_advice_to_turn_a_member_of_a_set_passes_its_levels() {
    let header = "from lib.Base use ℕ, zero, ◌≡◌, refl\nuse lib.Own {1} as U\nfrom lib.Sets {0} use up, three\n";
    for (set, goal, turned) in [
        ("up", "zero ≡ U.count", "← U.count-zero"),
        (
            "three",
            "zero ≡ lib.Own.count {3}",
            "← lib.Own.count-zero {3}",
        ),
    ] {
        let c = run(&format!(
            "{header}\ng : (x : ℕ) → x ≡ zero\ng x = rw {set}\n"
        ));
        let said = c.decls[0].errors[0].words().into_owned();
        assert!(said.contains(&format!("`{turned}`")), "{said}");
        let back = format!("g : {goal}\ng = rw ({turned}) refl\n");
        assert_eq!(refusal(header, &back), "", "{back}");
    }
}

#[test]
fn the_name_of_a_module_hovers_as_its_line() {
    let c = run_for("use lib.Own {0} as O\nuse lib.Base\nuse lib.Dots\n", true);
    let mut lines = Vec::from_iter(c.signatures.sorted().filter(|it| it.0.span.end == 0));
    lines.retain(|it| ["Own", "Base", "Dots"].iter().any(|of| it.1.contains(of)));
    assert_eq!(
        Vec::from_iter(lines.iter().map(|it| it.1)),
        ["(lib.Own) mod Own {ℓ}", "(lib.Dots) use lib.Props .."]
    );
}

#[test]
fn the_lines_under_a_goal_give_the_levels_that_no_argument_tells() {
    let header = "from lib.Base use ℕ\nmod App {a} where\n";
    for (stated, shown) in [
        (
            "lib.Own.Holds {a + 1} → lib.Own.Holds {a} → lib.Own.Holds {a + 1}",
            "Holds → lib.Own.Holds {a} → Holds | from lib.Own {a + 1} use Holds",
        ),
        (
            "lib.Own.Holds {b} → lib.Own.Holds {a}",
            "Holds {b} → Holds {a} | from lib.Own use Holds",
        ),
        ("lib.Paths.P {1} ℕ ℕ", "P ℕ ℕ | from lib.Paths use P"),
    ] {
        let c = run(&format!("{header}\ng {{b}} : {stated}\ng = ?g\n"));
        let both = super::supposed_lines::glued_with_lines(&c.decls[0].goals[0]);
        assert_eq!(both, shown);
        let (lines, text) = super::supposed_lines::lines_and_text(&both);
        let back = format!("g {{b}} : ({stated}) → {text}\ng x = x\n");
        assert_eq!(refusal(&format!("{lines}{header}"), &back), "", "{back}");
    }
    let c = run(&format!(
        "{header}\ng : lib.Own.Holds {{a}} → lib.Own.Holds {{0}}\ng x = x\n"
    ));
    let said = c.decls[0].errors[0].words();
    assert!(
        said.contains("`Holds {0}`") && said.contains("`Holds {a}`"),
        "{said}"
    );
}

/// The advised line is put in where `#` stands.
#[test]
fn the_line_that_is_advised_for_a_name_applies_its_module() {
    let nat = "from lib.Base use ℕ, ◌≡◌\nfrom lib.Mon use nat, Mon\n";
    for text in [
        "mod App {a} where\nfrom lib.Own {a} use holds\n#\nabbrev T : Type 0\nT = Holds\n",
        "use lib.Own {1} as O\nfrom O use holds\n#\nabbrev T : Type 0\nT = Holds\n",
        "from lib.Props nat use ε\n#\ne : ℕ\ne = ε · ε\n",
        "use lib.Props nat as P\n#\ne : ℕ\ne = twice P.ε P.ε\n",
        "from lib.Props nat use ε\n#\ne : ℕ\ne = twice ε ε\n",
        "use lib.Props nat as P\nfrom P use ε\n#\ne : ℕ\ne = twice ε ε\n",
        "\nmod _ (M : Mon ℕ) where\n  from lib.Props M use ε\n  #\n  e : ℕ\n  e = twice ε ε\n",
        "from lib.Props use ε\nuse lib.Props nat as P\n#\ne : ℕ\ne = twice nat P.ε (ε nat)\n",
        // (not where the names of the line do not hold)
        "#\nfrom lib.Props nat use ε\nmod App (x : W nat) where\n",
        "from lib.Props use W\n#\nmod _ (M : Mon ℕ) where\n  from lib.Props M use twice\n\n  e : ℕ → ℕ\n  e x = twice x x\n\nf : ℕ\nf = ε nat\n",
    ] {
        let c = run(&format!("{nat}{}", text.replace('#', "")));
        let refused = (c.decls.iter().flat_map(|d| &d.errors).chain(&c.stopped)).next();
        let message = &refused.expect("a name is not in scope").message;
        let mut parts = (message.found().iter()).chain(message.advice().into_iter().flatten());
        let line = parts.find_map(|part| match part {
            crate::message::Part::Import(line) => Some(crate::names::use_line(line)),
            _ => None,
        });
        let text = text.replace('#', &line.expect("advised"));
        assert_eq!(refusal(nat, &text), "", "{text}");
    }
    // (a `let` outside brackets can stand before no `use`)
    for given in [
        "from lib.Props (let m = nat in m) use twice`",
        "from lib.Props … use twice`, with the module's arguments",
    ] {
        let bare = given.contains('…');
        let argument = match bare {
            true => "coe 0 0 (i. Mon ℕ) let m = nat in m",
            false => "(let m = nat in m)",
        };
        let c = run(&format!(
            "{nat}use lib.Props {argument} as P\n\ne : ℕ\ne = twice P.ε P.ε\n"
        ));
        let said = c.decls.iter().flat_map(|d| &d.errors).next();
        let said = said.expect("a name is not in scope").words();
        assert!(said.contains(given), "{said}");
    }
}

#[test]
fn lines_that_are_refused() {
    for (header, said) in [
        ("from lib.Own {0, 0} use holds\n", "takes 1 level(s)"),
        ("from lib.Base {0} use zero\n", "has no level parameters"),
        ("from lib.Own {ℓ} use holds\n", "is no level parameter"),
        ("from lib.Face use HoldsUp\n", "is not given them all"),
        (
            "use lib.Own {0} as O\nfrom O {1} use holds\n",
            "has its arguments already",
        ),
        ("use lib.Own {0}.{holds}\n", "a module is applied as in"),
        ("pub use lib.Own {0} x as O\n", "binds terms"),
        ("pub use lib.Base hiding (zero)\n", "some of its names"),
        ("module {a} where\n", "stand on a line"),
        ("module M {a}\n", "stand on a line"),
        (
            "from lib.Face.Up {0} use holds\n",
            "has its arguments already",
        ),
        (
            "use lib.Face {0} as F\nfrom F.Up {0} use holds\n",
            "has its arguments already",
        ),
        (
            "from lib.Own {0} use holds\nfrom lib.Own {1} use holds\n",
            "names something else",
        ),
        (
            "use lib.Own {0} as O\nuse lib.Own {1} as O\n",
            "already names module",
        ),
        (
            "from lib.Own.Box {0} use it\n",
            "these arguments reach no name",
        ),
        ("from lib.Own {_ + 1} use holds\n", "takes no `_`"),
        ("mod Kid\nuse Kid {0}\n", "means the child module itself"),
        (
            "mod Kid\nuse Kid {0} as K\nfrom K use *\n",
            "these arguments reach no name",
        ),
        ("from lib.Own {16777216 + 1} use holds\n", "larger than"),
        (
            "mod App {a} where\nmod App {b} where\n",
            "one line for its parameters",
        ),
        ("use (lib.Own).{holds}\n", "a module is applied as in"),
        (
            "use (lib.Own {0} ..).{holds}\n",
            "a module is applied as in",
        ),
        (
            "mod App {a} where\nfrom lib.Own .. use holds\n",
            "in place of `..`",
        ),
        (
            "from lib.Own .. use Holds\n\nx : Holds\n",
            "in place of `..`",
        ),
        (
            "mod _ {a} where\n  from lib.Own .. use Holds\n",
            "in place of `..`",
        ),
        (
            "from lib.Own .. use holds\nfrom lib.Props lib.Mon.nat use ε\n",
            "in place of `..`",
        ),
        (
            "from lib.Props .. use ε\nfrom lib.Note .. use laws\n",
            "has its own",
        ),
        (
            "from lib.Own .. use holds\nfrom lib.Levels .. use T\n",
            "has its own",
        ),
        (
            "from lib.Own .. use holds\nfrom lib.Levels {0, ℓ + 1} use T\n",
            "in place of `..`",
        ),
        (
            "from lib.Face.Up .. use holds\n",
            "has its arguments already",
        ),
        (
            "pub from lib.First lib.Ax.ax lib.Ax.ax use nope\n",
            "NoSuchName",
        ),
    ] {
        let stopped = format!("{:?}", run(header).stopped);
        assert!(stopped.contains(said), "{header}: {stopped}");
    }
}

#[test]
fn an_instance_is_looked_up_at_those_levels() {
    let text = "k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k\n";
    let base = "from lib.Base use ℕ, Some\n";
    assert_eq!(
        refusal(&format!("{base}from lib.Own {{1}} use some\n"), text),
        ""
    );
    assert_eq!(
        refusal(&format!("{base}from lib.Own use some\n"), text),
        "ImplicitRequired"
    );
}

#[test]
fn a_path_constructor_is_stated_by_a_name_that_passes_its_level() {
    let text = "data C : Type a where\n  b : C\n  l : P b b\n";
    assert_eq!(
        refusal("mod App {a} where\nfrom lib.Paths {a} use P\n", text),
        ""
    );
    assert_eq!(
        refusal("mod App {a} where\nfrom lib.Paths {a + 1} use P\n", text),
        MISMATCH
    );
}

#[test]
fn the_module_line_takes_parameters() {
    let header = "from lib.Base use ◌≡◌, refl\nmod App {ℓ} {A : Type ℓ} (a : A) where\n";
    let text = "abbrev it : A\nit = a\n\nsame : it ≡ a\nsame = refl\n";
    assert_eq!(refusal(header, text), "");
}

const TERMS: &str = "from lib.Base use ℕ, zero, ◌≡◌, refl, Some\nfrom lib.Mon use Mon, nat, other\nmod App {a} {X : Type a} (G : Mon X) where\nfrom lib.Props {a} G use ◌·◌, ε, ε-left, W, w, R, twice, laws, any\nuse lib.Props (other G) as O\nuse lib.Note nat as N\n";

/// The lines through which a name passes terms are read alike with a record pack and without ([`crate::incr::key::is_as_hashed`]).
#[test]
fn a_name_that_passes_terms_reads_the_same_with_packs_and_without() {
    let text = format!(
        "{TERMS}\np : (x : X) → O.◌·◌ O.ε x ≡ x\np = O.ε-left\n\nq : (x : X) → ε · (ε · x) ≡ x\nq x = simp laws\n\nk : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k\n"
    );
    let [with, without] = [true, false].map(|packs| {
        let (cache, text) = (super::modules::Tree::new("passes-terms", &[]), text.clone());
        let dir = cache.path("cache");
        let c = antt_terms::with_large_stack(move |stack| {
            let texts = modules().into_iter();
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            let opts = CheckOptions {
                cache: Some(crate::session::Cache { dir, threads: 0 }),
                keeps_records: if packs { |_, _| true } else { |_, _| false },
                ..CheckOptions::on(stack)
            };
            check_with(&text, "lib.App", &mut MemoryModules(texts.collect()), opts)
        });
        assert!(c.accepted(), "{:?}", c.decls);
        Vec::from_iter(c.group_records.iter().map(|g| g.reads.clone()))
    });
    assert!(!with.is_empty() && with == without);
}

#[test]
fn a_name_means_its_item_at_the_terms_of_its_line() {
    for (text, is) in [
        ("p : (x : X) → ε · x ≡ x\np = lib.Props.ε-left G\n", ""),
        ("p : (x : X) → O.◌·◌ O.ε x ≡ x\np = O.ε-left\n", ""),
        ("p : (x : X) → O.◌·◌ O.ε x ≡ x\np = ε-left\n", MISMATCH),
        ("p : (x : X) → ε · (ε · x) ≡ x\np x = simp laws\n", ""),
        ("p : (x : X) → ε · x ≡ x\np x = rw ε-left refl\n", ""),
        ("p : twice ε ε ≡ ε\np = simp (twice, ε-left)\n", ""),
        (
            "p : (x : X) → O.◌·◌ O.ε x ≡ x\np x = search (laws, O.laws)\n",
            "",
        ),
        (
            "p : (x : X) → O.◌·◌ O.ε x ≡ x\np x = search laws\n",
            "NoProofFound",
        ),
        ("t : X → X\nt x = twice {0} zero x\n", ""),
        ("f : R → W\nf r = w (R.it r)\n", ""),
        (
            "n : (x y : W) → Id W x y → Type a\nn = W.NoConfusion {0} X\n",
            "",
        ),
        ("k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k\n", ""),
        (
            "record P {A : Type a} (p : A) : Type 0 where\n\nmod _ (x : X) (p : P {A = ε · x ≡ x} (simp laws)) where\n  y : X\n  y = x\n",
            "",
        ),
        // (through a module that passes names on)
        (
            "p : lib.Props.◌·◌ (other nat) N.ε zero ≡ zero\np = simp N.laws\n",
            "",
        ),
        ("p : N.P.ε ≡ lib.Props.ε nat\np = refl\n", ""),
        ("p : N.P.ε ≡ N.ε\np = refl\n", MISMATCH),
    ] {
        assert_eq!(refusal(TERMS, text), is, "{text}");
    }
}

#[test]
fn a_line_among_declarations_holds_to_the_end_of_its_block() {
    let header = "from lib.Base use ℕ, ◌≡◌, refl\nfrom lib.Mon use Mon, nat, other\nfrom lib.Props nat use ε\n";
    let block = "mod _ (G : Mon ℕ) where\n  abbrev H : Mon ℕ\n  H = other G\n\n  from lib.Note H use ε, ◌⋆◌\n  from lib.Props G use ◌·◌ as ◌∘◌\n  infixl 9 ◌∘◌\n\n";
    for (text, is) in [
        ("  p : ε ≡ lib.Props.ε (other H)\n  p = refl\n", ""),
        ("  p : (ε ⋆ ε ∘ ε) ≡ (ε ⋆ (ε ∘ ε))\n  p = refl\n", ""),
        ("p : ε ≡ lib.Props.ε nat\np = refl\n", ""),
        ("p : ℕ\np = ε ⋆ ε\n", "Scope"),
    ] {
        assert_eq!(refusal(header, &format!("{block}{text}")), is, "{text}");
    }
    let goal = format!(
        "{header}\n{block}  g : (x : ℕ) → lib.Props.◌·◌ G ε x ≡ lib.Props.◌·◌ nat x x\n  g x = ?\n"
    );
    let c = run(&goal);
    let goal = c.decls.last().expect("g").goals[0].goal.as_ref();
    assert_eq!(goal.expect("a type").glued, "ε ∘ x ≡ lib.Props.◌·◌ nat x x");
    for (line, is) in [
        ("from lib.Props {0} use ε as e\n\ny : ℕ\ny = e nat", ""),
        ("from lib.Props ℕ use ε", MISMATCH),
        ("from lib.Props {A = ℕ} use ε", MISMATCH),
        ("from lib.Base ℕ use zero", "Scope"),
        ("from lib.Gone ℕ use ε", "Scope"),
        ("pub from lib.Props nat use ε", "Scope"),
        ("from lib.Props nat use ε as x", "Scope"),
        ("from lib.Props nat ≡ nat use ε", "Scope"),
        // (nor is a private instance looked up for a line)
        (
            "instance i : lib.Base.Some\ni = record { n = ε }\n\nfrom lib.Inst x use T",
            "ImplicitRequired",
        ),
        (
            "instance i : lib.Base.Some\ni = record { n = ε }\n\nfrom lib.Inst ⦃c = i⦄ x use T",
            "",
        ),
        // (constructors of two types share a name, as in the header)
        (
            "from lib.Props nat use W, w\n\nmod _ where\n  from lib.Own {0} use Fml, emp as w\n\n  f : W → Fml\n  f (w n) = w",
            "",
        ),
        ("from lib.Props nat use ε as e\n\ne : ℕ\ne = ε", "Scope"),
        // (what a public signature may not name, it may not name through a line)
        (
            "m : Mon ℕ\nm = nat\n\nuse lib.Props m as M\n\npub p : M.W → ℕ\np w = ε",
            "Scope",
        ),
        (
            "m : Mon ℕ\nm = nat\n\nuse lib.Props m as M\n\npub ruleset r = M.ε-left",
