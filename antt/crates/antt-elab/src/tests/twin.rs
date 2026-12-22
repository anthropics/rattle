


















































































            "{:?}",
            "{A_LEMMA}\
            && by_simp.contains("whose type is `W a`"),
            ..CheckOptions::on(stack)
            [("lib.Low", low), ("lib.Low.Kid", kid)].map(|(m, t)| (m.to_string(), t.to_string()));
            allow_holes: true,
            c.stopped.is_none(),
            c.stopped.map(|e| e.message.to_string())
            found.push(d);
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "\
        "abstract-one",
        "by-clauses",
        "outside-a-block",
        "uses-all",
        "with-a-hole",
        "{:?}",
        "{A_LEMMA}\
        "{by_rw}"
        "{by_simp}"
        (t, n) = (cod, n + 1);
        ));
        );
        .collect()
        .filter_map(crate::elab::twin::wrapper_name)
        .filter_map(|h| h.strip_prefix(&own).map(str::to_string))
        // (the module above declares this one, so the resolver has to hold its text too)
        _ => panic!("no checked body"),
        antt_text::digest::hash_term(ts, &c.globals, body_of(&c, definition(&c, "by")))
        assert!(
        assert!(d.errors.is_empty(), "{}: {}", d.name, d.errors[0].message);
        assert!(d.errors.is_empty(), "{}: {}", d.name, d.errors[0].message);
        assert_eq!(said(cure), None, "{cure}");
        assert_eq!(twin(&c, name), None, "{name}");
        by_rw.contains("of type `W a`") && by_rw.contains("write it, or list a term of that type"),
        by_simp.contains("the match does not settle one of its arguments")
        c
        c.stopped.is_none(),
        c.stopped.map(|e| e.message.to_string())
        check_with(kid, "lib.Low.Kid", modules, CheckOptions::on(stack))
        d.errors.first().map(|e| e.message.to_string())
        DefBody::Checked(body) => body,
        if let Tm::Def(d, _) = ts.get(part) {
        let c = check_with(&src, "lib.App", modules, options);
        let c = checked(&format!(
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let modules = &mut MemoryModules(Default::default());
        let modules = &mut MemoryModules(texts.into_iter().collect());
        let options = CheckOptions {
        let texts =
        let ts = c.globals.terms();
        ts.each_child(part, &mut |child| todo.push(child));
        }
        };
    (c.globals.lookup(&kernel_name)).unwrap_or_else(|| panic!("no definition {kernel_name}"))
    (named.contains(&definition(c, h)), named.contains(&its_twin))
    ));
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
    ] {
    abbrev inner : Ty
    antt_terms::with_large_stack(move |stack| {
    antt_text::names::Made::Abbrev.below(h)
    assert!(
    assert!(
    assert!(
    assert!(named_in(&c, type_of(&c, definition(&c, "lem"))).contains(&w.twin));
    assert!(twin(&c, "private-and-so-may").is_some());
    assert!(twin(&c, "private-and-so-may").is_some());
    assert_eq!((w.lambdas, w.kept), (3, vec![0]));
    assert_eq!((w.lambdas, w.kept), (3, vec![0]));
    assert_eq!(all_twins(&c), ["Tw"]);
    assert_eq!(body("rw lem x"), body("rw (lem a c) x"));
    assert_eq!(c.globals.def(w.twin).expect("a definition").level_params, 1);
    assert_eq!(c.globals.def(w.twin).expect("a definition").level_params, 1);
    assert_eq!(cites(&c, "from-further-in", "outer"), (false, true));
    assert_eq!(cites(&c, "from-further-out", "inner"), (true, false));
    assert_eq!(cites(&c, "lem", "h"), (false, true));
    assert_eq!(cites(&c, "lem", "h"), (false, true));
    assert_eq!(cites(&c, "next", "up"), (false, true));
    assert_eq!(cites(&c, "of-the-first", "drops-it"), (false, true));
    assert_eq!(cites(&c, "of-the-second", "keeps-it"), (false, true));
    assert_eq!(cites(&c, "outside", "h"), (true, false));
    assert_eq!(listed, [twin_name(&c.kernel_name("h"))]);
    assert_eq!(pis(&c, type_of(&c, definition(&c, "h"))), 3);
    assert_eq!(pis(&c, type_of(&c, w.twin)), 1);
    assert_eq!(pis(&c, type_of(&c, w.twin)), 2);
    assert_eq!(Some(w.twin), twin(c, name), "{name}");
    assert_eq!(twin(&c, "h"), None);
    assert_eq!(twin(&c, "shows-what-is-private"), None);
    assert_eq!(w.kept, [1]);
    assert_eq!(wrapper(&c, "at-unit").kept, [0]);
    assert_eq!(wrapper(&c, "by-a-type").kept, [0, 1, 2]);
    assert_eq!(wrapper(&c, "by-the-signature").kept, [3]);
    assert_eq!(wrapper(&c, "drops-it").kept, [2]);
    assert_eq!(wrapper(&c, "inner").kept, [0, 2]);
    assert_eq!(wrapper(&c, "keeps-it").kept, [0, 1]);
    assert_eq!(wrapper(&c, "twice").kept, [0]);
    assert_eq!(wrapper(&c, "up").kept, [0]);
    assert_ne!(body("rw lem x"), body("rw (lem a b) x"));
    c
    c : Tw → E
    c.globals.def(d).expect("a definition").ty
    c.globals.lookup(&twin_name(&c.kernel_name(name)))
    for cure in ["written", "listed", "in-reach"] {
    for d in &c.decls {
    for d in &c.decls {
    for name in [
    found
    from-further-in : Q outer
    from-further-in = mkQ (arr T T)
    inner = arr T U
    let (mut todo, mut found) = (vec![t], Vec::new());
    let body = |right_hand_side: &str| {
    let by_rw = said("by-rw").expect("a refusal");
    let by_simp = said("by-simp").expect("a refusal");
    let c = antt_terms::with_large_stack(move |stack| {
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked(
    let c = checked_whatever_it_says(&format!(
    let c = checked_whatever_it_says(text);
    let its_twin = twin(c, h).expect("a twin");
    let kernel_name = c.kernel_name(name);
    let kid = "\
    let listed: Vec<&str> = report.auxiliary.iter().map(|a| &*a.name).collect();
    let low = "pub mod Kid\n\ndata S : Type 0 where\n  s : S\n";
    let mut n = 0;
    let named = named_in(c, type_of(c, definition(c, lemma)));
    let names = c.globals.defs().iter().flatten().map(|d| &*d.name);
    let own = c.kernel_name("");
    let report = c.decls.iter().find(|d| d.name == "h").expect("h");
    let said = |name: &str| {
    let src = format!("{TYPES}{text}");
    let ts = c.globals.terms();
    let w = wrapper(&c, "h");
    let w = wrapper(&c, "h");
    let w = wrapper(&c, "to");
    let w = wrapper_of(c.globals.terms(), body_of(c, definition(c, name))).expect("a wrapper");
    match c.globals.def(d).expect("a definition").body {
    n
    names
    w
    while let Some(part) = todo.pop() {
    while let Tm::Pi(_, _, cod) = c.globals.terms().get(t) {
    }
    }
    }
    }
    }
    }
    }
    })
    });
    };
    };
  abbrev at-unit : P unit
  abbrev by-a-type : Ty
  abbrev by-clauses : Ty → Ty
  abbrev by-the-signature : Q U → Ty
  abbrev drops-it : Ty
  abbrev h : (unfold ◌+◌ in D (zero + n)) → ℕ
  abbrev h : Ty
  abbrev h : Ty
  abbrev h : Ty
  abbrev h : Ty
  abbrev keeps-it : Ty
  abbrev outer : Ty
  abbrev private-and-so-may : Type 0
  abbrev private-and-so-may : Type 0
  abbrev pub shows-what-is-private : Type 0
  abbrev starred : N2
  abbrev to : Ty → Type ℓ
  abbrev Tw : Type 0
  abbrev twice : Ty
  abbrev up : ℕ
  abbrev up : ℕ
  abbrev uses-all : P T
  abbrev with-a-hole : Ty
  abstract-one : Ty
  abstract-one = T
  arr : Ty → Ty → Ty
  at-unit = f unit
  base : Way zero
  by-a-type = f pf
  by-clauses (arr a b) = arr b a
  by-clauses unit = T
  by-the-signature _ = unit
  data E : Type 0 where
  drops-it = T
  from-further-out : (U : Ty) (qf : P U) → Q (inner U qf)
  from-further-out U qf = mkQ (arr T U)
  h = arr T T
  h = arr T T
  h = arr T T
  h = arr T T
  h _ = n
  hidden : Hidden
  keeps-it = f i
  lem : Q h
  lem : Q h
  lem : to T → A
  lem : up ≡ n
  lem = g-id n
  lem = mkQ (arr T T)
  lem = mkQ (arr T T)
  lem x = x
  mk : (n : ℕ) → D n
  mk : (n : ℕ) → D n
  mkP : (T : Ty) → P T
  mkQ : (T : Ty) → Q T
  mkW : (n : ℕ) → W n
  mod _ (U : Ty) (qf : P U) where
  next : Way up
  next = step n w
  of-the-first : Q drops-it
  of-the-first = mkQ T
  of-the-second : Q keeps-it
  of-the-second = mkQ (f i)
  op : A → A → A
  open mk m use op as star
  outer = arr T T
  private-and-so-may = Hidden
  private-and-so-may = S
  s2 : N2 → N2
  shows-what-is-private = S
  starred = star z2 z2
  step : (n : ℕ) → Way n → Way (suc n)
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  to _ = A
  Tw = N2
  twice = arr h h
  u : U
  unit : Ty
  up = g n
  up = suc n
  uses-all = pf
  with-a-hole = arr T ?
  z2 : N2
  zero : ℕ
  zero : ℕ
  zero : ℕ
"
"
",
",
",
",
",
",
",
",
",
",
",
",
",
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
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Prints are tested in `twin_prints.rs`.
//! Which abbreviations get a twin, what the two items are, and who cites the twin (spec §4.12; `crate::elab::twin`).
/// `TYPES` and then `text`, checked as the module `lib.App`. Every declaration but those with a written hole is admitted.
/// A block's parameter over the interval is dropped and kept like any other.
/// A lemma of a block whose statement mentions the block's `up`, which ignores the block's proof `w`; and what is needed to rewrite by it.
/// A level parameter that only a dropped parameter's type names stays on the twin, unused.
/// A mention from a block inside the abbreviation's own cites the twin too. From a block that shares only some of the abbreviation's parameters it does not.
/// A mention from inside the block is the twin at the used variables: so a lemma's type does not carry the block's proof. A mention that an
/// A parameter that the type of a used parameter mentions is used: `T` stands in no term of `by-a-type`, only in the types of `pf` and `f`. So is a parameter
/// A sibling is cited by its twin, so it brings only what it uses: the set goes through siblings with no rule of its own.
/// abbreviation of the block. Nested, no level's type holds the proof of the level before.
/// An `unfold … in` is lifted to a definition that antt makes, in the signature too: so no twin. (A twin's type would name what is admitted only later.)
/// author writes outside the block, at all the arguments, stays as written.
/// checks either proof, but the term is another than before there were twins, when `b` was read off the goal.
/// Every twin that the session admitted, by its abbreviation's name as the file writes it.
/// How many Πs lead `t`.
/// hypotheses and the list. Where none fits, the text is refused, and the refusal says what to write. Written, listed or in reach, it is taken. (Before there were twins the first two were admitted.)
/// lemma's arguments left open, no longer read `w` off a goal that an author wrote `up a (mkW a)`: it is a side condition, looked for among the
/// may name and its readers may not. The private abbreviation beside it gets one.
/// No twin for a `pub` abbreviation that names something private with no body to show. Here that is a data type of the module above, which this module
/// No twin: for what uses all of its block; outside a block; for an abstract definition; for an abbreviation by clauses that match, which a print may
/// not write out; for one with a hole. (The members of a `mutual` block go another road, which plans none.) A private one may name a private type.
/// shorthand. `Tw`, declared beside them, gets its own.
/// that holds its body.)
/// that the signature alone mentions.
/// The block's level parameters all stay, and an abbreviation's own parameters come after the kept ones.
/// The case that the twin was made for, in small: a lemma of a block that takes the proof before it, and whose type cites an
/// The definitions that `t` names.
/// The same cost where two hypotheses fit: which of them is taken no longer goes by the goal's spelling. The statement proved is the same, and the kernel
/// The twin is over the used parameters alone. The abbreviation keeps its type, and is the twin at those parameters.
/// The type of the block's FIRST parameter may bind variables of its own. (It stands under no parameter, so the count of parameters before it is 0.)
/// the value of an `open` line. Nor does `starred`, whose body names that value, a definition that antt made: so it is no plain
/// What `name`'s body says as a wrapper, held to be the wrapper of its own twin.
/// What antt itself declares in a block gets no twin, though it unfolds everywhere and may leave parameters unused:
/// WHAT THE TWIN COSTS A TEXT. The lemma's statement no longer shows `w`. So `rw lem` and `simp lem` from outside the block, with the
/// Whether the kernel's type of `lemma` names the abbreviation `h`, and whether it names `h`'s twin. (An abstract definition's type also names the definition
abbrev by : (a : ℕ) (b c : W a) → D a → D (up a b)
abbrev g-id : (n : ℕ) → g n ≡ n
abbrev mk : {A : Type 0} → (A → A → A) → Ops A
abbrev outside-a-block : Ty → Ty
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
by a b c x = {right_hand_side}
by-rw : (a : ℕ) → D a → D (up a (mkW a))
by-rw a x = rw lem x
by-simp : (a : ℕ) → D a → D (up a (mkW a))
by-simp a x = simp lem x
const A_LEMMA: &str = "\
const TYPES: &str = "\
data D : ℕ → Type 0 where
data D : ℕ → Type 0 where
data Hidden : Type 0 where
data N2 : Type 0 where
data P : Ty → Type 0 where
data Q : Ty → Type 0 where
data Ty : Type 0 where
data W : ℕ → Type 0 where
data Way : ℕ → Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
fn a_level_that_only_a_dropped_parameter_names() {
fn a_mention_from_inside_the_block_cites_the_twin() {
fn a_nest_of_lemmas_does_not_carry_its_proofs_in_its_types() {
fn a_parameter_over_the_interval() {
fn a_pub_one_that_names_what_its_readers_may_not_gets_none() {
fn a_sibling_brings_only_what_it_uses() {
fn all_twins(c: &Checked) -> Vec<String> {
fn an_argument_that_only_an_unused_position_showed_is_a_side_condition() {
fn an_unfold_in_the_signature() {
fn body_of(c: &Checked, d: DefId) -> TmId {
fn checked(text: &str) -> Checked {
fn checked_whatever_it_says(text: &str) -> Checked {
fn cites(c: &Checked, lemma: &str, h: &str) -> (bool, bool) {
fn definition(c: &Checked, name: &str) -> DefId {
fn levels_and_own_parameters() {
fn named_in(c: &Checked, t: TmId) -> Vec<DefId> {
fn nested_blocks() {
fn of_two_hypotheses_that_fit_the_goals_spelling_does_not_choose() {
fn pis(c: &Checked, mut t: TmId) -> u32 {
fn the_first_parameters_type_binds_a_variable() {
fn the_two_items() {
fn twin(c: &Checked, name: &str) -> Option<DefId> {
fn twin_name(h: &str) -> String {
fn type_of(c: &Checked, d: DefId) -> TmId {
fn what_antt_declares_in_a_block_gets_none() {
fn what_counts_as_used() {
fn who_gets_none() {
fn wrapper(c: &Checked, name: &str) -> Wrapper {
from lib.Low use S
g : ℕ → ℕ
g n = n
g-id n = refl
in-reach : (a : ℕ) (w : W a) → D a → D (up a (mkW a))
in-reach a w x = rw lem x
infix 4 ◌≡◌
infixl 6 ◌+◌
listed : (a : ℕ) → D a → D (up a (mkW a))
listed a x = rw (lem, mkW a) x
mk f = record { op = f }
mod _ (a : U) (b : U) where
mod _ (f : (x : Ty) → P x) (U : Ty) where
mod _ (f : 𝕀 → Ty) (i : 𝕀) (T : Ty) where
mod _ (n : ℕ) (m : ℕ) where
mod _ (n : ℕ) (w : W n) where
mod _ (n : ℕ) (w : Way n) where
mod _ (T : Ty) (pf : P T) (f : P T → Ty) (U : Ty) where
mod _ (T : Ty) (pf : P T) (U : Ty) where
mod _ (T : Ty) (pf : P T) where
mod _ (T : Ty) (pf : P T) where
mod _ (T : Ty) (pf : P T) where
mod _ (T : Ty) (pf : P T) where
mod _ (T : Ty) (u : N2) (m : N2 → N2 → N2) where
mod _ {ℓ} (A : Type ℓ) (a : A) (T : Ty) where
mod _ {ℓ} (A : Type ℓ) (T : Ty) where
outside : (T : Ty) (pf : P T) → Q (h T pf) → Ty
outside T pf _ = T
outside-a-block _ = unit
pub data U : Type 0 where
record Ops (A : Type 0) : Type 0 where
refl {a = a} = λ _. a
suc m + n = suc (m + n)
three : Way (suc (suc (suc zero)))
three = next _ (next _ (next _ base))
unfolding g
use antt_terms::globals::DefBody;
use antt_terms::syntax::{DefId, Tm, TmId};
use crate::elab::twin::{Wrapper, wrapper_of};
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
written : (a : ℕ) → D a → D (up a (mkW a))
written a x = rw (lem a (mkW a)) x
zero + n = n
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
◌+◌ : ℕ → ℕ → ℕ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
