


















                        at: FaultAt::Door,
                        declaration: "dO".to_string(),
                    &text,
                    crate::session::CheckOptions::on(stack),
                    Fault {
                    },
                "record R : Type 0 where\n  double : ℕ\nmod _ (r : R) where\n  unfolding double\n  a : {TWO}\n  a = refl\n  open r use double\n"
                ),
                false => check_file(&text, stack),
                format!("@{{{n}}}"),
                format!("{n}.@unfolding"),
                n.to_string(),
                true => check_file_with_fault(
             abbrev T : Type 0\n  T = ℕ\n  t : T\n{each}  t = n\n  mod _ where\n{inner}    c : double one ≡ suc (suc zero)\n{both}    c = refl\n  \
             mutual\n{of_mutual}    f : {TWO}\n    f = refl\n  d : {TWO}\n{each}  d = refl\nafter : ℕ\nafter = double zero\n"
            "`a`",
            "`abbrev` stands on the block (`abbrev mutual`) and not on a member",
            "`unfoldable` stands on the block (`unfoldable mutual`) and not on a member",
            "`xO` is a function of the `mutual` block that this line belongs to",
            "a local variable",
            "a",
            "a",
            "a",
            "a",
            "a",
            "b",
            "double (suc zero) ≡ suc (suc zero)"
            "double",
            "further down",
            "holds only data types, which have no body to unfold: remove `abbrev`",
            "holds only data types, which have no body to unfold: remove `unfoldable`",
            "holds only data types, which have no body to unfold: remove `unfolding`",
            "it has one `unfolding` line, which comes first inside the block",
            "it has one `unfolding` line, which comes first inside the block",
            "it unfolds everywhere already and `unfoldable` has nothing to allow",
            "mod _ (x : ℕ) where\n  unfolding x\n  a : ℕ\n  a = zero\n".to_string(),
            "mod _ where\n  unfolding a\n  a : ℕ\n  a = zero\n".to_string(),
            "one : ℕ\none = suc zero\n\nmod _ (n : ℕ) where\n{block}  data P : Type 0 where\n    p : P\n  a : {TWO}\n{each}  a = refl\n  b : one ≡ suc zero\n  unfolding one double\n  b = refl\n  \
            "through",
            "unfolding dO\n",
            "unfolding double",
            "unfolding double",
            "{f} has a symbol of its own"
            "{marks}mutual\n{line}  data P : Type 0 where\n    p : P\n  f : P → ℕ\n  f p = zero\nafter : ℕ\nafter = zero\n"
            "{marks}mutual\n{line}  data xE : Type 0 where\n    p : xE\n    q : Q → xE\n  data Q : Type 0 where\n    r : xE → Q\n"
            (d.name.clone(), words.unwrap_or_default())
            ),
            [
            ["@{dE,dO}", "dE", "dE.@unfolding", "dO"].map(|n| c.globals.name_taken(&super::own(n)))
            ]
            block("", "  unfolding xO\n", "x"),
            block("unfoldable abbrev ", "", "x"),
            data("", "  unfolding double\n"),
            data("abbrev ", ""),
            data("unfoldable ", ""),
            format!(
            format!("{head}  a : (p : {TWO}) → p ≡ refl → ℕ\n  a _ _ = zero\n"),
            format!("{head}  a : ℕ\n  a = zero\nb : {TWO}\nb = refl\n"),
            format!("{head}  abbrev a : {TWO}\n  a = refl\n"),
            format!("{n} {:?}", item(n.clone()).map(hashes))
            g.lookup(&super::own(&format!("@{{{f}}}"))).is_none(),
            late,
            let c = match fault {
            let hashes = |d| (c.globals.iface_hash(d), c.globals.body_hash(d));
            let text = format!("{PRE}{}", block("", "", "d"));
            let words = d.errors.first().map(|e| e.message.finding());
            member("", "  unfolding double\n"),
            member("abbrev ", ""),
            member("unfoldable ", ""),
            panic!("{f} has no face")
            };
         with : bE (es (os ez)) ≡ suc (suc zero)\nunfolding double\nwith = refl\n\
         without : bE (es (os ez)) ≡ suc (suc zero)\nwithout = refl\n",
        "    unfolding double\n",
        "    unfolding one double\n",
        "",
        "",
        "mod _ where\n  infix 4 ◌≡◌\n  unfolding double\n  a : ℕ\n  a = zero\n".to_string(),
        "unfolding double\na : ℕ\na = zero\n".to_string(),
        "{:?}",
        "{d}{}{}{}{}",
        "{marks}mutual\n{line}  {p}E : E → ℕ\n  {p}E ez = zero\n  {p}E (es o) = suc ({p}O o)\n  {p}O : O → ℕ\n  {p}O (os e) = suc ({p}E e)\n"
        "{words}"
        "{}abbrev k : ℕ\nunfolding dE\nk = dE ez\n\nstuck : k ≡ zero\nstuck = refl\n",
        "{}{}plain : aE (es (os ez)) ≡ suc (suc zero)\nplain = refl\n\
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("", "  unfolding double\n"),
        ("", ""),
        ("abbrev ", ""),
        ("unfoldable ", ""),
        (c.decls.iter().flat_map(|d| &d.notes)).filter(|n| n.1.contains("the name does nothing"));
        )
        )
        ));
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        .collect()
        .collect()
        .flat_map(|n| {
        .map(|d| {
        .map(|n| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(g.def(item(&format!("{f}.@unfolding"))).is_some());
        assert!(g.lookup(&super::own(s)).is_none(), "{s}");
        assert!(refused[0].1.contains(words), "{text}: {refused:?}");
        assert!(refused[0].1.contains(words), "{text}: {refused:?}");
        assert!(said.contains("first in a `mod _ where` block"), "{text}");
        assert_eq!(names, ["P", "f"], "{marks}{line}");
        assert_eq!(refused.len(), 1, "{text}: {refused:?}");
        assert_eq!(refused.len(), 2, "{text}: {refused:?}");
        assert_eq!(refused[0].0, "xE", "{text}: {refused:?}");
        assert_eq!(refused[0].0, who, "{text}: {refused:?}");
        assert_eq!(sealed.body, DefBody::Sealed, "{f}");
        assert_eq!(ts.get(face), Tm::CofSym(symbol), "{f}");
        block("", "", "d")
        block("", "", "x").replace("  xE : E → ℕ\n", &format!("  {mark}xE : E → ℕ\n{under}"))
        block("abbrev ", "  unfolding double\n", "b"),
        block("abbrev ", "", "a"),
        body("aE")
        check_file(&format!("{PRE}{text}"), antt_terms::StackBudget::UNLIMITED)
        crate::elab::symbol_members("lib.M.@{even,odd}"),
        format!(
        format!(
        format!("{head}  unfolding refl\n  a : ℕ\n  a = zero\n"),
        lemma(
        lemma("by-e", "unfolding dE\n", "dO (os ez) ≡ suc zero"),
        lemma("by-o", "unfolding dO\n", "dE (es (os ez)) ≡ suc (suc zero)"),
        lemma("stuck", "", "dE ez ≡ zero"),
        let c = run(format!(
        let c = run(format!("{text}after : ℕ\nafter = zero\n"));
        let c = run(text.clone());
        let names: Vec<String> = refused(&c).into_iter().map(|r| r.0).collect();
        let refused = refused(&c);
        let refused = refused(&run(text.clone()));
        let said = format!("{:?}{:?}", c.stopped, c.decls);
        let sealed = g.def(item(f)).expect("admitted");
        let Tm::SubTy(_, face, _) = ts.get(sealed.ty) else {
        line,
        matches!(body("aE"), DefBody::Checked(_)),
        panic!("no symbol")
        panic!("{refused:?}")
        panic!("{refused:?}")
        sealed_as(&by_the_blocks, &names),
        sealed_as(&written_out, &names)
        Some(("lib.M.", vec!["even", "odd"]))
        words.contains("`dE` (which belongs to the `mutual` block of `dE` and `dO`"),
        |name: &str, line: &str, claim: &str| format!("{name} : {claim}\n{line}{name} = refl\n");
        })
        })
        })
        })
        };
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
    (names.iter())
    )
    ));
    ));
    ));
    ));
    );
    );
    );
    );
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |_| {
    assert!(
    assert!(
    assert!(!words.contains("belongs to"), "{words}");
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(words.contains("`k` does not unfold here"), "{words}");
    assert_eq!(
    assert_eq!(
    assert_eq!(*body("bE"), DefBody::Sealed);
    assert_eq!(at, ["refl"]);
    assert_eq!(crate::elab::symbol_members("lib.M.even"), None);
    assert_eq!(held(false), [true; 4]);
    assert_eq!(held(true), [false; 4]);
    assert_eq!(help.and_then(|h| h.line.as_deref()), Some("unfolding one"));
    assert_eq!(name, "stuck");
    assert_eq!(name, "stuck");
    assert_eq!(names, ["without"]);
    assert_eq!(refused(&by_the_blocks), []);
    assert_eq!(refused(&c), []);
    assert_eq!(ts.get(bound), Tm::CofSym(item("@{double}")));
    assert_eq!(written("@{double}"), "double");
    assert_eq!(written("@{even,odd}"), "{even, odd}");
    assert_eq!(written("lib.M.@{double}"), "lib.M.double");
    assert_eq!(written("lib.M.@{◌+◌,in}"), "lib.M.{◌+◌, «in»}");
    for (marks, line) in [
    for (text, who, words) in [
    for (text, words) in [
    for f in ["dE", "dO"] {
    for s in ["@{aE,aO}", "@{bE,bO}"] {
    for text in [
    format!(
    let (g, ts) = (&c.globals, c.globals.terms());
    let [(name, words)] = &refused[..] else {
    let [(name, words)] = &refused[..] else {
    let at: Vec<&str> = notes.map(|n| n.0.text(&whole)).collect();
    let body = |n: &str| &g.def(g.lookup(&super::own(n)).expect(n)).expect(n).body;
    let by_the_blocks = run(text(line, "", "    unfolding one\n", "", ""));
    let c = run(block("", "  unfolding double\n", "d"));
    let c = run(format!(
    let c = run(format!(
    let c = run(format!(
    let c = run(text.to_string());
    let d = block("", "  unfolding double\n", "d");
    let data = |marks: &str, line: &str| {
    let DefBody::Symbol(bound) = g.def(symbol).expect("admitted").body else {
    let g = &c.globals;
    let head = "mod _ where\n  unfolding double\n";
    let held = |fault: bool| {
    let help = c.decls.last().and_then(|d| d.unfolding_help.as_ref());
    let item = |n: &str| g.lookup(&super::own(n)).unwrap_or_else(|| panic!("no {n}"));
    let item = |n: String| c.globals.lookup(&super::own(&n));
    let late = block("", "", "x").replace("  xO : O → ℕ\n", "  unfolding double\n  xO : O → ℕ\n");
    let lemma =
    let line = "  unfolding double\n";
    let member = |mark: &str, under: &str| {
    let names = ["a", "b", "T", "t", "c", "f", "d", "after"];
    let names: Vec<String> = refused(&c).into_iter().map(|r| r.0).collect();
    let notes =
    let refused = refused(&c);
    let refused = refused(&c);
    let symbol = item("@{dE,dO}");
    let text = "one : ℕ\none = suc zero\nmod _ where\n  unfolding refl double\n  a : ℕ\n  a = zero\n  b : ℕ\n  b = zero\n  c : double one ≡ suc (suc zero)\n  c = refl\n";
    let text = |block: &str, each: &str, inner: &str, both: &str, of_mutual: &str| {
    let whole = format!("{PRE}{text}");
    let written_out = run(text(
    use antt_text::digest::Hashed as _;
    use crate::names::written;
    }
    }
    }
    }
    }
    }
    })
    };
    };
    };
    };
    };
    };
    };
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
//! A `mutual` block of functions unfolds as a whole (spec §4.14): one symbol, every member sealed under it, what is
//! said of bodies said of the block.
/// `abbrev mutual`: no symbol. With no line the functions are ordinary definitions; with one they unfold exactly where what it names does.
/// `{marks}mutual`, then `line`, then two functions `{p}E` and `{p}O` that call each other.
/// A block of data types AND functions is refused whole, as ever, whatever stands at its head; the file goes on.
/// A name that does nothing on the line is told of once, at the line. The line that a refusal advises leaves the block's names out.
/// face, and is no member.
/// file goes on.
/// How a text shows a symbol's name: the one definition, or the set, each name written as a text writes it.
/// It reaches no signature, no `abbrev` and nothing after the block, and it stands first or nowhere.
/// names the whole block.
/// Only a function of the block is said to belong to it. An `abbrev` whose line names a block's function has the block's symbol for its
/// sealed constant whose face is that symbol, over a definition of its own that holds its body.
/// The block is one unit: if the kernel refuses its second function, the symbol and the first function's two items go too.
/// The declarations that are not admitted, each with its first error's words.
/// The hashes of each of `names`, of its symbol and of the definition that holds its body.
/// The kernel gets ONE symbol for the block, named after all its functions and bounded by what the block's line names. Each function is a
/// The line of a `mod _` block is the line written on each definition in it, in inner blocks and on `mutual` blocks too.
/// To name either function on a line unfolds both, and what the block's own line names. With no line a function is stuck, and the refusal
/// What is said of bodies is said of the block, once, at its head. Each misplacement is refused in words, on a function of the block, and the
/// ℕ, paths with `refl`, the two sorts `E` and `O` of one mutual signature, and an abstract `double`.
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\nmutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n";
const TWO: &str = "double (suc zero) ≡ suc (suc zero)";
fn a_block_has_one_symbol_and_each_function_is_sealed_under_it() {
fn a_block_that_the_kernel_refuses_leaves_nothing() {
fn a_mark_or_a_line_in_the_wrong_place_is_refused() {
fn a_mixed_block_is_refused_in_words_whatever_its_marks() {
fn a_symbols_name_is_shown_as_what_unfolds_under_it() {
fn an_abbreviation_block_has_no_symbol() {
fn block(marks: &str, line: &str, p: &str) -> String {
fn refused(c: &Checked) -> Vec<(String, String)> {
fn run(text: String) -> Checked {
fn sealed_as(c: &Checked, names: &[&str]) -> Vec<String> {
fn the_line_of_a_module_block_is_each_definition_s() {
fn the_line_of_a_module_block_reaches_no_further() {
fn to_name_one_function_unfolds_the_block() {
fn what_is_said_of_a_block_s_line_is_said_once() {
fn what_merely_unfolds_a_block_is_not_said_to_belong_to_it() {
use antt_terms::globals::DefBody;
use antt_terms::syntax::Tm;
use crate::session::{Checked, Fault, FaultAt, Status, check_file, check_file_with_fault};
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
