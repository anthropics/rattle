// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which `unfolding` line does a refused declaration need? (spec §4.14, "What a refusal asked for".) A refusal holds the
//! abstract definitions that it waited on, as data, and the session says what came of running the declaration again with them unfolded.

use crate::elab::error::Related;
use crate::hash::Map;
use crate::report::{HelpOutcome, TRIAL_RUNS, TRIAL_SHARE, UnfoldingHelp};
use crate::session::{
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
};
use antt_text::digest::Hashed as _;

/// ℕ, pairs of types by a function of a Boolean, paths with `refl`, and four abstract definitions: `double`; `twice`, whose own line
/// names `double`; `flag`, a Boolean; `Pick`, a type that is computed from a Boolean.
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\ntwice : ℕ → ℕ\nunfolding double\ntwice n = double n\n\nflag : Bool\nflag = true\n\nPick : Bool → Type 0\nPick true = ℕ × ℕ\nPick false = ℕ\n\n";

fn run(text: &str) -> Checked {
    let text = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| check_file_with(&text, CheckOptions::on(stack)))
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
}

/// The short names of what `d`'s first error asked for.
fn asked(d: &DeclReport) -> Vec<String> {
    (d.errors[0].related.iter())
        .filter_map(|r| match r {
            Related::Abstract { definition } | Related::Guessed { definition } => {
                Some(definition.rsplit('.').next().unwrap().to_string())
            }
            _ => None,
        })
        .collect()
}

fn help(d: &DeclReport) -> &UnfoldingHelp {
    (d.unfolding_help.as_deref())
        .unwrap_or_else(|| panic!("no help for {}: {:?}", d.name, d.errors))
}

fn added(h: &UnfoldingHelp) -> Vec<&str> {
    (h.added.iter())
        .map(|a| a.declared_as.as_deref().unwrap())
        .collect()
}

/// A proof by computation with no line: the refusal asks for the definition that stands between the two sides, the run with it on the
/// line is admitted, and the declaration is refused all the same. Nothing of the run is left in the kernel.
#[test]
fn a_proof_by_computation_is_told_its_line() {
    let c = run("four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nfour = refl\n");
    let d = decl(&c, "four");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(added(h), ["double"]);
    assert_eq!(h.line.as_deref(), Some("unfolding double"));
    assert!(h.steps > 0);
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n
                .contains("That run had the line `unfolding double` under its signature.")),
        "{:?}",
        d.notes
    );
    assert!(c.globals.lookup(&super::own("four")).is_none());
    assert!(c.globals.lookup(&super::own("four.@unfolding")).is_none());
}

/// The line that it is told does admit it.
#[test]
fn the_line_that_is_told_is_enough() {
    let c = run(
        "four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\nunfolding double\nfour = refl\n",
    );
    let d = decl(&c, "four");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert!(d.unfolding_help.is_none());
}

/// A composition's tube that starts at its cap only where a definition unfolds: the refusal asks for it, as a path's boundary does.
/// So does a tube that agrees with an earlier one only there, and a face of a system. The two sides are called by
/// what they are where the session tells what they compute to.
#[test]
fn a_tube_that_does_not_start_at_its_cap_is_told_its_line() {
    let (two, four) = ("suc (suc zero)", "suc (suc (suc (suc zero)))");
    let c = run(&format!(
        "n2 : ℕ\nn2 = {two}\n\nn4 : ℕ\nn4 = {four}\n\n\
         cap : (i : 𝕀) → ℕ\nunfolding n2 n4\ncap i = hcom 0 1 n4 [ i = 0 ↦ j. double n2 ]\n\n\
         line : 𝕀 → ℕ\nline j = {four}\n\nabbrev wl : 𝕀 → ℕ\nwl j = line j\n\n\
         tubes : (i k : 𝕀) → ℕ\ntubes i k = hcom 0 1 (line 0) [ i = 0 ↦ j. wl j | k = 0 ↦ j. line 0 ]\n\n\
         faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → ℕ\nunfolding n2 n4\nfaces i k = [ i = 0 ↦ n4 | k = 0 ↦ double n2 ]\n"
    ));
    for (name, on, line, sides) in [
        (
            "cap",
            "double",
            "unfolding n2 n4 double",
            Some("`double 2` (this tube) and `4` (the cap)"),
        ),
        ("tubes", "line", "unfolding line", None),
        (
            "faces",
            "double",
            "unfolding n2 n4 double",
            Some("`double 2` (this face) and `4` (the earlier face)"),
        ),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(
            d.errors[0].kind.name(),
            "BoundaryMismatch",
            "{:?}",
            d.errors
        );
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        let h = help(d);
        assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
        assert_eq!(h.line.as_deref(), Some(line));
        let words = d.errors[0].words().into_owned();
        // (what the two compute to is told where that says more than the sentence does)
        assert!(sides.is_none_or(|s| words.contains(s)), "{name}: {words}");
    }
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    assert!(
        said("cap").contains("this tube starts with `double n2`"),
        "{}",
        said("cap")
    );
    assert!(
        said("tubes").contains("tubes must agree"),
        "{}",
        said("tubes")
    );
}

/// The words have steps of their own: under each step limit at which such a refusal is found, it says all that it says under none.
#[test]
fn no_step_limit_cuts_the_words_of_a_tubes_refusal() {
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndbl : N → N\ndbl n = n\n\n\
                cap : (i : 𝕀) → N\ncap i = hcom 0 1 (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n\n\
                faces : (i k : 𝕀) → [ i = 0 ∨ k = 0 ] → N\nfaces i k = [ i = 0 ↦ s (s z) | k = 0 ↦ dbl (s z) ]\n";
    let said: Vec<String> = antt_terms::with_large_stack(move |stack| {
        (1..400)
            .step_by(7)
            .flat_map(|steps| {
                let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
                let c = check_file_with(text, CheckOptions::under(limits));
                ["cap", "faces"].map(|name| decl(&c, name).errors[0].clone())
            })
            .filter(|e| e.kind.name() == "BoundaryMismatch")
            .map(|e| e.words().to_string())
            .collect()
    });
    let sentences = [
        "this tube starts with `dbl 2` (at `j = 0`), but the cap is `4` there",
        "this face is `dbl 1`, but the earlier face on `i = 0` is `2` there",
    ];
    for sentence in sentences {
        assert!(
            said.iter().any(|words| words.contains(sentence)),
            "{said:?}"
        );
    }
    let whole = |words: &String| sentences.iter().any(|it| words.contains(it));
    assert!(said.iter().all(whole), "{said:?}");
}

/// A pattern that does not fit the type of its place, where that type is only sealed: the refusal asks for the definition that the type
/// waits on, as the elaborator's other refusals about a type's shape do. One row for each site that asks.
#[test]
fn a_pattern_at_a_sealed_type_is_told_its_line() {
    let c = run(
        "Two : Type 0\nTwo = ℕ × ℕ\n\nNat : Type 0\nNat = ℕ\n\ndata Void : Type 0 where\n\nNo : Type 0\nNo = Void\n\n\
         fst : Two → ℕ\nfst (a , b) = a\n\n\
         pred : Nat → ℕ\npred zero = zero\npred (suc n) = n\n\n\
         out : No → ℕ\nout x = elim x [ ]\n\n\
         Fun : Type 0\nFun = ℕ → ℕ\n\nmore : ℕ → Fun\nmore zero b = b\nmore (suc a) b = a\n\n\
         stated : Nat → ℕ\nstated x = elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ n ]\n\n\
         inferred : Nat → ℕ\ninferred x = let y = elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ n ] in y\n\n\
         bare : Fun\nbare = elim [ zero ↦ zero | suc n ↦ n ]\n",
    );
    for (name, kind, on) in [
        ("fst", "ExpectedRecord", "Two"),
        ("pred", "ExpectedDataType", "Nat"),
        ("out", "ExpectedDataType", "No"),
        ("more", "ExpectedFunctionType", "Fun"),
        ("stated", "ExpectedDataType", "Nat"),
        ("inferred", "ExpectedDataType", "Nat"),
        ("bare", "ExpectedFunctionType", "Fun"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.errors[0].kind.name(), kind, "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        let h = help(d);
        assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
        assert_eq!(h.line.as_deref(), Some(&*format!("unfolding {on}")));
        let words = d.errors[0].words().into_owned();
        assert!(
            words.contains(&format!("{on}`, which does not unfold here")),
            "{name}: {words}"
        );
    }
}

/// The same where the variable is bound anew by a split on a path constructor before it, so that its type is asked for with that split's cubes opened.
#[test]
fn a_pattern_at_a_sealed_type_behind_a_path_constructor_is_told_its_line() {
    let c = run(
        "data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
         Two : Type 0\nTwo = ℕ × ℕ\n\nNat : Type 0\nNat = ℕ\n\n\
         F : S¹ → Type 0\nF base = Two\nF (loop i) = Two\n\nG : S¹ → Type 0\nG base = Nat\nG (loop i) = Nat\n\n\
         f : (s : S¹) → F s → ℕ\nunfolding F\nf base (a , b) = a\nf (loop i) (a , b) = a\n\n\
         g : (s : S¹) → G s → ℕ\nunfolding G\ng base zero = zero\ng base (suc n) = n\ng (loop i) zero = zero\ng (loop i) (suc n) = n\n",
    );
    for (name, kind, on, line) in [
        ("f", "ExpectedRecord", "Two", "unfolding F Two"),
        ("g", "ExpectedDataType", "Nat", "unfolding G Nat"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.errors[0].kind.name(), kind, "{:?}", d.errors);
        assert_eq!(asked(d), [on], "{:?}", d.errors);
        let h = help(d);
        assert_eq!(h.outcome, HelpOutcome::Admitted, "{h:?}");
        assert_eq!(h.line.as_deref(), Some(line));
    }
}

/// A named pattern for which the type has no implicit argument: no line cures it, so it asks for nothing, and what is left of the type, which nothing has
/// looked at, is not computed for it.
#[test]
fn a_named_pattern_with_no_implicit_argument_asks_for_nothing() {
    let c = run(
        "Fun : Type 0\nFun = ℕ → ℕ\n\nimp : ℕ → Fun\nimp {x = a} zero = zero\nimp {x = a} (suc b) = b\n",
    );
    let d = decl(&c, "imp");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.errors[0].kind.name(), "TypeMismatch");
    assert_eq!(asked(d), [""; 0], "{:?}", d.errors);
    assert!(d.unfolding_help.is_none(), "{:?}", d.unfolding_help);
    let words = d.errors[0].words().into_owned();
    assert!(!words.contains("does not unfold"), "{words}");
}

/// Where the walk over a mismatch's two sides finds nothing, it is made once more, and "waits on" then follows the Kan operations too: a
/// coercion to its line of types and then to the term that it carries, a composition to its type and then to its cap, and `vproj`, `cap` and `tcoe`
/// to what they take apart. In none of these texts does the refused declaration mention the definition, so no hint names it.
#[test]
fn what_a_stuck_kan_operation_waits_on_is_asked_for() {
    for (text, name, on) in [
        (
            "Same : ℕ ≡ ℕ\nSame = refl\n\nabbrev carry : ℕ → ℕ\ncarry a = coe 0 1 (i. Same i) a\n\nmoved : carry zero ≡ zero\nmoved = refl\n",
            "moved",
            "Same",
        ),
        (
            "data Bx (A : Type 0) : Type 0 where\n  mk : A → Bx A\n\nsb : Bx ℕ\nsb = mk zero\n\nabbrev mv : Bx ℕ\nmv = coe 0 1 (i. Bx ((refl {a = ℕ}) i)) sb\n\ntc : mv ≡ mk zero\ntc = refl\n",
            "tc",
            "sb",
        ),
        (
            "record One : Type 0 where\n\nT : Type 0\nT = One\n\nabbrev U : Type 0\nU = T\n\nabbrev sq : U → 𝕀 → U\nsq a i = hcom 0 1 a [ i = 0 ↦ _. a ]\n\nhc : (a : U) (i : 𝕀) → sq a i ≡ a\nhc a i = refl\n",
            "hc",
            "T",
        ),
        (
            "sn : ℕ\nsn = zero\n\nabbrev hn : 𝕀 → ℕ\nhn i = hcom 0 1 sn [ i = 0 ↦ _. sn ]\n\nhd : (i : 𝕀) → hn i ≡ zero\nhd i = refl\n",
            "hd",
            "sn",
        ),
        (
            "abbrev Pth : (A : Type 0) → A → A → Type 0\nPth A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × Pth B (f a) b\n\nabbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Pth C x c)\n\nabbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\nvvv : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e\nvvv A B e i a = vin i a (e.0 a)\n\nabbrev vw : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → B\nvw A B e i a = vproj i (vvv A B e i a) e\n\nvp : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → vw A B e i a ≡ e.0 a\nvp A B e i a = refl\n",
            "vp",
            "vvv",
        ),
        (
            "abbrev Cm : 𝕀 → Type 0\nCm j = hcom 0 1 ℕ [ j = 0 ↦ z. ℕ ]\n\ncv : (j : 𝕀) → Cm j\ncv j = ([ j = 0 ↦ zero ], zero)\n\nabbrev capv : 𝕀 → ℕ\ncapv j = cap (cv j)\n\ncp : (j : 𝕀) → capv j ≡ zero\ncp j = refl\n",
            "cp",
            "cv",
        ),
        (
            "data Ix (A : Type 0) : ℕ → Type 0 where\n  mkI : Ix A zero\n\nsv : Ix ℕ zero\nsv = mkI\n\nabbrev mvI : Ix ℕ zero\nmvI = coe 0 1 (i. Ix ((refl {a = ℕ}) i) zero) sv\n\nabbrev mvJ : Ix ℕ zero\nmvJ = coe 0 1 (i. Ix ((refl {a = ℕ}) i) zero) mkI\n\ntj : mvI ≡ mvJ\ntj = refl\n",
            "tj",
            "sv",
        ),
    ] {
        let c = run(text);
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert!(
            !d.errors[0].words().contains("does not unfold here"),
            "{name}"
        );
        assert_eq!(asked(d), [on], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs),
            (&HelpOutcome::Admitted, 1),
            "{name}: {h:?}"
        );
        assert_eq!(
            h.line.as_deref(),
            Some(&*format!("unfolding {on}")),
            "{name}"
        );
    }
}

/// antt tries what its own hint advises. A λ against a variable: neither waits on anything, so the walks find nothing, and the
/// refusal's words say that `both` does not unfold here. That is asked for and tried. Where the two are different whatever unfolds, the
/// trial says so. The arguments of a variable's call are no ground to give up: `g zero` and `g (suc zero)` are equal at a record type with no fields.
#[test]
fn what_a_refusals_own_hint_advises_to_unfold_is_tried() {
    let c = run("both : (ℕ → ℕ) → ℕ → ℕ\nboth f x = f x\n\n\
         eta : (f : ℕ → ℕ) → (λ x. both f x) ≡ f\neta f = refl\n\n\
         wrong : (f : ℕ → ℕ) → (λ x. suc (both f x)) ≡ f\nwrong f = refl\n\n\
         record One : Type 0 where\n\ndata Q (u : One) (h : ℕ → ℕ) : Type 0 where\n  mkQ : Q u h\n\n\
         onefold : (g : ℕ → One) (f : ℕ → ℕ) → Q (g zero) (λ x. both f x) → Q (g (suc zero)) f\nonefold g f q = q\n");
    for (name, outcome) in [
        ("eta", HelpOutcome::Admitted),
        ("wrong", HelpOutcome::StillRefused),
        ("onefold", HelpOutcome::Admitted),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert!(d.errors[0].words().contains("`both` does not unfold here"));
        assert_eq!(asked(d), ["both"], "{:?}", d.errors);
        let h = help(d);
        assert_eq!((&h.outcome, h.runs), (&outcome, 1), "{h:?}");
    }
}

/// A type that is wanted in head form and waits on a definition that the text does not mention at that place: `Pick` is on
/// the line, and `Pick flag` waits on `flag`. The line is given whole: what is written first, then what is added.
#[test]
fn a_stuck_type_asks_for_what_it_waits_on() {
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , zero)\n");
    let d = decl(&c, "pair");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["flag"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(h.line.as_deref(), Some("unfolding Pick flag"));
}

/// So does a type that was synthesized and is then taken apart: what is applied, what is projected from by place or by
/// field, and the signature that a clause's pattern binds from.
#[test]
fn a_stuck_type_that_is_taken_apart_asks_too() {
    let c = run(
        "Fun : Type 0\nFun = ℕ → ℕ\n\nrecord R : Type 0 where\n  f : ℕ\n\nRR : Type 0\nRR = R\n\n\
         app : Fun → ℕ\napp g = g zero\n\nleft : Pick true → ℕ\nleft p = p.0\n\nget : RR → ℕ\nget r = r.f\n\n\
         same : Fun\nsame n = n\n",
    );
    for (name, waits_on) in [
        ("app", "Fun"),
        ("left", "Pick"),
        ("get", "RR"),
        ("same", "Fun"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert_eq!(asked(d), [waits_on], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs),
            (&HelpOutcome::Admitted, 1),
            "{name}: {h:?}"
        );
        assert_eq!(added(h), [waits_on], "{name}");
    }
}

/// Definitions that unfold everywhere: `big n` is 2ⁿ, whose normal form takes more steps than a display may for `n = 18`; `pick` takes its first
/// argument apart and never looks at its second; `program` hides `flag'`, an abstract number, from whoever reads the text.
const HEAVY: &str = "abbrev twofold : ℕ → ℕ\ntwofold zero = zero\ntwofold (suc n) = suc (suc (twofold n))\n\nabbrev big : ℕ → ℕ\nbig zero = suc zero\nbig (suc n) = twofold (big n)\n\nabbrev pick : ℕ → ℕ → ℕ\npick zero m = zero\npick (suc n) m = zero\n\nflag' : ℕ\nflag' = suc zero\n\nabbrev program : ℕ\nprogram = flag'\n\n";

/// A proof by computation over a path type, where neither side's normal form can be computed and the two sides' heads are not stuck. What a
/// half is stuck on shows in its head form, which leaves `big 18` as it stands: also under a constructor, where the text does not
/// mention the definition, and where the halves are two calls of one function whose arguments differ for good.
#[test]
fn what_a_side_is_stuck_on_below_its_head_is_asked_for() {
    for (name, signature) in [
        ("a", "pick flag' (big 18) ≡ zero"),
        ("b", "suc (pick flag' (big 18)) ≡ suc zero"),
        ("c", "pick program (big 18) ≡ zero"),
        ("d", "pick flag' (big 17) ≡ pick flag' (big 18)"),
    ] {
        // (under a variable: a closed side may take more steps)
        let c = run(&format!(
            "{HEAVY}{name} : ℕ → {signature}\n{name} x = refl\n"
        ));
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected, "{name}");
        assert!(
            d.errors[0].words().contains("neither could be computed"),
            "{name}: {}",
            d.errors[0].words()
        );
        assert_eq!(asked(d), ["flag'"], "{name}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs, h.line.as_deref()),
            (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
            "{name}: {h:?}"
        );
    }
}

/// Two calls of one function whose head forms are too large to read back are passed over, and the calls within them are computed.
#[test]
fn calls_whose_head_forms_are_too_large_are_passed_over() {
    let lets: String = (1..=20)
        .map(|k| match k {
            1 => "let a1 : T = node leaf leaf in ".to_string(),
            k => format!("let a{k} : T = node a{} a{} in ", k - 1, k - 1),
        })
        .collect();
    let c = run(&format!(
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n  tag : ℕ → T → T\n\nabbrev outer : ℕ → T\nouter x = {lets}tag x a20\n\nt : outer (pick flag' (big 17)) ≡ outer (pick flag' (big 18))\nt = refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    assert_eq!(help(d).line.as_deref(), Some("unfolding flag'"));
}

/// What a run has built up before it is stuck can be too large to read back: `keep` takes a tree of 2²⁰ leaves apart and hands half of it on
/// to a function that is stuck on `flag'`. What the value is stuck on is read off the value, so it is asked for all the same.
#[test]
fn what_a_value_is_stuck_on_is_asked_for_though_its_head_form_is_too_large() {
    let c = run(&format!(
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\nabbrev grow : ℕ → T → T\ngrow zero t = t\ngrow (suc n) t = grow n (node t t)\n\nabbrev pickT : ℕ → T → ℕ\npickT zero t = zero\npickT (suc n) t = zero\n\nabbrev keep : T → ℕ → ℕ\nkeep leaf n = zero\nkeep (node a b) n = pickT n a\n\nt : keep (grow 20 leaf) flag' ≡ zero\nt = refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert!(
        d.errors[0].words().contains("neither could be computed"),
        "{}",
        d.errors[0].words()
    );
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
        "{h:?}"
    );
}

/// Two calls of one abstract function whose arguments are both too large to read back, and stuck on nothing: those are walked as they
/// stand, differ for good, and so the function is asked for. (A first form of the change above took them for "nothing to be had", and
/// lost this.)
#[test]
fn arguments_too_large_to_read_back_are_walked_as_they_stand() {
    let c = run(&format!(
        "{HEAVY}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\nabbrev grow : ℕ → T → T\ngrow zero t = t\ngrow (suc n) t = grow n (node t t)\n\nabbrev grow' : ℕ → T → T\ngrow' zero t = node t leaf\ngrow' (suc n) t = grow' n (node t t)\n\ndata Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nf : T → ℕ\nf t = zero\n\nabbrev hA : ℕ\nhA = f (grow 20 leaf)\n\nabbrev hB : ℕ\nhB = f (grow' 20 leaf)\n\nt : two hA zero ≡ two hB zero\nt = refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["f"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding f")),
        "{h:?}"
    );
}

/// A run that is refused in the words of the declaration's own refusal does not have them said again, and the note says what antt then
/// does not know. (`big 18` is not `zero`, whatever unfolds.) So too where the text names `flag'`: the declaration's own refusal then goes on
/// with a hint on `flag'`, which the run's does not have; in both it says that the comparison waits for `flag'`.
#[test]
fn a_run_that_is_refused_in_the_same_words_does_not_repeat_them() {
    for stuck in ["program", "flag'"] {
        let c = run(&format!(
            "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nt : two (pick {stuck} (big 18)) (big 18) ≡ two zero zero\nt = refl\n"
        ));
        a_run_in_the_same_words(&c);
    }
}

/// `t` of `c` is told so.
fn a_run_in_the_same_words(c: &Checked) {
    let d = decl(c, "t");
    let h = help(d);
    assert_ne!(h.refusal.as_deref(), Some(&*d.errors[0].words()));
    assert_eq!(
        (&h.outcome, h.runs, h.refused_alike),
        (&HelpOutcome::StillRefused, 1, true),
        "{h:?}"
    );
    assert!(
        (d.notes.iter())
            .any(|(_, n)| n.contains("was refused in the same words. It had the line `unfolding flag'`, which may be needed all the same.")),
        "{:?}",
        d.notes
    );
}

/// A comparison that had to wait for a metavariable, and failed once that was solved, asks as one that fails at once does. `a` is checked
/// first, against `P (pick ?n zero)`, which waits for `?n`; `b` decides `?n` to be `flag'`; and `pick flag' zero` is stuck.
/// The second text is under a binder of the term's own, the next two under a dimension and a face. In the last
/// both sides hold a call that is still folded, so the refusal is also told what the two compute to; and they differ for good.
#[test]
fn a_comparison_that_waited_asks_too() {
    let families = "data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\ntake : {n : ℕ} → P (pick n zero) → Q n → ℕ\ntake a b = zero\n\n";
    let families =
        format!("{families}take' : {{n : ℕ}} → P (pick n (big 4)) → Q n → ℕ\ntake' a b = zero\n\n");
    use HelpOutcome::{Admitted, StillRefused};
    for (signature, body, outcome) in [
        ("P zero → Q flag' → ℕ", "t a b = take a b", Admitted),
        (
            "ℕ → P zero → Q flag' → ℕ",
            "t = λ k a b. take a b",
            Admitted,
        ),
        (
            "(i : 𝕀) → P zero → Q flag' → ℕ",
            "t = λ i a b. take a b",
            Admitted,
        ),
        (
            "(i : 𝕀) → [ i = 0 ] → P zero → Q flag' → ℕ",
            "t = λ i a b. take a b",
            Admitted,
        ),
        ("P (big 4) → Q flag' → ℕ", "t a b = take' a b", StillRefused),
    ] {
        let c = run(&format!("{HEAVY}{families}t : {signature}\n{body}\n"));
        let d = decl(&c, "t");
        assert_eq!(d.status, Status::Rejected, "{body}");
        let words = d.errors[0].words();
        assert!(words.contains("had to wait for a metavariable"), "{words}");
        let computed = words.contains("computed as far as they go, the two sides are");
        assert!(computed || !body.contains("take'"), "{words}");
        assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs, h.line.as_deref()),
            (&outcome, 1, Some("unfolding flag'")),
            "{h:?}"
        );
    }
}

/// Here neither side is stuck on the definition: it stands in a case of a call that waits for a variable.
#[test]
fn a_comparison_that_waited_asks_for_what_its_sides_show() {
    let families = "abbrev after : ℕ → ℕ → ℕ\nafter zero b = b\nafter (suc a) b = after a b\n\n\
                    data P : ℕ → Type 0 where\n\ndata Q : ℕ → Type 0 where\n\n\
                    take : {n : ℕ} → P (after n zero) → Q n → ℕ\ntake a b = zero\n\nnone : ℕ → ℕ\nnone n = zero\n\nabbrev Far : ℕ → Type 0\nFar k = P (after k (none k))\n\n";
    let face = "(i : 𝕀) → [ i = 0 ] → ";
    for (under, binder, given) in [
        ("", "", "P (after k (none k))"),
        (face, "i ", "P (after k (none k))"),
        (face, "i ", "Far k"),
    ] {
        let c = run(&format!(
            "{families}t : (k : ℕ) → {under}{given} → Q k → ℕ\nt = λ k {binder}a b. take a b\n"
        ));
        let d = decl(&c, "t");
        let words = d.errors[0].words();
        assert!(words.contains("had to wait for a metavariable"), "{words}");
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some("unfolding none")),
            "{h:?}"
        );
    }
}

/// A stuck call whose case is too large has no normal form, and is still shown computed: where nothing else is found the walk goes by that, and sees through `via` beneath the binder.
#[test]
fn sides_that_are_only_shown_computed_are_walked_so() {
    let c = run(&format!(
        "{HEAVY}data P : ℕ → Type 0 where\n\nabbrev heavy : ℕ → ℕ\nheavy zero = big 18\nheavy (suc n) = zero\n\n\
         shut : ℕ → Type 0\nshut n = P (heavy n)\n\nabbrev via : ℕ → Type 0\nvia n = shut n\n\n\
         t : ((n : ℕ) → P (heavy n)) → (n : ℕ) → via n\nt f = f\n"
    ));
    let h = help(decl(&c, "t"));
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding shut"))
    );
}

/// Both sides hold a blank beneath a binder, where no head form is had, or a number that is too large to compute. They are computed around it.
#[test]
fn sides_are_computed_as_far_as_they_go() {
    let c = run(&format!(
        "{HEAVY}data P : ℕ → ℕ → Type 0 where\n  p : (a b : ℕ) → P a b\n\nshut : ℕ → ℕ\nshut n = n\n\nabbrev via : ℕ → ℕ\nvia n = shut n\n\n\
         large : ((n : ℕ) → P n (suc (big 24))) → (n : ℕ) → P (via n) (suc (big 24))\nlarge f = f\n\n\
         any : {{k : ℕ}} → (n : ℕ) → P n k\nany {{k}} n = p n k\n\nto : {{k : ℕ}} → ((n : ℕ) → P (via n) k) → P zero k → ℕ\nto f x = zero\n\n\
         t : P zero zero → ℕ\nt x = to any x\n"
    ));
    for name in ["t", "large"] {
        let h = help(decl(&c, name));
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some("unfolding shut"))
        );
    }
}

/// A side that holds an unsolved `_` cannot be evaluated by a later task, but the half that is stuck holds none, and is computed.
#[test]
fn a_side_with_an_unsolved_blank_does_not_hide_what_the_other_half_is_stuck_on() {
    let c = run(&format!(
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (pick program (big 18))) (two zero _) refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), ["flag'"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::Admitted, 1, Some("unfolding flag'")),
        "{h:?}"
    );
}

/// The side that holds nothing undetermined is computed for the refusal's words, though the other side holds something, if the two have different
/// heads as quoted. So a test that is false is told as the empty type that it computes to, beside a `tt`; and a name that
/// stands for a function type is told as that type, beside a `refl` whose arguments are open. The control: under one head, `◌≡◌`, nothing is computed, since it would only unfold that head on one side.
/// (The comparison that had to WAIT is tried over the native numbers: `a_false_test_of_two_numerals_is_told_as_the_empty_type`,
/// `crates/antt/tests/cli_native_flag.rs`. Over these unary ones the solver's own record of it reads `Empty` already.)
#[test]
fn a_side_that_holds_nothing_undetermined_is_computed_though_the_other_does() {
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        abbrev Leaf : Type 0\nLeaf = (x : ℕ) → x ≡ x\n\nabbrev two : ℕ\ntwo = suc (suc zero)\n\n\
        big-number-one-hundred : ℕ\nbig-number-one-hundred = zero\n\n";
    const COMPUTED: &str = "computed as far as they go, the two types are ";
    for (declaration, computed) in [
        (
            "x : T (ltb (suc (suc zero)) (suc zero))\nx = tt\n",
            Some("`Empty` (expected) and `Unit {?ℓ0}` (found)"),
        ),
        (
            "x : Leaf\nx = refl\n",
            Some("`(x : ℕ) → Path ℕ x x` (expected) and `◌≡◌ {?ℓ0} {A = ?0} ?1 ?1` (found)"),
        ),
        (
            "same : (a b : ℕ) → a ≡ suc b → ℕ\nsame a b p = a\n\nx : ℕ\nx = same two _ (refl {a = zero})\n",
            None,
        ),
        // (nor a normal form that the clause could not quote whole: `a_long_normal_form_is_told_by_its_beginning_after_the_refusals_own_sentence`)
        (
            "data Wide : (a b c d e f g h : ℕ) → Type 0 where\n\nabbrev Long : Type 0\n\
             Long = Wide big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred\n\nx : Long\nx = refl\n",
            None,
        ),
    ] {
        let c = run(&format!("{TESTS}{declaration}"));
        let d = decl(&c, "x");
        assert_eq!(d.status, Status::Rejected, "{declaration}");
        let words = d.errors[0].words();
        match computed {
            Some(sides) => assert!(words.contains(&format!("{COMPUTED}{sides}")), "{words}"),
            None => assert!(!words.contains(COMPUTED), "{words}"),
        }
        assert!(
            asked(d).is_empty() && d.unfolding_help.is_none(),
            "{:?}",
            d.errors
        );
    }
}

/// Beside a side that holds something undetermined, a normal form of more than 160 bytes is told by its beginning, in a clause AFTER the refusal's own
/// sentence, whose first words stay as they were. So a long function type behind a name shows as a function type,
/// beside a `refl`. The control: a short one is
/// told whole and in front, and gets no such clause.
///
/// Whether it is told goes by the text with no call shown; what is told is the text with calls shown. Where that reads as the quoted side does, `Fam n`,
/// nothing is shown, and no raw eliminator; where it is short, it is quoted whole. The plain reading has the plain text's beginning in both cases.
#[test]
fn a_long_normal_form_is_told_by_its_beginning_after_the_refusals_own_sentence() {
    const WIDE: &str = "Wide big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred big-number-one-hundred";
    let tests = format!(
        "big-number-one-hundred : ℕ\nbig-number-one-hundred = zero\n\n\
        data Wide : (a b c d e f g h : ℕ) → Type 0 where\n\n\
        abbrev Long : Type 0\nLong = {WIDE}\n\n\
        abbrev Leaf : Type 0\n\
        Leaf = (first-argument-of-the-leaf : ℕ) (second-argument-of-the-leaf : ℕ) (third-argument-of-the-leaf : ℕ) (fourth-argument-of-the-leaf : ℕ) → Wide first-argument-of-the-leaf second-argument-of-the-leaf third-argument-of-the-leaf fourth-argument-of-the-leaf zero zero zero zero\n\n\
        abbrev Short : Type 0\nShort = (x : ℕ) → x ≡ x\n\n\
        abbrev Fam : ℕ → Type 0\nFam zero = {WIDE}\nFam (suc n) = {WIDE}\n\n\
        abbrev Alias : ℕ → Type 0\nAlias n = Fam n\n\n"
    );
    const COMPUTED: &str = " — computed as far as it goes, the expected one ";
    enum Told {
        Begins(&'static str),
        Is(&'static str),
        OnlyPlainly,
        Not,
    }
    for (declaration, first, told) in [
        (
            "x : Long\nx = refl\n",
            "expected type `Long`",
            Told::Begins("Wide big-number-one-hundred big-number-one-hundred "),
        ),
        (
            "x : Leaf\nx = refl\n",
            "expected type `Leaf`",
            Told::Begins("(first-argument-of-the-leaf : ℕ) → (second-argument-of-the-leaf : ℕ) → "),
        ),
        (
            "x : (n : ℕ) → Fam n\nx n = refl\n",
            "expected type `Fam n`",
            Told::OnlyPlainly,
        ),
        (
            "x : (n : ℕ) → Alias n\nx n = refl\n",
            "expected type `Alias n`",
            Told::Is("Fam n"),
        ),
        (
            "x : Short\nx = refl\n",
            "computed as far as they go",
            Told::Not,
        ),
    ] {
        let c = run(&format!("{tests}{declaration}"));
        let d = decl(&c, "x");
        assert_eq!(d.status, Status::Rejected, "{declaration}");
        let (words, plain) = (d.errors[0].words(), d.errors[0].plain_words());
        assert!(words.starts_with(first), "{words}");
        // (an error's summary begins with the refusal's own sentence, as it did)
        assert!(
            matches!(told, Told::Not) || crate::report::summary(&words).starts_with(first),
            "{words}"
        );
        match told {
            Told::Begins(text) => {
                let (_, clause) = words
                    .split_once(&format!("{COMPUTED}begins `"))
                    .expect(&words);
                assert!(clause.starts_with(text), "{words}");
                let quoted = clause.split('`').next().expect("a part");
                assert!(
                    quoted.ends_with(" …") && quoted.len() <= 160 + " …".len(),
                    "{words}"
                );
            }
            Told::Is(text) => {
                assert!(words.contains(&format!("{COMPUTED}is `{text}`")), "{words}");
                assert!(plain.contains(&format!("{COMPUTED}begins `")), "{plain}");
            }
            Told::OnlyPlainly => {
                assert!(!words.contains(COMPUTED), "{words}");
                assert!(plain.contains(&format!("{COMPUTED}begins `")), "{plain}");
            }
            Told::Not => assert!(
                !words.contains(COMPUTED) && !plain.contains(COMPUTED),
                "{words}"
            ),
        }
    }
}

/// Of two wrong fields of one record value the earlier is told first, though its comparison had to wait and the later one's failed at once; the later
/// is told after it. The control: with the first field right the second is told as ever. A comparison that failed at a LATER place of
/// the text than the refusal is told after it, one between two refusals between them, and of two that failed both are told.
#[test]
fn a_comparison_that_waits_and_fails_is_told_before_a_later_refusal() {
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        record Owed : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  second : Bool\n\n\
        record Fine : Type 0 where\n  first : Lt zero (suc zero)\n  second : Bool\n\n\
        record Mid : Type 0 where\n  a : Bool\n  first : Lt (suc (suc zero)) (suc zero)\n  b : Bool\n\n\
        record Late : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  third : Lt (suc (suc (suc zero))) (suc zero)\n\n";
    for (ty, fields, told) in [
        (
            "Owed",
            "first = lit tt ; second = zero",
            &["`Unit {0}`", "`Bool`"][..],
        ),
        ("Fine", "first = lit tt ; second = zero", &["`Bool`"]),
        // (fields are checked in the order in which they are declared: here `lit tt` is read first, and stands later in the text)
        (
            "Owed",
            "second = zero ; first = lit tt",
            &["`Bool`", "`Unit {0}`"],
        ),
        // (a failure between two refusals has its place between them)
        (
            "Mid",
            "a = zero ; first = lit tt ; b = zero",
            &["`Bool`", "`Unit {0}`", "`Bool`"],
        ),
        // (each comparison that waited and failed is told, with no refusal beside them)
        (
            "Late",
            "first = lit tt ; third = lit tt",
            &["`Unit {0}`", "`Unit {0}`"],
        ),
        // (`first` is read first, and fails first: the order is the text's all the same)
        (
            "Late",
            "third = lit tt ; first = lit tt",
            &["`Unit {0}`", "`Unit {0}`"],
        ),
    ] {
        let c = run(&format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n"));
        let d = decl(&c, "r");
        assert_eq!(
            (d.status, d.errors.len()),
            (Status::Rejected, told.len()),
            "{ty}: {:?}",
            d.errors
        );
        for (error, told) in d.errors.iter().zip(told) {
            assert!(error.words().contains(told), "{ty}: {}", error.words());
        }
        let in_the_order_of_the_text =
            (d.errors.windows(2)).all(|w| w[0].span.end <= w[1].span.start);
        assert!(in_the_order_of_the_text, "{fields}: {:?}", d.errors);
    }
}

/// Three cases of comparisons that waited and failed. The first was seen to give two
/// errors with the test for an overlap taken out, and the second with the test for the place taken out of `Elab::horizon`.
#[test]
fn which_late_failures_are_told() {
    use crate::elab::error::ElabErrorKind as EK;
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        data P (A B : Type 0) : Type 0 where\n  mk : A → B → P A B\n\n\
        data Lt2 : ℕ → ℕ → Type 0 where\n  lit2 : {a b : ℕ} → P (T (ltb a b)) (T (ltb b a)) → Lt2 a b\n\n\
        g : Lt (suc (suc zero)) (suc zero) → Bool\ng _ = true\n\n";
    for (text, kinds) in [
        // one whose text lies within a refusal's is not told: `tt` fails late, and the call that holds it is refused at once
        ("r : ℕ\nr = g (lit tt)\n", &[EK::TypeMismatch][..]),
        // two at one place are told once: the comparison at `p` comes to two, and both fail
        (
            "r : P Prim.Unit Prim.Unit → Lt2 (suc zero) (suc zero)\nr p = lit2 p\n",
            &[EK::TypeMismatch],
        ),
        // in a function by clauses each is told, through all the clauses
        (
            "r : Bool → Lt (suc (suc zero)) (suc zero) × Lt (suc (suc (suc zero))) (suc zero)\n\
             r true = (lit tt , lit tt)\nr false = (lit tt , lit tt)\n",
            &[
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
            ],
        ),
    ] {
        let c = run(&format!("{TESTS}{text}"));
        let d = decl(&c, "r");
        let told: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
        assert_eq!(
            (d.status, &told[..]),
            (Status::Rejected, kinds),
            "{text}: {:?}",
            d.errors
        );
        let in_the_order_of_the_text =
            (d.errors.windows(2)).all(|w| w[0].span.end <= w[1].span.start);
        assert!(in_the_order_of_the_text, "{text}: {:?}", d.errors);
    }
}

/// Where one of the comparisons that waited and failed is no last word on the text, the first in time is told alone: by its kind
/// the session goes on to another attempt at the declaration, and it goes by the first error. The text is
/// the fixture `reject/clauses/ASiblingsSecondIndexIsTypedOverTheFieldsFirstTwin`, in which a sibling's call fails late twice: its first index as
/// a `NotStructural`, and the type of its second as a `TypeMismatch`. With the guard taken out both are told. (No text is known in which the order
/// of the two decides whether the declaration is admitted.)
#[test]
fn a_late_failure_that_is_no_last_word_is_told_alone() {
    use crate::elab::error::ElabErrorKind as EK;
    let c = run(
        "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
        abbrev F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc n) = ℕ\n\n\
        abbrev sel2 : ℕ → ℕ\nsel2 zero = zero\nsel2 (suc m) = suc zero\n\n\
        abbrev pty2 : (m : ℕ) → (ℕ → ℕ) → F (sel2 m)\npty2 zero g = g\npty2 (suc m) g = zero\n\n\
        mutual\n  data E : (n : ℕ) → F n → Type 0 where\n    e0 : (n : ℕ) (z : F n) → E n z\n    e1 : (z : ℕ → ℕ) → O zero z → E zero z\n  \
        data O : (n : ℕ) → F n → Type 0 where\n    o0 : (n : ℕ) (z : F n) → O n z\n    o1 : (n : ℕ) (z : F n) → E n z → O n z\n\n\
        abbrev mutual\n  dE : (n : ℕ) → (z : F n) → E n z → ℕ\n  dE n z (e0 n' z') = zero\n  \
        dE n z (e1 z' o) = let m : ℕ = _ in let r : ℕ = dO (sel2 m) (pty2 m z') o in let e : Eq ℕ m (suc zero) = rfl in suc r\n  \
        dO : (n : ℕ) → (z : F n) → O n z → ℕ\n  dO n z (o0 n' z') = zero\n  dO n z (o1 n' z' x) = suc (dE n' z' x)\n",
    );
    let d = decl(&c, "dE");
    let told: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
    assert_eq!(
        (d.status, &told[..]),
        (Status::Rejected, &[EK::NotStructural][..]),
        "{:?}",
        d.errors
    );
}

/// Each wrong field of a record value is told, in the order in which the fields are read. A field whose
/// type hangs on a wrong field's value is not read, so nothing is said of it that may only follow from that fault; the fields after it are read. A
/// hole in a later field still shows its goal.
#[test]
fn each_wrong_field_of_a_record_value_is_told() {
    const TESTS: &str = "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
        record Three : Type 0 where\n  a : Bool\n  b : ℕ\n  c : Bool\n\n\
        record Hangs : Type 0 where\n  n : ℕ\n  p : Eq ℕ n (suc zero)\n  r : Eq ℕ n zero\n  q : Bool\n\n";
    for (ty, fields, at, goals) in [
        (
            "Three",
            "a = zero ; b = true ; c = zero",
            &["zero", "true", "zero"][..],
            0,
        ),
        (
            "Three",
            "a = zero ; b = zero ; c = zero",
            &["zero", "zero"],
            0,
        ),
        ("Three", "a = true ; b = zero ; c = zero", &["zero"], 0),
        ("Three", "a = zero ; b = ? ; c = true", &["zero"], 1),
        // (Were `p` read, its `rfl` would take `n` to be `suc zero`, and `r` would be refused for that. Neither is read, since `n` is not known.)
        (
            "Hangs",
            "n = true ; p = rfl ; r = rfl ; q = zero",
            &["true", "zero"],
            0,
        ),
        // (the fields are read in the order in which they are declared, whatever the order of the text)
        (
            "Three",
            "c = zero ; b = true ; a = false",
            &["true", "zero"],
            0,
        ),
    ] {
        let text = format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n");
        let (c, whole) = (run(&text), format!("{PRE}{text}"));
        let d = decl(&c, "r");
        let places: Vec<&str> = (d.errors.iter())
            .map(|e| &whole[e.span.start as usize..e.span.end as usize])
            .collect();
        assert_eq!(
            (d.status, &places[..], d.goals.len()),
            (Status::Rejected, at, goals),
            "{fields}: {:?}",
            d.errors
        );
    }
}

/// The first error keeps what is computed for its words after the task, and with that what it asks for, whatever is told after it: another wrong
/// field, or a comparison that waited and failed at a later place.
#[test]
fn the_first_error_keeps_what_it_asks_for() {
    const TESTS: &str = "data Empty : Type 0 where\n\n\
        abbrev ltb : ℕ → ℕ → Bool\nltb _ zero = false\nltb zero (suc _) = true\nltb (suc a) (suc b) = ltb a b\n\n\
        abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
        data Lt : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (ltb a b) → Lt a b\n\n\
        record Two : Type 0 where\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n  flag : Bool\n\n\
        record Both : Type 0 where\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n  two : twice (suc zero) ≡ suc (suc zero)\n\n\
        record Late : Type 0 where\n  first : Lt (suc (suc zero)) (suc zero)\n  four : double (suc (suc zero)) ≡ suc (suc (suc (suc zero)))\n\n";
    for (ty, fields, errors) in [
        // (the control: alone, the refusal asks for `double`)
        ("Two", "four = refl ; flag = true", 1),
        ("Two", "four = refl ; flag = zero", 2),
        // (the second refusal has sides to compute too: as the change first landed, they took the place of the first one's, and the first asked
        // for nothing)
        ("Both", "four = refl ; two = refl", 2),
        ("Late", "four = refl ; first = lit tt", 2),
    ] {
        let c = run(&format!("{TESTS}r : {ty}\nr = record {{ {fields} }}\n"));
        let d = decl(&c, "r");
        assert_eq!(
            (d.status, d.errors.len()),
            (Status::Rejected, errors),
            "{fields}: {:?}",
            d.errors
        );
        assert_eq!(asked(d), ["double"], "{fields}: {:?}", d.errors);
    }
}

/// So with the components of a tuple.
#[test]
fn each_wrong_component_of_a_tuple_is_told() {
    const TESTS: &str = "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n";
    for (ty, value, at, goals) in [
        (
            "Bool × ℕ × Bool",
            "(zero , true , zero)",
            &["zero", "true", "zero"][..],
            0,
        ),
        ("Bool × ℕ × Bool", "(true , true , false)", &["true"], 0),
        ("Bool × ℕ × Bool", "(zero , ? , true)", &["zero"], 1),
        // (Were the second component read, its `rfl` would take `n` to be `suc zero`, and the third would be refused for that. Neither is read, since
        // their types hang on the first, which is wrong.)
        (
            "(n : ℕ) × Eq ℕ n (suc zero) × Eq ℕ n zero × Bool",
            "(true , rfl , rfl , zero)",
            &["true", "zero"],
            0,
        ),
        // (a tuple within a tuple: its wrong components are listed where they stand)
        (
            "Bool × (ℕ × Bool) × ℕ",
            "(zero , (true , zero) , false)",
            &["zero", "true", "zero", "false"],
            0,
        ),
    ] {
        let text = format!("{TESTS}r : {ty}\nr = {value}\n");
        let (c, whole) = (run(&text), format!("{PRE}{text}"));
        let d = decl(&c, "r");
        let places: Vec<&str> = (d.errors.iter())
            .map(|e| &whole[e.span.start as usize..e.span.end as usize])
            .collect();
        assert_eq!(
            (d.status, &places[..], d.goals.len()),
            (Status::Rejected, at, goals),
            "{value}: {:?}",
            d.errors
        );
    }
}

/// A field that names a declaration which was not admitted is no wrong field: the record value ends there, and the declaration is skipped as before,
/// whatever its later fields are.
#[test]
fn a_field_that_names_what_was_not_admitted_ends_the_record_value() {
    let c = run(
        "record Two : Type 0 where\n  a : Bool\n  b : Bool\n\nbroken : Bool\nbroken = zero\n\nr : Two\nr = record { a = broken ; b = zero }\n",
    );
    let d = decl(&c, "r");
    assert_eq!(
        (d.status, d.errors.len()),
        (Status::Skipped, 1),
        "{:?}",
        d.errors
    );
}

/// A limit that is met in a field after a wrong one does not take the refusal's place: the declaration is refused for its fault. The control: with the
/// first field right, the second does meet the limit.
#[test]
fn a_limit_in_a_later_field_leaves_the_refusal() {
    let under_few_steps = |first: &str| {
        let text = format!(
            "{PRE}{HEAVY}record Two : Type 0 where\n  a : Bool\n  b : big 30 ≡ suc (big 30)\n\nr : Two\nr = record {{ a = {first} ; b = refl }}\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(200_000);
            let c = check_file_with(&text, CheckOptions::under(limits));
            let d = decl(&c, "r");
            (d.errors[0].limit.is_some(), d.errors[0].words().to_string())
        })
    };
    assert!(under_few_steps("true").0);
    let (at_a_limit, words) = under_few_steps("zero");
    assert!(!at_a_limit && words.contains("`Bool`"), "{words}");
}

/// After a tactic's refusal in a `let`'s value the body is read with a hole for it, so a comparison that needs the value is not told. It is not read where it could solve a blank, nor after plain data.
#[test]
fn what_follows_a_let_whose_proof_was_not_found_is_told() {
    const NO: &str = "data No (n : ℕ) : Type 0 where\n\ndata P (n : ℕ) : Type 0 where\n  p : P n\n\n\
        data Is (n : ℕ) : Type 0 where\n  is : P n → Is n\n\nat : {n : ℕ} (m : ℕ) → Is m → Is n\nat m h = is p\n\n";
    for (value, errors) in [
        (
            "let a : P zero = search in let b : P n = search in is search",
            2,
        ),
        (
            "let a : P zero = search in let b : P n = search in let c : P (suc n) = search in zero",
            4,
        ),
        (
            "let a : P zero = search in let b : P zero = search in is search",
            2,
        ),
        ("let a : P zero × Bool = (search , zero) in zero", 2),
        (
            "let a : Bool × P n = search in let e : a.0 ≡ true = refl in is p",
            1,
        ),
        ("let a : Bool = search in zero", 1),
        ("at _ (let a : P zero = search in zero)", 1),
    ] {
        let c = run(&format!("{NO}r : (n : ℕ) → Is n\nr n = {value}\n"));
        let d = decl(&c, "r");
        assert_eq!(d.errors.len(), errors, "{value}: {:?}", d.errors);
    }
}

/// At such a limit the wrong parts of the tuples inside are told too.
#[test]
fn a_limit_leaves_the_refusals_of_the_inner_tuples_too() {
    let text = format!(
        "{PRE}{HEAVY}r : Bool × (ℕ → Bool × (Bool × big 30 ≡ suc (big 30)))\nr = (zero , λ n. (zero , (zero , refl)))\n"
    );
    let told = antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(200_000);
        let c = check_file_with(&text, CheckOptions::under(limits));
        let errors = &decl(&c, "r").errors;
        (errors.len(), errors.iter().any(|e| e.limit.is_some()))
    });
    assert_eq!(told, (3, false));
}

/// A large type of the part after a wrong one is looked at as a graph: as a tree this one has 2⁴⁰ nodes.
#[test]
fn each_wrong_part_is_told_under_a_type_that_doubles() {
    let level = |k: u32| format!("Bool × (let u{} : ℕ = two u{k} u{k} in ", k + 1);
    let levels: String = (0..40).map(level).collect();
    let c = run(&format!(
        "two : ℕ → ℕ → ℕ\ntwo a b = a\n\nr : (u0 : ℕ) → {levels}u40 ≡ u40{}\nr u = {}refl{}\n",
        ")".repeat(40),
        "(zero , ".repeat(40),
        ")".repeat(40),
    ));
    let d = decl(&c, "r");
    assert_eq!(d.errors.len(), 40, "{:?}", d.notes);
}

/// Not so where a side mentions the constant that an `unfold … in` of the declaration stands for: after the task that constant is no
/// longer in view, so nothing of either side is computed, as for normal forms. What the form names is asked for.
#[test]
fn a_side_with_a_blank_and_an_unfold_in_is_not_computed() {
    let c = run(&format!(
        "{HEAVY}data Two : Type 0 where\n  two : ℕ → ℕ → Two\n\nabbrev both : ℕ → Two\nboth zero = two zero zero\nboth (suc n) = two zero zero\n\nis : (x y : Two) → x ≡ y → ℕ\nis x y p = zero\n\nt : ℕ\nt = is (both (unfold double in pick program (big 18))) (two zero _) refl\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let words = d.errors[0].words();
    assert!(!words.contains("computed as far as they go"), "{words}");
    assert_eq!(asked(d), ["double"]);
}

/// Nor is the OTHER side computed then, though it holds nothing undetermined and has another head. Were it, and did its normal form take too long, what
/// the refusal asks for would be sought in head forms over that side's context, and a part of the open side that names the constant would be
/// evaluated when the constant is gone. (`big 18` has too large a normal form.)
#[test]
fn beside_an_open_side_with_an_unfold_in_the_other_side_is_not_computed_either() {
    let c = run(&format!(
        "{HEAVY}data D : ℕ → ℕ → Type 0 where\n  d : (a b : ℕ) → D a b\n\nmk : (a b : ℕ) → D a b\nmk a b = d a b\n\n\
         abbrev W : ℕ → Type 0\nW n = D n zero\n\nt : W (big 18)\nt = mk (unfold double in double zero) _\n"
    ));
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let words = d.errors[0].words();
    assert!(words.contains("expected type `W (big 18)`"), "{words}");
    assert!(!words.contains("computed as far as they go"), "{words}");
    assert_eq!(asked(d), ["double"]);
}

/// A real mismatch of that kind, with no abstract definition in the way, still asks for nothing and costs no run.
#[test]
fn two_heavy_sides_that_differ_for_good_ask_for_nothing() {
    let c = run(&format!(
        "{HEAVY}bad : pick zero (big 18) ≡ suc (big 18)\nbad = refl\n"
    ));
    let d = decl(&c, "bad");
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(asked(d), [""; 0], "{:?}", d.errors);
    assert!(d.unfolding_help.is_none());
}

/// A side that holds a metavariable has no normal form that a later task could compute. The two sides are then walked as the
/// refusal quotes them: `?A × ?B` against `Pick true` asks for `Pick`.
#[test]
fn a_side_with_a_metavariable_is_walked_as_it_is_quoted() {
    let c = run(
        "fst : {A B : Type 0} → A × B → A\nfst p = p.0\n\nfirst : Pick true → ℕ\nfirst p = fst p\n",
    );
    let d = decl(&c, "first");
    assert_eq!(d.status, Status::Rejected);
    assert!(d.errors[0].words().contains('?'), "{:?}", d.errors);
    assert_eq!(asked(d), ["Pick"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
}

/// In a quoted side a definition that is on the line can stand folded. It does unfold there, so it is not said to be waited on, and the
/// walk finds nothing: with `Pick` on the line, `?A × ?B` against `Pick flag`. Then what the two sides' values are stuck on at their
/// heads is asked for, and that is `flag`. So too where `Pick` unfolds because a name on the line entails it: `Pick2`'s own line names it.
#[test]
fn what_unfolds_at_the_refusal_is_not_asked_for_and_what_the_value_is_stuck_on_is() {
    const FST: &str = "fst : {A B : Type 0} → A × B → A\nfst p = p.0\n\n";
    const PICK2: &str = "Pick2 : Bool → Type 0\nunfolding Pick\nPick2 b = Pick b\n\n";
    for line in ["Pick", "Pick2"] {
        let c = run(&format!(
            "{FST}{PICK2}first : Pick flag → ℕ\nunfolding {line}\nfirst p = fst p\n"
        ));
        let d = decl(&c, "first");
        assert_eq!(d.status, Status::Rejected, "{line}");
        assert!(d.errors[0].words().contains('?'), "{line}: {:?}", d.errors);
        assert_eq!(asked(d), ["flag"], "{line}: {:?}", d.errors);
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.runs),
            (&HelpOutcome::Admitted, 1),
            "{line}: {h:?}"
        );
        assert_eq!(h.line.as_deref(), Some(&*format!("unfolding {line} flag")));
    }
}

/// So are two sides of which one takes more steps to compute than a display may take: each holds `huge`, 2¹⁸ written out.
/// Nothing about the message changes: it says that the sides could not be computed.
#[test]
fn a_side_that_is_too_long_to_compute_is_walked_as_it_is_quoted() {
    let c = run(
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
         abbrev exp : ℕ → ℕ\nexp zero = suc zero\nexp (suc n) = dbl (exp n)\n\n\
         abbrev six : ℕ\nsix = suc (suc (suc (suc (suc (suc zero)))))\n\n\
         abbrev huge : ℕ\nhuge = exp (dbl (suc (suc (suc six))))\n\n\
         data Wrap : ℕ → ℕ → Type 0 where\n  wrap : (m n : ℕ) → Wrap m n\n\n\
         keep : Wrap (double (suc zero)) huge → Wrap (suc (suc zero)) huge\nkeep w = w\n",
    );
    let d = decl(&c, "keep");
    assert_eq!(d.status, Status::Rejected);
    let said = format!("{:?}", d.errors[0].message);
    assert!(said.contains("neither could be computed"), "{said}");
    assert_eq!(asked(d), ["double"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(added(h), ["double"]);
}

/// With no line at all it takes two rounds: `Pick` first, and then what `Pick flag` waits on.
#[test]
fn each_round_adds_what_the_last_refusal_asked_for() {
    let c = run("pair : Pick flag\npair = (zero , zero)\n");
    let h = help(decl(&c, "pair"));
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 2), "{h:?}");
    assert_eq!(added(h), ["Pick", "flag"]);
}

/// To unfold `twice` is to unfold what its own line names, so `double` is never asked for.
#[test]
fn what_a_name_entails_is_not_added() {
    let c = run("two : twice (suc zero) ≡ suc (suc zero)\ntwo = refl\n");
    let h = help(decl(&c, "two"));
    assert_eq!((&h.outcome, h.runs), (&HelpOutcome::Admitted, 1), "{h:?}");
    assert_eq!(added(h), ["twice"]);
}

/// A wrong proof is not helped: with the definition unfolded the two sides differ for good, nothing more is asked for, and
/// the note says that the trial run was refused too.
#[test]
fn a_wrong_proof_gets_no_line_that_helps() {
    let c = run("three : double (suc zero) ≡ suc (suc (suc zero))\nthree = refl\n");
    let d = decl(&c, "three");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs),
        (&HelpOutcome::StillRefused, 1),
        "{h:?}"
    );
    assert!(h.refusal.is_some() && h.asks_still.is_empty());
    assert!(
        d.notes.iter().any(|(_, n)| n.contains("was refused too")),
        "{:?}",
        d.notes
    );
}

/// Where no abstract definition stands in the way nothing is asked for and nothing is run.
#[test]
fn an_ordinary_mismatch_costs_no_run() {
    let c = run("bad : ℕ\nbad = true\n\nworse : suc zero ≡ zero\nworse = refl\n");
    for name in ["bad", "worse"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Rejected);
        assert!(
            asked(d).is_empty() && d.unfolding_help.is_none(),
            "{name}: {:?}",
            d.unfolding_help
        );
    }
}

/// Two calls of one abstract definition: what stands between their arguments is asked for first.
#[test]
fn of_two_calls_of_one_definition_the_arguments_come_first() {
    let c = run("same : double (twice zero) ≡ double zero\nsame = refl\n");
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, added(h)),
        (&HelpOutcome::Admitted, vec!["twice"]),
        "{h:?}"
    );
}

/// Two calls of one abstract definition whose arguments differ for good: the definition itself is asked for. (`const` takes
/// every number to zero.)
#[test]
fn of_two_calls_whose_arguments_differ_the_definition_is_asked_for() {
    let c =
        run("const : ℕ → ℕ\nconst n = zero\n\nsame : const zero ≡ const (suc zero)\nsame = refl\n");
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["const"], "{:?}", d.errors);
    assert_eq!(help(d).outcome, HelpOutcome::Admitted, "{:?}", help(d));
}

/// Both sides wait for one abstract definition through an elimination, and differ in what its call is applied to: what stands
/// between those arguments is asked for, and not the definition that both wait for. (`pred` is on the line. To unfold `twice` is to unfold `double` too, which its own line names.)
#[test]
fn two_terms_that_wait_for_one_definition_are_walked_on() {
    let c = run(
        "pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\nsame : pred (double (twice zero)) ≡ pred (double zero)\nunfolding pred\nsame = refl\n",
    );
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some("unfolding pred twice")),
        "{h:?}"
    );
}

/// Of two calls of one abstract definition, ALL the arguments are walked before the definition itself is thought of: the
/// first arguments differ for good, and something stands between the second.
#[test]
fn the_arguments_of_a_call_are_taken_together() {
    let c = run(
        "snd : ℕ → ℕ → ℕ\nsnd a b = b\n\nsame : snd zero (twice zero) ≡ snd (suc zero) zero\nsame = refl\n",
    );
    let d = decl(&c, "same");
    assert_eq!(asked(d), ["twice"], "{:?}", d.errors);
    // with `twice` unfolded the second arguments agree, the first still differ, and now `snd` is asked for
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, added(h)),
        (&HelpOutcome::Admitted, 2, vec!["twice", "snd"]),
        "{h:?}"
    );
}

/// A declaration with a hole, refused for want of a name: with the line the refusal is gone and the hole is left.
#[test]
fn a_declaration_with_a_hole_is_told_its_line_too() {
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , ?)\n");
    let d = decl(&c, "pair");
    assert_eq!(d.status, Status::Rejected);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::HolesLeft, Some("unfolding Pick flag")),
        "{h:?}"
    );
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n.contains("was not refused: it has holes, as the text has. That run had the line `unfolding Pick flag` under its signature.")),
        "{:?}",
        d.notes
    );
}

/// A declaration with a probe is not run again.
#[test]
fn a_declaration_with_a_probe_is_not_run_again() {
    let c = run("pair : Pick flag\nunfolding Pick\npair = (zero , {! zero !})\n");
    let d = decl(&c, "pair");
    assert_eq!(d.status, Status::Rejected);
    assert!(d.unfolding_help.is_none(), "{:?}", d.unfolding_help);
}

/// A chain of `n` abstract types, each of which is the next, the last a pair of numbers; and a pair at the first.
fn chain(n: usize) -> String {
    let links: String = (0..n)
        .rev()
        .map(|k| match k + 1 == n {
            true => format!("T{k} : Type 0\nT{k} = ℕ × ℕ\n\n"),
            false => format!("T{k} : Type 0\nT{k} = T{}\n\n", k + 1),
        })
        .collect();
    format!("{links}pair : T0\npair = (zero , zero)\n")
}

/// Each run shows one link more. As many runs as [`TRIAL_RUNS`] are made: a chain of so many is told its line.
#[test]
fn a_chain_as_long_as_the_bound_is_told_its_line() {
    let c = run(&chain(TRIAL_RUNS as usize));
    let h = help(decl(&c, "pair"));
    assert_eq!(
        (&h.outcome, h.runs),
        (&HelpOutcome::Admitted, TRIAL_RUNS),
        "{h:?}"
    );
    // (a text with no `use` line has a header all the same)
    assert!(!h.as_declared);
    let names: Vec<String> = (0..TRIAL_RUNS).map(|k| format!("T{k}")).collect();
    assert_eq!(h.line, Some(format!("unfolding {}", names.join(" "))));
}

/// With one link more, what the last run waits on is told, and not tried. The note gives the bound.
#[test]
fn after_the_last_run_what_is_still_asked_for_is_told() {
    let c = run(&chain(TRIAL_RUNS as usize + 1));
    let d = decl(&c, "pair");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs),
        (&HelpOutcome::StillRefused, TRIAL_RUNS),
        "{h:?}"
    );
    assert_eq!(added(h).len(), TRIAL_RUNS as usize);
    let still: Vec<&str> = h
        .asks_still
        .iter()
        .map(|a| a.declared_as.as_deref().unwrap())
        .collect();
    assert_eq!(still, [format!("T{TRIAL_RUNS}")]);
    assert!(
        d.notes
            .iter()
            .any(|(_, n)| n.contains("or not to its end: antt makes 16 trial runs at most")),
        "{:?}",
        d.notes
    );
}

/// Where the runs give out, the note lists all that the definitions lead to, so that one more check is enough. With those names added the declaration is admitted.
#[test]
fn where_the_runs_give_out_all_that_the_definitions_lead_to_is_told() {
    let links = TRIAL_RUNS as usize + 4;
    let c = run(&chain(links));
    let d = decl(&c, "pair");
    let h = help(d);
    let rest: Vec<String> = (TRIAL_RUNS as usize..links)
        .map(|k| format!("T{k}"))
        .collect();
    let told = format!(
        "add these names to that `unfolding` line too: `{}`.",
        rest.join(" ")
    );
    assert!(
        d.notes.iter().any(|(_, n)| n.contains(&told)),
        "{:?}",
        d.notes
    );
    let line = format!("{} {}", h.line.as_deref().unwrap(), rest.join(" "));
    let c = run(&chain(links).replace("pair : T0\n", &format!("pair : T0\n{line}\n")));
    assert_eq!(decl(&c, "pair").status, Status::Admitted);
    // (not where they are too many to be of use)
    let c = run(&chain(TRIAL_RUNS as usize + crate::report::MOST_LED_TO + 2));
    assert!(help(decl(&c, "pair")).leads_to.is_empty());
}

/// A trial run is advice, made when the refusal is in hand, so it gets a share of a task's steps and not all of them. With
/// `sealed` unfolded the comparison does not end within any limit here. The run stops at the share, and the help says that it came to no verdict.
#[test]
fn a_trial_run_that_does_not_end_stops_at_its_share_of_the_steps() {
    const STEPS: u64 = 200_000;
    let text =
        format!("{PRE}{HEAVY}sealed : ℕ\nsealed = big 30\n\nw : sealed ≡ suc (big 30)\nw = refl\n");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(STEPS);
        let c = check_file_with(&text, CheckOptions::under(limits));
        let d = decl(&c, "w");
        assert_eq!(d.status, Status::Rejected);
        assert!(d.errors[0].limit.is_none(), "{:?}", d.errors);
        assert_eq!(asked(d), ["sealed"], "{:?}", d.errors);
        let h = help(d);
        assert!(
            matches!(&h.outcome, HelpOutcome::NotKnown(why) if why.contains("a resource limit")),
            "{h:?}"
        );
        // (with the run that says where it stopped)
        let share = STEPS / TRIAL_SHARE;
        assert!(
            h.runs == 1 && (share..=2 * share).contains(&h.steps),
            "{h:?}"
        );
    });
}

/// Modules for the tests of how a line writes a name: `L.A` and `L.B` each have an `unfoldable` definition `function`; `L.C` has an
/// abbreviation of `L.B`'s; `L.D` passes `L.B`'s on without the right to unfold it.
fn two_functions() -> Map<String, String> {
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (m n : ℕ) → Two m n\n";
    let function = |body: &str| {
        format!("from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = {body}\n")
    };
    [
        (
            "L",
            "pub mod Base\npub mod A\npub mod B\npub mod C\npub mod D\n".to_string(),
        ),
        ("L.Base", base.to_string()),
        ("L.A", function("suc zero")),
        ("L.B", function("suc (suc zero)")),
        (
            "L.C",
            "from L.Base use ℕ\nfrom L.B use function\nabbrev pub through : ℕ\nthrough = function\n"
                .to_string(),
        ),
        ("L.D", "pub from L.B use function\n".to_string()),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s))
    .collect()
}

/// The module `M` beside [`two_functions`]: `uses`, then `t` at `Two {one} {other}`, which is `two 1 2`, with `line` under its signature.
fn reads_two(uses: &str, one: &str, other: &str, line: &str) -> Checked {
    reads_two_as(uses, one, other, line, false)
}

/// [`reads_two`]. `no_whole_path`: the help takes no whole path for a name, as where the session cannot tell whether a line may write one
/// (`THE_HELP_TAKES_NO_WHOLE_PATH`).
fn reads_two_as(uses: &str, one: &str, other: &str, line: &str, no_whole_path: bool) -> Checked {
    let text = format!(
        "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} {other}\n{line}t = two (suc zero) (suc (suc zero))\n"
    );
    antt_terms::with_large_stack(move |stack| {
        crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(no_whole_path);
        check_with(
            &text,
            "M",
            &mut MemoryModules(two_functions()),
            CheckOptions::on(stack),
        )
    })
}

/// The trial runs add definitions, not names: so the test of a line that antt advises is to write it. Each name stands on it as the file
/// can write it: behind its module's qualifier, behind another name for the module, by the name that `as` gives it, or bare.
#[test]
fn the_line_that_is_advised_can_be_written() {
    for (uses, one, other, line) in [
        (
            "use L.A\nuse L.B\n",
            "A.function",
            "B.function",
            "unfolding A.function B.function",
        ),
        (
            "use L.A as X\nuse L.B as Y\n",
            "X.function",
            "Y.function",
            "unfolding X.function Y.function",
        ),
        (
            "from L.A use function as fa\nfrom L.B use function as fb\n",
            "fa",
            "fb",
            "unfolding fa fb",
        ),
        (
            "from L.A use function\nuse L.B\n",
            "function",
            "B.function",
            "unfolding function B.function",
        ),
    ] {
        let c = reads_two(uses, one, other, "");
        let d = decl(&c, "t");
        assert_eq!(d.status, Status::Rejected, "{uses}");
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, Some(line)),
            "{uses}: {h:?}"
        );
        let written = reads_two(uses, one, other, &format!("{line}\n"));
        assert_eq!(
            decl(&written, "t").status,
            Status::Admitted,
            "{uses}: {:?}",
            decl(&written, "t").errors
        );
        // (the note's list: each as it is written here, then its whole name)
        let here = line.split(' ').nth(1).unwrap();
        assert!(
            (d.notes.iter()).any(|(_, n)| n.contains(&format!("Added: `{here}` (`L.A.function`), "))
                && n.contains("These suffice; fewer may do. Each added name stands on that line as this file can write it there.")),
            "{:?}",
            d.notes
        );
    }
}

/// Another module's `abbrev` with an `unfolding` line unfolds where the names of its line do, so those are advised, if this module may unfold them all.
#[test]
fn an_abbreviation_with_a_line_is_opened_by_what_its_line_names() {
    let a = "from L.Base use ℕ, zero, suc\nunfoldable pub open' : ℕ\nopen' = zero\n\npub shut : ℕ\nshut = zero\n\nunfoldable mutual\n  own : ℕ → ℕ\n  own zero = zero\n  own (suc n) = member n\n\n  pub member : ℕ → ℕ\n  member zero = zero\n  member (suc n) = own n\n\n";
    // (`face`: what module `L` says of `A`; `from`: the module whose names the text uses)
    let checked = |line: &str, (face, from): (&str, &str), t: &str| {
        let mut modules = two_functions();
        let lined = format!(
            "{a}abbrev pub T : ℕ\nunfolding {line}\nT = zero\n\nabbrev pub F : Type 0\nunfolding {line}\nF = ℕ → ℕ\n\nabbrev pub G : ℕ × ℕ → ℕ × ℕ\nunfolding {line}\nG p = p\n"
        );
        modules.insert("L.A".to_string(), lined);
        modules.insert("L".to_string(), format!("pub mod Base\n{face}"));
        let text = format!("from L.Base use ℕ, zero, suc, Two\nfrom {from} use T, F, G\n{t}");
        antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions::on(stack);
            check_with(&text, "M", &mut MemoryModules(modules), options)
        })
    };
    const TOLD: &str = "is an `abbrev` with an `unfolding` line, and unfolds only where";
    let public = ("pub mod A\n", "L.A");
    let (terms, types) = (
        "t : Two zero zero → Two T T\nt x = x\n",
        "t : F\nt = λ n. n\n",
    );
    let matched = "data E : ℕ × ℕ → Type 0 where\n  e : (c d : ℕ) → E (suc c, d)\n\nt : (p : ℕ × ℕ) → E (G p) → ℕ\nt p (e c d) = d\n";
    for (line, t, advised) in [
        ("open'", terms, Some("L.A.open'")),
        ("open' own", terms, Some("L.A.open' L.A.member")),
        ("open'", types, Some("L.A.open'")),
        ("open' shut", terms, None),
        ("shut", types, None),
    ] {
        let c = checked(line, public, t);
        let d = decl(&c, "t");
        let (said, h) = (d.errors[0].words(), help(d));
        let told = said.contains(TOLD);
        assert_eq!(told, advised.is_some(), "{said}");
        assert_eq!(said.contains("may not unfold"), !told, "{said}");
        let advised = advised.map(|names| format!("unfolding {names}"));
        assert_eq!(h.line, advised, "{h:?}");
        assert_eq!(h.outcome == HelpOutcome::Admitted, told, "{h:?}");
    }
    // (no run opens what no path leads to)
    let c = checked("open'", ("mod A\npub from L.A use T, F, G\n", "L"), types);
    assert_eq!(help(decl(&c, "t")).runs, 0);
    // in a match; in a signature; through a module that passes the names on
    let passed = ("mod A\npub from L.A use T, F, G, open'\n", "L");
    for (face, t, told) in [
        (public, matched, TOLD),
        (
            public,
            matched,
            "where `G`, which is sealed here, is unfolded",
        ),
        (
            public,
            "t : (f : F) → Two (f zero) zero\nt = ?\n",
            "write `unfold … in` with that named",
        ),
        (passed, types, "`L.open'` does: name that"),
        (
            passed,
            types,
            "only if `L` passes the name on by a line marked `unfoldable pub`",
        ),
    ] {
        let c = checked("open'", face, t);
        let said = decl(&c, "t").errors[0].words().into_owned();
        assert!(said.contains(told), "{said}");
    }
}

/// An entry of `simp`'s list that does not unfold is asked for like anything else that a refusal waits on, so the line comes as the file
/// can write it. (Guards against a known fault, in which the refusal asked for nothing, and its advice spelled the line by the name that the definition was
/// declared by, `unfolding function`, which this file cannot write.)
#[test]
fn an_entry_of_simps_list_that_does_not_unfold_is_asked_for() {
    let base = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n";
    let a = "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ → ℕ\nfunction zero = zero\nfunction (suc n) = suc (suc (function n))\n";
    let modules = || -> Map<String, String> {
        [
            ("L", "pub mod Base\npub mod A\n"),
            ("L.Base", base),
            ("L.A", a),
        ]
        .into_iter()
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect()
    };
    let reads = |line: &str| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, ◌≡◌, refl\nuse L.A as Q\nt : (f : ℕ → ℕ) (e : (n : ℕ) → f n ≡ n) (k : ℕ) → f (Q.function zero) ≡ zero\n{line}t f e k = simp (e, Q.function) refl\n"
        );
        antt_terms::with_large_stack(move |stack| {
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules()),
                CheckOptions::on(stack),
            )
        })
    };
    let c = reads("");
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Rejected);
    let words = d.errors[0].words();
    assert!(
        words.contains("`function` does not unfold here, so its calls cannot be opened")
            && words.contains(
                "name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it"
            )
            && !words.contains("`unfolding function`"),
        "{words}"
    );
    assert_eq!(asked(d), ["function"], "{:?}", d.errors);
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.runs, h.line.as_deref()),
        (&HelpOutcome::Admitted, 1, Some("unfolding Q.function")),
        "{h:?}"
    );
    let written = reads("unfolding Q.function\n");
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
}

/// A definition that the file has no name for comes in through another module's abbreviation, and no `use` line names its module. The line writes it by its
/// module's whole path, which is read with no `use` line. Written, the line is admitted.
#[test]
fn a_definition_that_the_file_has_no_name_for_is_written_by_its_whole_path() {
    let c = reads_two(
        "use L.A\nfrom L.C use through\n",
        "A.function",
        "through",
        "",
    );
    let d = decl(&c, "t");
    let h = help(d);
    let line = "unfolding A.function L.B.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&HelpOutcome::Admitted, Some(line), &None),
        "{h:?}"
    );
    let written: Vec<Option<&str>> = h.added.iter().map(|a| a.written_as.as_deref()).collect();
    assert_eq!(written, [Some("A.function"), Some("L.B.function")], "{h:?}");
    assert!(
        (d.notes.iter()).any(|(_, n)| n.contains(line)
            && n.contains("Each added name stands on that line as this file can write it there.")
            && !n.contains("No line is given")),
        "{:?}",
        d.notes
    );
    let whole = reads_two(
        "use L.A\nfrom L.C use through\n",
        "A.function",
        "through",
        &format!("{line}\n"),
    );
    assert_eq!(
        decl(&whole, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&whole, "t").errors
    );
}

/// Where the session cannot tell whether the line may write that path, no line is advised. The note says for which definition antt knows no name, and
/// spells the `use` line that would give it one and the `unfolding` line as it would then read. Written, the two are admitted.
#[test]
fn no_line_is_advised_that_the_file_cannot_write() {
    let c = reads_two_as(
        "use L.A\nfrom L.C use through\n",
        "A.function",
        "through",
        "",
        true,
    );
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, None),
        "{h:?}"
    );
    let written: Vec<Option<&str>> = h.added.iter().map(|a| a.written_as.as_deref()).collect();
    assert_eq!(written, [Some("A.function"), None], "{h:?}");
    assert!(
        (d.notes.iter()).any(|(_, n)| n
            .contains("was admitted by the kernel. That run had more unfolded, which is listed after \"Added:\". antt tried what this refusal may wait on. Nothing of the trial is kept: the declaration stays refused. Added: `A.function` (`L.A.function`), `L.B.function`. These suffice; fewer may do.")
            && n.contains(
                "No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.function`. With `use L.B as X` added to the file's header, the line under this declaration's signature could read `unfolding A.function X.function`. antt has not tried that: it needs `L.B.function` to be `pub`, in a module that this file can name. (A `use` line that cannot be written stops the check of the whole file: if in doubt, add one at a time.) The other added names are given as this file can write them there."
            )),
        "{:?}",
        d.notes
    );
    let with = h.with_use_lines.as_ref().expect("use lines");
    assert_eq!(
        (with.uses.as_slice(), with.line.as_str()),
        (
            &["use L.B as X".to_string()][..],
            "unfolding A.function X.function"
        )
    );
    let done = reads_two(
        "use L.A\nfrom L.C use through\nuse L.B as X\n",
        "A.function",
        "through",
        "unfolding A.function X.function\n",
    );
    assert_eq!(
        decl(&done, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&done, "t").errors
    );
}

/// A line that the text has already is kept as it is written, also where it goes on over a second line of the text.
#[test]
fn a_line_that_goes_on_over_two_lines_is_kept_as_written() {
    let uses = "use L.A as X\nuse L.B as Y\n\nfunction : ℕ\nfunction = zero\n\nthird : ℕ\nthird = suc (suc zero)\n";
    let c = reads_two(
        uses,
        "X.function",
        "third",
        "unfolding X.function\n  Y.function\n",
    );
    let h = help(decl(&c, "t"));
    let line = "unfolding X.function Y.function third";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let written = reads_two(uses, "X.function", "third", &format!("{line}\n"));
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
}

/// So too for a definition that has a hole, whose row is not an abstract definition's.
#[test]
fn a_name_on_the_second_line_is_kept_whatever_its_row_is() {
    let mut modules = two_functions();
    modules.insert(
        "L.B".to_string(),
        "from L.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n\nunfoldable pub holey : ℕ\nholey = ?\n".to_string(),
    );
    let text = "from L.Base use ℕ, zero, suc, Two, two\nuse L.A as X\nuse L.B as Y\n\nt : Two X.function Y.function\nunfolding X.function\n  Y.holey\nt = two (suc zero) (suc (suc zero))\n";
    let c = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(text, "M", &mut MemoryModules(modules), opts)
    });
    let h = help(decl(&c, "t"));
    assert_eq!(
        h.line.as_deref(),
        Some("unfolding X.function Y.holey Y.function"),
        "{h:?}"
    );
}

/// A run that was refused too, with something unfolded for which antt knows no name: the note says what was unfolded, and why it shows no line.
#[test]
fn a_refused_run_without_a_line_says_what_it_unfolded() {
    let c = reads_two("from L.C use through\n", "through", "zero", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::StillRefused, Some("unfolding L.B.function")),
        "{h:?}"
    );
    let c = reads_two_as("from L.C use through\n", "through", "zero", "", true);
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::StillRefused, None),
        "{h:?}"
    );
    assert!(
        (d.notes.iter()).any(|(_, n)| n.contains("was refused too. That run had `L.B.function` unfolded too.")
            && n.contains("No line is given: antt knows no name that this declaration's `unfolding` line may write for `L.B.function`.")),
        "{:?}",
        d.notes
    );
}

/// Two roads to one definition: `function` through `L.D`, whose `pub use` does not pass the right to unfold on, and `Y.function` from its
/// own module. The line writes the one that such a line may write. With the first road alone it writes the whole path of the definition's own module.
#[test]
fn a_name_that_came_by_a_road_without_the_right_is_not_advised() {
    let by_two = "use L.A\nfrom L.D use function\nuse L.B as Y\n";
    let c = reads_two(by_two, "A.function", "function", "");
    let h = help(decl(&c, "t"));
    let line = "unfolding A.function Y.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let written = reads_two(by_two, "A.function", "function", &format!("{line}\n"));
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
    let by_one = "use L.A\nfrom L.D use function\n";
    let c = reads_two(by_one, "A.function", "function", "");
    let h = help(decl(&c, "t"));
    let line = "unfolding A.function L.B.function";
    assert_eq!(
        (&h.outcome, h.line.as_deref()),
        (&HelpOutcome::Admitted, Some(line)),
        "{h:?}"
    );
    let written = reads_two(by_one, "A.function", "function", &format!("{line}\n"));
    assert_eq!(
        decl(&written, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&written, "t").errors
    );
    // (and that name on a line is refused)
    let bad = reads_two(
        by_one,
        "A.function",
        "function",
        "unfolding A.function function\n",
    );
    assert!(
        decl(&bad, "t").errors[0]
            .words()
            .contains("`function` cannot be unfolded here"),
        "{:?}",
        decl(&bad, "t").errors
    );
}

/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// What the note without a line spells out can be written: the `use` lines into the header, the line under the signature. The name after `as`
/// occurs nowhere in the file's text: `X` does, here, and in the later texts `X1` does too, as a declaration, as a parameter of the block around
/// the declaration (a first form offered that one), and in a comment. The definition came in through another module's abbreviation,
/// or by a road without the right to unfold it.
#[test]
fn what_the_note_without_a_line_spells_out_can_be_written() {
    const THROUGH: &str = "use L.A as X\nfrom L.C use through\n";
    for (uses, other, block, under) in [
        (THROUGH.to_string(), "through", "", "X1"),
        (
            "use L.A as X\nfrom L.D use function\n".to_string(),
            "function",
            "",
            "X1",
        ),
        (
            format!("{THROUGH}\nX1 : ℕ\nX1 = zero\n"),
            "through",
            "",
            "X2",
        ),
        (
            THROUGH.to_string(),
            "through",
            "mod _ (X1 : ℕ) where\n",
            "X2",
        ),
        (
            format!("{THROUGH}-- X1, in a comment\n"),
            "through",
            "",
            "X2",
        ),
    ] {
        let pad = if block.is_empty() { "" } else { "  " };
        let at = |more: &str, line: &str| {
            let text = format!(
                "from L.Base use ℕ, zero, suc, Two, two\n{more}{uses}\n{block}{pad}t : Two X.function {other}\n{line}{pad}t = two (suc zero) (suc (suc zero))\n"
            );
            antt_terms::with_large_stack(move |stack| {
                crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
                check_with(
                    &text,
                    "M",
                    &mut MemoryModules(two_functions()),
                    CheckOptions::on(stack),
                )
            })
        };
        let c = at("", "");
        let h = help(decl(&c, "t"));
        assert_eq!(
            (&h.outcome, h.line.as_deref()),
            (&HelpOutcome::Admitted, None),
            "{uses}: {h:?}"
        );
        let with = h.with_use_lines.as_ref().expect("use lines");
        assert_eq!(with.uses, [format!("use L.B as {under}")], "{uses}{block}");
        assert_eq!(
            with.line,
            format!("unfolding X.function {under}.function"),
            "{uses}{block}"
        );
        let c = at(
            &format!("{}\n", with.uses.join("\n")),
            &format!("{pad}{}\n", with.line),
        );
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{uses}{block}: {:?}",
            decl(&c, "t").errors
        );
    }
}

/// The table of a plug-in's module hides a row that is not `pub`, like any other module's, so no `use` line is spelled out for such a
/// definition, though the file may name the module.
#[test]
fn no_use_line_is_spelled_out_for_a_private_definition_of_a_plug_ins_module() {
    use crate::plugin::{Bracket, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins};
    struct Gives;
    impl Plugin for Gives {
        fn root(&self) -> &str {
            "G"
        }
        fn describe(&self) -> String {
            "a giver of modules, of antt's tests".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                ["G.Base", "G.Private", "G.Private.Kid", "G.Public", "G.Via"],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            // (it builds none: the resolver behind it has their texts)
            if !["G.Base", "G.Private", "G.Private.Kid", "G.Public", "G.Via"].contains(&name) {
                return Err(format!("no module `{name}`"));
            }
            Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build<'t>(
            &self,
            _: &Bracket<'_>,
            _: &mut Scope<'_, '_, 't>,
        ) -> Result<crate::build::Node, Refusal> {
            unreachable!("it has no syntax")
        }
        fn format(
            &self,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
        ) -> Result<String, Refusal> {
            unreachable!("it has no syntax")
        }
    }
    let check_at = |uses: &str, one: &str, line: &str| {
        let text = format!(
            "from G.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} through\n{line}t = two (suc zero) (suc (suc zero))\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![
                std::sync::Arc::new(Gives) as std::sync::Arc<dyn Plugin>
            ])
            .expect("one root");
            // (An `abbrev pub` of `G.Private` itself may not come to its private `function`. One of a module below it still may, where the
            // definition is marked `unfoldable`: that is a known gap. When it is closed, this case wants another road or goes.)
            let texts = [
                ("G.Base", two_functions()["L.Base"].clone()),
                (
                    "G.Private",
                    "from G.Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n"
                        .to_string(),
                ),
                (
                    "G.Private.Kid",
                    "from G.Base use ℕ\nfrom G.Private use function\nabbrev pub through : ℕ\nthrough = function\n"
                        .to_string(),
                ),
                (
                    "G.Public",
                    "from G.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\nabbrev mid : ℕ\nmid = function\nabbrev pub through : ℕ\nthrough = mid\n"
                        .to_string(),
                ),
                (
                    "G.Via",
                    "from G.Base use ℕ\nfrom G.Public use function\nabbrev pub by : ℕ\nby = function\n"
                        .to_string(),
                ),
                // (a plain library beside the plug-in's)
                ("L", "pub mod A\npub mod W\n".to_string()),
                (
                    "L.A",
                    "from G.Base use ℕ, zero, suc\nunfoldable pub function : ℕ\nfunction = suc zero\n"
                        .to_string(),
                ),
                (
                    "L.W",
                    "from G.Base use ℕ\nfrom L.A use function\nabbrev pub also : ℕ\nalso = function\n"
                        .to_string(),
                ),
            ];
            let texts = Map::from_iter(texts.map(|(name, text)| (name.to_string(), text)));
            let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
                .expect("each root is a library");
            check_with(&text, "M", &mut resolve, CheckOptions::on(stack))
        })
    };
    let check = |uses: &str, line: &str| check_at(uses, "(suc zero)", line);
    let c = check("from G.Private.Kid use through\n", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines, &h.no_use_line[..]),
        (
            &HelpOutcome::Admitted,
            None,
            &None,
            &["No `use` line of this file can bring `G.Private.function` in from `G.Private`: it is private to `G.Private` and the modules below it, and to be named from here it wants `pub` where `G.Private` declares it".to_string()][..]
        ),
        "{h:?}"
    );
    // (what was spelled out before, written)
    let c = check(
        "from G.Private.Kid use through\nuse G.Private as X\n",
        "unfolding X.function\n",
    );
    let said = decl(&c, "t").errors[0].message.finding();
    assert!(
        said.starts_with("`X.function` cannot be named here: it is private to `G.Private`"),
        "{said}"
    );
    // a definition that is `pub` there is named as before, and the line holds
    let c = check("from G.Public use through\n", "");
    let h = help(decl(&c, "t"));
    assert_eq!(
        (h.line.as_deref(), h.no_use_line.len()),
        (Some("unfolding G.Public.function"), 0),
        "{h:?}"
    );
    let c = check(
        "from G.Public use through\n",
        "unfolding G.Public.function\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // Where no `use` line names the plug-in's module, its whole path is read all the same. So it is advised, as a file's module's is,
    // and no `use` line is spelled out. Written, it is admitted.
    let via = "from G.Via use by as through\n";
    let spelled = |c: &Checked| {
        let h = help(decl(c, "t"));
        let with = h.with_use_lines.as_ref();
        (
            h.line.clone(),
            with.map(|w| (w.uses.join("; "), w.line.clone())),
        )
    };
    assert_eq!(
        spelled(&check(via, "")),
        (Some("unfolding G.Public.function".to_string()), None)
    );
    let c = check(via, "unfolding G.Public.function\n");
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // (so is what was spelled out until then)
    let c = check(
        &format!("{via}use G.Public as X\n"),
        "unfolding X.function\n",
    );
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
    // Of two definitions without a name, one is a plain library's and one the plug-in's: each stands on the line by its whole path.
    let both = format!("{via}from L.W use also\n");
    let (line, with) = spelled(&check_at(&both, "also", ""));
    assert_eq!(with, None);
    let line = line.expect("a line");
    assert_eq!(line, "unfolding L.A.function G.Public.function");
    let c = check_at(&both, "also", &format!("{line}\n"));
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(
        decl(&c, "t").status,
        Status::Admitted,
        "{:?}",
        decl(&c, "t").errors
    );
}

/// (Where the session cannot tell whether the line may write a whole path: `THE_HELP_TAKES_NO_WHOLE_PATH`.)
/// The `use` line that the note spells out is held to what a `use` line of the file is held to. A definition in a module whose `mod` line is not
/// `pub`, and a definition that is not `pub` itself, can be reached through an abbreviation, and no `use` line of the file can bring either in from its own module. Written
/// all the same, the first `use` line stops the check of the whole file. So no line is spelled out, and the note says what is wanting.
#[test]
fn no_use_line_is_spelled_out_that_the_file_cannot_write() {
    // (how an entry goes on for a definition that is `pub`, where antt knows of no module that passes it on)
    const KNOWS_OF_NONE: &str = ". Or another module that this file can name could pass the definition on by a line marked `unfoldable pub`, and a `use` line bring it in from there. Among the modules that this file's imports reach, antt knows of none that does";
    const PRIVATE: &str = "No `use` line of this file can bring `L.B.function` in from `L.B`: module `L.B` is private to `L` and the modules below it: to be named from elsewhere it wants `pub mod B` in `L`";
    let check_at = |modules: &Map<String, String>, uses: &str, one: &str, line: &str| {
        let text = format!(
            "from L.Base use ℕ, zero, suc, Two, two\n{uses}\nt : Two {one} through\n{line}t = two (suc zero) (suc (suc zero))\n"
        );
        let modules = modules.clone();
        antt_terms::with_large_stack(move |stack| {
            crate::session::THE_HELP_TAKES_NO_WHOLE_PATH.set(true);
            check_with(
                &text,
                "M",
                &mut MemoryModules(modules),
                CheckOptions::on(stack),
            )
        })
    };
    let check = |modules: &Map<String, String>, uses: &str, line: &str| {
        check_at(modules, uses, "(suc zero)", line)
    };
    let with = |module: &str, text: &str| {
        let mut modules = two_functions();
        modules.insert(module.to_string(), text.to_string());
        modules
    };
    let private_module = with(
        "L",
        "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\n",
    );
    // (An `abbrev pub` of `L.B` itself may not come to its private `function`. One of a module below it still may, where the definition is
    // marked `unfoldable`: that is a known gap. When it is closed, this case wants another road or goes.)
    let mut private_definition = with(
        "L.B",
        "pub mod Kid\nfrom L.Base use ℕ, zero, suc\nunfoldable function : ℕ\nfunction = suc (suc zero)\n",
    );
    private_definition.insert(
        "L.B.Kid".to_string(),
        "from L.Base use ℕ\nfrom L.B use function\nabbrev pub through : ℕ\nthrough = function\n"
            .to_string(),
    );
    for (modules, uses, why) in [
        (&private_module, "from L.C use through\n", format!("{PRIVATE}{KNOWS_OF_NONE}")),
        // (no module can pass on what is not `pub`, so nothing is said of that)
        (
            &private_definition,
            "from L.B.Kid use through\n",
            "No `use` line of this file can bring `L.B.function` in from `L.B`: it is private to `L.B` and the modules below it, and to be named from here it wants `pub` where `L.B` declares it".to_string(),
        ),
    ] {
        let c = check(modules, uses, "");
        let d = decl(&c, "t");
        let h = help(d);
        assert_eq!(
            (&h.outcome, h.line.as_deref(), &h.with_use_lines, &h.no_use_line[..]),
            (&HelpOutcome::Admitted, None, &None, &[why.clone()][..]),
            "{h:?}"
        );
        // (that is all: nothing is said of a `use` line that could be written)
        let other = crate::report::BY_ANOTHER_NAME;
        let said = format!("may write for `L.B.function`. {other}. {why}.");
        assert!(
            (d.notes.iter()).any(|(_, n)| n.ends_with(&said))
                && !(d.notes.iter()).any(|(_, n)| n.contains("added to the file's header")),
            "{:?}",
            d.notes
        );
    }
    // of two definitions without a name, one in the private module: the sentence names that one, and the other is spoken of apart
    let mut two = private_module.clone();
    two.insert(
        "L.C".to_string(),
        "from L.Base use ℕ\nuse L.A as A\nfrom L.B use function\nabbrev pub also : ℕ\nalso = A.function\nabbrev pub through : ℕ\nthrough = function\n".to_string(),
    );
    let c = check_at(&two, "from L.C use also, through\n", "also", "");
    let d = decl(&c, "t");
    let h = help(d);
    assert_eq!(
        (&h.outcome, h.line.as_deref(), &h.with_use_lines),
        (&HelpOutcome::Admitted, None, &None),
        "{h:?}"
    );
    let nameless = (h.added.iter()).filter(|a| a.written_as.is_none());
    assert_eq!(nameless.count(), 2, "{h:?}");
    assert_eq!(h.no_use_line, [format!("{PRIVATE}{KNOWS_OF_NONE}")]);
    let said = format!(
        "{PRIVATE}{KNOWS_OF_NONE}. Each of the others gets one from a `use` line that brings the definition itself in from its own module, where "
    );
    assert!(
        d.notes.iter().any(|(_, n)| n.contains(&said)),
        "{:?}",
        d.notes
    );
    // ("from `L.B`": another module can pass the definition on, and from there a line of the file brings it)
    let mut passed_on = private_module.clone();
    passed_on.insert(
        "L.D".to_string(),
        "unfoldable pub from L.B use function\n".to_string(),
    );
    let c = check(
        &passed_on,
        "from L.C use through\nfrom L.D use function\n",
        "unfolding function\n",
    );
    let d = decl(&c, "t");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);

    // A MODULE THAT PASSES THE DEFINITION ON takes the place of the one that declares it, in the line that is spelled out: if the
    // file's imports reach it, the file can name it, and from there the definition may be unfolded. Here the parent does, as a
    // parent often does for what stands behind a private `mod` line; `L.C` takes the definition from there, so the file reaches it
    let lines = |c: &Checked| {
        let h = help(decl(c, "t"));
        let with = h.with_use_lines.as_ref();
        (
            with.map(|w| (w.uses.join("; "), w.line.clone())),
            h.no_use_line.clone(),
        )
    };
    let spelled = |uses: &str, line: &str| (Some((uses.to_string(), line.to_string())), Vec::new());
    let none_is_known = (None, vec![format!("{PRIVATE}{KNOWS_OF_NONE}")]);
    let facade = "pub mod Base\npub mod A\nmod B\npub mod C\npub mod D\nunfoldable pub from L.B use function\n";
    let from_the_parent =
        "from L.Base use ℕ\nfrom L use function\nabbrev pub through : ℕ\nthrough = function\n";
    let mut held = with("L", facade);
    held.insert("L.C".to_string(), from_the_parent.to_string());
    let c = check(&held, "from L.C use through\n", "");
    assert_eq!(lines(&c), spelled("use L as X", "unfolding X.function"));
    let said = "With `use L as X` added to the file's header, the line under this declaration's signature could read `unfolding X.function`. (This file cannot name `L.B`. `L` passes on the definitions of `L.B` that the line names.) antt has not tried these lines. (A `use` line";
    assert!(
        decl(&c, "t").notes.iter().any(|(_, n)| n.contains(said)),
        "{:?}",
