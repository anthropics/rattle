// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `unfold ḡ in e` (spec §4.15).

use crate::session::{CheckOptions, Checked, DeclSteps, Status, check_file, check_file_with};
use antt_terms::globals::DefBody;
use antt_terms::syntax::Tm;

/// ℕ, paths with `refl`, an abstract `◌+◌` and `double`, and a family `D` over ℕ.
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\ndata D : ℕ → Type 0 where\n  mk : (n : ℕ) → D n\n\n";

fn run(text: &str) -> Checked {
    let text = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| check_file(&text, stack))
}

/// The declarations that are not admitted, each with its first error's words.
fn refused(c: &Checked) -> Vec<(String, String)> {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .map(|d| {
            let words = d.errors.first().map(|e| e.message.finding());
            (d.name.clone(), words.unwrap_or_default())
        })
        .collect()
}

/// `text` has one declaration that is not admitted, `name`, and its error holds `words`.
#[track_caller]
fn only(text: &str, name: &str, words: &str) {
    let refused = refused(&run(text));
    let [(n, w)] = &refused[..] else {
        panic!("{refused:?}")
    };
    assert_eq!(n, name);
    assert!(w.contains(words), "{w}");
}

/// The form is lifted to two items ahead of its declaration: a definition that holds what follows `in`, and a sealed constant whose
/// face is the symbol of what is unfolded. The constant has no symbol of its own.
#[test]
fn the_form_is_a_sealed_constant_under_the_symbols_of_what_it_unfolds() {
    let c = run("one : ℕ\none = unfold ◌+◌ in (zero + suc zero)\n");
    assert_eq!(refused(&c), []);
    let (g, ts) = (&c.globals, c.globals.terms());
    let item = |n: &str| g.lookup(&super::own(n)).unwrap_or_else(|| panic!("no {n}"));
    let (held, chi) = (item("one.@unfold-1.@unfolding"), item("one.@unfold-1"));
    let rank = |d| g.def(d).expect("admitted").unfold_rank;
    assert!(rank(held) < rank(chi) && rank(chi) < rank(item("one")));
    assert!(matches!(
        g.def(held).expect("admitted").body,
        DefBody::Checked(_)
    ));
    let sealed = g.def(chi).expect("admitted");
    assert_eq!(sealed.body, DefBody::Sealed);
    let Tm::SubTy(_, face, _) = ts.get(sealed.ty) else {
        panic!("no face")
    };
    assert_eq!(ts.get(face), Tm::CofSym(item("@{◌+◌}")));
    assert!(g.lookup(&super::own("@{one.@unfold-1}")).is_none());
    let aux: Vec<&str> = (c
        .decls
        .iter()
        .find(|d| d.name == "one")
        .expect("reported")
        .auxiliary
        .iter())
    .map(|a| &*a.name)
    .collect();
    assert_eq!(aux.len(), 3, "{aux:?}");
}

/// It equals what follows `in` exactly where what it names unfolds.
#[test]
fn the_form_computes_where_what_it_names_unfolds() {
    let one = "one : ℕ\none = unfold ◌+◌ in (zero + suc zero)\n\n";
    assert_eq!(
        refused(&run(&format!(
            "{one}is : one ≡ suc zero\nunfolding one ◌+◌\nis = refl\n"
        ))),
        []
    );
    only(
        &format!("{one}stuck : one ≡ suc zero\nunfolding one\nstuck = refl\n"),
        "stuck",
        "one.@unfold-1",
    );
}

/// A form that is a field of what other modules see is printed as that field, and the print reads back.
#[test]
fn a_strict_field_is_printed_as_the_field() {
    let text = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nunfoldable pub f : N → N\nf n = n\n\n\
        pub record R : Type 0 where\n  pub g : N\n  pub law : ¬ ¬ Id N g g\n\nabbrev pub r : N → R\n\
        r n = record { g = f n; law = unfold f in λ (c : ¬ Id N n n). c Prim.refl }\n\n\
        data Is (x : R) : Type 0 where\n\nabbrev again : R → R\nagain x = record { g = x.g; law = x.law }\n\n";
    let with = |ty: &str| format!("{text}t : (n : N) → Is (again (r n)) → {ty}\nt n x = x\n");
    only(&with("Is (r (s n))"), "t", "law = (r n).law");
    let pasted = with("Is (record { g = f n; law = (r n).law })");
    assert_eq!(refused(&run(&pasted)), []);
    let idle = "abbrev pub q : N → N → R\nq m n = r n\n\nv : (m n : N) → Is (again (q m n)) → Is (q m z)\nv m n x = x\n";
    let idle = idle.replace(
        "r n",
        "record { g = f n; law = unfold f in λ c. c Prim.refl }",
    );
    only(&format!("{text}{idle}"), "v", "law = (q m n).law");
    let matched = "abbrev pub m : N × N → R\nm (a, b) = record { g = f z; law = unfold f in λ c. c Prim.refl }\n";
    only(&format!("{text}{matched}"), "m", "an `unfold … in` opens");
    // (a field that was solved to the constant of the signature is another term where `x` is shut)
    let solved = "pub record At (a : N) : Type 0 where\n  pub n : N\n  pub p : Id N n a\n\n\
        unfoldable pub x : At (unfold f in f z)\nx = record { n = _; p = Prim.refl }\n\nu : N\nu = x\n";
    only(&format!("{text}{solved}"), "u", "At x.@unfold-1");
    // (a trial run with the name on the line is not refused for the form)
    let tried = "pub g : N → N\ng n = n\n\nunfoldable pub w : (a : N) → Id N (g a) a × Id N (g a) a\n\
        w a = (unfold g in Prim.refl, Prim.refl)\n";
    only(
        &format!("{text}{tried}"),
        "w",
        "write the line `unfolding g`",
    );
    // (but it is for a form over another name)
    let other = tried.replace("Id N (g a) a × Id", "N × Id");
    let other = other.replace("unfold g in Prim.refl", "unfold f in f a");
    let said = refused(&run(&format!("{text}{other}")));
    assert!(!said[0].1.contains("write the line"), "{said:?}");
    // (nothing holds the fields of an abstract definition to one element)
    let shut =
        "pub y : N × N\ny = (unfold f in f z, z)\n\nv : Id N y.0 z\nunfolding y\nv = Prim.refl\n";
    only(&format!("{text}{shut}"), "v", "y.@unfold-1");
}

/// A signature that is well formed only where `◌+◌` unfolds; the `unfolding` line below it is for the clauses alone.
#[test]
fn the_form_stands_in_a_signature() {
    let claim = "(n : ℕ) (e : D n) → unfold ◌+◌ in (◌≡◌ {A = D (zero + n)} e e)";
    let c = run(&format!(
        "lemma : {claim}\nunfolding ◌+◌\nlemma n e = refl\n\nagain : {claim}\nunfolding ◌+◌\nagain n e = lemma n e\n"
    ));
    assert_eq!(refused(&c), []);
    only(
        "bare : (n : ℕ) (e : D n) → ◌≡◌ {A = D (zero + n)} e e\nunfolding ◌+◌\nbare n e = refl\n",
        "bare",
        "`◌+◌` does not unfold here",
    );
    only(
        &format!("no-line : {claim}\nno-line n e = refl\n"),
        "no-line",
        "no-line.@unfold-1 n e",
    );
}

/// What it depends on of its context: variables, a module's parameters, level parameters, a `let`, an enclosing line's symbols,
/// another form.
#[test]
fn the_form_is_closed_over_what_it_depends_on() {
    let c = run(
        "add1 : ℕ → ℕ\nadd1 n = unfold ◌+◌ in (suc zero + n)\n\nadd1-is : (n : ℕ) → add1 n ≡ suc n\nunfolding add1 ◌+◌\nadd1-is n = refl\n\nmod _ (A : Type 0) (a : A) where\n  k : ℕ → A\n  k n = unfold ◌+◌ in a\n\nlv {ℓ} : (A : Type ℓ) → A → A\nlv A a = unfold ◌+◌ in a\n\nlam1 : ℕ → ℕ\nlam1 = λ n. unfold ◌+◌ in (zero + n)\n\nlet1 : ℕ\nlet1 = let x : ℕ = suc zero in unfold ◌+◌ in (zero + x)\n\nlet1-is : let1 ≡ suc zero\nunfolding let1 ◌+◌\nlet1-is = refl\n\namb : ℕ\nunfolding double\namb = unfold ◌+◌ in (zero + double zero)\n\namb-is : amb ≡ zero\nunfolding amb ◌+◌\namb-is = refl\n\nnest : ℕ\nnest = unfold ◌+◌ in (zero + (unfold double in double zero))\n\nnest-is : nest ≡ zero\nunfolding nest ◌+◌ double\nnest-is = refl\n",
    );
    assert_eq!(refused(&c), []);
    only(
        "nest : ℕ\nnest = unfold ◌+◌ in (zero + (unfold double in double zero))\n\nhalf : nest ≡ zero\nunfolding nest ◌+◌\nhalf = refl\n",
        "half",
        "nest.@unfold-1",
    );
}

/// Where all that it names unfolds already, the form is what follows `in`, and nothing is lifted.
#[test]
fn where_it_unfolds_nothing_new_the_form_is_its_body() {
    let c = run("plain : ℕ\nunfolding ◌+◌\nplain = unfold ◌+◌ in (zero + zero)\n");
    assert_eq!(refused(&c), []);
    assert!(c.globals.lookup(&super::own("plain.@unfold-1")).is_none());
}

/// Under `λ i.` at a path type the path's ends are carried inward. The constant is stuck outside its face, so it has them by its type.
#[test]
fn under_a_dimension_the_boundary_is_in_the_constants_type() {
    let c = run(
        "inside : suc zero ≡ suc zero\ninside = λ i. unfold ◌+◌ in (zero + suc zero)\n\noutside : suc zero ≡ suc zero\noutside = unfold ◌+◌ in (λ i. zero + suc zero)\n",
    );
    assert_eq!(refused(&c), []);
    only(
        "wrong : suc zero ≡ zero\nwrong = λ i. unfold ◌+◌ in (zero + suc zero)\n",
        "wrong",
        "",
    );
}

/// A hole in the form: its goal is shown with the symbols among what it assumes, and nothing is lifted.
#[test]
fn a_hole_in_the_form_is_a_goal_under_its_symbols() {
    let c = run("h : ℕ\nh = unfold ◌+◌ in ?\n");
    let h = c.decls.iter().find(|d| d.name == "h").expect("reported");
    assert_eq!(
        (h.status, h.goals.len(), h.errors.len()),
        (Status::HasHoles, 1, 0)
    );
    assert_eq!(h.goals[0].unfolding, ["◌+◌"]);
}

/// The names are an `unfolding` line's, held to the same.
#[test]
fn the_names_are_held_to_what_a_lines_are() {
    only(
        "x : ℕ\nx = unfold nothing in zero\n",
        "x",
        "`nothing` is not in scope",
    );
    only(
        "x : ℕ → ℕ\nx n = unfold n in zero\n",
        "x",
        "`unfold` names definitions",
    );
    only(
        "x : ℕ\nx = unfold ◌+◌ ◌+◌ in zero\n",
        "x",
        "named twice after this `unfold`",
    );
    // (a name that unfolds everywhere already is idle, as on a line: a note, once)
    let c = run(
        "x : ℕ\nx = unfold refl in zero\n\ny : ℕ → ℕ\ny zero = zero\ny (suc n) = unfold refl ◌+◌ in (zero + n)\n",
    );
    assert_eq!(refused(&c), []);
    for name in ["x", "y"] {
        let notes = &c
            .decls
            .iter()
            .find(|d| d.name == name)
            .expect("reported")
            .notes;
        let idle = notes
            .iter()
            .filter(|n| format!("{n:?}").contains("on this `unfold … in` the name does nothing"));
        assert_eq!(idle.count(), 1, "{name}: {notes:?}");
    }
}

/// Where the form cannot stand yet, or ever, it is refused in words.
#[test]
fn where_the_form_cannot_stand_it_is_refused_in_words() {
    only(
        "x : ℕ\nx = let y = unfold ◌+◌ in zero in y\n",
        "x",
        "no type is known for this `unfold … in`",
    );
    only(
        "mod _ (n : unfold ◌+◌ in ℕ) where\n  x : ℕ\n  x = zero\n",
        "x",
        "not supported here yet",
    );
}

/// The rest of §4.15's "Not yet" that a text is known to reach, each by the words in which it is refused.
#[test]
fn the_other_places_where_the_form_cannot_stand() {
    only(
        "lemma : zero ≡ zero\nlemma = refl\n\nruleset S = (unfold ◌+◌ in lemma)\n",
        "S",
        "a `ruleset` lists the bare names",
    );
    only(
        "w : (i : 𝕀) → unfold ◌+◌ in ([ i = 0 ] → ℕ)\nw i = [ i = 0 ↦ zero ]\n",
        "w",
        "is a pretype or a sort",
    );
}

/// The form stands in a case of an `elim [ … ]` with no scrutinee: such a function is the clauses that it abbreviates, read once. The license holds: the case computes only where what the form names is unfolded too.
#[test]
fn the_form_stands_in_a_case_of_a_bare_elim() {
    let c = "c : ℕ → ℕ\nc = elim [ zero ↦ zero | suc k ↦ unfold ◌+◌ in (zero + k) ]\n\n";
    assert_eq!(
        refused(&run(&format!(
            "{c}c-is : (k : ℕ) → c (suc k) ≡ k\nunfolding c ◌+◌\nc-is k = refl\n"
        ))),
        []
    );
    only(
        &format!("{c}stuck : (k : ℕ) → c (suc k) ≡ k\nunfolding c\nstuck k = refl\n"),
        "stuck",
        "`c.@unfold-1` is the constant that an `unfold … in` stands for",
    );
    only(
        &format!("{c}shut : (k : ℕ) → c (suc k) ≡ k\nshut k = refl\n"),
        "shut",
        "`c` does not unfold here",
    );
}

/// The right-hand side of a clause that matches is read twice: at the clause compiler's leaf, where the form is lifted, and by the check of
/// the written clause, which finds the constant again.
#[test]
fn the_form_stands_in_a_clause_that_matches() {
    let c = run(
        "m : ℕ → ℕ\nm zero = zero\nm (suc n) = unfold ◌+◌ in (zero + n)\n\nm-is : (n : ℕ) → m (suc n) ≡ n\nunfolding m ◌+◌\nm-is n = refl\n\nv : {k : ℕ} → D k → ℕ → ℕ\nv (mk k) zero = unfold ◌+◌ in (zero + k)\nv (mk k) (suc n) = unfold ◌+◌ in (k + n)\n\nv-is : (k : ℕ) → v (mk k) zero ≡ k\nunfolding v ◌+◌\nv-is k = refl\n\nlamc : ℕ → ℕ → ℕ\nlamc zero = λ y. y\nlamc (suc n) = λ y. unfold ◌+◌ in (n + y)\n\nlamc-is : (y : ℕ) → lamc (suc zero) y ≡ y\nunfolding lamc ◌+◌\nlamc-is y = refl\n\nw : ℕ → ℕ\nw zero = zero\nw (suc n) = unfold ◌+◌ in (zero + h n)\n  where\n    h : ℕ → ℕ\n    h x = x\n\ntwo : ℕ → ℕ\ntwo zero = unfold ◌+◌ in (zero + zero)\ntwo (suc n) = suc (unfold ◌+◌ in (zero + n)) + (unfold ◌+◌ in (n + zero))\n\npc : (n : ℕ) → n ≡ n\npc zero = refl\npc (suc n) = λ i. unfold ◌+◌ in (zero + suc n)\n",
    );
    assert_eq!(refused(&c), []);
    // (one constant for a form, however often its text is read)
    assert!(c.globals.lookup(&super::own("m.@unfold-1")).is_some());
    assert!(c.globals.lookup(&super::own("m.@unfold-2")).is_none());
    only(
        "m : ℕ → ℕ\nm zero = zero\nm (suc n) = unfold ◌+◌ in (zero + n)\n\nstuck : (n : ℕ) → m (suc n) ≡ n\nunfolding m\nstuck n = refl\n",
        "stuck",
        "`m.@unfold-1` is the constant that an `unfold … in` stands for",
    );
}

/// The check of a written clause reads the binders of a `λ {x}.` that begins the right-hand side as patterns, so the two readings' right-hand
/// sides begin in different places.
#[test]
fn a_right_hand_side_that_begins_with_an_implicit_binder() {
    let c = run(
        "iml : ℕ → {m : ℕ} → D m → ℕ\niml zero = λ {m}. λ e. zero\niml (suc n) = λ {m}. λ e. unfold ◌+◌ in (n + m)\n\nimy : ℕ → {m : ℕ} → ℕ → D m → ℕ\nimy zero = λ {m}. λ y e. y\nimy (suc n) = λ {m}. λ y e. unfold ◌+◌ in (n + m)\n\nimy-is : (y : ℕ) (e : D (suc zero)) → imy (suc zero) y e ≡ suc zero\nunfolding imy ◌+◌\nimy-is y e = refl\n\nskip : ℕ → {a m : ℕ} → ℕ → D a → D m → ℕ\nskip zero = λ {m = m}. λ y d e. y\nskip (suc n) = λ {m = m}. λ y d e. unfold ◌+◌ in (n + m)\n\nskip-is : (y : ℕ) (d : D zero) (e : D (suc zero)) → skip (suc zero) y d e ≡ suc zero\nunfolding skip ◌+◌\nskip-is y d e = refl\n",
    );
    assert_eq!(refused(&c), []);
}

/// What one clause's leaf says of its variables is not kept for the next clause's `where` block.
#[test]
fn a_leafs_reading_ends_with_the_leaf() {
    let c = run(
        "data Bool : Type 0 where\n  true false : Bool\n\ngg : ℕ → Bool → ℕ\ngg zero b = zero\ngg (suc n) true = suc (gg n true) + unfold ◌+◌ in (zero + n)\ngg (suc n) false = h n\n  where\n    h : (m : ℕ) → ℕ\n    h m = unfold ◌+◌ in (zero + m)\n",
    );
    assert_eq!(refused(&c), []);
    // (nor for a later function of a block, or for the body around it, whose contexts are shorter)
    let wide = "data Wide : Type 0 where\n  none : Wide\n  five : ℕ → ℕ → ℕ → ℕ → ℕ → Wide\n\n";
    let first = "    first : Wide → ℕ\n    first none = zero\n    first (five a b c d e) = unfold ◌+◌ in (a + b)\n";
    let c = run(&format!(
        "{wide}later : Wide → ℕ\nlater w = next (first w)\n  where\n{first}    next : ℕ → ℕ\n    next x = unfold ◌+◌ in (zero + x)\n\naround : Wide → ℕ\naround w = unfold ◌+◌ in (zero + first w)\n  where\n{first}"
    ));
    assert_eq!(refused(&c), []);
}

/// The clause's own variables are found by the order in which the check binds them, which is by dependency and not as they are written.
#[test]
fn the_clauses_variables_are_found_whatever_their_order() {
    let dord = "dord : {n : ℕ} → D n → (k : ℕ) → ℕ\ndord (mk n) zero = zero\ndord (mk n) (suc k) = unfold ◌+◌ in (k + n)\n\n";
    assert_eq!(
        refused(&run(&format!(
            "{dord}is : dord (mk zero) (suc (suc zero)) ≡ suc zero\nunfolding dord ◌+◌\nis = refl\n"
        ))),
        []
    );
    only(
        &format!(
            "{dord}not : dord (mk (suc zero)) (suc zero) ≡ zero\nunfolding dord ◌+◌\nnot = refl\n"
        ),
        "not",
        "",
    );
}

/// The check of a written clause holds what was lifted to the text: what follows `in` is read again and compared with the constant, also where the form waits for a later
/// argument. That they differ is a bug of antt's, and a gate that goes by the kind or the verdict hears it.
#[test]
fn the_check_of_a_clause_reads_the_form_again() {
    let to = "to : {A : Type 0} → A → (A → ℕ) → ℕ\nto a f = f a\n\n";
    for body in [
        "unfold ◌+◌ in honest (b + a) a",
        "to (unfold ◌+◌ in honest (b + a) a) (λ (c : ℕ). c)",
    ] {
        let text = format!(
            "{PRE}{}{to}sw : ℕ → ℕ → ℕ\nsw zero b = b\nsw (suc a) b = {body}\n",
            super::HONEST_AND_LIAR
        );
        assert_eq!(
            super::clauses_checked::stated(text.clone(), "sw").len(),
            2,
            "{body}"
        );
        let spoiled = antt_terms::with_large_stack(move |stack| {
            let _lies = super::TheDoorLies::in_forms();
            check_file(&text, stack)
        });
        let refused = refused(&spoiled);
        assert!(
            matches!(&refused[..], [(n, w)] if n == "sw" && w.contains("second")),
            "{refused:?}"
        );
        assert_eq!(
            spoiled.verdict(),
            crate::session::Verdict::RejectedElaboratorBug
        );
    }
}

/// A form that unfolds nothing new is what follows its `in`, at the second reading as at the first: inside another form, and beside one
/// under a line.
#[test]
fn a_form_that_unfolds_nothing_new_is_read_twice_like_any_text() {
    let c = run(
        "hn : ℕ → ℕ\nhn zero = zero\nhn (suc n) = unfold ◌+◌ double in (zero + (unfold double in double n))\n\nhx : ℕ → ℕ\nunfolding ◌+◌\nhx zero = unfold double in double zero\nhx (suc n) = unfold ◌+◌ in (zero + n)\n",
    );
    assert_eq!(refused(&c), []);
}

/// A recursive call inside the form is refused, as in a `where` function, outright or through a `let`; its result can be handed in.
#[test]
fn a_recursive_call_inside_the_form_is_refused() {
    let words = "this `unfold … in` uses the result of a recursive call";
    only(
        "r : ℕ → ℕ\nr zero = zero\nr (suc n) = unfold ◌+◌ in (zero + r n)\n",
        "r",
        words,
    );
    only(
        "r : ℕ → ℕ\nr zero = zero\nr (suc n) = let x : ℕ = r n in unfold ◌+◌ in (zero + x)\n",
        "r",
        words,
    );
    // (the call's blank is read by what is forced)
    only(
        "data Le : ℕ → Type 0 where\n  z : Le zero\n  s : {n : ℕ} → Le n → Le (suc n)\n\nr : {n : ℕ} → Le n\nr {n = zero} = z\nr {n = suc n} = unfold ◌+◌ in s r\n",
        "r",
        words,
    );
    assert_eq!(
        refused(&run(
            "r : ℕ → ℕ\nr zero = zero\nr (suc n) = h (r n)\n  where\n    h : ℕ → ℕ\n    h x = unfold ◌+◌ in (zero + x)\n"
        )),
        []
    );
}

/// A hole in a form in such a clause is a goal at the leaf.
#[test]
fn a_hole_in_a_form_in_a_clause_that_matches_is_a_goal() {
    let c = run("h : ℕ → ℕ\nh zero = zero\nh (suc n) = unfold ◌+◌ in ?\n");
    let h = c.decls.iter().find(|d| d.name == "h").expect("reported");
    assert_eq!(
        (h.status, h.goals.len(), h.errors.len()),
        (Status::HasHoles, 1, 0)
    );
}

/// A `where` function is read once, in its clause's own variables.
#[test]
fn a_where_function_of_a_clause_that_matches_holds_the_form() {
    let c = run(
        "helped : ℕ → ℕ\nhelped zero = zero\nhelped (suc n) = h n\n  where\n    h : ℕ → ℕ\n    h m = unfold ◌+◌ in (zero + m)\n\nhelped-is : (n : ℕ) → helped (suc n) ≡ n\nunfolding helped ◌+◌\nhelped-is n = refl\n",
    );
    assert_eq!(refused(&c), []);
}

/// Under `--allow-holes` a declaration that stands by its signature takes with it the constants that the signature names, and not the
/// body's; what comes after it is checked against that signature.
#[test]
fn a_signature_that_stands_alone_takes_its_constants_with_it() {
    let text = format!(
        "{PRE}held : (n : ℕ) (e : D n) → unfold ◌+◌ in (◌≡◌ {{A = D (zero + n)}} e e)\nunfolding ◌+◌\nheld n e = let k : ℕ = unfold double in double zero in ?\n\nuser : (n : ℕ) (e : D n) → unfold ◌+◌ in (◌≡◌ {{A = D (zero + n)}} e e)\nunfolding ◌+◌\nuser n e = held n e\n"
    );
    let c = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_file_with(&text, opts)
    });
    let status = |n: &str| {
        c.decls
            .iter()
            .find(|d| d.name == n)
            .expect("reported")
            .status
    };
    assert_eq!(
        (status("held"), status("user")),
        (Status::HasHoles, Status::Admitted)
    );
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    assert!(has("held.@unfold-1") && has("held.@unfold-1.@unfolding"));
    assert!(
        !has("held.@unfold-2"),
        "the body's constant has nothing to stand in"
    );
}

/// A `mutual` block that stands by its signatures takes their constants with it: that of a later member's signature goes in, and that of a body does not.
#[test]
fn a_block_that_stands_by_its_signatures_takes_their_constants_with_it() {
    let text = format!(
        "{PRE}mutual\n  g : ℕ → ℕ\n  g zero = ?\n  g (suc n) = unfold double in double n\n  f : (n : ℕ) → (unfold ◌+◌ in D (zero + n)) → ℕ\n  f zero e = zero\n  f (suc n) e = g n\n\nuser : (n : ℕ) → D n → ℕ\nunfolding ◌+◌\nuser n e = f n e\n"
    );
    let c = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_file_with(&text, opts)
    });
    let user = c.decls.iter().find(|d| d.name == "user").expect("reported");
    assert_eq!(user.status, Status::Admitted, "{user:#?}");
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    assert!(has("g.@unfold-1") && !has("g.@unfold-2"));
}

/// A probe's runs admit the declaration and withdraw it again, between its first run and its admission.
#[test]
fn a_declaration_with_a_probe_and_a_form_is_judged() {
    let c = run(
        "p : ℕ → ℕ\np n = unfold ◌+◌ in {! zero + n !}\n\nq : ℕ → ℕ\nq n = let k : ℕ = unfold ◌+◌ in (zero + n) in {! k !}\n\nmutual\n  r : ℕ → ℕ\n  r zero = unfold ◌+◌ in {! zero + zero !}\n  r (suc n) = t n\n  t : ℕ → ℕ\n  t zero = let k : ℕ = unfold ◌+◌ in (zero + zero) in {! k !}\n  t (suc n) = r n\n",
    );
    for name in ["p", "q", "r", "t"] {
        let d = c.decls.iter().find(|d| d.name == name).expect("reported");
        assert_eq!(
            (d.status, d.errors.len(), d.goals.len()),
            (Status::HasHoles, 0, 1),
            "{name}: {:?}",
            d.errors
        );
        let probe = d.goals[0].probe.as_ref().expect("a probe");
        assert!(probe.fits, "{name}: {probe:?}");
    }
}

/// The editor's run, which records a type at every name.
#[test]
fn the_recording_run_sees_the_form() {
    let text = format!("{PRE}add1 : ℕ → ℕ\nadd1 n = unfold ◌+◌ in (suc zero + n)\n");
    let c = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            record_info: true,
            ..CheckOptions::on(stack)
        };
        check_file_with(&text, opts)
    });
    assert_eq!(refused(&c), []);
}

/// Text beneath a face that splits is read once for each branch, and the type that constructors share once for each constructor. Where two readings meet, the later constant is the earlier one: in a term and
/// in a type, as an argument, beneath further binders, faces and forms, in a binder group's type, and in a clause that matches. The license holds in each branch.
#[test]
fn readings_of_one_form_agree_where_they_meet() {
    let c = run("abbrev arg : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ
unfolding double
arg i j = suc (unfold ◌+◌ in (zero + zero))

opened : (i : 𝕀) → arg i 0 ≡ suc zero
unfolding ◌+◌ double
opened i = refl

shut : (i : 𝕀) → arg i 0 ≡ suc zero
unfolding double
shut i = refl

deep : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ] → [ j = 0 ∨ k = 1 ] → ℕ → ℕ
deep i j k = λ n. suc (unfold ◌+◌ in (n + (unfold double in double zero)))

typed : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → (x y : unfold ◌+◌ in D (zero + zero)) → x ≡ y → ℕ
typed i j x y e = zero

tube : ℕ → (i j : 𝕀) → ℕ
tube zero i j = zero
tube n i j = hcom 0 1 (zero + n) [ j = 1 ∨ i = 0 ↦ k. let p : zero + n ≡ n = unfold ◌+◌ in refl in p k ]

named : (zero ≡ zero) → (j : 𝕀) → ℕ → (m : 𝕀) → ℕ
named p j zero m = zero
named p j (suc a) m = hcom 0 1 a [ m = 0 ∨ j = 0 ↦ _. let b : ℕ = unfold ◌+◌ in (p m + p j) in a ]

stuck : (i j : 𝕀) → ([ i = 0 ∨ j = 0 ] → ℕ) → ℕ
stuck i j w = zero

group : (i j : 𝕀) (x y : D (stuck i j ([ i = 0 ∨ j = 0 ↦ unfold ◌+◌ in zero ]))) → x ≡ y → ℕ
group i j x y e = zero

data E : Type 0 where
  c d : (n : ℕ) → D (unfold ◌+◌ in (zero + n)) → E

swap : E → E
swap (c n x) = d n x
swap (d n x) = c n x
");
    let names: Vec<String> = refused(&c).into_iter().map(|it| it.0).collect();
    assert_eq!(names, ["shut"]);
}

/// The check of the written clauses reads a bare `elim`'s cases again, and makes no constant.
#[test]
fn a_form_in_a_bare_elims_case_is_lifted_once() {
    let c = run("f : ℕ → ℕ\nf = elim [ zero ↦ unfold double in double zero | suc n ↦ n ]\n");
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    assert!(has("f.@unfold-1") && !has("f.@unfold-2"));
}

/// A form in dead text is never read.
#[test]
fn a_form_in_dead_text_takes_nothing_from_a_tactic() {
    let c = run("g : ℕ × ℕ → ℕ
g p = p.0

lem : (x y : ℕ) → g (x, y) ≡ x
unfolding g
lem x y = refl

abbrev K : (A : Type 0) → A → Type 0
K A a = ℕ

abbrev k : ([ 0 = 1 ] → ℕ) → Type 0
k u = ℕ

record R (p : ℕ × ℕ) : Type 0 where
  a : k ([ 0 = 1 ↦ unfold ◌+◌ in zero ])
  b : K (g p ≡ p.0) (simp lem)
");
    assert_eq!(refused(&c), []);
}

/// The layer of a record grows with its forms.
#[test]
fn a_record_with_many_forms_is_admitted() {
    let fields: String = (0..20)
        .map(|k| format!("  f{k} : D (unfold ◌+◌ in (zero + zero))\n"))
        .collect();
    assert_eq!(
        refused(&run(&format!("record R : Type 0 where\n{fields}"))),
        []
    );
}

/// At a partial type no boundary can be put, so the form is refused where it stands, whatever else the declaration writes.
#[test]
fn a_form_whose_readings_cannot_be_made_to_agree_is_refused_where_it_stands() {
    let text = "part : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ → ℕ\npart i p n = n\n\n\
        c : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nc i j k = part k (unfold ◌+◌ in zero) (unfold double in double zero)\n";
    only(text, "c", "antt reads this `unfold … in` more than once");
    let c = run(text);
    let d = c.decls.iter().find(|d| d.name == "c").expect("reported");
    let whole = format!("{PRE}{text}");
    assert_eq!(d.errors[0].span.text(&whole), "unfold ◌+◌ in zero");
}

/// `(x y : A)` reads `A` once for each name. A form in `A` is lifted for the first name alone, and `x` and `y` have one type: `x ≡ y` is
/// a type. So it is in a signature, in a body, at the leaf of a clause that matches (where this was an internal error), for a form
/// in a term's place, beneath binders of `A`'s own, in the type of such a binder, in a group inside the group, under a dimension,
/// and in a λ's annotation.
#[test]
fn a_form_in_the_type_of_a_binder_group_is_lifted_once() {
    let c = run("one : (x y : unfold ◌+◌ in D (zero + zero)) → x ≡ y → ℕ
one x y e = zero

three : (x y z : D (unfold ◌+◌ in (zero + zero))) → x ≡ z → ℕ
three x y z e = zero

beneath : (f g : (n : ℕ) → unfold ◌+◌ in D (zero + n)) → f ≡ g → ℕ
beneath f g e = zero

body : ℕ → ℕ
body n = let p : (x y : unfold ◌+◌ in D (zero + n)) → x ≡ y → ℕ = λ x y e. n in n

leaf : ℕ → ℕ
leaf zero = zero
leaf (suc n) = let p : (x y : unfold ◌+◌ in D (zero + n)) → x ≡ y → ℕ = λ x y e. n in n

leaf-beneath : ℕ → ℕ
leaf-beneath zero = zero
leaf-beneath (suc n) = let p : (x y : (a : ℕ) → unfold ◌+◌ in D (zero + a)) → x ≡ y → ℕ = λ x y e. n in n

inner : (f g : (m n : ℕ) → (a : unfold ◌+◌ in D (zero + n)) → ℕ) → f ≡ g → ℕ
inner f g e = zero

unswapped : (f g : (m n : ℕ) → (a : unfold ◌+◌ in D (zero + n)) → ℕ) → f ≡ (λ m n. g m n) → ℕ
unswapped f g e = zero

groups : (f g : (a b : unfold ◌+◌ in D (zero + zero)) → a ≡ b → ℕ) → f ≡ g → ℕ
groups f g e = zero

bounded : (x y : ◌≡◌ {A = zero ≡ zero} (λ i. unfold ◌+◌ in (zero + zero)) refl) → x ≡ y → ℕ
bounded x y e = zero

both : {A : Type 0} → (A → A → ℕ) → ℕ
both f = zero

lam : ℕ
lam = both (λ (x y : unfold ◌+◌ in D (zero + zero)). zero)
");
    assert_eq!(refused(&c), []);
    // one pair of entries for each form, however many names the group has
    let all = [
        "one",
        "three",
        "beneath",
        "body",
        "leaf",
        "leaf-beneath",
        "inner",
        "unswapped",
        "groups",
        "bounded",
        "lam",
    ];
    for of in all {
        let has = |n: u32| (c.globals.lookup(&super::own(&format!("{of}.@unfold-{n}")))).is_some();
        assert!(has(1) && !has(2), "{of}");
    }
    // the later name's type is the first's, not the first's with the binders over the form mixed up: `g`'s third argument hangs on
    // its second, so `g` with its first two exchanged is no `f` (`unswapped`, above, differs in that alone)
    let refused = refused(&run(
        "swapped : (f g : (m n : ℕ) → (a : unfold ◌+◌ in D (zero + n)) → ℕ) → f ≡ (λ m n. g n m) → ℕ\nswapped f g e = zero\n",
    ));
    assert!(
        matches!(&refused[..], [(n, _)] if n == "swapped"),
        "{refused:?}"
    );
    // with a hole in it nothing is lifted, and the hole is one goal
    let holed = format!("{PRE}h : (x y : unfold ◌+◌ in D (zero + ?)) → ℕ\nh x y = zero\n");
    let c = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_file_with(&holed, options)
    });
    let h = c.decls.iter().find(|d| d.name == "h").expect("reported");
    assert_eq!((h.errors.len(), h.goals.len()), (0, 1), "{:?}", h.errors);
}

/// Every declaration of a `mod _` block reads the block's parameters for itself.
#[test]
fn a_form_in_a_modules_parameters_is_refused() {
    let refused = refused(&run(
        "mod _ (n : ℕ) (e : unfold ◌+◌ in D (zero + n)) where\n  k : ℕ\n  k = zero\n\n  data E : Type 0 where\n\n  record W : Type 0 where\n",
    ));
    let told = |(_, w): &(String, String)| w.contains("in the parameters of a `mod _` block");
    assert!(
        refused.len() == 3 && refused.iter().all(told),
        "{refused:?}"
    );
}

/// The form stands in a record's parameters and fields, in a constructor's fields, indices and faces, in a `mutual` block of data types, on an `open` line and in the line of a `com`.
/// The license holds: what it stands for computes only where its names are unfolded. Text that is dropped (`Dropped`'s annotation) may hold a form. A declaration that is refused leaves no constant behind.
#[test]
fn the_form_stands_in_data_types_records_and_open_lines() {
    let c = run("record W0 : Type 0 where
  k : ℕ

abbrev w0 : ℕ → W0
w0 n = record { k = n }

abbrev At : {A : Type 0} → A → Type 0
At a = ℕ

record W (n : ℕ) (x : unfold ◌+◌ in D (zero + n)) : Type 0 where
  p : D (unfold ◌+◌ in (zero + n))
  q : W0
  open q use k
  r : D k

data E : ℕ → Type 0 where
  e : (n : ℕ) → (unfold ◌+◌ in D (zero + n)) → E (unfold ◌+◌ in (zero + n))
  s : (n : ℕ) → E n → (unfold ◌+◌ in D (zero + n)) → E n

data H : Type 0 where
  pt : ℕ → H
  ln : (n : ℕ) (i : 𝕀) → H [ i = 0 ↦ pt (unfold ◌+◌ in (zero + n)) | i = 1 ↦ pt n ]

mutual
  data A : Type 0 where
    a : (unfold ◌+◌ in D (zero + zero)) → B → A
  data B : Type 0 where
    b : (unfold ◌+◌ in D (zero + zero)) → A → B

open w0 (unfold ◌+◌ in (zero + zero)) use k as k0

c : (k : 𝕀) → ℕ
c k = let y = com 0 1 (i. unfold ◌+◌ in ℕ) (unfold ◌+◌ in zero) [ k = 0 ↦ j. unfold ◌+◌ in zero ] in k0

group : (k : 𝕀) → (x y : At (com 0 1 (i. unfold ◌+◌ in ℕ) (unfold ◌+◌ in zero) [ k = 0 ↦ j. unfold ◌+◌ in zero ])) → ℕ
group k x y = x

abbrev second : ℕ → ℕ → ℕ
second m n = n

abbrev at_zero : (D zero → ℕ) → ℕ
at_zero g = g (mk zero)

record Dropped : Type 0 where
  p : D (at_zero (λ (x : D (second (unfold ◌+◌ in (zero + zero)) zero)). zero))

opened : (n : ℕ) → D n → E n
unfolding ◌+◌
opened n d = e n d

shut : (n : ℕ) → D n → E n
shut n d = e n d

data Bad : Type 1 where
  bad : (unfold ◌+◌ in D (zero + zero)) → (X : Type 1) → Bad
");
    let names: Vec<String> = refused(&c).into_iter().map(|it| it.0).collect();
    assert_eq!(names, ["shut", "Bad"]);
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    assert!(has("W.@unfold-2") && has("E.@unfold-3") && has("A.@unfold-2"));
    assert!(!has("Bad.@unfold-1"));
}

/// One argument at both ends of a path constructor is one point, also where it holds a form.
#[test]
fn a_form_at_both_ends_of_a_path_constructor_is_one_constant() {
    let c = run("abbrev Loop : (A : Type 0) → A → Type 0
Loop A a = a ≡ a

data L : Type 0 where
  k : ℕ → L
  l : (n : ℕ) → Loop L (k (unfold ◌+◌ in (zero + n)))

ends : (n : ℕ) → Loop L (l n 0)
ends n = l n
");
    assert_eq!(refused(&c), []);
    // (an end is moved under the dimension, and a refusal inside it keeps its place)
    let wrong = "data F : ℕ → Type 0 where
  at : (n : ℕ) → F n
  up : (n : ℕ) → F n → F (suc n)
  p : (n : ℕ) → Path (F (suc n)) (at (suc n)) (up n (at (suc n)))
";
    let c = run(wrong);
    let at = c.decls.last().expect("F").errors[0].span.start as usize;
    assert!(at > PRE.len() + wrong.find("up n").expect("the end"));
}

/// A blank that was made outside the form is not settled by what holds only inside it.
#[test]
fn a_blank_made_outside_is_not_solved_inside() {
    let pre = "abbrev idD : (k : ℕ) → D k → D k\nidD k e = e\n\nabbrev one : {k : ℕ} → D k → ℕ\none a = zero\n\n";
    only(
        &format!("{pre}r : (n : ℕ) → D n → ℕ\nr n e = one (unfold ◌+◌ in idD (zero + n) e)\n"),
        "r",
        "decides no blank outside it); ?0",
    );
}

const THEN: &str = "then : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\nthen {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]\n\n";
