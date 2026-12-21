// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One name, one variable, in all that a refusal prints. The name that a binder without a name of its own is
//! given while a term that mentions it is printed hangs on the context, and not on which such binders the term mentions: printed
//! one by one, the two sides of a refusal called two such binders `x`, or `h`. And the two sides are printed by one assignment of
//! names, so that a name which only one of them shows moves the variables in both or in neither.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_file, check_with};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Tg (n : ℕ) : Type 0 where
  tg : Tg n

G : (n : ℕ) (y : Tg n) → Type 0
G n y = ℕ
";

/// After [`PRE`]: a way to a term that mentions a variable which is bound as `_`. With `f (mk _ p) = let t : Tg n = _ in let a : W n t = p in …`
/// the blank is solved by the first field.
const UNNAMED: &str = "
data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

data P (n : ℕ) : Type 0 where
  mk : (x : Tg n) → W n x → P n
";

/// `app` checked as `lib.App` beside `low` as `lib.Low`; the first refusal of `name`.
fn beside(low: &str, app: &str, name: &'static str) -> String {
    let (low, app) = (low.to_string(), app.to_string());
    antt_terms::with_large_stack(move |stack| {
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        d.errors.first().expect("a refusal").message.finding()
    })
}

fn mismatch(c: &Checked, name: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    e.message.finding()
}

/// Two unnamed induction hypotheses of a recursion, one on each side of a refusal: each is shown as its call, also where no text writes that call.
#[test]
fn two_unnamed_induction_hypotheses_are_two_calls_in_one_message() {
    let src = format!(
        "{PRE}
data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree

abbrev sz : Tree → ℕ
sz leaf = zero
sz (node l r) = suc (sz l)

data Wide : Type 0 where
  tip : Wide
  fork : (ℕ → Wide) → (ℕ → Wide) → Wide

f : Wide → (m : ℕ) → Tg m
f tip m = tg
f (fork l r) m = let p : (ℕ → ℕ) → Tg m = λ k. f (l (k m)) m in let q : (ℕ → ℕ) → Tg m = λ k. f (r (k m)) m in let a : G m (p (λ z. z)) = ? in let b : G m (q (λ z. z)) = a in tg

plain : (t : Tree) → Tg (sz t)
plain leaf = tg
plain (node l r) = let a : G (sz l) (plain l) = ? in let b : G (sz r) (plain r) = a in tg
"
    );
    with(&src, |c| {
        let said = mismatch(c, "f");
        assert!(
            said.contains("expected type `G m (f (r m) m)`, but this has type `G m (f (l m) m)`"),
            "{said}"
        );
        let said = mismatch(c, "plain");
        assert!(
            said.contains(
                "expected type `G (sz r) (plain r)`, but this has type `G (sz l) (plain l)`"
            ),
            "{said}"
        );
    });
}

/// Two `_` patterns. Nobody can write their variables, but a blank is solved by one where a later field's type names it.
#[test]
fn two_unnamed_arguments_have_two_names_in_one_message() {
    let src = format!(
        "{PRE}{UNNAMED}
n2 : P zero → P (suc zero) → ℕ
n2 (mk _ p) (mk _ q) = let t : Tg zero = _ in let a : W zero t = p in let s : Tg (suc zero) = _ in let b : W (suc zero) s = q in let u : G zero t = ? in let v : G (suc zero) s = u in zero
"
    );
    with(&src, |c| {
        let said = mismatch(c, "n2");
        assert!(
            said.contains("expected type `G 1 x'`, but this has type `G 0 x`"),
            "{said}"
        );
    });
}

/// An item `hl`, which the header brings and only the found type shows, is kept from the variables: the field `hl`, which
/// the pattern leaves as `_`, gives way.
#[test]
fn a_name_that_one_side_alone_shows_moves_the_variables_in_both_sides() {
    let low = format!(
        "{}
pub G2 : (k n : ℕ) (y : Tg n) → Type 0
G2 k n y = ℕ

pub data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

pub data P (n : ℕ) : Type 0 where
  mk : (hl : Tg n) → W n hl → (hr : Tg n) → W n hr → P n

pub hl : ℕ
hl = zero
",
        PRE.replace("data ", "pub data ")
            .replace("\nG : ", "\npub G : ")
    );
    let app = "from lib.Low use ℕ, zero, suc, Tg, tg, G, G2, W, P, mk, hl

f : (m : ℕ) → P m → Tg m
f m (mk _ u _ v) = let p : Tg m = _ in let x : W m p = u in let q : Tg m = _ in let y : W m q = v in let a : G2 hl m p = ? in let b : G m q = a in tg
";
    let said = beside(&low, app, "f");
    assert!(
        said.contains("expected type `G m hr`, but this has type `G2 hl m hl'`"),
        "{said}"
    );
}

/// A binder of a printed term itself keeps off the names that the other side gives to variables of the context. Printed by itself,
/// the found type, which does not mention the second argument, called its own binder `x'`.
#[test]
fn a_binder_of_one_side_keeps_off_the_variables_that_the_other_side_names() {
    let src = format!(
        "{PRE}{UNNAMED}
n2 : P zero → P (suc zero) → ℕ
n2 (mk _ p) (mk _ q) = let t : Tg zero = _ in let a : W zero t = p in let s : Tg (suc zero) = _ in let b : W (suc zero) s = q in let u : (k : ℕ) × Tg k × G zero t = ? in let v : G (suc zero) s = u in zero
"
    );
    with(&src, |c| {
        let said = mismatch(c, "n2");
        assert!(
            said.contains("expected type `G 1 x'`, but this has type `(x'' : ℕ) × Tg x'' × G 0 x`"),
            "{said}"
        );
    });
}

/// The same at a refusal that is no type mismatch. `vin`'s last premise: the item `x` in one value, the `_` argument
/// in the other.
#[test]
fn an_item_and_an_unnamed_variable_of_one_spelling_are_told_apart_in_another_refusal_too() {
    let nat = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    let said = beside(
        &format!("{nat}\npub data Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\npub x : ℕ\nx = zero\n"),
        "from lib.Low use ℕ, zero, suc, Tg, tg, x

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Path B (f a) b
abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((y : C) → Path C y c)
abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

k : ((e : Eqv ℕ (Tg zero)) (j : 𝕀) → V j ℕ (Tg zero) e) → ℕ
k _ = zero

data W (y : Tg zero) : Type 0 where
  w : W y

data P : Type 0 where
  mk : (x : Tg zero) → W x → P

bad : P → ℕ
bad (mk _ p) = let t : Tg zero = _ in let a : W t = p in k (λ e j. vin j x t)
",
        "bad",
    );
    assert!(said.contains("`e.0 x`, but it is `x'`"), "{said}");
}

/// A binder that only got the name of an `open` line as a hint does not show it: the variable of `λ _. ?` against `(𝟙 : A) → …` is
/// printed `𝟙'`, because `𝟙` would be read as the opened name. A binder that the source writes `𝟙` hides the opened name, and
/// keeps it.
#[test]
fn a_binder_without_a_name_does_not_take_a_name_that_an_open_line_brought() {
    let src = format!(
        "{PRE}
Same : {{A : Type 0}} → A → A → Type 0
Same {{A = A}} a b = A

record Mag (A : Type 0) : Type 0 where
  mul : A → A → A
  one : A

abbrev Fam : {{A : Type 0}} → Mag A → Type 0
Fam {{A = A}} M = (𝟙 : A) → Same 𝟙 M.one

mod _ (M : Mag ℕ) where
  open M use one as 𝟙
  unnamed : Fam M
  unnamed = λ _. ?
  written : Fam M
  written = λ 𝟙. ?
  other : Fam M
  other = λ w. ?
  both : Fam M × Fam M
  both = (λ _. ? , λ 𝟙. ?)

mod _ (M : Mag ℕ) where
  no-open-line : Fam M
  no-open-line = λ _. ?
"
    );
    with(&src, |c| {
        let goals = |name: &str| -> Vec<String> {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
            // (whether `Same`'s implicit argument is shown is another rule's matter)
            let shown = |g: &crate::report::Goal| {
                g.goal
                    .as_ref()
                    .expect("a goal")
                    .glued
                    .replace("{A = ℕ} ", "")
            };
            d.goals.iter().map(shown).collect()
        };
        let goal = |name: &str| goals(name).remove(0);
        assert_eq!(
            ["unnamed", "written", "other", "no-open-line"].map(goal),
            ["Same 𝟙' 𝟙", "Same 𝟙 M.one", "Same w 𝟙", "Same 𝟙 M.one"]
        );
        // (a text that binds the spelling somewhere writes the field by the name nowhere; the name is kept from its `_` all the same)
        assert_eq!(goals("both"), ["Same 𝟙' M.one", "Same 𝟙 M.one"]);
    });
}

/// A sentence of a refusal, and a pattern that a refusal proposes, write an item the way a term printed at that place would: in the best way that
/// nothing hides there, and whole only where each is hidden. It is a
/// `where` function that hides a way at one place: a variable of the declaration's own text removes the way for the whole declaration. The clause
/// that is proposed is pasted in, and read.
#[test]
fn a_sentence_and_a_proposed_pattern_take_the_next_way_that_is_free() {
    // (the first refusal of `t`, if it has one)
    let checked = |app: &str| -> Option<String> {
        let files = [
            (
                "lib.Low",
                "pub record R : Type 1 where\n  pub f : Type 0\n\npub data Two : Type 0 where\n  ff tt : Two\n",
            ),
            ("lib.Zed", "pub from lib.Low use R, Two, ff, tt\n"),
        ];
        let app = app.to_string();
        antt_terms::with_large_stack(move |stack| {
            let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
            let mut modules = MemoryModules(files.into_iter().collect());
            let c = check_with(&app, "lib.App", &mut modules, CheckOptions::on(stack));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            d.errors.first().map(|e| e.words().into_owned())
        })
    };
    let block = |wheres: &str| -> String {
        let bound: String = (wheres.split_whitespace())
            .map(|name| format!("\n    {name} : Type 1\n    {name} = Type 0"))
            .collect();
        match bound.is_empty() {
            true => bound,
            false => format!("\n  where{bound}"),
        }
    };
    // the record's name in a sentence
    for (wheres, said) in [
        ("", "record `R` has no field"),
        ("R", "record `Z.R` has no field"),
        ("R Z", "record `lib.Low.R` has no field"),
    ] {
        let words = checked(&format!(
            "from lib.Low use R\nuse lib.Zed as Z\n\nabbrev t : (r : lib.Low.R) → Type 0\nt r = r.nope{}\n",
            block(wheres)
        ))
        .expect("a refusal");
        assert!(words.contains(said), "{wheres}: {words}");
    }
    // the constructor in the clause that is proposed for a case which is missing
    for (wheres, proposed, not) in [("", "L.tt", "Zed.tt"), ("L", "Zed.tt", "L.tt")] {
        let text = |more: &str| {
            format!(
                "use lib.Low as L\nuse lib.Zed as Zed\n\nabbrev t : lib.Low.Two → Type 1\nt lib.Low.ff = Type 0{more}{}\n",
                block(wheres)
            )
        };
        let words = checked(&text("")).expect("a refusal");
        assert!(
            super::told_to_write_whole(&words) == [format!("t {proposed} = …")]
                && !words.contains(not),
            "{wheres}: {words}"
        );
        assert_eq!(
            checked(&text(&format!("\nt {proposed} = Type 0"))),
            None,
            "{wheres}"
        );
    }
}

/// A binder whose name antt picks is not spelled like a part of the name of an operator that is in scope where the text is shown: no binder can be
/// written so. Each print is pasted back and read. An operator that is declared below is not in
/// scope yet, one behind a qualifier is never written in operator form, and `count_0` is no operator's name.
#[test]
fn a_printed_binder_is_not_spelled_like_a_part_of_an_operators_name() {
    const IS: &str = "
data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

record Ops : Type 0 where
  ◌x◌ : ℕ → ℕ → ℕ
";
    const OPERATOR: &str = "
infixl 6 ◌x◌
abbrev pub ◌x◌ : ℕ → ℕ → ℕ
n x m = n
";
    const ELIM: &str = "Is (elim n as (λ m. ℕ) [ zero ↦ zero | suc _ ↦ zero ])";
    // (the goal of `t`, if it has one, the lines of its context, and `t`'s refusals)
    let checked = |low: String, app: String| {
        antt_terms::with_large_stack(move |stack| {
            let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
            let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let errors: Vec<String> = d.errors.iter().map(|e| e.words().into_owned()).collect();
            let goal = d.goals.first();
            let context: Vec<String> = (goal.iter().flat_map(|g| &g.context))
                .map(|line| line.name.clone())
                .collect();
            let shown = goal.and_then(|g| g.goal.as_ref()).map(|g| g.glued.clone());
            (shown, context, errors)
        })
    };
    // (the binders named `x` stand above the operator, where `x` is no part yet)
    let low = format!(
        "{}\nabbrev pub count_0 : ℕ\ncount_0 = zero\n\nabbrev pub F : Type 0\nF = (x : ℕ) → ℕ\n\n\
         pub data T : Type 0 where\n  mk : (x : ℕ) → T\n{OPERATOR}",
        PRE.replace("data ℕ", "pub data ℕ")
    );
    let (plain, primed) = ("suc x ↦ 0", "suc x' ↦ 0");
    let names = "from lib.Low use ℕ, zero, suc";
    let simple = format!("t : (n : ℕ) → {ELIM}\nt n = ");
    for (what, header, above, clause, after, case) in [
        ("no operator", names, "", &*simple, "", plain),
        ("declared above", names, OPERATOR, &simple, "", primed),
        ("declared below", names, "", &simple, OPERATOR, plain),
        (
            "brought",
            "from lib.Low use ℕ, zero, suc, ◌x◌",
            "",
            &simple,
            "",
            primed,
        ),
        (
            "behind a qualifier",
            "from lib.Low use ℕ, zero, suc\nuse lib.Low as Q",
            "",
            &simple,
            "",
            plain,
        ),
        (
            "a where function",
            names,
            "",
            &simple,
            "  where\n    infixl 6 ◌x◌\n    ◌x◌ : ℕ → ℕ → ℕ\n    a x b = a\n",
            primed,
        ),
        (
            "a variable",
            names,
            "",
            &format!("t : (ℕ → ℕ → ℕ) → (n : ℕ) → {ELIM}\nt ◌x◌ n = "),
            "",
            primed,
        ),
        (
            "an open line",
            names,
            "abbrev ops : Ops\nops = record { ◌x◌ = λ a b. a }\n\nopen ops use ◌x◌\n",
            &simple,
            "",
            primed,
        ),
    ] {
        let text = |body: &str| format!("{header}\n{IS}{above}\n{clause}{body}\n{after}");
        let (shown, _, errors) = checked(low.clone(), text("?"));
        let shown = shown.unwrap_or_else(|| panic!("{what}: a goal: {errors:?}"));
        assert!(shown.contains(case), "{what}: {shown}");
        let (_, _, errors) = checked(
            low.clone(),
            text(&format!("let pasted : {shown} = ? in pasted")),
        );
        assert!(errors.is_empty(), "{what}: {shown}: {errors:?}");
    }
    // `count_0` is no operator's name, so `count` is no part: a binder of another module's keeps its name
    let text = format!(
        "from lib.Low use ℕ, zero, suc, count_0\n{IS}\ndata Of (A : Type 0) : Type 0 where\n  of : Of A\n\n\
         t : Of ((count : ℕ) → Is count)\nt = ?\n"
    );
    let (shown, _, errors) = checked(low.clone(), text);
    assert_eq!(
        shown.as_deref(),
        Some("Of ((count : ℕ) → Is count)"),
        "{errors:?}"
    );
    // a variable of the context whose name is only a hint, from another module's binder
    for (header, name) in [
        ("from lib.Low use ℕ, zero, suc, F", "x"),
        ("from lib.Low use ℕ, zero, suc, F, ◌x◌", "x'"),
    ] {
        let (_, context, errors) = checked(low.clone(), format!("{header}\n\nt : F\nt _ = ?\n"));
        assert_eq!(context, [name], "{header}: {errors:?}");
    }
    // the variable in a case that a refusal proposes, named after the constructor's field, or left unnamed
    for (header, proposed) in [
        ("from lib.Low use ℕ, zero, suc, T, mk", "mk x"),
        ("from lib.Low use ℕ, zero, suc, T, mk, ◌x◌", "mk _"),
    ] {
        let text = format!("{header}\n\nt : T → ℕ\nt u = elim u as (λ _. ℕ) [ ]\n");
        let (_, _, errors) = checked(low.clone(), text);
        assert!(
            errors.iter().any(|e| e.contains(&format!("{proposed} ↦"))),
            "{header}: {errors:?}"
        );
    }
}

/// An operator comes into scope, and a saved text follows: the group's own text is the same, and its record is held to the question whether `x` is a
/// part of an operator's name. Over the cache as from scratch: for an operator that a `use` line comes to bring, and for
/// one that comes to be declared above.
#[test]
fn an_operator_that_comes_into_scope_moves_a_saved_binder() {
    let dir = std::env::temp_dir().join(format!("antt-an-operator-comes-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write("antt-project.json", r#"{"name":"lib"}"#);
    write("src/Lib.antt", "pub mod Low\npub mod App\n");
    const OPERATOR: &str = "infixl 6 ◌x◌\nabbrev pub ◌x◌ : ℕ → ℕ → ℕ\nn x m = n\n";
    write(
        "src/Low.antt",
        &format!("pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{OPERATOR}"),
    );
    let app = |names: &str, above: &str| {
        let text = format!(
            "from lib.Low use {names}\n\ndata Is : ℕ → Type 0 where\n  is : (n : ℕ) → Is n\n\n{above}\n\
             t : (n : ℕ) → Is (elim n as (λ m. ℕ) [ zero ↦ zero | suc _ ↦ zero ])\nt n = ?\n"
        );
        write("src/App.antt", &text);
    };
    let case = |cache: bool| {
        let (path, cache_dir) = (dir.join("src/App.antt"), dir.join("cache"));
        antt_terms::with_large_stack(move |stack| {
            let src = std::fs::read_to_string(&path).unwrap();
            let cache = cache.then_some(crate::session::Cache {
                dir: cache_dir,
                threads: 0,
            });
            // (with holes allowed `t` is admitted by its signature, so that its group has a record, which holds the goal's text)
            let opts = CheckOptions {
                cache,
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let c = crate::session::check_path(&path, &src, opts);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let goal = &t.goals[0].goal.as_ref().expect("a goal").glued;
            let from = goal.find("suc ").expect("the case");
            goal[from..]
                .split(" ↦")
                .next()
                .expect("a pattern")
                .to_string()
        })
    };
    for (names, above, pattern) in [
        ("ℕ, zero, suc", "", "suc x"),
        ("ℕ, zero, suc, ◌x◌", "", "suc x'"),
        ("ℕ, zero, suc", "", "suc x"),
        ("ℕ, zero, suc", OPERATOR, "suc x'"),
        ("ℕ, zero, suc", "", "suc x"),
    ] {
        app(names, above);
        assert_eq!(case(false), pattern, "{names}, {above:?}, from scratch");
        for _ in 0..2 {
            assert_eq!(case(true), pattern, "{names}, {above:?}, over the cache");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// An item cannot be renamed. Where its one bare word is a part of the name of an operator in scope, `x` under a later `_x_`, the word would be
/// read as the part: antt writes `(x)`, which is always the name, and the print reads back.
#[test]
fn a_printed_item_that_is_spelled_like_a_part_of_an_operators_name_stands_in_parentheses() {
    let text = |operator: &str, ty: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\nx : N\nx = z\n\ndata P : N → Type 0 where\n  mk : (n : N) → P n\n\n\
             {operator}u : {ty}\nu = mk (x)\n\nt : {ty}\nt = ?h\n"
        )
    };
    let shown = |operator: &str, ty: &str| {
        with(&text(operator, ty), |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let stack = antt_terms::StackBudget::UNLIMITED;
            (
                t.goals[0].goal_text(),
                c.type_of("u", stack).expect("admitted"),
            )
        })
    };
    let operator = "infixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\n";
    let (goal, ty) = shown(operator, "P (x)");
    assert_eq!((&*goal, &*ty), ("P (x)", "P (x)"));
    // (pasted in the type's place, it gives itself)
    assert_eq!(shown(operator, &goal).0, goal);
    // (with no such operator the word stands bare)
    let (goal, ty) = shown("", "P (x)");
    assert_eq!((&*goal, &*ty), ("P x", "P x"));
    // (a variable in view that is an operator counts too)
    let under = "f : (◌x◌ : N → N → N) → P (x)\nf ◌x◌ = ?g\n\n";
    let goal = with(&text(under, "P (x)"), |c| {
        let f = c.decls.iter().find(|d| d.name == "f").expect("f");
        f.goals[0].goal_text()
    });
    assert_eq!(goal, "P (x)");
    // (a constructor at the head of an `elim`'s case: the print is a term that antt takes, and gives itself)
    let cases = |body: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\ndata D : Type 0 where\n  x : N → D\n\nabbrev f : D → N\nf (x n) = n\n\n\
             {operator}abbrev g : D → N\ng = {body}\n"
        )
    };
    let nf = |body: &str| {
        with(&cases(body), |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            c.normal_form("g").expect("admitted")
        })
    };
    let printed = nf("f");
    assert!(printed.contains("(x) n ↦"), "{printed}");
    assert_eq!(nf(&printed), printed);
}

/// So does a variable. It was bound before the operator came into view, so it keeps its name, and under the operator that name is read as the part: `λ x _x_. (x)`.
/// The operator is a later binder of the printed term, a later variable of the context, an item of the block whose parameter the variable is, a `where` function, or a later
/// field of the variable's own record. Each goal is pasted as the type of a `let` at its hole, and shows itself again.
#[test]
fn a_printed_variable_that_is_spelled_like_a_part_of_a_later_operators_name_stands_in_parentheses()
{
    const PRE: &str = "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n  mk : (n : N) → P n\n\n\
                       G : (n : N) → P n → Type 0\nG n p = N\n\n";
    let checked = |text: &str, ask: fn(&Checked) -> String| {
        with(&format!("{PRE}{text}"), move |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            ask(c)
        })
    };
    let nf = |body: &str| {
        let text = format!("abbrev u : (x : N) → (◌x◌ : N → N → N) → N\nu = {body}\n");
        checked(&text, |c| c.normal_form("u").expect("admitted"))
    };
    assert_eq!(nf("λ x ◌x◌. (x)"), "λ x ◌x◌. (x)");
    assert_eq!(nf("λ x ◌y◌. x"), "λ x ◌y◌. x");
    // the text, with `#` for the body that has the hole
    for text in [
        "t : (x : N) → (◌x◌ : N → N → N) → P (x)\nt x ◌x◌ = #\n",
        "mod _ (x : N) where\n  infixl 6 ◌x◌\n  ◌x◌ : N → N → N\n  a x b = a\n\n  t : P (x)\n  t = #\n",
        "t : (x : N) → P x\nt x = #\n  where\n    infixl 6 ◌x◌\n    ◌x◌ : N → N → N\n    a x b = a\n",
    ] {
        let goal = |body: &str| {
            checked(&text.replace('#', body), |c| {
                let t = c.decls.iter().find(|d| d.name == "t").expect("t");
                t.goals[0].goal_text()
            })
        };
        assert_eq!(goal("?h"), "P (x)", "{text}");
        assert_eq!(goal("let it : P (x) = ?h in it"), "P (x)", "{text}");
    }
    // (In a formula antt reads a name and no term: there a dimension stands bare, and `(x) = 1` is refused.)
    let in_a_face = |body: &str| {
        format!(
            "mod _ (x y : 𝕀) where\n  infixl 6 ◌x◌\n  ◌x◌ : N → N → N\n  a x b = a\n\n  \
             t : (B : Type 0) (b : B) (Z : B → Type 0) → Z (hcom 0 1 b [ x = 1 ∧ y = 0 ↦ j. b ])\n  t B b Z = {body}\n"
        )
    };
    let goal = |body: &str| {
        checked(&in_a_face(body), |c| {
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            t.goals[0].goal_text()
        })
    };
    let shown = goal("?h");
    assert!(shown.contains("[ x = 1 ∧ y = 0 ↦ j. b ]"), "{shown}");
    assert_eq!(goal(&format!("let it : {shown} = ?h in it")), shown);
    // (so does a cofibration variable that is a face by itself)
    let a_variable = |body: &str| {
        format!(
            "mod _ (φ : 𝔽) where\n  infixl 6 ◌φ◌\n  ◌φ◌ : N → N → N\n  a φ b = a\n\n  \
             t : (B : Type 0) (b : B) (Z : B → Type 0) → Z (hcom 0 1 b [ φ ↦ j. b ])\n  t B b Z = {body}\n"
        )
    };
    let goal = |body: &str| {
        checked(&a_variable(body), |c| {
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            t.goals[0].goal_text()
        })
    };
    let shown = goal("?h");
    assert!(shown.contains("[ φ ↦ j. b ]"), "{shown}");
    assert_eq!(goal(&format!("let it : {shown} = ?h in it")), shown);
    let in_a_record =
        "record Q (x : N) : Type 0 where\n  infixl 6 ◌x◌\n  ◌x◌ : N → N → N\n  k : G (x) ?h\n";
    let goal = checked(in_a_record, |c| {
        let q = c.decls.iter().find(|d| d.name == "Q").expect("Q");
        q.goals[0].goal_text()
    });
    assert_eq!(goal, "P (x)");
}

/// A label of a record type cannot be renamed either: it is part of the type. So it may be spelled like a part of the name of an operator in scope, where any other binder is refused
/// (spec §2.4). Below `_x_` a goal shows `record {x : N}`, and that text is read there as the same type. A later field's type writes the label `(x)`.
#[test]
fn a_record_types_label_may_be_spelled_like_a_part_of_an_operators_name() {
    let text = |ty: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n  mk : (n : N) → P n\n\nabbrev T : Type 0\nT = record {{ x : N }}\n\n\
             abbrev D : Type 0\nD = record {{ x : N ; y : P x }}\n\ninfixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\n\
             t : {ty}\nt = ?h\n\nsame : T → record {{ x : N }}\nsame r = r\n\nsame-too : D → record {{ x : N ; y : P (x) }}\nsame-too r = r\n\n\
             made : record {{ x : N ; y : P (x) }}\nmade = record {{ x = z ; y = mk z }}\n"
        )
    };
    let shown = |ty: &str| {
        with(&text(ty), |c| {
            let said: Vec<String> = (c.stopped.iter())
                .chain(c.decls.iter().flat_map(|d| &d.errors))
                .map(|e| e.message.finding().to_string())
                .collect();
            assert_eq!(said, [""; 0]);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let goal = t.goals[0].goal.as_ref().expect("a type");
            (goal.normal.clone()).unwrap_or_else(|| t.goals[0].goal_text())
        })
    };
    assert_eq!(shown("T"), "record {x : N}");
    assert_eq!(shown("record {x : N}"), "record {x : N}");
    // (a later field's type shows the label in parentheses, as any variable under the operator, and that text is read as the same type)
    assert_eq!(shown("D"), "record {x : N; y : P (x)}");
    assert_eq!(
        shown("record {x : N; y : P (x)}"),
        "record {x : N; y : P (x)}"
    );
    // (any other binder so spelled is refused as before)
    let refused = with(
        "data N : Type 0 where\n  z : N\n\ninfixl 6 ◌x◌\n◌x◌ : N → N → N\na x b = a\n\nf : N → N\nf = λ x. z\n",
        |c| {
            format!(
                "{:?}",
                c.decls
                    .iter()
