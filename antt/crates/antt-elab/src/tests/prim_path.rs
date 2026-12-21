// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Path` is a name of the prelude: a file that brings in no library reads the path types that antt prints.

use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, Status, check_with};

/// No `use` line, and no `Path` of the file's own.
const PRE: &str = "\
data N : Type 0 where
  z : N
  s : N → N

abbrev Eq : N → N → Type 0
Eq a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Eq2 : (a b : N) → Eq a b → Eq a b → Type 0
Eq2 a b p q = (i : 𝕀) → Eq a b [ i = 0 ↦ p | i = 1 ↦ q ]

";

/// `PRE` and then `text`, with holes allowed.
fn check(text: &str) -> Checked {
    check_under("", text)
}

/// [`check`] with `header` before `PRE`, beside a module `lib.M` that has a data type `F` and a `Path` like a library's.
fn check_under(header: &str, text: &str) -> Checked {
    check_and_then(header, text, |c, _| c)
}

/// [`check_under`], and then `ask` on the thread of the check, whose stack the answers are printed on.
fn check_and_then<R: Send + 'static>(
    header: &str,
    text: &str,
    ask: impl FnOnce(Checked, antt_terms::StackBudget) -> R + Send + 'static,
) -> R {
    let src = format!("{header}{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let beside =
            format!("pub data F : Type 0 where\n  ff : F\n\nabbrev pub {LIKE_THE_PRELUDES}");
        let mut modules = MemoryModules([("lib.M".to_string(), beside)].into_iter().collect());
        ask(check_with(&src, "lib.App", &mut modules, options), stack)
    })
}

/// A `Path` that unfolds to what the prelude's unfolds to, at whatever level, as each of our libraries' does.
const LIKE_THE_PRELUDES: &str = "Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The text after "unfolded:" in a goal is cut out and written back as a type. An element of the goal's type has that type, and the other
/// way round. Three shapes: a path, a path between paths, and the prelude's `IsProp`, whose unfolding holds a path type under binders.
#[test]
fn the_unfolded_form_of_a_goal_reads_back_where_no_library_is_brought_in() {
    for (binders, arguments, goal, expected) in [
        ("(a : N) → ", "a ", "Eq a a", "Path N a a"),
        (
            "(a b : N) (p q : Eq a b) → ",
            "a b p q ",
            "Eq2 a b p q",
            "Path (Path N a b) p q",
        ),
        ("", "", "IsProp N", "(x : N) → (y : N) → Path N x y"),
    ] {
        let asked = check(&format!("g : {binders}{goal}\ng {arguments}= ?\n"));
        let g = decl(&asked, "g");
        assert_eq!(g.status, Status::HasHoles, "{goal}: {:?}", g.errors);
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let printed = shown.normal.as_deref().expect("an unfolded form");
        assert_eq!(printed, expected, "{goal}");
        let read = check(&format!(
            "there : {binders}{goal} → ({printed})\nthere {arguments}x = x\n\nback : {binders}({printed}) → {goal}\nback {arguments}x = x\n"
        ));
        for name in ["there", "back"] {
            let d = decl(&read, name);
            assert_eq!(d.status, Status::Admitted, "{goal}, {name}: {:?}", d.errors);
        }
    }
}

/// Where the word `Path` means something else, antt writes the prelude's item by its whole name: under a variable of the context, under
/// a binder of the printed text itself, and in a file that declares a `Path`, brings one by a `use` line, or opens a field of that name.
/// The short word stays where the file's `Path`, its own or a library's, unfolds to the same type and is called alike. Each print is read
/// back, as above.
#[test]
fn the_preludes_path_is_written_whole_where_the_word_means_something_else() {
    for (header, own, binders, arguments, goal, expected) in [
        (
            "",
            "",
            "(Path a : N) → ",
            "Path a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "abbrev All : Type 0\nAll = (Path : N) → Eq Path Path\n\n",
            "",
            "",
            "All",
            "(Path : N) → Prim.Path N Path Path",
        ),
        (
            "",
            "abbrev Path : N → N → N → Type 0\nPath A a b = N\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "from lib.M use F as Path\n\n",
            "",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        // (where a line brings an item under the word `Prim` too, the whole name stands behind `package.`)
        (
            "from lib.M use F as Prim\n\n",
            "",
            "(Path a : N) → ",
            "Path a ",
            "Eq a a",
            "package.Prim.Path N a a",
        ),
        // (so too below a definition of that name that is declared and refused: to the reader the name is bound all the same)
        (
            "",
            "Prim : N\nPrim = Type 0\n\n",
            "(Path a : N) → ",
            "Path a ",
            "Eq a a",
            "package.Prim.Path N a a",
        ),
        // (the word is a part of the name of an operator in scope, an item's or a variable's: bare, it is read as the part)
        (
            "",
            "infixl 6 ◌Path◌\n◌Path◌ : N → N → N\na Path b = a\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "",
            "(◌Path◌ : N → N → N) (a : N) → ",
            "◌Path◌ a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "record R : Type 0 where\n  Path : N\n\nabbrev t : R\nt = record { Path = z }\n\nopen t use Path\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            concat!(
                "abbrev ",
                "Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n"
            ),
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Path N a a",
        ),
        // (with a second level parameter, which no argument tells, `Path N a a` is refused)
        (
            "",
            "abbrev Path {ℓ m} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        // (The same body at a fixed level takes no type of another level: one at `Type 1` refuses `N`. So does one at the very level of
        // the type that is shown: the print does not turn on which level that is.)
        (
            "",
            "abbrev Path : (A : Type 1) → A → A → Type 1\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "from lib.M use Path\n\n",
            "",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Path N a a",
        ),
        // (the same body, but its first argument is implicit, so `Path N a a` is not how it is called)
        (
            "",
            "abbrev Path : {A : Type 0} → A → A → Type 0\nPath {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
    ] {
        let asked = check_under(
            header,
            &format!("{own}g : {binders}{goal}\ng {arguments}= ?\n"),
        );
        let g = decl(&asked, "g");
        assert_eq!(g.status, Status::HasHoles, "{goal}: {:?}", g.errors);
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let printed = shown.normal.as_deref().expect("an unfolded form");
        assert_eq!(printed, expected, "{goal}");
        let read = check_under(
            header,
            &format!(
                "{own}there : {binders}{goal} → ({printed})\nthere {arguments}x = x\n\nback : {binders}({printed}) → {goal}\nback {arguments}x = x\n"
