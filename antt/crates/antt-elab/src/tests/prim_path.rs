
















                "abbrev ",
                "mod _ where\n  abbrev Path {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ\n  Path A a b = {BODY}\n\n"
                "mod _ {{ℓ}} (A : Type ℓ) where\n  abbrev Path : A → A → Type ℓ\n  Path a b = {BODY}\n\n"
                "mod _ {{ℓ}} (A : Type ℓ) where\n  abbrev Path : A → A → Type ℓ\n  Path a b = {BODY}\n\n"
                "mod _ {{ℓ}} where\n  abbrev Path : (A : Type ℓ) → A → A → Type ℓ\n  Path A a b = {BODY}\n\n"
                "mod _ {{ℓ}} where\n  mod _ (A : Type ℓ) where\n    abbrev Path : A → A → Type ℓ\n    Path a b = {BODY}\n\n"
                "Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n"
                "{above}{pad}{name}: {:?}",
                "{own}there : {binders}{goal} → ({printed})\nthere {arguments}x = x\n\nback : {binders}({printed}) → {goal}\nback {arguments}x = x\n"
                abbrev T : Type 0\nT = Eq z z\n\nk : ((i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]) → N\nk p = z\n";
                d.errors
                d.status,
                k : ((i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]) → N\nk p = z\n";
                k : ((i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]) → N\nk p = z\n";
                Status::Admitted,
            "  ",
            "  ",
            "  ",
            "  ",
            "  ",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a : N) → ",
            "(a b : N) (p q : Eq a b) → ",
            "(e : a ≡ b) → Is a two",
            "(e : a ≡ b) → Is two a",
            "(e : a ≡ b) → Is two two",
            "(let h : {} = ? in h)",
            "(p q : Is a b) → Eq2 a b p q",
            "(Path : N) → Prim.Path N Path Path",
            "(Path a : N) → ",
            "(Path a : N) → ",
            "(Path a : N) → ",
            "(r : R) → Is a b",
            "(x : N) → Eq a b",
            "(◌Path◌ : N → N → N) (a : N) → ",
            "(◌≡◌ : N → N → N) → Is a b",
            "a ",
            "a ",
            "a ",
            "a ",
            "a ",
            "a ",
            "a ",
            "a ",
            "a ",
            "a ",
            "a b p q ",
            "abbrev All : Type 0\nAll = (Path : N) → Eq Path Path\n\n",
            "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "abbrev Path : (A : Type 1) → A → A → Type 1\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "abbrev Path : N → N → N → Type 0\nPath A a b = N\n\n",
            "abbrev Path : {A : Type 0} → A → A → Type 0\nPath {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "abbrev Path {ℓ m} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "All",
            "e = #",
            "e = #",
            "e = #",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a a",
            "Eq a b  (unfolded: Path N a b)",
            "Eq2 a b p q  (unfolded: p ≡ q)",
            "Eq2 a b p q",
            "from lib.M use F as Path\n\n",
            "from lib.M use F as Path\n\n",
            "from lib.M use F as Prim\n\n",
            "from lib.M use Path\n\n",
            "from lib.M use Path\n\n",
            "infixl 6 ◌Path◌\n◌Path◌ : N → N → N\na Path b = a\n\n",
            "Is a b  (unfolded: Path N a b)",
            "Is a b  (unfolded: Path N a b)",
            "Is a two  (unfolded: a ≡ 2)",
            "Is two a  (unfolded: 2 ≡ a)",
            "Is two two  (unfolded: Path N 2 2)",
            "p q = #",
            "package.Prim.Path N a a",
            "package.Prim.Path N a a",
            "Path (Path N a b) p q",
            "Path a ",
            "Path a ",
            "Path a ",
            "Path N a a",
            "Path N a a",
            "Path N a a",
            "Path N a a",
            "Path N a a",
            "Prim : N\nPrim = Type 0\n\n",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "Prim.Path N a a",
            "r = #\n  where\n    open r use ◌≡◌",
            "record R : Type 0 where\n  Path : N\n\nabbrev t : R\nt = record { Path = z }\n\nopen t use Path\n\n",
            "there : {binders}{goal} → ({printed})\nthere {arguments}x = x\n\nback : {binders}({printed}) → {goal}\nback {arguments}x = x\n"
            "x = #",
            "{above}{pad}there : (a : N) → Eq a a → ({printed})\n{pad}there a x = x\n\n{pad}back : (a : N) → ({printed}) → Eq a a\n{pad}back a x = x\n"
            "◌Path◌ a ",
            "◌≡◌ = #",
            &format!(
            &format!("{own}g : {binders}{goal}\ng {arguments}= ?\n"),
            (shown.normal.clone()).unwrap_or_else(|| g.goals[0].goal_text())
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            ..CheckOptions::on(stack)
            allow_holes: true,
            assert_eq!(
            assert_eq!(d.status, Status::Admitted, "{goal}, {name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Admitted, "{goal}, {name}: {:?}", d.errors);
            assert_eq!(g.status, Status::HasHoles, "{header}{body}: {:?}", g.errors);
            bound_elsewhere,
            bound_elsewhere,
            concat!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!("abbrev {LIKE_THE_PRELUDES}mod _ (B : Type 0) where\n"),
            format!("pub data F : Type 0 where\n  ff : F\n\nabbrev pub {LIKE_THE_PRELUDES}");
            format!("{EQ}g : (f : N → N) (a b : N) → {signature}\ng f a b {clause}\n")
            header,
            header,
            last.unwrap_or(shown)
            let asked = check_under(header, &format!("g : (a : N) → {ty}\ng a = {body}\n"));
            let clause = clause.replace('#', hole);
            let d = decl(&read, name);
            let d = decl(&read, name);
            let d = decl(&read, name);
            let g = decl(&asked, "g");
            let shown = g.goals[0].goal.as_ref().expect("a type");
        "{EQ}g : (a : N) → a ≡ s a → Is two a\ng a e = e\n"
        "{EQ}g : (f : N → N) (a b : N) (e : f a ≡ a) (p : f a ≡ b) → p ≡ p\ng f a b e p = rw e ?\n"
        "{EQ}g : (h : N → N → N) (a b : N) (e : a ≡ b) → {long} ≡ a\ng h a b e = rw e a\n"
        "{said:.300}"
        "{said}"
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
        (
        ("", "", "IsProp N", "(x : N) → (y : N) → Path N x y"),
        ("(a : N) → ", "a ", "Eq a a", "Path N a a"),
        ("(e : a ≡ b) → a ≡ b", "e = #", "a ≡ b"),
        ("(e : a ≡ b) → f a ≡ b", "e = rw e #", "f b ≡ b"),
        ("from lib.M use F as Path\n\n", "?", "Prim.Path N a a"),
        ("from lib.M use Path\n\n", "?", "Path N a a"),
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
        )));
        ));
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
        );
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
        // (no body of the operator was read)
        // (so too below a definition of that name that is declared and refused: to the reader the name is bound all the same)
        // (The same body at a fixed level takes no type of another level: one at `Type 1` refuses `N`. So does one at the very level of
        // (the same body, but its first argument is implicit, so `Path N a a` is not how it is called)
        // (the word is a part of the name of an operator in scope, an item's or a variable's: bare, it is read as the part)
        // (where a line brings an item under the word `Prim` too, the whole name stands behind `package.`)
        // (with a second level parameter, which no argument tells, `Path N a a` is refused)
        // the type that is shown: the print does not turn on which level that is.)
        abbrev Is : N → N → Type 0\nIs a b = a ≡ b\n\nabbrev two : N\ntwo = s (s z)\n\nrecord R : Type 1 where\n  ◌≡◌ : N → N → Type 0\n\n";
        ask(check_with(&src, "lib.App", &mut modules, options), stack)
        assert!(decl(&pasted, "g").errors.is_empty(), "{shown}");
        assert_eq!(decl(&c, "g").goals[0].goal_text(), shown);
        assert_eq!(g.status, Status::HasHoles, "{above}: {:?}", g.errors);
        assert_eq!(g.status, Status::HasHoles, "{goal}: {:?}", g.errors);
        assert_eq!(g.status, Status::HasHoles, "{goal}: {:?}", g.errors);
        assert_eq!(printed, expected, "{above}{pad}");
        assert_eq!(printed, expected, "{goal}");
        assert_eq!(printed, expected, "{goal}");
        assert_eq!(unfolded("Eq a a"), expected, "{header}{body}");
        assert_eq!(unfolded(expected), expected, "{header}{body}");
        for name in ["there", "back"] {
        for name in ["there", "back"] {
        for name in ["there", "back"] {
        let asked = check(&format!("g : {binders}{goal}\ng {arguments}= ?\n"));
        let asked = check(&format!("{above}{pad}g : (a : N) → Eq a a\n{pad}g a = ?\n"));
        let asked = check_under(
        let beside =
        let c = check(&text("?"));
        let g = decl(&asked, "g");
        let g = decl(&asked, "g");
        let g = decl(&asked, "g");
        let last = last.strip_suffix(')').filter(|_| last != shown);
        let last = shown.rsplit("(unfolded: ").next().expect("a form");
        let mut modules = MemoryModules([("lib.M".to_string(), beside)].into_iter().collect());
        let options = CheckOptions {
        let pasted = check(&text(&format!(
        let printed = shown.normal.as_deref().expect("an unfolded form");
        let printed = shown.normal.as_deref().expect("an unfolded form");
        let printed = shown.normal.as_deref().expect("an unfolded form");
        let read = check(&format!(
        let read = check(&format!(
        let read = check_under(
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let text = |hole: &str| {
        let unfolded = |ty: &str| {
        nf.as_deref(),
        said.contains("`Path N (h b (") && !said.contains("{_}"),
        said.contains("`Path N 2 a` (expected) and `Path N a (s a)` (found)"),
        Some("(◌Path◌ : N → N → N) → Prim.Path N (◌Path◌ z z) z")
        }
        }
        }
        };
        };
        };
    (c.decls.iter().find(|d| d.name == name))
    ));
    ));
    ));
    );
    );
    );
    // (a term that failed its check is shown in full)
    // (and behind `package.` where a line brings an item under the word `Prim`)
    // (and under a binder of the printed term itself that is such an operator, which only the copier sees)
    // (so is the part in which a print is cut)
    // (so too below an `open` line that brings a field of that name)
    // (so too under an operator of which the word is a part)
    // what stands above the goal; how far the goal is indented; the goal's unfolded form
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    ask: impl FnOnce(Checked, antt_terms::StackBudget) -> R + Send + 'static,
    assert!(
    assert!(
    assert!(said.contains("`Path N ") && !said.contains("{_}"), "{said}");
    assert_eq!(
    assert_eq!(nf.as_deref(), Some("package.Prim.Path N z z"));
    assert_eq!(nf.as_deref(), Some("Prim.Path N z z"));
    assert_eq!(nf.as_deref(), Some("Prim.Path N z z"));
    assert_eq!(nf.as_deref(), Some("Prim.Path N z z"));
    assert_eq!(ty.as_deref(), Some("package.Prim.Path N z z → N"));
    assert_eq!(ty.as_deref(), Some("Prim.Path N z z → N"));
    assert_eq!(ty.as_deref(), Some("Prim.Path N z z → N"));
    assert_eq!(ty.as_deref(), Some("Prim.Path N z z → N"));
    check_and_then(header, text, |c, _| c)
    check_under("", text)
    const BODY: &str = "(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]";
    const EQ: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
    for (above, pad, expected) in [
    for (binders, arguments, goal, expected) in [
    for (header, body, expected) in [
    for (header, own, binders, arguments, goal, expected) in [
    for (signature, clause, shown) in [
    header: &str,
    let (nf, ty) = check_and_then("", text, |c, stack| {
    let (nf, ty) = check_and_then("", text, |c, stack| {
    let (nf, ty) = check_and_then("", text, |c, stack| {
    let (nf, ty) = check_and_then("from lib.M use F as Prim\n\n", text, |c, stack| {
    let bound_elsewhere = "let u : N = (let Path : N = a in Path) in ?";
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let long = format!("{}b{}", "h a (".repeat(900), ")".repeat(900));
    let nf = check_and_then("", text, |c, _| c.normal_form("U").ok());
    let said = decl(&c, "g").errors[0].words();
    let said = decl(&c, "g").errors[0].words();
    let said = decl(&c, "g").errors[0].words();
    let src = format!("{header}{PRE}{text}");
    let text = "abbrev Path : N → N → N → Type 0\nPath A a b = N\n\nabbrev T : Type 0\nT = Eq z z\n\n\
    let text = "abbrev U : Type 0\nU = (◌Path◌ : N → N → N) → Eq (◌Path◌ z z) z\n";
    let text = "infixl 6 ◌Path◌\n◌Path◌ : N → N → N\na Path b = a\n\nabbrev T : Type 0\nT = Eq z z\n\n\
    let text = "record R : Type 0 where\n  Path : N\n\nabbrev r : R\nr = record { Path = z }\n\nopen r use Path\n\n\
    text: &str,
    }
    }
    }
    }
    }
    })
    });
    });
    });
    });
  s : N → N
  z : N
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> R {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Path` is a name of the prelude: a file that brings in no library reads the path types that antt prints.
/// [`check_under`], and then `ask` on the thread of the check, whose stack the answers are printed on.
/// [`check`] with `header` before `PRE`, beside a module `lib.M` that has a data type `F` and a `Path` like a library's.
/// `antt nf` and `antt type`, which print when the check is over, write the prelude's `Path` whole too, in a file that has a `Path` of its own.
/// `PRE` and then `text`, with holes allowed.
/// A `Path` that unfolds to what the prelude's unfolds to, at whatever level, as each of our libraries' does.
/// a binder of the printed text itself, and in a file that declares a `Path`, brings one by a `use` line, or opens a field of that name.
/// a declaration a library's own `Path` counts as something else too: the print is longer than it need be. Each print is written back as the
/// A file's own operator for paths: what `rw` has opened is written with it, and an unfolded form that opened nothing else is not said. `Path` stays where the
/// back, as above.
/// ends do not tell the type, where the name means something else, over a line that varies, and in the normal forms of a refusal's sides. Each goal is pasted back.
/// goal there that showed `Path N a a`, which is refused when pasted: the header's `Path` is a data type. In such
/// No `use` line, and no `Path` of the file's own.
/// So too where the declaration itself binds the word somewhere else: outside that binder the word means what the header brings. Guards against a
/// the block, where it takes `A`. Inside the block it stands at the block's `A` and takes no type: `Path N a a` is refused there. So too under a level parameter alone, and in
/// the outer of two blocks. A block with no parameter changes nothing, nor does a block around the goal alone. Each print is read back where it was shown.
/// The short word stays where the file's `Path`, its own or a library's, unfolds to the same type and is called alike. Each print is read
/// The text after "unfolded:" in a goal is cut out and written back as a type. An element of the goal's type has that type, and the other
/// The word is judged by what it means at the place of the print. `abbrev Path : A → A → Type ℓ` in `mod _ {ℓ} (A : Type ℓ)` is the prelude's `Path` below
/// type, and gives itself.
/// way round. Three shapes: a path, a path between paths, and the prelude's `IsProp`, whose unfolding holds a path type under binders.
/// Where the word `Path` means something else, antt writes the prelude's item by its whole name: under a variable of the context, under
abbrev Eq : N → N → Type 0
abbrev Eq2 : (a b : N) → Eq a b → Eq a b → Type 0
const LIKE_THE_PRELUDES: &str = "Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";
const PRE: &str = "\
data N : Type 0 where
Eq a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]
Eq2 a b p q = (i : 𝕀) → Eq a b [ i = 0 ↦ p | i = 1 ↦ q ]
fn a_type_of_paths_is_written_by_the_files_operator_where_that_reads_back() {
fn check(text: &str) -> Checked {
fn check_and_then<R: Send + 'static>(
fn check_under(header: &str, text: &str) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn inside_its_blocks_a_path_of_the_file_is_not_the_preludes() {
fn the_preludes_path_is_written_whole_where_the_declaration_binds_the_word_elsewhere() {
fn the_preludes_path_is_written_whole_where_the_word_means_something_else() {
fn the_unfolded_form_of_a_goal_reads_back_where_no_library_is_brought_in() {
fn what_the_session_prints_of_a_checked_file_writes_it_whole_too() {
use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, Status, check_with};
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
