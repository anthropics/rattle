









































































                    same : Values → passing.Values\nsame it = it";
                "plain" => (natural(), Term::Number(0)),
                _ => (own("Values"), Term::Record(Fields::default())),
                add_text(&mut project, "Written", "");
                false => Term::Number(0),
                module.define(&ty, Term::Universe(0), body, false, COUNT + index);
                true => Term::Universe(0),
            (&|| own("missing"), "`Own` doesn't export `missing`"),
            (&|| Term::snippet("?", 0, wrong, ""), "this hole needs"),
            (&|| Term::Universe(0), "Type"),
            .any(|it| it == name.as_bytes())
            .windows(name.len())
            add_text(&mut below, library, text);
            antt_facade::check(project, cache.to_str().unwrap(), 4).is_accepted()
            assert!(!error.message().contains("piece"), "{error:?}");
            assert!(error.message().contains("doesn't export"), "{error:?}");
            assert!(error.message().contains(expected), "{error:?}");
            assert_eq!(error.location_id(), edited, "{error:?}");
            assert_eq!(error.location_id(), edited, "{error:?}");
            assert_eq!(error.location_id(), wrong, "{error:?}");
            assert_eq!(message(false, proof), message(true, proof));
            below.export(&path(library));
            check(OWN, large(|_| None), &[], "edit").unwrap();
            check(project, "above").error(0).message().to_string()
            files.add("Lib.antt", text, 5);
            if has_text {
            if let Some(body) = other(index).unwrap_or_else(natural) {
            let (mut project, mut files) = (Project::default(), Files::default());
            let (mut project, mut own) = (Project::default(), Module::default());
            let (ty, body) = match name {
            let (value, ty) = (format!("value{index}-it"), format!("type{index}-it"));
            let body = match index == wrong {
            let cache = format!("antt-facade-{}-later-User", std::process::id());
            let cache = std::env::temp_dir().join(cache);
            let changed = large(|index| (index == edited).then(|| Some(unit())));
            let data = Term::Data(only(own(name)));
            let error = check(OWN, changed, &[], "edit").unwrap_err();
            let error = check(OWN, removed, &[], "edit").unwrap_err();
            let error = check(project_of(module), "mistakes").unwrap_err();
            let least = Level::number(u32::from(name.len() > 1));
            let module = large(|_| (which == wrong).then_some(Term::Universe(0)));
            let module = large(|index| (index == wrong).then(mistake));
            let natural = || Some(Term::global(path("Prim.Native.Nat"), "ℕ"));
            let near = |item| Term::global(path("Near.By"), item);
            let record = Term::Declared(Fields::default());
            let removed = large(|index| (index == edited).then_some(None));
            let unit = || Term::snippet("Unit", 0, COUNT + edited, "");
            module.define(&format!("n{index}"), natural(), body, false, index);
            module.define(&value, own(&ty), Term::Number(index.into()), false, index);
            module.define(name, Term::Universe(0), data, false, 0);
            module.define(name, Term::Universe(0), record, false, 0);
            module.define(name, ty, body, false, 0);
            module.set_signature(Signature::above(least));
            own.define("it", near("Claim"), near(proof), true, 2);
            project.add_files(&path("User"), files);
            project.add_interface(&below);
            project.add_interface(below);
            project.add_interface(below.interface());
            project.add_module(&path("Last"), Module::default());
            project.add_module(&path("Own"), own);
            project.add_module(&path(&["Own"]), module);
            project.export(&path("User"));
            return Err(report.error(0));
            }
            }
            };
            };
        "from Own {0} use Same, Two\na : Type 3\na = Two\nb {m} : Type (m + 1)\nb = Same {m, 0}";
        "Same",
        &["a", "bounded"],
        &["a", "z"],
        &["bounded"],
        &["plain"],
        &[][..],
        103,
        ];
        antt_facade::check(project, cache.to_str().unwrap(), 2)
        assert!(!error.message().contains("piece"), "{error:?}");
        assert!(!stands_in("Crate-Own''") && !stands_in("Crate-Own-'-'"));
        assert!(!String::from_utf8_lossy(&passed).contains("value8-it"));
        assert!(!written("use Crate-Own' as layers\n"));
        assert!(!written("use Crate-Own-' as layers\n"));
        assert!(above == interface_above(&after, "after"));
        assert!(before != after);
        assert!(error.message().contains("`Crate.Own.value7-it"), "{error:?}");
        assert!(message(false, "refl").contains("Deep.Below.green"));
        assert!(outcome.is_ok(), "{others:?}: {:?}", outcome.err());
        assert!(String::from_utf8_lossy(&interface).contains("'.piece'0_0_0_"));
        assert!(written("from Crate.Own use value7-it\n"));
        assert!(written("use Crate.Own as layers\n"));
        assert_eq!(error.location_id(), wrong, "{error:?}");
        assert_eq!(error.message(), "`Crate.Own` doesn't export `absent`");
        assert_eq!(with(wrong).unwrap_err().location_id(), wrong);
        check("Upper", upper, below, test).unwrap()
        check(joined(name), "namesake").unwrap_err();
        check(project, "namesakes").unwrap_err();
        check(project, "withheld")
        check(project_of(module), "clash").unwrap_err();
        check(project_of(module), "digits")
        check(with_file(project_of(module), file), "cases")
        constructors.push("next", Term::pi("_", own("Chain"), own("Chain")));
        constructors.push("only", own(name));
        Err(report.error(0))
        false,
        fields
        fields.push("End", term);
        files.add("Lib.antt", text, 1);
        for &name in namesakes {
        for &name in others {
        for (library, text) in [("Deep.Below", DEEP), ("Near.By", NEAR)] {
        for (mistake, expected) in mistakes {
        for edited in 0..2 {
        for index in 0..2 * COUNT {
        for index in 0..COUNT {
        for name in ["Values", "Others"] {
        for proof in ["refl", "red"] {
        for which in 0..2 {
        if !below.is_empty() {
        if !report.is_accepted() {
        interface
        larger.define("new", own("type7-it"), own("value7-it"), false, 0);
        least.raise_to_further(0, 1);
        let (name, ty) = (format!("n{index}"), format!("N{index}"));
        let above = interface_above(&before, "before");
        let after = check(OWN, larger, &[], "new").unwrap();
        let before = check(OWN, large(|_| None), &[], "new").unwrap();
        let below = check(below, "below");
        let below = check(OWN, large(|_| None), &[], "later").unwrap();
        let body = (0..COUNT).fold(last, cite);
        let body = other(index).unwrap_or(Term::Number(index.into()));
        let cache = format!("antt-facade-{}-{test}-{name}", std::process::id());
        let cache = std::env::temp_dir().join(cache);
        let cache = std::env::temp_dir().join(format!("antt-facade-{}-few-{step}", std::process::id()));
        let cases = Term::cases(path(&["Own"]), only(own("End")));
        let cite = |body, index| Term::let_in("it", own(&format!("n{index}")), body);
        let cite = |body, index| Term::let_in("it", own(&format!("n{index}")), body);
        let data = Term::Data(only(own("Chain")));
        let error = check("Missing", missing, &below, "later").unwrap_err();
        let error = check("Wrong", wrong, &below, "later").unwrap_err();
        let error = check(joined(Some(wrong)), "together").unwrap_err();
        let interface = check(OWN, large(|_| None), &[], "edit").unwrap();
        let interface = report.interface();
        let last = Term::let_in("it", own("Chain"), Term::Number(0));
        let message = |has_text: bool, proof: &'static str| {
        let mistakes: [(&dyn Fn() -> Term, &str); 3] = [
        let mut below = Project::default();
        let mut constructors = Fields::default();
        let mut constructors = Fields::default();
        let mut fields = Fields::default();
        let mut files = Files::default();
        let mut larger = large(|_| None);
        let mut least = Level::default();
        let mut levels = Levels::default();
        let mut lower = Module::default();
        let mut missing = Module::default();
        let mut module = large(|_| None);
        let mut module = large(|index| (Some(index) == wrong).then_some(Term::Universe(0)));
        let mut module = large(|index| Some(Term::snippet("seven", 0, COUNT + index, "")));
        let mut module = large_above(100, |index| (index == wrong).then_some(Term::Universe(0)));
        let mut module = Module::default();
        let mut module = Module::default();
        let mut module = Module::default();
        let mut module = Module::default();
        let mut passing = Module::default();
        let mut passing = Module::default();
        let mut path = Path::default();
        let mut path = Path::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = project_of(module);
        let mut signature = Signature::above(least);
        let mut signature = Signature::default();
        let mut signature = Signature::default();
        let mut upper = Module::default();
        let mut wrong = Module::default();
        let outcome = check(with_file(project, text), "values");
        let passed = check("Passing", passing, &below, "later").unwrap();
        let report = antt_facade::check(project, cache.to_str().unwrap(), 4);
        let stands_in = |name| String::from_utf8_lossy(&above).contains(name);
        let text = "from Passing use Values\nuse Passing {𝓁} as passing\n\
        let ty = Term::pi("_", own("Chain"), own("Chain"));
        let written = |text: &str| {
        levels.push(level);
        lower.define("seven", natural(), Term::Number(7), false, FILE);
        missing.define("cited", own("type7-it"), own("absent"), false, 3);
        module
        module.define("all", natural(), (0..COUNT).fold(Term::Number(0), cite), true, COUNT);
        module.define("all", natural(), body, true, COUNT);
        module.define("Chain", Term::Universe(0), data, false, 0);
        module.define("Chain", Term::Universe(0), Term::Data(constructors), false, COUNT);
        module.define("higher", natural(), Term::Number(0), false, FILE);
        module.define("last", natural(), Term::Number(0), false, 2 * COUNT);
        module.define("last", ty, cases, false, 0);
        module.define("lemma", natural(), own("all"), true, COUNT);
        module.define("lemma", natural(), own("all"), true, COUNT);
        module.define("leveled", natural(), Term::Number(0), false, 0);
        module.define("spare", Term::Universe(1), Term::Universe(0), false, 0);
        module.define(&name, own(&ty), body, false, index);
        module.define(&ty, Term::Universe(0), natural(), false, index);
        module.define(extra, Term::Universe(0), natural(), false, COUNT);
        module.define(name, Term::Universe(0), Term::Data(constructors), false, 0);
        module.open(path(&["Lower"]));
        module.set_signature(signature);
        module.set_signature(signature);
        module.set_signature(Signature::above(Level::number(100)));
        module.set_signature(Signature::above(Level::number(1000)));
        module.set_signature(Signature::above(Level::number(1000)));
        module.take_level();
        module.take_level();
        module.take_level();
        module.take_level();
        module.withhold(COUNT + 9, withheld);
        name.split('.').for_each(|part| path.push(part));
        name.split('.').for_each(|part| path.push(part));
        Ok(interface[antt_facade::records_length(interface)..].to_vec())
        Ok(report.interface().to_vec())
        passing.define("leveled", natural(), Term::Number(0), false, 0);
        passing.pass_on(path(&["Own"]), "Values");
        passing.pass_on(path(OWN), "value7-it");
        passing.take_level();
        path
        path
        project.add_files(&path(library), files);
        project.add_module(&path(&["Lower"]), lower);
        project.add_module(&path(&["Own"]), module);
        project.add_module(&path(&["Passing"]), passing);
        project.add_module(&path(name), module);
        project.export(&path(&["Own"]));
        project.export(&path(name));
        project_of(module)
        signature
        signature.allow_empty();
        signature.allow_empty();
        signature.push("m", key, Level::default());
        sort(),
        Term::global(path(OWN), item)
        Term::global_at(path(&["Own"]), "Both", levels)
        Term::pi("_", own("N1"), own("Both")),
        text += &format!("is{index} : Is own.n{index}\nis{index} = is {index}\n");
        upper.define("cited", own("type7-it"), own("value7-it"), false, 0);
        upper.take_level();
        with_file(project_of(module), "use Own {𝓁} as own\nit : own.N7\nit = own.n7")
        wrong.define("cited", own("value7-it"), own("value8-it"), false, 4);
        wrong.take_level();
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
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    );
    /// A test's checks share a cache.
    /// Has `value7-it : type7-it = 7` and `type7-it = ℕ` and so on, but for each type that `other` changes or
    /// It has twice as many definitions.
    /// leaves out. A value's location id is its number.
    /// Most of the first values are in another piece than their types.
    /// Of a module that cites one value.
    /// The false claim is about a library that its module doesn't import.
    /// The item comes from its piece, and an author's file still finds it in the module and nowhere else.
    ] {
    assert!(!error.message().contains("piece"), "{error:?}");
    assert!(!names_a_piece(&check(project, "exported").unwrap()));
    assert!(error.message().contains("N3"), "{error:?}");
    assert!(has("Own.Free") && !has("Own.Bound"));
    assert!(names_a_piece(&interface));
    assert_eq!(refusal("from Own.piece'0 use Number").location_id(), FILE);
    assert_eq!(with("seven").unwrap_err().location_id(), COUNT + 9);
    check(joined("Other"), "namesake").unwrap();
    check(joined(None), "together").unwrap();
    check(project_of(large(|_| None)), "mistakes").unwrap();
    check(project_of(module), "twice").unwrap_err();
    check(with_file(project, file), "above").unwrap();
    check(with_file(project_of(module), file), "further").unwrap();
    check(with_file(project_of(module), text), "shared").unwrap();
    const COUNT: u32 = 1024;
    const DEEP: &str = "pub data Light : Type 0 where
    const NEAR: &str = "from Deep.Below use Light, green, red
    const OWN: &str = "Crate.Own";
    files.add("Lib.antt", &format!("mod User {{𝓁}} where\n{text}\n"), FILE);
    fn a_new_definition_renames_no_other() {
    fn a_refusal_names_what_is_not_imported_as_a_check_with_text_does() {
    fn add_text(project: &mut Project, library: &str, text: &str) {
    fn an_edit_reaches_what_cites_it() {
    fn check(name: &str, module: Module, below: &[u8], test: &str) -> Result<Vec<u8>, Error> {
    fn check(project: Project, step: &str) -> Report {
    fn interface_above(below: &[u8], test: &str) -> Vec<u8> {
    fn large(other: impl Fn(u32) -> Option<Option<Term>>) -> Module {
    fn later_checks_find_each_item() {
    fn own(item: &str) -> Term {
    fn path(name: &str) -> Path {
    fn path(name: &str) -> Path {
    for index in 0..COUNT {
    for index in 0..COUNT {
    for name in ["A", "B", "C"] {
    for name in ["N0", "N1", "N2", "N3"] {
    for others in [
    for wrong in 0..2 {
    for wrong in 0..4 {
    for wrong in 0..8 {
    for wrong in 0..8 {
    for wrong in 0..8 {
    generated.define("cited", own("N7"), own("n7"), false, 0);
    generated.define("named", own("N8"), named, false, 1);
    generated.open(path(&["Own"]));
    generated.take_level();
    if report.is_accepted() {
    large_above(0, other)
    let (bare, leveled) = ("from Own use Chain, last", "from Own {𝓁} use Chain, last");
    let above = |key| {
    let at = |level| {
    let both = Term::snippet("Type m × Unit {l}", 0, 102, "l");
    let cache = std::env::temp_dir().join(format!("antt-facade-{}-{step}", std::process::id()));
    let error = refusal("from Own {𝓁} use n3\nwrong : Type 0\nwrong = n3");
    let file =
    let file = "from Upper {0} use AlsoBound, AlsoFree\na : Type 0\na = AlsoFree\nb : Type 1\nb = AlsoBound";
    let has = |name: &str| {
    let interface = check(project, "bound").unwrap();
    let interface = check(with_file(project, &text), "found").unwrap();
    let joined = |extra: &str| {
    let joined = |wrong: Option<u32>| {
    let mut files = Files::default();
    let mut generated = Module::default();
    let mut lower = Module::default();
    let mut module = large(|_| None);
    let mut module = large(|_| None);
    let mut module = large(|_| None);
    let mut module = Module::default();
    let mut path = Path::default();
    let mut project = Project::default();
    let mut project = Project::default();
    let mut project = project_of(large(|_| None));
    let mut project = project_of(large(|_| None));
    let mut project = project_of(lower);
    let mut text = "use Own {𝓁} as own\nfrom Prim.Native.Nat use ℕ\n".to_string();
    let mut upper = Module::default();
    let named = Term::snippet("n8 {l}", 0, 1, "l");
    let only = |term: Term| {
    let refusal = |text| check(with_file(project_of(large(|_| None)), text), "author").unwrap_err();
    let report = antt_facade::check(project, cache.to_str().unwrap(), 4);
    let sort = || Term::UniverseAboveLevel(0);
    let sort = || Term::UniverseAboveLevel(0);
    let text = "from Own {𝓁} use A, C, only\na : A\na = only\nc : C\nc = only";
    let text = |text: &str, id| Term::snippet(text, 0, id, "l");
    let user = "end : Chain → Chain\nend it = last it";
    let with = |namesakes: &[&str], file: &str| {
    let with = |withheld: &str| {
    let with = |wrong: u32| {
    lower.define("Bound", sort(), text("Type 0 × Unit {l}", 2), false, 2);
    lower.define("Free", sort(), text("Unit {l}", 1), false, 1);
    lower.set_signature(Signature::above(Level::number(1)));
    lower.take_level();
    module
    module.define(
    module.define("Both", sort(), both, false, 102);
    module.define("n9", own("N1"), own("n1"), false, 0);
    module.define("Two", sort(), at(Level::number(2)), false, 101);
    module.set_signature(above(7));
    module.set_signature(Signature::above(Level::number(least)));
    module.take_level();
    names.iter().for_each(|name| path.push(name));
    path
    project
    project
    project.add_files(&path(&["User"]), files);
    project.add_interface(&interface);
    project.add_module(&path(&["Generated"]), generated);
    project.add_module(&path(&["Own"]), module);
    project.add_module(&path(&["Upper"]), upper);
    project.export(&path(&["Generated"]));
    project.export(&path(&["Own"]));
    project.export(&path(&["Own"]));
    String::from_utf8_lossy(interface).contains("Own.piece'")
    Term::global(path(&["Own"]), item)
    Term::global(path(&["Prim", "Native", "Nat"]), "ℕ")
    text += "data Is : ℕ → Type 0 where\n  is : (n : ℕ) → Is n\n";
    upper.define("AlsoBound", sort(), own("Bound"), false, 4);
    upper.define("AlsoFree", sort(), own("Free"), false, 3);
    upper.take_level();
    use antt_facade::Error;
    use antt_facade::Files;
    use antt_facade::Files;
    use antt_facade::Module;
    use antt_facade::Module;
    use antt_facade::Path;
    use antt_facade::Path;
    use antt_facade::Project;
    use antt_facade::Project;
    use antt_facade::Report;
    use antt_facade::Term;
    use antt_facade::Term;
    with("other").unwrap();
    with(&["Other"], &format!("{bare}\n{user}")).unwrap_err();
    with(&["Other"], &format!("{leveled}\n{user}")).unwrap();
    with(&[], &format!("{bare}\n{user}")).unwrap();
    with(COUNT).unwrap();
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
    } else {
    };
    };
    };
    };
    };
    };
    };
    };
    };
  green : Light
  red : Light
  refl : {it : Light} → Same it it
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
//! A generated module that is large enough to be divided, as an author's file sees it.
/// `all` cites each `n` and a recursive type, and so joins them. The cache has seen the module without the mistake.
/// `all` cites each `n`, whose type is its `N`. Either of two namesakes would be right alone.
/// A check with no text mounts only what each library imports.
/// A test's checks share a cache.
/// An exported module that is large enough to be divided in layers.
/// An opened item would otherwise take the place of a name in the source.
/// Has `n7 : N7 = 7` and `N7 = ℕ` and so on, but for each body that `other` gives.
/// How many numbers a large module defines. Each one's index is its location id.
/// Nothing imports the module, and the cache has seen each piece without the mistake. The first 8
/// numbers are spread over all the pieces.
/// The bound 100 and the first piece's 0 have the digits of the bound 1000.
/// The same, with a bound on the level.
/// With `bounded` or `plain` alone, the values are all that their piece or module has.
/// With plain numbers, the piece for the bound 1000 would have the name of the first for the bound 100.
abbrev pub Claim : Type 0
Claim = Same red green
const COUNT: u32 = 64;
const FILE: u32 = 1000;
fn a_bound_on_the_level_reaches_only_what_cites_it() {
fn a_citation_passes_further_levels() {
fn a_function_by_cases_takes_a_level_only_if_its_constructor_may() {
fn a_module_never_takes_the_place_of_another() {
fn a_name_is_defined_only_once() {
fn a_namesake_among_many_that_belong_together_fails_the_check() {
fn a_piece_never_takes_the_place_of_another() {
fn a_piece_withholds_what_its_module_does() {
fn a_type_of_values_takes_no_level_wherever_it_ends_up() {
fn an_author_neither_sees_nor_names_a_piece() {
fn an_error_among_many_that_belong_together_fails_the_check() {
fn an_error_or_a_hole_in_any_piece_fails_the_check() {
fn an_exported_module_stays_whole() {
fn check(project: Project, step: &str) -> Result<Vec<u8>, Error> {
fn constructors_may_share_a_name() {
fn each_item_is_found_in_the_module_itself() {
fn large(other: impl Fn(u32) -> Option<Term>) -> Module {
fn large_above(least: u32, other: impl Fn(u32) -> Option<Term>) -> Module {
fn names_a_piece(interface: &[u8]) -> bool {
fn natural() -> Term {
fn no_piece_takes_the_place_of_another() {
fn own(item: &str) -> Term {
fn path(names: &[&str]) -> Path {
fn project_of(module: Module) -> Project {
fn with_file(mut project: Project, text: &str) -> Project {
mod few_mounts {
mod layers {
pub data Same : Light → Light → Type 0 where
use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Level;
use antt_facade::Levels;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Signature;
use antt_facade::Term;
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
