// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A build in three steps: the first states a claim, the second proves it, and the last uses it.

use antt_facade::Error;
use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::NO_LOCATION;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Term;

const CLAIM: u32 = 0;
const PROOF_FILE: u32 = 1;
const THEOREM: u32 = 2;

fn path(names: &[&str]) -> Path {
    let mut path = Path::default();
    names.iter().for_each(|name| path.push(name));
    path
}

/// Checks `project` in a cache that belongs to this test and step. It gives the first error.
fn check(project: Project, step: &str) -> Result<Vec<u8>, Error> {
    let test = format!(
        "antt-facade-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    );
    let cache = std::env::temp_dir().join(test).join(step);

    let report = antt_facade::check(project, cache.to_str().unwrap(), 2);
    if report.is_accepted() {
        return Ok(report.interface().to_vec());
    }
    Err(report.error(0))
}

/// Exports `Host.claims.claim = (n : ℕ) → text`.
fn state(text: &str) -> Result<Vec<u8>, Error> {
    let (names, claims) = (path(&["Host", "names"]), path(&["Host", "claims"]));

    let mut files = Files::default();
    let lines = "pub from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌\n";
    files.add("Lib.antt", lines, NO_LOCATION);

    let mut module = Module::default();
    module.open(names.clone());
    let ty = Term::snippet("Type 0", 0, NO_LOCATION, "");
    let domain = Term::global(names.clone(), "ℕ");
    let claim = Term::pi("n", domain, Term::snippet(text, 8, CLAIM, ""));
    module.define("claim", ty, claim, false, NO_LOCATION);

    let mut project = Project::default();
    project.add_files(&names, files);
    project.add_module(&claims, module);
    project.export(&claims);
    check(project, "claims")
}

/// Exports `library.theorem`, whose proof is in a file that ends with `text`.
fn prove(library: &str, claims: &[u8], text: &str) -> Result<Vec<u8>, Error> {
    let (proofs, theorems) = (path(&[library, "proofs"]), path(&[library, "theorems"]));

    let mut files = Files::default();
    files.add(
        "Lib.antt",
        &format!("from Host.claims use claim\n{text}\n"),
        PROOF_FILE,
    );

    let mut module = Module::default();
    let claim = Term::global(path(&["Host", "claims"]), "claim");
    let proof = Term::global(proofs.clone(), "proof");
    module.define("theorem", claim, proof, true, THEOREM);

    let mut project = Project::default();
    project.add_interface(claims);
    project.add_files(&proofs, files);
    project.add_module(&theorems, module);
    project.export(&theorems);
    check(project, library)
}

/// Restates `First`'s theorem as the claim in `claims`.
fn restate(claims: &[u8], theorem: &[u8]) -> Result<Vec<u8>, Error> {
    let mut module = Module::default();
    let claim = Term::global(path(&["Host", "claims"]), "claim");
    let proof = Term::global(path(&["First", "theorems"]), "theorem");
    module.define("again", claim, proof, true, NO_LOCATION);

    let mut project = Project::default();
    project.add_interface(claims);
    project.add_interface(theorem);
    project.add_module(&path(&["Last"]), module);
    check(project, "last")
}

const BY_OMEGA: &str = "pub proof : claim\nproof = omega";

#[test]
fn accepts_a_true_claim() {
    let claims = state("n ≤ n + 1").unwrap();
    let theorem = prove("First", &claims, BY_OMEGA).unwrap();
    restate(&claims, &theorem).unwrap();
}

#[test]
fn rejects_a_claim_that_became_false() {
    prove("First", &state("n ≤ n + 1").unwrap(), BY_OMEGA).unwrap();

    let error = prove("First", &state("n + 1 ≤ n").unwrap(), BY_OMEGA).unwrap_err();
    assert_eq!(error.location_id(), PROOF_FILE);
}

#[test]
fn places_an_error_within_its_snippet() {
    let error = state("n + m ≤ n").unwrap_err();
    assert_eq!(
        (error.location_id(), error.start(), error.end()),
        (CLAIM, 4, 5)
    );
}

#[test]
fn blames_a_snippet_for_an_open_level() {
    let names = path(&["Host", "names"]);
    let open = || Term::snippet("Unit", 0, CLAIM, "");
    let lowered = Term::apply(Term::global(names.clone(), "Lowered"), open());
    let mut fields = Fields::default();
    fields.push("first", Term::snippet("Unit {0}", 0, PROOF_FILE, ""));
    fields.push("second", open());

    for (body, expected) in [
        (open(), CLAIM),
        (lowered, CLAIM),
        (Term::RecordType(fields), THEOREM),
    ] {
        let mut files = Files::default();
        let lines = "abbrev pub Lowered {κ} : Type κ → Type 0\nLowered _ = Unit {0}\n";
        files.add("Lib.antt", lines, NO_LOCATION);

        let mut module = Module::default();
        module.define("claim", Term::universe_of_body(), body, false, THEOREM);
        let mut project = Project::default();
        project.add_files(&names, files);
        project.add_module(&path(&["Host", "claims"]), module);

        let error = check(project, "levels").unwrap_err();
        assert!(error.message().contains("level open"), "{error:?}");
        assert_eq!(error.location_id(), expected);
    }
}

#[test]
fn reports_a_missing_item_at_the_definition_that_cites_it() {
    let error = prove("First", &state("n ≤ n").unwrap(), "").unwrap_err();
    assert!(error.is_undefined());
    assert_eq!(error.location_id(), THEOREM);
}

#[test]
fn rejects_holes_axioms_and_circular_proofs() {
    let claims = state("n + 1 ≤ n").unwrap();

    for (text, expected) in [
        (
            "pub proof : claim\nproof n = ?",
            "this hole needs `n + 1 ≤ n",
        ),
        ("pub proof : claim\nproof n = {! n !}", "doesn't fit"),
        ("pub proof : claim\nproof = _", "can't infer"),
        ("axiom pub proof : claim", "axiom"),
        ("pub from First.theorems use theorem as proof", "not found"),
    ] {
        // The second check finds the first one's work in the cache.
        for _ in 0..2 {
            let error = prove("First", &claims, text).unwrap_err();
            assert!(error.message().contains(expected), "{error:?}");
            assert_eq!(error.location_id(), PROOF_FILE);
        }
    }
}

#[test]
fn rejects_interfaces_from_different_builds() {
    let claims = state("n ≤ n + 1").unwrap();
    let theorem = prove("First", &claims, BY_OMEGA).unwrap();
    restate(&claims, &theorem).unwrap();

    let error = restate(&state("n + 1 ≤ n").unwrap(), &theorem).unwrap_err();
    assert!(error.message().contains("one build"), "{error:?}");
}

/// Checks `text` as a snippet for a number, in a module that uses a library named `specs`.
fn check_beside(specs: &str, text: &str) -> Result<Vec<u8>, Error> {
    let mut files = Files::default();
    files.add(
        "Lib.antt",
        &format!("pub from Prim.Native.Nat use ℕ\n{specs}\n"),
        NO_LOCATION,
    );

    let library = path(&["Example", "specs"]);
    let number = Term::global(library.clone(), "ℕ");
    let mut module = Module::default();
    module.use_module(library.clone());
    module.define(
        "it",
        number,
        Term::snippet(text, 4, CLAIM, ""),
        false,
        NO_LOCATION,
    );

    let mut project = Project::default();
    project.add_files(&library, files);
    project.add_module(&path(&["Last"]), module);
    check(project, "beside")
}

#[test]
fn a_used_module_brings_in_nothing_but_its_name() {
    check_beside("pub seven : ℕ\nseven = 7", "specs.seven").unwrap();

    for (specs, text) in [
        ("pub seven : ℕ\nseven = 7", "seven"),
        ("pub 42u8 : ℕ\n42u8 = 7", "42u8"),
        ("infix 5 ◌⊞◌\npub ◌⊞◌ : ℕ → ℕ → ℕ\na ⊞ _ = a", "1 ⊞ 2"),
    ] {
        let error = check_beside(specs, text).unwrap_err();
        assert_eq!(error.location_id(), CLAIM, "{error:?}");
    }

    // A constructor in scope would stop this pattern from binding a variable.
    let constructor = "pub from Prim.Native.Nat use zero as n\npub seven : ℕ\nseven = 7";
    check_beside(
        constructor,
        "elim specs.seven [ specs.ℕ.suc n ↦ n | _ ↦ 0 ]",
    )
    .unwrap();
}

#[test]
fn rejects_a_pattern_that_lacks_its_module() {
    let specs = "
pub data Side : Type 0 where
  up : Side
  flip : Side → Side

pattern abbrev pub upright : Side
upright = up";
    let matching = |name: &str| format!("elim specs.up [ specs.flip {name} ↦ 1 | _ ↦ 2 ]");

    for name in ["up", "upright"] {
        check_beside(specs, &matching(&format!("specs.{name}"))).unwrap();

        // The second check finds the module in the cache.
        for _ in 0..2 {
            let error = check_beside(specs, &matching(name)).unwrap_err();
            assert!(error.message().contains("binds a variable"), "{error:?}");
        }
    }
}

#[test]
fn rejects_a_macros_variable_in_a_pattern() {
    let specs = "pub data Two : Type 0 where\n  both : Unit {0} → Unit {0} → Two";
    let matching = |names: &str| {
        let text = format!("let $it = tt in elim (specs.both $it tt) [ specs.both {names} ↦ 1 ]");
        check_beside(specs, &text)
    };

    matching("a b").unwrap();
    for names in ["$it _", "$it «|»"] {
        let error = matching(names).unwrap_err();
        assert!(error.message().contains("match anything"), "{error:?}");
    }
}

#[test]
fn rejects_such_a_pattern_in_text_that_never_names_the_module() {
    let mut text = "pub data Side : Type 0 where\n  up : Side\n  flip : Side → Side\n".to_string();
    text += "pattern abbrev pub upright : Side\nupright = up\n";
    text.extend((0..1000).map(|it| format!("pub item{it} : Type 1\nitem{it} = Type 0\n")));

    let (specs, mut files) = (path(&["Host", "specs"]), Files::default());
    files.add("Lib.antt", &text, NO_LOCATION);
    let (names, mut opened) = (path(&["Host", "names"]), Files::default());
    opened.add("Lib.antt", "pub from Host.specs use flip", NO_LOCATION);

    let snippet = |text| Term::snippet(text, 0, CLAIM, "");
    let side = Term::global(specs.clone(), "Side");
    let ty = Term::pi("side", side, snippet("Type 1"));
    let body = snippet("elim side [ flip upright ↦ Type 0 | _ ↦ Type 0 ]");
    let mut module = Module::default();
    module.open(names.clone());
    module.use_module(specs.clone());
    module.define("claim", ty, Term::lambda("side", body), false, CLAIM);

    let mut project = Project::default();
    project.add_files(&specs, files);
    project.add_files(&names, opened);
    project.add_module(&path(&["Host", "claims"]), module);
    let error = check(project, "claims").unwrap_err();
    assert!(error.message().contains("binds a variable"), "{error:?}");
}

/// Checks a file beside a generated type, which has a constructor of two fields and one of none.
/// Another generated module uses the library `specs`.
fn check_passing_on(library: &str, line: &str) -> Result<Vec<u8>, Error> {
    let types = path(&["Host", "types"]);
    let shape = || Term::global(types.clone(), "Shape");
    let mut constructors = Fields::default();
    constructors.push("dot", shape());
    constructors.push("both", Term::pi("a", shape(), Term::pi("b", shape(), shape())));

    let mut module = Module::default();
    let ty = Term::snippet("Type 0", 0, NO_LOCATION, "");
    module.define("Shape", ty, Term::Data(constructors), false, NO_LOCATION);

    let mut files = Files::default();
    files.add("Lib.antt", "pub mod Inner", NO_LOCATION);
    files.add("Inner.antt", line, PROOF_FILE);

    let mut project = Project::default();
    project.add_module(&types, module);
    project.add_files(&path(&["Host", library]), files);
    if library == "specs" {
        let mut user = Module::default();
        user.use_module(path(&["Host", library]));
        project.add_module(&path(&["Host", "contracts"]), user);
    }
    check(project, "passing")
}

#[test]
fn rejects_a_constructor_that_is_passed_on_under_another_name() {
    for line in [
        "pub from Host.types use both, dot as point",
        "from Host.types use both as pair",
    ] {
        check_passing_on("specs", line).unwrap();
    }
    check_passing_on("proofs", "pub from Host.types use both as pair").unwrap();

    for line in [
        "pub from Host.types use both as pair",
        "pub from Host.types use «both» as pair",
        "pub from Host.types.Shape use both as pair",
    ] {
        let error = check_passing_on("specs", line).unwrap_err();
        assert!(error.message().contains("declared name"), "{error:?}");
        assert_eq!(error.location_id(), PROOF_FILE, "{error:?}");
    }
}

#[test]
fn rejects_a_module_that_is_written_in_place() {
    check_passing_on("specs", "mod Inner where\nfrom Host.types use dot").unwrap();
    check_passing_on("specs", "mod _ (it : Type 0) where\n  own : Type 0\n  own = it").unwrap();

    for library in ["specs", "proofs"] {
        for lines in [
            "pub mod Below where\n  pub from Host.types use both as pair",
            "mod Below where pub from Host.types use both as pair",
            "pub mod Below (it : do Type 0) where\n  pub from Host.types use both as pair",
            "mod Below (it : Type 0) where\n  own : Type 0\n  own = it",
            "pub   mod   Below\n\n  where\n    pub from Host.types use both as pair",
            "mod Below\n-- why\n  where\n    pub from Host.types use both as pair",
            "mod -- why\n  Below where\n    pub from Host.types use both as pair",
            "-- The model's module.\nmod Below -- why\n  where\n    from Host.types use dot",
        ] {
            let error = check_passing_on(library, lines).unwrap_err();
            assert!(error.message().contains("a file of its own"), "{error:?}");
            assert_eq!(error.location_id(), PROOF_FILE, "{error:?}");
        }
    }
}

#[test]
fn rejects_a_module_that_hides_a_library() {
    let mut files = Files::default();
    files.add("Lib.antt", "pub mod Host", NO_LOCATION);
    files.add("Host.antt", "", PROOF_FILE);

    let mut project = Project::default();
    project.add_files(&path(&["Host", "specs"]), files);
    let error = check(project, "hiding").unwrap_err();
    assert!(error.message().contains("begins a library's path"), "{error:?}");
    assert_eq!(error.location_id(), PROOF_FILE, "{error:?}");
