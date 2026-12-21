// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `axiom f : T`: a name with a checked type and no body. It has a status and a verdict of its own, with no flag; to
//! its users it is an abstract definition that nobody can unfold; every run lists the axioms of the modules that it reports and those that
//! each rests on, also where it took the module from the cache and opened nothing; and a check accepts only those that are named.

use crate::artifact::Validity;
use crate::hash::Map;
use crate::session::{
    AcceptedAxioms, Below, Cache, CheckOptions, Checked, CheckedFile, DeclReport, LibraryChecked,
    MemoryModules, Status, Verdict, check_file_with, check_modules, check_with,
};

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

fn check_under(src: &str, allow_holes: bool) -> Checked {
    let src = format!("{NAT}{src}");
    let mut checked = antt_terms::with_large_stack(move |stack| {
        check_file_with(
            &src,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(stack)
            },
        )
    });
    // (as if each were accepted: which are is the matter of the last part of this file)
    checked.not_accepted.clear();
    checked
}

fn check(src: &str) -> Checked {
    check_under(src, false)
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no declaration `{name}`"))
}

fn listed(c: &Checked) -> Vec<String> {
    c.axioms().iter().map(|a| a.whole_name()).collect()
}

/// What a refused text says: its first error, wherever it stands.
fn refusal(src: &str) -> String {
    let c = check(src);
    assert!(!c.verdict().builds(), "it is accepted: {src}");
    assert!(listed(&c).is_empty(), "a refused axiom is listed: {src}");
    (c.stopped.iter())
        .chain(c.decls.iter().flat_map(|d| &d.errors))
        .map(|e| e.words().into_owned())
        .next()
        .unwrap_or_else(|| panic!("no error: {src}"))
}

/// With no flag: the axiom has its own status and no goal, its users are admitted, the verdict is its own, and the run lists it. What
/// rests on it says so at every remove, through an abstract definition's body too; what rests on none says none.
#[test]
fn an_axiom_has_a_status_a_verdict_and_a_place_on_the_list() {
    let c = check(
        "axiom a : ℕ\n\nb : ℕ\nb = a\n\nc : ℕ\nc = suc b\n\nfree : ℕ\nfree = zero\n\naxiom later : Id ℕ c c\n",
    );
    let a = decl(&c, "a");
    assert_eq!((a.status, a.status.name()), (Status::Axiom, "axiom"));
    assert!(a.assumed && a.goals.is_empty() && a.errors.is_empty() && !a.stands_in_with_holes());
    assert!(a.depends_on_axioms.is_empty(), "it does not list itself");
    for (name, rests_on) in [("b", vec!["a"]), ("c", vec!["a"]), ("free", vec![])] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
        assert_eq!(d.depends_on_axioms, rests_on, "{name}");
        assert!(d.depends_on_holes.is_empty(), "{name}");
    }
    // (an axiom's type may rest on another)
    assert_eq!(decl(&c, "later").depends_on_axioms, ["a"]);
    assert_eq!(c.verdict(), Verdict::AcceptedWithAxioms);
    assert_eq!(c.verdict().name(), "accepted:with-axioms");
    assert!(c.verdict().builds() && !c.accepted());
    assert_eq!(c.hole_counts(), Default::default());
    assert_eq!(listed(&c).len(), 2);
    assert!(
        listed(&c)[0].ends_with("a") && listed(&c)[1].ends_with("later"),
        "{:?}",
        listed(&c)
    );
    // the kernel's own list says the same
    let trust = crate::session::trust_but_for_idle_axioms(&c.globals);
    assert_eq!(trust.assumed.len(), 2);
    assert!(!crate::session::kernel::is_clean(&trust));
}

/// A hole beside an axiom is refused as ever, and outranks it. Under the flag the verdict is the holes', and the two lists stay apart.
#[test]
fn a_hole_in_the_same_run_is_still_a_hole() {
    let src = "axiom a : ℕ\n\nh : ℕ\nh = ?\n\nboth : Id ℕ a h → ℕ\nboth p = a\n";
    let c = check(src);
    assert_eq!(decl(&c, "h").status, Status::HasHoles);
    assert_eq!(decl(&c, "both").status, Status::Skipped);
    assert_eq!(c.verdict(), Verdict::RejectedUser);
    assert_eq!(
        listed(&c).len(),
        1,
        "the list is whole whatever the verdict"
    );
    let c = check_under(src, true);
    assert_eq!(c.verdict(), Verdict::AcceptedWithHoles);
    assert!(decl(&c, "h").stands_in_with_holes() && !decl(&c, "a").stands_in_with_holes());
    assert_eq!(decl(&c, "both").depends_on_axioms, ["a"]);
    assert_eq!(decl(&c, "both").depends_on_holes, ["h"]);
    assert_eq!(listed(&c).len(), 1);
}

/// `accepted()` is the bare verdict, on each of the three types that have it: true exactly where the verdict is [`Verdict::Accepted`]. So a module with an
/// axiom, and under the flag one with a hole, build and are not `accepted()`.
#[test]
fn accepted_is_the_bare_verdict() {
    // (each module, its text, how a file uses it, and the verdict: the module's own, that of a library that holds it, and that of the file)
    let cases = [
        (
            "Plain",
            "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n",
            "from Plain use Two, ff\n\nt : Two\nt = ff\n",
            Verdict::Accepted,
        ),
        (
            "Axiom",
            "from Plain use Two\n\naxiom pub a : Two\n",
            "from Plain use Two\nfrom Axiom use a\n\nt : Two\nt = a\n",
            Verdict::AcceptedWithAxioms,
        ),
        (
            "Holed",
            "from Plain use Two\n\npub h : Two\nh = ?\n",
            "from Plain use Two\nfrom Holed use h\n\nt : Two\nt = h\n",
            Verdict::AcceptedWithHoles,
        ),
        (
            "Refused",
            "from Plain use Two\n\npub w : Two\nw = Two\n",
            "from Plain use Two\nfrom Refused use w\n\nt : Two\nt = w\n",
            Verdict::RejectedUser,
        ),
        // (items at column 5, and then a line at column 3)
        (
            "Stopped",
            "pub data T : Type 0 where\n    x : T\n  y : T\n",
            "from Stopped use T\n\nt : Type 0\nt = T\n",
            Verdict::RejectedUser,
        ),
    ];
    let texts = cases.map(|(name, text, ..)| (name, text));
    let with_holes = |opts: CheckOptions| CheckOptions {
        allow_holes: true,
        ..opts
    };
    for (name, _, file, verdict) in cases {
        let library = run_over(&texts, &[name], with_holes);
        let m = library.module(name).expect("reported");
        assert_eq!(m.verdict(), verdict, "{name}");
        assert_eq!(m.stopped.is_some(), name == "Stopped", "{name}");
        assert_eq!(m.accepted(), verdict == Verdict::Accepted, "{name}");
        assert_eq!(
            Verdict::of_file(&[], None, &library.modules),
            verdict,
            "{name}"
        );
        assert!(library.unusable.is_empty(), "{name}");
        assert_eq!(library.accepted(), verdict == Verdict::Accepted, "{name}");
        let map = Map::from_iter(texts.map(|(n, s)| (n.to_string(), s.to_string())));
        let c = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                axioms: AcceptedAxioms::Only(vec!["Axiom.a".to_string()]),
                ..with_holes(CheckOptions::on(stack))
            };
            check_with(file, "File", &mut MemoryModules(map), opts)
        });
        assert_eq!(c.verdict(), verdict, "a file over {name}");
        assert_eq!(c.accepted(), verdict == Verdict::Accepted, "{name}");
    }
}

/// The type stands on its own: with a hole or an open blank in it the declaration is no axiom, with the flag or without.
#[test]
fn a_hole_or_a_blank_in_the_type_makes_no_axiom() {
    for allow_holes in [false, true] {
        let c = check_under("axiom h : Id ℕ ? zero\n\naxiom u : ℕ → _\n", allow_holes);
        assert_eq!(decl(&c, "h").status, Status::HasHoles);
        assert_eq!(decl(&c, "u").status, Status::Unsolved);
        assert!(!decl(&c, "h").assumed && !decl(&c, "u").assumed);
        assert!(
            listed(&c).is_empty()
                && crate::session::trust_but_for_idle_axioms(&c.globals)
                    .assumed
                    .is_empty()
        );
        assert!(!c.verdict().builds());
    }
    let c = check("axiom u : (A : Type 0) → Id _ zero zero\n");
    assert_eq!(
        decl(&c, "u").status,
        Status::Axiom,
        "a blank that is determined is no open blank"
    );
}

/// Nothing unfolds it: it is equal to itself, at equal arguments, and to nothing else.
#[test]
fn an_axiom_is_a_rigid_head() {
    let c = check(
        "axiom f : ℕ → ℕ\n\nsame : Id ℕ (f zero) (f zero)\nsame = refl\n\nother : Id ℕ (f zero) (f (suc zero))\nother = refl\n\nvalue : Id ℕ (f zero) zero\nvalue = refl\n",
    );
    assert_eq!(decl(&c, "same").status, Status::Admitted);
    assert_eq!(decl(&c, "other").status, Status::Rejected);
    assert_eq!(decl(&c, "value").status, Status::Rejected);
    // on a line its name is idle, and a note says so
    let c = check("axiom f : ℕ → ℕ\n\ng : ℕ\nunfolding f\ng = f zero\n");
    assert_eq!(decl(&c, "g").status, Status::Admitted);
    let notes: Vec<&str> = decl(&c, "g")
        .notes
        .iter()
        .map(|(_, n)| n.as_str())
        .collect();
    assert!(
        notes
            .iter()
            .any(|n| n.contains("`f` is an axiom, which has no body")),
        "{notes:?}"
    );
}

/// Schematic levels, used at two levels; and the parameters of a `mod _` block, which lead its type.
#[test]
fn levels_and_blocks_are_a_definitions() {
    let c = check(
        "axiom pick {ℓ} : (A : Type ℓ) → A → A\n\nlow : ℕ\nlow = pick ℕ zero\n\nhigh : Type 0\nhigh = pick (Type 0) ℕ\n\nmod _ (n : ℕ) where\n  axiom inside : Id ℕ n n\n\n  uses : Id ℕ n n\n  uses = inside\n\nout : Id ℕ zero zero\nout = inside zero\n",
    );
    for name in ["low", "high", "uses", "out"] {
        assert_eq!(
            decl(&c, name).status,
            Status::Admitted,
            "{name}: {:?}",
            decl(&c, name).errors
        );
    }
    assert_eq!(decl(&c, "inside").status, Status::Axiom);
    assert_eq!(decl(&c, "out").depends_on_axioms, ["inside"]);
    assert_eq!(listed(&c).len(), 2);
}

/// To its users an axiom is an abstract definition that nobody unfolds: put a definition in its place, and each of them fares as before.
#[test]
fn a_definition_in_its_place_changes_no_user() {
    let users = "\nuse₁ : ℕ\nuse₁ = f (f zero)\n\nsame : Id ℕ (f zero) (f zero)\nsame = refl\n\napart : Id ℕ (f zero) zero\napart = refl\n\nsolved : Id ℕ (f _) (f zero)\nsolved = refl\n\nunder : {n : ℕ} → Id ℕ (f n) (f n) → ℕ\nunder p = zero\n";
    let statuses = |c: &Checked| -> Vec<(String, Status)> {
        (c.decls.iter().filter(|d| d.name != "f"))
            .map(|d| (d.name.clone(), d.status))
            .collect()
    };
    let axiom = check(&format!("axiom f : ℕ → ℕ\n{users}"));
    let defined = check(&format!("f : ℕ → ℕ\nf n = zero\n{users}"));
    assert_eq!(statuses(&axiom), statuses(&defined));
    assert_eq!(decl(&axiom, "same").status, Status::Admitted, "PREMISE");
    assert_eq!(decl(&axiom, "apart").status, Status::Rejected, "PREMISE");
}

/// In the list of `rw` or `simp` the bare name of a function that is no equation means "open its calls". An axiom has no body to open them by, so
/// it fares as an abstract definition does where that does not unfold: a note tells of it, unless the search for a side condition has made use of it. Where nothing was rewritten, that is the refusal.
#[test]
fn in_a_list_an_axioms_calls_cannot_be_opened() {
    let said = |c: &Checked, name: &str| -> (Status, String) {
        let d = decl(c, name);
        let words = d.errors.first().map(|e| e.words().into_owned());
        let note = || d.notes.first().map(|(_, note)| note.clone());
        (d.status, words.or_else(note).unwrap_or_default())
    };
    let users = "by-rw : Path ℕ (f zero) zero\nby-rw = rw (e, f) (λ _. zero)\n\nby-simp : Path ℕ (f zero) zero\nby-simp = simp (e, f) (λ _. zero)\n\nidle : Path ℕ zero zero\nidle = simp (e, f) (λ _. zero)\n";
    let axiom = check(&format!(
        "axiom f : ℕ → ℕ\n\naxiom e : Path ℕ (f zero) zero\n\n{users}"
    ));
    let defined = check(&format!(
        "f : ℕ → ℕ\nf n = zero\n\ne : Path ℕ (f zero) zero\nunfolding f\ne = λ _. zero\n\n{users}"
    ));
    for (name, verdict) in [
        ("by-rw", Status::Admitted),
        ("by-simp", Status::Admitted),
        ("idle", Status::Rejected),
    ] {
        let (status, told) = said(&axiom, name);
        assert_eq!(status, verdict, "{name}");
        assert!(
            told.contains("`f` is an axiom, which has no body, so its calls cannot be opened"),
            "{name}: {told}"
        );
        let (status, told) = said(&defined, name);
        assert_eq!(status, verdict, "PREMISE: {name}");
        assert!(
            told.contains("`f` does not unfold here, so its calls cannot be opened"),
            "PREMISE: {name}: {told}"
        );
    }
    // An axiom that proves a side condition is of use: one that takes no argument, as a given, and a function, as a rule for the search.
    let c = check(
        "axiom f : ℕ → ℕ\n\naxiom Pos : ℕ → Type 0\n\naxiom pos : Pos zero\n\naxiom all-pos : (n : ℕ) → Pos n\n\naxiom cond : (n : ℕ) → Pos n → Path ℕ (f n) n\n\ngiven-rw : Path ℕ (f zero) zero\ngiven-rw = rw (cond, pos) (λ _. zero)\n\ngiven-simp : Path ℕ (f zero) zero\ngiven-simp = simp (cond, pos) (λ _. zero)\n\nrule-rw : Path ℕ (f zero) zero\nrule-rw = rw (cond, all-pos) (λ _. zero)\n\nrule-simp : Path ℕ (f zero) zero\nrule-simp = simp (cond, all-pos) (λ _. zero)\n",
    );
    for (name, proof) in [
        ("given-rw", "pos"),
        ("given-simp", "pos"),
        ("rule-rw", "all-pos"),
        ("rule-simp", "all-pos"),
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
        for axiom in ["cond", proof] {
            assert!(
                d.depends_on_axioms.iter().any(|a| a == axiom),
                "{name} rests on {:?}, not on {axiom}",
                d.depends_on_axioms
            );
        }
    }
}

/// What has no meaning beside "no body", and where an axiom would hide in another declaration's report.
#[test]
fn what_an_axiom_does_not_take() {
    for (src, said) in [
        (
            "axiom f : ℕ\nf = zero\n",
            "`f` is an axiom: it has a type and no clauses",
        ),
        (
            "abbrev axiom f : ℕ\n",
            "an axiom has no body, so `abbrev` has nothing to speak of",
        ),
        (
            "unfoldable axiom f : ℕ\n",
            "an axiom has no body, so `unfoldable` has nothing to speak of",
        ),
        ("pub axiom f : ℕ\n", "the marks are written in the order"),
        ("axiom axiom f : ℕ\n", "`axiom` is written once"),
        (
            "g : ℕ\ng = zero\n\naxiom f : ℕ\nunfolding g\n",
            "there is nothing for an `unfolding` line to unfold in",
        ),
        (
            "axiom data D : Type 0 where\n  d : D\n",
            "`axiom` stands in front of a signature",
        ),
        (
            "axiom mutual\n  f : ℕ\n  f = zero\n",
            "`axiom` stands in front of a signature",
        ),
        (
            "mutual\n  axiom f : ℕ\n\n  g : ℕ\n  g = zero\n",
            "is no member of a `mutual` block",
        ),
        (
            "g : ℕ\ng = h\n  where\n    axiom h : ℕ\n",
            "`axiom` cannot appear in a `where` block",
        ),
        (
            "axiom l : (i : 𝕀) → ℕ\n",
            "is a pretype, which is in no universe",
        ),
        ("axiom s : ℕ [ ]\n", "is a pretype, which is in no universe"),
        (
            "mod _ (i : 𝕀) where\n  axiom l : ℕ\n",
            "is a pretype, which is in no universe",
        ),
        ("axiom i : 𝕀\n", "a signature must be a type"),
        ("f : ℕ\n", "`f` is declared but not defined"),
    ] {
        let told = refusal(src);
        assert!(
            told.contains(said),
            "{src}\n  said: {told}\n  wanted: {said}"
        );
    }
    // (a path is a type)
    let c = check("axiom p : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]\n");
    assert_eq!(
        decl(&c, "p").status,
        Status::Axiom,
        "{:?}",
        decl(&c, "p").errors
    );
}

/// Built again through the surface builder, group by group, with records and without, a text with axioms gets the reports that the text gets.
#[test]
fn the_builder_says_what_the_text_says() {
    let src = format!(
        "{NAT}axiom pub a : ℕ\n\nmod _ (n : ℕ) where\n  axiom c : Id ℕ n a\n\nuses : ℕ\nuses = suc a\n"
    );
    let stack = antt_terms::StackBudget::UNLIMITED;
    let path = std::path::Path::new("Main.antt");
    let (rebuilt, driven) = super::entry::replayed_through_the_builder(path, &src, stack, None);
    assert!(driven && rebuilt == 4, "{rebuilt} groups were built again");
}

/// The word is reserved, and is escaped as any reserved word is.
#[test]
fn the_word_is_reserved() {
    // (where a finished text uses the word as a name, each place is told how to write it)
    for src in [
        "axiom : ℕ\naxiom = zero\n",
        "data D : Type 0 where\n  axiom : D\n",
        "record R : Type 0 where\n  axiom : ℕ\n",
        "f : ℕ → ℕ\nf axiom = zero\n",
        "g : ℕ\ng = axiom\n",
        "g : ℕ\ng = suc axiom\n",
        "h : (axiom : ℕ) → ℕ\nh x = x\n",
        "l : ℕ\nl = let axiom = zero in zero\n",
    ] {
        let told = refusal(src);
        assert!(
            told.contains("reserved word") && told.contains("`«axiom»`"),
            "{src}\n  {told}"
        );
    }
    // escaped, it is the name that it was
    let c = check(
        "«axiom» : ℕ\n«axiom» = zero\n\ndata D : Type 0 where\n  d : D\n\nrecord R : Type 0 where\n  «axiom» : D\n\nk : ℕ → ℕ\nk «axiom» = «axiom»\n\nu : ℕ\nu = «axiom»\n",
    );
    assert_eq!(c.verdict(), Verdict::Accepted, "{:?}", c.stopped);
    assert!(c.globals.lookup(&c.kernel_name("axiom")).is_some());
}

/// A run ends by holding its rows to the kernel: an entry with no body of which no row tells is a panic, in every build.
#[test]
fn a_row_that_does_not_tell_is_a_panic() {
    let mut c = check("axiom a : ℕ\n");
    let rows = |c: &Checked| vec![(c.kernel_name(""), c.decls.clone())];
    let held = |rows: &[(String, Vec<DeclReport>)], c: &Checked| {
        let rows = rows.iter().map(|(p, d)| (p.clone(), d.as_slice()));
        crate::session::hold_the_rows_to_the_kernel(&c.globals, 0, rows);
    };
    held(&rows(&c), &c);
    c.decls.iter_mut().for_each(|d| d.assumed = false);
    let said = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| held(&rows(&c), &c)));
    let said = *said
        .expect_err("it panics")
        .downcast::<String>()
        .expect("words");
    assert!(
        said.contains("with no body, and no report of this run says"),
        "{said}"
    );
}

// ------------------------------------------------------------------------------------------------ the cache

const LOW: &str = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\naxiom pub a : Two\n\npub proved : Two\nproved = tt\n\nmod _ (t : Two) where\n  axiom pub within : Id Two t t\n";
const MID: &str = "from Low use Two, a\n\npub b : Two\nb = a\n";
const BY_A_PATH: &str = "pub c : Low.Two\nc = Low.a\n";
const TOP: &str = "from Mid use b\nfrom Low use Two\n\npub d : Two\nd = b\n";
const ALL: [&str; 4] = ["Low", "Mid", "ByAPath", "Top"];

pub(super) struct Room(pub(super) std::path::PathBuf);

impl Room {
    pub(super) fn new(tag: &str) -> Room {
        let root = std::env::temp_dir().join(format!("antt-axioms-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        Room(root)
    }
}

impl Drop for Room {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub(super) fn run_over(
    texts: &[(&str, &str)],
    roots: &[&str],
    under: impl FnOnce(CheckOptions) -> CheckOptions + Send + 'static,
) -> LibraryChecked {
    let map: Map<String, String> = (texts.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
    // (every axiom of the texts is accepted, unless `under` says otherwise)
    let axioms = (texts.iter()).flat_map(|(module, text)| {
        let declared = text.lines().filter_map(|line| {
            let rest = line.trim_start().strip_prefix("axiom ")?;
            rest.split(' ').find(|word| *word != "pub")
        });
        declared.map(move |name| format!("{module}.{name}"))
    });
    let axioms = AcceptedAxioms::Only(axioms.collect());
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            axioms,
            ..CheckOptions::on(stack)
        };
        check_modules(&roots, &mut MemoryModules(map), under(opts)).expect("the session opens")
    })
}

fn texts() -> [(&'static str, &'static str); 4] {
    [
        ("Low", LOW),
        ("Mid", MID),
        ("ByAPath", BY_A_PATH),
        ("Top", TOP),
    ]
}

pub(super) fn over(
    dir: std::path::PathBuf,
    session_wanted: bool,
) -> impl FnOnce(CheckOptions) -> CheckOptions + Send {
    move |opts| CheckOptions {
        cache: Some(Cache { dir, threads: 0 }),
        session_wanted,
        ..opts
    }
}

/// What a caller goes by: the run's verdict, each module's, and the list.
fn said(c: &LibraryChecked) -> (Verdict, Vec<(String, Verdict)>, Vec<String>) {
    (
        Verdict::of_file(&[], None, &c.modules),
        (c.modules.iter().map(|m| (m.name.clone(), m.verdict()))).collect(),
        c.axioms().iter().map(|a| a.whole_name()).collect(),
    )
}

/// How many modules the run took from the cache and did not open: it left their files unopened, or did not visit them at all, because they stand as judged (`crate::judged`).
fn unopened(c: &LibraryChecked) -> usize {
    (c.modules.iter())
        .filter(|m| matches!(m.checked_file, CheckedFile::Held(how) if how.unopened()))
        .count()
}

/// THE test of the list. A second run elaborates nothing and opens nothing, and its verdict and its list are the first run's; so are those of a run
/// that loads everything, of a run with no cache, and of a run that finds the files in a directory below. A module that reaches the axiom by
/// a path alone is among them.
#[test]
fn a_warm_run_that_opens_nothing_has_the_cold_runs_verdict_and_list() {
    let room = Room::new("warm");
    let cold = run_over(&texts(), &ALL, over(room.0.join("c"), false));
    let first = said(&cold);
    assert_eq!(first.0, Verdict::AcceptedWithAxioms);
    assert_eq!(first.2, ["Low.a", "Low.within"]);
    let of = |m: &str| first.1.iter().find(|(n, _)| n == m).expect("reported").1;
    assert_eq!(of("Low"), Verdict::AcceptedWithAxioms);
    // (each rests on `Low.a`)
    assert_eq!(
        [of("Mid"), of("ByAPath"), of("Top")],
        [Verdict::AcceptedWithAxioms; 3]
    );
    let rests = |c: &LibraryChecked, m: &str, d: &str| {
        let m = c.module(m).expect("reported");
        (m.decls.iter().find(|r| r.name == d)).map(|r| r.depends_on_axioms.clone())
    };
    for (m, d) in [("Mid", "b"), ("ByAPath", "c"), ("Top", "d")] {
        assert_eq!(rests(&cold, m, d), Some(vec!["Low.a".to_string()]), "{m}");
    }
    // (with the record of what was judged, by which all stand, `Low` with its axioms too; and without it, where each file is judged and left unopened)
    for with_the_record in [true, false] {
        if !with_the_record {
            super::without_the_record(&room.0.join("c"));
        }
        let warm = run_over(&texts(), &ALL, over(room.0.join("c"), false));
        assert_eq!(unopened(&warm), 4, "PREMISE: nothing is opened");
        let stand = |m: &&crate::session::ModuleReport| {
            m.checked_file == CheckedFile::Held(Validity::StandsAsJudged)
        };
        let standing = warm.modules.iter().filter(stand).count();
        assert_eq!(standing, if with_the_record { 4 } else { 0 }, "PREMISE");
        assert!(
            warm.globals.lookup("Low.a").is_none()
                && crate::session::trust_but_for_idle_axioms(&warm.globals)
                    .assumed
                    .is_empty()
        );
        assert_eq!(said(&warm), first);
    }
    let loaded = run_over(&texts(), &ALL, over(room.0.join("c"), true));
    assert!(
        unopened(&loaded) == 0 && loaded.globals.lookup("Low.a").is_some(),
        "PREMISE"
    );
    assert_eq!(said(&loaded), first);
    assert_eq!(
        crate::session::trust_but_for_idle_axioms(&loaded.globals)
            .assumed
            .len(),
        2
    );
    assert_eq!(said(&run_over(&texts(), &ALL, |o| o)), first);
    // from below, as a host's copied files are
    let below = Below {
        dir: room.0.join("c"),
        modules: Default::default(),
        under: vec![String::new()],
        archive: None,
    };
    let own = room.0.join("own");
    let lower = run_over(&texts(), &ALL, move |opts| CheckOptions {
        cache_below: vec![below],
        ..over(own, false)(opts)
    });
    assert_eq!(unopened(&lower), 4, "PREMISE: nothing is opened");
    assert_eq!(said(&lower), first);
    // a run that is asked for the top alone reports what it reaches, and lists the same
    let top = run_over(&texts(), &["Top"], over(room.0.join("c"), false));
    assert_eq!((said(&top).0, said(&top).2), (first.0, first.2.clone()));
    assert_eq!(rested_on(&top), ["Low.a"]);
}

fn rested_on(c: &LibraryChecked) -> Vec<String> {
    (c.axioms_rested_on().iter().map(|a| a.whole_name())).collect()
}

/// What each module rests on, and what each of its axioms rests on, is the same on every road: made from source, left unopened, standing as judged, opened
/// late, loaded, with `--allow-holes` and without. A check counts what the modules that it was asked for rest on: `Free` imports `Mid` and rests on nothing.
#[test]
fn what_a_module_rests_on_is_the_same_on_every_road() {
    let texts = |top| {
        [
            ("Low", "axiom pub T : Type 0\n\naxiom pub idle : Type 0\n"),
            (
                "Mid",
                "axiom pub t : Low.T\n\npub data One : Type 0 where\n  it : One\n\npub n : One\nn = it\n\npub data D : Type 0 where\n  d : Low.T → D\n",
            ),
            ("Free", "pub m : Mid.One\nm = Mid.n\n"),
            ("Top", top),
        ]
    };
    let top = "pub u : Low.T\nu = Mid.t\n";
    let edited = "pub u : Low.T\nu = Mid.t\n\npub v : Low.T\nv = u\n";
    let told = |c: &LibraryChecked| -> Vec<String> {
        let of = |m: &crate::session::ModuleReport| {
