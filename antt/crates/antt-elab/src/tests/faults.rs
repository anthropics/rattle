// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the session does when an invariant of antt's own breaks while a declaration is being
//! elaborated (`session/words/runs.rs`, `TaskCx::task_or_bug`): that declaration is rejected, with an
//! `Internal` error, and the file goes on,
//! wherever in its elaboration the break happens.
//!
//! The breaks are made by `check_with_fault`, which exists only in this crate's test build.
//! A break in the core's run is raised by the session's host, at a look or at the kernel's door.

use crate::elab::error::ElabErrorKind as EK;
use crate::hash::Map;
use crate::session::{
    Cache, CheckOptions, Checked, Fault, FaultAt, MemoryModules, ModuleText, Modules, NoModules,
    Status, Verdict, check_file_with, check_file_with_fault, check_with, check_with_fault,
    with_planted_fault,
};

pub(super) const SRC: &str = "\
pub data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev pub same : Bool → Bool
same b = b

abbrev not : Bool → Bool
not true = false
not false = true

record Pair : Type 0 where
  fst : Bool
  snd : Bool

data Three : Type 0 where
  one : Three
  two : Three
  three : Three

mutual
  data E : Type 0 where
    e0 : E
    e1 : F → E
  data F : Type 0 where
    f0 : F
    f1 : E → F
abbrev mutual
  evenE : E → Bool
  evenE e0 = true
  evenE (e1 y) = oddF y
  oddF : F → Bool
  oddF f0 = false
  oddF (f1 x) = evenE x

abbrev uses : Bool
uses = same true

abbrev mk : Pair
mk = record { fst = true ; snd = false }

abbrev viaField : Pair → Bool
viaField p = p.fst

abbrev viaName : Pair → Bool
viaName p = Pair.snd p

open mk use fst

abbrev last : Bool
last = not (viaField mk)
";

fn run(fault: Option<(&str, FaultAt)>, record_info: bool) -> Checked {
    run_src(SRC, fault, record_info)
}

fn run_src(src: &'static str, fault: Option<(&str, FaultAt)>, record_info: bool) -> Checked {
    let fault = fault.map(|(declaration, at)| Fault {
        declaration: declaration.to_string(),
        at,
    });
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            record_info,
            for_a_report: true,
            ..CheckOptions::on(stack)
        };
        match fault {
            Some(f) => check_file_with_fault(src, opts, f),
            None => check_file_with(src, opts),
        }
    })
}

/// Declarations as (name, status, error kinds).
type Seen = Vec<(String, Status, Vec<String>)>;

/// Every declaration that is not admitted.
fn unadmitted(c: &Checked) -> Seen {
    (c.decls.iter())
        .filter(|d| d.status != Status::Admitted)
        .map(|d| {
            let kinds = d.errors.iter().map(|e| e.kind.name()).collect();
            (d.name.clone(), d.status, kinds)
        })
        .collect()
}

/// Every declaration's name, status and step counts, in file order.
fn figures(c: &Checked) -> Vec<(String, Status, String)> {
    (c.decls.iter())
        .map(|d| (d.name.clone(), d.status, format!("{:?}", d.steps)))
        .collect()
}

fn internal() -> Vec<String> {
    vec!["Internal".to_string()]
}

fn waits() -> Vec<String> {
    vec!["DependsOnUnadmitted".to_string()]
}

#[test]
fn without_a_fault_the_file_is_accepted() {
    let c = run(None, false);
    assert_eq!(unadmitted(&c), Vec::new());
    assert_eq!(c.verdict(), Verdict::Accepted);
    assert_eq!(
        super::internal::in_checked("the text", &c),
        Vec::<String>::new()
    );
}

/// A break in a declaration of an IMPORTED module, where the file does not use that declaration:
/// it is rejected there with an `Internal` error, the file's own declarations are admitted, and the
/// file's verdict is `rejected:elaborator-bug`. Alike for a module of the file's own library and
/// for a dependency's.
#[test]
fn a_break_in_an_imported_module_rejects_the_file() {
    /// `MemoryModules`, with every module marked as the library `dep`'s when `.1` says so.
    struct Marked(MemoryModules, bool);
    impl Modules for Marked {
        fn read(&mut self, name: &str) -> Result<ModuleText, String> {
            let library = self.1.then(|| "dep".to_string());
            let text = self.0.read(name)?;
            Ok(ModuleText { library, ..text })
        }
        fn children_given(&mut self, name: &str) -> Option<Vec<crate::session::Child>> {
            self.0.children_given(name)
        }
    }
    const FILE: &str = "from M use Bool, same\n\nabbrev pub own : Bool → Bool\nown b = same b\n";
    for of_a_dependency in [false, true] {
        let c = antt_terms::with_large_stack(move |stack| {
            let files = Map::from_iter([("M".to_string(), SRC.to_string())]);
            let opts = CheckOptions::on(stack);
            let fault = Fault {
                declaration: "not".to_string(),
                at: FaultAt::Body,
            };
            let mut resolve = Marked(MemoryModules(files), of_a_dependency);
            check_with_fault(FILE, crate::session::TEXT_MODULE, &mut resolve, opts, fault)
        });
        assert_eq!(unadmitted(&c), Vec::new(), "{of_a_dependency}");
        let [m] = &c.modules[..] else {
            panic!("{of_a_dependency}: one module, not {}", c.modules.len())
        };
        assert_eq!(m.library.is_some(), of_a_dependency);
        let broken: Vec<_> = (m.decls.iter())
            .filter(|d| d.status == Status::Rejected)
            .map(|d| (d.name.as_str(), d.antt_bug()))
            .collect();
        assert_eq!(broken, [("not", true)], "{of_a_dependency}");
        assert_eq!(
            c.verdict(),
            Verdict::RejectedElaboratorBug,
            "{of_a_dependency}"
        );
    }
}

/// A break at each place of a definition's elaboration, of a record's, a
/// mutual block's and an `open`'s: the declaration it happens in is rejected with one `Internal` error saying
/// so, its users are skipped, and every other declaration is admitted with exactly the steps it
/// takes when nothing breaks (nothing of the stopped task reaches a later one).
#[test]
fn a_break_rejects_its_declaration_and_the_file_goes_on() {
    let users_of_same = || {
        vec![
            ("same".to_string(), Status::Rejected, internal()),
            ("uses".to_string(), Status::Skipped, waits()),
        ]
    };
    let cases: Vec<(&str, FaultAt, Seen)> = vec![
        ("same", FaultAt::Signature, users_of_same()),
        ("same", FaultAt::Body, users_of_same()),
        (
            "not",
            FaultAt::Body,
            vec![
                ("not".into(), Status::Rejected, internal()),
                ("last".into(), Status::Skipped, waits()),
            ],
        ),
        (
            "Pair",
            FaultAt::Record,
            vec![
                ("Pair".into(), Status::Rejected, internal()),
                ("mk".into(), Status::Skipped, waits()),
                ("viaField".into(), Status::Skipped, waits()),
                ("viaName".into(), Status::Skipped, waits()),
                ("fst".into(), Status::Skipped, waits()),
                ("last".into(), Status::Skipped, waits()),
            ],
        ),
        // (a block's task is one: its error is reported on the block's first member)
        (
            "oddF",
            FaultAt::Signature,
            vec![
                ("evenE".into(), Status::Rejected, internal()),
                ("oddF".into(), Status::Rejected, Vec::new()),
            ],
        ),
        // (late in a block's task, when the members' shared context holds live values)
        (
            "evenE",
            FaultAt::Body,
            vec![
                ("evenE".into(), Status::Rejected, internal()),
                ("oddF".into(), Status::Rejected, Vec::new()),
            ],
        ),
        // (an `open` is reported under its first opened name; nothing is admitted by one)
        (
            "fst",
            FaultAt::Open,
            vec![("fst".into(), Status::Rejected, internal())],
        ),
    ];
    let clean = figures(&run(None, false));
    let mut told_where = 0;
    for (declaration, at, expected) in cases {
        let c = run(Some((declaration, at)), false);
        assert_eq!(unadmitted(&c), expected, "{declaration} at {at:?}");
        assert_eq!(
            c.verdict(),
            Verdict::RejectedElaboratorBug,
            "{declaration} at {at:?}"
        );
        let hit = c.decls.iter().find(|d| !d.errors.is_empty()).unwrap();
        let message = &hit.errors[0].message.finding();
        assert!(
            message.contains("internal error in antt")
                && message.contains("a test's fault")
                && message.contains("not the file"),
            "{declaration} at {at:?}: {message}"
        );
        assert_eq!(hit.errors[0].kind, EK::Internal);
        // where the elaborator was is a part of the message, for a host to write in its own way
        if message.contains("it was elaborating the text at ") {
            told_where += 1;
            let placed = hit.errors[0].words_placing(&|_| "HERE".into());
            assert!(
                placed.contains("(it was elaborating the text at HERE–HERE)"),
                "{declaration} at {at:?}: {placed}"
            );
        }
        for (now, then) in figures(&c).iter().zip(&clean) {
            if now.1 == Status::Admitted {
                assert_eq!(now, then, "{declaration} at {at:?}");
            }
        }
    }
    assert!(told_where > 0, "no case says where the elaborator was");
}

/// Who is to blame for each declaration that was not admitted (`DeclReport::blame`), after a break
/// and after a mistake in the file.
#[test]
fn blame_tells_antts_bug_from_what_waits_for_it_and_from_the_users_mistake() {
    use crate::session::Blame;
    let blamed = |c: &Checked| -> Vec<(String, Blame)> {
        (c.decls.iter())
            .filter(|d| d.blame() != Blame::Nobody)
            .map(|d| (d.name.clone(), d.blame()))
            .collect()
    };
    let c = run(Some(("same", FaultAt::Body)), false);
    assert_eq!(
        blamed(&c),
        [("same".into(), Blame::Antt), ("uses".into(), Blame::Others)]
    );
    // a block is refused whole: the member with no error of its own waits for the other
    let c = run(Some(("evenE", FaultAt::Body)), false);
    assert_eq!(
        blamed(&c),
        [
            ("evenE".into(), Blame::Antt),
            ("oddF".into(), Blame::Others)
        ]
    );
    const MISTAKE: &str = "\
data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev bad : Bool
bad = Bool

abbrev user : Bool
user = bad
";
    let c = run_src(MISTAKE, None, false);
    assert_eq!(
        blamed(&c),
        [("bad".into(), Blame::User), ("user".into(), Blame::Others)]
    );
}

/// A data declaration's break: the declaration alone is rejected.
#[test]
fn a_break_in_a_data_declaration() {
    let c = run(Some(("Three", FaultAt::Data)), false);
    assert_eq!(
        unadmitted(&c),
        vec![("Three".to_string(), Status::Rejected, internal())]
    );
    assert_eq!(c.verdict(), Verdict::RejectedElaboratorBug);
}

/// A break while a hole's normal form is computed for display moves no verdict: the goal is shown, with a note in place of its normal form,
/// and the declaration has an internal note.
#[test]
fn a_break_in_a_goals_normal_form_is_noted() {
    const HOLED: &str = "\
data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev T : Type 0
T = Bool

abbrev h : T
h = ?

abbrev other : Bool
other = ?

abbrev last : Bool
last = false
";
    for record_info in [false, true] {
        let base = run_src(HOLED, None, record_info);
        let hit = run_src(HOLED, Some(("h", FaultAt::NormalForm)), record_info);
        let h = hit.decls.iter().find(|d| d.name == "h").unwrap();
        assert_eq!(h.status, Status::HasHoles, "record_info={record_info}");
        assert_eq!(normal_form_notes(h), vec![h.span], "{:?}", h.notes);
        assert!(
            h.notes
                .iter()
                .any(|n| n.1.contains("for the hole at 9:5 was computed"))
        );
        assert_eq!(hit.caught.len(), 1);
        assert_eq!(h.goals.len(), 1, "its goal is still shown");
        let note = h.goals[0].normal_note.as_deref().unwrap_or("");
        assert!(note.contains("internal error of its own"), "{note}");
        // every other declaration is reported as without the break
        for (now, then) in hit.decls.iter().zip(&base.decls) {
            if now.name != "h" {
                assert_eq!(
                    (now.status, now.goals.len()),
                    (then.status, then.goals.len())
                );
            }
        }
        assert_eq!(hit.verdict(), Verdict::RejectedUser);
    }
    fn holes_allowed(stack: antt_terms::StackBudget) -> CheckOptions {
        CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        }
    }
    let base = antt_terms::with_large_stack(|stack| check_file_with(HOLED, holes_allowed(stack)));
    assert!(base.verdict().builds(), "{}", base.verdict().name());
    let hit = antt_terms::with_large_stack(|stack| {
        let fault = Fault {
            declaration: "h".to_string(),
            at: FaultAt::NormalForm,
        };
        check_file_with_fault(HOLED, holes_allowed(stack), fault)
    });
    assert_eq!((hit.verdict(), hit.caught.len()), (base.verdict(), 1));
}

/// A break that unwinds the task of a declaration with a hole is antt's, as it is with no hole: the hole that was met before it does not make
/// it the user's. With the flag and without it. (So it was before goals were kept at a stop, and no goal is reported here: this one is a guard.)
#[test]
fn a_break_that_unwinds_the_task_is_antts_with_a_hole_too() {
    const HOLED: &str = "\
data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev breaks : Bool
breaks = true

abbrev h : Bool
h = let x : Bool = ? in breaks
";
    for allow_holes in [false, true] {
        let fault = Some(("h", FaultAt::ALook));
        let hit = run_holes(HOLED, fault, false, allow_holes);
        let h = hit.decls.iter().find(|d| d.name == "h").unwrap();
        assert_eq!(h.status, Status::Rejected, "allow_holes={allow_holes}");
        let kinds: Vec<String> = h.errors.iter().map(|e| e.kind.name()).collect();
        assert_eq!(kinds, internal(), "allow_holes={allow_holes}");
        assert!(h.antt_bug(), "allow_holes={allow_holes}: {h:#?}");
        assert_eq!(
            hit.verdict(),
            Verdict::RejectedElaboratorBug,
            "allow_holes={allow_holes}"
        );
    }
}

/// A declaration that already has an error of the user's keeps it when a hole's normal form
/// breaks beside it, and gets a note that begins `internal:`; the verdict stays the user's.
#[test]
fn a_broken_normal_form_does_not_replace_a_users_own_error() {
    const BOTH: &str = "\
data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev T : Type 0
T = Bool

abbrev pick : T → Bool → Bool
pick x y = y

abbrev h : Bool
h = pick ? T
";
    let base = run_src(BOTH, None, false);
    let hit = run_src(BOTH, Some(("h", FaultAt::NormalForm)), false);
    let of = |c: &Checked| -> (Status, Vec<String>) {
        let d = c.decls.iter().find(|d| d.name == "h").unwrap();
        (d.status, d.errors.iter().map(|e| e.kind.name()).collect())
    };
    assert_eq!(of(&base), of(&hit), "the user's error stands");
    assert!(!of(&hit).1.iter().any(|k| k == "Internal"));
    let h = hit.decls.iter().find(|d| d.name == "h").unwrap();
    let noted = |n: &(crate::span::Span, String)| {
        crate::report::note_kind(&n.1) == Some("internal") && n.1.contains("normal form")
    };
    assert!(h.notes.iter().any(noted), "{:?}", h.notes);
    assert_eq!(hit.verdict(), Verdict::RejectedUser);
}

/// An internal error while a refusal's two sides are computed changes only that clause's words: no
/// note is added, and the rest of the report is the same.
#[test]
fn a_break_while_a_refusals_sides_are_computed_changes_its_words_alone() {
    const REFUSED: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Eq (A : Type 0) (x : A) : A → Type 0 where
  refl : Eq A x x

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev h : (n : ℕ) → Eq ℕ (plus n zero) n
h n = refl
";
    let of = |c: &Checked| c.decls.iter().find(|d| d.name == "h").unwrap().clone();
    let base = of(&run_src(REFUSED, None, false));
    let mut hit = of(&run_src(REFUSED, Some(("h", FaultAt::NormalForm)), false));
    let own = "this `refl` lands at index `plus n 0` (position 1) but";
    assert!(
        base.errors[0]
            .message
            .finding()
            .starts_with("computed as far as they go, the two indices are `plus n 0`"),
        "{}",
        base.errors[0].message.finding()
    );
    assert!(
        hit.errors[0].message.finding().starts_with(&format!(
            "what the two indices compute to is not shown, because one could not be computed (the constructor's: antt met an internal error of its own computing it): {own}"
        )),
        "{}",
        hit.errors[0].message.finding()
    );
    hit.errors[0].message = base.errors[0].message.clone();
    // (wall time is each run's own)
    hit.counters.elab_micros = base.counters.elab_micros;
    hit.counters.kernel_micros = base.counters.kernel_micros;
    assert_eq!(format!("{hit:?}"), format!("{base:?}"));
}

/// [`run_src`] with `--allow-holes` on or off.
fn run_holes(
    src: &'static str,
    fault: Option<(&str, FaultAt)>,
    record_info: bool,
    allow_holes: bool,
) -> Checked {
    let fault = fault.map(|(declaration, at)| Fault {
        declaration: declaration.to_string(),
        at,
    });
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            record_info,
            allow_holes,
            ..CheckOptions::on(stack)
        };
        match fault {
            Some(f) => check_file_with_fault(src, opts, f),
            None => check_file_with(src, opts),
        }
    })
}

/// The notes of a declaration's report that begin `internal:` and speak of a normal form.
fn normal_form_notes(d: &crate::session::DeclReport) -> Vec<crate::span::Span> {
    (d.notes.iter())
        .filter(|n| {
            crate::report::note_kind(&n.1) == Some("internal") && n.1.contains("normal form")
        })
        .map(|n| n.0)
        .collect()
}

/// A declaration with a hole AND implicit arguments left undetermined keeps those obligations
/// when the hole's normal form breaks: it passes under no flag, so it answers for the break
/// as it stands, and gets a note that begins `internal:`.
#[test]
fn a_broken_normal_form_keeps_a_declarations_undetermined_implicits() {
    const OPEN: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

data Tagged : Type 0 where
  tag : {n : ℕ} → IsZero n → Tagged

abbrev T : Type 0
T = ℕ

abbrev both : T → Tagged → ℕ
both x y = x

abbrev h : ℕ
h = both ? (tag _)

abbrev last : ℕ
last = zero
";
    for allow_holes in [false, true] {
        let base = run_holes(OPEN, None, false, allow_holes);
        let hit = run_holes(OPEN, Some(("h", FaultAt::NormalForm)), false, allow_holes);
        let of = |c: &Checked| {
            let d = c.decls.iter().find(|d| d.name == "h").unwrap();
            let kinds: Vec<String> = d.errors.iter().map(|e| e.kind.name()).collect();
            (
                d.status,
                d.obligations.len(),
                d.goals.len(),
                kinds,
                d.assumed,
            )
        };
        assert!(
            of(&base).1 > 0,
            "the program leaves an undetermined implicit on h"
        );
        assert_eq!(of(&hit), of(&base), "allow_holes={allow_holes}");
        assert_eq!(of(&hit).4, allow_holes);
        let h = hit.decls.iter().find(|d| d.name == "h").unwrap();
        assert_eq!(normal_form_notes(h).len(), 1, "{:?}", h.notes);
        assert_eq!(
            hit.verdict(),
            Verdict::RejectedUser,
            "allow_holes={allow_holes}"
        );
    }
}

/// In a `mutual` block the note on the break of a hole's normal form is listed with the member the hole lies in. When that member already has
/// an error of the user's, the note is listed in its report; beside
/// undetermined implicits nothing is replaced and the note goes to the first member with something open.
#[test]
fn a_broken_normal_form_in_a_mutual_block_stands_at_the_member_the_hole_lies_in() {
    const BLOCK: &str = "\
data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev T : Type 0
T = Bool

abbrev pick : T → Bool → Bool
pick x y = y

mutual
  data E : Type 0 where
    e0 : E
    e1 : F → E
  data F : Type 0 where
    f0 : F
    f1 : E → F
abbrev mutual
  evenE : E → Bool
  evenE e0 = true
  evenE (e1 y) = oddF y
  oddF : F → T
  oddF f0 = ?
  oddF (f1 x) = evenE x

abbrev after : Bool
after = evenE e0

abbrev last : Bool
last = false
";
    let decl = |c: &Checked, name: &str| -> crate::session::DeclReport {
        c.decls.iter().find(|d| d.name == name).unwrap().clone()
    };
    for (record_info, allow_holes) in [(false, false), (true, false), (false, true)] {
        let tag = format!("record_info={record_info} allow_holes={allow_holes}");
        // (the block's small tasks are named by its first member)
        let hit = run_holes(
            BLOCK,
            Some(("evenE", FaultAt::NormalForm)),
            record_info,
            allow_holes,
        );
        let (even, odd) = (decl(&hit, "evenE"), decl(&hit, "oddF"));
        assert_eq!(normal_form_notes(&odd).len(), 1, "{tag}: {:?}", odd.notes);
        assert!(normal_form_notes(&even).is_empty(), "{tag}");
        let base = run_holes(BLOCK, None, record_info, allow_holes);
        let of = |c: &Checked| {
            Vec::from_iter(c.decls.iter().map(|d| (d.status, d.assumed, d.goals.len())))
        };
        assert_eq!(
            (of(&hit), hit.verdict()),
            (of(&base), base.verdict()),
            "{tag}"
        );
    }
    // a user's own error in the member the hole lies in: kept, with the note in that report
    const BLOCK_WITH_AN_ERROR: &str = "\
data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev T : Type 0
T = Bool

abbrev pick : T → Bool → Bool
pick x y = y

mutual
  data E : Type 0 where
    e0 : E
    e1 : F → E
  data F : Type 0 where
    f0 : F
    f1 : E → F
abbrev mutual
  evenE : E → Bool
  evenE e0 = true
  evenE (e1 y) = oddF y
  oddF : F → Bool
  oddF f0 = pick ? T
  oddF (f1 x) = evenE x
";
    let base = run_holes(BLOCK_WITH_AN_ERROR, None, false, false);
    let hit = run_holes(
        BLOCK_WITH_AN_ERROR,
        Some(("evenE", FaultAt::NormalForm)),
        false,
        false,
    );
    for name in ["evenE", "oddF"] {
        let of = |c: &Checked| {
            let d = decl(c, name);
            let kinds: Vec<String> = d.errors.iter().map(|e| e.kind.name()).collect();
            (d.status, kinds)
        };
        assert_eq!(of(&hit), of(&base), "{name}: the user's error stands");
    }
    let (even, odd) = (decl(&hit, "evenE"), decl(&hit, "oddF"));
    assert!(normal_form_notes(&even).is_empty(), "{:?}", even.notes);
    assert_eq!(normal_form_notes(&odd).len(), 1, "{:?}", odd.notes);
    assert_eq!(hit.verdict(), Verdict::RejectedUser);
    // undetermined implicits in the first member, the hole in the second: nothing is replaced, and
    // the note is listed with the first member that has a goal or an obligation
    const BLOCK_WITH_AN_OBLIGATION: &str = "\
data Bool : Type 0 where
  true : Bool
  false : Bool

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

data Tagged : Type 0 where
  tag : {n : ℕ} → IsZero n → Tagged

abbrev T : Type 0
T = Bool

abbrev drop : Tagged → Bool → Bool
drop t b = b

mutual
  data E : Type 0 where
    e0 : E
    e1 : F → E
  data F : Type 0 where
    f0 : F
    f1 : E → F
abbrev mutual
  evenE : E → Bool
  evenE e0 = drop (tag _) true
  evenE (e1 y) = oddF y
  oddF : F → T
  oddF f0 = ?
  oddF (f1 x) = evenE x
";
    for allow_holes in [false, true] {
        let base = run_holes(BLOCK_WITH_AN_OBLIGATION, None, false, allow_holes);
        let fault = Some(("evenE", FaultAt::NormalForm));
        let hit = run_holes(BLOCK_WITH_AN_OBLIGATION, fault, false, allow_holes);
        assert!(
            !decl(&base, "evenE").obligations.is_empty(),
            "the program leaves them on evenE"
        );
        assert_eq!(decl(&base, "oddF").goals.len(), 1, "and the hole on oddF");
        for name in ["evenE", "oddF"] {
            let of = |c: &Checked| {
                let d = decl(c, name);
                let kinds: Vec<String> = d.errors.iter().map(|e| e.kind.name()).collect();
                (
                    d.status,
                    d.obligations.len(),
                    d.goals.len(),
                    kinds,
                    d.assumed,
                )
            };
            assert_eq!(of(&hit), of(&base), "{name} allow_holes={allow_holes}");
        }
        let (even, odd) = (decl(&hit, "evenE"), decl(&hit, "oddF"));
        assert_eq!(
            normal_form_notes(&even),
            vec![even.span],
            "{:?}",
            even.notes
        );
        assert!(normal_form_notes(&odd).is_empty(), "{:?}", odd.notes);
        assert_eq!(
            hit.verdict(),
            Verdict::RejectedUser,
            "allow_holes={allow_holes}"
        );
    }
}

/// A break only the editor's recording run meets does not decide the verdict: the declaration
/// (a single one, or a mutual block) is elaborated again without recording, admitted, and
/// carries a note saying why it shows no types. The same place leaves a plain check untouched.
#[test]
fn a_break_in_the_recording_run_is_retried_without_recording() {
    for declaration in ["same", "evenE"] {
        let c = run(Some((declaration, FaultAt::Recording)), true);
        assert_eq!(unadmitted(&c), Vec::new(), "{declaration}");
        assert_eq!(c.verdict(), Verdict::Accepted, "{declaration}");
        let d = c.decls.iter().find(|d| d.name == declaration).unwrap();
        let noted = |n: &(crate::span::Span, String)| {
            crate::report::note_kind(&n.1) == Some("internal")
                && n.1
                    .contains("stopped on an internal invariant of its own while recording them")
        };
        assert!(d.notes.iter().any(noted), "{declaration}: {:?}", d.notes);
        // (one line for the caught panic, one for its note)
        assert_eq!(super::internal::in_checked("the text", &c).len(), 2);
        let plain = run(None, false);
        let p = plain.decls.iter().find(|d| d.name == declaration).unwrap();
        assert_eq!(
            d.steps, p.steps,
            "{declaration}: the retry is the plain check's run"
        );
        let c = run(Some((declaration, FaultAt::Recording)), false);
        assert_eq!(unadmitted(&c), Vec::new(), "{declaration}");
    }
}

/// Every panic that the session caught is on its list, whatever became of the declaration: so a test can fail on "the list is not
/// empty" where the report shows nothing, or nothing that it looks at.
#[test]
fn what_was_caught_is_listed_whatever_became_of_the_declaration() {
    use crate::report::CaughtDuring as During;
    let listed = |c: &Checked| -> Vec<(String, During)> {
        (c.caught.iter().map(|x| (x.declaration.clone(), x.during))).collect()
    };
    for record_info in [false, true] {
        assert_eq!(
            listed(&run(None, record_info)),
            [],
            "record_info={record_info}"
        );
    }
    let admitted_all = |c: &Checked| unadmitted(c).is_empty() && c.verdict() == Verdict::Accepted;
    for (fault, record_info, accepted, expected) in [
        // the declaration's own run: it is refused
        (
            ("same", FaultAt::Body),
            false,
            false,
            vec![("same", During::ItsOwnRun)],
        ),
        // under the editor too
        (
            ("same", FaultAt::Body),
            true,
            false,
            vec![("same", During::ItsOwnRun)],
        ),
        // the recording run alone: the declaration is admitted, with a note
        (
            ("same", FaultAt::Recording),
            true,
            true,
            vec![("same", During::Recording)],
        ),
        (
            ("evenE", FaultAt::Recording),
            true,
            true,
            vec![("(mutual)", During::Recording)],
        ),
        // … and an `open` that is accepted has no report, so no note either: the list is all that tells of it
        (
            ("fst", FaultAt::Recording),
            true,
            true,
            vec![("fst", During::Recording)],
        ),
        (
            ("fst", FaultAt::Open),
            false,
            false,
            vec![("fst", During::ItsOwnRun)],
        ),
    ] {
        let c = run(Some(fault), record_info);
        let expected: Vec<(String, During)> = expected
            .into_iter()
            .map(|(n, d)| (n.to_string(), d))
            .collect();
        assert_eq!(listed(&c), expected, "{fault:?} record_info={record_info}");
        assert_eq!(
            admitted_all(&c),
            accepted,
            "{fault:?} record_info={record_info}: {:?}",
            unadmitted(&c)
        );
        assert!(
            c.caught
                .iter()
                .all(|x| x.what.contains("a test's fault at")),
            "{fault:?}: {:?}",
            c.caught
        );
    }
    // (of the accepted `open` the report says nothing at all: no `Internal` error, and no note that speaks of an internal error)
    let c = run(Some(("fst", FaultAt::Recording)), true);
    assert!(
        !c.decls.iter().any(|d| {
            d.errors.iter().any(|e| e.kind == EK::Internal)
                || d.notes.iter().any(|(_, n)| n.contains("internal"))
        }),
        "{:?}",
        c.decls
    );
    // (`in_checked` finds this firing by the list alone)
    assert_eq!(super::internal::in_checked("the text", &c).len(), 1);
}

/// [`what_was_caught_is_listed_whatever_became_of_the_declaration`], for the runs beside a declaration's own. But for a hole's
/// normal form and a trial run of the unfolding help they leave no note that begins `internal:` and no `Internal` error.
#[test]
fn what_was_caught_beside_a_declarations_own_run_is_listed() {
    use crate::report::CaughtDuring as During;
    let listed = |c: &Checked| -> Vec<(String, During)> {
        (c.caught.iter().map(|x| (x.declaration.clone(), x.during))).collect()
    };
    let of = |n: &str, d: During| (n.to_string(), d);
    let kinds = |c: &Checked, name: &str| -> Vec<String> {
        let d = c.decls.iter().find(|d| d.name == name).expect("reported");
        d.errors.iter().map(|e| e.kind.name()).collect()
    };
    // what a net that reads reports looks for: an `Internal` error, or a note that is marked `internal:`
    let unheard = |c: &Checked| {
        !c.decls.iter().any(|d| {
            d.errors.iter().any(|e| e.kind == EK::Internal)
                || (d.notes.iter()).any(|(_, n)| crate::report::note_kind(n) == Some("internal"))
        })
    };
    // what a side of a refused comparison comes to: the refusal keeps its kind, and only its words change
    const SIDES: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Eq (A : Type 0) (x : A) : A → Type 0 where\n  refl : Eq A x x\n\nabbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\nabbrev h : (n : ℕ) → Eq ℕ (plus n zero) n\nh n = refl\n";
    let (base, hit) = (
        run_src(SIDES, None, false),
        run_src(SIDES, Some(("h", FaultAt::NormalForm)), false),
    );
    assert_eq!(listed(&base), []);
    assert_eq!(kinds(&hit, "h"), kinds(&base, "h"));
    assert!(unheard(&hit), "{:?}", hit.decls);
    assert!(
        !listed(&hit).is_empty()
            && listed(&hit)
                .iter()
                .all(|x| *x == of("h", During::ASidesNormalForm)),
        "{:?}",
        hit.caught
    );
    // a hole's normal form
    const HOLE: &str = "data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nabbrev T : Type 0\nT = Bool\n\nabbrev h : T\nh = ?\n";
    assert_eq!(
        listed(&run_src(HOLE, Some(("h", FaultAt::NormalForm)), false)),
        [of("h", During::AHolesNormalForm)]
    );
    // (and its computed form, which is made first)
    assert_eq!(
        listed(&run_src(HOLE, Some(("h", FaultAt::ComputedForm)), false)),
        [of("h", During::AHolesNormalForm)]
    );
    // a trial run of the unfolding help: the declaration is refused as it would be; the help's outcome tells of the panic, and a note with
    // the mark
    const SEALED: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Eq (A : Type 0) (x : A) : A → Type 0 where\n  refl : Eq A x x\n\none : ℕ\none = suc zero\n\nt : Eq ℕ one (suc zero)\nt = refl\n";
    let (base, hit) = (
        run_src(SEALED, None, false),
        run_src(SEALED, Some(("t", FaultAt::Trial)), false),
    );
    let help = |c: &Checked| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("reported");
        t.unfolding_help.as_deref().map(|h| h.outcome.name())
    };
    assert_eq!((help(&base), listed(&base)), (Some("admitted"), Vec::new()));
    assert_eq!(kinds(&hit, "t"), kinds(&base, "t"));
    assert!(unheard(&base) && !unheard(&hit), "{:?}", hit.decls);
    assert_eq!(
        (help(&hit), listed(&hit)),
        (
            Some("not-known"),
            vec![of("t", During::ATrialOfTheUnfoldingHelp)]
        )
    );
    // (when the trial runs are over, what follows is no trial: a fault that fires in a trial alone does not fire in a later declaration)
    const THEN: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Eq (A : Type 0) (x : A) : A → Type 0 where\n  refl : Eq A x x\n\none : ℕ\none = suc zero\n\nt : Eq ℕ one (suc zero)\nt = refl\n\nu : ℕ\nu = zero\n";
    let hit = run_src(THEN, Some(("u", FaultAt::Trial)), false);
    assert_eq!((help(&hit), listed(&hit)), (Some("admitted"), Vec::new()));
}

/// The editor's road, on which types are recorded, hands the list out ([`antt_ide::Analysis::caught`]): so a panic in the run that
/// records is heard there, also of an `open` that is then accepted, of which the analysis says nothing else.
#[test]
fn what_was_caught_is_handed_out_on_the_editors_road() {
    use antt_ide::Analysis;
    let analyzed = |fault: Option<(&str, FaultAt)>| {
        let fault = fault.map(|(declaration, at)| Fault {
            declaration: declaration.to_string(),
            at,
        });
        super::with_large_stack(move |_| {
            let unlimited = antt_terms::StackBudget::UNLIMITED;
            let run = || crate::ide::analyze_path(super::scratch_path(), SRC, unlimited, None);
            match fault {
                None => run(),
                Some(fault) => with_planted_fault(fault, run),
            }
        })
    };
    let listed = |a: &crate::ide::SurfaceAnalysis| -> Vec<(String, String)> {
        (a.caught().into_iter().map(|c| (c.declaration, c.during))).collect()
    };
    let of = |d: &str, during: &str| vec![(d.to_string(), during.to_string())];
    let clean = analyzed(None);
    assert_eq!(listed(&clean), Vec::new());
    assert_eq!(
        listed(&analyzed(Some(("same", FaultAt::Recording)))),
        of("same", "recording")
    );
    let open = analyzed(Some(("fst", FaultAt::Recording)));
    assert_eq!(listed(&open), of("fst", "recording"));
    assert_eq!(open.diagnostics(), clean.diagnostics());
    // (each entry says in which module, and has the panic's words)
    let [entry] = &open.caught()[..] else {
        panic!("{:?}", open.caught())
    };
    assert!(
        !entry.module.is_empty() && entry.what.contains("a test's fault at Recording"),
        "{entry:?}"
    );
    let own = analyzed(Some(("same", FaultAt::Body)));
    assert_eq!(listed(&own), of("same", "its-own-run"));
}

/// An answer on fillings elaborates the file, and edited texts of it, several times. It hands out what all those runs caught.
#[test]
fn what_was_caught_is_handed_out_with_an_answer_on_fillings() {
    // (an omitted implicit argument, so that there is a blank to settle: for that, edited texts are elaborated)
    const TEXT: &str = "data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nabbrev same : Bool → Bool\nsame b = b\n\nabbrev idf : {A : Type 0} → A → A\nidf x = x\n\nabbrev uses : Bool\nuses = idf true\n";
    let asked = |fault: Option<Fault>| {
        antt_terms::with_large_stack(move |stack| {
            let run = || {
                crate::fillings::answer(&crate::fillings::Request {
                    path: super::scratch_path(),
                    text: TEXT,
                    at: None,
                    limits: antt_terms::store::Limits::on(stack),
                    natives: Default::default(),
                    cache: None,
                    rounds: crate::fillings::ROUNDS,
                })
            };
            match fault {
                None => run(),
                Some(fault) => with_planted_fault(fault, run),
            }
        })
    };
    let clean = asked(None);
    assert_eq!(clean.caught, Vec::new());
    assert!(
        clean.elaborations >= 2 && !clean.fillings.is_empty(),
        "{clean:?}"
    );
    let a = asked(Some(Fault {
        declaration: "same".to_string(),
        at: FaultAt::Body,
    }));
    assert!(a.elaborations >= 2, "{a:?}");
    assert_eq!(
        a.caught.len() as u32,
        a.elaborations,
        "one in each elaboration: {:?}",
        a.caught
    );
    assert!(
        a.caught
            .iter()
            .all(|(module, c)| !module.is_empty() && c.declaration == "same"),
        "{:?}",
        a.caught
    );
}

/// The built-in modules are elaborated in every run, and have no report that could hand a list out. So a break there refuses the session.
#[test]
fn what_was_caught_in_the_built_ins_refuses_the_session() {
    for name in ["PathP", "subst"] {
        let c = antt_terms::with_large_stack(move |stack| {
            let once = Fault {
                declaration: name.to_string(),
                at: FaultAt::Body,
            };
            let text = "data One : Type 0 where\n  one : One\n";
            with_planted_fault(once, || check_file_with(text, CheckOptions::on(stack)))
        });
        let stopped = c
            .stopped
            .as_ref()
            .unwrap_or_else(|| panic!("{name}: the session went on"));
        assert_eq!(stopped.kind, EK::Internal, "{name}");
        let said = stopped.message.finding();
        let wanted = format!("`{name}`: internal error in antt");
        assert!(said.contains(&wanted), "{name}: {said}");
        // (as data: the clause that says why is no data yet, and is what the words quote in brackets)
        let Some(crate::matter::Matter::Internal(finding)) = stopped.message.matter() else {
            panic!("{name}: {said}")
        };
        let crate::matter::internal::Finding::PreludeFailedToElaborate { why } = &**finding else {
            panic!("{name}: {finding:?}")
        };
        assert_eq!(why.what(), crate::matter::Outstanding::WhyThePreludeFailed);
        let [crate::message::Part::Unsorted(why)] = why.parts() else {
            panic!("{name}: {why:?}")
        };
        assert!(why.contains(&wanted), "{name}: {why}");
        assert_eq!(
            said,
            format!(
                "internal error: the built-in prelude failed to elaborate ({why}); please report this"
            ),
            "{name}"
        );
        assert!(c.decls.is_empty(), "{name}");
    }
}

/// An imported module's list is in its report, and [`Checked::all_caught`] has every module's, each with the module's name.
#[test]
fn what_was_caught_in_an_imported_module_is_in_its_report() {
    use crate::report::CaughtDuring as During;
    let modules: Map<String, String> = [
        ("L", "pub mod A\n"),
        ("L.A", "pub data Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nabbrev pub same : Bool → Bool\nsame b = b\n\nabbrev pub other : Bool\nother = true\n"),
    ]
    .into_iter()
    .map(|(n, s)| (n.to_string(), s.to_string()))
    .collect();
    let c = antt_terms::with_large_stack(move |stack| {
        check_with_fault(
            "from L.A use Bool, other\n\nabbrev mine : Bool\nmine = other\n",
            "M",
            &mut MemoryModules(modules),
            CheckOptions::on(stack),
            Fault {
                declaration: "same".to_string(),
                at: FaultAt::Body,
            },
        )
    });
    assert_eq!(c.caught, []);
    let a = c
        .modules
        .iter()
        .find(|m| m.name == "L.A")
        .expect("reported");
    assert_eq!(a.caught.len(), 1, "{:?}", a.caught);
    let all: Vec<(&str, &str, During)> = (c.all_caught().into_iter())
        .map(|(module, x)| (module, x.declaration.as_str(), x.during))
        .collect();
    assert_eq!(all, [("L.A", "same", During::ItsOwnRun)]);
}

/// `antt report` tells the places apart at which a panic is caught.
#[test]
fn each_place_of_a_catch_has_a_name_of_its_own() {
    use crate::report::CaughtDuring;
    let names: std::collections::BTreeSet<&str> =
        CaughtDuring::ALL.iter().map(|d| d.name()).collect();
    assert_eq!(names.len(), CaughtDuring::ALL.len());
}

/// Whoever catches a panic and goes on puts it on the session's list (`TaskCx::caught`). These are the places in this crate's sources,
/// the folder of tests apart, where one is caught, counted by file. In `session/refining.rs`, `session/words/runs.rs` and `session/words/shown.rs` all go on, and push
/// (round a run, and round its telling; `TaskCx::task_or_bug`; `Caught::reads`; `TaskCx::normal_forms` twice, for a goal's computed form and for a normal form; `TaskCx::normal_form_asked`; `TaskCx::for_a_list`, through its callers); two say what to do about the cache and raise the panic again, which ends the run
/// (the loading of a checked file in `session/files.rs`, the installing of a record in `session/groups.rs`); two stand in the tests of `session/rests.rs`. Those of `session/entry.rs` go on, and
/// push (`Entry::printing`; `Entry::print_what_was_kept`, round the scope checker's reading of the print). Those of `by_need.rs` and `artifact.rs` are of the second kind: they stand round
/// the loading of some items of a checked file, or of a part, and round the entering of its rows, say what the loading of a whole one says, and raise the panic again. The first of `carried.rs` leaves it to be met again in `by_need.rs`; the second
/// raises it again when the value is asked for; before that only a refusal ends the writing of parts. That of `session/fetched.rs` raises it again when the value is taken. Those of `values` hand it to whoever asked for the task. That of `session/kernel.rs` leaves a core text's refusal without words, and nothing is cached there; that of `long.rs` leaves a print without `let`s. Those of the other three files stand in their own tests. Those of `session/walks.rs` carry a job's panic to the loop, which raises it again at the module's turn. That of `session/held.rs` carries it to the caller, which raises it again, or for a later text opens a new session. A NEW CATCH fails this test: say here which kind it is, and if it goes on, have it push.
#[test]
fn every_catch_of_a_panic_in_this_crate_is_known() {
    fn sources(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).expect("a source folder") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                // (the tests catch what they like)
                if path.file_name().is_some_and(|n| n != "tests") {
                    sources(&path, out);
                }
            } else if path.extension().is_some_and(|e| e == "rs") {
                out.push(path);
            }
        }
    }
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    sources(&src, &mut files);
    files.sort();
    let catches: Vec<(String, usize)> = (files.iter())
        .filter_map(|f| {
            let n = (std::fs::read_to_string(f).expect("a source file"))
                .matches("catch_unwind(")
                .count();
            let name = f
                .strip_prefix(&src)
                .expect("under src")
                .display()
                .to_string();
            (n > 0).then_some((name, n))
        })
        .collect();
    let known = [
        ("artifact.rs", 1),
        ("by_need.rs", 4),
        ("carried.rs", 2),
        ("evacuate.rs", 3),
        ("long.rs", 1),
        ("project.rs", 1),
        ("session/ahead.rs", 2),
        ("session/entry.rs", 2),
        ("session/fetched.rs", 1),
        ("session/files.rs", 1),
        ("session/groups.rs", 1),
        ("session/held.rs", 1),
        ("session/kernel.rs", 1),
        ("session/refining.rs", 2),
        ("session/rests.rs", 2),
        ("session/walks.rs", 1),
        ("session/words/runs.rs", 1),
        ("session/words/shown.rs", 5),
        ("values/heads.rs", 1),
        ("values.rs", 1),
    ];
    assert_eq!(catches, known.map(|(file, n)| (file.to_string(), n)));
}

/// No verdict depends on whether an editor is watching: every break gives the same declarations
/// unadmitted, with the same error kinds and the same verdict, with and without recording.
#[test]
fn a_break_reads_the_same_under_the_editor() {
    for fault in [
        ("same", FaultAt::Signature),
        ("same", FaultAt::Body),
        ("not", FaultAt::Body),
        ("Pair", FaultAt::Record),
        ("Three", FaultAt::Data),
        ("E", FaultAt::Data),
        ("oddF", FaultAt::Signature),
        ("evenE", FaultAt::Body),
        ("fst", FaultAt::Open),
    ] {
        let (plain, editor) = (run(Some(fault), false), run(Some(fault), true));
        assert_eq!(unadmitted(&plain), unadmitted(&editor), "{fault:?}");
        assert_eq!(plain.verdict(), editor.verdict(), "{fault:?}");
        // (and `in_checked`, which the tests over many texts call, reports the break)
        for c in [&plain, &editor] {
            assert!(
                !super::internal::in_checked("the text", c).is_empty(),
                "{fault:?}"
            );
        }
    }
}

/// A mutual block reads the same under the editor at every step limit: recording takes none of its steps.
#[test]
fn a_mutual_block_reads_the_same_under_the_editor_at_every_step_limit() {
    antt_terms::with_large_stack(|stack| {
        let numeral = format!("{}zero{}", "suc (".repeat(400), ")".repeat(400));
        for body in [format!("let h : ℕ = ? in {numeral}"), numeral.clone()] {
            let src = format!(
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nmutual\n  data E : Type 0 where\n    e0 : E\n    e1 : F → E\n  data F : Type 0 where\n    f0 : F\n    f1 : E → F\nabbrev mutual\n  g : E → ℕ\n  g e0 = {body}\n  g (e1 y) = h y\n  h : F → ℕ\n  h f0 = zero\n  h (f1 x) = g x\nabbrev after : ℕ\nafter = zero\n"
            );
            let check = |record_info: bool, max_steps: u64| {
                check_file_with(
                    &src,
                    CheckOptions {
                        record_info,
                        ..CheckOptions::under(
                            antt_terms::store::Limits::on(stack).with_max_steps(max_steps),
                        )
                    },
                )
            };
            let of = |c: &Checked| {
                let d = c.decls.iter().find(|d| d.name == "g").expect("g");
                (d.status, d.steps.elaboration)
            };
            let seen = |c: &Checked| -> Seen {
                (c.decls.iter())
                    .map(|d| {
                        let kinds = d.errors.iter().map(|e| e.kind.name()).collect();
                        (d.name.clone(), d.status, kinds)
                    })
                    .collect()
            };
            let (s0, plain) = of(&check(false, u64::MAX));
            let (s1, recorded) = of(&check(true, u64::MAX));
            assert_eq!(s0, s1);
            assert_eq!(recorded, plain);
            for limit in [plain / 2, plain - 1, plain, plain + 1] {
                let (p, e) = (check(false, limit), check(true, limit));
                assert_eq!(seen(&p), seen(&e), "limit {limit}");
                assert_eq!(p.verdict(), e.verdict(), "limit {limit}");
            }
        }
    })
}

/// With a cache directory and the file a named module, so that its record pack is written: a
/// run with a break writes nothing for the stopped group, and a second run over the same cache,
/// with no break, elaborates that group afresh, is accepted, and agrees with a run over a fresh
/// cache in every status and step count.
#[test]
fn a_second_run_over_the_cache_of_a_run_with_a_break() {
    let root = std::env::temp_dir().join(format!("antt-faults-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let run_at = |cache: &str, fault: Option<(&str, FaultAt)>| -> Checked {
        let dir = root.join(cache);
        let fault = fault.map(|(declaration, at)| Fault {
            declaration: declaration.to_string(),
            at,
        });
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let module = "M";
            match fault {
                Some(f) => check_with_fault(SRC, module, &mut NoModules, opts, f),
                None => check_with(SRC, module, &mut NoModules, opts),
            }
        })
    };
    let reference = run_at("fresh", None);
    assert_eq!(reference.verdict(), Verdict::Accepted);
    let faults = [
        ("not", FaultAt::Body),
        ("Pair", FaultAt::Record),
        ("Three", FaultAt::Data),
        ("oddF", FaultAt::Signature),
    ];
    for (k, fault) in faults.into_iter().enumerate() {
        let cache = format!("c{k}");
        let first = run_at(&cache, Some(fault));
        assert_eq!(first.verdict(), Verdict::RejectedElaboratorBug, "{fault:?}");
        let second = run_at(&cache, None);
        assert_eq!(second.verdict(), Verdict::Accepted, "{fault:?}");
        assert_eq!(figures(&second), figures(&reference), "{fault:?}");
        for d in &second.decls {
            let before = first.decls.iter().find(|b| b.name == d.name);
            assert!(
                before.is_some_and(|b| b.status == Status::Admitted) || !d.reused,
                "{fault:?}: {} was not admitted in the first run and is reused in the second",
                d.name
            );
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// After [`SRC`].
const IN_A_BLOCK: &str = "\nabbrev breaks : Type 0\nbreaks = Bool\n\nmod _ (b : breaks) where\n  abbrev within : Bool\n  within = b\n";

/// A panic in the header of a block refuses the declaration, and the list tells of it.
#[test]
fn a_break_in_a_header_refuses_the_declaration() {
    use crate::report::CaughtDuring as During;
    let c = antt_terms::with_large_stack(|stack| {
        let once = Fault {
            declaration: "within".to_string(),
            at: FaultAt::Once,
        };
        with_planted_fault(once, || {
            check_file_with(&format!("{SRC}{IN_A_BLOCK}"), CheckOptions::on(stack))
        })
    });
    assert_eq!(c.verdict(), Verdict::RejectedElaboratorBug);
    let listed: Vec<(&str, During)> =
        (c.caught.iter().map(|x| (x.declaration.as_str(), x.during))).collect();
    assert_eq!(listed, [("within", During::ItsOwnRun)]);
}

/// A module in which a bug was caught gets no records and no checked file.
/// Nor one that is admitted after a stop at a limit that no file states.
#[test]
fn what_is_admitted_after_a_dropped_run_is_not_cached() {
    use crate::elab::error::Limit;
    use crate::session::ModuleOrigin;
    let root = std::env::temp_dir().join(format!("antt-dropped-run-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    // how `L.A` came in, and which of its declarations were elaborated
    let run = |cache: &str, stops: &'static str, at: FaultAt| {
        let dir = root.join(cache);
        antt_terms::with_large_stack(move |stack| {
            let a = format!(
                "{SRC}{IN_A_BLOCK}\nshut : Bool → Bool\nshut b = let x : breaks = b in x\n"
            );
            let modules = [("L", "pub mod A\n"), ("L.A", &*a)];
            let modules = modules.map(|(name, text)| (name.to_string(), text.to_string()));
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            crate::session::ahead::HELPERS.set((stops == "shut").then_some(0));
            let limit = (stops == "shut" && at == FaultAt::Recording).then_some(Limit::Stack);
            crate::session::ahead::STOPPED_ONCE.set(limit);
            let once = Fault {
                declaration: stops.to_string(),
                at,
            };
            let c = with_planted_fault(once, || {
                let text = "from L.A use Bool\n\nabbrev mine : Type 0\nmine = Bool\n";
                let mut modules = MemoryModules(modules.into_iter().collect());
                check_with(text, "M", &mut modules, opts)
            });
            let breaks = matches!(
                (stops, at),
                ("within", FaultAt::Once) | ("shut", FaultAt::ALook)
            );
            assert_eq!(c.verdict() == Verdict::Accepted, !breaks);
            let a = (c.modules.iter().find(|m| m.name == "L.A")).expect("its report");
            assert!(a.caught.iter().all(|it| it.declaration == stops));
            if (stops, at) == ("within", FaultAt::Holding) {
                assert_eq!(a.caught[0].during.name(), "holding-what-was-filled-in");
            }
            let made = a.decls.iter().filter(|d| !d.reused).map(|d| d.name.clone());
            (a.origin.clone(), a.caught.len(), made.collect::<Vec<_>>())
        })
    };
    let (origin, caught, _) = run("whole", "nothing", FaultAt::Once);
    assert_eq!((origin, caught), (ModuleOrigin::SourceCached, 0));
    for (cache, stops, at, bugs) in [
        // (a body that broke on another thread is checked again in place)
        ("promised", "shut", FaultAt::Once, 1),
        ("within", "within", FaultAt::Holding, 1),
        ("shut", "shut", FaultAt::Holding, 1),
        ("a-bug", "within", FaultAt::Once, 1),
        ("there-too", "shut", FaultAt::ALook, 1),
        // (nothing is recorded, so nothing breaks)
        ("a-limit", "shut", FaultAt::Recording, 0),
    ] {
        let (origin, caught, _) = run(cache, stops, at);
        assert!(matches!(origin, ModuleOrigin::SourceOnly(_)), "{origin:?}");
        assert_eq!(caught, bugs);
        let (origin, caught, made) = run(cache, "nothing", at);
        assert_eq!((origin, caught), (ModuleOrigin::SourceCached, 0));
        assert!(made.contains(&stops.to_string()), "{made:?}");
        assert_eq!(made.contains(&"not".to_string()), bugs > 0, "{made:?}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// After a stop on steps it is cached. The second run of `t` guesses and passes its ceiling, in the declaration's task or in a call's; the third admits it.
#[test]
fn what_is_admitted_after_a_stop_on_steps_is_cached() {
    use crate::session::ModuleOrigin;
    const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Bool : Type 0 where
  true false : Bool
data List : Type 0 where
  nil : List
  cons : ℕ → List → List
data Tag (A : Type 0) (a : A) : Type 0 where
  tag : Tag A a
abbrev length : List → ℕ
length nil = zero
length (cons x xs) = suc (length xs)
abbrev and : Bool → Bool → Bool
and true b = b
and false b = false
abbrev not : Bool → Bool
not true = false
not false = true
abbrev even : ℕ → Bool
even zero = true
even (suc n) = not (even n)
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))
abbrev big : ℕ
big = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))))))

same : (l : List) → Tag ℕ (length l) → ℕ
same l t = zero
left : (a b : Bool) → Tag Bool (and a b) → ℕ
left a b t = zero
dear : Tag Bool true → ℕ
dear t = zero

data Box (A : Type 0) : Type 0 where
  box : A → Box A

pick : (a : Bool) → Box (Tag Bool a) → ℕ
pick a k = zero

t : (xs : List) (x y w c : Bool) → Path Bool x w → Tag ℕ (length xs) → Tag Bool (and x y) → Tag Bool w → Tag Bool (even big) → ℕ
t xs x y w c e tl h tw d =
  let a : Bool = _ in
  let b : Bool = _ in
  let u : ℕ = same _ tl in
  let s : ℕ = left a b h in
  let v : ℕ = pick a (elim c [ true ↦ box (rw e tw) | false ↦ box (rw e tw) ]) in
  let e1 : Id Bool a x = refl in
  let e2 : Id Bool b y = refl in
";
    let root = std::env::temp_dir().join(format!("antt-stop-on-steps-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let origin = |cache: &str, last: &str| {
        let (dir, text) = (root.join(cache), format!("{TEXT}  {last}\n"));
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let modules = [("L".into(), "pub mod A\n".into()), ("L.A".into(), text)];
            let mut modules = MemoryModules(modules.into_iter().collect());
            let c = check_with("from L.A use Bool\n", "M", &mut modules, opts);
            assert_eq!(c.verdict(), Verdict::Accepted);
            let a = (c.modules.iter().find(|m| m.name == "L.A")).expect("its report");
            a.origin.clone()
        })
    };
    for (cache, last) in [
        ("here", "let z : ℕ = dear d in suc z"),
        ("call", "let z : Tag Bool true = search in zero"),
    ] {
        assert_eq!(origin(cache, last), ModuleOrigin::SourceCached);
        let then = origin(cache, last);
        assert!(matches!(then, ModuleOrigin::Artifact { .. }), "{then:?}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// An auxiliary definition's line that is too deep to print costs the report that line alone. What the
/// line says is in no record: the next run over the same cache installs the group and prints the line whole.
/// (No text is known that is admitted and then too deep to print on the same budget, so a fault makes the budget small for these lines alone.)
#[test]
fn a_group_with_a_line_too_deep_to_print_is_admitted_and_recorded() {
    // (`N` has a third constructor, without which `g`'s body would be shown in digits)
    // (and a term of more than 4,096 nodes is not printed)
    const LEVELS: usize = 4_000;
    let deep = format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\n  other : N\n\n\
         abbrev f : N\nf = g\n  where\n    g : N\n    g = {}z{}\n\nabbrev plain : N\nplain = z\n",
        "s (".repeat(LEVELS),
        ")".repeat(LEVELS)
    );
    let root = std::env::temp_dir().join(format!("antt-deep-line-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    // of `N`, `f` and `plain`: whether it came from a record; then the lines of `f`'s one auxiliary
    let run = |faulted: bool| {
        let (dir, deep) = (root.clone(), deep.clone());
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                for_a_report: true,
                ..CheckOptions::on(stack)
            };
            let fault = Fault {
                declaration: (if faulted { "M.f.@where.g" } else { "nothing" }).to_string(),
                at: FaultAt::AuxiliaryLines,
            };
            let c = check_with_fault(&deep, "M", &mut NoModules, opts, fault);
            assert_eq!(c.verdict(), Verdict::Accepted);
            let [_, f, _] = c.decls.as_slice() else {
                panic!("three declarations")
            };
            let [g] = f.auxiliary.as_slice() else {
                panic!("one auxiliary definition: {:?}", f.auxiliary)
            };
            let felt: Vec<bool> = c.group_records.iter().map(|g| g.felt_the_limit).collect();
            let reused: Vec<bool> = c.decls.iter().map(|d| d.reused).collect();
            (reused, felt, g.ty.clone(), g.body.clone())
        })
    };
    let (reused, felt, ty, body) = run(true);
    assert_eq!((reused, felt), (vec![false; 3], vec![false; 3]));
    assert_eq!((&*ty, &*body), ("N", antt_text::session::TOO_DEEP));
    let (reused, felt, ty, body) = run(false);
    assert_eq!((reused, felt), (vec![true; 3], vec![false; 3]));
    assert!(ty == "N" && body.len() > LEVELS * 3, "{ty}");
    let _ = std::fs::remove_dir_all(&root);
}

/// The report could show only the beginning of a large auxiliary definition, so it is not printed.
#[test]
fn a_large_auxiliary_definition_is_not_printed() {
    let text = format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\n  other : N\n\n\
         abbrev f : N\nf = g\n  where\n    g : N\n    g = {}z{}\n",
        "s (".repeat(20_000),
        ")".repeat(20_000)
    );
    antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(&text, stack);
        let body = &c.decls.last().expect("declared").auxiliary[0].body;
        assert!(body.starts_with("(not printed: it has more than"), "{body}");
    });
}

/// A panic while a record's items are loaded ends the run. The module's pack file is deleted
/// first, so the next run over the same cache installs nothing, elaborates every group and agrees
/// with a run over a fresh cache.
#[test]
fn a_panic_while_a_record_is_installed_takes_the_pack_file_with_it() {
    let root = std::env::temp_dir().join(format!("antt-faults-install-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let run = |fault: Option<Fault>| -> Checked {
        let dir = root.join("cache");
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let module = "M";
            match fault {
                Some(f) => check_with_fault(SRC, module, &mut NoModules, opts, f),
                None => check_with(SRC, module, &mut NoModules, opts),
            }
        })
    };
    let packs = || -> usize {
        (std::fs::read_dir(root.join("cache/records"))
            .expect("the packs")
            .flatten())
        .filter(|e| e.file_name().to_string_lossy().ends_with(".decls.oantt"))
        .count()
    };
    let first = run(None);
    assert_eq!(first.verdict(), Verdict::Accepted);
    assert_eq!(packs(), 1);
    let fault = Fault {
        declaration: "not".to_string(),
        at: FaultAt::Install,
    };
    let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(Some(fault))));
    assert!(ended.is_err(), "the panic ends the run");
    assert_eq!(packs(), 0);
    let next = run(None);
    assert_eq!(next.verdict(), Verdict::Accepted);
    assert!(next.decls.iter().all(|d| !d.reused));
    assert_eq!(figures(&next), figures(&first));
    let _ = std::fs::remove_dir_all(&root);
}

/// Where the cache's writer and reader disagree about a declaration's record, the declaration is admitted as ever and nothing of it is
/// cached. That is a bug of antt's, so it stands on the list of what the session caught, under a kind of its own. (It was told on
/// standard error alone, which a test that reads reports does not hear.)
#[test]
fn a_record_that_is_not_read_back_is_on_the_list_of_what_was_caught() {
    use crate::report::{Caught, CaughtDuring};
    const SRC: &str =
        "data B : Type 0 where\n  t f : B\n\nabbrev not : B → B\nnot t = f\nnot f = t\n";
    let root = std::env::temp_dir().join(format!("antt-not-read-back-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let run = |fault: Option<Fault>| {
        let dir = root.join("cache");
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            match fault {
                Some(f) => check_with_fault(SRC, "M", &mut NoModules, opts, f),
                None => check_with(SRC, "M", &mut NoModules, opts),
            }
        })
    };
    let faulted = run(Some(Fault {
        declaration: "not".to_string(),
        at: FaultAt::RecordNotReadBack,
    }));
    assert_eq!(faulted.verdict(), Verdict::Accepted);
    assert_eq!(
        faulted.caught,
        [Caught {
            declaration: "not".to_string(),
            during: CaughtDuring::ReadingBackWhatTheCacheWrote,
            what: "a test's fault".to_string(),
        }]
    );
    // the next run has the other declaration's record, and elaborates this one again; nothing is caught
    let next = run(None);
    assert_eq!(next.verdict(), Verdict::Accepted);
    let reused = |name: &str| {
        (next.decls.iter().find(|d| d.name == name))
            .expect(name)
            .reused
    };
    assert_eq!((reused("B"), reused("not")), (true, false));
    assert!(next.caught.is_empty(), "{:?}", next.caught);
    let _ = std::fs::remove_dir_all(&root);
}

/// A module that a bug in antt stops is not the user's to mend, and neither is what stops for want of it: the module that imports it, and
/// the file that imports that one, each stop at their `use` line with an error of the kind `Internal`, and the verdict blames antt. So a
/// gate that goes by the verdict or the exit status hears of the bug. Where another line of the file leads to no module at all, that is
/// the user's to mend, and outranks it.
#[test]
fn a_stop_on_a_bug_of_antts_is_not_the_users() {
    let run = |entry: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let low = "pub data B : Type 0 where\n  t f : B\n".to_string();
            let mid = "from Low use B, t\n\nabbrev pub a : B\na = t\n".to_string();
            let texts = [("Low".to_string(), low), ("Mid".to_string(), mid)];
            let mut modules = MemoryModules(Map::from_iter(texts));
            crate::session::HEADER_TAKEN_FOR_ANOTHER.set(Some("Low".to_string()));
            let c = check_with(entry, "M", &mut modules, CheckOptions::on(stack));
            crate::session::HEADER_TAKEN_FOR_ANOTHER.set(None);
            c
        })
    };
    let c = run("from Mid use a\n\nabbrev b : Type 0\nb = Type 0\n");
    let stop_of = |name: &str| {
        let m = c.modules.iter().find(|m| m.name == name).expect(name);
        m.stopped.clone().expect("stopped")
    };
    assert_eq!(stop_of("Low").kind, EK::Internal);
    assert_eq!(
        super::matter_session::matter_of(&stop_of("Low")),
        r#"{"code":"header-read-before-parsing-is-not-that-of-the-parsed-text","module":{"spelled":"Low","whole":"Low"}}"#
    );
    let mid = stop_of("Mid");
    assert_eq!(mid.kind, EK::Internal);
    assert!(
        (mid.words()).contains("module `Low`: could not be checked, because of a bug in antt ("),
        "{}",
        mid.words()
    );
    let own = c.stopped.as_ref().expect("stopped");
    assert_eq!(own.kind, EK::Internal);
    let rests = "module `Mid`: rests on module `Low`, which could not be checked, because of a bug in antt (";
    assert!(own.words().contains(rests), "{}", own.words());
    // (Each quotes what stopped the module at the bottom, once, and holds it as data: by either a host tells which stops only follow from another.)
    for follows in [&mid, own] {
        let low = stop_of("Low");
        assert!(
            follows.words().contains(&*low.words()),
            "{}",
            follows.words()
        );
        let [crate::message::Part::ImportRefused(refused)] = follows.message.found() else {
            panic!("one part: {:?}", follows.message)
        };
        let crate::message::WhyNot::Stopped { bottom, .. } = &refused.why else {
            panic!("a stopped import: {refused:?}")
        };
        assert_eq!((bottom.module(), &bottom.error().kind), ("Low", &low.kind));
    }
    assert_eq!(c.verdict(), Verdict::RejectedElaboratorBug);
    // another line that leads nowhere
    let c = run("from Mid use a\nfrom Nowhere use x\n");
    let own = c.stopped.as_ref().expect("stopped");
    assert_ne!(own.kind, EK::Internal, "{}", own.words());
    assert_eq!(c.verdict(), Verdict::RejectedUser);
}

/// A module hands up where a stop began only if it stopped for want of that import alone. A bug in antt stops `Low`. `Mid` imports it, and has another line that
/// leads nowhere, which is the user's to mend and outranks the bug. So it begins anew in `Mid`: the modules above name `Mid` and quote its error, with the line that leads nowhere in it. They
/// do not say of `Low` that it has errors.
#[test]
fn a_stop_with_a_cause_of_its_own_is_where_it_begins() {
    let c = antt_terms::with_large_stack(move |stack| {
        let texts = [
            ("Low", "pub data B : Type 0 where\n  t f : B\n"),
            (
                "Mid",
                "from Low use B, t\nfrom Nowhere use x\n\nabbrev pub a : B\na = t\n",
            ),
            ("Top", "from Mid use a\n"),
        ]
        .map(|(name, text)| (name.to_string(), text.to_string()));
        let mut modules = MemoryModules(Map::from_iter(texts));
        crate::session::HEADER_TAKEN_FOR_ANOTHER.set(Some("Low".to_string()));
        let c = check_with(
            "from Top use a\n",
            "M",
            &mut modules,
            CheckOptions::on(stack),
        );
        crate::session::HEADER_TAKEN_FOR_ANOTHER.set(None);
        c
    });
    let stop_of = |name: &str| {
        let m = c.modules.iter().find(|m| m.name == name).expect(name);
        m.stopped.clone().expect("stopped")
    };
    let (low, mid) = (stop_of("Low"), stop_of("Mid"));
    assert_eq!((&low.kind, &mid.kind), (&EK::Internal, &EK::Scope));
    let of_low = format!(
        "module `Low`: could not be checked, because of a bug in antt ({})",
        low.words()
    );
    assert!(mid.words().starts_with(&of_low), "{}", mid.words());
    let its_own = "; mend another `use` line of this file, which is refused whatever becomes of this one (module `Nowhere.x`: ";
    assert!(mid.words().contains(its_own), "{}", mid.words());
    assert_eq!(
        stop_of("Top").words(),
        format!("module `Mid`: has errors ({})", mid.words())
    );
    let own = c.stopped.as_ref().expect("stopped");
    assert_eq!(
        own.words(),
        format!(
            "module `Top`: rests on module `Mid`, which has errors ({})",
            mid.words()
        )
    );
    let [crate::message::Part::ImportRefused(refused)] = own.message.found() else {
        panic!("one part: {:?}", own.message)
    };
    let crate::message::WhyNot::Stopped { by, bottom, .. } = &refused.why else {
        panic!("a stopped import: {refused:?}")
    };
    assert_eq!(
        (*by, bottom.module()),
        (crate::message::StoppedBy::Errors, "Mid")
    );
    // (`Mid`'s error holds the refusal of `Low`, a stopped import. What is held of it here reads the same, and holds that refusal in words: [`crate::message::Bottom::new`])
    let held = bottom.error();
    assert_eq!(
        (&held.kind, held.span, held.words()),
        (&mid.kind, mid.span, mid.words())
    );
    assert!(matches!(
        mid.message.found(),
        [crate::message::Part::ImportRefused(_)]
    ));
    assert!(!matches!(
        held.message.found(),
        [crate::message::Part::ImportRefused(_)]
    ));
    assert_eq!(c.verdict(), Verdict::RejectedUser);
}

/// Likewise where a TERM names, by a path, a module that a bug in antt stopped: the declaration's error is of the kind `Internal`, in the words that it had, and the verdict blames antt.
#[test]
fn a_path_in_a_term_to_a_module_that_a_bug_stopped_is_not_the_users() {
    let c = antt_terms::with_large_stack(move |stack| {
        let texts = [
            ("L", "pub mod Low\n"),
            ("L.Low", "pub data B : Type 0 where\n  t f : B\n"),
        ]
        .map(|(name, text)| (name.to_string(), text.to_string()));
        let mut modules = MemoryModules(Map::from_iter(texts));
        crate::session::HEADER_TAKEN_FOR_ANOTHER.set(Some("L.Low".to_string()));
        let entry = "abbrev pub y : Type 0\ny = L.Low.B\n";
        let c = check_with(entry, "M", &mut modules, CheckOptions::on(stack));
        crate::session::HEADER_TAKEN_FOR_ANOTHER.set(None);
        c
    });
    let errors: Vec<_> = c.decls.iter().flat_map(|d| &d.errors).collect();
    let [e] = &errors[..] else {
        panic!("one error: {errors:?}")
    };
    let words = e.words();
    let said = "the module `L.Low` cannot be had: could not be checked, because of a bug in antt (";
    assert!(words.contains(said), "{words}");
    assert_eq!(e.kind, EK::Internal);
    assert_eq!(c.verdict(), Verdict::RejectedElaboratorBug);
}

/// Likewise a module's checked file: the entry stands on the module's own list, under "(module)".
#[test]
fn a_checked_file_that_is_not_read_back_is_on_the_modules_list() {
    use crate::report::{Caught, CaughtDuring};
    use crate::session::ModuleOrigin;
    let root = std::env::temp_dir().join(format!("antt-file-not-read-back-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let dir = root.join("cache");
    let c = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            ..CheckOptions::on(stack)
        };
        let lib = "pub data B : Type 0 where\n  t f : B\n".to_string();
        let mut modules = MemoryModules(Map::from_iter([("Lib".to_string(), lib)]));
        let fault = Fault {
            declaration: "Lib".to_string(),
            at: FaultAt::FileNotReadBack,
        };
        let entry = "from Lib use B, t\n\nabbrev a : B\na = t\n";
        check_with_fault(entry, "M", &mut modules, opts, fault)
    });
    assert_eq!(c.verdict(), Verdict::Accepted);
    let [lib] = c.modules.as_slice() else {
        panic!("one module: {:?}", c.modules.len())
    };
    assert!(matches!(lib.origin, ModuleOrigin::SourceOnly(_)));
    assert_eq!(
        lib.caught,
        [Caught {
            declaration: "(module)".to_string(),
            during: CaughtDuring::ReadingBackWhatTheCacheWrote,
            what: "a test's fault".to_string(),
        }]
    );
    assert!(c.caught.is_empty(), "{:?}", c.caught);
    let _ = std::fs::remove_dir_all(&root);
}

/// Likewise the file that holds all of a module's records, and the one that holds the checked file's own: the entry stands under "(module)", on the list
/// of the module or of the file. A module's records may be saved on another thread, where the save may end after the module's report is
/// made: so with no extra thread, and with one. (It was told on standard error alone.)
#[test]
fn a_file_of_records_that_is_not_read_back_is_on_the_list_of_what_was_caught() {
    use crate::report::{Caught, CaughtDuring};
    let root = std::env::temp_dir().join(format!("antt-pack-not-read-back-{}", std::process::id()));
    // what was caught in the module `Lib`, and in the file `M` that imports it
    let run = |threads: usize, whose: Option<&'static str>| {
        let _ = std::fs::remove_dir_all(&root);
        let dir = root.join("cache");
        let c = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads }),
                ..CheckOptions::on(stack)
            };
            let lib = "pub data B : Type 0 where\n  t f : B\n".to_string();
            let mut modules = MemoryModules(Map::from_iter([("Lib".to_string(), lib)]));
            let entry = "from Lib use B, t\n\nabbrev a : B\na = t\n";
            match whose {
                None => check_with(entry, "M", &mut modules, opts),
                Some(whose) => {
                    let fault = Fault {
                        declaration: whose.to_string(),
                        at: FaultAt::PackNotReadBack,
                    };
                    check_with_fault(entry, "M", &mut modules, opts, fault)
                }
            }
        });
        assert_eq!(c.verdict(), Verdict::Accepted);
        let [lib] = c.modules.as_slice() else {
            panic!("one module: {:?}", c.modules.len())
        };
        (lib.caught.clone(), c.caught.clone())
    };
    let told = [Caught {
        declaration: "(module)".to_string(),
        during: CaughtDuring::ReadingBackWhatTheCacheWrote,
        what: "a test's fault".to_string(),
    }];
    for threads in [0, 1] {
        assert_eq!(run(threads, None), (vec![], vec![]), "{threads}");
        assert_eq!(
            run(threads, Some("Lib")),
            (told.to_vec(), vec![]),
