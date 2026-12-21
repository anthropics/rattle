// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `CheckOptions::allow_holes` — `antt check --allow-holes` (docs/elaborator/s5 §5.7):
//! a definition whose signature stood on its own and whose body has holes
//! is admitted BY its signature, as a kernel definition with no body, and its users are checked
//! against it; off, it is not admitted and its users are skipped. The same source both ways, so
//! that the two modes are seen to differ exactly on the holed definition's users.

use crate::session::{
    CheckOptions, Checked, DeclReport, ModuleReport, Status, Verdict, check_file_with,
};

const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev half : ℕ → ℕ
half n = ?

abbrev quarter : ℕ → ℕ
quarter n = half (half n)

abbrev idOn : (P : ℕ → Type 0) → P (half zero) → P (half zero)
idOn P p = p

abbrev P : ℕ → Type 0
P n = ℕ

abbrev inSig : P ?
inSig = zero

abbrev usesInSig : ℕ
usesInSig = suc inSig
";

fn check(allow_holes: bool) -> Checked {
    check_src(SRC.to_string(), allow_holes)
}

fn check_src(src: String, allow_holes: bool) -> Checked {
    antt_terms::with_large_stack(move |stack| {
        check_file_with(
            &src,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(stack)
            },
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c crate::session::DeclReport {
    c.decls
        .iter()
        .find(|d| d.name == name)
        .unwrap_or_else(|| panic!("no declaration `{name}`"))
}

#[test]
fn without_the_flag_a_holed_definition_is_not_admitted_and_its_users_are_skipped() {
    let c = check(false);
    assert_eq!(decl(&c, "half").status, Status::HasHoles);
    assert!(!decl(&c, "half").assumed);
    assert_eq!(decl(&c, "quarter").status, Status::Skipped);
    assert_eq!(
        decl(&c, "quarter").depends_on_unadmitted,
        vec!["half".to_string()]
    );
    assert_eq!(decl(&c, "idOn").status, Status::Skipped);
    assert_eq!(c.verdict(), Verdict::RejectedUser);
    // nothing under the holed name reached the kernel
    assert!(c.globals.lookup("half").is_none());
}

/// What rests on a hole names it at every remove: through a body, through a type, through a
/// definition that is itself assumed, through a data type's constructor and a record's field.
/// What rests on none names none, so an admitted declaration's empty list means that no hole
/// stands under it.
#[test]
fn what_rests_on_a_hole_names_it_at_every_remove() {
    let c = check_src(
        "\
data Two : Type 0 where
  ff : Two
  tt : Two

abbrev a : Two
a = ?

abbrev b : Two
b = a

abbrev c : Two
c = b

abbrev z : Two
z = ?

abbrev pick : Two → Two → Two
pick x y = x

abbrev both : Two
both = pick z c

abbrev typed : Id Two c c
typed = refl

abbrev assumed : Id Two c c
assumed = ?

abbrev above : Id Two c c
above = assumed

abbrev first : Type 0 → Type 0 → Type 0
first A B = A

abbrev K : Two → Type 0
K x = first Two (Id Two a a)

abbrev q : (x : Two) → K x
q x = ?

abbrev u : Two
u = q tt

abbrev T : Type 0
T = ?

abbrev T1 : Type 0
T1 = T

data D : Type 0 where
  mk : T1 → D

record R : Type 0 where
  f : T1

abbrev overD : Type 0
overD = D

abbrev overR : Type 0
overR = R

abbrev apart : Two
apart = pick tt ff
"
        .to_string(),
        true,
    );
    assert_eq!(c.verdict(), Verdict::AcceptedWithHoles);
    for (name, rests_on) in [
        ("Two", &[][..]),
        ("a", &[]),
        ("b", &["a"]),
        ("c", &["a"]),
        ("z", &[]),
        ("pick", &[]),
        ("both", &["a", "z"]),
        ("typed", &["a"]),
        ("assumed", &["a"]),
        ("above", &["a", "assumed"]),
        // (`u` mentions `q`, `Two` and `tt` alone: `a` stands under `q`'s signature)
        ("K", &["a"]),
        ("q", &["a"]),
        ("u", &["a", "q"]),
        ("T", &[]),
        ("T1", &["T"]),
        ("D", &["T"]),
        ("R", &["T"]),
        ("overD", &["T"]),
        ("overR", &["T"]),
        ("apart", &[]),
    ] {
        assert_eq!(decl(&c, name).depends_on_holes, rests_on, "{name}");
    }
}

#[test]
fn with_the_flag_it_is_admitted_by_its_signature_and_its_users_are_checked() {
    let c = check(true);
    let half = decl(&c, "half");
    // as without the flag, it has a hole and is NOT admitted …
    assert_eq!(half.status, Status::HasHoles);
    assert_eq!(half.goals.len(), 1);
    // … but its signature went to the kernel, with no body
    assert!(half.assumed);
    let d = c
        .globals
        .lookup(&super::own("half"))
        .expect("half is a kernel definition");
    assert!(c.globals.def(d).unwrap().body.is_assumed());
    assert!(
        half.steps.kernel > 0,
        "the type's check is the declaration's kernel cost"
    );
    // its users are elaborated and kernel-checked on their own merits, and name it
    for user in ["quarter", "idOn"] {
        let u = decl(&c, user);
        assert_eq!(u.status, Status::Admitted, "{user}: {:?}", u.errors);
        assert_eq!(u.depends_on_holes, vec!["half".to_string()], "{user}");
        assert!(u.depends_on_unadmitted.is_empty());
    }
    // a hole in a SIGNATURE is never admitted: `inSig` stays unadmitted, its user skipped
    assert_eq!(decl(&c, "inSig").status, Status::HasHoles);
    assert!(!decl(&c, "inSig").assumed);
    assert_eq!(decl(&c, "usesInSig").status, Status::Skipped);
    // so this file's verdict is still a rejection (a skipped declaration); without the last two
    // declarations it is accepted-with-holes
    assert_eq!(c.verdict(), Verdict::RejectedUser);
    let trimmed = check_src(SRC[..SRC.find("\nabbrev P :").unwrap()].to_string(), true);
    assert_eq!(trimmed.verdict(), Verdict::AcceptedWithHoles);
    assert!(trimmed.verdict().builds());
    assert_eq!(trimmed.hole_counts().declarations, 1);
    assert_eq!(trimmed.hole_counts().goals, 1);
}

/// A holed definition stands by its type, so the type alone goes to the kernel. Where the kernel
/// refuses it the report's `signature` says so. (That `vin`'s two components agree is a premise
/// that only the kernel checks.)
#[test]
fn a_signature_that_the_kernel_refuses_is_reported_as_rejected() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Path B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Path C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

abbrev K : (A : Type 0) → A → Type 0
K A a = ℕ

abbrev glue : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) (b : B) → K (V i A B e) (vin i a (honest (e.0 a) b))
glue A B e i a b = ?

abbrev user : ℕ
user = zero
";
    let c = antt_terms::with_large_stack(move |stack| {
        let _only = super::TheDoorLies::here();
        let limits = antt_terms::store::Limits::on(stack);
        check_file_with(
            &format!("{}{src}", super::HONEST_AND_LIAR),
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::under(limits)
            },
        )
    });
    let glue = decl(&c, "glue");
    assert_eq!(glue.status, Status::Rejected, "{:?}", glue.errors);
    assert_eq!(glue.signature, crate::report::Signature::Rejected);
    assert!(!glue.assumed);
    assert_eq!(glue.errors[0].kind, super::KERNELS_KIND);
    assert!(
        glue.errors[0]
            .message
            .finding()
            // (a refusal of the kernel's own names the item whole)
            .contains(&format!("in the type of `{}`", super::own("glue"))),
        "{}",
        glue.errors[0].message.finding()
    );
    assert_eq!(decl(&c, "user").status, Status::Admitted);
}

#[test]
fn an_assumed_definition_does_not_compute_for_its_users() {
    // `idOn`'s type mentions `half zero` on both sides: convertible with itself. A user that
    // needs `half zero` to BE something is rejected, honestly (not skipped).
    let src = format!(
        "{}\nabbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev bad : Path ℕ (half zero) zero\nbad i = zero\n",
        &SRC[..SRC.find("\nabbrev P :").unwrap()]
    );
    let c = check_src(src, true);
    let bad = decl(&c, "bad");
    assert_eq!(bad.status, Status::Rejected);
    assert_eq!(
        bad.errors[0].kind,
        crate::elab::error::ElabErrorKind::BoundaryMismatch,
        "{:?}",
        bad.errors
    );
    assert_eq!(c.verdict(), Verdict::RejectedUser);
}

/// What the flag does NOT promise: the kernel
/// term admitted for a dependent stays derivable for any body written later, but re-elaborating
/// the dependent's SOURCE against the filled tree can come back `unsolved` — the unifier compares
/// two spines under one assumed head as under a rigid head and so solves a metavariable through
/// the assumed definition's apparent injectivity, which a computing body need not keep. Pinned so
/// that the docs' caveat stays true to the build (and is noticed if the unifier ever postpones
/// there instead).
#[test]
fn a_dependent_admitted_under_the_flag_can_come_back_unsolved_once_the_hole_is_filled() {
    let src = |body: &str| {
        format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub f : ℕ → ℕ\nf n = {body}\n\nabbrev pub apF : (n : ℕ) → Path ℕ (f n) (f n)\napF n i = f n\n\nabbrev pub «use» : Path ℕ (f zero) (f zero)\n«use» = apF _\n"
        )
    };
    // holed `f` under the flag: `apF _ : Path ℕ (f ?n) (f ?n)` against `Path ℕ (f zero) (f zero)`
    // solves ?n := zero through the rigid assumed head — `use` admitted
    let holed = check_src(src("?"), true);
    assert!(decl(&holed, "f").assumed);
    assert_eq!(
        decl(&holed, "use").status,
        Status::Admitted,
        "{:?}",
        decl(&holed, "use").errors
    );
    assert_eq!(holed.verdict(), Verdict::AcceptedWithHoles);
    // the hole filled with a body that forgets its argument: `f ?n ≡ f zero` holds for every ?n,
    // nothing forces it — `use` is now unsolved (an implicit to write), never wrongly admitted
    let filled = check_src(src("zero"), false);
    assert_eq!(decl(&filled, "f").status, Status::Admitted);
    assert_eq!(
        decl(&filled, "use").status,
        Status::Unsolved,
        "{:?}",
        decl(&filled, "use")
    );
}

/// A DEPENDENCY library's module counts in a dependent's verdict as a module of the file's own
/// library does: its holes, its rejections, and which rejected class the file is in.
#[test]
fn a_dependencys_module_counts_in_the_dependents_verdict() {
    use crate::report::DeclKind;
    use crate::span::Span;
    let decl = |name: &str, status: Status, assumed: bool| {
        let mut d = DeclReport::new(
            name.into(),
            DeclKind::Definition,
            Span { start: 0, end: 0 },
            status,
        );
        d.assumed = assumed;
        d
    };
    let module = |decls: Vec<DeclReport>| ModuleReport {
        library: Some("dep".into()),
        decls,
        ..ModuleReport::new("dep.M".into())
    };
    // a declaration that stands in by its signature: the file may rest on that hole
    let m = module(vec![
        decl("holed", Status::HasHoles, true),
        decl("ok", Status::Admitted, false),
    ]);
    assert_eq!(
        Verdict::of_file(&[], None, &[m]),
        Verdict::AcceptedWithHoles
    );
    // a rejection, beside such a hole or alone, and a hole that does not stand in (it is in the
    // signature): the file is rejected, though it has no declaration that could use them
    for decls in [
        vec![
            decl("holed", Status::HasHoles, true),
            decl("bad", Status::Rejected, false),
        ],
        vec![
            decl("bad", Status::Rejected, false),
            decl("ok", Status::Admitted, false),
        ],
        vec![decl("sigHole", Status::HasHoles, false)],
    ] {
        assert_eq!(
            Verdict::of_file(&[], None, &[module(decls)]),
            Verdict::RejectedUser
        );
    }
    // which rejected class a file is in is read over a dependency's module too; a stop in one for an
    // error in its text makes it the user's, and a stop on a bug in antt counts like a declaration's
    let error = |kind| crate::elab::error::ElabError::new(kind, Span { start: 0, end: 0 }, "x");
    let mut bug = decl("bug", Status::Rejected, false);
    bug.errors = vec![error(crate::elab::error::ElabErrorKind::Internal)];
    let mut wrong = decl("wrong", Status::Rejected, false);
    wrong.errors = vec![error(crate::elab::error::ElabErrorKind::TypeMismatch)];
    let mut waits = decl("waits", Status::Skipped, false);
    waits.errors = vec![error(
        crate::elab::error::ElabErrorKind::DependsOnUnadmitted,
    )];
    let own = [bug.clone(), waits.clone()];
    let bugs = Verdict::RejectedElaboratorBug;
    assert_eq!(Verdict::of_file(&own, None, &[]), bugs);
    assert_eq!(
        Verdict::of_file(&own, None, &[module(vec![wrong.clone()])]),
        Verdict::RejectedUser
    );
    assert_eq!(
        Verdict::of_file(&own, None, &[module(vec![bug.clone()])]),
        bugs
    );
    for (kind, verdict) in [
        (
            crate::elab::error::ElabErrorKind::Scope,
            Verdict::RejectedUser,
        ),
        (crate::elab::error::ElabErrorKind::Internal, bugs),
    ] {
        let mut stopped = module(Vec::new());
        stopped.stopped = Some(error(kind));
        assert_eq!(Verdict::of_file(&own, None, &[stopped]), verdict);
    }
    assert_eq!(
        Verdict::of_file(&[], None, &[module(vec![wrong])]),
        Verdict::RejectedUser
    );
    // a module of the file's own library whose declarations only wait on another's
    let mut waiting = module(vec![waits.clone()]);
    waiting.library = None;
    assert!(waiting.only_waiting());
    assert_eq!(waiting.verdict(), Verdict::RejectedUser);
    let mut hit = module(vec![bug]);
    hit.library = None;
    assert!(!hit.only_waiting());
    assert_eq!(Verdict::of_file(&[], None, &[hit, waiting]), bugs);
    // and the dependent's fold: own Accepted ∧ dep-with-holes ⇒ WithHoles; own Rejected stays
    assert_eq!(
        Verdict::Accepted.and(Verdict::AcceptedWithHoles),
        Verdict::AcceptedWithHoles
    );
    assert_eq!(
        Verdict::RejectedUser.and(Verdict::AcceptedWithHoles),
        Verdict::RejectedUser
    );
}

/// The texts whose check waits for a hole are listed with its goal, in the data, the text and the
/// JSON (s5 §5.2). In `branches` the hole is elaborated once in
/// each branch of `i = 0 ∨ i = 1`; the goals read alike and are reported as one.
#[test]
fn the_texts_whose_check_waits_for_a_hole_are_listed_with_its_goal() {
    const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev cast : ℕ
cast = idf {A = ?} true

abbrev plain : ℕ → ℕ
plain n = suc ?

abbrev branches : (i : 𝕀) → ℕ
branches i = hcom 0 1 zero [ i = 0 ∨ i = 1 ↦ j. idf {A = ?} zero ]
";
    let c = check_src(TEXT.to_string(), true);
    let one_goal = |name: &str| -> crate::report::Goal {
        let [g] = &decl(&c, name).goals[..] else {
            panic!("{name}: {:?}", decl(&c, name).goals)
        };
        g.clone()
    };
    // (each with the source at its place)
    let texts = |g: &crate::report::Goal| -> Vec<(String, String)> {
        let at = |w: &crate::report::Waiting| {
            TEXT[w.site.start as usize..w.site.end as usize].to_string()
        };
        g.waiting.iter().map(|w| (w.text.clone(), at(w))).collect()
    };
    let twice = |t: &str| (t.to_string(), t.to_string());
    let json = |g| crate::report::goal_json(g, &|_| serde_json::Value::Null);
    let g = one_goal("cast");
    assert_eq!(decl(&c, "cast").status, Status::HasHoles);
    assert_eq!(texts(&g), [twice("idf {A = ?} true"), twice("true")]);
    assert!(
        crate::report::goal_text(&g).ends_with(
            "  ⊢ Type 0\n  accepted for now, checked again when this hole is filled: `idf {A = ?} true`, `true`\n"
        ),
        "{}",
        crate::report::goal_text(&g)
    );
    assert_eq!(json(&g)["waiting"][1]["text"], "true");
    // nothing waits: nothing is said
    let g = one_goal("plain");
    assert!(g.waiting.is_empty() && json(&g).get("waiting").is_none());
    assert!(!crate::report::goal_text(&g).contains("accepted for now"));
    // (the composition too: its tube's comparison with the cap waits for `idf {A = ?} zero`, which waits for the hole)
    assert_eq!(
        texts(&one_goal("branches")),
        [
            twice("hcom 0 1 zero [ i = 0 ∨ i = 1 ↦ j. idf {A = ?} zero ]"),
            twice("idf {A = ?} zero"),
            twice("zero")
        ]
    );
}

/// The text shown for a place: parentheses that the place cuts through are put back, at both ends; a
/// comment stops that; a long text is read at its two ends alone, in time that does not grow with it;
/// a place that is not of the source shows nothing.
#[test]
fn the_text_at_a_place() {
    // (the place is where `part` stands in `src`)
    let shown = |src: &str, part: &str| {
        let start = src.find(part).expect("the part stands in the source");
        let site = crate::span::Span::new(start, start + part.len());
        crate::report::Waiting::at(src, site).text
    };
    for (src, part, text) in [
        ("f (g (h x) ) y", "f (g (h x", "f (g (h x) )"),
        ("f (g\n  x) y", "f (g\n  x", "f (g x)"),
        ("f x) y", "f x", "f x"),
        (
            "idf ((n + n) + (n + n))",
            "n + n) + (n + n",
            "(n + n) + (n + n)",
        ),
        ("w = (idf idf) v", "idf idf) v", "(idf idf) v"),
        ("((suc) ((zero)))", "suc) ((zero", "(suc) ((zero))"),
        (
            "idf (suc {- ( ( -} (suc zero))",
            "suc {- ( ( -} (suc zero",
            "suc {- ( ( -} (suc zero",
        ),
    ] {
        assert_eq!(shown(src, part), text, "{src}");
    }
    // (6 MB, 2,000 times: going over the whole of it even once each time would take far longer)
    let long = format!("f {} é", "(g ".repeat(2_000_000));
    let site = crate::span::Span::new(0, long.len());
    let started = std::time::Instant::now();
    for _ in 0..2_000 {
        let text = crate::report::Waiting::at(&long, site).text;
        assert!(
            text.starts_with("f (g (g ") && text.ends_with("(g é"),
            "{text}"
        );
        assert!(text.contains(" bytes]…") && text.len() < 100, "{text}");
    }
    assert!(
        started.elapsed().as_secs() < 5,
        "[needs a calm machine] {:?}",
        started.elapsed()
    );
    let not_of_it = crate::span::Span::new(1, 99);
    assert_eq!(crate::report::Waiting::at("é", not_of_it).text, "");
}

/// The printed line: each different text once, with how many places have it; five at most.
#[test]
fn the_line_under_a_goal() {
    let c = check_src(
        "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev f : ℕ\nf = ?\n".to_string(),
        true,
    );
    let mut g = decl(&c, "f").goals[0].clone();
    let at = |text: &str| crate::report::Waiting {
        site: g.span,
        text: text.to_string(),
    };
    g.waiting = ["v", "a", "v", "b", "c", "d", "v", "e", "f"]
        .map(at)
        .to_vec();
    assert!(
        crate::report::goal_text(&g).ends_with(
            "  accepted for now, checked again when this hole is filled: `v` (3 places), `a`, `b`, `c`, `d`, and 2 more (antt's JSON report has them all, under `waiting`)\n"
        ),
        "{}",
        crate::report::goal_text(&g)
    );
}

/// A goal's `waiting` comes back from a record with its places moved as the text has moved: a second
/// run, with a line added above, installs the declaration and lists the same texts at their new
/// places.
#[test]
fn what_waits_for_a_hole_is_kept_in_the_record() {
    let root = std::env::temp_dir().join(format!("antt-holes-waiting-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev later : ℕ → ℕ
later n = idf {A = ?} n
";
    let moved = format!("-- a line above\n{TEXT}");
    let dir = root.join("cache");
    let texts = [TEXT.to_string(), moved.clone()];
    let runs = antt_terms::with_large_stack(move |stack| {
        texts.map(|text| {
            crate::session::check_with(
                &text,
                "M",
                &mut crate::session::NoModules,
                CheckOptions {
                    allow_holes: true,
                    cache: Some(crate::session::Cache {
                        dir: dir.clone(),
                        threads: 0,
                    }),
                    ..CheckOptions::on(stack)
                },
            )
        })
    });
    // (each listed text, and the source at its place)
    let listed = |c: &Checked, src: &str| -> Vec<(String, String)> {
        let at = |w: &crate::report::Waiting| {
            src[w.site.start as usize..w.site.end as usize].to_string()
        };
        let waiting = decl(c, "later").goals[0].waiting.iter();
        waiting.map(|w| (w.text.clone(), at(w))).collect()
    };
    let twice = |t: &str| (t.to_string(), t.to_string());
    assert!(decl(&runs[1], "later").reused, "the second run installs it");
    assert_eq!(listed(&runs[0], TEXT), [twice("idf {A = ?} n"), twice("n")]);
    assert_eq!(listed(&runs[1], &moved), listed(&runs[0], TEXT));
    let _ = std::fs::remove_dir_all(&root);
}

/// `open t use …` admits `t` as a hidden definition of its block (here `star.@generated`), whose type the headers of the
/// `mod _` blocks around it lead. Where such a header has a hole, for a type or in one, the `open`'s signature has holes, as a
/// function's there has: nothing of it is put to the kernel, with the flag or without, and whether the header's implicit parameters are
/// determined is not judged yet. Guards against a refusal with `MetaInKernel`.
#[test]
fn an_open_under_a_header_with_a_hole_has_holes() {
    const OPS: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idT : Type 0 → Type 0\nidT A = A\n\nrecord Ops (A : Type 0) : Type 0 where\n  op : A → A → A\n\nmk : {A : Type 0} → (A → A → A) → Ops A\nmk f = record { op = f }\n\n";
    const BLOCK: &str = " where\n  open mk {A = ℕ} (λ a b. a) use op as star\n\n  tw : ℕ\n  tw = star zero zero\n\nafter : ℕ\nafter = zero\n";
    for header in [
        "mod _ (X : ?)",
        "mod _ (X : idT ?)",
        "mod _ {B : Type 0} (X : ?)",
    ] {
        for allow_holes in [false, true] {
            let tag = format!("{header}, allow_holes={allow_holes}");
            let c = check_src(format!("{OPS}{header}{BLOCK}"), allow_holes);
            let star = decl(&c, "star.@generated");
            assert_eq!(
                (star.status, star.assumed),
                (Status::HasHoles, false),
                "{tag}"
            );
            assert!(star.errors.is_empty(), "{tag}: {:?}", star.errors);
            assert_eq!(star.signature, crate::report::Signature::HasHoles, "{tag}");
            assert_eq!(decl(&c, "tw").status, Status::Skipped, "{tag}");
            assert_eq!(decl(&c, "after").status, Status::Admitted, "{tag}");
        }
    }
    // with no hole in the header the `open` is admitted, also beside an implicit parameter that nothing determines
    let c = check_src(format!("{OPS}mod _ (X : ℕ){BLOCK}"), true);
    assert_eq!(decl(&c, "star.@generated").status, Status::Admitted);
    assert_eq!(decl(&c, "tw").status, Status::Admitted);
    let c = check_src(format!("{OPS}mod _ {{B : Type 0}} (X : ℕ){BLOCK}"), true);
    assert_eq!(decl(&c, "star.@generated").status, Status::Admitted);
}

/// A note on a term that waits counts no lines and no columns. What the term waits for has a note of its own, AT ITS OWN PLACE: whoever
/// shows the report finds the line, and a program that made the text from a file of its user's can carry the place back to that file
/// (s7 §7.2). A place in the header of a `mod _` round the declaration has none, and is said in words that count nothing.
#[test]
fn what_a_term_waits_for_has_a_note_at_its_own_place() {
    const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev len : {n : ℕ} → Vec ℕ n → ℕ
len {n = n} v = n

abbrev hole : ℕ
hole =
  let x : ℕ = idf
        {A = ?}
        zero in
  ?

abbrev blank : ℕ
blank =
  let n : ℕ = _ in
  let v : Vec ℕ (dbl n) =
    cons zero (cons zero nil) in
  ?

abbrev mk : {n : ℕ} → Vec ℕ n
mk {n = zero} = nil
mk {n = suc n} = cons zero (mk {n = n})

abbrev implicit : ℕ
implicit =
  let v : Vec ℕ (dbl (len mk)) =
    cons zero (cons zero nil) in
  ?

mod _ (u : Vec ℕ (let x : ℕ = idf {A = ?} zero in x)) where
  header : ℕ
  header = let w : Vec ℕ zero = u in ?
";
    let c = check_src(TEXT.to_string(), false);
    // (the two notes on the one term that waits, each with the source at its place)
    let notes = |name: &str| -> Vec<(&str, String)> {
        let of_a_term = |n: &&(crate::span::Span, String)| {
            let kind = crate::report::note_kind(&n.1);
            matches!(kind, Some("waiting-term" | "waited-for"))
        };
        (decl(&c, name).notes.iter().filter(of_a_term))
            .map(|(at, n)| (&TEXT[at.start as usize..at.end as usize], n.clone()))
            .collect()
    };
    for (name, term, act, at, there) in [
        (
            "hole",
            "idf\n        {A = ?}\n        zero",
            "fill the hole (",
            "?",
            "this hole.",
        ),
        (
            "blank",
            "cons zero (cons zero nil",
            "put a term in place of the `_` (",
            "_",
            "this `_`.",
        ),
    ] {
        let [(first_at, first), (second_at, second)] = &notes(name)[..] else {
            panic!("{name}: {:#?}", decl(&c, name).notes)
        };
        let n = crate::report::waiting_note(first).expect("a number");
        assert_eq!((*first_at, *second_at), (term, at), "{name}");
        assert!(
            first.contains(&format!(
                "which waits: {act}another note on ?{n} marks the place). Until then "
            )),
            "{first}"
        );
        assert_eq!(*second, format!("?{n} waits for {there}"), "{name}");
        for counted in ["line", "column"] {
            assert!(
                !first.contains(counted) && !second.contains(counted),
                "{first} {second}"
            );
        }
    }
    // (what the user does not write is described, and stands where it was introduced)
    let [(_, first), (second_at, second)] = &notes("implicit")[..] else {
        panic!("{:#?}", decl(&c, "implicit").notes)
    };
    let it = "the implicit argument {n} of `len`";
    assert!(
        first.contains(&format!("which waits: write out {it} (another note on ?")),
        "{first}"
    );
    assert!(
        second.ends_with(&format!(" waits for {it}, introduced here.")),
        "{second}"
    );
    assert!(second_at.starts_with("len"), "{second_at}");
    let header = notes("header");
    let in_words = "fill the hole in the header of a `mod _` round this declaration.";
    assert!(
        !header.is_empty() && header.iter().all(|(_, n)| n.contains(in_words)),
        "{header:#?}"
    );
}

/// The same where the notes are many. Two terms that wait for one `_` have a pair of notes each, and both second notes stand at that `_`.
/// Of nine terms eight have their pair, and one note counts the ninth. In a `mutual` block each member gets the pairs of what its
/// own goals show.
#[test]
fn each_term_that_waits_has_its_own_note_at_what_it_waits_for() {
    const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))
";
    // `k` terms that wait for one `_`, and a goal that shows them all
    let on_one_blank = |name: &str, k: usize| {
        let lets: String = (0..k)
            .map(|i| format!("  let v{i} : Vec ℕ (dbl n) = cons zero (cons zero nil) in\n"))
            .collect();
        format!("\nabbrev {name} : ℕ\n{name} =\n  let n : ℕ = _ in\n{lets}  ?\n")
    };
    let text = format!(
        "{HEAD}{}{}
mutual
  data Tree : Type 0 where
    node : Forest → Tree
  data Forest : Type 0 where
    none : Forest
    more : Tree → Forest → Forest

abbrev mutual
  p : Tree → ℕ
  p (node f) = let x : ℕ = idf {{A = ?}} zero in ?

  q : Forest → ℕ
  q none = let y : ℕ = idf {{A = ?}} (suc zero) in ?
  q (more t f) = p t
",
        on_one_blank("two", 2),
        on_one_blank("nine", 9)
    );
    let c = check_src(text.clone(), false);
    // (each note's kind, the number in it, and the source at its place)
    let notes = |name: &str| -> Vec<(&'static str, Option<u32>, &str)> {
        (decl(&c, name).notes.iter())
            .filter_map(|(at, n)| {
                let kind = crate::report::note_kind(n)?;
                let here = &text[at.start as usize..at.end as usize];
                Some((kind, crate::report::waiting_note(n), here))
            })
            .filter(|(kind, ..)| matches!(*kind, "waiting-term" | "waited-for"))
            .collect()
    };
    let pairs = |name: &str, k: usize, at: &str| {
        let got = notes(name);
        assert!(got.len() >= 2 * k, "{name}: {got:#?}");
        for pair in got[..2 * k].chunks(2) {
            let [first, second] = pair else {
                unreachable!()
            };
            assert_eq!(
                (first.0, second.0),
                ("waiting-term", "waited-for"),
                "{name}"
            );
            assert!(first.1.is_some() && first.1 == second.1, "{name}: {got:#?}");
            assert_eq!(second.2, at, "{name}");
        }
        let numbers: crate::hash::Set<_> = got[..2 * k].iter().map(|n| n.1).collect();
        assert_eq!(numbers.len(), k, "{name}: {got:#?}");
        got[2 * k..].to_vec()
    };
    assert_eq!(pairs("two", 2, "_"), []);
    // (the note that counts the rest has no number, and stands at the ninth term)
    let rest = pairs("nine", 8, "_");
    assert_eq!(
        rest,
        [("waiting-term", None, "cons zero (cons zero nil")],
        "nine"
    );
    for (name, term) in [("p", "idf {A = ?} zero"), ("q", "idf {A = ?} (suc zero")] {
        assert_eq!(pairs(name, 1, "?"), [], "{name}");
        assert_eq!(notes(name)[0].2, term, "{name}");
    }
}

/// The name that a case gives to a field's hypothesis, `suc (n → hn)`, is the hypothesis's binder's own name: a goal lists `hn : ℕ`, and a face's refusal says `hu base`. It is no definition
/// `hn ≔ hn'` beside a binder `hn'` that no text can write (the matches specification, 12.4; 20.7a).
#[test]
fn a_hypothesis_that_a_case_names_is_listed_under_that_name() {
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let text = format!("{nat}d : ℕ → ℕ\nd = elim [ zero ↦ zero | suc (n → hn) ↦ ? ]\n");
    let c = check_src(text, true);
    assert_eq!(decl(&c, "d").goals[0].context_text(), "n : ℕ\nhn : ℕ");
    let text = format!(
        "{nat}data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\ndata T : Type 0 where\n  pt : ℕ → T\n  nd : T → T\n\nw : T → S¹ → ℕ\nw = elim [ pt n ↦ λ s. n | nd (u → hu) ↦ λ s. elim s [ base ↦ hu base | loop j ↦ suc (hu base) ] ]\n"
    );
    let c = check_src(text, false);
    let said = decl(&c, "w").errors[0].message.finding();
    assert!(
        said.contains("gives `suc (hu base)`, where `hu base` is wanted"),
        "{said}"
    );
}

/// When the hole of `s≤ ?` is met the constructor's implicit fields are open, and their arguments name the whole context: the matched
/// arguments, the fields before a later match refined them, the induction hypotheses. Once they are solved the context is what a bare
/// `?` has. Where a blank stays open, the context is the same: what only its arguments name, and no text can write, is left out of them.
#[test]
fn a_goals_context_drops_what_only_a_blank_solved_since_mentioned() {
    let shown = |body: &str| {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Le : ℕ → ℕ → Type 0 where
  z≤ : {{n : ℕ}} → Le zero n
  s≤ : {{m n : ℕ}} → Le m n → Le (suc m) (suc n)

abbrev ign : {{k : ℕ}} → Le k k → ℕ
ign p = zero

abbrev cst : {{a b : ℕ}} → ℕ → Le a b → Le a b
cst k p = p

trans≤ : {{a b c : ℕ}} → Le a b → Le b c → Le a c
trans≤ z≤ q = z≤
trans≤ (s≤ p) (s≤ q) = {body}
"
        );
        let c = check_src(text, true);
        let [g] = &decl(&c, "trans≤").goals[..] else {
            panic!("one goal: {:?}", decl(&c, "trans≤").goals)
        };
        (g.context_text(), g.goal_text())
    };
    let few = "m : ℕ  (not in scope)\nn : ℕ  (not in scope)\nn' : ℕ  (not in scope)\np : Le m n\nq : Le n n'";
    assert_eq!(
        shown("?"),
        (few.to_string(), "Le (suc m) (suc n')".to_string())
    );
    assert_eq!(shown("s≤ ?"), (few.to_string(), "Le m n'".to_string()));
    // (the `{k}` of `ign` hangs on the hole, and is open at the end; it stands twice, so it is bound once)
    let (context, goal) = shown("cst (ign ?) (s≤ (trans≤ p q))");
    assert!(
        goal.starts_with("let b' : ℕ = ?1 p q in Le b' b'  ("),
        "{goal}"
    );
    // (the same five lines; with a recursive call in the body the match is made in another order, and `p` stands before `n'`)
    assert_eq!(
        context,
        "m : ℕ  (not in scope)\nn : ℕ  (not in scope)\np : Le m n\nn' : ℕ  (not in scope)\nq : Le n n'"
    );
}

/// `x`'s type is a blank that the next argument decides, as a type that doubles with each `dup`: its solutions share their parts, and
/// written out it has 2^n leaves. Ten deep it is filled in. Sixteen deep it is larger than a display may cost, the line says how it
/// begins, and the declaration pays not a step more than it takes to elaborate.
#[test]
fn a_line_is_filled_in_unless_that_costs_more_than_a_display_may() {
    let line_and_steps = |deep: usize| {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Pr (A B : Type 0) : Type 0 where
  mk : A → B → Pr A B

abbrev dup : {{A : Type 0}} → A → Pr A A
dup a = mk a a

abbrev on : {{A : Type 0}} → (A → ℕ) → A → ℕ
on g a = zero

abbrev f : ℕ → ℕ
f n = on (λ x. ?) ({}zero{})
",
            "dup (".repeat(deep),
            ")".repeat(deep)
        );
        let c = check_src(text, true);
        let d = decl(&c, "f");
        // (a wide type is filled over lines: the first of them stands behind the name)
        let context = d.goals[0].context_text();
        let line = (context.lines().rfind(|l| l.starts_with("x : "))).expect("x's line");
        (line.to_string(), d.steps.elaboration)
    };
    let (ten, _) = line_and_steps(10);
    assert!(ten.starts_with("x : Pr (Pr (Pr "), "{ten}");
    // (a blank has an argument for each binder of its context: a variable, which adds two nodes and multiplies nothing)
    let binders: Vec<String> = (0..40).map(|k| format!("a{k}")).collect();
    let many = format!(
        "data ℕ : Type 0 where
  zero : ℕ

abbrev on : {{A : Type 0}} → (A → ℕ) → A → ℕ
on g a = zero

abbrev f : ({} : ℕ) → ℕ
f {} = on (λ x. ?) zero
",
        binders.join(" "),
        binders.join(" ")
    );
    let c = check_src(many, true);
    let context = decl(&c, "f").goals[0].context_text();
    assert_eq!(context.lines().last(), Some("x : ℕ"), "{context}");
    let ((_, before), (sixteen, after)) = (line_and_steps(15), line_and_steps(16));
    assert!(
        sixteen.starts_with("x : (its type begins `Pr (Pr "),
        "{sixteen}"
    );
    assert!(after - before < 200, "{before} {after}");
}

/// A `where` function's signature hands an earlier one an argument that it drops.
#[test]
fn a_where_signature_may_hand_a_hole_to_a_function_that_drops_it() {
    let row = |name: &str, second: &str, argument: &str| {
        format!(
            "{name} : ℕ → ℕ\n{name} x = go x rf\n  where\n    first : ℕ → {second} → ℕ\n    first a b = a\n    \
             go : (w : ℕ) → Eq w (first x {argument}) → ℕ\n    go w rf = w\n\n"
        )
    };
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Eq {{A : Type 0}} (x : A) : A → Type 0 where\n  rf : Eq x x\n\n\
         record Unit : Type 0 where\n\nabbrev any : {{A : Type 0}} → A → ℕ\nany a = zero\n\n{}{}{}\
         inner : ℕ → ℕ\ninner x = x\n  where\n    first : ℕ → ℕ → ℕ\n    first a b = a\n    second : ℕ → ℕ\n    \
         second a = first a (any ?)\n    go : (w : ℕ) → Eq w (second x) → ℕ\n    go w e = w\n\n\
         beside : ℕ → ℕ\nbeside x = x\n  where\n    first : ℕ → ℕ → ℕ\n    first a b = a\n    \
         go : (w : ?) → Eq x (first x (any w)) → ℕ\n    go w e = x\n",
        row("hole", "ℕ", "?"),
        row("unit", "Unit", "_"),
        row("blank", "ℕ", "_"),
    );
    let c = check_src(text, true);
    let status = |name| decl(&c, name).status;
    assert_eq!(status("hole"), Status::HasHoles);
    assert_eq!(status("unit"), Status::Admitted);
    // (a blank that hangs on a hole, in a function's body or in the signature)
    assert_eq!(status("inner"), Status::HasHoles);
    assert_eq!(status("beside"), Status::HasHoles);
    let said = decl(&c, "blank").errors[0].message.finding();
    assert!(
        said.contains("must be determined where it stands"),
        "{said}"
    );
}

/// A blank that hangs on a hole waits for it (spec §5.7). It stands under the hole's goal, as data and in the printed goal, and is no obligation of
/// the declaration's, which is admitted by its signature. A blank that no text written for the hole can decide is an obligation as ever, and
/// the declaration is then not admitted.
#[test]
fn a_blank_that_hangs_on_a_hole_stands_under_its_goal() {
    let fixture = include_str!(
        "../../../../fixtures/surface/accept/holes/ABlankThatHangsOnAHoleWaitsForIt.antt"
    );
    let text = format!(
        "{fixture}\n-- the `_` stands in no hole's type or context, and no comparison with it waits for the hole\n\
         abbrev apart : ℕ\napart = plus (ign (px _)) ?\n\
         mod _ (y : ?) where\n  abbrev m1 : ℕ → ℕ\n  m1 zero = ign y\n  m1 (suc n) = m1 n\n"
    );
    let c = check_src(text, true);
    let under = |name: &str| -> Vec<String> {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::HasHoles, "{name}");
        assert!(
            d.assumed && d.obligations.is_empty(),
            "{name}: {:?}",
            d.obligations
        );
        let [g] = &d.goals[..] else {
            panic!("{name}: {:?}", d.goals)
        };
        let json = crate::report::goal_json(g, &|_| serde_json::Value::Null);
        assert!(
            !g.decides.is_empty(),
            "{name}: {}",
            crate::report::goal_text(g)
        );
        assert_eq!(
            json["decides"].as_array().map(Vec::len),
            Some(g.decides.len()),
            "{name}"
        );
        for blank in &g.decides {
            let line = format!(
                "  waits for this hole: {} ({})\n",
                blank.origin.describe, blank.id
            );
            assert!(
                crate::report::goal_text(g).contains(&line),
                "{name}: {}",
                crate::report::goal_text(g)
            );
        }
        g.decides
            .iter()
            .map(|b| b.origin.describe.clone())
            .collect()
    };
    assert_eq!(under("in-the-goal").len(), 1);
    assert_eq!(under("in-a-let").len(), 1);
    let k2 = under("k2");
    assert!(k2.len() == 1 && k2[0].contains("{b}"), "{k2:?}");
    // (both blanks of its second call are filled as where nothing is carried, from the induction hypothesis, matches §11.2, §11.8: nothing is left to wait)
    let f = decl(&c, "f");
    assert!(f.status == Status::HasHoles && f.assumed && f.obligations.is_empty());
    // a hole in the header of the block around it is no hole of the body's: the blank is an obligation, and nothing breaks
    let m1 = decl(&c, "m1");
    assert!(
        !m1.assumed && m1.obligations.len() == 1,
        "{:?}",
        m1.obligations
    );
    assert!(m1.errors.is_empty(), "{:?}", m1.errors);
    assert!(m1.goals.iter().all(|g| g.decides.is_empty()));
    let apart = decl(&c, "apart");
    assert_eq!(apart.status, Status::HasHoles);
    assert!(
        apart.stands_in_refused() && apart.obligations.len() == 1,
        "{:?}",
        apart.obligations
    );
    assert!(apart.goals.iter().all(|g| g.decides.is_empty()));
}

/// The parts of one blank that wait for a hole share a line.
#[test]
fn the_parts_of_a_blank_that_wait_share_a_line() {
    let text = "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  a : N\n  b : N\n  c : N\n\n\
                data P (x y : N) : Type 0 where\n\nf : {r s : R} → Id N r.a z → Id N s.a z → (P r.b r.c → P s.b s.c) → N\nf e d p = z\n\ng : N\ng = f refl refl ?\n";
    let c = check_src(text.to_string(), true);
    let goal = &decl(&c, "g").goals[0];
    let shown = crate::report::goal_text(goal);
    let waits: Vec<&str> = (shown.lines())
        .filter(|line| line.contains("waits for this hole"))
        .collect();
    assert_eq!((goal.decides.len(), waits.len()), (4, 2), "{shown}");
    for blank in &goal.decides {
        assert!(waits.iter().any(|it| it.contains(&blank.id)), "{shown}");
    }
}

/// What stands in a term that waits hangs on the hole only where something is compared with the term (spec §5.7). In each declaration the hole is the first
/// argument of a call whose type names it, so the call waits until that type is known to be the one expected. In the first group nothing is
/// compared with the call, and no filling of the hole decides the blank that stands in it, or in its type: the blank is told, as where no
/// hole stands. (In `only-a-universe-waits-for-the-term` a wrapper's implicit type holds the call, and whether that type lies in its universe waits
/// for the call: that is no comparison with the call.) In the second group a later argument's type, an equation or a path case's face is compared with the call. That comparison may
/// decide the blank (`the-comparison-decides-it`, whose filled twin is admitted) or throw it away (`the-comparison-drops-it`, whose filled
/// twin is told): antt does not tell the two apart, as with a blank on a side of a comparison that waits for the hole itself, so the blank is
/// listed under the goal, and in the second case it is told a round later.
#[test]
fn a_term_that_waits_counts_only_where_something_is_compared_with_it() {
    let text = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Px : ℕ → Type 0 where
  px : (n : ℕ) → Px n

data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q n

abbrev K : (A : Type 0) → ℕ → ℕ
K A n = n

abbrev g : (n : ℕ) → {k : ℕ} → Px k → Q n
g n p = q n

abbrev g2 : (n : ℕ) → ℕ → Q n
g2 n m = q n

abbrev h : Q (suc zero) → ℕ
h x = zero

abbrev g3 : (n : ℕ) → (ℕ → ℕ) → Q n
g3 n f = q n

data R : ℕ → Type 0 where
  r : (n : ℕ) → R n

abbrev evq : {n : ℕ} → Q n → ℕ
evq (q n) = n

abbrev g6 : (x : Q (suc zero)) → ℕ → R (evq x)
g6 x m = r (evq x)

abbrev hr : R (suc zero) → ℕ
hr y = zero

data R2 : ℕ → ℕ → Type 0 where
  r2 : (a b : ℕ) → R2 a b

abbrev dq : (x : Q (suc zero)) → Px (evq x) → ℕ
dq x p = zero

abbrev cz : {n : ℕ} → Q n → ℕ
cz (q n) = zero

abbrev dc : (x : Q (suc zero)) → Px (cz x) → ℕ
dc x p = zero

data EQ (a : Q (suc zero)) : Q (suc zero) → Type 0 where
  rfq : EQ a a

abbrev eqq : (x y : Q (suc zero)) → EQ x y → ℕ
eqq x y e = zero

abbrev pick : {k : ℕ} → R2 (suc zero) k → ℕ
pick p = zero

record Rc : Type 0 where
  a : ℕ
  b : ℕ

abbrev g9 : (n : ℕ) → Rc → Q n
g9 n x = q n

data Qf : ℕ → Type 0 where
  qf : (n k : ℕ) → Qf n

abbrev gk : (n : ℕ) → {k : ℕ} → Px k → Qf n
gk n {k} p = qf n k

data EQf (a : Qf (suc zero)) : Qf (suc zero) → Type 0 where
  rff : EQf a a

abbrev eqf : (x y : Qf (suc zero)) → EQf x y → ℕ
eqf x y e = zero

data T2 (k : ℕ) : ℕ → Type 0 where
  mk2 : (n : ℕ) → T2 k n

abbrev gt : (n : ℕ) → {j : ℕ} → T2 j n
gt n = mk2 n

abbrev pk : {k : ℕ} → T2 k (suc zero) → ℕ
pk p = zero

abbrev tf : ℕ → Type 0
tf zero = ℕ
tf (suc n) = ℕ

abbrev kk : (b : ℕ) → tf b
kk zero = zero
kk (suc n) = zero

abbrev usea : (a : ℕ) → Px a → ℕ
usea a p = a

data S : Type 0 where
  base : S
  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]

record Rr (k n : ℕ) : Type 0 where
  f : ℕ

abbrev gr : (n : ℕ) → {j : ℕ} → Rr j n
gr n {j} = record { f = j }

data Eqn (a : ℕ) : ℕ → Type 0 where
  rfe : Eqn a a

abbrev hd : {k : ℕ} → (x : Rr k (suc zero)) → (m : ℕ) → Eqn m (suc x.f) → ℕ
hd x m e = zero

abbrev hd2 : {k : ℕ} → (m : ℕ) → (x : Rr k (suc zero)) → Eqn m (suc x.f) → ℕ
hd2 m x e = zero

abbrev idz : {A : Type 0} → A → A
idz x = x

abbrev g7 : (x : Q (suc zero)) → R (evq x)
g7 x = r (evq x)

abbrev in-another-argument : ℕ
in-another-argument = h (g ? (px _))

abbrev only-a-universe-waits-for-the-term : ℕ
only-a-universe-waits-for-the-term = let z = idz (g7 (g ? (px _))) in zero

abbrev filled-under-the-wrapper : ℕ
filled-under-the-wrapper = let z = idz (g7 (g (suc zero) (px _))) in zero

abbrev the-whole-clause : Q (suc zero)
the-whole-clause = g ? (px _)

abbrev under-a-lambda : Q (suc zero)
under-a-lambda = g3 ? (λ y. K _ y)

abbrev in-an-elims-case : ℕ → Q (suc zero)
in-an-elims-case x = g2 ? (elim x [ zero ↦ K _ zero | suc m ↦ zero ])

abbrev in-a-records-field : Q (suc zero)
in-a-records-field = g9 ? (record { a = K _ zero; b = zero })

abbrev in-the-outer-term : ℕ
in-the-outer-term = hr (g6 (g2 ? zero) (K _ zero))

abbrev a-term-waits-for-it : Q (suc zero)
a-term-waits-for-it = g2 ? (let b : ℕ = _ in usea (kk b) (px b))

abbrev in-the-terms-type : ℕ
in-the-terms-type = pk (gt ?)

abbrev in-the-terms-type-too : ℕ
in-the-terms-type-too = pick (r2 ? _)

abbrev the-comparison-decides-it : ℕ
the-comparison-decides-it = eqf (gk ? (px _)) (qf (suc zero) (suc zero)) rff

abbrev the-comparison-drops-it : ℕ
the-comparison-drops-it = dq (g2 ? (K _ zero)) (px (suc zero))

abbrev a-head-drops-the-term : ℕ
a-head-drops-the-term = dc (g2 ? (K _ zero)) (px zero)

abbrev two-terms-that-wait : ℕ
two-terms-that-wait = eqq (g2 ? (K _ zero)) (g2 ? zero) rfq

abbrev on-a-side-of-a-later-holes : ℕ
on-a-side-of-a-later-holes = hd (gr ?) ? rfe

abbrev on-a-side-of-an-earlier-holes : ℕ
on-a-side-of-an-earlier-holes = hd2 ? (gr ?) rfe

abbrev both-filled : ℕ
both-filled = hd (gr (suc zero)) (suc (suc zero)) rfe

abbrev filled-and-decided : ℕ
filled-and-decided = eqf (gk (suc zero) (px _)) (qf (suc zero) (suc zero)) rff

abbrev filled-and-told : ℕ
filled-and-told = h (g (suc zero) (px _))

abbrev filled-and-dropped : ℕ
filled-and-dropped = dq (g2 (suc zero) (K _ zero)) (px (suc zero))

abbrev in-a-helper : Q (suc zero)
in-a-helper = helper
  where
    helper : Q (suc zero)
    helper = g2 ? (K _ zero)

abbrev across-a-face : S → Q (suc zero)
across-a-face base = g2 ? zero
across-a-face (loop i) = g2 (suc zero) (K _ zero)
";
    let c = check_src(text.to_string(), true);
    for name in [
        "in-another-argument",
        "only-a-universe-waits-for-the-term",
        "the-whole-clause",
        "under-a-lambda",
        "in-an-elims-case",
        "in-a-records-field",
        "in-a-helper",
        "in-the-outer-term",
        "a-term-waits-for-it",
        "in-the-terms-type",
        "in-the-terms-type-too",
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::HasHoles, "{name}");
        assert!(
            d.stands_in_refused() && d.obligations.len() == 1,
            "{name}: {:?}",
            d.obligations
        );
        assert!(d.goals.iter().all(|g| g.decides.is_empty()), "{name}");
    }
    for name in [
        "the-comparison-decides-it",
        "the-comparison-drops-it",
        "a-head-drops-the-term",
        "two-terms-that-wait",
        "across-a-face",
        // (These two stood before the rule: the term that waits for the one hole stands on a side of a comparison that waits for the other, and the
        // blank in its type. A form of the rule lost the first of them, and not the second: which hole comes first must not matter.)
        "on-a-side-of-a-later-holes",
        "on-a-side-of-an-earlier-holes",
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::HasHoles, "{name}");
        assert!(
            d.assumed && d.obligations.is_empty(),
            "{name}: {:?}",
            d.obligations
        );
        let listed: usize = d.goals.iter().map(|g| g.decides.len()).sum();
        assert_eq!(listed, 1, "{name}");
    }
    assert_eq!(decl(&c, "filled-and-decided").status, Status::Admitted);
    assert_eq!(decl(&c, "both-filled").status, Status::Admitted);
    for name in [
        "filled-and-told",
        "filled-and-dropped",
        "filled-under-the-wrapper",
    ] {
        let d = decl(&c, name);
        assert_ne!(d.status, Status::Admitted, "{name}");
        assert_eq!(d.obligations.len(), 1, "{name}: {:?}", d.obligations);
    }
}

/// A blank stands under the hole in whose goal it stands, though another hole reaches it first. In the block below, the face of
/// `h2`'s path case is compared with `h1`'s case, and that comparison waits for `h1`'s hole, which comes first in the text and whose
/// filling decides nothing of `{X}`. With probes around the two, the blank is told as well: the run that judges a probe keeps the goals
/// inside the probe alone. A blank of the contents that goes with a hole outside them is told with the probe. (That a COMPARISON of that run waits for the other probe's hole is told with the probe too,
/// in other words: docs/elaborator/s4 §4.7, `owed`.)
#[test]
fn a_blank_stands_under_the_hole_whose_goal_holds_it() {
    // the goals of the block: whether the goal stands in `h2`'s path case, what waits for it, and what its probe leaves unchecked
    type Told = Vec<(bool, Vec<String>, Option<String>)>;
    let told = |first: &str, second: &str| -> Told {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev cst : {{X : Type 0}} → X → ℕ → ℕ
cst x y = y

abbrev cst2 : {{X Y : Type 0}} → X → Y → ℕ → ℕ
cst2 x w y = y

mutual
  data S1 (A : Type 0) : Type 0 where
    s1 : A → S1 A
  data S2 (A : Type 0) : Type 0 where
    s2 : S1 A → S2 A
    s2p : (k : A) (i : 𝕀) → S2 A [ i = 0 ↦ s2 (s1 k) | i = 1 ↦ s2 (s1 k) ]

abbrev mutual
  h1 : (A : Type 0) → S1 A → ℕ → ℕ
  h1 A (s1 k) y = {first}
  h2 : (A : Type 0) → S2 A → ℕ → ℕ
  h2 A (s2 x) y = h1 A x y
  h2 A (s2p k i) y = {second}
"
        );
        let path_case = text.find("h2 A (s2p").expect("the path case") as u32;
        let c = check_src(text, true);
        let mut goals = Told::new();
        for name in ["h1", "h2"] {
            let d = decl(&c, name);
            assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
            assert!(d.obligations.is_empty(), "{name}: {:?}", d.obligations);
            for g in &d.goals {
                let waits = g.decides.iter().map(|b| b.origin.describe.clone());
                let unchecked = g.probe.as_ref().and_then(|p| p.unchecked.clone());
                goals.push((g.span.start > path_case, waits.collect(), unchecked));
            }
        }
        goals.sort();
        goals.dedup();
        goals
    };
    let plain = told("?", "cst ? y");
    let probes = told("{! cst k y !}", "{! cst ? y !}");
    for goals in [&plain, &probes] {
        let of_cst = |waits: &[String]| waits.len() == 1 && waits[0].contains("{X}");
        assert!(
            (goals.iter()).any(|(there, waits, _)| *there && of_cst(waits))
                && (goals.iter()).all(|(there, waits, _)| *there || waits.is_empty())
                && (goals.iter()).all(|(.., unchecked)| {
                    let of_a_comparison =
                        "with the contents in place not everything is checked yet";
                    (unchecked.as_ref()).is_none_or(|u| u.starts_with(of_a_comparison))
                }),
            "{plain:?}; {probes:?}"
        );
    }
    assert_eq!(plain.len(), 2, "{plain:?}");
    let beside = told("{! cst k y !}", "{! cst2 ? _ y !}");
    assert!(
        (beside.iter()).any(|(there, _, unchecked)| {
            *there
                && (unchecked.as_ref()).is_some_and(|u| {
                    u.contains("waits for a hole outside them: the implicit argument {Y} of `cst2`")
                })
        }),
        "{beside:?}"
    );
}

/// A variable that a hole may not use is listed at its type, also if a blank or another hole stands in that.
#[test]
fn a_variable_out_of_a_holes_reach_is_listed_at_its_type() {
    let text = "data N : Type 0 where\n  z : N\n\ninfixl 5 ◌⊗◌\ndata Q (B : Type 0) : Type 0 where\n  ◌⊗◌ : N → B → Q B\n\n\
                mp : {X Y : Type 0} → (X → Y) → X → N\nmp g x = z\n\nf : N\nf = mp (? ⊗◌) ?\n\n\
                g : N\ng = let h : ? → Q N = (? ⊗◌) in z\n";
    let c = check_src(text.to_string(), true);
    for name in ["f", "g"] {
        let lines = decl(&c, name).goals.iter().flat_map(|it| &it.context);
        let types = Vec::from_iter(lines.filter_map(|it| Some(&it.ty.as_ref()?.glued)));
        assert!(
            matches!(types[..], [it] if it.starts_with('?')),
            "{name}: {types:?}"
        );
    }
}

/// In a `where` function, as in a clause, a type that names the `let` of a hole is determined for a tactic.
#[test]
fn in_a_helper_a_type_names_the_let_of_a_hole() {
    let text = |end: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\nt : (g h : N → N) → ((x : N) → Path N (g x) (h x)) → N\nt g h up = w\n  where\n    \
             w : N\n    w = let x : N = ? in let a = up x in let c : Path N (g x) {end} = assumption in z\n"
        )
    };
    for (end, status) in [("(h x)", Status::HasHoles), ("z", Status::Rejected)] {
        assert_eq!(
            decl(&check_src(text(end), true), "t").status,
            status,
            "{end}"
        );
    }
}

/// A blank of an entry that the `let` of a hole decides is that `let` to the tactic, as if it were written.
#[test]
fn a_blank_of_an_entry_takes_the_let_of_a_hole() {
    let text = |left: &str, b: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata P (k : N) : Type 0 where\n  p : P k\n\n\
             t : (g : N) → ((m : N) → P m) → ((b : N) → P b → Path N g b) → N\n\
             t g all eq = let x : N = ? in let e : Path N {left} x = rw (eq {b} (all x)) in z\n"
        )
    };
    for b in ["x", "_"] {
        for (left, status) in [("g", Status::HasHoles), ("(s g)", Status::Rejected)] {
            assert_eq!(
                decl(&check_src(text(left, b), true), "t").status,
                status,
                "{left} {b}"
            );
        }
    }
}

/// A named hole keeps its name where another node has its place, as a statement of a `do` block does.
#[test]
fn a_named_hole_that_is_a_statement_keeps_its_name() {
    let text = "data N : Type 0 where\n  z : N\n\ninfixl 10 ◌>>◌\n◌>>◌ : N → N → N\na >> b = b\n\nh : N\nh = do\n  ?c\n  (?d)\n  ?\n  ?e\n";
    let c = check_src(text.to_string(), true);
    let names = Vec::from_iter(decl(&c, "h").goals.iter().map(|g| g.name.as_deref()));
    assert_eq!(names, [Some("c"), Some("d"), None, Some("e")]);
}

/// A blank of the body that waits for a hole in the signature is that hole's; another is owed.
#[test]
fn a_blank_of_the_body_waits_for_a_hole_in_the_signature() {
    let text = "data N : Type 0 where\n  z : N\n\ndata W : N → Type 0 where\n  w : (n : N) → W n\n\n\
                wF : {n : N} → N → W n\nwF {n = n} x = w n\n\nf : N → W ?\nf = wF\n\n\
                g : N → W ?\ng x = let y = wF x in wF x\n";
    let c = check_src(text.to_string(), true);
    let (f, g) = (decl(&c, "f"), decl(&c, "g"));
    assert_eq!((f.status, f.obligations.len()), (Status::HasHoles, 0));
    assert_eq!(f.goals[0].decides.len(), 1, "{:?}", f.goals);
    assert_eq!(g.obligations.len(), 1, "{:?}", g.obligations);
}

/// A probe that fits says which blank of its contents waits for a hole outside them; one that does not fit says only why.
#[test]
fn a_probe_tells_of_a_blank_that_waits_for_a_hole_outside_it_only_if_it_fits() {
    let probe = |t: &str| {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Px : ℕ → Type 0 where
  px : (n : ℕ) → Px n

data P2 : ℕ → ℕ → Type 0 where
  p2 : (n m : ℕ) → P2 n m

data Eqv : ℕ → ℕ → Type 0 where
  rf : {{n : ℕ}} → Eqv n n

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev px2 : {{m : ℕ}} → Px (suc m)
px2 {{m = m}} = px (suc m)

abbrev need : (n : ℕ) → Px n → ℕ
need n p = zero

abbrev mk2 : {{m : ℕ}} → (n : ℕ) → P2 n (suc m)
mk2 {{m = m}} n = p2 n (suc m)

abbrev need6 : {{b : ℕ}} → (a : ℕ) → P2 (plus b zero) a → Eqv b zero → ℕ
need6 a p e = zero

abbrev t : ℕ
t = {t}
"
        );
        let c = check_src(text, true);
        let probes = decl(&c, "t").goals.iter().filter_map(|g| g.probe.clone());
        let [p] = &probes.collect::<Vec<_>>()[..] else {
            panic!("one probe: {:?}", decl(&c, "t").goals)
        };
        p.clone()
    };
    let right = probe("need ? {! px2 !}");
    assert!(right.fits && right.error.is_none(), "{right:?}");
    assert_eq!(
        right.unchecked.as_deref(),
        Some(
            "with the contents in place something waits for a hole outside them: the implicit argument {m} of `px2`"
        ),
    );
    let wrong = probe("need6 ? {! mk2 (suc zero) !} rf");
    assert!(
        !wrong.fits && wrong.error.is_some() && wrong.unchecked.is_none(),
