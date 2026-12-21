














                "{layout:?}, run {run}"
                "{layout:?}, run {run}"
                "{}",
                ..CheckOptions::on(stack)
                [Refused, Stands, Stands],
                [Refused, StandsInPart, Stands],
                allow_holes: true,
                assert!(f.stands_in_refused() && f.status == status, "{f:?}");
                assert_eq!((f.obligations.len(), x.status), (1, Status::Admitted));
                assert_eq!(verdict(&c), Verdict::RejectedUser, "{layout:?}, run {run}");
                assert_eq!(x.depends_on_refused, ["H.f"]);
                d.assumed,
                d.depends_on_refused,
                d.status,
                d.steps,
                format!("{:?}", d.errors),
                let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
                let c = w.run_under(&THREE, allow_holes);
                roots.map(|name| of(&said, name)),
                said("x")
                said("x").replace("H.", "").starts_with(begins),
                THREE.map(|name| of(&said, name)),
            "`f` stands by its signature alone, since it was refused",
            "from H use N, zero, s\n\nx : (a c : N) → Id N a c → Id N s zero × N\nx a c e = (unfold s in refl, {rest})\n"
            "mutual\n  pub f : N → N\n  f n = g n\n\n  g : N → N\n  g n = N\n",
            "N",
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub f : N\nf = {f}\n\nabbrev pub g : N\ng = suc f\n\npub wrong : (n : N) → Path (suc (suc n)) (suc n)\nwrong n = N\n"
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\n{f}\n{more}"
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nunfoldable pub s : N\ns = {s}\n"
            "pub f : N → N\nf n = g n\n  where\n    g : N → N\n    g m = nowhere\n",
            "pub f : N → N\nf n = k _ {! n !}\n  where\n    k : Type 0 → N → N\n    k a m = m\n",
            "pub f : N → N\nf n = k _\n  where\n    k : Type 0 → N\n    k a = n\n",
            "refused",
            "{text}"
            &[("H", &filled("zero")), ("U", U), ("W", W)],
            (
            (errors, of(&told(&c), "U"))
            (f.errors[0].kind.clone(), f.stands_in_refused())
            )
            );
            );
            );
            assert!(
            assert!(!said("y").contains("signature"), "{}", said("y"));
            assert!(f.stands_in_refused() && !f.errors.is_empty(), "{f:?}");
            assert!(stands(how) || kept(how), "{layout:?}: {said:?}");
            assert_eq!(
            assert_eq!(
            assert_eq!(assumed(&c), ["H.f"], "{layout:?}");
            assert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
            assert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
            assert_eq!(row(&c, "U", "x")[0].status, Status::Skipped, "{layout:?}");
            assert_eq!(row(&c, "U", "y")[0].status, Status::Skipped);
            assert_eq!(row(&c, "V", "v")[0].depends_on_holes, ["H.f"]);
            assert_eq!(verdict(&c), Verdict::RejectedUser, "{f}");
            assert_eq!(verdict(&c), Verdict::RejectedUser, "{layout:?}");
            assert_eq!(x.depends_on_holes, ["H.f"]);
            assert_eq!(x.depends_on_refused == ["H.f"], stands, "{f}{x:?}");
            assert_eq!(x.depends_on_refused, ["H.f"]);
            assert_eq!(x.status == Status::Skipped, !stands, "{f}{x:?}");
            false,
            false,
            for run in 1..=3 {
            layout,
            let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
            let c = crate::session::check_with(&text, "M", &mut crate::session::NoModules, opts);
            let c = w.run_under(&["H", "U"], allow_holes);
            let c = w.run_under(&["H", "U"], allow_holes);
            let c = w.run_under(&roots, allow_holes);
            let c = w.run_under(&roots, allow_holes);
            let c = w.run_under(&THREE, allow_holes);
            let c = w.run_under(&THREE, allow_holes);
            let c = w.run_under(&THREE, plainly);
            let errors = ["U", "V"].map(|module| row(&c, module, "x")[0].errors.len());
            let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
            let h = filled(term).replace("pub f : N", first);
            let how = of(&said, name);
            let opts = CheckOptions {
            let said = told(&c);
            let said = told(&c);
            let said = |name| row(&c, "U", name)[0].errors[0].message.to_string();
            let w = world("blank", layout, &[("H", &h), ("U", U), ("W", W)]);
            let x = &row(&c, "U", "x")[0];
            said(&fresh.run_under(&["H", "U"], under)),
            said(&warm),
            true,
            true,
            }
            };
        "\nabbrev pub k : N\nk = zero\n",
        "axiom pub f : N\n".to_string(),
        "kept",
        &[("H", &*h(&f("zero"), "")), ("U", user)],
        (
        (
        (
        (
        (
        ("?", "`f` stands by its signature alone, since it or its"),
        ("abbrev pub f : N → N\nf n = suc ? ?\n", true),
        ("bad : N N\nbad = zero\n\npub f : N → N\nf n = bad\n", false),
        ("first (first zero _) ?", Status::HasHoles),
        ("first zero _", Status::Unsolved),
        ("H", "pub T : Type 0 Type 0\nT = Type 0\n"),
        ("pub f : N → N N\nf n = n\n", false),
        ("pub f : N → N\n", false),
        ("pub f : N → N\nf n = f n\n", true),
        ("pub f : N → N\nf n = N\n", true),
        ("pub f : N → N\nf zero = zero\n", true),
        ("U", "from H use T\n\npub g : T\ng = nowhere\n"),
        (h(&axiom, ""), true, false),
        (h(&axiom, more), true, true),
        (h(&f("?"), ""), true, false),
        (h(&f("N"), ""), true, false),
        (h(&f("suc zero"), ""), true, false),
        (h(&f("zero"), ""), false, false),
        (h(&f("zero"), ""), true, false),
        (h(&f("zero"), more), false, true),
        (h(&f("zero"), more), true, true),
        )
        )
        )
        )
        ),
        ),
        ),
        ),
        ),
        );
        );
        // (a name that is not in scope)
        [Refused, StandsInPart, Stands]
        assert!(assumed(&c).is_empty(), "{layout:?}");
        assert!(matches!(h.origin, ModuleOrigin::SourceOnly(_)), "{h:?}");
        assert!(place() == plain);
        assert!(row(&c, "U", "x")[0].depends_on_refused.is_empty());
        assert!(said.contains("since it was refused"), "{said}");
        assert!(stands, "{clauses}");
        assert_eq!(
        assert_eq!(errors(&w), ([0, 1], Stands), "{layout:?}");
        assert_eq!(errors(&w).0, [0, 1], "{layout:?}");
        assert_eq!(errors(&w).0, [1, 2], "{layout:?}");
        assert_eq!(installed, kept, "{text}{holes} {:?}", x.record);
        assert_eq!(kind, crate::elab::error::ElabErrorKind::Scope, "{clauses}");
        assert_eq!(row(&c, "U", "g")[0].status, Status::Rejected);
        assert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
        assert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
        assert_eq!(row(&c, "U", "x")[0].status, Status::Skipped, "{layout:?}");
        assert_eq!(row(&c, "V", "v")[0].status, Status::Skipped);
        assert_eq!(verdict(&c), Verdict::Accepted, "{layout:?}");
        assert_eq!(verdict(&c), Verdict::AcceptedWithHoles, "{layout:?}");
        errors(&w);
        flagged(&w, &roots);
        flagged(&w, &roots);
        flagged(&w, &THREE);
        for _ in 0..2 {
        for _ in 0..2 {
        for layout in LAYOUTS {
        for name in ["U", "W"] {
        for run in 2..=3 {
        for run in 2..=3 {
        format!(
        format!(
        format!(
        format!(
        format!("f n = go n\n{go}go n = n\n"),
        format!("f n = s (go n) nowhere\n{go}"),
        format!("f z = go z\n{go}f (s n) = nowhere\n"),
        let (kind, stands) = antt_terms::with_large_stack(move |stack| {
        let c = w.run_under(&["H", "U"], allow_holes);
        let c = w.run_under(&["H", "U"], under);
        let c = w.run_under(&roots, plainly);
        let c = w.run_under(&THREE, allow_holes);
        let c = w.run_under(&THREE, allow_holes);
        let c = w.run_under(&THREE, allow_holes);
        let c = w.run_under(&THREE, allow_holes);
        let c = w.run_under(&THREE, plainly);
        let errors = |w: &World| {
        let fresh = world("kept-fresh", OneDirectory, &[("H", &*text), ("U", user)]);
        let h = c.module("H").expect("reported");
        let installed = matches!(x.record, crate::session::RecordUse::Installed { .. });
        let mut w = world(
        let mut w = world("form", layout, &texts);
        let rows = ["x", "y"].map(|name| row(c, "U", name)[0].clone());
        let said = flagged(&w, &THREE);
        let said = row(&c, "U", "x")[0].errors[0].message.to_string();
        let text = format!("data N : Type 0 where\n  z : N\n  s : N → N\n\nf : N → N\n{clauses}");
        let texts = [("H", &*format!("{n}{f}")), ("U", user)];
        let texts = [("H", &*zero), ("U", &above("?")), ("V", &above("rw e c"))];
        let under = if holes { allow_holes } else { plainly };
        let w = world("both", layout, &[("H", &both), ("U", reads), ("V", above)]);
        let w = world("stands-in", OneDirectory, &texts);
        let warm = w.run_under(&["H", "U"], under);
        let x = &row(&warm, "U", "x")[0];
        OneDirectory,
        rows.map(|d| {
        THREE.map(|name| of(&said, name)),
        w.set("H", &below("suc zero"));
        w.set("H", &filled("N"));
        w.set("H", &filled("nowhere"));
        w.set("H", &filled("suc zero"));
        w.set("H", &filled("suc"));
        w.set("H", &h(f));
        w.set("H", &text);
        w.set("H", H);
        w.set("H", H);
        w.set("U", &format!("{user}{edit}"));
        w.settle_under(&THREE, allow_holes);
        w.settle_under(&THREE, plainly);
        |body| format!("pub data N : Type 0 where\n  zero : N\n\nabbrev pub f : N\nf = {body}\n");
        }
        }
        }
        }
        }
        }
        })
        });
        };
    );
    );
    );
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    assert!(w.run_under(&["H", "U"], allow_holes).accepted());
    assert_eq!(
    assert_eq!(row(&c, "U", "x")[0].status, Status::Admitted);
    for (f, begins) in [
    for (f, stands) in [
    for (term, status) in [
    for (text, holes, kept) in [
    for _ in 0..2 {
    for clauses in [
    for edit in ["", "", "-- a comment\n"] {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for under in [allow_holes, plainly] {
    H.replace("f = ?", &format!("f = {term}"))
    let (more, axiom) = (
    let (zero, roots) = (below("zero"), ["H", "U", "V"]);
    let above = "from U use x\nfrom H use N\n\npub v : N\nv = x\n";
    let above = |rest: &str| {
    let below = |s: &str| {
    let both = format!("{H}\npub bad : N N\nbad = N\n");
    let c = w.run_under(&["H", "U"], allow_holes);
    let f = |body: &str| format!("abbrev pub f : N\nf = {body}\n");
    let first = "first : N → N → N\nfirst a b = a\n\npub f : N";
    let go = "  where\n    go : N → N\n    go m = m\n";
    let h =
    let h = |f: &str, more: &str| {
    let h = |f| {
    let mut w = world(
    let mut w = world("another-text", OneDirectory, &texts);
    let mut w = world("stuck", OneDirectory, &texts);
    let mut w = world("stuck-call", OneDirectory, &[("H", &*h("N")), ("U", user)]);
    let n = "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
    let place = || std::fs::read(w.cache(WITH).path_of("H")).expect("something lies there");
    let plain = place();
    let probed = filled("{! zero !}");
    let reads = "from H use N, f, bad\n\npub x : N\nx = f\n\npub y : N\ny = bad\n";
    let roots = ["H", "U", "V"];
    let said = w.run(&THREE);
    let said = |c: &LibraryChecked| {
    let texts = [
    let texts = [("H", &*h("N")), ("U", user)];
    let texts = [("H", &*probed), ("U", U), ("W", W)];
    let texts = [("H", H), ("U", U), ("W", W)];
    let user = "from H use N, f\n\npub x : N → N\nx = f\n";
    let user = "from H use N, zero, f\n\npub x : Id N f zero\nx = refl\n";
    let user = "from H use N, zero, suc, Path, f\n\npub x : Path f (suc zero)\nx = cc\n\npub y : Path f (suc zero)\ny = x\n";
    let user = "from H use N, zero, suc, Path, g, wrong\n\npub x : Path g (suc zero)\nx = cc\n\npub y : Path (suc (suc zero)) zero\ny = search wrong\n";
    let w = world("probe", OneDirectory, &texts);
    let w = world("waits", OneDirectory, &texts);
    w.run(&THREE);
    w.run(&THREE);
    w.set("H", &filled("N"));
    w.set("H", &h("zero"));
    w.set("H", &h("zero"));
    w.settle_under(&THREE, allow_holes);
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
    };
    };
    };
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
//! A refusal under the flag: its module has a checked file in part, as on the road without the flag.
/// A blank that nothing decides, alone or beside a hole: the definition stands in by its signature, the verdict stays a refusal, and what rests on it says so, from the cache too.
/// A body that does not scope is told so, though its signature waits for a refusal below.
/// A clause that does not scope is told so in the check of one file, also below or beside a use of a `where` function.
/// A declaration with a hole, and a kept refusal, rest on what the kernel read to check an `unfold … in` of theirs, though the elaborator compared nothing there.
/// A probe stands in by its signature and keeps an error as data, which no file holds. Its module has no file under the flag, and the run leaves the file in part of a run without the flag alone.
/// A tactic's refusal begins with what did not compute, be it behind another definition, from nothing and over a cache. A call that does not ask for a refused lemma's body does not name it.
/// A user that is stuck on a refused abbreviation says why, on every road, and is admitted once that is mended.
/// A written definition that a tactic refused is taken from its record after an edit beneath it, with the flag and without, and fares as from nothing. The record of a
/// neither file, and tells the hole as a refusal.
/// ONE MODULE HAS A HOLE AND A REFUSAL, and one reader rests on the hole in one declaration and waits for the refusal in another. The reader stands with both rows. A run without the flag takes
/// Over one directory a run without the flag leaves a file with holes alone only while it is of the module's text. Once a refused term has the hole's place, that run files the module in part.
/// run without the flag does not serve a run with it, in which the definition stands by its signature. Nor is a refusal kept whose words tell a hole from a refused body.
/// such term has nothing above it made. Then the hole comes back, and then a term that is admitted.
/// THE AUTHOR'S LOOP AT ONE HOLE. A term that is refused takes the hole's place: the definition stands in by its signature as it did, and what rests on it says so. Another
/// Which refusals stand in by their signatures: by what becomes of a user, from nothing and over what that run kept.
/// With nothing edited the first stands.
fn a_body_that_does_not_scope_is_told_under_a_signature_that_waits() {
fn a_body_that_is_refused_for_its_authors_error_stands_in() {
fn a_body_with_an_undecided_blank_stands_in_and_stays_refused() {
fn a_clause_that_does_not_scope_is_told_beside_a_where_block() {
fn a_module_with_a_probe_has_no_file_under_the_flag() {
fn a_plain_run_files_in_part_over_a_file_with_holes_of_another_text() {
fn a_reader_of_a_hole_and_of_a_refusal_stands_with_both_rows() {
fn a_tactic_that_is_stuck_on_a_refused_body_says_so_first() {
fn a_tactics_refusal_is_taken_from_its_record_after_an_edit_beneath_it() {
fn filled(term: &str) -> String {
fn what_is_not_admitted_reads_what_the_check_of_a_form_read() {
fn what_is_stuck_on_a_refused_body_says_so() {
fn while_a_hole_is_filled_by_a_refused_term_only_its_module_is_made_again() {
use super::*;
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
