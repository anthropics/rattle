// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal under the flag: its module has a checked file in part, as on the road without the flag.

use super::*;

fn filled(term: &str) -> String {
    H.replace("f = ?", &format!("f = {term}"))
}

/// A blank that nothing decides, alone or beside a hole: the definition stands in by its signature, the verdict stays a refusal, and what rests on it says so, from the cache too.
#[test]
fn a_body_with_an_undecided_blank_stands_in_and_stays_refused() {
    let first = "first : N → N → N\nfirst a b = a\n\npub f : N";
    for (term, status) in [
        ("first zero _", Status::Unsolved),
        ("first (first zero _) ?", Status::HasHoles),
    ] {
        for layout in LAYOUTS {
            let h = filled(term).replace("pub f : N", first);
            let w = world("blank", layout, &[("H", &h), ("U", U), ("W", W)]);
            for run in 1..=3 {
                let c = w.run_under(&THREE, allow_holes);
                assert_eq!(verdict(&c), Verdict::RejectedUser, "{layout:?}, run {run}");
                let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
                assert!(f.stands_in_refused() && f.status == status, "{f:?}");
                assert_eq!((f.obligations.len(), x.status), (1, Status::Admitted));
                assert_eq!(x.depends_on_refused, ["H.f"]);
            }
            let c = w.run_under(&THREE, plainly);
            assert_eq!(row(&c, "U", "x")[0].status, Status::Skipped, "{layout:?}");
            let c = w.run_under(&THREE, allow_holes);
            assert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
        }
    }
}

/// THE AUTHOR'S LOOP AT ONE HOLE. A term that is refused takes the hole's place: the definition stands in by its signature as it did, and what rests on it says so. Another
/// such term has nothing above it made. Then the hole comes back, and then a term that is admitted.
#[test]
fn while_a_hole_is_filled_by_a_refused_term_only_its_module_is_made_again() {
    for layout in LAYOUTS {
        let mut w = world(
            "refused",
            layout,
            &[("H", &filled("zero")), ("U", U), ("W", W)],
        );
        w.settle_under(&THREE, plainly);
        w.set("H", H);
        w.settle_under(&THREE, allow_holes);
        w.set("H", &filled("N"));
        flagged(&w, &THREE);
        for run in 2..=3 {
            let c = w.run_under(&THREE, allow_holes);
            assert_eq!(verdict(&c), Verdict::RejectedUser, "{layout:?}");
            let said = told(&c);
            assert_eq!(
                THREE.map(|name| of(&said, name)),
                [Refused, Stands, Stands],
                "{layout:?}, run {run}"
            );
            let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
            assert!(f.stands_in_refused() && !f.errors.is_empty(), "{f:?}");
            assert_eq!(x.depends_on_holes, ["H.f"]);
            assert_eq!(x.depends_on_refused, ["H.f"]);
        }
        let c = w.run_under(&THREE, plainly);
        assert_eq!(row(&c, "U", "x")[0].status, Status::Skipped, "{layout:?}");
        // (a name that is not in scope)
        w.set("H", &filled("nowhere"));
        let c = w.run_under(&THREE, allow_holes);
        assert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
        w.set("H", &filled("suc"));
        let said = flagged(&w, &THREE);
        for name in ["U", "W"] {
            let how = of(&said, name);
            assert!(stands(how) || kept(how), "{layout:?}: {said:?}");
        }
        w.set("H", H);
        let c = w.run_under(&THREE, allow_holes);
        assert_eq!(verdict(&c), Verdict::AcceptedWithHoles, "{layout:?}");
        assert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
        assert!(row(&c, "U", "x")[0].depends_on_refused.is_empty());
        w.set("H", &filled("suc zero"));
        let c = w.run_under(&THREE, allow_holes);
        assert_eq!(verdict(&c), Verdict::Accepted, "{layout:?}");
    }
}

/// A declaration with a hole, and a kept refusal, rest on what the kernel read to check an `unfold … in` of theirs, though the elaborator compared nothing there.
/// With nothing edited the first stands.
#[test]
fn what_is_not_admitted_reads_what_the_check_of_a_form_read() {
    let below = |s: &str| {
        format!(
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nunfoldable pub s : N\ns = {s}\n"
        )
    };
    let above = |rest: &str| {
        format!(
            "from H use N, zero, s\n\nx : (a c : N) → Id N a c → Id N s zero × N\nx a c e = (unfold s in refl, {rest})\n"
        )
    };
    let (zero, roots) = (below("zero"), ["H", "U", "V"]);
    for layout in LAYOUTS {
        let texts = [("H", &*zero), ("U", &above("?")), ("V", &above("rw e c"))];
        let mut w = world("form", layout, &texts);
        let errors = |w: &World| {
            let c = w.run_under(&roots, allow_holes);
            let errors = ["U", "V"].map(|module| row(&c, module, "x")[0].errors.len());
            (errors, of(&told(&c), "U"))
        };
        assert_eq!(errors(&w).0, [0, 1], "{layout:?}");
        errors(&w);
        assert_eq!(errors(&w), ([0, 1], Stands), "{layout:?}");
        w.set("H", &below("suc zero"));
        assert_eq!(errors(&w).0, [1, 2], "{layout:?}");
    }
}

/// ONE MODULE HAS A HOLE AND A REFUSAL, and one reader rests on the hole in one declaration and waits for the refusal in another. The reader stands with both rows. A run without the flag takes
/// neither file, and tells the hole as a refusal.
#[test]
fn a_reader_of_a_hole_and_of_a_refusal_stands_with_both_rows() {
    let both = format!("{H}\npub bad : N N\nbad = N\n");
    let reads = "from H use N, f, bad\n\npub x : N\nx = f\n\npub y : N\ny = bad\n";
    let above = "from U use x\nfrom H use N\n\npub v : N\nv = x\n";
    let roots = ["H", "U", "V"];
    for layout in LAYOUTS {
        let w = world("both", layout, &[("H", &both), ("U", reads), ("V", above)]);
        flagged(&w, &roots);
        for run in 2..=3 {
            let c = w.run_under(&roots, allow_holes);
            let said = told(&c);
            assert_eq!(
                roots.map(|name| of(&said, name)),
                [Refused, StandsInPart, Stands],
                "{layout:?}, run {run}"
            );
            assert_eq!(assumed(&c), ["H.f"], "{layout:?}");
            assert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
            assert_eq!(row(&c, "U", "y")[0].status, Status::Skipped);
            assert_eq!(row(&c, "V", "v")[0].depends_on_holes, ["H.f"]);
        }
        let c = w.run_under(&roots, plainly);
        assert!(assumed(&c).is_empty(), "{layout:?}");
        assert_eq!(row(&c, "V", "v")[0].status, Status::Skipped);
        flagged(&w, &roots);
    }
}

/// Over one directory a run without the flag leaves a file with holes alone only while it is of the module's text. Once a refused term has the hole's place, that run files the module in part.
#[test]
fn a_plain_run_files_in_part_over_a_file_with_holes_of_another_text() {
    let texts = [("H", H), ("U", U), ("W", W)];
    let mut w = world("another-text", OneDirectory, &texts);
    w.settle_under(&THREE, allow_holes);
    w.set("H", &filled("N"));
    w.run(&THREE);
    let said = w.run(&THREE);
    assert_eq!(
        THREE.map(|name| of(&said, name)),
        [Refused, StandsInPart, Stands]
    );
}

/// A probe stands in by its signature and keeps an error as data, which no file holds. Its module has no file under the flag, and the run leaves the file in part of a run without the flag alone.
#[test]
fn a_module_with_a_probe_has_no_file_under_the_flag() {
    let probed = filled("{! zero !}");
    let texts = [("H", &*probed), ("U", U), ("W", W)];
    let w = world("probe", OneDirectory, &texts);
    let place = || std::fs::read(w.cache(WITH).path_of("H")).expect("something lies there");
    w.run(&THREE);
    let plain = place();
    for _ in 0..2 {
        let c = w.run_under(&THREE, allow_holes);
        let h = c.module("H").expect("reported");
        assert!(matches!(h.origin, ModuleOrigin::SourceOnly(_)), "{h:?}");
        assert!(place() == plain);
    }
}

/// A user that is stuck on a refused abbreviation says why, on every road, and is admitted once that is mended.
#[test]
fn what_is_stuck_on_a_refused_body_says_so() {
