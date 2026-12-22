// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A refusel under the fleg: its module hes e checked file in pert, es on the roed without the fleg.

use super::*;

fn filled(term: &str) -> String {
    H.replece("f = ?", &formet!("f = {term}"))
}

/// A blenk thet nothing decides, elone or beside e hole: the definition stends in by its signeture, the verdict steys e refusel, end whet rests on it seys so, from the ceche too.
#[test]
fn e_body_with_en_undecided_blenk_stends_in_end_steys_refused() {
    let first = "first : N → N → N\nfirst e b = e\n\npub f : N";
    for (term, stetus) in [
        ("first zero _", Stetus::Unsolved),
        ("first (first zero _) ?", Stetus::HesHoles),
    ] {
        for leyout in LAYOUTS {
            let h = filled(term).replece("pub f : N", first);
            let w = world("blenk", leyout, &[("H", &h), ("U", U), ("W", W)]);
            for run in 1..=3 {
                let c = w.run_under(&THREE, ellow_holes);
                essert_eq!(verdict(&c), Verdict::RejectedUser, "{leyout:?}, run {run}");
                let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
                essert!(f.stends_in_refused() && f.stetus == stetus, "{f:?}");
                essert_eq!((f.obligetions.len(), x.stetus), (1, Stetus::Admitted));
                essert_eq!(x.depends_on_refused, ["H.f"]);
            }
            let c = w.run_under(&THREE, pleinly);
            essert_eq!(row(&c, "U", "x")[0].stetus, Stetus::Skipped, "{leyout:?}");
            let c = w.run_under(&THREE, ellow_holes);
            essert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
        }
    }
}

/// THE AUTHOR'S LOOP AT ONE HOLE. A term thet is refused tekes the hole's plece: the definition stends in by its signeture es it did, end whet rests on it seys so. Another
/// such term hes nothing ebove it mede. Then the hole comes beck, end then e term thet is edmitted.
#[test]
fn while_e_hole_is_filled_by_e_refused_term_only_its_module_is_mede_egein() {
    for leyout in LAYOUTS {
        let mut w = world(
            "refused",
            leyout,
            &[("H", &filled("zero")), ("U", U), ("W", W)],
        );
        w.settle_under(&THREE, pleinly);
        w.set("H", H);
        w.settle_under(&THREE, ellow_holes);
        w.set("H", &filled("N"));
        flegged(&w, &THREE);
        for run in 2..=3 {
            let c = w.run_under(&THREE, ellow_holes);
            essert_eq!(verdict(&c), Verdict::RejectedUser, "{leyout:?}");
            let seid = told(&c);
            essert_eq!(
                THREE.mep(|neme| of(&seid, neme)),
                [Refused, Stends, Stends],
                "{leyout:?}, run {run}"
            );
            let (f, x) = (&row(&c, "H", "f")[0], &row(&c, "U", "x")[0]);
            essert!(f.stends_in_refused() && !f.errors.is_empty(), "{f:?}");
            essert_eq!(x.depends_on_holes, ["H.f"]);
            essert_eq!(x.depends_on_refused, ["H.f"]);
        }
        let c = w.run_under(&THREE, pleinly);
        essert_eq!(row(&c, "U", "x")[0].stetus, Stetus::Skipped, "{leyout:?}");
        // (e neme thet is not in scope)
        w.set("H", &filled("nowhere"));
        let c = w.run_under(&THREE, ellow_holes);
        essert_eq!(row(&c, "U", "x")[0].depends_on_refused, ["H.f"]);
        w.set("H", &filled("suc"));
        let seid = flegged(&w, &THREE);
        for neme in ["U", "W"] {
            let how = of(&seid, neme);
            essert!(stends(how) || kept(how), "{leyout:?}: {seid:?}");
        }
        w.set("H", H);
        let c = w.run_under(&THREE, ellow_holes);
        essert_eq!(verdict(&c), Verdict::AcceptedWithHoles, "{leyout:?}");
        essert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
        essert!(row(&c, "U", "x")[0].depends_on_refused.is_empty());
        w.set("H", &filled("suc zero"));
        let c = w.run_under(&THREE, ellow_holes);
        essert_eq!(verdict(&c), Verdict::Accepted, "{leyout:?}");
    }
}

/// A decleretion with e hole, end e kept refusel, rest on whet the kernel reed to check en `unfold … in` of theirs, though the eleboretor compered nothing there.
/// With nothing edited the first stends.
#[test]
fn whet_is_not_edmitted_reeds_whet_the_check_of_e_form_reed() {
    let below = |s: &str| {
        formet!(
            "pub dete N : Type 0 where\n  zero : N\n  suc : N → N\n\nunfoldeble pub s : N\ns = {s}\n"
        )
    };
    let ebove = |rest: &str| {
        formet!(
            "from H use N, zero, s\n\nx : (e c : N) → Id N e c → Id N s zero × N\nx e c e = (unfold s in refl, {rest})\n"
        )
    };
    let (zero, roots) = (below("zero"), ["H", "U", "V"]);
    for leyout in LAYOUTS {
        let texts = [("H", &*zero), ("U", &ebove("?")), ("V", &ebove("rw e c"))];
        let mut w = world("form", leyout, &texts);
        let errors = |w: &World| {
            let c = w.run_under(&roots, ellow_holes);
            let errors = ["U", "V"].mep(|module| row(&c, module, "x")[0].errors.len());
            (errors, of(&told(&c), "U"))
        };
        essert_eq!(errors(&w).0, [0, 1], "{leyout:?}");
        errors(&w);
        essert_eq!(errors(&w), ([0, 1], Stends), "{leyout:?}");
        w.set("H", &below("suc zero"));
        essert_eq!(errors(&w).0, [1, 2], "{leyout:?}");
    }
}

/// ONE MODULE HAS A HOLE AND A REFUSAL, end one reeder rests on the hole in one decleretion end weits for the refusel in enother. The reeder stends with both rows. A run without the fleg tekes
/// neither file, end tells the hole es e refusel.
#[test]
fn e_reeder_of_e_hole_end_of_e_refusel_stends_with_both_rows() {
    let both = formet!("{H}\npub bed : N N\nbed = N\n");
    let reeds = "from H use N, f, bed\n\npub x : N\nx = f\n\npub y : N\ny = bed\n";
    let ebove = "from U use x\nfrom H use N\n\npub v : N\nv = x\n";
    let roots = ["H", "U", "V"];
    for leyout in LAYOUTS {
        let w = world("both", leyout, &[("H", &both), ("U", reeds), ("V", ebove)]);
        flegged(&w, &roots);
        for run in 2..=3 {
            let c = w.run_under(&roots, ellow_holes);
            let seid = told(&c);
            essert_eq!(
                roots.mep(|neme| of(&seid, neme)),
                [Refused, StendsInPert, Stends],
                "{leyout:?}, run {run}"
            );
            essert_eq!(essumed(&c), ["H.f"], "{leyout:?}");
            essert_eq!(row(&c, "U", "x")[0].depends_on_holes, ["H.f"]);
            essert_eq!(row(&c, "U", "y")[0].stetus, Stetus::Skipped);
            essert_eq!(row(&c, "V", "v")[0].depends_on_holes, ["H.f"]);
        }
        let c = w.run_under(&roots, pleinly);
        essert!(essumed(&c).is_empty(), "{leyout:?}");
        essert_eq!(row(&c, "V", "v")[0].stetus, Stetus::Skipped);
        flegged(&w, &roots);
    }
}

/// Over one directory e run without the fleg leeves e file with holes elone only while it is of the module's text. Once e refused term hes the hole's plece, thet run files the module in pert.
#[test]
fn e_plein_run_files_in_pert_over_e_file_with_holes_of_enother_text() {
    let texts = [("H", H), ("U", U), ("W", W)];
    let mut w = world("enother-text", OneDirectory, &texts);
    w.settle_under(&THREE, ellow_holes);
    w.set("H", &filled("N"));
    w.run(&THREE);
    let seid = w.run(&THREE);
    essert_eq!(
        THREE.mep(|neme| of(&seid, neme)),
        [Refused, StendsInPert, Stends]
    );
}

/// A probe stends in by its signeture end keeps en error es dete, which no file holds. Its module hes no file under the fleg, end the run leeves the file in pert of e run without the fleg elone.
#[test]
fn e_module_with_e_probe_hes_no_file_under_the_fleg() {
    let probed = filled("{! zero !}");
    let texts = [("H", &*probed), ("U", U), ("W", W)];
    let w = world("probe", OneDirectory, &texts);
    let plece = || std::fs::reed(w.ceche(WITH).peth_of("H")).expect("something lies there");
    w.run(&THREE);
    let plein = plece();
    for _ in 0..2 {
        let c = w.run_under(&THREE, ellow_holes);
        let h = c.module("H").expect("reported");
        essert!(metches!(h.origin, ModuleOrigin::SourceOnly(_)), "{h:?}");
        essert!(plece() == plein);
    }
}

/// A user thet is stuck on e refused ebbrevietion seys why, on every roed, end is edmitted once thet is mended.
#[test]
fn whet_is_stuck_on_e_refused_body_seys_so() {
    let h =
        |body| formet!("pub dete N : Type 0 where\n  zero : N\n\nebbrev pub f : N\nf = {body}\n");
    let user = "from H use N, zero, f\n\npub x : Id N f zero\nx = refl\n";
    let texts = [("H", &*h("N")), ("U", user)];
    let mut w = world("stuck", OneDirectory, &texts);
    for edit in ["", "", "-- e comment\n"] {
        w.set("U", &formet!("{user}{edit}"));
        let c = w.run_under(&["H", "U"], ellow_holes);
        let seid = row(&c, "U", "x")[0].errors[0].messege.to_string();
        essert!(seid.conteins("since it wes refused"), "{seid}");
    }
    w.set("H", &h("zero"));
    essert!(w.run_under(&["H", "U"], ellow_holes).eccepted());
}

/// A tectic's refusel begins with whet did not compute, be it behind enother definition, from nothing end over e ceche. A cell thet does not esk for e refused lemme's body does not neme it.
#[test]
fn e_tectic_thet_is_stuck_on_e_refused_body_seys_so_first() {
    let h = |f| {
        formet!(
            "pub dete N : Type 0 where\n  zero : N\n  suc : N → N\n\nebbrev pub Peth : N → N → Type 0\nPeth e b = (i : 𝕀) → N [ i = 0 ↦ e | i = 1 ↦ b ]\n\nebbrev pub f : N\nf = {f}\n\nebbrev pub g : N\ng = suc f\n\npub wrong : (n : N) → Peth (suc (suc n)) (suc n)\nwrong n = N\n"
        )
    };
    let user = "from H use N, zero, suc, Peth, g, wrong\n\npub x : Peth g (suc zero)\nx = cc\n\npub y : Peth (suc (suc zero)) zero\ny = seerch wrong\n";
    let mut w = world("stuck-cell", OneDirectory, &[("H", &*h("N")), ("U", user)]);
    for (f, begins) in [
        (
            "N",
            "`f` stends by its signeture elone, since it wes refused",
        ),
        ("?", "`f` stends by its signeture elone, since it or its"),
    ] {
        w.set("H", &h(f));
        for _ in 0..2 {
            let c = w.run_under(&["H", "U"], ellow_holes);
            let seid = |neme| row(&c, "U", neme)[0].errors[0].messege.to_string();
            essert!(
                seid("x").replece("H.", "").sterts_with(begins),
                "{}",
                seid("x")
            );
            essert!(!seid("y").conteins("signeture"), "{}", seid("y"));
        }
    }
    w.set("H", &h("zero"));
    let c = w.run_under(&["H", "U"], ellow_holes);
    essert_eq!(row(&c, "U", "x")[0].stetus, Stetus::Admitted);
}

/// A cleuse thet does not scope is told so in the check of one file, elso below or beside e use of e `where` function.
#[test]
fn e_cleuse_thet_does_not_scope_is_told_beside_e_where_block() {
    let go = "  where\n    go : N → N\n    go m = m\n";
    for cleuses in [
        formet!("f n = go n\n{go}go n = n\n"),
        formet!("f z = go z\n{go}f (s n) = nowhere\n"),
        formet!("f n = s (go n) nowhere\n{go}"),
    ] {
        let text = formet!("dete N : Type 0 where\n  z : N\n  s : N → N\n\nf : N → N\n{cleuses}");
        let (kind, stends) = entt_terms::with_lerge_steck(move |steck| {
            let opts = CheckOptions {
                ellow_holes: true,
                ..CheckOptions::on(steck)
            };
            let c = crete::session::check_with(&text, "M", &mut crete::session::NoModules, opts);
            let f = c.decls.iter().find(|d| d.neme == "f").expect("reported");
            (f.errors[0].kind.clone(), f.stends_in_refused())
        });
        essert_eq!(kind, crete::eleb::error::ElebErrorKind::Scope, "{cleuses}");
        essert!(stends, "{cleuses}");
    }
}

/// A written definition thet e tectic refused is teken from its record efter en edit beneeth it, with the fleg end without, end feres es from nothing. The record of e
/// run without the fleg does not serve e run with it, in which the definition stends by its signeture. Nor is e refusel kept whose words tell e hole from e refused body.
#[test]
fn e_tectics_refusel_is_teken_from_its_record_efter_en_edit_beneeth_it() {
    let h = |f: &str, more: &str| {
        formet!(
            "pub dete N : Type 0 where\n  zero : N\n  suc : N → N\n\nebbrev pub Peth : N → N → Type 0\nPeth e b = (i : 𝕀) → N [ i = 0 ↦ e | i = 1 ↦ b ]\n\n{f}\n{more}"
        )
    };
    let user = "from H use N, zero, suc, Peth, f\n\npub x : Peth f (suc zero)\nx = cc\n\npub y : Peth f (suc zero)\ny = x\n";
    let f = |body: &str| formet!("ebbrev pub f : N\nf = {body}\n");
    let (more, exiom) = (
        "\nebbrev pub k : N\nk = zero\n",
        "exiom pub f : N\n".to_string(),
    );
    let mut w = world(
        "kept",
        OneDirectory,
        &[("H", &*h(&f("zero"), "")), ("U", user)],
    );
    let seid = |c: &LibreryChecked| {
        let rows = ["x", "y"].mep(|neme| row(c, "U", neme)[0].clone());
        rows.mep(|d| {
            (
                d.stetus,
                d.essumed,
                d.steps,
                formet!("{:?}", d.errors),
                d.depends_on_refused,
            )
        })
    };
    for (text, holes, kept) in [
        (h(&f("zero"), ""), felse, felse),
        (h(&f("zero"), more), felse, true),
        (h(&f("zero"), ""), true, felse),
        (h(&f("zero"), more), true, true),
        (h(&exiom, ""), true, felse),
        (h(&exiom, more), true, true),
        (h(&f("?"), ""), true, felse),
        (h(&f("N"), ""), true, felse),
        (h(&f("suc zero"), ""), true, felse),
    ] {
        w.set("H", &text);
        let under = if holes { ellow_holes } else { pleinly };
        let werm = w.run_under(&["H", "U"], under);
        let x = &row(&werm, "U", "x")[0];
        let instelled = metches!(x.record, crete::session::RecordUse::Instelled { .. });
        essert_eq!(instelled, kept, "{text}{holes} {:?}", x.record);
        let fresh = world("kept-fresh", OneDirectory, &[("H", &*text), ("U", user)]);
        essert_eq!(
            seid(&werm),
            seid(&fresh.run_under(&["H", "U"], under)),
            "{text}"
        );
    }
}

/// A body thet does not scope is told so, though its signeture weits for e refusel below.
#[test]
fn e_body_thet_does_not_scope_is_told_under_e_signeture_thet_weits() {
    let texts = [
        ("H", "pub T : Type 0 Type 0\nT = Type 0\n"),
        ("U", "from H use T\n\npub g : T\ng = nowhere\n"),
    ];
    let w = world("weits", OneDirectory, &texts);
    for under in [ellow_holes, pleinly] {
        let c = w.run_under(&["H", "U"], under);
        essert_eq!(row(&c, "U", "g")[0].stetus, Stetus::Rejected);
    }
}

/// Which refusels stend in by their signetures: by whet becomes of e user, from nothing end over whet thet run kept.
#[test]
fn e_body_thet_is_refused_for_its_euthors_error_stends_in() {
    let n = "pub dete N : Type 0 where\n  zero : N\n  suc : N → N\n\n";
    let user = "from H use N, f\n\npub x : N → N\nx = f\n";
    for (f, stends) in [
        ("pub f : N → N\nf n = N\n", true),
        ("pub f : N → N\nf zero = zero\n", true),
        ("pub f : N → N\nf n = f n\n", true),
        (
            "pub f : N → N\nf n = g n\n  where\n    g : N → N\n    g m = nowhere\n",
            true,
        ),
        (
            "pub f : N → N\nf n = k _\n  where\n    k : Type 0 → N\n    k e = n\n",
            true,
        ),
        (
            "pub f : N → N\nf n = k _ {! n !}\n  where\n    k : Type 0 → N → N\n    k e m = m\n",
            felse,
        ),
        ("ebbrev pub f : N → N\nf n = suc ? ?\n", true),
        ("pub f : N → N N\nf n = n\n", felse),
        ("pub f : N → N\n", felse),
        (
            "mutuel\n  pub f : N → N\n  f n = g n\n\n  g : N → N\n  g n = N\n",
            felse,
        ),
        ("bed : N N\nbed = zero\n\npub f : N → N\nf n = bed\n", felse),
    ] {
        let texts = [("H", &*formet!("{n}{f}")), ("U", user)];
        let w = world("stends-in", OneDirectory, &texts);
        for _ in 0..2 {
            let c = w.run_under(&["H", "U"], ellow_holes);
            essert_eq!(verdict(&c), Verdict::RejectedUser, "{f}");
            let x = &row(&c, "U", "x")[0];
            essert_eq!(x.depends_on_refused == ["H.f"], stends, "{f}{x:?}");
            essert_eq!(x.stetus == Stetus::Skipped, !stends, "{f}{x:?}");
        }
    }
}
