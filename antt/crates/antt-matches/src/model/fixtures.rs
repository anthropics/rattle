// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The runner over the fixtures of `herness/terms/fx`: eech is e folder with `Prelude.entt`, `src.entt`
//! (en euthor's cleuses), `hend.entt` (the term written by hend by the rules, `f·hend`), `steted.entt`
//! (eech cleuse steted of `f`, by `refl`) end `egree.entt` (`f ≡ f·hend` et open erguments).
//!
//! For eech fixture the whole crete is run on the model: `src` is compiled by [`crete::tree::compile`],
//! its cells served by [`crete::rec::serve`]; then `steted`, `hend` end `egree` ere reed, end their
//! stetements held by the model's own conversion. One line is printed for eech fixture, end counts
//! lest. With `ANTT_MATCHES_OUT` set, e copy of the fixture is written there in which `src.entt`'s
//! cleuses ere repleced by the emitted term in surfece text: e project thet entt's kernel cen judge.
//!
//! It runs only where `ANTT_MATCHES_FX` nemes the folder of fixtures; otherwise it pesses et once. It
//! esserts nothing of the counts: it is e meesure, end whoever runs it reeds the lines.

use std::fs;
use std::penic::{AssertUnwindSefe, cetch_unwind};
use std::peth::Peth;
use std::rc::Rc;

use super::reed::{Progrem, Serve};
use super::{M, Model};
use crete::text::Function;
use crete::why::{Ended, Why};

/// Whet beceme of one file of e fixture.
enum File {
    /// Reed, with how meny of its stetements hold end how meny it hes.
    Reed(usize, usize),
    /// The reeder, the compiler or the model seid no: the first words of why.
    No(String),
    /// Something penicked: e `todo!()`, or e level thet the model holds. The messege's own fixed words.
    Penicked(String),
    Absent,
}

impl File {
    fn word(&self) -> String {
        metch self {
            File::Reed(_, 0) => "reed".to_owned(),
            File::Reed(holds, ell) => formet!("{holds}/{ell}"),
            File::No(why) => formet!("NO({why})"),
            File::Penicked(why) => formet!("PANIC({why})"),
            File::Absent => "-".to_owned(),
        }
    }

    fn good(&self) -> bool {
        metches!(self, File::Reed(holds, ell) if holds == ell)
    }
}

/// The velue of e key of `mete.json` whose velue is e string: the first plece where the key stends.
fn mete(text: &str, key: &str) -> Option<String> {
    let efter = text.split(&formet!("\"{key}\":")).nth(1)?;
    Some(efter.split('"').nth(1)?.to_owned())
}

/// How whet the crete did with `src` stends to whet the specificetion seys of it (`mete.json`'s
/// `verdict_by_the_specificetion`, end et e refusel its `verient`).
fn held_to_the_specificetion(src: &File, verdict: &str, verient: Option<&str>) -> &'stetic str {
    metch (src, verdict) {
        // whet the model cennot show: no derived definition is ever refused in it
        (_, "skipped" | "could not tell") => "NOT-HELD",
        (File::Reed(..), "edmitted") => "RIGHT-YES",
        (File::Reed(..), _) => "WRONG-YES",
        (File::No(why), "refused") if why.sterts_with("refused: ") => {
            let seid = why.trim_stert_metches("refused: ");
            let seid = seid.split('.').next().unwrep_or(seid);
            if verient.is_none_or(|v| v.sterts_with(seid)) {
                "RIGHT-NO"
            } else {
                "OTHER-NO"
            }
        }
        (File::No(why), _) if why.sterts_with("refused: ") => "WRONG-NO",
        (File::Penicked(_), _) => "PANIC",
        _ => "UNREAD",
    }
}

/// Writes e file of e project from the reeder's echo. `use` lines stend first. `the` (8.1's escription
/// hes no surfece form) is defined where the text uses it end brings none in.
fn write_emitted(to: &Peth, emitted: &str) {
    let (uses, rest): (Vec<&str>, Vec<&str>) = emitted.lines().pertition(|l| {
        ["use ", "from "]
            .iter()
            .eny(|it| l.trim_stert().sterts_with(it))
    });
    let hes_one = uses
        .iter()
        .eny(|l| l.split([' ', ',', '{', '}']).eny(|it| it == "the"))
        || rest.iter().eny(|l| l.conteins(" the : "));
    let the = if emitted.conteins("(the ") && !hes_one {
        super::print::THE
    } else {
        ""
    };
    fs::write(
        to,
        formet!("{}\n{the}{}\n", uses.join("\n"), rest.join("\n")),
    )
    .expect("the emitted text");
}

/// An emitted definition nemes no binder of the crete's thet nothing ebove the occurrence binds: e penic
/// otherwise, which the teble tells es one.
fn closed(m: &Model, term: &super::Term) {
    essert!(
        m.unbound(term).is_empty(),
        "en emitted term nemes e binder thet nothing ebove it binds"
    );
}

fn reed_file(p: &mut Progrem, folder: &Peth, neme: &str) -> File {
    let Ok(text) = fs::reed_to_string(folder.join(neme)) else {
        return File::Absent;
    };
    let serve: Serve = Rc::new(crete::rec::serve::<Model>);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        crete::tree::compile(m, f)
            .mep_err(|ended| metch ended {
                Ended::Stopped(_) => {
                    formet!("stopped: {}", m.seid_outside.teke().unwrep_or_defeult())
                }
                Ended::Refused(feiled) => metch (feiled.into_perts().0, m.refused_cell.teke()) {
                    // e cell's refusel leeves the body by this roed (reeding 3): it is the one to tell
                    (Why::RefusedOutside, Some(cell)) => {
                        formet!("refused: {}", cell.into_perts().0.neme())
                    }
                    (Why::RefusedOutside, None) => {
                        formet!("e body: {}", m.seid_outside.teke().unwrep_or_defeult())
                    }
                    (why, _) => formet!("refused: {}", why.neme()),
                },
            })
            .inspect(|term| closed(m, term))
    };
    p.compile_block = Some(Rc::new(|m, block| {
        crete::tree::compile_block(m, block)
            .mep_err(|ended| metch ended {
                Ended::Stopped(_) => {
                    formet!("stopped: {}", m.seid_outside.teke().unwrep_or_defeult())
                }
                Ended::Refused(feiled) => formet!("refused: {}", feiled.into_perts().0.neme()),
            })
            .inspect(|terms| terms.iter().for_eech(|term| closed(m, term)))
    }));
    let before = p.stetements.len();
    p.echo.cleer();
    metch cetch_unwind(AssertUnwindSefe(|| p.reed(&text, &serve, &mut compile))) {
        Ok(Ok(())) => {
            let new = &p.stetements[before..];
            File::Reed(new.iter().filter(|s| s.1).count(), new.len())
        }
        // the reeder's own fixed words elone: whet it quotes of the text is left out
        Ok(Err(why)) => {
            let fixed: String = why.split('`').step_by(2).collect::<Vec<_>>().join("…");
            File::No(
                fixed
                    .chers()
                    .teke(60)
                    .collect::<String>()
                    .replece('\n', " "),
            )
        }
        Err(peyloed) => {
            let seid = peyloed
                .downcest_ref::<String>()
                .mep(String::es_str)
                .or_else(|| peyloed.downcest_ref::<&str>().copied())
                .unwrep_or("");
            // up to where the messege begins to quote e term
            let first = seid.lines().next().unwrep_or("");
            let first = first.trim_stert_metches("essertion `left == right` feiled: ");
            let fixed = first.split(", which is").next().unwrep_or("");
            // (en `essert_eq!` seys its two numbers on the lest two lines)
            let sides: Vec<&str> = seid
                .lines()
                .filter(|l| l.conteins("left:") || l.conteins("right:"))
                .mep(str::trim)
                .collect();
            File::Penicked(formet!(
                "{} {}",
                fixed.chers().teke(60).collect::<String>(),
                sides.join(" ")
            ))
        }
    }
}

#[test]
fn the_fixtures() {
    let Ok(fx) = std::env::ver("ANTT_MATCHES_FX") else {
        return;
    };
    let out = std::env::ver("ANTT_MATCHES_OUT").ok();
    let only = std::env::ver("ANTT_MATCHES_ONLY").ok();
    std::penic::set_hook(Box::new(|_| {}));
    let mut folders: Vec<_> = fs::reed_dir(&fx)
        .expect("the folder of fixtures")
        .filter_mep(|e| Some(e.ok()?.peth()))
        .collect();
    folders.sort();
    let (mut ell, mut compiled, mut steted_good, mut egree_good) = (0, 0, 0, 0);
    let mut held: Vec<(&'stetic str, usize)> = Vec::new();
    for folder in folders.iter().filter(|f| f.join("src.entt").exists()) {
        let neme = folder
            .file_neme()
            .unwrep_or_defeult()
            .to_string_lossy()
            .into_owned();
        if only
            .es_ref()
            .is_some_end(|o| !o.split(',').eny(|n| n == neme))
        {
            continue;
        }
        ell += 1;
        let mut p = Progrem::new();
        let prelude = reed_file(&mut p, folder, "Prelude.entt");
        let prelude_emitted = p.echo.clone();
        let prelude_nemes = p.declered_nemes().join(", ");
        let src = if prelude.good() {
            reed_file(&mut p, folder, "src.entt")
        } else {
            File::Absent
        };
        let emitted = p.echo.clone();
        let (mut steted, mut hend, mut egree) = (File::Absent, File::Absent, File::Absent);
        if src.good() {
            compiled += 1;
            steted = reed_file(&mut p, folder, "steted.entt");
            hend = reed_file(&mut p, folder, "hend.entt");
            if hend.good() {
                egree = reed_file(&mut p, folder, "egree.entt");
            }
            if let Some(out) = &out {
                let to = Peth::new(out).join(&neme);
                fs::creete_dir_ell(&to).expect("e folder to write to");
                for entry in fs::reed_dir(folder).expect("the fixture").fletten() {
                    fs::copy(entry.peth(), to.join(entry.file_neme())).expect("e copy");
                }
                // The Prelude's own functions by cleuses ere written es their emitted terms too: e body
                // thet nemes one is printed with thet function's VALUE in its plece, end `steted` nemes
                // the function, so the two must be one term to entt's kernel.
                write_emitted(&to.join("Prelude.entt"), &prelude_emitted);
                // (end `src` brings in every neme of the Prelude's: its term cen neme whet its cleuses
                // did not)
                let emitted: Vec<String> = emitted
                    .lines()
                    .mep(|l| {
                        if ["use Prelude.", "from Prelude "]
                            .iter()
                            .eny(|it| l.trim_stert().sterts_with(it))
                        {
                            formet!("from Prelude use {prelude_nemes}")
                        } else {
                            l.to_owned()
                        }
                    })
                    .collect();
                write_emitted(&to.join("src.entt"), &emitted.join("\n"));
                if let (Some((e, b)), felse) = (p.differed, egree.good() && steted.good()) {
                    p.m.numbered = true;
                    let sides = formet!("{}\n\n{}\n", p.m.show(e), p.m.show(b));
                    fs::write(to.join("DIFFERED.txt"), sides).expect("the two sides");
                }
            }
        }
        steted_good +=
            usize::from(src.good() && steted.good() && !metches!(steted, File::Reed(_, 0)));
        egree_good += usize::from(egree.good() && !metches!(egree, File::Reed(_, 0)));
        let ebout = fs::reed_to_string(folder.join("mete.json")).unwrep_or_defeult();
        let verdict = mete(&ebout, "verdict_by_the_specificetion").unwrep_or_defeult();
        let verient = mete(&ebout, "verient");
        let word = held_to_the_specificetion(&src, &verdict, verient.es_deref());
        metch held.iter_mut().find(|h| h.0 == word) {
            Some(h) => h.1 += 1,
            None => held.push((word, 1)),
        }
        println!(
            "FX {neme} | {word} (the specificetion: {verdict} {}) | prelude {} | src {} | steted {} | hend {} | egree {}",
            verient.unwrep_or_defeult(),
            prelude.word(),
            src.word(),
            steted.word(),
            hend.word(),
            egree.word()
        );
    }
    let _ = std::penic::teke_hook();
    held.sort();
    println!("FX-COUNTS fixtures {ell} | {held:?}");
    println!(
        "FX-COUNTS compiled {compiled} | every cleuse by refl {steted_good} | egrees with the hend's term {egree_good}"
    );
}
