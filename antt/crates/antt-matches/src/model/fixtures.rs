











                            .any(|it| l.trim_start().starts_with(it))
                            .iter()
                            format!("from Prelude use {prelude_names}")
                            l.to_owned()
                        format!("a body: {}", m.said_outside.take().unwrap_or_default())
                        format!("refused: {}", call.into_parts().0.name())
                        if ["use Prelude.", "from Prelude "]
                        {
                        }
                        } else {
                    (why, _) => format!("refused: {}", why.name()),
                    (Why::RefusedOutside, None) => {
                    (Why::RefusedOutside, Some(call)) => {
                    .chars()
                    .collect();
                    .collect::<String>()
                    .lines()
                    .map(|l| {
                    .replace('\n', " "),
                    .take(60)
                    // a call's refusal leaves the body by this road (reading 3): it is the one to tell
                    format!("stopped: {}", m.said_outside.take().unwrap_or_default())
                    format!("stopped: {}", m.said_outside.take().unwrap_or_default())
                    fs::copy(entry.path(), to.join(entry.file_name())).expect("a copy");
                    fs::write(to.join("DIFFERED.txt"), sides).expect("the two sides");
                    let sides = format!("{}\n\n{}\n", p.m.show(a), p.m.show(b));
                    p.m.numbered = true;
                    }
                    }
                    })
                "OTHER-NO"
                "RIGHT-NO"
                "{} {}",
                .collect();
                .downcast_ref::<String>()
                .filter(|l| l.contains("left:") || l.contains("right:"))
                .lines()
                .map(str::trim)
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("");
                // (and `src` brings in every name of the Prelude's: its term can name what its clauses
                // did not)
                // that names one is printed with that function's VALUE in its place, and `stated` names
                // the function, so the two must be one term to antt's kernel.
                // The Prelude's own functions by clauses are written as their emitted terms too: a body
                agree = read_file(&mut p, folder, "agree.antt");
                Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
                Ended::Refused(failed) => match (failed.into_parts().0, m.refused_call.take()) {
                Ended::Stopped(_) => {
                Ended::Stopped(_) => {
                fixed
                fixed.chars().take(60).collect::<String>(),
                for entry in fs::read_dir(folder).expect("the fixture").flatten() {
                fs::create_dir_all(&to).expect("a folder to write to");
                if let (Some((a, b)), false) = (p.differed, agree.good() && stated.good()) {
                let emitted: Vec<String> = emitted
                let to = Path::new(out).join(&name);
                sides.join(" ")
                write_emitted(&to.join("Prelude.antt"), &prelude_emitted);
                write_emitted(&to.join("src.antt"), &emitted.join("\n"));
                }
                }
                }
                }
                },
            "FX {name} | {word} (the specification: {verdict} {}) | prelude {} | src {} | stated {} | hand {} | agree {}",
            )
            ))
            .any(|it| l.trim_start().starts_with(it))
            .as_ref()
            .file_name()
            .inspect(|terms| terms.iter().for_each(|term| closed(m, term)))
            .inspect(|term| closed(m, term))
            .into_owned();
            .is_some_and(|o| !o.split(',').any(|n| n == name))
            .iter()
            .map_err(|ended| match ended {
            .map_err(|ended| match ended {
            .to_string_lossy()
            .unwrap_or_default()
            // (an `assert_eq!` says its two numbers on the last two lines)
            // up to where the message begins to quote a term
            agree.word()
            compiled += 1;
            continue;
            File::Absent
            File::Absent => "-".to_owned(),
            File::No(
            File::No(why) => format!("NO({why})"),
            File::Panicked(format!(
            File::Panicked(why) => format!("PANIC({why})"),
            File::Read(_, 0) => "read".to_owned(),
            File::Read(holds, all) => format!("{holds}/{all}"),
            File::Read(new.iter().filter(|s| s.1).count(), new.len())
            hand = read_file(&mut p, folder, "hand.antt");
            hand.word(),
            if hand.good() {
            if let Some(out) = &out {
            if variant.is_none_or(|v| v.starts_with(said)) {
            let first = first.trim_start_matches("assertion `left == right` failed: ");
            let first = said.lines().next().unwrap_or("");
            let fixed = first.split(", which is").next().unwrap_or("");
            let fixed: String = why.split('`').step_by(2).collect::<Vec<_>>().join("…");
            let new = &p.statements[before..];
            let said = payload
            let said = said.split('.').next().unwrap_or(said);
            let said = why.trim_start_matches("refused: ");
            let sides: Vec<&str> = said
            None => held.push((word, 1)),
            prelude.word(),
            read_file(&mut p, folder, "src.antt")
            Some(h) => h.1 += 1,
            src.word(),
            stated = read_file(&mut p, folder, "stated.antt");
            stated.word(),
            usize::from(src.good() && stated.good() && !matches!(stated, File::Read(_, 0)));
            variant.unwrap_or_default(),
            }
            }
            }
            } else {
            })
            })
        ""
        "an emitted term names a binder that nothing above it binds"
        "FX-COUNTS compiled {compiled} | every clause by refl {stated_good} | agrees with the hand's term {agree_good}"
        (_, "skipped" | "could not tell") => "NOT-HELD",
        (File::No(why), "refused") if why.starts_with("refused: ") => {
        (File::No(why), _) if why.starts_with("refused: ") => "WRONG-NO",
        (File::Panicked(_), _) => "PANIC",
        (File::Read(..), "admitted") => "RIGHT-YES",
        (File::Read(..), _) => "WRONG-YES",
        );
        .any(|l| l.split([' ', ',', '{', '}']).any(|it| it == "the"))
        .collect();
        .expect("the folder of fixtures")
        .filter_map(|e| Some(e.ok()?.path()))
        .iter()
        // the reader's own fixed words alone: what it quotes of the text is left out
        // what the model cannot show: no derived definition is ever refused in it
        ["use ", "from "]
        _ => "UNREAD",
        agree_good += usize::from(agree.good() && !matches!(agree, File::Read(_, 0)));
        all += 1;
        crate::tree::compile(m, f)
        crate::tree::compile_block(m, block)
        Err(payload) => {
        format!("{}\n{the}{}\n", uses.join("\n"), rest.join("\n")),
        if only
        if src.good() {
        let (mut stated, mut hand, mut agree) = (File::Absent, File::Absent, File::Absent);
        let about = fs::read_to_string(folder.join("meta.json")).unwrap_or_default();
        let emitted = p.echo.clone();
        let mut p = Program::new();
        let name = folder
        let prelude = read_file(&mut p, folder, "Prelude.antt");
        let prelude_emitted = p.echo.clone();
        let prelude_names = p.declared_names().join(", ");
        let src = if prelude.good() {
        let variant = meta(&about, "variant");
        let verdict = meta(&about, "verdict_by_the_specification").unwrap_or_default();
        let word = held_to_the_specification(&src, &verdict, variant.as_deref());
        m.unbound(term).is_empty(),
        match held.iter_mut().find(|h| h.0 == word) {
        match self {
        matches!(self, File::Read(holds, all) if holds == all)
        Ok(Err(why)) => {
        Ok(Ok(())) => {
        println!(
        return File::Absent;
        return;
        stated_good +=
        super::print::THE
        to,
        {
        || rest.iter().any(|l| l.contains(" the : "));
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
    )
    );
    );
    .expect("the emitted text");
    /// Read, with how many of its statements hold and how many it has.
    /// Something panicked: a `todo!()`, or a level that the model holds. The message's own fixed words.
    /// The reader, the compiler or the model said no: the first words of why.
    Absent,
    assert!(
    fn good(&self) -> bool {
    fn word(&self) -> String {
    folders.sort();
    for folder in folders.iter().filter(|f| f.join("src.antt").exists()) {
    fs::write(
    held.sort();
    let (mut all, mut compiled, mut stated_good, mut agree_good) = (0, 0, 0, 0);
    let (uses, rest): (Vec<&str>, Vec<&str>) = emitted.lines().partition(|l| {
    let _ = std::panic::take_hook();
    let after = text.split(&format!("\"{key}\":")).nth(1)?;
    let before = p.statements.len();
    let has_one = uses
    let mut compile = |m: &mut Model, f: &Function<M>| {
    let mut folders: Vec<_> = fs::read_dir(&fx)
    let mut held: Vec<(&'static str, usize)> = Vec::new();
    let Ok(fx) = std::env::var("ANTT_MATCHES_FX") else {
    let Ok(text) = fs::read_to_string(folder.join(name)) else {
    let only = std::env::var("ANTT_MATCHES_ONLY").ok();
    let out = std::env::var("ANTT_MATCHES_OUT").ok();
    let serve: Serve = Rc::new(crate::rec::serve::<Model>);
    let the = if emitted.contains("(the ") && !has_one {
    match (src, verdict) {
    match catch_unwind(AssertUnwindSafe(|| p.read(&text, &serve, &mut compile))) {
    No(String),
    p.compile_block = Some(Rc::new(|m, block| {
    p.echo.clear();
    Panicked(String),
    println!(
    println!("FX-COUNTS fixtures {all} | {held:?}");
    Read(usize, usize),
    Some(after.split('"').nth(1)?.to_owned())
    std::panic::set_hook(Box::new(|_| {}));
    }
    }
    }
    }
    }
    } else {
    }));
    });
    };
    };
    };
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (an author's clauses), `hand.antt` (the term written by hand by the rules, `f·hand`), `stated.antt`
//! (each clause stated of `f`, by `refl`) and `agree.antt` (`f ≡ f·hand` at open arguments).
//! asserts nothing of the counts: it is a measure, and whoever runs it reads the lines.
//! clauses are replaced by the emitted term in surface text: a project that antt's kernel can judge.
//! For each fixture the whole crate is run on the model: `src` is compiled by [`crate::tree::compile`],
//! It runs only where `ANTT_MATCHES_FX` names the folder of fixtures; otherwise it passes at once. It
//! its calls served by [`crate::rec::serve`]; then `stated`, `hand` and `agree` are read, and their
//! last. With `ANTT_MATCHES_OUT` set, a copy of the fixture is written there in which `src.antt`'s
//! statements held by the model's own conversion. One line is printed for each fixture, and counts
//! The runner over the fixtures of `harness/terms/fx`: each is a folder with `Prelude.antt`, `src.antt`
/// `verdict_by_the_specification`, and at a refusal its `variant`).
/// An emitted definition names no binder of the crate's that nothing above the occurrence binds: a panic
/// has no surface form) is defined where the text uses it and brings none in.
/// How what the crate did with `src` stands to what the specification says of it (`meta.json`'s
/// otherwise, which the table tells as one.
/// The value of a key of `meta.json` whose value is a string: the first place where the key stands.
/// What became of one file of a fixture.
/// Writes a file of a project from the reader's echo. `use` lines stand first. `the` (8.1's ascription
enum File {
fn closed(m: &Model, term: &super::Term) {
fn held_to_the_specification(src: &File, verdict: &str, variant: Option<&str>) -> &'static str {
fn meta(text: &str, key: &str) -> Option<String> {
fn read_file(p: &mut Program, folder: &Path, name: &str) -> File {
fn the_fixtures() {
fn write_emitted(to: &Path, emitted: &str) {
impl File {
use crate::text::Function;
use crate::why::{Ended, Why};
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::rc::Rc;
use super::read::{Program, Serve};
use super::{M, Model};
}
}
}
}
}
}
}
}
