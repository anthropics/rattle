// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The runner over the fixtures of `harness/terms/fx`: each is a folder with `Prelude.antt`, `src.antt`
//! (an author's clauses), `hand.antt` (the term written by hand by the rules, `f·hand`), `stated.antt`
//! (each clause stated of `f`, by `refl`) and `agree.antt` (`f ≡ f·hand` at open arguments).
//!
//! For each fixture the whole crate is run on the model: `src` is compiled by [`crate::tree::compile`],
//! its calls served by [`crate::rec::serve`]; then `stated`, `hand` and `agree` are read, and their
//! statements held by the model's own conversion. One line is printed for each fixture, and counts
//! last. With `ANTT_MATCHES_OUT` set, a copy of the fixture is written there in which `src.antt`'s
//! clauses are replaced by the emitted term in surface text: a project that antt's kernel can judge.
//!
//! It runs only where `ANTT_MATCHES_FX` names the folder of fixtures; otherwise it passes at once. It
//! asserts nothing of the counts: it is a measure, and whoever runs it reads the lines.

use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::rc::Rc;

use super::read::{Program, Serve};
use super::{M, Model};
use crate::text::Function;
use crate::why::{Ended, Why};

/// What became of one file of a fixture.
enum File {
    /// Read, with how many of its statements hold and how many it has.
    Read(usize, usize),
    /// The reader, the compiler or the model said no: the first words of why.
    No(String),
    /// Something panicked: a `todo!()`, or a level that the model holds. The message's own fixed words.
    Panicked(String),
    Absent,
}

impl File {
    fn word(&self) -> String {
        match self {
            File::Read(_, 0) => "read".to_owned(),
            File::Read(holds, all) => format!("{holds}/{all}"),
            File::No(why) => format!("NO({why})"),
            File::Panicked(why) => format!("PANIC({why})"),
            File::Absent => "-".to_owned(),
        }
    }

    fn good(&self) -> bool {
        matches!(self, File::Read(holds, all) if holds == all)
    }
}

/// The value of a key of `meta.json` whose value is a string: the first place where the key stands.
fn meta(text: &str, key: &str) -> Option<String> {
    let after = text.split(&format!("\"{key}\":")).nth(1)?;
    Some(after.split('"').nth(1)?.to_owned())
}

/// How what the crate did with `src` stands to what the specification says of it (`meta.json`'s
/// `verdict_by_the_specification`, and at a refusal its `variant`).
fn held_to_the_specification(src: &File, verdict: &str, variant: Option<&str>) -> &'static str {
    match (src, verdict) {
        // what the model cannot show: no derived definition is ever refused in it
        (_, "skipped" | "could not tell") => "NOT-HELD",
        (File::Read(..), "admitted") => "RIGHT-YES",
        (File::Read(..), _) => "WRONG-YES",
        (File::No(why), "refused") if why.starts_with("refused: ") => {
            let said = why.trim_start_matches("refused: ");
            let said = said.split('.').next().unwrap_or(said);
            if variant.is_none_or(|v| v.starts_with(said)) {
                "RIGHT-NO"
            } else {
                "OTHER-NO"
            }
        }
        (File::No(why), _) if why.starts_with("refused: ") => "WRONG-NO",
        (File::Panicked(_), _) => "PANIC",
        _ => "UNREAD",
    }
}

/// Writes a file of a project from the reader's echo. `use` lines stand first. `the` (8.1's ascription
/// has no surface form) is defined where the text uses it and brings none in.
fn write_emitted(to: &Path, emitted: &str) {
    let (uses, rest): (Vec<&str>, Vec<&str>) = emitted.lines().partition(|l| {
        ["use ", "from "]
            .iter()
            .any(|it| l.trim_start().starts_with(it))
    });
    let has_one = uses
        .iter()
        .any(|l| l.split([' ', ',', '{', '}']).any(|it| it == "the"))
        || rest.iter().any(|l| l.contains(" the : "));
    let the = if emitted.contains("(the ") && !has_one {
        super::print::THE
    } else {
        ""
    };
    fs::write(
        to,
        format!("{}\n{the}{}\n", uses.join("\n"), rest.join("\n")),
    )
    .expect("the emitted text");
}

/// An emitted definition names no binder of the crate's that nothing above the occurrence binds: a panic
/// otherwise, which the table tells as one.
fn closed(m: &Model, term: &super::Term) {
    assert!(
        m.unbound(term).is_empty(),
        "an emitted term names a binder that nothing above it binds"
    );
}

fn read_file(p: &mut Program, folder: &Path, name: &str) -> File {
    let Ok(text) = fs::read_to_string(folder.join(name)) else {
        return File::Absent;
    };
    let serve: Serve = Rc::new(crate::rec::serve::<Model>);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        crate::tree::compile(m, f)
            .map_err(|ended| match ended {
                Ended::Stopped(_) => {
                    format!("stopped: {}", m.said_outside.take().unwrap_or_default())
                }
                Ended::Refused(failed) => match (failed.into_parts().0, m.refused_call.take()) {
                    // a call's refusal leaves the body by this road (reading 3): it is the one to tell
                    (Why::RefusedOutside, Some(call)) => {
                        format!("refused: {}", call.into_parts().0.name())
                    }
                    (Why::RefusedOutside, None) => {
                        format!("a body: {}", m.said_outside.take().unwrap_or_default())
                    }
                    (why, _) => format!("refused: {}", why.name()),
                },
            })
            .inspect(|term| closed(m, term))
    };
    p.compile_block = Some(Rc::new(|m, block| {
        crate::tree::compile_block(m, block)
            .map_err(|ended| match ended {
                Ended::Stopped(_) => {
                    format!("stopped: {}", m.said_outside.take().unwrap_or_default())
                }
                Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
            })
            .inspect(|terms| terms.iter().for_each(|term| closed(m, term)))
    }));
    let before = p.statements.len();
