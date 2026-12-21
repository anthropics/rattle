// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fixture gate (`fixtures/README.md` at the antt root): every `.core.antt` file under
//! `fixtures/accept/` must check and every one under `fixtures/reject/` must be rejected with
//! exactly the error kind its header names. Only *expected* behavior is committed; a fixture
//! joins this gate in the change that makes the kernel agree with it, so the gate is green at
//! every commit.
//!
//! Per fixture `<area>/<Name>.core.antt` (the extension alone makes a file core format; a plain
//! `.antt` under these trees is the surface language's and fails the gate as misplaced):
//! - line 1 is `-- expect: accept` or `-- expect: reject [Kind] <definition>` (the definition in
//!   which the rejection must arise; optional but customary), and must agree with the directory;
//!   an accept fixture must admit at least one definition, and an empty fixture tree fails;
//! - an optional line 2 `-- nf: <definition>` names a definition whose β-normal form (everything
//!   unfolded) must equal the sidecar `<Name>.core.nf` byte for byte, trailing whitespace aside —
//!   accept fixtures only; a `.core.nf` without that header, or without its `.core.antt`, fails
//!   the gate;
//! - the file is loaded into a fresh session on the kernel's large stack.
//!
//! The walk is sorted and every failure is reported at the end, so the log is the same text
//! whatever the order of discovery.

#[path = "common/core_text.rs"]
mod core_text;

use std::path::{Path, PathBuf};

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

fn fixtures_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out);
        } else {
            out.push(p);
        }
    }
}

#[derive(Debug)]
enum Expect {
    Accept,
    /// surface files under `--allow-holes` only: every declaration admitted or a holed one
    /// admitted by its signature, at least one of the latter (the verdict `accepted:with-holes`)
    AcceptWithHoles,
    /// surface files only, under no flag: every declaration admitted or an axiom, and the file or a module that it imports declares an
    /// axiom (the verdict `accepted:with-axioms`)
    AcceptWithAxioms,
    /// error kind, and optionally the definition it must arise in
    Reject(String, Option<String>),
}

/// Whether `rest`, a comment line without its `-- `, is a line of a SURFACE fixture's header. The header is line 1 and the
/// lines of these five kinds that follow it without a gap.
fn is_header_line(rest: &str) -> bool {
    ["message:", "nf:", "flags:", "also:", "code:"]
        .iter()
        .any(|kind| rest.starts_with(kind))
}

/// The lines of `src` after line 1, without the two license lines, which may stand inside a long header.
fn after_line_one(src: &str) -> impl Iterator<Item = &str> {
    let is_license = |l: &str| l.starts_with("-- Copyright ") || l.starts_with("-- SPDX-");
    src.lines().skip(1).filter(move |l| !is_license(l))
}

/// The lines of a SURFACE fixture's header after line 1, each without its `-- ` ([`is_header_line`]).
fn header_lines(src: &str) -> impl Iterator<Item = &str> {
    after_line_one(src).map_while(|l| l.trim().strip_prefix("-- ").filter(|r| is_header_line(r)))
}

/// The `-- flags:` header lines of a SURFACE fixture ([`header_lines`]): the command-line switches its verdict is stated
/// under. One exists: `--allow-holes`.
fn header_allow_holes(src: &str) -> Result<bool, String> {
    let mut allow = false;
    for rest in header_lines(src) {
        if let Some(flags) = rest.strip_prefix("flags:") {
            for f in flags.split_whitespace() {
                match f {
                    "--allow-holes" => allow = true,
                    other => {
                        return Err(format!(
                            "unknown fixture flag `{other}` (known: --allow-holes)"
                        ));
                    }
                }
            }
        }
    }
    // a header line anywhere else would be silently ignored: refuse it instead
    let in_header = header_lines(src).count();
    for kind in ["-- flags:", "-- also:", "-- code:"] {
        if (after_line_one(src).skip(in_header)).any(|l| l.trim().starts_with(kind)) {
            return Err(format!(
                "a `{kind}` line must stand right after line 1, among the other header lines (`-- message:`, `-- nf:`, `-- flags:`, `-- also:`, `-- code:`)"
            ));
        }
    }
    Ok(allow)
}

/// The `-- also: [Kind] <name>` lines of a SURFACE reject fixture's header, as (kind, name): the declarations that must end
/// rejected beside the one that line 1 names.
fn header_also(src: &str) -> Result<Vec<(&str, &str)>, String> {
    (header_lines(src).filter_map(|l| l.strip_prefix("also:")))
        .map(|l| {
            (l.trim().strip_prefix('[').and_then(|r| r.split_once(']')))
                .map(|(kind, name)| (kind.trim(), name.trim()))
                .filter(|(kind, name)| !kind.is_empty() && !name.is_empty())
                .ok_or_else(|| format!("`-- also:{l}` does not read `-- also: [Kind] <name>`"))
        })
        .collect()
}

/// The `-- code: <code> <name>` lines of a SURFACE reject fixture's header, as (code, name): the code of the first error of
/// the declaration `name` (`docs/elaborator/messages-as-data.md`).
fn header_codes(src: &str) -> Result<Vec<(&str, &str)>, String> {
    (header_lines(src).filter_map(|l| l.strip_prefix("code:")))
        .map(|l| {
            (l.trim().split_once(' '))
                .map(|(code, name)| (code, name.trim()))
                .filter(|(_, name)| !name.is_empty())
                .ok_or_else(|| format!("`-- code:{l}` does not read `-- code: <code> <name>`"))
        })
        .collect()
}

fn header(src: &str) -> Result<(Expect, Option<String>), String> {
    let mut lines = src.lines();
    let first = lines.next().unwrap_or("").trim();
    let expect = if first == "-- expect: accept" {
        Expect::Accept
    } else if first == "-- expect: accept-with-holes" {
        Expect::AcceptWithHoles
    } else if first == "-- expect: accept-with-axioms" {
        Expect::AcceptWithAxioms
    } else if let Some((kind, rest)) = first
        .strip_prefix("-- expect: reject [")
        .and_then(|r| r.split_once(']'))
    {
        let name = rest.trim();
        Expect::Reject(
            kind.trim().to_string(),
            (!name.is_empty()).then(|| name.to_string()),
        )
    } else {
        return Err(format!(
            "line 1 must be `-- expect: accept` or `-- expect: reject [Kind] <definition>`, found `{first}`"
        ));
    };
    let nf = lines
        .next()
        .and_then(|l| l.trim().strip_prefix("-- nf:"))
        .map(|n| n.trim().to_string());
    Ok((expect, nf))
}

/// `text` without the license lines at its top, which end at a blank line.
fn below_the_license(text: &str) -> &str {
    match text.starts_with("-- Copyright ") || text.starts_with("-- Modified by ") {
        true => text.split_once("\n\n").map_or(text, |it| it.1),
        false => text,
    }
}

/// Whether `src` is the text of a module that is there for the tree alone: `mod` and `pub mod` lines, at least one, and
/// nothing else (a file is a module because its parent's header names it). Such a file is no fixture
/// and has no `-- expect:` line.
fn names_its_children_alone(src: &str) -> bool {
    let is_mod_line =
        |l: &str| l.strip_prefix("pub ").unwrap_or(l).starts_with("mod ") && !l.ends_with(" where");
    !src.is_empty() && src.lines().all(is_mod_line)
}

/// Whether `src` is the text of a module that only passes names on: beside comments, blank lines and `mod` lines it holds `pub use` lines, `unfoldable` or not, at least one, and
/// nothing else. Such an accept fixture admits nothing: that its header is read to the end is what it shows.
fn passes_names_on_alone(src: &str) -> bool {
    // (a long group goes on over lines that begin with a space or with its closer)
    let beside = |l: &str| {
        l.is_empty()
            || l.starts_with("--")
            || l.starts_with([' ', '}'])
            || names_its_children_alone(l)
    };
    let mut lines = src.lines().filter(|l| !beside(l));
    let mut any = false;
    lines.all(|l| {
        any = true;
        let l = l.strip_prefix("unfoldable ").unwrap_or(l);
        l.starts_with("pub use ") || l.starts_with("pub from ")
    }) && any
}

/// One `.antt` file of a surface fixture tree. A file that [`names_its_children_alone`] must be accepted, so each of its
/// lines has its file. (That each file has its line is seen at the file: what no `mod` line names is not checked, and so
/// fails as a fixture.) Any other is a fixture, counted in `count` and run by [`run_surface`].
fn run_surface_file(
    path: &Path,
    under: Option<&str>,
    natives: antt_terms::native::NativeSet,
    count: &mut usize,
    stack: antt_terms::StackBudget,
) -> Result<(), String> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read: {e}"))?;
    if !names_its_children_alone(below_the_license(&src)) {
        *count += 1;
        return run_surface(path, under, natives, stack);
    }
    let opts = antt_elab::session::CheckOptions::on(stack);
    let checked = antt_elab::session::check_path(path, &src, opts);
    match &checked.stopped {
        Some(e) => Err(format!(
            "stopped before the end of the file: {}",
            e.render(&src)
        )),
        None => Ok(()),
    }
}

fn run_one(path: &Path, under: &str, stack: antt_terms::StackBudget) -> Result<(), String> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read: {e}"))?;
    let (expect, nf_name) = header(&src)?;
    match (&expect, under) {
        (Expect::Accept, "accept") | (Expect::Reject(..), "reject") => {}
        _ => {
            return Err(format!(
                "header says {expect:?} but the file is under {under}/"
            ));
        }
    }
    let nf_path = path.with_extension("nf");
    let mut session = core_text::session(stack);
    let result = session.load(&src);
    match expect {
        // (the core format has no holes)
        Expect::AcceptWithHoles => Err(
            "`-- expect: accept-with-holes` is for surface fixtures; a core file has no holes"
                .into(),
        ),
        // (a core file that declares an axiom is accepted or rejected like any other: that front end has no verdict of its own for it)
        Expect::AcceptWithAxioms => Err(
            "`-- expect: accept-with-axioms` is for surface fixtures; a core fixture that declares an axiom says `-- expect: accept`"
                .into(),
        ),
        Expect::Accept => {
            match result {
                Err(e) => return Err(format!("expected to be accepted, but: {e}")),
                Ok(o) if o.is_empty() => {
                    return Err("accepted, but it contains no definitions — an accept fixture must admit something".into());
                }
                Ok(_) => {}
            }
            match (nf_name, nf_path.exists()) {
                (Some(name), true) => {
                    let want = std::fs::read_to_string(&nf_path).map_err(|e| format!("{e}"))?;
                    let got = session
                        .normal_form(&name, core_text::BY)
                        .map_err(|e| format!("`-- nf: {name}`: {e}"))?;
                    if got.trim_end() != want.trim_end() {
                        return Err(format!(
                            "normal form of `{name}` differs from {}:\n  expected: {}\n  actual:   {}",
                            nf_path.display(),
                            want.trim_end(),
                            got.trim_end()
                        ));
                    }
                }
                (Some(name), false) => {
                    return Err(format!(
                        "`-- nf: {name}` but no sidecar {}",
                        nf_path.display()
                    ));
                }
                (None, true) => {
                    return Err(format!(
                        "sidecar {} but no `-- nf: <definition>` header on line 2",
                        nf_path.display()
                    ));
                }
                (None, false) => {}
            }
            Ok(())
        }
        Expect::Reject(kind, name) => match result {
            Ok(_) => Err(format!(
                "expected to be rejected with [{kind}], but it was accepted"
            )),
            Err(e) if e.kind.name() != kind => Err(format!(
                "expected rejection [{kind}], got [{}]: {e}",
                e.kind.name()
            )),
            Err(e) => match (name, &e.definition) {
                (Some(want), Some(got)) if want != *got => Err(format!(
                    "rejected with [{kind}] as expected, but in `{got}`, not in `{want}`: {e}"
                )),
                (Some(want), None) => Err(format!(
                    "rejected with [{kind}] as expected, but before any definition was being read, not in `{want}`: {e}"
                )),
                _ => Ok(()),
            },
        },
    }
}

/// The `-- nf: NAME` pin of a surface file (a fixture's second header line, a library
/// module's first): NAME's β-normal form must equal the sidecar `<Name>.nf` beside the file,
/// trailing whitespace apart, and a sidecar without the header (or the reverse) is a failure.
fn check_nf(
    path: &Path,
    nf_name: Option<&str>,
    normal_form: impl Fn(&str) -> Result<String, antt_text::refusal::Refusal>,
) -> Result<(), String> {
    let nf_path = path.with_extension("nf");
    match (nf_name, nf_path.exists()) {
        (Some(name), true) => {
            let want = std::fs::read_to_string(&nf_path).map_err(|e| format!("{e}"))?;
            let got = normal_form(name).map_err(|e| format!("`-- nf: {name}`: {e}"))?;
            if got.trim_end() != want.trim_end() {
                return Err(format!(
                    "normal form of `{name}` differs from {}:\n  expected: {}\n  actual:   {}",
                    nf_path.display(),
                    want.trim_end(),
                    got.trim_end()
                ));
            }
            Ok(())
        }
        (Some(name), false) => Err(format!(
            "`-- nf: {name}` but no sidecar {}",
            nf_path.display()
        )),
        (None, true) => Err(format!(
            "sidecar {} but no `-- nf:` header",
            nf_path.display()
        )),
        (None, false) => Ok(()),
    }
}

/// A surface-language fixture `fixtures/surface/{accept,reject}/…/<Name>.antt`: the same header
/// convention, checked through the elaborator (`antt_elab::session::check_file`). `-- expect:
/// reject [Kind] <name>` names the DECLARATION that must end rejected and the kind of its first
/// error (an elaborator kind, or the kernel's kind when the kernel rejected the elaborated term);
/// no other declaration may be rejected (one with holes is fine: that is how a dependent's
/// rejection is provoked), but for those that `-- also: [Kind] <name>` lines name, each of which must be, with that kind.
/// Optional `-- message: <text>` lines after line 1
/// each pin one line that the rendered errors of the declaration of line 1 must contain, and `-- code: <code> <name>` lines the code
/// of the first error of a declaration that line 1 or an `-- also:` line names. `-- nf:` and a
/// `.nf` sidecar work as for core fixtures. `natives`: the native extensions the run enables.
fn run_surface(
    path: &Path,
    under: Option<&str>,
    natives: antt_terms::native::NativeSet,
    stack: antt_terms::StackBudget,
) -> Result<(), String> {
    use antt_elab::session::Status;
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read: {e}"))?;
    let (expect, nf_name) = header(&src)?;
    let allow_holes = header_allow_holes(&src)?;
    match (&expect, under) {
        (_, None)
        | (Expect::Accept | Expect::AcceptWithHoles | Expect::AcceptWithAxioms, Some("accept"))
        | (Expect::Reject(..), Some("reject")) => {}
        (_, Some(under)) => {
            return Err(format!(
                "header says {expect:?} but the file is under {under}/"
            ));
        }
    }
    let messages: Vec<&str> = (header_lines(&src).filter_map(|l| l.strip_prefix("message:")))
        .map(str::trim)
        .collect();
    let (also, codes) = (header_also(&src)?, header_codes(&src)?);
    let has_a_reject_line = !also.is_empty() || !codes.is_empty();
    if has_a_reject_line && !matches!(expect, Expect::Reject(..)) {
        return Err("`-- also:` and `-- code:` lines are for a reject fixture".into());
    }
    if matches!(expect, Expect::AcceptWithHoles) && !allow_holes {
        return Err("`-- expect: accept-with-holes` needs `-- flags: --allow-holes` (without the flag a hole is never admitted)".into());
    }
    if matches!(expect, Expect::AcceptWithAxioms) && allow_holes {
        return Err("`-- expect: accept-with-axioms` takes no `-- flags:` line: an axiom needs no flag, and beside a hole that is let through the verdict is the holes'".into());
    }
    // through the project file above it when there is one (a library fixture's imports), as
    // `antt check` would — the one path; a file with no imports never consults it
    let checked = antt_elab::session::check_path(
        path,
        &src,
        antt_elab::session::CheckOptions {
            allow_holes,
            natives,
            for_a_report: true,
            ..antt_elab::session::CheckOptions::on(stack)
        },
    );
    if let Some(e) = &checked.stopped {
        return Err(format!(
            "stopped before the end of the file: {}",
            e.render(&src)
        ));
    }
    // Any report of an internal fault of antt's, which the verdict may not show (s7 §7.2), fails a fixture whatever it expects.
    if let Some(told) = internal::in_checked("an internal fault of antt's", &checked).first() {
        return Err(told.clone());
    }
    for m in &checked.modules {
        // (an imported module with holed declarations admitted by their signatures is in order
        // for a fixture stated under --allow-holes)
        let usable = match m.verdict() {
            antt_elab::session::Verdict::Accepted => true,
            antt_elab::session::Verdict::AcceptedWithHoles => allow_holes,
            // (and one with axioms: the fixture's own verdict says whether it rests on them)
            antt_elab::session::Verdict::AcceptedWithAxioms => true,
            antt_elab::session::Verdict::RejectedUser
            | antt_elab::session::Verdict::RejectedElaboratorBug
            | antt_elab::session::Verdict::OutOfMemory
            | antt_elab::session::Verdict::OutOfStack
            | antt_elab::session::Verdict::MemoryLimit
            | antt_elab::session::Verdict::StepLimit
            | antt_elab::session::Verdict::BodyNotHanded
            | antt_elab::session::Verdict::NoModule => false,
        };
        if !usable {
            let why = m
                .stopped
                .as_ref()
                .map(|e| e.render(&m.src))
                .or_else(|| {
                    m.decls
                        .iter()
                        .find(|d| d.status != Status::Admitted)
                        .map(|d| format!("`{}` {:?}", d.name, d.status))
                })
                .unwrap_or_default();
            return Err(format!(
                "imported module `{}` was not admitted: {why}",
                m.name
            ));
        }
    }
    let rendered =
        |d: &antt_elab::session::DeclReport| -> String {
            d.errors
                .iter()
                .map(|e| e.render(&src))
                .chain(d.obligations.iter().map(|o| {
                    format!(
                        "Unsolved: {} — {} : {} was not determined{}",
                        o.id,
                        o.origin.describe,
                        o.ty.glued,
                        o.constraints
                            .iter()
                            .map(|c| format!("; tried {}", antt_elab::report::constraint_text(c)))
                            .chain(o.decided_by.iter().map(|e| format!(
                                "; decided by {}",
                                antt_elab::report::edit_text(e)
                            )),)
                            .chain(o.note.iter().map(|h| format!("; note {h}")))
                            .collect::<String>()
                    )
                }))
                .collect::<Vec<_>>()
                .join("\n")
        };
    match expect {
        Expect::Accept => {
            if checked.decls.is_empty() && !passes_names_on_alone(&src) {
                return Err(
                    "accepted, but it declares nothing — an accept fixture must admit something, or pass something on by a `pub use` line"
                        .into(),
                );
            }
            if let Some(d) = checked.decls.iter().find(|d| d.status != Status::Admitted) {
                return Err(format!(
                    "expected every declaration admitted, but `{}` is {:?}: {}",
                    d.name,
                    d.status,
                    rendered(d)
                ));
            }
            if let Some(axiom) = checked.axioms_rested_on().first() {
                return Err(format!(
                    "it rests on the axiom `{}`: such a fixture says `-- expect: accept-with-axioms`",
                    axiom.whole_name()
                ));
            }
            check_nf(path, nf_name.as_deref(), |n| checked.normal_form(n))
        }
        // under --allow-holes: every declaration admitted or a holed one admitted by its
        // signature (status has-holes, `assumed`), at least one of the latter — the verdict
        // `accepted:with-holes`; `-- message:` lines pin `depends_on_holes` entries, as
        // `<user> -> <holed>`
        Expect::AcceptWithHoles => {
            use antt_elab::session::Verdict;
            let verdict = checked.verdict();
            if verdict != Verdict::AcceptedWithHoles {
                let why = checked
                    .decls
                    .iter()
                    .find(|d| d.status != Status::Admitted && !d.assumed)
                    .map(|d| {
                        format!(
                            ": `{}` is {:?} and not admitted by its signature: {}",
                            d.name,
                            d.status,
                            rendered(d)
                        )
                    })
                    .unwrap_or_default();
                return Err(format!(
                    "expected the verdict accepted:with-holes, got {}{why}",
                    verdict.name()
                ));
            }
            for m in messages {
                let Some((user, holed)) = m.split_once("->") else {
                    return Err(format!(
                        "an accept-with-holes fixture's `-- message:` lines read `<user> -> <holed>` (a depends_on_holes entry), found `{m}`"
                    ));
                };
                let (user, holed) = (user.trim(), holed.trim());
                let Some(d) = checked.decls.iter().find(|d| d.name == user) else {
                    return Err(format!("`-- message: {m}`: no declaration `{user}`"));
                };
                if !d.depends_on_holes.iter().any(|h| h == holed) {
                    return Err(format!(
                        "`-- message: {m}`: `{user}`'s depends_on_holes is {:?}",
                        d.depends_on_holes
                    ));
                }
            }
            check_nf(path, nf_name.as_deref(), |n| checked.normal_form(n))
        }
        // under no flag: every declaration admitted or an axiom, and the file declares an axiom or rests on one — the verdict
        // `accepted:with-axioms`; `-- message:` lines pin `depends_on_axioms`, as `<user> -> <axiom>` for an entry and as
        // `<user> ->` for a declaration that rests on none
        Expect::AcceptWithAxioms => {
            use antt_elab::session::Verdict;
            let verdict = checked.verdict();
            if verdict != Verdict::AcceptedWithAxioms {
                let why = checked
                    .decls
                    .iter()
                    .find(|d| !matches!(d.status, Status::Admitted | Status::Axiom))
                    .map(|d| format!(": `{}` is {:?}: {}", d.name, d.status, rendered(d)))
                    .unwrap_or_default();
                return Err(format!(
                    "expected the verdict accepted:with-axioms, got {}{why}",
                    verdict.name()
                ));
            }
            // The run's list, which is made from the reports, names what the kernel holds with no body, and no more, but for the built-in
            // axioms. (This run has no cache, so its session holds every module that it reports.)
            let mut listed: Vec<String> = checked.axioms().iter().map(|a| a.whole_name()).collect();
            listed.extend(antt_elab::session::BUILT_IN_AXIOMS.map(String::from));
            let mut held: Vec<String> = (checked.globals.trust_report().assumed.iter())
                .map(|name| name.to_string())
                .collect();
            listed.sort();
            held.sort();
            if listed != held {
                return Err(format!(
                    "the run lists the axioms {listed:?}, and the kernel holds with no body {held:?}"
                ));
            }
            for m in messages {
                let Some((user, axiom)) = m.split_once("->") else {
                    return Err(format!(
                        "an accept-with-axioms fixture's `-- message:` lines read `<user> -> <axiom>` (a depends_on_axioms entry) or `<user> ->` (it rests on none), found `{m}`"
                    ));
                };
                let (user, axiom) = (user.trim(), axiom.trim());
                let Some(d) = checked.decls.iter().find(|d| d.name == user) else {
                    return Err(format!("`-- message: {m}`: no declaration `{user}`"));
                };
                let holds = match axiom {
                    "" => d.depends_on_axioms.is_empty(),
                    _ => d.depends_on_axioms.iter().any(|a| a == axiom),
                };
                if !holds {
                    return Err(format!(
                        "`-- message: {m}`: `{user}`'s depends_on_axioms is {:?}",
                        d.depends_on_axioms
                    ));
                }
            }
            check_nf(path, nf_name.as_deref(), |n| checked.normal_form(n))
        }
        Expect::Reject(kind, name) => {
            let Some(name) = name else {
                return Err("a surface reject fixture must name the declaration: `-- expect: reject [Kind] <name>`".into());
            };
            // the declaration `name`, which must have ended rejected with `kind` as the kind of its first error
            let refused = |kind: &str, name: &str| {
                let Some(d) = checked.decls.iter().find(|d| d.name == name) else {
                    return Err(format!("no declaration `{name}` was reached"));
                };
                if d.status == Status::Admitted {
                    return Err(format!(
                        "`{name}` was admitted; expected rejection [{kind}]"
                    ));
                }
                // a declaration withheld for undetermined metavariables (spec §5.7) has no error:
                // its pinned kind is the pseudo-kind `Unsolved`, and the pinned messages are matched
                // against the obligations' text; one with goals alone is `HasHoles`
                let got =
                    d.errors
                        .first()
                        .map(|e| e.kind.name())
                        .unwrap_or_else(|| match d.status {
                            Status::Unsolved => "Unsolved".into(),
                            _ => "HasHoles".into(),
                        });
                if got != kind {
                    return Err(format!(
                        "`{name}`: expected [{kind}], got [{got}]: {}",
                        rendered(d)
                    ));
                }
                Ok(d)
            };
            let d = refused(&kind, &name)?;
            for (kind, name) in &also {
                refused(kind, name)?;
            }
            // (a member of a `mutual` block refused as a whole shares the verdict with no error of
            // its own: that is the named declaration's rejection, not another one)
            for other in &checked.decls {
                let named = other.name == name || also.iter().any(|(_, n)| other.name == *n);
                if !named && other.status.is_rejected() && !other.errors.is_empty() {
                    return Err(format!(
                        "`{}` was also rejected: {}",
                        other.name,
                        rendered(other)
                    ));
                }
            }
            for (code, of) in codes {
                if of != name && !also.iter().any(|(_, n)| *n == of) {
                    return Err(format!(
                        "`-- code: {code} {of}`: neither line 1 nor an `-- also:` line names `{of}`"
                    ));
                }
                let first =
                    (checked.decls.iter().find(|d| d.name == of)).and_then(|d| d.errors.first());
                let got = first.and_then(|e| e.message.matter()).map(|m| m.code());
                if got != Some(code) {
                    return Err(format!(
                        "`{of}`: expected its first error to have the code `{code}`, got {got:?}"
                    ));
                }
            }
            let text = rendered(d);
            for m in messages {
                if !text.lines().any(|l| l.contains(m)) {
                    return Err(format!(
                        "`{name}`: no error line contains the pinned message `{m}`; the errors were:\n{text}"
                    ));
                }
            }
            Ok(())
        }
    }
}

/// Every `.antt` file under `fixtures/surface/{accept,reject,libraries}` is a fixture ([`run_surface`]), but for the files
/// that hold `mod` lines alone, which make the others modules ([`run_surface_file`]).
#[test]
fn surface_fixture_gate() {
    antt_terms::with_large_stack(|stack| {
        let root = fixtures_root().join("surface");
        let mut failures = Vec::new();
        let mut count = 0;
        for under in ["accept", "reject"] {
            let mut files = Vec::new();
            walk(&root.join(under), &mut files);
            for p in &files {
                let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
                let core = name.ends_with(".core.antt") || name.ends_with(".core.nf");
                match p.extension().and_then(|e| e.to_str()) {
                    _ if core => failures.push(format!(
                        "{}: a core-format file (.core.antt/.core.nf) under fixtures/surface/{under}/; surface fixtures are plain .antt",
                        p.display()
                    )),
                    Some("antt") => {
                        if let Err(msg) =
                            run_surface_file(p, Some(under), Default::default(), &mut count, stack)
                        {
                            failures.push(format!(
                                "{}: {msg}",
                                p.strip_prefix(&root).unwrap_or(p).display()
                            ));
                        }
                    }
                    Some("nf") if p.with_extension("antt").exists() => {}
                    _ if *p == root.join(under).join(antt_elab::project::PROJECT_FILE) => {}
                    // a report golden beside its fixture (tests/report.rs `report_goldens`)
                    Some("json")
                        if name.ends_with(".report.json")
                            && p.with_extension("").with_extension("antt").exists() => {}
                    _ => failures.push(format!(
                        "{}: unexpected file in fixtures/surface/{under}/",
                        p.display()
                    )),
                }
            }
        }
        // library fixtures (docs/packaging.md §2.2): trees with an `antt-project.json` at their
        // root and modules under `src/`, importing each other; every module carries the usual
        // header and is checked as `antt check` would check it, through the project file
        let mut files = Vec::new();
        walk(&root.join("libraries"), &mut files);
        let mut libraries = 0;
        for p in &files {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            match p.extension().and_then(|e| e.to_str()) {
                _ if name == antt_elab::project::PROJECT_FILE => libraries += 1,
                Some("antt") if !name.ends_with(".core.antt") => {
                    if let Err(msg) =
                        run_surface_file(p, None, Default::default(), &mut count, stack)
                    {
                        failures.push(format!(
                            "{}: {msg}",
                            p.strip_prefix(&root).unwrap_or(p).display()
                        ));
                    }
                }
                Some("nf") if p.with_extension("antt").exists() => {}
                // a library may say what it is for beside its project file
                Some("md")
                    if name == "README.md"
                        && p.with_file_name(antt_elab::project::PROJECT_FILE).exists() => {}
                // and there the incremental oracle writes its edits of the library down (`the_edits_of_the_fixture_are_written_down`)
                Some("jsonl")
                    if name == "EDITS.jsonl"
                        && p.with_file_name(antt_elab::project::PROJECT_FILE).exists() => {}
                _ => failures.push(format!(
                    "{}: unexpected file in fixtures/surface/libraries/",
                    p.display()
                )),
            }
        }
        if libraries == 0 {
            failures.push(format!(
                "no library fixture (a tree with an {}) under {}/libraries — the gate refuses to pass vacuously",
                antt_elab::project::PROJECT_FILE,
                root.display()
            ));
        }
        eprintln!(
            "SURFACE-FIXTURE-GATE: {count} fixture(s) under {} ({libraries} librar{})",
            root.display(),
            if libraries == 1 { "y" } else { "ies" }
        );
        if count == 0 {
            failures.push(format!(
                "no fixtures found under {} — the gate refuses to pass vacuously",
                root.display()
            ));
        }
        if !failures.is_empty() {
            panic!(
                "SURFACE-FIXTURE-GATE: {} failure(s):\n{}",
                failures.len(),
                failures.join("\n")
            );
        }
    });
}

/// A note has the kind that the code which made it gave it. For each kind that some fixture draws: one fixture that draws it. The kinds in `elsewhere` are
/// those that no fixture happens to draw: they are met in antt-elab's own tests. No text is known that draws the one in `by_no_test`: a limit
/// would have to stop the kernel at a constant within which the elaboration of the whole declaration had stayed. The three lists are all the kinds there are.
#[test]
fn for_each_kind_of_note_that_the_fixtures_draw_there_is_one_that_draws_it() {
    use antt_elab::report::NoteKind as K;
    let drawn = [
        (
            K::WhichRunIsTold,
            "surface/reject/core/TwoPairsFitAConjunctionOfBlanks.antt",
        ),
        (K::NeverHolds, "surface/accept/cubical/DeadBinders.antt"),
        (
            K::NotChecked,
            "surface/reject/axioms/AnAxiomInAMutualBlock.antt",
        ),
        (
