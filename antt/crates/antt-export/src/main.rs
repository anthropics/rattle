// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt-export [--step-limit N] [--part] -o OUT (FILE.core.antt… | [--natives] SRC)`: check the core files, in
//! the order given, or the library whose source root is the directory SRC, in one session made from sources
//! alone, and write what the kernel then holds (`docs/export-format.md`, section 7). Nothing is
//! written unless every file, or every module of the library, was admitted in full.
#![forbid(unsafe_code)]

use antt_elab::ast::ImplicitBinder;
use antt_elab::elab::Table;
use antt_elab::session::kernel::Decides;
use antt_export::part::Part;
use antt_terms::Globals;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::store::Limits;
use antt_terms::syntax::{ConRef, SortRef};
use antt_text::copy::Referent;
use std::process::ExitCode;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

const USAGE: &str =
    "usage: antt-export [--step-limit N] [--part] -o OUT (FILE.core.antt… | [--natives] SRC)
       (SRC: the source root of a library, as its antt-project.json names it)";

/// A session to write, the words for its header, and the elaborator's table, if it made the session.
type Made = (Globals, String, Option<Table>);

/// Why there is no session to write: the exit status, and the words. The statuses are `antt`'s:
/// 1 something in the text is refused, 2 the command was called incorrectly, 3 nothing is refused and a limit was met.
type Failed = (u8, String);

/// The status where a session cannot be opened, as `antt` gives it.
fn unopened(why: &antt_terms::ReserveError) -> u8 {
    match why {
        antt_terms::ReserveError::TooLarge => 2,
        _ => 3,
    }
}

/// The core files, checked in the order given in one session.
fn of_core_files(files: &[String], limits: Limits) -> Result<Made, Failed> {
    let globals = Globals::try_with_limits(limits)
        .map_err(|e| (unopened(&e), format!("the session cannot be made: {e}")))?;
    let natives = globals.natives();
    let session = antt_elab::session::kernel::core_session_over(globals, natives);
    let mut session = session.map_err(|why| (2, why))?;
    for file in files {
        let text = std::fs::read_to_string(file).map_err(|e| (2, format!("{file}: {e}")))?;
        (session.load(&text)).map_err(|e| {
            use antt_text::FrontErrorKind::{Kernel, ResourceLimit};
            let at_a_limit = matches!(
                e.kind,
                ResourceLimit | Kernel(antt_terms::ErrorKind::ResourceLimit)
            );
            match at_a_limit {
                // (the words may name a flag of the `antt` command's that this command does not take)
                true => (
                    3,
                    format!(
                        "{file}: a limit was met: {e} (of the session's limits this command has a flag for the steps alone)"
                    ),
                ),
                false => (1, format!("{file}: refused: {e}")),
            }
        })?;
    }
    let made_by = format!(
        "core files checked in one session; files: {}",
        files.join(", ")
    );
    Ok((session.into_globals(), made_by, None))
}

/// The library whose source root is `src`, elaborated from source in one session as `antt check
/// --no-cache` does it, with the modules of its dependencies that its imports reach.
/// `out` is where the file will be written, and `steps` the step limit that was asked
/// for, which `limits` has too. With `natives` the project file may enable native extensions.
fn of_a_library(
    src: &str,
    out: &str,
    steps: Option<u64>,
    limits: Limits,
    natives: bool,
) -> Result<Made, Failed> {
    use antt_elab::project::{PROJECT_FILE, Project};
    use antt_elab::session::{CheckOptions, check_library};
    let project = Project::locate(std::path::Path::new(src))
        .map_err(|e| (2, e))?
        .ok_or_else(|| {
            let why = format!("no {PROJECT_FILE} in that directory or above it");
            (2, format!("{src}: {why} says what library it is"))
        })?;
    let here = std::fs::canonicalize(src).map_err(|e| (2, format!("{src}: {e}")))?;
    let is_here = |l: &antt_elab::project::Library| {
        l.src()
            .and_then(|src| std::fs::canonicalize(src).ok())
            .as_ref()
            == Some(&here)
    };
    let Some(library) = project.libraries.iter().position(is_here) else {
        let roots: Vec<String> = (project.libraries.iter())
            .filter_map(|l| Some(format!("{} ({})", l.src()?.display(), l.name)))
            .collect();
        let (file, roots) = (project.file.display(), roots.join(", "));
        return Err((
            2,
            format!("{src} is no library's source root; {file} has: {roots}"),
        ));
    };
    // (nothing that is there already is replaced, except an older export: [`in_the_way`]. So no source
    // can be written over. This keeps a NEW file from being put among the sources)
    for written in [out.to_string(), partial(out)] {
        for src in project.libraries.iter().filter_map(|l| l.src()) {
            let root = src.display().to_string();
            if is_under(&written, &root) {
                let why = "would be written among the sources of the project's libraries";
                return Err((2, format!("{written} {why}, under {root}")));
            }
        }
    }
    // (no cache, no holes, and no native extension but those of the project file, if the flag allows them)
    let mut options = CheckOptions::under(limits);
    if natives {
        use antt_terms::native::{NativeRegistry, NativeSet};
        options.natives = NativeSet::none_of(NativeRegistry::new(antt_native::ALL));
    } else if !project.native_extensions.is_empty() {
        let file = project.file.display();
        return Err((
            2,
            format!("give --natives: {file} enables native extensions"),
        ));
    }
    antt_elab::session::natives_of(options.natives, Some(&project)).map_err(|why| (2, why))?;
    let checked = check_library(&project, library, options).map_err(|e| {
        use antt_elab::session::LibraryNotChecked::{Refused, Unlisted};
        let status = match &e {
            Unlisted(_) => 2,
            Refused(_, antt_elab::session::SessionRefused::Arena(refused)) => {
                unopened(&refused.why)
            }
            Refused(_, antt_elab::session::SessionRefused::NotApart(_)) => 2,
        };
        (status, e.to_string())
    })?;
    let name = &project.libraries[library].name;
    let own = checked.own_modules().count();
    if own == 0 && checked.unusable.is_empty() {
        return Err((2, format!("the library {name} has no module under {src}")));
    }
    // (an axiom is no refusal: the file says of each item how it was admitted, and of the session that it is not clean)
    use antt_elab::session::Verdict;
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    let admitted = checked.unusable.is_empty()
        && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms);
    if !admitted {
        let stands = |m: &&antt_elab::session::ModuleReport| {
            matches!(m.verdict(), Verdict::Accepted | Verdict::AcceptedWithAxioms)
        };
        let refused: Vec<&str> = (checked.modules.iter().filter(|m| !stands(m)))
            .map(|m| m.name.as_str())
            .collect();
        let directory = project.file.parent().unwrap_or(&here).display().to_string();
        let mut why = format!(
            "the library {name}, with what it imports from its dependencies, is not admitted in full. For the errors: antt check --no-cache {}'{}'.",
            steps.map_or(String::new(), |n| format!("--step-limit {n} ")),
            directory.replace('\'', "'\\''")
        );
        if let Some(first) = refused
            .get(..refused.len().min(10))
            .filter(|f| !f.is_empty())
        {
            why += &format!(" The modules with errors: {}", first.join(", "));
            why += &match refused.len() - first.len() {
                0 => ".".to_string(),
                more => format!(", and {more} more."),
            };
        }
        if !checked.unusable.is_empty() {
            why += &format!(
                " Files under {src} that are no module: {}.",
                checked.unusable.len()
            );
        }
        // (as `antt check` of the project's folder: a file that is no module is refused)
        let status = match verdict {
            _ if !checked.unusable.is_empty() => 1,
            Verdict::RejectedUser
            | Verdict::Accepted
            | Verdict::AcceptedWithAxioms
            | Verdict::AcceptedWithHoles => 1,
            Verdict::NoModule => 2,
            Verdict::RejectedElaboratorBug
            | Verdict::OutOfMemory
            | Verdict::OutOfStack
            | Verdict::MemoryLimit
            | Verdict::StepLimit
            | Verdict::BodyNotHanded => 3,
        };
        return Err((status, why));
    }
    // (those options let in no item on trust, no native extension without --natives, and no definition with no body but the axioms that the run lists and
    // the two that are built in)
    let trust = checked.globals.trust_report();
    let mut assumed: Vec<String> = trust.assumed.iter().map(|name| name.to_string()).collect();
    // (the kernel still holds the items of a module that the run opened and then had no use for, and they are written too)
    let idle = antt_elab::session::axioms_of(&checked.opened_for_nothing);
    let mut listed: Vec<String> = (checked.axioms().iter().chain(&idle))
        .map(|a| a.whole_name())
        .chain(antt_elab::session::BUILT_IN_AXIOMS.map(String::from))
        .collect();
    assumed.sort();
    listed.sort();
    assert!(
        assumed == listed
            && trust.on_trust.is_empty()
            && (natives || trust.native_extensions.is_empty()),
        "a fault in antt-export: what the session of the library {name} holds unchecked is not exactly the axioms that its check lists"
    );
    let of_dependencies = checked.modules.len() - own;
    let made_by = format!(
        "the library {name}, elaborated from source in one session; modules of its own: {own}; of \
         its dependencies: {of_dependencies}; source root: {src}"
    );
    Ok((checked.globals, made_by, Some(checked.table)))
}

/// A line for each sealed constant that is marked `unfoldable` and each `pub` bundle, in the order of their names. The mark is
/// on the elaborator's row: the kernel does not hold it.
fn unfoldable(g: &Globals, table: &Table) -> Vec<String> {
    let marked = |item| match item {
        ItemRef::Def(d) => {
            let (row, def) = (table.filled(table.row_of_definition(d)?)?, g.def(d)?);
            let bundle = matches!(def.body, DefBody::Symbol(_)) && !row.private;
            (bundle || row.unfoldable && def.body == DefBody::Sealed).then_some(def)
        }
        _ => None,
    };
    let sealed = g.item_refs().filter_map(marked);
    let names: std::collections::BTreeSet<&str> = sealed.map(|d| &*d.name).collect();
    (names.iter().map(|name| format!("unfoldable {name}"))).collect()
}

/// The marks of `item`'s signatures: which of their leading binders are implicit (1) or instances (2). Empty if none is.
fn signature_marks(g: &Globals, table: &Table, item: ItemRef) -> Vec<u8> {
    let signatures = match item {
        ItemRef::Def(d) => vec![Referent::Def(d)],
        ItemRef::Record(r) => vec![Referent::Record(r)],
        ItemRef::Data(data) => {
            let declared = g.data(data).expect("an item of the session");
            let sorts = (0..declared.sorts.len() as u32).map(|sort| SortRef { data, sort });
            let cons = (0..declared.cons.len() as u32).map(|con| ConRef { data, con });
            Vec::from_iter(sorts.map(Referent::Sort).chain(cons.map(Referent::Con)))
        }
    };
    let (mut out, mut any) = (Vec::new(), false);
    for signature in signatures {
        let row = table.row_of_item(signature).and_then(|it| table.filled(it));
        let binders = row.map_or(&[][..], |it| &it.telescope);
        let mark =
            |it: &Option<ImplicitBinder>| it.as_ref().map_or(0, |it| 1 + u8::from(it.instance));
        out.extend((binders.len() as u32).to_le_bytes());
        out.extend(binders.iter().map(mark));
        any |= binders.iter().any(Option::is_some);
    }
    if any { out } else { Vec::new() }
}

/// OUT, the step limit, the files, and whether `--natives` and `--part` are given.
type Asked = (String, Option<u64>, Vec<String>, [bool; 2]);

/// What the command line asks for, or what is wrong with it.
fn arguments(args: Vec<String>) -> Result<Asked, String> {
    let (mut out, mut steps, mut files) = (None, None, Vec::new());
    let (mut natives, mut part) = (false, false);
    let mut args = args.into_iter();
    while let Some(a) = args.next() {
        let mut value = |slot: &mut Option<String>| match (slot.is_some(), args.next()) {
            (true, _) => Err(format!("{a} is given twice")),
            (false, None) => Err(format!("{a} is the last word: it takes a value")),
            (false, Some(v)) if v.is_empty() => Err(format!("the value of {a} is empty")),
