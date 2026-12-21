


















                        "{file}: a limit was met: {e} (of the session's limits this command has a flag for the steps alone)"
                        .as_ref()
                        .map_or(Vec::new(), |t| signature_marks(&g, t, it))
                     alone)"
                    "antt-export: (of the session's limits this command has a flag for the steps \
                    "{a} is no flag of this command (a file whose name begins with - is given as ./{a})"
                    ),
                    .expect("memory takes it");
                    .write(&header, &said, &mut bytes)
                    3,
                    format!(
                    table
                " Files under {src} that are no module: {}.",
                "{a} takes a value, and {v} looks like a flag (a file whose name begins with - is given as ./{v})"
                (Part::of(&g, &all, &|_| true).expect("made from sources, it has each body"))
                ));
                ),
                );
                *slot = Some(v);
                // (neither kind of session lets in a hole, so what has no body is an axiom)
                // (the words may name a flag of the `antt` command's that this command does not take)
                0 => ".".to_string(),
                1 => "clean",
                2,
                _ => "NOT clean",
                _ if part => "not in a part",
                bytes
                checked.unusable.len()
                e.kind,
                eprintln!(
                eprintln!("antt-export: nothing is written: {limit}");
                ExitCode::from(3)
                false => (1, format!("{file}: refused: {e}")),
                format!("{beside}, which would then be moved onto {out}: {e}"),
                let (all, mut bytes) = (Vec::from_iter(g.item_refs()), Vec::new());
                let _ = std::fs::remove_file(&beside);
                let limit = antt_text::words::for_the_command(limit);
                let said = |it| {
                let why = "would be written among the sources of the project's libraries";
                let why = format!("the export is written to {beside}, then moved onto {out}");
                more => format!(", and {more} more."),
                of_a_library(src, &out, steps, limits, natives)
                Ok(())
                ResourceLimit | Kernel(antt_terms::ErrorKind::ResourceLimit)
                return Err((2, format!("{written} {why}, under {root}")));
                return Err(format!(
                return fail(2, format!("{why}; {beside} cannot be cleared for it: {e}"));
                return fail(status, format!("{out} is not written: {why}"));
                true => (
                unopened(&refused.why)
                };
             does: antt-export replaces nothing else. Give another OUT, or remove it if it is \
             not wanted"
             thread reserves {gib} GiB for its stack and cannot be started: {why}"
            "--natives" => natives = true,
            "--part" => part = true,
            "--step-limit" => value(&mut steps)?,
            "-o" => value(&mut out)?,
            "antt-export: nothing is written: raise the address-space limit (ulimit -v): the working \
            "antt-export: {out}: {} items, {} bytes; the kernel's trust report is {}",
            "antt-export: {what}; no cache; step limit: {}",
            "the library {name}, with what it imports from its dependencies, is not admitted in full. For the errors: antt check --no-cache {}'{}'.",
            "{dir} is a directory: a library's source root is given alone"
            "{odd:?} holds a control character, and would break the header's lines"
            "{out} cannot be written: {} is no directory",
            "{out} is a project file's name, and antt would read it as one: give another OUT"
            "{written} is there already{why}, and is no regular file that begins as an export \
            && (natives || trust.native_extensions.is_empty()),
            && trust.on_trust.is_empty()
            (2, format!("{src}: {why} says what library it is"))
            (bundle || row.unfoldable && def.body == DefBody::Sealed).then_some(def)
            (false, None) => Err(format!("{a} is the last word: it takes a value")),
            (false, Some(v)) => {
            (false, Some(v)) if v.is_empty() => Err(format!("the value of {a} is empty")),
            (false, Some(v)) if v.starts_with('-') => Err(format!(
            (true, _) => Err(format!("{a} is given twice")),
            )),
            );
            );
            );
            .and_then(|f| f.take(1 + begins.len() as u64).read_to_end(&mut first))
            .and_then(|src| std::fs::canonicalize(src).ok())
            .as_ref()
            .collect();
            .collect();
            .create_new(true)
            .filter(|_| !part);
            .filter(|f| !f.is_empty())
            .filter_map(|l| Some(format!("{} ({})", l.src()?.display(), l.name)))
            .get(..refused.len().min(10))
            .into_iter()
            .is_ok()
            .map(|m| m.name.as_str())
            .open(&beside);
            .write(true)
            // (the project file itself is no source root: said with the list of those it has)
            // (what someone else has just made there is not this command's to remove)
            2,
            2,
            == Some(&here)
            [src] if std::path::Path::new(src).is_dir() || names_a_project_file(src) => {
            _ => files.push(a),
            _ => {}
            _ if !checked.unusable.is_empty() => 1,
            _ if a.starts_with('-') => {
            antt_export::lister::list(&g).len(),
            build: &build[..own.unwrap_or(build.len())],
            bytes.len(),
            d.display()
            directory.replace('\'', "'\\''")
            eprintln!("antt-export: {why}");
            eprintln!("antt-export: {why}\n{USAGE}");
            Err((status @ (1 | 3), why)) => {
            Err((status, why)) => return fail(status, why),
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            ExitCode::from(status)
            false => antt_export::file::write_under::<Decides>(&g, &header),
            false => format!(" (the export is written there, then moved onto {out})"),
            files => of_core_files(files, limits),
            format!("--step-limit takes a whole number from 1 to 2⁶⁴ − 1, but got {s}")
            format!("give --natives: {file} enables native extensions"),
            format!("{src} is no library's source root; {file} has: {roots}"),
            hook(info);
            if e.kind() != std::io::ErrorKind::AlreadyExists {
            if is_under(&written, &root) {
            let (row, def) = (table.filled(table.row_of_definition(d)?)?, g.def(d)?);
            let _ = std::fs::remove_file(&beside);
            let at_a_limit = matches!(
            let bundle = matches!(def.body, DefBody::Symbol(_)) && !row.private;
            let cons = (0..declared.cons.len() as u32).map(|con| ConRef { data, con });
            let declared = g.data(data).expect("an item of the session");
            let root = src.display().to_string();
            let sorts = (0..declared.sorts.len() as u32).map(|sort| SortRef { data, sort });
            let why = format!("no {PROJECT_FILE} in that directory or above it");
            limits = limits.with_max_steps(n);
            made_by: &made_by,
            match antt_export::lister::session_byte::<Decides>(&g) {
            match at_a_limit {
            matches!(m.verdict(), Verdict::Accepted | Verdict::AcceptedWithAxioms)
            None => std::panic::resume_unwind(payload),
            Ok(session) => session,
            Refused(_, antt_elab::session::SessionRefused::Arena(refused)) => {
            Refused(_, antt_elab::session::SessionRefused::NotApart(_)) => 2,
            return ExitCode::from(2);
            return fail(
            return fail(2, format!("{out}: {e}"));
            return fail(2, why);
            Some(limit) => {
            steps.map_or("the kernel's default".to_string(), |n| n.to_string()),
            steps.map_or(String::new(), |n| format!("--step-limit {n} ")),
            true => String::new(),
            true => {
            Unlisted(_) => 2,
            use antt_text::FrontErrorKind::{Kernel, ResourceLimit};
            Vec::from_iter(sorts.map(Referent::Sort).chain(cons.map(Referent::Con)))
            Verdict::NoModule => 2,
            Verdict::RejectedElaboratorBug
            Verdict::RejectedUser
            why += &format!(
            why += &format!(" The modules with errors: {}", first.join(", "));
            why += &match refused.len() - first.len() {
            | Verdict::Accepted
            | Verdict::AcceptedWithAxioms
            | Verdict::AcceptedWithHoles => 1,
            | Verdict::BodyNotHanded => 3,
            | Verdict::MemoryLimit
            | Verdict::OutOfMemory
            | Verdict::OutOfStack
            | Verdict::StepLimit
            |it: &Option<ImplicitBinder>| it.as_ref().map_or(0, |it| 1 + u8::from(it.instance));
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
            };
         its dependencies: {of_dependencies}; source root: {src}"
        "a fault in antt-export: what the session of the library {name} holds unchecked is not exactly the axioms that its check lists"
        "core files checked in one session; files: {}",
        "the library {name}, elaborated from source in one session; modules of its own: {own}; of \
        && let Some(dir) = files.iter().find(|f| std::path::Path::new(f).is_dir())
        && matches!(first.split_first(), Some((19 | 27, rest)) if rest == begins);
        && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms);
        && std::fs::File::open(written)
        (Ok(parent), Ok(dir)) => dir.is_dir() && parent.starts_with(dir),
        (session.load(&text)).map_err(|e| {
        (status, e.to_string())
        )
        ));
        ));
        ));
        ));
        ));
        ));
        );
        );
        );
        );
        .chain(antt_elab::session::BUILT_IN_AXIOMS.map(String::from))
        .collect();
        .collect();
        .filter(|d| !d.as_os_str().is_empty());
        .filter(|d| !d.as_os_str().is_empty());
        .find_map(|w| in_the_way(w, &out))
        .iter()
        .map(|a| a.whole_name())
        .map(|w| w.into_string().ok())
        .map_err(|e| (2, e))?
        .map_err(|e| (unopened(&e), format!("the session cannot be made: {e}")))?;
        .ok_or_else(|| {
        .parent()
        .parent()
        // (a part's writer adds the lines on native extensions itself)
        // (as `antt check` of the project's folder: a file that is no module is refused)
        // (looked at again: the check may have taken a while, and something may stand there now)
        // (the arena that the `antt` command takes by default)
        // either name is this command's own, or nothing: [`in_the_way`]. An older OUT.partial is
        // executable's own identity, which no other program of the same build shares
        // removed and the file made anew)
        // the first half alone: the second, from the last ".bid-" or ".unidentified-" on, is this
        // whole or not at all: written to OUT.partial, which is then moved onto OUT. (What bears
        _ => 3,
        _ => false,
        _ => None,
        antt_terms::ReserveError::TooLarge => 2,
        any |= binders.iter().any(Option::is_some);
        assumed == listed
        eprintln!(
        Err(e) => return Some(format!("{written}: {e}")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
        Err(payload) => match payload.downcast_ref::<ResourceLimitExceeded>() {
        Err(why) => {
        ExitCode::from(3)
        ExitCode::SUCCESS
        files.join(", ")
        for src in project.libraries.iter().filter_map(|l| l.src()) {
        format!(
        if !checked.unusable.is_empty() {
        if !info.payload().is::<ResourceLimitExceeded>() {
        if let Err(e) = anew.and_then(|mut f| std::io::Write::write_all(&mut f, &bytes)) {
        if let Err(e) = std::fs::rename(&beside, &out) {
        if let Some(first) = refused
        if let Some(n) = steps {
        if let Some(why) = [&out, &beside].iter().find_map(|w| in_the_way(w, &out)) {
        ItemRef::Data(data) => {
        ItemRef::Def(d) => vec![Referent::Def(d)],
        ItemRef::Def(d) => {
        ItemRef::Record(r) => vec![Referent::Record(r)],
        l.src()
        let (file, roots) = (project.file.display(), roots.join(", "));
        let (g, what, table) = match session {
        let anew = std::fs::OpenOptions::new()
        let beside = partial(&out);
        let binders = row.map_or(&[][..], |it| &it.telescope);
        let build = antt_elab::artifact::kernel_build();
        let bytes = match part {
        let directory = project.file.parent().unwrap_or(&here).display().to_string();
        let fail = |status: u8, why: String| {
        let file = project.file.display();
        let gib = antt_terms::STACK_BYTES >> 30;
        let header = antt_export::file::Header {
        let lines = natives.chain(table.iter().flat_map(|table| unfoldable(&g, table)));
        let mark =
        let marks = [".bid-", ".unidentified-"];
        let mut limits = Limits::on(stack);
        let mut made_by = format!(
        let mut value = |slot: &mut Option<String>| match (slot.is_some(), args.next()) {
        let mut why = format!(
        let natives = antt_export::lister::natives(&g)
        let own = marks.iter().filter_map(|m| build.rfind(m)).max();
        let refused: Vec<&str> = (checked.modules.iter().filter(|m| !stands(m)))
        let roots: Vec<String> = (project.libraries.iter())
        let row = table.row_of_item(signature).and_then(|it| table.filled(it));
        let session = match &files[..] {
        let stands = |m: &&antt_elab::session::ModuleReport| {
        let status = match &e {
        let status = match verdict {
        let text = std::fs::read_to_string(file).map_err(|e| (2, format!("{file}: {e}")))?;
        let why = match written == out {
        made_by.extend(lines.map(|line| format!("\n{line}")));
        match a.as_str() {
        match std::fs::remove_file(&beside) {
        None => None,
        Ok(asked) => asked,
        Ok(meta) => meta,
        Ok(status) => status,
        options.natives = NativeSet::none_of(NativeRegistry::new(antt_native::ALL));
        out.extend((binders.len() as u32).to_le_bytes());
        out.extend(binders.iter().map(mark));
        println!(
        return Err("--natives goes with a library's source root".into());
        return Err("nothing to check: give core files, or a library's source root".into());
        return Err((
        return Err((
        return Err((2, format!("the library {name} has no module under {src}")));
        return Err((status, why));
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!("{out} names a directory: OUT is a file"));
        return Err(why);
        Some(s) => Some(s.parse::<u64>().ok().filter(|&n| n > 0).ok_or_else(|| {
        use antt_elab::session::LibraryNotChecked::{Refused, Unlisted};
        use antt_terms::native::{NativeRegistry, NativeSet};
        {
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
        })?),
        })?;
        })?;
        },
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
       (SRC: the source root of a library, as its antt-project.json names it)";
    "usage: antt-export [--step-limit N] [--part] -o OUT (FILE.core.antt… | [--natives] SRC)
    (!ours).then(|| {
    (names.iter().map(|name| format!("unfoldable {name}"))).collect()
    );
    );
    );
    // (an axiom is no refusal: the file says of each item how it was admitted, and of the session that it is not clean)
    // (no cache, no holes, and no native extension but those of the project file, if the flag allows them)
    // (nothing that is there already is replaced, except an older export: [`in_the_way`]. So no source
    // (the first str: its length in eight bytes, 19 or for a part 27, then the words up to the version)
    // (the kernel still holds the items of a module that the run opened and then had no use for, and they are written too)
    // (those options let in no item on trust, no native extension without --natives, and no definition with no body but the axioms that the run lists and
    // A limit of the session that is met outside any item's check (the arena of terms is full)
    // can be written over. This keeps a NEW file from being put among the sources)
    // kernel's words, and not as a panic
    // the two that are built in)
    // unwinds with the kernel's own payload, which no front door catches: said here, in the
    antt_elab::session::natives_of(options.natives, Some(&project)).map_err(|why| (2, why))?;
    assert!(
    assumed.sort();
    ended.unwrap_or_else(|why| {
    for file in files {
    for signature in signatures {
    for written in [out.to_string(), partial(out)] {
    format!("{out}.partial")
    if !admitted {
    if any { out } else { Vec::new() }
    if files.is_empty() {
    if files.len() > 1
    if let Some(d) = directory.filter(|d| !d.is_dir()) {
    if let Some(odd) = files.iter().find(|f| f.contains(char::is_control)) {
    if let Some(why) = [out.clone(), partial(&out)]
    if names_a_project_file(&out) {
    if natives && !std::path::Path::new(&files[0]).is_dir() && !names_a_project_file(&files[0]) {
    if natives {
    if out.ends_with('/') {
    if own == 0 && checked.unusable.is_empty() {
    let (mut natives, mut part) = (false, false);
    let (mut out, mut any) = (Vec::new(), false);
    let (mut out, mut steps, mut files) = (None, None, Vec::new());
    let (out, steps, files, [natives, part]) = match asked.and_then(arguments) {
    let admitted = checked.unusable.is_empty()
    let asked = words.ok_or("a word of the command line is not UTF-8".to_string());
    let begins = b"\0\0\0\0\0\0\0antt stored items ";
    let checked = check_library(&project, library, options).map_err(|e| {
    let directory = std::path::Path::new(&out)
    let ended = antt_terms::try_with_large_stack(move |stack| {
    let globals = Globals::try_with_limits(limits)
    let here = std::fs::canonicalize(src).map_err(|e| (2, format!("{src}: {e}")))?;
    let hook = std::panic::take_hook();
    let idle = antt_elab::session::axioms_of(&checked.opened_for_nothing);
    let is_here = |l: &antt_elab::project::Library| {
    let made_by = format!(
    let made_by = format!(
    let marked = |item| match item {
    let meta = match std::fs::symlink_metadata(written) {
    let mut args = args.into_iter();
    let mut assumed: Vec<String> = trust.assumed.iter().map(|name| name.to_string()).collect();
    let mut first = Vec::new();
    let mut listed: Vec<String> = (checked.axioms().iter().chain(&idle))
    let mut options = CheckOptions::under(limits);
    let mut session = session.map_err(|why| (2, why))?;
    let name = &project.libraries[library].name;
    let name = std::path::Path::new(path).file_name();
    let names: std::collections::BTreeSet<&str> = sealed.map(|d| &*d.name).collect();
    let natives = globals.natives();
    let of_dependencies = checked.modules.len() - own;
    let ours = meta.file_type().is_file()
    let out = out.ok_or("no -o OUT: where the file is to be written")?;
    let own = checked.own_modules().count();
    let parent = std::fs::canonicalize(parent.unwrap_or(std::path::Path::new(".")));
    let parent = std::path::Path::new(written)
    let project = Project::locate(std::path::Path::new(src))
    let sealed = g.item_refs().filter_map(marked);
    let session = antt_elab::session::kernel::core_session_over(globals, natives);
    let signatures = match item {
    let Some(library) = project.libraries.iter().position(is_here) else {
    let steps = match steps {
    let trust = checked.globals.trust_report();
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    let words: Option<Vec<String>> = (std::env::args_os().skip(1))
    limits: Limits,
    listed.sort();
    match (parent, std::fs::canonicalize(dir)) {
    match std::panic::catch_unwind(run) {
    match why {
    name.is_some_and(|n| n == antt_elab::project::PROJECT_FILE)
    natives: bool,
    Ok((checked.globals, made_by, Some(checked.table)))
    Ok((out, steps, files, [natives, part]))
    Ok((session.into_globals(), made_by, None))
    out: &str,
    src: &str,
    std::panic::set_hook(Box::new(move |info| {
    steps: Option<u64>,
    use antt_elab::project::{PROJECT_FILE, Project};
    use antt_elab::session::Verdict;
    use antt_elab::session::{CheckOptions, check_library};
    use antt_terms::store::ResourceLimitExceeded;
    use std::io::Read;
    while let Some(a) = args.next() {
    {
    {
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
    }
    }
    }
    }
    }
    } else if !project.native_extensions.is_empty() {
    })
    })
    }));
    });
    })?;
    };
    };
    };
    };
    };
    };
    };
#![forbid(unsafe_code)]
#[global_allocator]
) -> Result<Made, Failed> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt-export [--step-limit N] [--part] -o OUT (FILE.core.antt… | [--natives] SRC)`: check the core files, in
//! alone, and write what the kernel then holds (`docs/export-format.md`, section 7). Nothing is
//! the order given, or the library whose source root is the directory SRC, in one session made from sources
//! written unless every file, or every module of the library, was admitted in full.
/// --no-cache` does it, with the modules of its dependencies that its imports reach.
/// 1 something in the text is refused, 2 the command was called incorrectly, 3 nothing is refused and a limit was met.
/// `out` is where the file will be written, and `steps` the step limit that was asked
/// A line for each sealed constant that is marked `unfoldable` and each `pub` bundle, in the order of their names. The mark is
/// A session to write, the words for its header, and the elaborator's table, if it made the session.
/// begins so: it refuses the first byte in a text, and takes nothing from a file that is no text.
/// for, which `limits` has too. With `natives` the project file may enable native extensions.
/// like this command's work. THE COMMAND REPLACES NOTHING BUT ITS OWN OUTPUT: a name has to be free,
/// on the elaborator's row: the kernel does not hold it.
/// or that of a regular file that begins as an export does. Nothing that antt takes as a source
/// OUT, the step limit, the files, and whether `--natives` and `--part` are given.
/// So the command cannot write over a source, by whatever road it comes to read it, nor through a
/// symbolic link, nor over anything else of the user's.
/// The command proper ([`main`] wraps it).
/// The core files, checked in the order given in one session.
/// The library whose source root is `src`, elaborated from source in one session as `antt check
/// The marks of `item`'s signatures: which of their leading binders are implicit (1) or instances (2). Empty if none is.
/// The status where a session cannot be opened, as `antt` gives it.
/// What the command line asks for, or what is wrong with it.
/// Where the bytes go before they are moved onto OUT.
/// Whether `path` is spelled as a project file is.
/// Whether `written` would stand in the directory `dir` or below it.
/// Why `written` (OUT, or OUT.partial) may not be written, if something stands there that does not look
/// Why there is no session to write: the exit status, and the words. The statuses are `antt`'s:
const USAGE: &str =
fn arguments(args: Vec<String>) -> Result<Asked, String> {
fn in_the_way(written: &str, out: &str) -> Option<String> {
fn is_under(written: &str, dir: &str) -> bool {
fn main() -> ExitCode {
fn names_a_project_file(path: &str) -> bool {
fn of_a_library(
fn of_core_files(files: &[String], limits: Limits) -> Result<Made, Failed> {
fn partial(out: &str) -> String {
fn run() -> ExitCode {
fn signature_marks(g: &Globals, table: &Table, item: ItemRef) -> Vec<u8> {
fn unfoldable(g: &Globals, table: &Table) -> Vec<String> {
fn unopened(why: &antt_terms::ReserveError) -> u8 {
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
type Asked = (String, Option<u64>, Vec<String>, [bool; 2]);
type Failed = (u8, String);
type Made = (Globals, String, Option<Table>);
use antt_elab::ast::ImplicitBinder;
use antt_elab::elab::Table;
use antt_elab::session::kernel::Decides;
use antt_export::part::Part;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::Globals;
use antt_terms::store::Limits;
use antt_terms::syntax::{ConRef, SortRef};
use antt_text::copy::Referent;
use std::process::ExitCode;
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
