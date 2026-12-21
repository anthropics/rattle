// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! agda2antt — translate an Agda library (elaborated, through Agda's reflection) into antt
//! surface modules. The tool was built for Agda's cubical library. See
//! tools/agda2antt/README.md.
//!
//!   agda2antt dump --library LIB --work DIR [--own [--closure [--whole-files] [--again]]
//!                   [--seed NAME]...] MODULE...            run Agda, write DIR/dumps/M.dump:
//!                                                          M's whole closure, or with --own
//!                                                          only what M's own file declares
//!                                                          (--closure: and, by need, what
//!                                                          the files those definitions
//!                                                          mention declare; README.md)
//!   agda2antt emit --library LIB --out SRC DUMP...         write antt modules under SRC
//!   agda2antt port --library LIB --work DIR --out SRC MODULE...   both
//!   agda2antt residue --root TREE --antt BIN [--work DIR]  antt report over TREE/src,
//!                                                          writes DIR/residue/ (never
//!                                                          committed)
//!   agda2antt prune --root TREE --antt BIN [--work DIR]   keep only admitted declarations
//!                                                          under TREE/src; a module with
//!                                                          none left is removed; with
//!                                                          --work, the names of what was
//!                                                          dropped are marked 'pruned' in
//!                                                          DIR/emit-names.tsv
//!   agda2antt sample --library LIB [--work DIR] --out VALUES.json (--terms TERMS.json |
//!                    --first-order --names TSV DUMP...)    Agda's values of closed terms
//!
//! The folder above SRC, which is TREE, holds the antt-project.json that lists SRC as a library's
//! "src": every 'use' path that is written begins with that library's name.
//! LIB is a library's .agda-lib file; --library is given once for every library that a root
//! module, or anything it imports, belongs to (Agda's built-in library needs none).
//! --agda-flags "FLAGS" gives the flags the generated Agda modules are checked under (default:
//! what a module that imports the cubical library needs). --header-note "TEXT" is what each
//! generated antt module says, after the libraries' names, of how to regenerate it.
#![forbid(unsafe_code)]

mod agda;
mod antt;
mod antt_library;
mod copies;
mod dropped;
mod emit;
mod eta;
mod lift;
mod lifted;
mod names;
mod params;
mod passed;
mod residue;
mod sample;
mod sexp;
mod syntax;
mod tree;
mod uncurry;
mod users;
mod withs;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

type R<T> = Result<T, Box<dyn std::error::Error>>;

struct Opts {
    cmd: String,
    libraries: Vec<PathBuf>,
    agda_flags: String,
    work: PathBuf,
    /// --work was given (the default is one directory for every run)
    work_given: bool,
    /// sample: the list of terms to evaluate
    terms: Option<PathBuf>,
    /// sample: make the list from the dumps' types instead
    first_order: bool,
    /// sample --first-order: the emit-names.tsv to take each function's antt name and tags from
    names_table: Option<PathBuf>,
    /// sample: seconds Agda may take over one term
    seconds: u64,
    /// where emit and port write the modules; they require it
    out: Option<PathBuf>,
    agda: PathBuf,
    /// what a generated module says of how to regenerate it, after the libraries' names
    header_note: String,
    support: String,
    /// the tree residue and prune work on; they require it
    root: Option<PathBuf>,
    antt: PathBuf,
    explicit: bool,
    /// emit and port: every field label is written 'Module-Record-label' (README, Commands)
    qualified_labels: bool,
    only: Vec<String>,
    /// 'dump --own' (and 'port --own'): each root's dump holds that file's own definitions only
    own: bool,
    /// with --own: the files that the dumped definitions mention are dumped too, until none is left
    closure: bool,
    /// with --own: the walk of each root starts from these of its exported names only
    seeds: Vec<String>,
    /// with --own --closure: every file reached is dumped from all its exported names, not only
    /// from those asked of it
    whole_files: bool,
    /// with --own --closure: a root is dumped again though its dump is in the work directory
    again: bool,
    rest: Vec<String>,
}

/// Prints what is wrong with the command line, then the usage; runs nothing.
fn bad_command_line(what: &str) -> ! {
    eprintln!("agda2antt: {what}");
    usage()
}

fn usage() -> ! {
    eprintln!(
        "usage: agda2antt (dump|emit|port) --library PATH/NAME.agda-lib [--library ...] [--agda-flags \"FLAGS\"] [--work DIR] --out SRC [--agda BIN] [--header-note \"TEXT\"] [--support MODULE] [--explicit-implicits] [--qualified-labels] [--only MODULE]... [--own [--closure [--whole-files] [--again]] [--seed NAME]...] ARGS...   (dump takes no --out; --only, --explicit-implicits and --qualified-labels are for emit and port, --own and what goes with it for dump and port)\n       agda2antt residue --root TREE --antt BIN [--work DIR]   (writes DIR/residue/)\n       agda2antt prune --root TREE --antt BIN [--work DIR]   (keep only admitted declarations; a module with none is left out; with --work, DIR/emit-names.tsv gets 'pruned' for the names that went)\n       agda2antt sample --library PATH/NAME.agda-lib [--library ...] [--agda-flags \"FLAGS\"] [--work DIR] --out VALUES.json (--terms TERMS.json | --first-order --names emit-names.tsv DUMP...) [--seconds N] [--agda BIN]   (Agda's values of closed terms; with --first-order the terms are made from the dumps' types and written beside VALUES.json)"
    );
    std::process::exit(2)
}

fn parse_args() -> Opts {
    let mut args = std::env::args().skip(1);
    let cmd = args.next().unwrap_or_else(|| usage());
    let mut o = Opts {
        cmd,
        libraries: Vec::new(),
        agda_flags: agda::CUBICAL_FLAGS.into(),
        work: std::env::temp_dir().join("agda2antt"),
        work_given: false,
        terms: None,
        first_order: false,
        names_table: None,
        seconds: 60,
        out: None,
        agda: PathBuf::from("agda"),
        header_note: "Do not edit by hand: regenerate.".into(),
        support: "Cubical.Core.Everything".into(),
        root: None,
        antt: PathBuf::from("antt"),
        explicit: false,
        qualified_labels: false,
        only: Vec::new(),
        own: false,
        closure: false,
        seeds: Vec::new(),
        whole_files: false,
        again: false,
        rest: Vec::new(),
    };
    while let Some(a) = args.next() {
        let mut val = || {
            args.next()
                .unwrap_or_else(|| bad_command_line(&format!("{a} is given no value")))
        };
        match a.as_str() {
            // agda runs in the work directory, so what it is handed is made absolute
            "--library" => {
                let file = absolute(&a, val());
                if o.libraries.contains(&file) {
                    bad_command_line(&format!("--library {} is given twice", file.display()));
                }
                o.libraries.push(file);
            }
            "--agda-flags" => o.agda_flags = val(),
            "--cubical" => gone("--cubical was renamed --library"),
            "--agda-dir" => gone(
                "--agda-dir is no longer an option (Agda2Antt.agda is built into agda2antt): drop it",
            ),
            "--work" => {
                o.work = absolute(&a, val());
                o.work_given = true;
            }
            "--out" => o.out = Some(PathBuf::from(val())),
            "--terms" => o.terms = Some(PathBuf::from(val())),
            "--first-order" => o.first_order = true,
            "--names" => o.names_table = Some(PathBuf::from(val())),
            "--seconds" => {
                let v = val();
                o.seconds = v.parse().unwrap_or_else(|_| {
                    bad_command_line(&format!("--seconds {v} is not a number"))
                });
            }
            "--agda" => o.agda = PathBuf::from(val()),
            "--header-note" => o.header_note = val(),
            "--support" => o.support = val(),
            "--root" => o.root = Some(PathBuf::from(val())),
            "--antt" => o.antt = PathBuf::from(val()),
            "--only" => o.only.push(val()),
            "--own" => o.own = true,
            "--closure" => o.closure = true,
            "--seed" => o.seeds.push(val()),
            "--whole-files" => o.whole_files = true,
            "--again" => o.again = true,
            "--explicit-implicits" => o.explicit = true,
            "--qualified-labels" => o.qualified_labels = true,
            s if s.starts_with("--") => bad_command_line(&format!("there is no option {s}")),
            s => o.rest.push(s.to_string()),
        }
    }
    let cmd = o.cmd.as_str();
    let needs = match cmd {
        "dump" | "emit" | "port" | "sample" if o.libraries.is_empty() => {
            Some("--library PATH/NAME.agda-lib")
        }
        "emit" | "port" if o.out.is_none() => Some("--out SRC"),
        "sample" if o.out.is_none() => Some("--out VALUES.json"),
        "sample" if o.first_order == o.terms.is_some() => {
            Some("either --terms TERMS.json or --first-order with the dumps to read")
        }
        "sample" if o.first_order && o.rest.is_empty() => Some("a dump to read the types from"),
        "sample" if o.first_order && o.names_table.is_none() => {
            Some("--names WORK/emit-names.tsv, the names that emit gave")
        }
        "dump" | "port" if o.rest.is_empty() => Some("a module to dump"),
        "emit" if o.rest.is_empty() => Some("a dump to emit from"),
        "residue" | "prune" if o.root.is_none() => Some("--root TREE"),
        _ => None,
    };
    if let Some(what) = needs {
        bad_command_line(&format!("{cmd} needs {what}"));
    }
    // only the commands that run Agda write a libraries file; the work directory is checked as
    // it finally stands, the default too
    if matches!(cmd, "dump" | "port" | "sample") {
        for file in &o.libraries {
            in_libraries_file("--library", file);
        }
        in_libraries_file("--work", &o.work);
    }
    if cmd == "dump" && o.out.is_some() {
        bad_command_line("dump takes no --out: it writes its dumps under the --work directory");
    }
    // (an unknown command is told so before its options are judged)
    if !["dump", "emit", "port", "residue", "prune", "sample"].contains(&cmd) {
        bad_command_line(&format!("there is no command {cmd}"));
    }
    let own_options = o.own || o.closure || o.whole_files || o.again || !o.seeds.is_empty();
    if own_options && !matches!(cmd, "dump" | "port") {
        bad_command_line(&format!(
            "{cmd} takes none of --own, --closure, --whole-files, --again, --seed: they go with 'dump --own' and 'port --own', which write each root's own definitions only"
        ));
    }
    if !o.seeds.is_empty() && o.rest.len() > 1 {
        bad_command_line(
            "--seed goes with ONE root module: the names it gives are exported names of that module",
        );
    }
    if !o.seeds.is_empty() && !o.own {
        bad_command_line(
            "--seed needs --own: a dump without --own always starts from all its root's exported names",
        );
    }
    if own_options && !o.own {
        bad_command_line(
            "--closure, --whole-files and --again need --own: a dump without --own holds its root's whole closure already",
        );
    }
    if (o.whole_files || o.again) && !o.closure {
        bad_command_line(
            "--whole-files and --again need --closure: they say how the files that a closure run reaches, or finds already dumped, are treated",
        );
    }
    // --only means something to the commands that write modules, and to no other: the others
    // refuse it, so that it is not taken for a limit on what they read or dump
    if !o.only.is_empty() && !matches!(cmd, "emit" | "port") {
        let dump_note = if cmd == "dump" {
            "; what a dump holds is its root's whole closure, or with --own what the root's own file declares"
        } else {
            ""
        };
        bad_command_line(&format!(
            "{cmd} takes no --only: that option restricts which modules 'emit' and 'port' WRITE (they still read every dump they are given){dump_note}"
        ));
    }
    o
}

/// Refuses a path that Agda's libraries file cannot hold: agda2antt writes the paths of the
/// --library files and of the generated library's own file (under --work) into one, where Agda
/// ends an entry at a line end and cuts it at two dashes followed by white space (a dollar sign
/// is written doubled there, Agda::libraries_file).
fn in_libraries_file(option: &str, path: &Path) {
    if let Some(found) = cut_in_libraries_file(&path.to_string_lossy()) {
        bad_command_line(&format!(
            "{option} {path:?} has {found} in it, which Agda's libraries file cannot hold: use a path without it"
        ));
    }
}

/// What in 'text' Agda's reader of a libraries file would end or cut an entry at, if anything.
fn cut_in_libraries_file(text: &str) -> Option<&'static str> {
    if text.contains(['\n', '\r', '\u{c}', '\u{85}', '\u{2028}', '\u{2029}']) {
        return Some("a line end");
    }
    // (every place two dashes stand, overlapping ones too: 'a--- b' is cut at its second dash)
    let chars: Vec<char> = text.chars().collect();
    chars
        .windows(3)
        .any(|w| w[0] == '-' && w[1] == '-' && w[2].is_whitespace())
        .then_some("two dashes followed by white space")
}

/// Makes the value 'path' of 'option' absolute, against the current directory when it is
/// relative (the file need not exist yet). Agda runs in the work directory, so a path that
/// cannot be made absolute is refused.
fn absolute(option: &str, path: String) -> PathBuf {
    std::path::absolute(&path)
        .unwrap_or_else(|e| bad_command_line(&format!("{option} {path:?} cannot be used: {e}")))
}

/// What the driver reads from each --library file.
fn read_libraries(o: &Opts) -> R<Vec<agda::AgdaLib>> {
    o.libraries
        .iter()
        .map(|file| agda::AgdaLib::read(file))
        .collect()
}

/// An option of an earlier version: say what to write instead and run nothing.
fn gone(what: &str) -> ! {
    eprintln!("agda2antt: {what}; nothing done");
    std::process::exit(2)
}

/// One file of an '--own' run: what its dump holds and what other dumps ask of it.
#[derive(Default)]
struct OwnFile {
    /// the file's exported names, once Agda has listed them (one Agda run, kept for a re-dump)
    exported: Option<Vec<String>>,
    /// the names its dump has a record for
    have: std::collections::HashSet<QNameKey>,
    /// the names of this file that other dumps mention or re-export
    asked: Vec<syntax::QName>,
    /// it is dumped from all its exported names BY RIGHT (a root: from --seed's, if any are
    /// given): a root given on the command line, or any file under --whole-files
    whole: bool,
    /// the seeds of its dump: of its last dump by this run, or those that a dump read from the
    /// work directory says it was made from ('None': no dump yet, or one that does not say)
    seeded: Option<std::collections::BTreeSet<String>>,
    /// that dump was made from all the file's exported names
    seeded_whole: bool,
    /// dumped by this run (and not only read)
    made: bool,
    /// its walk is WIDENED to all its exported names though it has no right to them ('whole'):
    /// a name is asked of it that no exported name fits, or that a fitting one did not bring
    widen: bool,
    /// a widened walk failed in this run (for memory, say): it is dumped from the names asked of
    /// it only, and what they do not bring is given up
    whole_failed: bool,
    /// asked names that a dump of this run did not bring: not asked for again
    given_up: std::collections::HashSet<QNameKey>,
    /// its dump file, if it has one (this run's, or one found in the work directory)
    path: Option<PathBuf>,
    /// the names of the records of a dump found in the work directory that does not say what it
    /// was made from (a new dump of the file starts from the exported names they lie under)
    old_names: Vec<String>,
}

fn key(q: &syntax::QName) -> QNameKey {
    (q.text.to_string(), q.idx, q.module_hash)
}

/// The exported name of 'file' to start from for the name 'text' of that file: the name itself
/// if it is listed (a constructor 'D.c' and a field 'R.f' are), else the longest listed name
/// that it lies under; the parts that anonymous modules add ('_') do not count. None where no
/// exported name fits. A name that fits by its spelling need not lead there.
fn seed_for(file: &str, text: &str, exported: &[String]) -> Option<String> {
    let rest = text.strip_prefix(file)?.strip_prefix('.')?;
    let parts: Vec<&str> = rest
        .split('.')
        .filter(|s| !s.is_empty() && *s != "_")
        .collect();
    (1..=parts.len())
        .rev()
        .map(|k| parts[..k].join("."))
        .find(|c| exported.contains(c))
}

fn dump(o: &Opts, libraries: &[agda::AgdaLib], modules: &[String]) -> R<Vec<PathBuf>> {
    if let Some(flag) = agda::hides_marks(&o.agda_flags) {
        return Err(format!(
            "--agda-flags has {flag}: nothing is dumped. Under that flag Agda takes marks on binders that its reflection does not show ('@♭', '@++', '@tick'), so no dump would have them, and the translation would leave them out without a word. Take the flag out if the library checks without it; if not, the library has no translation."
        )
        .into());
    }
    if o.agda_flags
        .split_whitespace()
        .any(|w| w == "--erased-cubical")
    {
        return Err("--agda-flags has --erased-cubical: nothing is dumped. When a module under that flag imports a --cubical module, Agda treats every name of it as erased, and the dump would mark its constructors erased. Use --cubical: such a module imports both kinds.".into());
    }
    let ag = agda::Agda {
        agda: o.agda.clone(),
        libraries: libraries.to_vec(),
        flags: o.agda_flags.clone(),
        work: o.work.clone(),
        own: o.own,
    };
    let dumps = o.work.join("dumps");
    std::fs::create_dir_all(&dumps)?;
    if !o.own {
        // a whole-closure dump of each root, one after another
        let mut out = Vec::new();
        for m in modules {
            let t0 = std::time::Instant::now();
            let names = ag.module_contents(m)?;
            eprintln!(
                "agda2antt: {m}: {} exported names ({:.1}s)",
                names.len(),
                t0.elapsed().as_secs_f64()
            );
            let t1 = std::time::Instant::now();
            let text = ag.dump(m, &names)?;
            let n = text.lines().filter(|l| l.starts_with("(entry ")).count();
            let path = dumps.join(format!("{m}.dump"));
            std::fs::write(&path, &text)?;
            eprintln!(
                "agda2antt: {m}: {n} definitions in its closure dumped to {} ({:.1}s)",
                path.display(),
                t1.elapsed().as_secs_f64()
            );
            out.push(path);
        }
        return Ok(out);
    }
    // --own: each file's dump holds that file's own definitions. The roots are dumped from all
    // their exported names (or from --seed's); with --closure every file of which a dumped
    // definition mentions a name, or a root re-exports one, is dumped too, from the names asked
    // of it (from all its exported names with --whole-files), and a file whose dump is already
    // in the work directory is read instead (the conditions stand at 'found_here' below): so a
    // run that failed part-way is taken up again by the same command.
    let mut finder = {
        let mut roots: Vec<PathBuf> = libraries
            .iter()
            .flat_map(|lib| lib.include.iter().cloned())
            .collect();
        if let Some(p) = prim_root(&o.agda) {
            roots.push(p);
        }
        names::Names::new(roots)
    };
    let mut files: std::collections::BTreeMap<String, OwnFile> = std::collections::BTreeMap::new();
    let mut todo: std::collections::VecDeque<String> = modules.iter().cloned().collect();
    for m in modules {
        files.entry(m.clone()).or_default().whole = true;
    }
    let mut failed: Vec<(String, String)> = Vec::new();
    // names whose file could not be found: their guessed module is no file to dump (a guess is
    // remembered per file, so the later names of that file come back with it and no new guess)
    let mut homeless: Vec<String> = Vec::new();
    let mut guessed_files: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut agda_runs = 0usize;
    while let Some(m) = todo.pop_front() {
        if failed.iter().any(|(f, _)| *f == m) {
            continue;
        }
        let is_root = modules.contains(&m);
        let st = files.entry(m.clone()).or_default();
        if o.whole_files {
            st.whole = true;
        }
        let path = dumps.join(format!("{m}.dump"));
        // A dump that is already in the work directory (--closure only: a plain --own dumps what
        // it is given). What it says it was made from is taken over in every case, so that a
        // new dump of the file keeps what the old one held (another root's run in the same
        // work directory may need it). The dump itself is read in place of a run of Agda,
        // unless it is a root's under --again, older than its own source, cut short, or made by an
        // older agda2antt.
        let mut text: Option<String> = None;
        let mut found_here: Option<usize> = None;
        if o.closure && st.path.is_none() && !st.made && st.seeded.is_none() && path.is_file() {
            let found = std::fs::read_to_string(&path)?;
            match found
                .lines()
                .map(str::trim)
                .find(|l| l.starts_with("(seeds"))
            {
                Some("(seeds-all)") => {
                    st.seeded = Some(Default::default());
                    st.seeded_whole = true;
                }
                Some(l) => {
                    st.seeded = Some(
                        l.trim_start_matches("(seeds")
                            .trim_end_matches(')')
                            .split_whitespace()
                            .map(str::to_string)
                            .collect(),
                    );
                }
                None => {}
            }
            // (a dump that was cut short is not one: its records must parse, and the macro's own
            // count of them must match the '(entry' lines)
            let parsed = emit::Library::parse(&found);
            let declared = found.lines().find_map(|l| {
                l.strip_prefix("(end ")?
                    .strip_suffix(')')?
                    .parse::<usize>()
                    .ok()
            });
            let entry_lines = found.lines().filter(|l| l.starts_with("(entry ")).count();
            let when = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
            let newer_source = match (finder.source_file(&m).and_then(|s| when(&s)), when(&path)) {
                (Some(s), Some(d)) => s > d,
                _ => false,
            };
            if is_root && o.again {
                // (said nothing: it was asked for)
            } else if newer_source {
                eprintln!(
                    "agda2antt: {m}: its dump in the work directory is older than its source: dumped again"
                );
            } else if parsed.is_err() || declared != Some(entry_lines) {
                eprintln!(
                    "agda2antt: {m}: its dump in the work directory is not whole ({entry_lines} records{}; the macro's count says {declared:?}): dumped again",
                    if parsed.is_err() {
                        ", one of which cannot be read"
                    } else {
                        ""
                    }
                );
            } else if let Ok(lib) = &parsed
                && lib.entries.values().any(|e| {
                    matches!(e.defn, syntax::Defn::Function(_))
                        && e.principal == syntax::Principal::NotSaid
                })
            {
                eprintln!(
                    "agda2antt: {m}: its dump in the work directory was made by an older agda2antt (its functions lack '(principal …)'): dumped again"
                );
            } else if let Ok(lib) = &parsed {
                st.have = lib.order.iter().map(key).collect();
                st.path = Some(path.clone());
                found_here = Some(lib.order.len());
                text = Some(found.clone());
            }
            // (a dump that does not say what it was made from: the exported names that its
            // records lie under are found when the file's exported names are known, below; its
            // records' names are kept for that even where the dump itself is not used)
            if st.seeded.is_none()
                && let Ok(lib) = &parsed
            {
                st.old_names = lib.order.iter().map(|q| q.text.to_string()).collect();
            }
        }
        // what is asked of it and not there
        let lacking: Vec<syntax::QName> = st
            .asked
            .iter()
            .filter(|q| !st.have.contains(&key(q)) && !st.given_up.contains(&key(q)))
            .cloned()
            .collect();
        // (a root, or any file with --whole-files, wants a dump made from all the exported names:
        // a dump that says it was made from some of them will not do; one that does not say is
        // taken on trust)
        let seeded_root = is_root && !o.seeds.is_empty();
        let wants_whole = st.whole && !seeded_root;
        let not_whole = wants_whole && st.seeded.is_some() && !st.seeded_whole;
        // (a root with --seed whose dump in the work directory was made from other names)
        let other_seeds = seeded_root
            && st.path.is_some()
            && !st.seeded_whole
            && !o
                .seeds
                .iter()
                .all(|s| st.seeded.as_ref().is_some_and(|had| had.contains(s)));
        let must_run = st.path.is_none() || !lacking.is_empty() || not_whole || other_seeds;
        if let Some(n) = found_here {
            if other_seeds {
                eprintln!(
                    "agda2antt: {m}: its dump in the work directory ({n} definitions) was made from other names than --seed gives now: dumped again, from those and these"
                );
            } else if not_whole && lacking.is_empty() {
                eprintln!(
                    "agda2antt: {m}: its dump in the work directory ({n} definitions) was made from some of its exported names and all are wanted here: dumped again"
                );
            } else if lacking.is_empty() {
                eprintln!(
                    "agda2antt: {m}: its dump is already in the work directory ({n} definitions): read, not dumped again"
                );
            } else {
                eprintln!(
                    "agda2antt: {m}: its dump in the work directory ({n} definitions) lacks {} name(s) asked of it ({})",
                    lacking.len(),
                    preview_line(
                        &lacking
                            .iter()
                            .map(|q| &*q.text)
                            .collect::<Vec<_>>()
                            .join(" "),
                        300
                    )
                );
            }
        }
        let again = st.made;
        if must_run {
            'run: {
                // (a dump that stands and was made from all the exported names cannot be
                // bettered: the names it lacks are given up without a run of Agda)
                if st.path.is_some() && st.seeded_whole && !other_seeds && !not_whole {
                    for q in &lacking {
                        eprintln!(
                            "agda2antt: {m}: {} is asked of it and its dump, made from all its exported names, does not hold it; it is named again in the closing line, and emit writes a hole where it is used",
                            q.text
                        );
                        st.given_up.insert(key(q));
                    }
                    break 'run;
                }
                let t0 = std::time::Instant::now();
                let exported = match &st.exported {
                    Some(e) => e.clone(),
                    None => match ag.module_contents(&m) {
                        Ok(e) => {
                            eprintln!(
                                "agda2antt: {m}: {} exported names ({:.1}s)",
                                e.len(),
                                t0.elapsed().as_secs_f64()
                            );
                            st.exported = Some(e.clone());
                            e
                        }
                        Err(e) if o.closure => {
                            eprintln!("agda2antt: {m}: NOT dumped: {e}");
                            failed.push((m.clone(), e.to_string()));
                            // (what its older dump, if one was read, mentions is still followed)
                            break 'run;
                        }
                        Err(e) => return Err(e),
                    },
                };
                // The seeds. What its dump was made from before (this run's last dump of it, or what
                // a dump read from the work directory says; for one that does not say, the exported
                // names that its records lie under), so that the new dump holds what the old one
                // held: other dumps, of this run or of another root's run in the same work
                // directory, may need it. Then: all the exported names for a file that wants them;
                // --seed's for a root; and what is asked of it.
                let mut seeds: std::collections::BTreeSet<String> =
                    st.seeded.clone().unwrap_or_default();
                if st.seeded_whole {
                    seeds.extend(exported.iter().cloned());
                }
                if st.seeded.is_none() {
                    seeds.extend(
                        st.old_names
                            .iter()
                            .filter_map(|text| seed_for(&m, text, &exported)),
                    );
                }
                if seeded_root {
                    let absent: Vec<&String> =
                        o.seeds.iter().filter(|s| !exported.contains(s)).collect();
                    if !absent.is_empty() {
                        return Err(format!(
                            "{m} exports no {} (its exported names: {})",
                            absent
                                .iter()
                                .map(|s| s.as_str())
                                .collect::<Vec<_>>()
                                .join(", "),
                            preview_line(&exported.join(" "), 600)
                        )
                        .into());
                    }
                    seeds.extend(o.seeds.iter().cloned());
                } else if st.whole {
                    seeds.extend(exported.iter().cloned());
                }
                // what is asked of it: the exported names that fit; a name that none fits makes all
                // the exported names the seeds, unless the walk from all of them has failed
                // before in this run ('narrow' is what is fallen back to then)
                let mut narrow = seeds.clone();
                if !wants_whole {
                    let mut unfit: Vec<&syntax::QName> = Vec::new();
                    for q in &st.asked {
                        match seed_for(&m, &q.text, &exported) {
                            Some(s) => {
                                seeds.insert(s);
                            }
                            None => unfit.push(q),
                        }
                    }
                    narrow = seeds.clone();
                    if let Some(q) = unfit.first()
                        && !st.whole_failed
                        && !st.given_up.contains(&key(q))
                    {
                        eprintln!(
                            "agda2antt: {m}: {} is asked of it and no exported name of it leads there by its spelling: it is dumped from all its {} exported names (this can bring more than the closure needs)",
                            q.text,
                            exported.len()
                        );
                        st.widen = true;
                    }
                    // (or an earlier dump of it did not bring what a fitting name should have)
                    if st.widen && !st.whole_failed {
                        seeds.extend(exported.iter().cloned());
                    }
                }
                // The same seeds as its dump was made from bring the same dump: what it lacks it will
                // lack again. Then all the exported names are tried (the exported name that fits a
                // name's spelling need not lead to it); where the dump was made from all of them
                // already, the names are given up. Either way what the dump mentions is read below.
                let made_from: std::collections::BTreeSet<String> = if st.seeded_whole {
                    exported.iter().cloned().collect()
                } else {
                    st.seeded.clone().unwrap_or_default()
                };
                let mut run = true;
                let every: std::collections::BTreeSet<String> = exported.iter().cloned().collect();
                if st.path.is_some()
                    && st.seeded.is_some()
                    && made_from == seeds
                    && !not_whole
                    && !other_seeds
                {
                    if !seeded_root && made_from != every && !st.whole_failed {
                        eprintln!(
                            "agda2antt: {m}: {} name(s) asked of it are not in its dump, which was made from the exported names that fit them ({}): it is dumped once more, from all its exported names",
                            lacking.len(),
                            preview_line(
                                &lacking
                                    .iter()
                                    .map(|q| &*q.text)
                                    .collect::<Vec<_>>()
                                    .join(" "),
                                300
                            )
                        );
                        st.widen = true;
                        seeds.extend(exported.iter().cloned());
                    } else {
                        for q in &lacking {
                            eprintln!(
                                "agda2antt: {m}: {} is asked of it and its dump, made from the same exported names as would be taken now, does not hold it; it is named again in the closing line, and emit writes a hole where it is used",
                                q.text
                            );
                            st.given_up.insert(key(q));
                        }
                        run = false;
                    }
                }
                if run {
                    let list: Vec<String> = exported
                        .iter()
                        .filter(|n| seeds.contains(*n))
                        .cloned()
                        .collect();
                    let t1 = std::time::Instant::now();
                    let mut list = list;
                    let dumped = match ag.dump(&m, &list) {
                        Ok(t) => t,
                        // A walk that was WIDENED to all the exported names (for a name that no
                        // exported name fits, or that a fitting one did not bring) and fails,
                        // for memory say, is not the file's failure: the walk from the names
                        // that fit is what the closure needs; what it does not bring is given up.
                        Err(e) if o.closure && seeds != narrow && !wants_whole => {
                            eprintln!(
                                "agda2antt: {m}: the walk from all its exported names failed ({}); the walk from the {} that fit what is asked of it is what its dump holds, or is made now, and what that does not bring is given up",
                                preview_line(e.to_string().lines().next().unwrap_or(""), 200),
                                narrow.len()
                            );
                            st.whole_failed = true;
                            st.widen = false;
                            seeds = narrow.clone();
                            if st.path.is_some() && made_from == seeds {
                                // (its dump as it stands is that walk's)
                                for q in &lacking {
                                    eprintln!(
                                        "agda2antt: {m}: {} is asked of it and its dump does not hold it (the exported names that fit did not bring it, and the walk from all of them failed); it is named again in the closing line, and emit writes a hole where it is used",
                                        q.text
                                    );
                                    st.given_up.insert(key(q));
                                }
                                break 'run;
                            }
                            list = exported
                                .iter()
                                .filter(|n| seeds.contains(*n))
                                .cloned()
                                .collect();
                            match ag.dump(&m, &list) {
                                Ok(t) => t,
                                Err(e) => {
                                    eprintln!("agda2antt: {m}: NOT dumped: {e}");
                                    failed.push((m.clone(), e.to_string()));
                                    break 'run;
                                }
                            }
                        }
                        Err(e) if o.closure => {
                            eprintln!("agda2antt: {m}: NOT dumped: {e}");
                            failed.push((m.clone(), e.to_string()));
                            // (what its older dump, if one was read, mentions is still followed)
                            break 'run;
                        }
                        Err(e) => return Err(e),
                    };
                    agda_runs += 1;
                    let n = dumped.lines().filter(|l| l.starts_with("(entry ")).count();
                    // the dump says what it was made from (a line that no reader of records looks at), so
                    // that a later run that finds it knows; written beside and renamed, so that a dump
                    // in the work directory is never half a dump
                    let all = list.len() == exported.len();
                    let dumped = format!(
                        "{}\n{dumped}",
                        if all {
                            "(seeds-all)".to_string()
                        } else {
                            format!("(seeds {})", list.join(" "))
                        }
                    );
                    let beside = dumps.join(format!("{m}.dump.writing"));
                    std::fs::write(&beside, &dumped)?;
                    std::fs::rename(&beside, &path)?;
                    eprintln!(
                        "agda2antt: {m}: {n} definitions of its own dumped{} to {} from {} ({:.1}s); the rest of its closure is left to other dumps",
                        if again {
                            format!(" again ({} more name(s) asked of it)", lacking.len())
                        } else {
                            String::new()
                        },
                        path.display(),
                        if list.len() == exported.len() {
                            format!("all its {} exported names", exported.len())
                        } else {
                            format!("{} of its {} exported names", list.len(), exported.len())
                        },
                        t1.elapsed().as_secs_f64()
                    );
                    let lib = emit::Library::parse(&dumped)?;
                    st.have = lib.order.iter().map(key).collect();
                    st.seeded = Some(seeds);
                    st.seeded_whole = all;
                    st.made = true;
                    st.path = Some(path.clone());
                    let still: Vec<&syntax::QName> = lacking
                        .iter()
                        .filter(|q| !st.have.contains(&key(q)))
                        .collect();
                    if !still.is_empty() && !all && !seeded_root && !st.whole_failed {
                        // an exported name that fits a name's spelling need not lead to it: all the
                        // exported names are tried before the name is given up
                        eprintln!(
                            "agda2antt: {m}: {} name(s) asked of it are not in its dump ({}): it is dumped once more, from all its exported names",
                            still.len(),
                            preview_line(
                                &still.iter().map(|q| &*q.text).collect::<Vec<_>>().join(" "),
                                300
                            )
                        );
                        st.widen = true;
                        if !todo.contains(&m) {
                            todo.push_back(m.clone());
                        }
                    } else {
                        for q in still {
                            eprintln!(
                                "agda2antt: {m}: {} was asked of it and its dump does not hold it (a seed that Agda would not take, a name that no exported name leads to where the walk from all of them failed or was the one made, or a root limited by --seed); it is named again in the closing line, and emit writes a hole where it is used",
                                q.text
                            );
                            st.given_up.insert(key(q));
                        }
                    }
                    text = Some(dumped);
                }
            }
        }
        let Some(text) = text else {
            continue;
        };
        // the names that this file's dump leaves to other dumps: what its definitions mention
        // and have no record here, and what the root re-exports
        let lib = emit::Library::parse(&text)?;
        let mut elsewhere = emit::Library::elsewhere(&text)?;
        let reexported = elsewhere.len();
        for q in &lib.order {
            emit::entry_mentions(&lib.entries[q], &mut elsewhere);
        }
        if reexported > 0 {
            eprintln!(
                "agda2antt: {m}: {reexported} of its exported names belong to other files (it re-exports them): they are left to those files' dumps"
            );
        }
        let mut seen: std::collections::HashSet<QNameKey> = std::collections::HashSet::new();
        let mut more: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        for q in elsewhere.iter().filter(|q| !lib.entries.contains_key(*q)) {
            if !seen.insert(key(q)) {
                continue;
            }
            let guesses = finder.guessed().len();
            let f = finder.module_of(q);
            if finder.guessed().len() > guesses {
                guessed_files.insert(f.clone());
            }
            if guessed_files.contains(&f) {
                homeless.push(q.text.to_string());
                continue;
            }
            // (asked even where its dump holds the name already: a later dump of that file is
            // seeded from all that is asked of it, and must not lose what this one needs)
            let other = files.entry(f.clone()).or_default();
            if other.asked.iter().any(|a| a == q) {
                continue;
            }
            other.asked.push(q.clone());
            if !other.have.contains(&key(q)) {
                more.insert(f);
            }
        }
        if more.is_empty() {
            continue;
        }
        if o.closure {
            let fresh: Vec<&String> = more
                .iter()
                .filter(|f| files[*f].path.is_none() && !todo.contains(*f))
                .collect();
            if !fresh.is_empty() {
                eprintln!(
                    "agda2antt: {m}: it leads to {} more file(s): {}",
                    fresh.len(),
                    fresh
                        .iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(" ")
                );
            }
            for f in more {
                if !todo.contains(&f) {
                    todo.push_back(f);
                }
            }
        } else {
            let absent: Vec<&String> = more
                .iter()
                .filter(|f| !modules.contains(*f) && !dumps.join(format!("{f}.dump")).is_file())
                .collect();
            if !absent.is_empty() {
                eprintln!(
                    "agda2antt: {m}: what it leaves to other dumps is in {} file(s) that are neither among the roots given nor dumped in the work directory (a dump that IS there may have been made by need and lack what is asked here: only the --closure command looks): {}",
                    absent.len(),
                    absent
                        .iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(" ")
                );
            }
        }
    }
    // the closing line: over every dump of the closure, this run's and those it read
    // (checked against the dump files themselves, not against what the loop remembers of them)
    let out: Vec<PathBuf> = files.values().filter_map(|f| f.path.clone()).collect();
    let mut held: std::collections::HashSet<QNameKey> = std::collections::HashSet::new();
    let mut wanted: Vec<syntax::QName> = Vec::new();
    for p in &out {
        let text = std::fs::read_to_string(p)?;
        let lib = emit::Library::parse(&text)?;
        wanted.extend(emit::Library::elsewhere(&text)?);
        for q in &lib.order {
            emit::entry_mentions(&lib.entries[q], &mut wanted);
            held.insert(key(q));
        }
    }
    let records = held.len();
    let mut missing: Vec<String> = wanted
        .iter()
        .filter(|q| !held.contains(&key(q)))
        .map(|q| q.text.to_string())
        .collect();
    missing.sort();
    missing.dedup();
    let made = files.values().filter(|f| f.made).count();
    let read = files
        .values()
        .filter(|f| f.path.is_some() && !f.made)
        .count();
    eprintln!(
        "agda2antt: {} file(s) in all: {made} dumped by this run in {agda_runs} run(s) of the walk{}{}; {records} definitions; {} name(s) that they mention are in none of these dumps{}",
        out.len(),
        if agda_runs > made {
            format!(" ({} of them again, as more was asked)", agda_runs - made)
        } else {
            String::new()
        },
        if o.closure {
            format!(", {read} read from the work directory as they were")
        } else {
            String::new()
        },
        missing.len(),
        if missing.is_empty() {
            String::new()
        } else {
            format!(
                " (emit writes a hole where one is used): {}",
                preview_line(&missing.join(" "), 2000)
            )
        }
    );
    homeless.sort();
    homeless.dedup();
    for g in &homeless {
        eprintln!(
            "agda2antt: no source file was found for {g}: it is in no dump; pass the library that declares it with --library"
        );
    }
    if !failed.is_empty() {
        return Err(format!(
            "{} file(s) could not be dumped (the others are in {}; once what failed is mended, a larger heap say, the same command again dumps only those files and what they lead to): {}",
            failed.len(),
            dumps.display(),
            failed
                .iter()
                .map(|(m, e)| format!("{m} ({})", preview_line(e.lines().next().unwrap_or(""), 200)))
                .collect::<Vec<_>>()
                .join("; ")
        )
        .into());
    }
    Ok(out)
}

fn prim_root(agda: &Path) -> Option<PathBuf> {
    let out = std::process::Command::new(agda)
        .arg("--print-agda-data-dir")
        .output()
        .ok()?;
    let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if s.is_empty() {
        None
    } else {
        Some(PathBuf::from(s).join("lib").join("prim"))
    }
}

/// What tells one Agda name from another: its text, its index in its file, its file's hash.
type QNameKey = (String, u64, u64);

/// A line for a log: at most 'n' characters of it, with a mark where it was cut.
pub fn preview_line(s: &str, n: usize) -> String {
    if s.chars().count() <= n {
        s.to_string()
    } else {
        format!("{}…", s.chars().take(n).collect::<String>())
    }
}

/// How many lines of an emitted module hold '{-' outside a line comment (see its use in 'emit').
fn block_comment_openers(text: &str) -> usize {
    text.lines()
        .filter(|l| !l.trim_start().starts_with("--") && l.contains("{-"))
        .count()
}

/// The name table beside emit-summary.txt. emit-names.tsv: one line for each Agda name the
/// emitter gave an antt name, tab-separated, no header: the Agda qualified name, the antt module,
/// the antt identifier, the kind, what became of its declaration, the rewritings the declaration
/// went through (tags joined by commas, or '-'), and for a field how antt projects it ('.fun',
/// else '-'): README.md, "emit-names.tsv", says what each kind, state and tag means.
/// emit-units.tsv: for the same names in the same order, the antt module and the spelling of
/// the declaration that holds the name, which is what 'prune' keeps or drops. A name with a
/// tab, a space or a line break in it would break a reader of the table, so it is an error.
fn write_name_table(work: &Path, rows: &[emit::NameRow]) -> R<()> {
    let mut sorted: Vec<&emit::NameRow> = rows.iter().collect();
    sorted.sort_by(|a, b| {
        (&a.module, &a.agda, &a.identifier, &a.unit).cmp(&(
            &b.module,
            &b.agda,
            &b.identifier,
            &b.unit,
        ))
    });
    let mut names = String::new();
    let mut units = String::new();
    for r in sorted {
        let projection = r.projection.as_deref().unwrap_or("-");
        for field in [&r.agda, &r.module, &r.identifier, &r.unit, projection] {
            if field.contains(['\t', ' ', '\n']) {
                return Err(format!(
                    "emit-names.tsv and emit-units.tsv were not written (the modules were): the name '{field}' has a space, a tab or a line break in it, which the table cannot hold"
                )
                .into());
            }
        }
        let paths = if r.paths.is_empty() {
            "-".to_string()
        } else {
            r.paths.join(",")
        };
        names.push_str(&format!(
            "{}\t{}\t{}\t{}\t{}\t{paths}\t{projection}\n",
            r.agda, r.module, r.identifier, r.kind, r.state
        ));
        units.push_str(&format!("{}\t{}\t{}\n", r.agda, r.declared_in, r.unit));
    }
    std::fs::write(work.join("emit-names.tsv"), names)?;
    std::fs::write(work.join("emit-units.tsv"), units)?;
    Ok(())
}

/// After 'prune': the rows of WORK/emit-names.tsv (if the emission that made the tree wrote one
/// there) whose declaration is no longer in the tree get 'pruned' for their state. A row's
/// declaration is the block that WORK/emit-units.tsv names for it, found by its '-- @generated'
/// line in the module's file under ROOT/src. Returns how many rows it turned, None where there
/// is no table.
fn mark_pruned(work: &Path, root: &Path) -> R<Option<usize>> {
    let (names_file, units_file) = (work.join("emit-names.tsv"), work.join("emit-units.tsv"));
    let (names, units) = match (
        std::fs::read_to_string(&names_file),
        std::fs::read_to_string(&units_file),
    ) {
        (Ok(names), Ok(units)) => (names, units),
        (Err(_), Err(_)) => return Ok(None),
        _ => {
            return Err(format!(
                "of {} and {} only one is there: run emit again with this work directory, then prune",
                names_file.display(),
                units_file.display()
            )
            .into());
        }
    };
    if names.lines().count() != units.lines().count() {
        return Err(format!(
            "{} and {} have different numbers of lines: run emit again with this work directory, then prune",
            names_file.display(),
            units_file.display()
        )
        .into());
    }
    let mut kept: std::collections::HashMap<String, BTreeSet<String>> = Default::default();
    let mut out = String::new();
    let mut turned = 0;
    for (row, unit) in names.lines().zip(units.lines()) {
        let mut cols: Vec<&str> = row.split('\t').collect();
        let unit: Vec<&str> = unit.split('\t').collect();
        if cols.len() != 7 || unit.len() != 3 || cols[0] != unit[0] {
            return Err(format!(
                "{} and {} do not go together line by line: run emit again with this work directory, then prune",
                names_file.display(),
                units_file.display()
            )
            .into());
        }
        let module = unit[1];
        let blocks = kept.entry(module.to_string()).or_insert_with(|| {
            let file = names::Names::module_path(&root.join("src"), module);
            std::fs::read_to_string(file)
                .map(|text| {
                    text.lines()
                        .filter_map(|l| l.strip_prefix(emit::MARKER))
                        .map(str::to_string)
                        .collect()
                })
                .unwrap_or_default()
        });
        if !matches!(cols[4], "skipped" | "inline" | "pruned") && !blocks.contains(unit[2]) {
            cols[4] = "pruned";
            turned += 1;
        }
        out.push_str(&cols.join("\t"));
        out.push('\n');
    }
    std::fs::write(&names_file, out)?;
    Ok(Some(turned))
}

/// What emit-summary.txt says of a name whose module had to be guessed from its spelling.
const GUESSED: &str = "its module was guessed from its name";

/// The antt library that 'emit' and 'port' write modules into. They ask for it before they do anything else: a
/// project file that is missing or names no such library is then told at once, and not after Agda has
/// dumped a large library.
fn written_into(o: &Opts) -> R<antt_library::AnttLibrary> {
    let out = o
        .out
        .as_deref()
        .expect("parse_args requires --out for emit and port");
    antt_library::AnttLibrary::at(out)
}

fn emit(
    o: &Opts,
    into: &antt_library::AnttLibrary,
    libraries: &[agda::AgdaLib],
    dumps: &[PathBuf],
) -> R<bool> {
    let out = o
        .out
        .as_deref()
        .expect("parse_args requires --out for emit and port");
    let started = std::time::Instant::now();
    let mut lap = started;
    // (step, seconds) for each step before emission, printed as one line on stderr at the end
    let mut took: Vec<(&str, f64)> = Vec::new();
    let mut mark = |what: &'static str, took: &mut Vec<(&str, f64)>| {
        let now = std::time::Instant::now();
        took.push((what, now.duration_since(lap).as_secs_f64()));
        lap = now;
    };
    let mut lib: Option<emit::Library> = None;
    for d in dumps {
        let text = std::fs::read_to_string(d)?;
        let l = emit::Library::parse(&text)?;
        match &mut lib {
            None => lib = Some(l),
            Some(acc) => acc.merge(l),
        }
    }
    let Some(mut lib) = lib else {
        return Err("no dumps given".into());
    };
    mark("reading the dumps", &mut took);
    // the arguments Agda dropped from calls are written back while a copy's type still says what
    // the copy was applied to (params.rs)
    let before = params::recover(&mut lib);
    mark("arguments left out of calls (params.rs)", &mut took);
    // before names and roots are computed: what a module application copies becomes the
    // original, and the copies get no names
    let mut passes = copies::resolve(&mut lib)?.lines();
    mark("module-application copies (copies.rs)", &mut took);
    // before the calls' left-out arguments are read off types again: a copied projection's clause
    // gets the parameters Agda left out of it, and its record argument becomes a plain variable
    // (dropped.rs)
    let dropped = dropped::apply(&mut lib, o.explicit);
    passes.extend(dropped.lines());
    mark("copied fields' clauses (dropped.rs)", &mut took);
    // and again: a value declared through another application of the module had another copy of
    // the record in its type, and only now do that type and the function's type name the same
    // record
    let after = params::recover(&mut lib);
    mark("arguments left out of calls again (params.rs)", &mut took);
    if before.written + after.written + after.left > 0 {
        passes.insert(
            0,
            format!(
                "Agda leaves the leading arguments out of calls of functions it treats like projections: {} such calls got them back from the type of the next argument, {} keep '_' there (antt fills those in, or reports \"was not determined\" at the call)",
                before.written + after.written,
                after.left
            ),
        );
    }
    // after the copies pass, so that every call of a with-function is a call of the original
    // (withs.rs)
    let reordered = withs::reorder(&mut lib);
    passes.extend(reordered.lines());
    mark("with-functions' argument order (withs.rs)", &mut took);
    // a with-function that keeps a recursive field as its own argument: its calls of the parent
    // on that copy are made in the clause (lift.rs)
    let lifted = lift::apply(&mut lib, &reordered.partly);
    passes.extend(lifted.lines());
    mark(
        "with-functions' calls on recursive fields (lift.rs)",
        &mut took,
    );
    // every other call of a parent from its where- and with-functions (passed.rs)
    // (a group with a hand-written override is left alone: the override was written against the
    // signatures as they are. The names are not assigned yet, so the file is looked for by the
    // Agda name's last part, under the part before the first anonymous module)
    let port = out.parent().unwrap_or(Path::new("."));
    let spellings = match port.join("SPELLINGS.tsv") {
        table if table.is_file() => names::Spellings::read(&std::fs::read_to_string(table)?)?,
        _ => names::Spellings::default(),
    };
    let overrides = port.join("overrides");
    let overridden = |q: &syntax::QName| {
        let (path, last) = q.text.rsplit_once('.').unwrap_or(("", &q.text));
        let module = spellings.module(path.split("._").next().unwrap_or(path));
        let file = format!("{}.antt", spellings.name_in(&module, last.into()));
        overrides.join(module).join(file).is_file()
    };
    let passed = passed::apply(&mut lib, &overridden);
    passes.extend(passed.lines());
    mark("helpers' calls of their parents (passed.rs)", &mut took);
    // withs::reorder reads a with-function's arguments as Agda made them, so this runs after it
    // (uncurry.rs)
    let uncurried = uncurry::apply(&mut lib);
    passes.extend(uncurried.lines());
    mark("record arguments taken apart (uncurry.rs)", &mut took);
    // last, because the passes above change types and this one compares signatures: a copy that
    // is its original applied to only some arguments binds the rest where the two differ, and a
    // definition given as a λ with hidden arguments binds those on the left (eta.rs)
    let refused = dropped.refused.iter().map(|(f, _)| f.clone()).collect();
    let expanded = eta::apply(&mut lib, o.explicit, &refused);
    passes.extend(expanded.lines());
    mark("arguments bound on the left (eta.rs)", &mut took);
    for line in &passes {
        eprintln!("agda2antt: {line}");
    }
    eprintln!(
        "agda2antt: before emission, {:.1} s for {} definitions: {}",
        started.elapsed().as_secs_f64(),
        lib.order.len(),
        took.iter()
            .map(|(what, s)| format!("{what} {s:.1} s"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let mut roots: Vec<PathBuf> = libraries
        .iter()
        .flat_map(|lib| lib.include.iter().cloned())
        .collect();
    if let Some(p) = prim_root(&o.agda) {
        roots.push(p);
    }
    let mut names = names::Names::new(roots);
    names.spellings = spellings;
    names.library = into.name().to_string();
    let entries: Vec<syntax::Entry> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
    names.assign(&entries);
    let plan = {
        let mut em = emit::Emitter::new(&lib, &names, o.explicit);
        em.overrides = Some(overrides.clone());
        emit::modules::plan(&em, into)
    };
    for layout in plan.layouts {
        names.place(layout);
    }
    for line in plan.lines {
        eprintln!("agda2antt: {line}");
        passes.push(line);
    }
    let mut em = emit::Emitter::new(&lib, &names, o.explicit);
    for (is, belongs) in &plan.misplaced {
        eprintln!("agda2antt: STALE OVERRIDE {is} is not applied: its place is {belongs}");
    }
    em.stale_overrides.set(plan.misplaced.len());
    em.dropped = plan.dropped;
    em.qualified_labels = o.qualified_labels;
    em.declined = passed.declined.iter().cloned().collect();
    // a label that two fields share is reported here and, through 'passes', in emit-summary.txt
    for line in em.labels_written_alike() {
        eprintln!("agda2antt: {line}");
        passes.push(line);
    }
    em.overrides = Some(overrides);
    em.support_module = o.support.clone();
    em.with_reordered = reordered.moved.iter().cloned().collect();
    em.calls_passed_in = passed.passed.iter().map(|(g, _)| g.clone()).collect();
    em.clause_refused = dropped.refused.iter().cloned().collect();
    em.uncurried = uncurried.split.iter().map(|(g, _)| g.clone()).collect();
    let made_from: Vec<&str> = libraries.iter().map(|lib| lib.name.as_str()).collect();
    em.provenance = format!("({}, Agda 2.8.0). {}", made_from.join(", "), o.header_note);
    // every module that has at least one name, unless --only restricts
    let mut modules: BTreeSet<String> = BTreeSet::new();
    for q in &lib.order {
        if let Some(n) = names.get(q)
            && (o.only.is_empty() || o.only.contains(&n.file))
        {
            modules.extend([n.file.clone(), n.module.clone()]);
        }
    }
    let mut all_clean = true;
    let mut name_rows: Vec<emit::NameRow> = Vec::new();
    let mut summary: String = passes.iter().map(|l| format!("{l}\n")).collect();
    let namesakes = emit::namesakes(lib.order.iter());
    if !namesakes.is_empty() {
        let files: BTreeSet<&str> = namesakes.iter().map(|(_, file)| *file).collect();
        let shown = namesakes.len().min(12);
        let line = format!(
            "{} definition(s) have the same qualified name as a definition of {} but were declared in a different file. The converter treats them as ordinary definitions, not as those built-ins, so terms that use them may become holes. If this is unexpected, rename the module that declares them. If every built-in file is listed, the dumps were not made by the Agda these hashes were taken from (2.8.0): make them with it. {}: {}",
            namesakes.len(),
            files.into_iter().collect::<Vec<_>>().join(", "),
            if shown < namesakes.len() {
                format!("The first {shown} of {}", namesakes.len())
            } else {
                "They are".to_string()
            },
            namesakes
                .iter()
                .take(shown)
                .map(|(q, _)| &*q.text)
                .collect::<Vec<_>>()
                .join(", ")
        );
        eprintln!("agda2antt: {line}");
        summary.push_str(&line);
        summary.push('\n');
    }
    for q in names.guessed() {
        summary.push_str(&format!(
            "no source file under the libraries' directories for any module that {q} could belong to: {GUESSED} (pass the library that declares it with --library)\n"
        ));
    }
    for m in modules {
        if m == o.support {
            continue;
        }
        let mut mo = emit::emit_module(&em, into, &m);
        if mo.decls == 0 && !mo.passes_on {
            continue;
        }
        name_rows.append(&mut mo.names);
        let path = names::Names::module_path(out, &m);
        if let Some(dir) = path.parent() {
            std::fs::create_dir_all(dir)?;
        }
        std::fs::write(&path, &mo.text)?;
        // The emitter writes line comments only. antt reads the text from a '{-' to a later
        // '-}' as one comment, whatever stands between, so a '{-' that some printer lets
        // through (a name that begins with a hyphen directly after a brace) can make
        // declarations vanish without a word: the run says so and does not count as clean.
        let openers = block_comment_openers(&mo.text);
        if openers > 0 {
            let line = format!(
                "{}: {openers} line(s) of the emitted text hold '{{-', which antt reads as the start of a block comment. The converter writes none, so unless a hand-written override of this module holds one, a printer has set a name that begins with a hyphen directly after a brace: what antt reads of this module may then lack whole declarations, and it is a defect of agda2antt to report",
                mo.module
            );
            eprintln!("agda2antt: {line}");
            summary.push_str(&line);
            summary.push('\n');
            all_clean = false;
        }
        let line = format!(
            "{}: {} declarations, {} with holes, {} skipped -> {}",
            mo.module,
            mo.decls,
            mo.with_holes,
            mo.skipped,
            path.display()
        );
        eprintln!("agda2antt: {line}");
        summary.push_str(&line);
        summary.push('\n');
        for (d, hs) in &mo.hole_notes {
            for h in hs {
                summary.push_str(&format!("  hole in {d}: {h}\n"));
            }
        }
        all_clean &= mo.with_holes == 0 && mo.skipped == 0;
    }
    // which file is a module antt reads off 'mod' lines: written from the files that now stand
    // under the output directory, the hand-written ones too
    if out.is_dir() {
        tree::lay(out)?;
    }
    std::fs::create_dir_all(&o.work)?;
    std::fs::write(o.work.join("emit-summary.txt"), summary)?;
    write_name_table(&o.work, &name_rows)?;
    let stale = em.stale_overrides.get();
    if stale > 0 {
        return Err(format!("{stale} override(s) not applied because they are stale (see above); update, move or delete them").into());
    }
    Ok(all_clean)
}

/// 'sample': the values Agda computes for a list of closed terms, written as VALUES.json; with
/// --first-order the list is made first, from the types in the dumps, and written beside it as
/// TERMS.json (src/sample.rs; README.md, "The name table and the value sampler"). Agda runs on
/// copies of the libraries under the work directory.
fn sample(o: &Opts, libraries: &[agda::AgdaLib]) -> R<bool> {
    let out = o
        .out
        .as_deref()
        .expect("parse_args requires --out for sample");
    fs_create(&o.work)?;
    let (asks, list_bytes) = if o.first_order {
        let mut lib: Option<emit::Library> = None;
        for d in &o.rest {
            let l = emit::Library::parse(&std::fs::read_to_string(d)?)?;
            match &mut lib {
                None => lib = Some(l),
                Some(acc) => acc.merge(l),
            }
        }
        let lib = lib.expect("parse_args requires a dump with --first-order");
        let mut roots: Vec<PathBuf> = libraries
            .iter()
            .flat_map(|lib| lib.include.iter().cloned())
            .collect();
        if let Some(p) = prim_root(&o.agda) {
            roots.push(p);
        }
        let mut names = names::Names::new(roots);
        let entries: Vec<syntax::Entry> =
            lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        names.assign(&entries);
        let table =
            (o.names_table.as_ref()).expect("parse_args requires --names with --first-order");
        let table =
            std::fs::read_to_string(table).map_err(|e| format!("{}: {e}", table.display()))?;
        let terms = sample::first_order_terms(&lib, &names, &sample::name_table(&table));
        let list = out.with_file_name("TERMS.json");
        if let Some(dir) = list.parent() {
            fs_create(dir)?;
        }
        let mut sorted = serde_json::json!(terms);
        sorted.sort_all_objects();
        std::fs::write(&list, serde_json::to_string_pretty(&sorted)? + "\n")?;
        eprintln!(
            "agda2antt: sample: {} applications of first-order functions written to {}",
            terms.len(),
            list.display()
        );
        sample::read_terms(&list)?
    } else {
        sample::read_terms(o.terms.as_deref().expect("parse_args requires --terms"))?
    };
    let copied = sample::copied_libraries(libraries, &o.work)?;
    let agda = agda::Agda {
        agda: o.agda.clone(),
        libraries: copied,
        flags: o.agda_flags.clone(),
        work: o.work.clone(),
        own: false,
    };
    let (ok, errors, skipped) = sample::write_values(
