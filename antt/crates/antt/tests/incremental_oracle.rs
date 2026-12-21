// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The incremental-checking oracle (cached versus fresh): whatever `antt check` reuses from its
//! cache after an EDIT — today a whole module's checked artifact (docs/packaging.md §4.3a), later
//! finer-grained records (docs/parallelism.md, "Incrementality") — must give exactly what
//! checking everything from source gives. The test copies a library tree (antt's own lib/ and
//! the `incr` library fixture, always; the three ports and lib/native on demand) to a scratch directory, checks
//! it once into a private cache, then, for N random edits of each classified
//! kind (the `Kind` enum says what each does), each to one file, runs
//!
//!   (i)  FRESH: the whole tree into an empty cache (every module elaborated), and, as single
//!        files with their imports into an empty cache, the edited file, one module importing it
//!        and one importing it indirectly (own-library files only);
//!   (ii) WARM: the same runs over copies of the cache as it stood before the edit (for a chain
//!        of edits, the directory run's cache has also seen the earlier edits of the chain);
//!   (iii) UNASKED: the directory run once more, over a copy of that cache, with `CheckOptions::session_wanted` false, the flag
//!        that `antt check DIR` sets. A valid file is then left UNOPENED: it is judged by what its
//!        reads' owners' files show, and none of its items is decoded. (This run goes through `check_library`;
//!        tests/one_session_oracle.rs holds `antt check DIR`'s one session to that.);
//!   (iv) UNDONE: when a scenario's edits have all been made, the text is put back as it was, and the directory is run twice more, as in (iii) and
//!        as in (ii), over the warm run's cache, which has seen the edits. Both runs must agree with the run from before the edits. So a
//!        scenario's edits are also made in reverse, all at once: a name that an edit introduced, for one, is unused again. (Neither rule on
//!        reuse is asked for here. A module that the undoing changes may rightly be loaded: where the edited text gave no file to write, as
//!        for a module that it stopped, the file from before the edit is still there, and is valid again.);
//!   (v)  ABOVE: after a scenario's first edit, the run of (iii) once more, over a copy of the same cache, asked for the edited module and the modules that
//!        stand ABOVE it alone: those that reach it through what they import or name by a path, taken over and over ([`Ws::reach`]); where the edit moves a
//!        `mod` line of the module or its mark, or leaves a text that does not parse, the modules below it in the tree of modules count as edited too. Of every module that it reports it must
//!        say what the fresh run over the whole directory says. And OUTSIDE those modules the edit must have moved nothing: no module's fresh report or
//!        kernel items, and none that has a checked file is made again by the run of (iii). That is what a check rests on that is asked only for what
//!        stands above a change (docs/packaging.md §4.3a, "What stands above a change"). No kind of edit here makes a module come or go
//!        (`a_child_that_comes_beside_another_thing_of_its_spelling_is_seen_over_the_cache` does, over a small tree of its own);
//!   (vi) THE RECORD: after each edit of a scenario, the run of (iii) three times over, over one copy of the cache as a run of that kind left it before the first edit: with its record of what was
//!        judged (`antt_elab`'s `judged`; docs/packaging.md §4.3a, "The record of what was judged"), by which a module that reaches nothing that is other than when it was judged is not
//!        visited. (The caches of the other legs have no record when a run begins, so there every module is visited.) Each of the three must agree with the fresh run as the run of (iii)
//!        must, and must report the modules in the order of either. When the edits are undone, one more over the same cache must agree with the run from before the edits. And so that
//!        this leg cannot pass by visiting everything: with no edit every module must stand, and over all the scenarios of the fixture some must; and in the second and third of the
//!        three, before which nothing was edited, every module must stand from whose checked file it can be taken: all but those with a refusal of their own, or with no file, and what
//!        those reach, which is opened for them; and those over a module that stopped;
//!   (vii) THE RECORD UNDER `--allow-holes`: after each edit of a scenario, a run as in (iii) under the flag, twice over, over one copy of the cache of (vi) as it stood before the first
//!        edit. So the first of them finds the lines of the runs without the flag, by which it goes too, and from then on the cache has a record of each kind. Each is held to a run under the flag
//!        from nothing (or, where the run of (i) admitted everything, to that run), at the API ([`under_the_flag`]): of each module the verdict, the axioms, the counts of holes, and every row that is not simply admitted or under which a hole stands, with its
//!        goals and what it rests on; and the bytes of its checked file. (`antt report DIR` shows no `depends_on_holes`.) When the edits are undone, one more over the same cache must agree with
//!        the run from before the edits. [`Kind::BodyHole`] digs a hole in a body, and the undoing fills it again. And so that this leg cannot pass by visiting everything: with no edit every
//!        module must stand; in the second of the two runs every module must stand from whose checked file it can be taken, as in (vi); and over all the scenarios of the fixture some
//!        module must have stood that states a hole or rests on one;
//!
//! and requires, module by module: the same verdict and the same axioms listed, whatever was loaded or left
//! unopened; the same report (per declaration its kind, span,
//! status, errors word for word, goals, obligations, notes, elaboration and kernel steps), the
//! same kernel items with the same hashes, the same entries left in the elaborator's table (`Table::left_behind`, which go with the items below), and the same
//! artifact bytes. A module the warm run
//! LOADED instead of elaborating has no declaration reports; of it the fresh run must say what
//! its artifact claims — admitted in full, that many declarations. (Or, of a module that was taken from a checked file IN PART: not admitted in full, that many
//! declarations admitted, and of every other declaration the very row that the warm run has from the file.) Every module the
//! edit CHANGED (its fresh report or kernel items differ from before the edit) must be one the
//! warm run re-elaborated: a changed module loaded unchanged is the failure this test exists
//! for. And so that the test cannot pass by reusing nothing: the warm runs must load every
//! module today's rule says is valid (no edit: all of them; after an edit, in the directory
//! run and the single-file runs alike: every module whose fresh artifact is byte for byte the
//! cached one). A module that the unasked run left unopened has no items in the session, so of it the items alone are not
//! compared (and of one that it opened the session holds the definitions that were asked for: those are compared); the report, the notes and the file's bytes are held as a loaded one's, and so are both rules on reuse: a changed module is not
//! taken, and a file that a fresh run would write unchanged is. And so that this leg cannot pass by opening everything: with no edit it must
//! leave every module unopened, over all the scenarios of a tree it must leave some, and it must never start over, which would open all.
//! (In a tree of several libraries a "fresh" run is not wholly this run's kernel's: each
//! library has a session of its own, and a later one loads the earlier ones' modules, on trust, from
//! the files that the run has just written into its empty cache. [`Bench::new`] holds one such run to
//! a run with no cache at all.) Comparing artifacts byte for byte holds
//! the finer validity rule to its promise: a module kept valid by its reads although
//! a module that it looked at changed has its header's lines about other modules rewritten to the current
//! hashes, and one that looked at nothing that changed has the lines that a fresh run writes, or this test fails.
//!
//! Some comparisons are deliberately loosened. In the single-file legs, whose warm cache a
//! DIRECTORY session wrote, an artifact's reads section (with the
//! digest, the body line that counts it, and the `saw` lines, which go by the reads)
//! is set aside (`artifact_sans_reads` says why), and with it the notes line, whose text a session
//! of another shape can word differently; body, interface, export-set hashes and every
//! other line are still compared, and items and reports exactly as always. A loaded module's
//! notes are compared with the fresh run's in every leg by themselves (`compare`).
//! (After an edit that moves the order of two modules or of two declarations nothing is set
//! aside that is not set aside after every edit.)
//! And in the single-file legs after a `use-line-added` or a `held-text-added` edit, a module that the file did not reach before the edit is
//! not counted as changed (`reuse_check`'s `cone_grew` says why).
//!
//! A randomly drawn edit reaches a given read only by chance. So a second test,
//! `incremental_oracle_every_edit_of_the_fixture`, makes EVERY edit of every kind in the `incr` fixture, which is
//! small enough for that, each as a scenario of its own. `incremental_oracle_every_edit_of_the_axioms_fixture` does so in the `axioms`
//! fixture. (No kind of edit turns a definition into an axiom or back: `cli_axioms.rs` has that.) `incremental_oracle_every_edit_of_lib` (ignored) does so in lib/,
//! `incremental_oracle_every_edit_under_grind` (ignored) in a small library whose proofs call `grind`, and `incremental_oracle_every_edit_of_the_features` (ignored) in a library of what
//! the language gained later, with [`Kind::OF_MARKS`] beside the other kinds; `incremental_oracle_chains_of_the_features` (ignored) draws chains of two there.
//! `incremental_oracle_edits_behind_a_broken_proof` breaks every definition of the `incr` fixture in turn, and makes a second edit while it is broken.
//! `incremental_oracle_writes_every_edit_of_a_tree` (ignored) makes no edit: it writes those of a tree outside this
//! repository to a file, for a program that makes them itself and runs `antt check` with and without the cache.
//! `the_edits_of_the_fixture_are_written_down` holds the fixture's `EDITS.jsonl` to its edits of today: a test inside antt-elab makes those
//! under a host, which builds the fixture's modules through the surface builder (`antt-elab/src/tests/edits.rs`).
//!
//! It prints a table, one row per scenario (an edit, or a chain of two): the edited module and site, its fresh outcome, how many
//! modules the warm run re-elaborated and how many the edit changed (the gap between the two is
//! what a finer-grained reuse can win), and the counts behind any failure. `cargo test` shows
//! it only with `-- --nocapture` or on failure.
//!
//! Deterministic: each scenario draws from its own stream seeded by ANTT_ORACLE_SEED (default
//! 1), the tree, the kind(s) and the repetition, so a scenario re-run alone repeats its edits.
//! ANTT_ORACLE_N is the number of edits per kind and of random chains per tree (default 1 over
//! lib/, 3 in the ignored test over the ports); ANTT_ORACLE_TREES picks that test's trees (cubical,
//! collections, seplogic, native); ANTT_ORACLE_KINDS picks kinds by the names the table prints, a chain of
//! two as `k1+k2#repetition`; ANTT_ORACLE_FILE keeps a test of every edit to the file whose path ends so. A
//! failure prints the environment line that re-runs its scenario and every edit of it — kind,
//! file, byte range, old and new text, in the order applied — so
//! the edit can also be made by hand in the repository's copy of the file.

mod common;
#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

use antt_elab::cst::{ConDecl, Cst, Decl, DeclId, Expr, FieldDecl, Item, Mark, UseDecl, UseTree};
use antt_elab::scope::Resolution;
use antt_elab::session::{CheckOptions, LibraryChecked, ModuleOrigin, ModuleReport};
use antt_elab::token::{TokIx, Tokens};
use antt_text::digest::HashedAsStored as _;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

// ------------------------------------------------------------------------------- plumbing

/// xorshift64*: small, seedable, dependency-free.
struct Rng(u64);

impl Rng {
    /// A stream of its own for each (seed, words): scenarios seeded this way draw the same edits
    /// whatever else runs beside them.
    fn for_scenario(seed: u64, words: &[&str]) -> Rng {
        // FNV-1a over the words, folded with the seed
        let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        for w in words {
            for b in w.bytes().chain([0xff]) {
                h ^= u64::from(b);
                h = h.wrapping_mul(0x0100_0000_01b3);
            }
        }
        Rng(h | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    /// Uniform in 0..n (n > 0).
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn env_usize(name: &str, default: usize) -> usize {
    match std::env::var(name) {
        Ok(s) if !s.is_empty() => s
            .parse()
            .unwrap_or_else(|_| panic!("{name}={s}: not a non-negative integer")),
        _ => default,
    }
}

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A new scratch directory of this test's own (the caller removes it).
fn scratch(label: &str) -> PathBuf {
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    let base = option_env!("CARGO_TARGET_TMPDIR").map_or_else(std::env::temp_dir, PathBuf::from);
    let dir = base.join(format!(
        "antt-incr-oracle-{label}-{}-{}",
        std::process::id(),
        SERIAL.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(base).ok();
    std::fs::create_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    dir
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
    for entry in std::fs::read_dir(from).unwrap_or_else(|e| panic!("{}: {e}", from.display())) {
        let entry = entry.unwrap_or_else(|e| panic!("{}: {e}", from.display()));
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        if src.is_dir() {
            copy_dir(&src, &dst);
        } else {
            std::fs::copy(&src, &dst)
                .unwrap_or_else(|e| panic!("{} -> {}: {e}", src.display(), dst.display()));
        }
    }
}

/// The folder of the scratch directory that an outside tree is copied into.
const OUTSIDE: &str = "outside";

/// [`copy_dir`] but for the folders named in `skip`, at any depth. A symbolic link is followed where it stands
/// directly in the outermost folder (`top`) and refused below: a session refuses a source folder that holds one,
/// and the copy would hold a real folder in its place.
fn copy_dir_without(from: &Path, to: &Path, skip: &[String], top: bool) {
    std::fs::create_dir_all(to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
    for entry in std::fs::read_dir(from).unwrap_or_else(|e| panic!("{}: {e}", from.display())) {
        let entry = entry.unwrap_or_else(|e| panic!("{}: {e}", from.display()));
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        if src.is_dir() && skip.iter().any(|s| entry.file_name() == s.as_str()) {
            continue;
        }
        assert!(
            top || !entry.file_type().is_ok_and(|t| t.is_symlink()),
            "{} is a symbolic link inside the tree: name its folder in ANTT_ORACLE_SKIP, or copy the tree without links",
            src.display()
        );
        if src.is_dir() {
            copy_dir_without(&src, &dst, skip, false);
        } else {
            std::fs::copy(&src, &dst)
                .unwrap_or_else(|e| panic!("{} -> {}: {e}", src.display(), dst.display()));
        }
    }
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn write(p: &Path, text: &str) {
    common::write(p, text).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
}

/// A library tree the oracle runs over: the repo-relative directories to copy (a dependency
/// the project lists by relative path must come along) and the one holding the project file.
struct Tree {
    label: &'static str,
    copies: &'static [&'static str],
    root: &'static str,
    /// whether a kind that finds no site anywhere in the tree is a failure (lib/ has a site for
    /// every kind but those of [`Kind::may_lack_a_site_in_lib`]; a port tree may not)
    every_kind_has_a_site: bool,
    /// for a tree outside this repository: the absolute folder whose contents are copied, less the folders that
    /// ANTT_ORACLE_SKIP names; `root` is relative to it
    outside: Option<&'static str>,
    /// the one library of the project that is checked, by its name; `None`: each whose sources lie in the tree. (For a project one of whose
    /// libraries depends on another: a bench cannot hold a module that is in two sessions, [`entries_by_name`].)
    only: Option<&'static str>,
}

static LIB: Tree = Tree {
    label: "lib",
    copies: &["lib"],
    root: "lib",
    every_kind_has_a_site: true,
    outside: None,
    only: None,
};
/// The library fixture whose modules exist for incremental checking: each depends on the others
/// in one stated way, and every kind of edit has a site in it (its README tabulates the expected
/// re-elaboration per edit).
static INCR: Tree = Tree {
    label: "incr",
    copies: &["fixtures/surface/libraries/incr"],
    root: "fixtures/surface/libraries/incr",
    every_kind_has_a_site: true,
    outside: None,
    only: None,
};
/// The library fixture whose modules declare axioms and rest on them, by a `use` line, by a whole path alone and through another module.
/// No other tree here holds an axiom. (The fixture's second library, which depends on this one, is left out.)
static AXIOMS: Tree = Tree {
    label: "axioms",
    copies: &["fixtures/surface/libraries/axioms"],
    root: "fixtures/surface/libraries/axioms",
    every_kind_has_a_site: false,
    outside: None,
    only: Some("axioms"),
};
/// A library whose proofs are calls of `grind`, and whose data types, records, definitions and lemmas stand in other modules than the calls.
static GRIND: Tree = Tree {
    label: "grind",
    copies: &["lib", "crates/antt/tests/trees/grind"],
    root: "crates/antt/tests/trees/grind",
    every_kind_has_a_site: false,
    outside: None,
    only: Some("uses"),
};
/// A library of later features: instances and the brackets `⦃ ⦄`, by a `use` line, a re-export and a glob; `pattern abbrev`; an `open` line, `as` on a label, numbered
/// fields, byte literals; `hlevel` and `simp` over a set and over a lemma with an instance argument; `unfold … in` in a `mutual` block, over a definition; a private child that only a path names; one name for a module and a record. Each stands in another module than what reads it. No other tree here holds one.
static FEATURES: Tree = Tree {
    label: "features",
    copies: &["crates/antt/tests/trees/features"],
    root: "crates/antt/tests/trees/features",
    every_kind_has_a_site: false,
    outside: None,
    only: None,
};
/// The trees of the ignored test: the three ports, and lib/native, whose project file enables a native extension.
static PORTS: [Tree; 4] = [
    Tree {
        label: "cubical",
        copies: &["port/cubical"],
        root: "port/cubical",
        every_kind_has_a_site: false,
        outside: None,
        only: None,
    },
    Tree {
        label: "collections",
        copies: &["lib", "port/collections"],
        root: "port/collections",
        every_kind_has_a_site: false,
        outside: None,
        only: None,
    },
    Tree {
        label: "seplogic",
        copies: &["lib", "port/collections", "port/seplogic"],
        root: "port/seplogic",
        every_kind_has_a_site: false,
        outside: None,
        only: None,
    },
    Tree {
        label: "native",
        copies: &["lib"],
        root: "lib/native",
        every_kind_has_a_site: false,
        outside: None,
        only: None,
    },
];

// ------------------------------------------------------------------------- what a run leaves

/// How a module entered a session, as far as the oracle cares.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Origin {
    /// elaborated from source: "cached" if its artifact was written, "nothing written" when no
    /// cache was in use or the module stopped, else why no artifact could be written
    Elaborated(String),
    /// loaded from its artifact, which recorded this many surface declarations
    Loaded { declarations: usize },
    /// Loaded from a checked file IN PART, which recorded this many surface declarations as admitted. The module was not admitted whole: what else it declares was
    /// plainly skipped, and the report has a row for each such declaration.
    LoadedInPart { declarations: usize },
}

impl Origin {
    fn of(m: &ModuleReport) -> Origin {
        match &m.origin {
            ModuleOrigin::Source => Origin::Elaborated("nothing written".into()),
            ModuleOrigin::SourceCached => Origin::Elaborated("cached".into()),
            ModuleOrigin::SourceCachedInPart => Origin::Elaborated("cached in part".into()),
            ModuleOrigin::SourceOnly(why) => Origin::Elaborated(format!("source-only: {why}")),
            ModuleOrigin::SourceUnwritten(why) => {
                Origin::Elaborated(format!("the cache could not be written: {why}"))
            }
            ModuleOrigin::Artifact { declarations, .. } => Origin::Loaded {
                declarations: *declarations,
            },
            ModuleOrigin::ArtifactInPart { declarations, .. } => Origin::LoadedInPart {
                declarations: *declarations,
            },
        }
    }
    fn loaded(&self) -> bool {
        matches!(self, Origin::Loaded { .. } | Origin::LoadedInPart { .. })
    }
    fn words(&self) -> String {
        match self {
            Origin::Elaborated(how) => format!("elaborated ({how})"),
            Origin::Loaded { declarations } => format!("loaded ({declarations} declarations)"),
            Origin::LoadedInPart { declarations } => {
                format!("loaded from a file in part ({declarations} declarations admitted)")
            }
        }
    }
}

/// One module after one run.
#[derive(Clone, Debug)]
struct ModSnap {
    /// its name (kernel items carry it as prefix)
    name: String,
    path: Option<PathBuf>,
    /// a module of the session's own library (not a dependency's)
    own: bool,
    origin: Origin,
    /// taken from its file and left unopened: the session holds none of its items
    unopened: bool,
    /// it was not visited: it stands as an earlier run judged it (then it counts as left unopened too)
    stands: bool,
    /// its place among the session's reports
    place: usize,
    /// it did not stop, and each of its declarations is admitted or is an axiom: the modules that get a checked file
    accepted: bool,
    /// its own verdict
    verdict: antt_elab::session::Verdict,
    /// the axioms that it declares, as the run's list has them ([`antt_elab::session::axioms_of`]): read off its reports where the run elaborated it,
    /// and off the head of its file where the run loaded that or left it unopened
    axioms: Vec<antt_elab::session::ListedAxiom>,
    /// the axioms that it rests on, and those that each of its own axioms rests on
    rests_on: (Vec<antt_elab::session::RestedOn>, Vec<Vec<String>>),
    decls: usize,
    not_admitted: usize,
    /// the rows of its declarations that are neither admitted nor axioms, each rendered as in `text`: a run has these however the module came
    amiss: Vec<String>,
    /// what a run under `--allow-holes` tells of its holes ([`told_of_holes`]): such a run has this however the module came
    of_holes: Vec<String>,
    /// it states a hole or rests on one, by its rows
    rests_on_a_hole: bool,
    stopped: bool,
    /// its report rendered as text: every field a warm run must reproduce (wall-clock counters
    /// left out); empty of declarations for a loaded module
    text: String,
    /// its kernel items by stable name → kind and hashes; and, under kinds of its own, what the check left in the elaborator's table under the module's names
    /// ([`antt_elab::elab::Table::left_behind`])
    items: BTreeMap<String, String>,
    /// its artifact's (or source-only marker's) bytes in the cache after the run, if any
    artifact: Option<Vec<u8>>,
    /// its declarations that have notes, with them: as it reported them (a module elaborated this
    /// run) or as its artifact kept them (a loaded one)
    noted: Vec<antt_elab::artifact::NotedDecl>,
    /// of those, the ones of declarations that were admitted: what a checked file in part keeps
    noted_of_the_admitted: Vec<antt_elab::artifact::NotedDecl>,
    /// a line for each panic that the session caught while it elaborated the module
    caught: Vec<String>,
    /// the modules that a name of its text led into, by their whole names ([`ModuleReport::walked`], [`antt_elab::scope::Led::ByName`])
    led_into: Vec<String>,
}

/// One run of a project directory (each library of it whose sources lie in the tree, in its own
/// session) or of one file: module key → module. The key is "<session>:<module name>" — one
/// file met in two sessions is two modules (two names, two kernel prefixes; one artifact, since
/// format 13).
type RunSnap = BTreeMap<String, ModSnap>;

/// A module's report as text: every field a warm run must reproduce (wall-clock counters left out; a loaded module has
/// no declarations).
fn render(m: &ModuleReport) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "module {} library={} accepted={}",
        m.name,
        m.library.as_deref().unwrap_or("-"),
        m.accepted()
    );
    if let Some(e) = &m.stopped {
        let _ = writeln!(s, "stopped: {}", e.render(&m.src));
    }
    for d in &m.decls {
        s += &render_decl(m, d);
    }
    s
}

/// One declaration's part of [`render`].
fn render_decl(m: &ModuleReport, d: &antt_elab::session::DeclReport) -> String {
    use antt_elab::report::{goal_text, obligation_text};
    let mut s = String::new();
    let _ = writeln!(
        s,
        "decl {} kind={} span={}..{} signature={} status={} steps(elab={} kernel={} generated={}) metas(created={} solved={}){}",
        d.name,
        d.kind.name(),
        d.span.start,
        d.span.end,
        d.signature.name(),
        d.status.name(),
        d.steps.elaboration,
        d.steps.kernel,
        d.steps.generated,
        d.counters.metas_created,
        d.counters.metas_solved,
        if d.assumed { " assumed" } else { "" }
    );
    for e in &d.errors {
        let _ = writeln!(s, "  error: {}", e.render(&m.src));
    }
    for g in &d.goals {
        for line in goal_text(g).lines() {
            let _ = writeln!(s, "  goal: {line}");
        }
    }
    for o in &d.obligations {
        for line in obligation_text(o).lines() {
            let _ = writeln!(s, "  obligation: {line}");
        }
    }
    if !d.depends_on_unadmitted.is_empty() {
        let _ = writeln!(
            s,
            "  depends on unadmitted: {}",
            d.depends_on_unadmitted.join(", ")
        );
    }
    if !d.depends_on_holes.is_empty() {
        let _ = writeln!(s, "  depends on holes: {}", d.depends_on_holes.join(", "));
    }
    if !d.depends_on_axioms.is_empty() {
        let _ = writeln!(s, "  depends on axioms: {}", d.depends_on_axioms.join(", "));
    }
    for note in &d.noted {
        let (at, kind, words) = (note.at, note.kind.key(), note.words());
        let _ = writeln!(s, "  note at {}..{} ({kind}): {words}", at.start, at.end);
    }
    for a in &d.auxiliary {
        let _ = writeln!(
            s,
            "  auxiliary {} ({}) : {} = {}",
            a.name, a.what, a.ty, a.body
        );
    }
    s
}

/// Whether a module states a hole or rests on one, by its report: a row of it stands in with holes, or has a hole under it.
fn rests_on_a_hole(m: &ModuleReport) -> bool {
    (m.decls.iter()).any(|d| d.stands_in_with_holes() || !d.depends_on_holes.is_empty())
}

/// What a run under `--allow-holes` tells of a module's holes, whether it elaborated the module, loaded it, or let it stand as judged: the counts; and a text for each row that is not simply
/// admitted, or under which a hole stands. Of such a row: what it is and where, how far it got, its goals and obligations whole, its notes, and the holes beneath it. And the axioms beneath it, if the
/// module states a hole or rests on one: of any other module those are settled only where the run elaborates it or loads it at its turn
/// ([`antt_elab::session::DeclReport::depends_on_axioms`]). No step figure: a row of an admitted declaration of a module that is taken from its file has none.
fn told_of_holes(m: &ModuleReport) -> Vec<String> {
    use antt_elab::report::{goal_text, obligation_text};
    use antt_elab::session::Status;
    let rests = rests_on_a_hole(m);
    let kept = m.origin.taken_from_its_file().map_or(&[][..], |it| it.2);
    let counts = m.hole_counts();
    let mut told = vec![format!(
        "{} declaration(s) with holes, {} goal(s)",
        counts.declarations, counts.goals
    )];
    for d in
        (m.decls.iter()).filter(|d| d.status != Status::Admitted || !d.depends_on_holes.is_empty())
    {
        let mut s = format!(
            "decl {} kind={} span={}..{} signature={} status={}{}\n",
            d.name,
            d.kind.name(),
            d.span.start,
            d.span.end,
            d.signature.name(),
            d.status.name(),
            if d.assumed { " assumed" } else { "" }
        );
        for e in &d.errors {
            let _ = writeln!(s, "  error: {}", e.render(&m.src));
        }
        for g in &d.goals {
            let _ = writeln!(s, "  goal: {}", goal_text(g));
        }
        for o in &d.obligations {
            let _ = writeln!(s, "  obligation: {}", obligation_text(o));
        }
        // (of an admitted declaration of a module that is taken from its file, the notes stand beside the rows)
        let beside = kept
            .iter()
            .filter(|it| d.noted.is_empty() && it.span == d.span);
        for note in d.noted.iter().chain(beside.flat_map(|it| &it.noted)) {
            let (at, kind, words) = (note.at, note.kind.key(), note.words());
            let _ = writeln!(s, "  note at {}..{} ({kind}): {words}", at.start, at.end);
        }
        let _ = writeln!(s, "  depends on holes: {}", d.depends_on_holes.join(", "));
        if rests {
            let _ = writeln!(s, "  depends on axioms: {}", d.depends_on_axioms.join(", "));
        }
        told.push(s);
    }
    told
}

/// Every kernel item of a session — "def"/"data"/"record" and stable name — with the kernel's
/// hashes of it (a definition's interface and body hash, a declaration's hash). The kernel keeps
/// the three name spaces disjoint; the kind is in the key regardless.
fn session_items(g: &antt_terms::Globals) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for d in g.defs().iter().flatten() {
        let id = g.lookup(&d.name).expect("held");
        let iface = g.iface_hash(id).expect("held");
        out.insert(format!("def {}", d.name), format!("{iface:?}"));
        // (a body that was left in its file is like an item that was)
        if d.body != antt_terms::globals::DefBody::Withheld {
            let body = g.body_hash(id).expect("held");
            out.insert(format!("body {}", d.name), format!("{body:?}"));
        }
    }
    for x in g.datas().iter().flatten() {
        let hash = g.data_hash(x.id).expect("held");
        out.insert(format!("data {}", x.sorts[0].name), format!("{hash:?}"));
    }
    for r in g.records().iter().flatten() {
        let hash = g.record_hash(r.id).expect("held");
        out.insert(format!("record {}", r.name), format!("{hash:?}"));
    }
    out
}

/// Split a session's items among its modules: an item belongs to the module with the longest
/// name that prefixes its own ("M.x" to M; "M.N.y" to M.N if that is a module, else to M; but a
/// helper of a definition N of M, "M.N.@where.y" or "M.N.@1", to M). Items of no module (the
/// prelude's) go under "".
fn items_by_module(
    all: BTreeMap<String, String>,
    modules: &[&str],
) -> BTreeMap<String, BTreeMap<String, String>> {
    let mut out: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    for (key, hashes) in all {
        let name = key.split_once(' ').map_or(key.as_str(), |(_, n)| n);
        let owner = antt_text::show::may_be_its_module(name)
            .find(|m| modules.contains(m))
            .unwrap_or("");
        out.entry(owner.to_string())
            .or_default()
            .insert(key, hashes);
    }
    out
}

/// Module `m`'s cache entry (artifact or source-only marker) as the run left it, if any.
fn artifact_of(cache: &Path, m: &ModuleReport) -> Option<Vec<u8>> {
    let probe = antt_elab::session::Cache {
        dir: cache.to_path_buf(),
        threads: 0,
    };
    std::fs::read(probe.path_of(&m.name)).ok()
}

/// Add one session's modules to `snap` under `session`. `for_nothing`: the modules that it opened and did not need; their items are left out.
fn add_session(
    snap: &mut RunSnap,
    session: &str,
    (modules, for_nothing): (&[ModuleReport], &[ModuleReport]),
    globals: &antt_terms::Globals,
    table: &antt_elab::elab::Table,
    cache: Option<&Path>,
) {
    let names: Vec<&str> = (modules.iter().chain(for_nothing))
        .map(|m| m.name.as_str())
        .collect();
    // (Beside the kernel's items: what the check left in the elaborator's table. A later group asks that table, so every road must leave the same.)
    let mut all = session_items(globals);
    all.extend(table.left_behind(globals));
    let mut items = items_by_module(all, &names);
    for (place, m) in modules.iter().enumerate() {
        let key = format!("{session}:{}", m.name);
        let snapped = ModSnap {
            stands: matches!(
                &m.checked_file,
                antt_elab::session::CheckedFile::Held(
                    antt_elab::artifact::Validity::StandsAsJudged
                )
            ),
            place,
            name: m.name.clone(),
            path: m.path.clone(),
            own: m.library.is_none(),
            origin: Origin::of(m),
            unopened: matches!(&m.checked_file, antt_elab::session::CheckedFile::Held(how) if how.unopened()),
            accepted: matches!(
                m.verdict(),
                antt_elab::session::Verdict::Accepted
                    | antt_elab::session::Verdict::AcceptedWithAxioms
            ),
            verdict: m.verdict(),
            axioms: antt_elab::session::axioms_of(std::slice::from_ref(m)),
            rests_on: (
                m.rests_on.clone(),
                (m.decls.iter())
                    .filter(|d| d.status == antt_elab::session::Status::Axiom)
                    .map(|d| d.depends_on_axioms.clone())
                    .collect(),
            ),
            decls: m.decls.len(),
            not_admitted: m
                .decls
                .iter()
                .filter(|d| {
                    use antt_elab::session::Status;
                    !matches!(d.status, Status::Admitted | Status::Axiom)
                })
                .count(),
            amiss: (m.decls.iter())
                .filter(|d| {
                    use antt_elab::session::Status;
                    !matches!(d.status, Status::Admitted | Status::Axiom)
                })
                .map(|d| render_decl(m, d))
                .collect(),
            of_holes: told_of_holes(m),
            rests_on_a_hole: rests_on_a_hole(m),
            stopped: m.stopped.is_some(),
            text: render(m),
            items: items.remove(&m.name).unwrap_or_default(),
            artifact: cache.and_then(|c| artifact_of(c, m)),
            noted: match m.origin.taken_from_its_file() {
                Some((_, _, notes)) => notes.to_vec(),
                None => antt_elab::artifact::NotedDecl::of(&m.decls),
            },
            noted_of_the_admitted: match m.origin.taken_from_its_file() {
                Some((_, _, notes)) => notes.to_vec(),
                None => {
                    let admitted = |d: &&antt_elab::session::DeclReport| {
                        d.status == antt_elab::session::Status::Admitted && !d.assumed
                    };
                    let admitted: Vec<_> = m.decls.iter().filter(admitted).cloned().collect();
                    antt_elab::artifact::NotedDecl::of(&admitted)
                }
            },
            caught: internal::in_caught(&m.name, &m.caught),
            led_into: (m.walked.iter())
                .filter(|w| w.by == antt_elab::scope::Led::ByName)
                .map(|w| w.module.to_string())
                .collect(),
        };
        assert!(
            snap.insert(key.clone(), snapped).is_none(),
            "two modules keyed {key} in one run"
        );
    }
    // the prelude and anything else outside every module: one pseudo-module, compared like the
    // rest (items only)
    let rest = items.remove("").unwrap_or_default();
    snap.insert(
        format!("{session}:<prelude>"),
        ModSnap {
            name: "<prelude>".into(),
            path: None,
            own: false,
            origin: Origin::Elaborated("nothing written".into()),
            unopened: false,
            stands: false,
            place: usize::MAX,
            accepted: true,
            verdict: antt_elab::session::Verdict::Accepted,
            axioms: Vec::new(),
            rests_on: Default::default(),
            decls: 0,
            not_admitted: 0,
            amiss: Vec::new(),
            of_holes: Vec::new(),
            rests_on_a_hole: false,
            stopped: false,
            text: String::new(),
            items: rest,
            artifact: None,
            noted: Vec::new(),
            noted_of_the_admitted: Vec::new(),
            caught: Vec::new(),
            led_into: Vec::new(),
        },
    );
}

// --------------------------------------------------------------------------- the workspace

/// A module file of the tree.
struct ModuleFile {
    /// its key in a directory run's snapshot ("<session>:<module name>"): the session of its own library where the
    /// tree checks that library, else of a library that depends on it
    key: String,
    /// a file of a library that the tree checks: single-file checks are run only on these (a
    /// dependency's file from elsewhere would be checked under its own tree's project file)
    own: bool,
    /// its text as copied, put back after every scenario
    original: String,
    /// kept by the method of the same name
    resolutions: std::sync::OnceLock<Vec<Resolution>>,
}

impl ModuleFile {
    /// What the names in the text as copied resolve to. The first call checks the file, which lies at `path`, with its imports from `cache`, if any.
    fn resolutions(
        &self,
        path: &Path,
        cache: Option<&Path>,
        stack: antt_terms::StackBudget,
    ) -> &[Resolution] {
        self.resolutions.get_or_init(|| {
            let opts = CheckOptions {
                record_info: true,
                ..options(cache, stack)
            };
            let checked = antt_elab::session::check_path(path, &self.original, opts);
            internal::none_in(path, checked).resolutions
        })
    }
}

/// The options of a check: `cache` the artifact directory if any. As in `antt check` with no flag, the only
/// native extensions enabled are those that the project file names.
fn options(cache: Option<&Path>, stack: antt_terms::StackBudget) -> CheckOptions {
    let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
    CheckOptions {
        cache: cache.map(|dir| antt_elab::session::Cache {
            dir: dir.to_path_buf(),
            threads: 2,
        }),
        natives: antt_terms::native::NativeSet::none_of(registry),
        for_a_report: true,
        ..CheckOptions::on(stack)
    }
}

/// A tree copied to scratch: the project to check, the libraries of it whose sources lie in
/// the copy (each checked in its own session; a dependency listed from elsewhere is elaborated
/// inside those sessions), every module file those sessions read, and which of them rests on which.
struct Ws {
    scratch: PathBuf,
    project: antt_elab::project::Project,
    libs: Vec<usize>,
    files: BTreeMap<PathBuf, ModuleFile>,
    /// module file → the module files that rest on it directly
    importers: BTreeMap<PathBuf, Vec<PathBuf>>,
    stack: antt_terms::StackBudget,
}

impl Ws {
    fn new(tree: &Tree, stack: antt_terms::StackBudget) -> Ws {
        let scratch = scratch(tree.label);
        for c in tree.copies {
            copy_dir(&here().join(c), &scratch.join(c));
        }
        if let Some(from) = tree.outside {
            let skip = std::env::var("ANTT_ORACLE_SKIP").unwrap_or_default();
            let skip: Vec<String> = (skip.split(',').map(str::trim))
                .filter(|s| !s.is_empty())
                .map(str::to_string)
                .collect();
            // (in a folder of its own: the caches of a bench lie beside it in `scratch`)
            copy_dir_without(Path::new(from), &scratch.join(OUTSIDE), &skip, true);
        }
        let root = match tree.outside {
            Some(_) => scratch.join(OUTSIDE).join(tree.root),
            None => scratch.join(tree.root),
        };
        let project =
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
                .unwrap_or_else(|e| panic!("{}: {e}", root.display()));
        let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
        let libs: Vec<usize> = (0..project.libraries.len())
            .filter(|&k| canon(project.libraries[k].src().expect("a library of files")).starts_with(canon(&root)))
            .filter(|&k| tree.only.is_none_or(|name| project.libraries[k].name == name))
            .filter(|&k| {
                let there = tree.outside.is_none() || project.libraries[k].src().expect("a library of files").is_dir();
                if !there {
                    let (name, src) = (&project.libraries[k].name, project.libraries[k].src().expect("a library of files").display());
                    println!("INCREMENTAL-ORACLE: skipping library {name}: its source folder {src} is not in the copy (ANTT_ORACLE_SKIP left it out, or ANTT_ORACLE_OUTSIDE lacks it)");
                }
                there
            })
            .collect();
        assert!(
            !libs.is_empty(),
            "{}: no library with sources in the tree",
            root.display()
        );
        Ws {
            scratch,
            project,
            libs,
            files: BTreeMap::new(),
            importers: BTreeMap::new(),
            stack,
        }
    }

    fn opts(&self, cache: Option<&Path>) -> CheckOptions {
        options(cache, self.stack)
    }

    /// Check every library of the tree, each in one session,
    /// reading and writing `cache` when given.
    fn run_dir(&self, cache: Option<&Path>) -> RunSnap {
        self.run_dir_for(cache, true)
    }

    /// [`Ws::run_dir`] with `session_wanted` false: a file of `cache` that is found valid is left unopened, unless a later module that must ask
    /// the session reaches it.
    fn run_dir_unasked(&self, cache: &Path) -> RunSnap {
        self.run_dir_for(Some(cache), false)
    }

    /// [`Ws::run_dir`], or with `session_wanted` false [`Ws::run_dir_unasked`], under `--allow-holes`.
    fn run_dir_with_holes(&self, cache: &Path, session_wanted: bool) -> RunSnap {
        self.run_dir_under(Some(cache), session_wanted, true)
    }

    fn run_dir_for(&self, cache: Option<&Path>, session_wanted: bool) -> RunSnap {
        self.run_dir_under(cache, session_wanted, false)
    }

    fn run_dir_under(
        &self,
        cache: Option<&Path>,
        session_wanted: bool,
        allow_holes: bool,
    ) -> RunSnap {
        let mut snap = RunSnap::new();
        // dependencies first, as `antt check DIR` takes them
        for k in self
            .project
            .check_order()
            .into_iter()
            .filter(|k| self.libs.contains(k))
        {
            let name = &self.project.libraries[k].name;
            let opts = CheckOptions {
                session_wanted,
                allow_holes,
                ..self.opts(cache)
            };
            let checked: LibraryChecked = antt_elab::session::check_library(&self.project, k, opts)
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
            // (a check that starts over asks for the session, so this run would be [`Ws::run_dir`]'s over again, in silence)
            assert!(
                checked.first_attempt.is_none(),
                "library {name}: the check started over: a file of an honest cache that it had left unopened could not be loaded when it was wanted (ANTT_CACHE_DEBUG=1 says which)"
            );
            add_session(
                &mut snap,
                name,
                (&checked.modules, &checked.opened_for_nothing),
                &checked.globals,
                &checked.table,
                cache,
            );
        }
        snap
    }

    /// [`Ws::run_dir_unasked`], with each library's session asked for those of its own modules alone whose files are among `files`. A library that has none of them
    /// is not checked.
    fn run_above(&self, cache: &Path, files: &BTreeSet<PathBuf>) -> RunSnap {
        let mut snap = RunSnap::new();
        for k in self
            .project
            .check_order()
            .into_iter()
            .filter(|k| self.libs.contains(k))
        {
            let name = &self.project.libraries[k].name;
            // (named as in [`Ws::run_dir_named`])
            let roots: Vec<String> = (files.iter())
                .filter_map(|file| self.project.module_of(file))
                .filter(|m| m.library == k)
                .map(|m| {
                    let whole = self.project.name_of(&m);
                    (whole.strip_prefix(&format!("{name}.")))
                        .unwrap_or(&whole)
                        .to_string()
                })
                .collect();
            if roots.is_empty() {
                continue;
            }
            let mut resolve = antt_elab::session::ProjectModules::new(self.project.clone(), k);
            let opts = CheckOptions {
                session_wanted: false,
                ..self.opts(Some(cache))
            };
            let checked = antt_elab::session::check_modules(&roots, &mut resolve, opts)
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
            assert!(
                checked.first_attempt.is_none(),
                "library {name}, asked for {roots:?}: the check started over"
            );
            add_session(
                &mut snap,
                name,
                (&checked.modules, &checked.opened_for_nothing),
                &checked.globals,
                &checked.table,
                Some(cache),
            );
        }
        snap
    }

    /// Checks each library as [`Ws::run_dir`] does, with its modules named to the session in another order ([`Named`]). The session walks the named modules
    /// depth first, imports before importers, so this is another order that the imports allow. Returns the run, and of the pairs of modules that
    /// declare something: how many changed order, and how many there are. (It is written for trees of one checked library: in a second library's session
    /// both runs would load the first's files, which [`compare`] takes for a fault of its caller's.)
    fn run_dir_named(&self, cache: &Path, how: Named) -> (RunSnap, usize, usize) {
        let (mut snap, mut swapped, mut pairs) = (RunSnap::new(), 0, 0);
        for k in self
            .project
            .check_order()
            .into_iter()
            .filter(|k| self.libs.contains(k))
        {
            let name = &self.project.libraries[k].name;
            // (which modules the library has, their usual order and their imports: asked of a run that writes nothing)
            let usual = antt_elab::session::check_library(&self.project, k, self.opts(None))
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
            let own: Vec<&str> = (usual.modules.iter())
                .filter(|m| m.library.is_none())
                .map(|m| m.name.as_str())
                .collect();
            let named: Vec<&str> = match how {
                Named::Backward => {
                    let mut named = own.clone();
                    named.sort();
                    named.reverse();
                    named
                }
                Named::LatestFirst => {
                    let mut named: Vec<&str> = Vec::new();
                    while named.len() < own.len() {
                        let ready = |m: &&&str| {
                            !named.contains(*m)
                                && (usual.imports.get(m).into_iter().flatten()).all(|i| {
                                    named.contains(&i.as_str()) || !own.contains(&i.as_str())
                                })
                        };
                        let next = own.iter().rev().find(ready);
                        named.push(*next.expect("the imports of a library form no cycle"));
                    }
                    named
                }
            };
            // (Each module is named without the library's prefix, as the library's own modules import it. The library's top module is named by the
            // library's name.)
            let roots: Vec<String> = (named.iter())
                .map(|m| m.strip_prefix(&format!("{name}.")).unwrap_or(m).to_string())
                .collect();
            let mut resolve = antt_elab::session::ProjectModules::new(self.project.clone(), k);
            let opts = CheckOptions {
                session_wanted: true,
                ..self.opts(Some(cache))
            };
            let checked = antt_elab::session::check_modules(&roots, &mut resolve, opts)
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
            let place = |c: &LibraryChecked, m: &str| c.modules.iter().position(|x| x.name == m);
            let declaring: Vec<&str> = (usual.modules.iter())
                .filter(|m| !m.decls.is_empty())
                .map(|m| m.name.as_str())
                .collect();
            for (i, a) in declaring.iter().enumerate() {
                for b in &declaring[i + 1..] {
                    pairs += 1;
                    swapped += usize::from(place(&checked, a) > place(&checked, b));
                }
            }
            add_session(
                &mut snap,
                name,
                (&checked.modules, &checked.opened_for_nothing),
                &checked.globals,
                &checked.table,
                Some(cache),
            );
        }
        (snap, swapped, pairs)
    }

    /// Check one file with its imports (as `antt report FILE` does): the file itself is
    /// always elaborated; its imports come from `cache` when given and valid,
    /// and the ones elaborated and admitted in full are written there.
    fn run_file(&self, path: &Path, cache: Option<&Path>) -> RunSnap {
        let src = read(path);
        let checked = antt_elab::session::check_path(path, &src, self.opts(cache));
        let mut modules = checked.modules;
        // the file's own report, shaped like a module's (a file check never writes its artifact)
        modules.push(ModuleReport {
            file: antt_elab::scope::FileId(0),
            name: checked.module.clone().unwrap_or_else(|| "<file>".into()),
            path: None,
            library: None,
            plugin: None,
            src: src.into(),
            decls: checked.decls,
            group_records: Vec::new(),
            stopped: checked.stopped,
            origin: ModuleOrigin::Source,
            checked_file: antt_elab::session::CheckedFile::NotFound,
            checked_file_at: None,
            file_written: false,
            over_a_file_in_part: false,
            limit_felt: None,
            caught: checked.caught,
            walked: checked.walked,
            unused: checked.unused,
            header_warnings: checked.header_warnings,
            tactic_calls: None,
            handles: Vec::new(),
            rests_on: checked.rests_on,
            asked_for: true,
            not_accepted: checked.not_accepted,
        });
        let mut snap = RunSnap::new();
        add_session(
            &mut snap,
            "file",
            (&modules, &checked.opened_for_nothing),
            &checked.globals,
            &checked.table,
            cache,
        );
        snap
    }

    /// After the reference run (everything elaborated): learn the module files, and which of them each rests on. A file that the reference run
    /// elaborated must parse here too.
    fn learn_files(&mut self, reference: &RunSnap) {
        for (key, m) in reference {
            let Some(p) = &m.path else { continue };
            let Some(earlier) = self.files.get_mut(p) else {
                self.files.insert(
                    p.clone(),
                    ModuleFile {
                        key: key.clone(),
                        own: m.own,
                        original: read(p),
                        resolutions: std::sync::OnceLock::new(),
                    },
                );
                continue;
            };
            // a library of the tree that another one depends on has its modules in both sessions
            assert!(
                !(earlier.own && m.own),
                "{} is a module of two libraries",
                p.display()
            );
            if m.own {
                (earlier.key, earlier.own) = (key.clone(), true);
            }
        }
        // Which module files a file rests on is read off the reference run's own record: the modules that a name of the file led into
        // ([`ModuleReport::walked`]). Not a module that only declares an item which another passes on: the file rests on
        // that one through the module that passes the item on, and is to count as resting on it indirectly. A built-in module is no
        // file: no edge. Where a module was accepted and its record names no module file of the tree, this function and the session
        // disagree, and that is a failure, as below.
        let file_of: BTreeMap<&str, &PathBuf> = (reference.values())
            .filter_map(|m| Some((m.name.as_str(), m.path.as_ref()?)))
            .collect();
        let mut edges: BTreeSet<(PathBuf, PathBuf)> = BTreeSet::new();
        for (path, f) in &self.files {
            for module in &reference[&f.key].led_into {
                if antt_elab::session::is_builtin_module(module) {
                    continue;
                }
                match file_of.get(module.as_str()) {
                    Some(&target) => _ = edges.insert((target.clone(), path.clone())),
                    None => assert!(
                        !reference[&f.key].accepted,
                        "{}: the check's record names {module}, which is no module file that the reference run read",
                        path.display()
                    ),
                }
            }
        }
        // That record is short for a module that stopped part-way, and empty for one that was never scope-checked. So the modules that the
        // header's `use` lines name count too, used or not, found as a session finds them, by the project file and the `mod` lines.
        // Where a module was accepted and a line of it names no module file of the tree, this function and the
        // session disagree. That is a failure: without the edge the importer would never be checked as a single
        // file after an edit below it, and nothing would say so
        for (path, f) in &self.files {
            let from = match self.project.module_of(path) {
                Some(m) => m,
                None => panic!("{}: in no library of the project", path.display()),
            };
            let (toks, cst) = antt_elab::parse_file(&f.original, self.stack).unwrap_or_else(|e| {
                panic!(
                    "{}: a module file of the tree that does not parse: {}",
                    path.display(),
                    e.message.finding()
                )
            });
            let mut modules =
                antt_elab::session::ProjectModules::new(self.project.clone(), from.library);
            let lines = antt_elab::session::named_by_the_use_lines(
                &f.original,
                &toks,
                &cst,
                &self.project.name_of(&from),
                &mut modules,
                self.stack,
            );
            for line in lines {
                let (written, module) = (line.written, line.module);
                if antt_elab::session::is_builtin_module(&written) {
                    continue;
                }
                let target = (module.ok())
                    .and_then(|name| self.project.module_named(&name))
                    .and_then(|m| self.project.path_of(&m))
                    .filter(|t| self.files.contains_key(t));
                match target {
                    Some(t) => _ = edges.insert((t, path.clone())),
                    None => assert!(
                        !reference[&f.key].accepted,
                        "{}: use {written} needs no module file that the reference run read: learn_files finds it otherwise than the session did",
                        path.display()
                    ),
                }
            }
        }
        for (target, importer) in edges {
            self.importers.entry(target).or_default().push(importer);
        }
    }

    /// The module files that import `file`, transitively.
    fn reach(&self, file: &Path) -> BTreeSet<&Path> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![file];
        while let Some(p) = todo.pop() {
            for i in self.importers.get(p).into_iter().flatten() {
                if seen.insert(i.as_path()) {
                    todo.push(i);
                }
            }
        }
        seen
    }

    /// Whether a module reaches one that stopped in `run`. If it has a checked file all the same, since the way leads through a path in a text, it is visited in every run.
    fn over_a_stop(&self, run: &RunSnap) -> impl Fn(&ModSnap) -> bool {
        let stopped = run.values().filter(|m| m.stopped);
        let over: BTreeSet<&Path> = (stopped.filter_map(|m| m.path.as_deref()))
            .flat_map(|path| self.reach(path))
            .collect();
        move |m| m.path.as_deref().is_some_and(|path| over.contains(path))
    }

    /// The edited file's single-file targets, own-library files only: itself, one module
    /// importing it, and one module importing it only indirectly (for a dependency's file, which
    /// is not itself a target, that makes up to two own modules that reach it).
    fn file_targets(&self, edited: &Path, rng: &mut Rng) -> Vec<PathBuf> {
        let own = |p: &Path| self.files.get(p).is_some_and(|f| f.own);
        let mut out = Vec::new();
        if own(edited) {
            out.push(edited.to_path_buf());
        }
        let mut pick = |cands: Vec<&Path>| {
            if !cands.is_empty() {
                out.push(cands[rng.below(cands.len())].to_path_buf());
            }
        };
        let direct: Vec<&Path> = (self.importers.get(edited).into_iter().flatten())
            .map(PathBuf::as_path)
            .collect();
        pick(direct.iter().copied().filter(|p| own(p)).collect());
        let indirect = (self.reach(edited).into_iter())
            .filter(|p| !direct.contains(p) && own(p))
            .collect();
        pick(indirect);
        out
    }

    /// EVERY edit of `kind` that the libraries which the tree checks have a site for, file by file in the order of
    /// their paths, against the files as they were copied. Kinds that choose among edits at one site use `rng`.
    /// A kind that asks what a file's names resolve to has the file checked, once for all kinds, its imports from the
    /// `cache` given at that first asking, if any.
    fn every_edit(&self, kind: Kind, rng: &mut Rng, cache: Option<&Path>) -> Vec<Edit> {
        let mut out = Vec::new();
        for (file, f) in self.files.iter().filter(|(_, f)| f.own) {
            let src = &f.original;
            let (toks, cst) = antt_elab::parse_file(src, self.stack)
                .unwrap_or_else(|_| panic!("{}: the reference run parsed it", file.display()));
            let p = Parsed { src, toks, cst };
            let resolutions = || f.resolutions(file, cache, self.stack);
            out.extend(candidates(kind, &p, file, rng, &resolutions));
        }
        out
    }

    /// Work out [`ModuleFile::resolutions`] for each file of the libraries that the tree checks, on ANTT_ORACLE_THREADS threads (default 16).
    /// Each check reserves much address space: under `ulimit -v`, ask for few threads.
    fn resolve_every_file(&self, cache: &Path) {
        let own: Vec<_> = self.files.iter().filter(|(_, f)| f.own).collect();
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..env_usize("ANTT_ORACLE_THREADS", 16).min(own.len()) {
                std::thread::Builder::new()
                    .stack_size(antt_terms::STACK_BYTES)
                    .spawn_scoped(scope, || {
                        let stack =
                            antt_terms::StackBudget::at_thread_entry(antt_terms::STACK_BYTES);
                        while let Some((file, f)) = own.get(next.fetch_add(1, Ordering::Relaxed)) {
                            f.resolutions(file, Some(cache), stack);
                        }
                    })
                    .expect("spawning a thread");
            }
        });
    }

    /// Put every file back as it was copied. Only a file that an edit has changed is written: [`write`] goes through the library's whole folder
    /// after each file, so writing all of some sixty files took a good part of a scenario's time.
    fn restore(&self) {
        for (p, f) in &self.files {
            if read(p) != f.original {
                write(p, &f.original);
            }
        }
    }

    /// A path as the repository spells it (relative to the scratch copy's root).
    fn rel(&self, p: &Path) -> String {
        p.strip_prefix(&self.scratch)
            .unwrap_or(p)
            .display()
            .to_string()
    }
}

// -------------------------------------------------------------------------------- the edits

/// The kinds of edit, each applied to ONE declaration — at top level or inside a `mod _`,
/// `mutual` or `where` block — or to the space around one. What a kind "should" mean for
/// checking is not asserted; only that warm and fresh agree about it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// a comment line above a group, a trailing comment on one of its lines, or a blank line
    /// before it
    Comment,
    /// a definition's right-hand side wrapped in parentheses (the same term, other bytes)
    BodyParens,
    /// a definition's right-hand side replaced by a hole `?`
    BodyHole,
    /// a definition's right-hand side replaced by `Type 0`: a rejection rather than a goal, and
    /// a change of byte length
    BodyRetyped,
    /// a pattern-free definition `f = e` of function type η-expanded to `f = λ x. (e) x`: a
    /// different body of the same type, usually still admitted
    BodyEta,
    /// a right-hand side `e` wrapped as `c (e)`, for a constructor `c : T → T` that the file declares and a
    /// signature whose written result type is `T`: usually still admitted, with another value
    BodyWrapped,
    /// the right-hand sides of two clauses of one function swapped (often still admitted)
    ClausesSwapped,
    /// a signature's type replaced by `Type 0`
    TypeChanged,
    /// a constructor added after a data type's first, with that constructor's written type
    ConstructorAdded,
    /// a constructor (not the only one) removed from a data type
    ConstructorRemoved,
    /// two adjacent constructors of a data type swapped
    ConstructorsReordered,
    /// a constructor's first unnamed field `A →` written twice: the data type is still admitted under the
    /// same names, and the constructor takes one argument more
    ConstructorFieldDoubled,
    /// the written types of a constructor's first two unnamed fields `A → B →` change places (two that
    /// differ as text)
    ConstructorFieldsSwapped,
    /// two constructors, consecutive among those whose type begins with an unnamed field, exchange those
    /// fields' written types (two that differ as text): a value `c (λ y. y)` may keep its text at another type
    ConstructorFieldTypesCrossed,
    /// a constructor's first implicit binder `{x : A}` made explicit `(x : A)`
    ConstructorImplicitMadeExplicit,
    /// a field added at the end of a record, with the first field's written type
    FieldAdded,
    /// a field (not the only one) removed from a record. What names it is refused: a declaration, or a `use` line alone, which
    /// no declaration's reads cover (the fixture's modules HeaderNames, HeaderPasses and HeaderPassedTo read fields of Base's `Point` that
    /// way; HeaderOps adds a field that is an operator)
    FieldRemoved,
    /// the written TYPES of two fields of a record change places (two that differ as text), their names stay
    FieldTypesSwapped,
    /// a level parameter added to a definition's, data type's or record's head
    LevelParamAdded,
    /// a fixity declaration's level raised by one, or its associativity changed
    FixityChanged,
    /// a whole group (a signature and its clauses, a data type, a record, a block; not a
    /// fixity declaration) deleted
    DeclRemoved,
    /// a two-line definition with a name new to the file inserted above a group
    DeclInserted,
    /// a data type new to the file, with ONE constructor spelled like a constructor the file
    /// already declares, inserted above a group: the spelling's candidate set grows, and the
    /// existing constructor prints qualified wherever a note shows it
    SameSpelledDataInserted,
    // The four below change what a module's TABLE shows to other modules, and nothing that any of them uses.
    /// [`Kind::DeclInserted`] at the top level, and marked `pub`: the module's table gains a row that no text names
    PubDeclInserted,
    /// [`Kind::SameSpelledDataInserted`] at the top level, the data type marked `pub`, its constructor spelled like a constructor of
    /// a `pub` data type of the file: for a module that brings the spelling in, or writes it behind a qualifier, the candidate set
    /// grows; one whose report only PRINTS the constructor prints it otherwise (the fixture's module NamesPrinted is the site)
    PubSameSpelledDataInserted,
    /// an operator with a name new to the file, marked `pub`, with its fixity line, inserted above a group of the top level
    PubOperatorInserted,
    /// a run of lines, each held ready behind the mark [`TEXT_TO_ADD`], loses the marks. A text says so what no generator can know: a
    /// row that means something to ANOTHER module's text. (The fixture's module Names is a site: a name that an importer
    /// declares itself, and a `pub use` line that passes one more name on. StandsUnder is another: a `use` line with a declaration that uses
    /// it, which raises the module in the import graph.)
    HeldTextAdded,
    /// a `mod _ (x… : Type 0) where` block holding one definition inserted above a group of
    /// the top level or of another such block (the file's later blocks are renumbered by it)
    ModuleBlockInserted,
    /// two adjacent groups with nothing but blank lines between them swapped
    DeclsReordered,
    /// the same of two definitions of one written type that the text below both names: what
    /// conversion may have to choose between by their order of admission (the fixture's module Order
    /// is such a site, and there the swap changes what a third definition elaborates to)
    ComparableDefsReordered,
    /// `pub` added to, or removed from, a group's head: other modules can name what it declares, or no longer can
    PubToggled,
    /// the same of a record's field: outside the record's module it can be projected and given, or no longer can
    FieldPubToggled,
    /// the same of a `use` or `mod` line of the header: the name is passed on to other modules, or no longer is
    HeaderPubToggled,
    /// `abbrev` added to a signature that has no mark, or removed from one that has it first (spec §4.14): what
    /// leaned on the definition's body is admitted, or refused again
    AbbreviationToggled,
    /// a signature's first implicit binder `{x : A}` made explicit `(x : A)`
    ImplicitMadeExplicit,
    /// an EXPLICITLY Π-bound name in a signature renamed to a name new to the file, at its
    /// binder and at every occurrence the scope checker resolved to it: α-equivalent
    AlphaRenamed,
    /// an IMPLICITLY bound name `{x : A}` of a signature renamed likewise, together with the
    /// clause labels `{x = p}` and puns `{x}` of its group (not `λ {x}` binders in its bodies)
    /// — the name is part of the definition's interface: callers writing `f {x = e}` are not
    /// renamed and break
    ImplicitRenamed,
    /// a λ-bound name in a definition's body renamed likewise (a printing hint in kernel terms)
    LamBinderRenamed,
    /// one item (a leaf, or a group inside) dropped from a group `from M use …`
    UseItemDropped,
    // The kinds below leave the text of the declarations that USE a name as it is: they edit a `use`
    // or `open` line, or the declaration the name belongs to. Most change what the name means.
    /// two leaves of one group `from M use …`, or two items of one `open … use …` list, change places: no name
    /// changes its meaning
    ItemsSwapped,
    /// two leaves of one group `from M use …` that bring in ONE spelling change places: two
    /// constructors of two data types, or the line is refused. The spelling's
    /// candidates then stand in the other order, and no use means anything else (the fixture's
    /// module Spelled is the site)
    SameSpelledLeavesSwapped,
    /// two leaves of one group `from M use …` exchange the names they bring their items in
    /// under: `x, y` becomes `x as y, y as x`, and `x as p, y as q` becomes `x as q, y as p`. Each
    /// spelling now means the other item
    UseNamesCrossed,
    /// the same in an `open r use …` list: each name now projects the other field
    OpenNamesCrossed,
    /// two lines `use M as X` exchange their aliases: `X.n` is now looked for in the other module
    UseAliasesSwapped,
    /// two adjacent `use` lines change places: by preference two that bring in ONE spelling, whose
    /// candidates then stand in the other order (the fixture's module Lines is the site). No name
    /// changes its meaning, but the order in which a session admits the modules can change
    UseLinesSwapped,
    /// a line held ready behind the mark [`A_LINE_TO_ADD`] loses the mark, so the file imports one more module and uses
    /// nothing from it. Such a line counts for no module's height, so nothing above the file moves. The text that does
    /// raise a module is [`Kind::HeldTextAdded`]'s, in the fixture's module StandsUnder.
    UseLineAdded,
    /// the right-hand sides of two pattern-free definitions `f = e` of one block, whose written
    /// types are the same text, change places: both keep name and type, their importers' text stays
    BodiesSwapped,
    /// the NAMES of two constructors of a data type change places, their types stay
    ConstructorNamesSwapped,
    /// the NAMES of two fields of a record change places, their types stay
    FieldNamesSwapped,
    // The three below edit a `ruleset`, and leave the text of the declarations that name it as it is.
    /// one member dropped from a `ruleset`'s list
    SetMemberDropped,
    /// two adjacent members of a `ruleset` change places: the first listed equation that fits is the one applied
    SetMembersSwapped,
    /// a member of a `ruleset` gains the mark `←`, or loses it
    SetMemberTurned,
    /// the mark `instance` goes from a signature, or comes on one ([`Kind::OF_MARKS`])
    InstanceToggled,
    /// the mark `pattern` goes from an `abbrev`, or comes on one ([`Kind::OF_MARKS`])
    PatternToggled,
    /// `⦃ ⦄` become `{ }`, on one line or in the whole file: an argument is looked up no longer, or is not found ([`Kind::OF_MARKS`])
    BracketsBecomeBraces,
    /// a `z` in a body becomes `(s z)`, [`FEATURES`]'s zero its one: what a proof above computes moves, and nothing else ([`Kind::OF_MARKS`])
    ValueTurned,
}

impl Kind {
    const ALL: [Kind; 52] = [
        Kind::Comment,
        Kind::BodyParens,
        Kind::BodyHole,
        Kind::BodyRetyped,
        Kind::BodyEta,
        Kind::BodyWrapped,
        Kind::ClausesSwapped,
        Kind::TypeChanged,
        Kind::ConstructorAdded,
        Kind::ConstructorRemoved,
        Kind::ConstructorsReordered,
        Kind::ConstructorFieldDoubled,
        Kind::ConstructorFieldsSwapped,
        Kind::ConstructorFieldTypesCrossed,
        Kind::ConstructorImplicitMadeExplicit,
        Kind::FieldAdded,
        Kind::FieldRemoved,
        Kind::FieldTypesSwapped,
        Kind::LevelParamAdded,
        Kind::FixityChanged,
        Kind::DeclRemoved,
        Kind::DeclInserted,
        Kind::SameSpelledDataInserted,
        Kind::PubDeclInserted,
        Kind::PubSameSpelledDataInserted,
        Kind::PubOperatorInserted,
        Kind::HeldTextAdded,
        Kind::ModuleBlockInserted,
        Kind::DeclsReordered,
        Kind::ComparableDefsReordered,
        Kind::PubToggled,
        Kind::FieldPubToggled,
        Kind::HeaderPubToggled,
        Kind::AbbreviationToggled,
        Kind::ImplicitMadeExplicit,
        Kind::AlphaRenamed,
        Kind::ImplicitRenamed,
        Kind::LamBinderRenamed,
        Kind::UseItemDropped,
        Kind::ItemsSwapped,
        Kind::SameSpelledLeavesSwapped,
        Kind::UseNamesCrossed,
        Kind::OpenNamesCrossed,
        Kind::UseAliasesSwapped,
        Kind::UseLinesSwapped,
        Kind::UseLineAdded,
        Kind::BodiesSwapped,
        Kind::ConstructorNamesSwapped,
        Kind::FieldNamesSwapped,
        Kind::SetMemberDropped,
        Kind::SetMembersSwapped,
        Kind::SetMemberTurned,
    ];

    /// The kinds that want a tree with those marks and brackets: the one that [`FEATURES`] holds. ([`Kind::ALL`] has a site for each kind in the `incr` fixture.)
    const OF_MARKS: [Kind; 4] = [
        Kind::InstanceToggled,
        Kind::PatternToggled,
        Kind::BracketsBecomeBraces,
        Kind::ValueTurned,
    ];

    /// Whether lib/ need not have a site for this kind (the `incr` fixture has one for every kind): it
    /// takes an `open` line, a `use` group that brings two items in under one spelling, two `use` lines
    /// with aliases, a `use` line or other text held ready behind a mark, a `ruleset`, or a constructor with an implicit binder.
    fn may_lack_a_site_in_lib(self) -> bool {
        matches!(
            self,
            Kind::ConstructorImplicitMadeExplicit
                | Kind::SameSpelledLeavesSwapped
                | Kind::OpenNamesCrossed
                | Kind::UseAliasesSwapped
                | Kind::UseLineAdded
                | Kind::HeldTextAdded
                | Kind::SetMemberDropped
                | Kind::SetMembersSwapped
                | Kind::SetMemberTurned
        )
    }

    /// Whether [`candidates`] asks, for this kind, what a file's names resolve to. A kind that asks and is not listed loses only speed.
    fn asks_for_resolutions(self) -> bool {
        matches!(
            self,
            Kind::AlphaRenamed | Kind::ImplicitRenamed | Kind::LamBinderRenamed
        )
    }

    fn name(self) -> &'static str {
        match self {
            Kind::Comment => "comment",
            Kind::BodyParens => "body-parens",
            Kind::BodyHole => "body-hole",
            Kind::BodyRetyped => "body-retyped",
            Kind::BodyEta => "body-eta",
            Kind::BodyWrapped => "body-wrapped",
            Kind::ClausesSwapped => "clauses-swapped",
            Kind::TypeChanged => "type-changed",
            Kind::ConstructorAdded => "constructor-added",
            Kind::ConstructorRemoved => "constructor-removed",
            Kind::ConstructorsReordered => "constructors-reordered",
            Kind::ConstructorFieldDoubled => "constructor-field-doubled",
            Kind::ConstructorFieldsSwapped => "constructor-fields-swapped",
            Kind::ConstructorFieldTypesCrossed => "constructor-field-types-crossed",
            Kind::ConstructorImplicitMadeExplicit => "constructor-implicit-made-explicit",
            Kind::FieldAdded => "field-added",
            Kind::FieldRemoved => "field-removed",
            Kind::FieldTypesSwapped => "field-types-swapped",
            Kind::LevelParamAdded => "level-param-added",
            Kind::FixityChanged => "fixity-changed",
            Kind::DeclRemoved => "decl-removed",
            Kind::DeclInserted => "decl-inserted",
            Kind::SameSpelledDataInserted => "same-spelled-data-inserted",
            Kind::PubDeclInserted => "pub-decl-inserted",
            Kind::PubSameSpelledDataInserted => "pub-same-spelled-data-inserted",
            Kind::PubOperatorInserted => "pub-operator-inserted",
            Kind::HeldTextAdded => "held-text-added",
            Kind::ModuleBlockInserted => "module-block-inserted",
            Kind::DeclsReordered => "decls-reordered",
            Kind::ComparableDefsReordered => "comparable-defs-reordered",
            Kind::PubToggled => "pub-toggled",
            Kind::FieldPubToggled => "field-pub-toggled",
            Kind::HeaderPubToggled => "header-pub-toggled",
            Kind::AbbreviationToggled => "abbreviation-toggled",
            Kind::ImplicitMadeExplicit => "implicit-made-explicit",
            Kind::AlphaRenamed => "alpha-renamed",
            Kind::ImplicitRenamed => "implicit-renamed",
            Kind::LamBinderRenamed => "lam-binder-renamed",
            Kind::UseItemDropped => "use-item-dropped",
            Kind::ItemsSwapped => "items-swapped",
            Kind::SameSpelledLeavesSwapped => "same-spelled-leaves-swapped",
            Kind::UseNamesCrossed => "use-names-crossed",
            Kind::OpenNamesCrossed => "open-names-crossed",
            Kind::UseAliasesSwapped => "use-aliases-swapped",
            Kind::UseLinesSwapped => "use-lines-swapped",
            Kind::UseLineAdded => "use-line-added",
            Kind::BodiesSwapped => "bodies-swapped",
            Kind::ConstructorNamesSwapped => "constructor-names-swapped",
            Kind::FieldNamesSwapped => "field-names-swapped",
            Kind::SetMemberDropped => "set-member-dropped",
            Kind::SetMembersSwapped => "set-members-swapped",
            Kind::SetMemberTurned => "set-member-turned",
            Kind::InstanceToggled => "instance-toggled",
            Kind::PatternToggled => "pattern-toggled",
            Kind::BracketsBecomeBraces => "brackets-become-braces",
            Kind::ValueTurned => "value-turned",
        }
    }
}

/// One concrete edit: replace bytes `start..end` of `file` by `text`.
#[derive(Clone, Debug)]
struct Edit {
    kind: Kind,
    file: PathBuf,
    start: usize,
    end: usize,
    text: String,
    /// what was edited, for the table ("sym", "data ℤ / negsuc", …)
    site: String,
    /// a site its kind takes only where no file of the tree has one it prefers (`pick_edit`)
    last_resort: bool,
}

impl Edit {
    fn apply(&self, src: &str) -> String {
        let mut out = String::with_capacity(src.len() + self.text.len());
        out.push_str(&src[..self.start]);
        out.push_str(&self.text);
        out.push_str(&src[self.end..]);
        out
    }

    /// The edit in full, for replaying it by hand (the byte range is against the file as the
    /// scenario's earlier edits, if any, left it).
    fn describe(&self, rel: &str, old_src: &str) -> String {
        format!(
            "{} in {rel} ({}): bytes {}..{} replaced\n--- old\n{}\n--- new\n{}\n---",
            self.kind.name(),
            self.site,
            self.start,
            self.end,
            &old_src[self.start..self.end],
            self.text
        )
    }
}

/// What stands before a `use` line that a text holds ready for [`Kind::UseLineAdded`], at the start of a line.
const A_LINE_TO_ADD: &str = "-- (a line to add) ";

/// What stands before each line of a text that is held ready for [`Kind::HeldTextAdded`], at the start of the line.
const TEXT_TO_ADD: &str = "-- (text to add) ";

/// The path that a `use` line begins with.
fn first_path(tree: &UseTree) -> TokIx {
    match tree {
        UseTree::Leaf { path, .. } | UseTree::Group { path, .. } => *path,
    }
}

/// The name that a path ends with.
fn last_segment(path: &str) -> &str {
    path.rsplit('.').next().unwrap_or(path)
}

fn ellipsis(s: &str, n: usize) -> String {
    if s.chars().count() <= n {
        s.to_string()
    } else {
        let head: String = s.chars().take(n).collect();
        format!("{head}…[+{} chars]", s.chars().count() - n)
    }
}

/// Fit `s` in a table cell of `width`: cut with a single "…".
fn cell(s: &str, width: usize) -> String {
    if s.chars().count() <= width {
        s.to_string()
    } else {
        let head: String = s.chars().take(width - 1).collect();
        format!("{head}…")
    }
}

/// A parsed file, for finding edit sites. Sites not in the formatter's layout — a constructor
/// or field that does not start its own line, a group that does not start its line — are
/// skipped; every committed library file is in that layout.
struct Parsed<'s> {
    src: &'s str,
    toks: Tokens,
    cst: Cst,
}

/// Which kind of block a group stands in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    Top,
    Module,
    Mutual,
    Where,
}

/// A group of a block: its head declaration with the clauses after it, as whole lines.
#[derive(Clone, Copy)]
struct Group {
    head: DeclId,
    ctx: Ctx,
    start: usize,
    end: usize,
}

impl Parsed<'_> {
    fn start(&self, t: TokIx) -> usize {
        self.toks.span(t).start as usize
    }
    fn end(&self, t: TokIx) -> usize {
        self.toks.span(t).end as usize
    }
    fn text(&self, t: TokIx) -> &str {
        self.toks.text(self.src, t)
    }
    fn line_of(&self, t: TokIx) -> u32 {
        self.toks.get(t).line
    }
    /// Byte offset of the start of the line `at` lies on.
    fn line_start(&self, at: usize) -> usize {
        self.src[..at].rfind('\n').map_or(0, |i| i + 1)
    }
    /// Byte offset just past the line `at` lies on (past its newline, if any).
    fn line_end(&self, at: usize) -> usize {
        self.src[at..]
            .find('\n')
            .map_or(self.src.len(), |i| at + i + 1)
    }
    /// The whitespace before `t` on its line (its indentation when it starts the line).
    fn indent_of(&self, t: TokIx) -> String {
        let s = self.start(t);
        self.src[self.line_start(s)..s]
            .chars()
            .map(|c| if c == '\t' { '\t' } else { ' ' })
            .collect()
    }
    fn expr_range(&self, e: antt_elab::cst::ExprId) -> (usize, usize) {
        let (a, b) = self.cst.expr_toks(e);
        (self.start(a), self.end(b))
    }
    /// Whether some token of the file spells `name` (a name to insert must not).
    fn mentions(&self, name: &str) -> bool {
        (0..self.toks.len()).any(|i| self.toks.text(self.src, TokIx(i as u32)) == name)
    }
    /// `base'`, with further primes appended while some token of the file spells it.
    fn fresh(&self, base: &str) -> String {
        let mut n = format!("{base}'");
        while self.mentions(&n) {
            n.push('\'');
        }
        n
    }

    /// First and last token of a declaration.
    fn decl_toks(&self, d: DeclId) -> (TokIx, TokIx) {
        match self.cst.decl(d) {
            Decl::Fixity(f) => (f.kw, *f.names.last().unwrap_or(&f.level)),
            Decl::Sig { name, ty, .. } => (*name, self.cst.expr_toks(*ty).1),
            Decl::Def { lhs, body, wh, .. } => {
                let last = match wh {
                    Some(b) => b.items.last().map_or(b.kw, |&i| self.decl_toks(i).1),
                    None => self.cst.expr_toks(*body).1,
                };
                (self.cst.expr_toks(*lhs).0, last)
            }
            Decl::Data(dd) => {
                let last = dd.cons.items.last().map_or(dd.cons.kw, |c| match c {
                    ConDecl::Con { ty, .. } => self.cst.expr_toks(*ty).1,
                    ConDecl::Fixity(f) => *f.names.last().unwrap_or(&f.level),
                });
                (dd.kw, last)
            }
            Decl::Record(rd) => {
                let last = (rd.fields.items.last())
                    .map_or(rd.fields.kw, |item| self.cst.last_of_a_field(item));
                (rd.kw, last)
            }
            Decl::Mutual(b) => (b.kw, b.items.last().map_or(b.kw, |&i| self.decl_toks(i).1)),
            Decl::Module { kw, body, .. } => (
                *kw,
                body.items.last().map_or(body.kw, |&i| self.decl_toks(i).1),
            ),
            Decl::Use(u) => u.span_tokens(),
            Decl::Mod { kw, name } => (*kw, *name),
            Decl::Open(o) => (o.kw, o.using.close),
            Decl::Ruleset { kw, list, .. } => (*kw, self.cst.expr_toks(*list).1),
            Decl::Unfolding { kw, names } => (*kw, *names.last().unwrap_or(kw)),
            Decl::Bundle { kw, last, .. } => (*kw, *last),
            Decl::Marked { kw, inner, .. } => (*kw, self.decl_toks(*inner).1),
        }
    }

    /// The declaration under its marks (`pub` and the like), or itself.
    fn unmarked(&self, d: DeclId) -> DeclId {
        match self.cst.decl(d) {
            Decl::Marked { inner, .. } => self.unmarked(*inner),
            _ => d,
        }
    }

    /// What toggles `pub` on the declaration `d`, as the bytes to replace and the text to put there: the mark goes if
    /// `d` has it, and else it comes where it belongs, next to the declaration and under every other mark.
    fn pub_toggled(&self, mut d: DeclId) -> (usize, usize, String) {
        while let Decl::Marked { kw, mark, inner } = self.cst.decl(d) {
            if matches!(mark, Mark::Pub) {
                return (
                    self.start(*kw),
                    self.start(self.decl_toks(*inner).0),
                    String::new(),
                );
            }
            d = *inner;
        }
        let at = self.start(self.decl_toks(d).0);
        (at, at, "pub ".into())
    }

    /// Every group `a.b.{…}` of the file's `use` lines, a group inside a group after the one around it: its path as
    /// written and its items.
    fn use_groups(&self) -> Vec<(TokIx, Vec<&UseTree>)> {
        let mut work: Vec<(&UseDecl, &UseTree)> = (self.cst.file.iter().rev())
            .filter_map(|&d| match self.cst.decl(self.unmarked(d)) {
                Decl::Use(u) => Some((u, &u.tree)),
                _ => None,
            })
            .collect();
        let mut out = Vec::new();
        while let Some((line, tree)) = work.pop() {
            if let UseTree::Group { path, items, .. } = tree {
                let items: Vec<&UseTree> = items.iter().map(|i| line.item(*i)).collect();
                work.extend(items.iter().rev().map(|item| (line, *item)));
                out.push((*path, items));
            }
        }
        out
    }

    /// The `use` lines of the file: each as it stands under its marks, and the line.
    fn use_lines(&self) -> Vec<(DeclId, &UseDecl)> {
        (self.cst.file.iter())
            .filter_map(|&d| match self.cst.decl(self.unmarked(d)) {
                Decl::Use(u) => Some((d, u)),
                _ => None,
            })
            .collect()
    }

    /// Every declaration of the file at any depth (under marks, inside `mod _`, `mutual`
    /// and `where` blocks too), its marks taken off.
    fn all_decls(&self) -> Vec<DeclId> {
        fn walk(p: &Parsed<'_>, ids: &[DeclId], out: &mut Vec<DeclId>) {
            for &d in ids {
                let d = p.unmarked(d);
                out.push(d);
                match p.cst.decl(d) {
                    Decl::Module { body, .. } => walk(p, &body.items, out),
                    Decl::Mutual(b) => walk(p, &b.items, out),
                    Decl::Def { wh: Some(b), .. } => walk(p, &b.items, out),
                    _ => {}
                }
            }
        }
        let mut out = Vec::new();
        walk(self, &self.cst.file, &mut out);
        out
    }

    /// The GROUPS of every block of the file (top level, `mod _` and `mutual` bodies,
    /// `where` blocks): each non-clause declaration with the `unfolding` line and the clauses that follow
    /// it, as a byte range over whole lines. The header's lines (`use`, `mod`) and opens are left out.
    fn groups(&self) -> Vec<Group> {
        fn walk(p: &Parsed<'_>, ids: &[DeclId], ctx: Ctx, out: &mut Vec<Group>) {
            let mut mine: Vec<Group> = Vec::new();
            for &d in ids {
                let (a, b) = p.decl_toks(d);
                let (start, end) = (p.line_start(p.start(a)), p.line_end(p.end(b)));
                match p.cst.decl(p.unmarked(d)) {
                    Decl::Def { wh, .. } => {
                        if let Some(g) = mine.last_mut() {
                            g.end = end;
                        }
                        if let Some(b) = wh {
                            walk(p, &b.items, Ctx::Where, out);
                        }
                    }
                    Decl::Module { body, .. } => {
                        mine.push(Group {
                            head: d,
                            ctx,
                            start,
                            end,
                        });
                        walk(p, &body.items, Ctx::Module, out);
                    }
                    Decl::Mutual(b) => {
                        mine.push(Group {
                            head: d,
                            ctx,
                            start,
                            end,
                        });
                        walk(p, &b.items, Ctx::Mutual, out);
                    }
                    // (the line stands under its signature, and goes with it as the clauses do; first in a
                    // `mutual` block it is the block's)
                    Decl::Unfolding { .. } => {
                        if let Some(g) = mine.last_mut() {
                            g.end = end;
                        }
                    }
                    Decl::Use(_) | Decl::Mod { .. } | Decl::Open(_) => {}
                    _ => mine.push(Group {
                        head: d,
                        ctx,
                        start,
                        end,
                    }),
                }
            }
            out.extend(mine);
        }
        let mut out = Vec::new();
        walk(self, &self.cst.file, Ctx::Top, &mut out);
        // a group whose head shares a line with something before it (a block's first item on
        // the `where` line) is not a whole-line range: leave it out
        out.retain(|g| {
            let (a, _) = self.decl_toks(g.head);
            self.src[g.start..self.start(a)].trim().is_empty()
        });
        out
    }

    /// Adjacent groups of one block, in order (for swapping neighbors).
    fn group_pairs(&self) -> Vec<(Group, Group)> {
        let gs = self.groups();
        gs.windows(2)
            .filter(|w| w[0].end <= w[1].start && self.src[w[0].end..w[1].start].trim().is_empty())
            .map(|w| (w[0], w[1]))
            .collect()
    }

    fn head_name(&self, d: DeclId) -> String {
        match self.cst.decl(self.unmarked(d)) {
            Decl::Sig { name, .. } => self.text(*name).to_string(),
            Decl::Data(dd) => format!("data {}", self.text(dd.name)),
            Decl::Record(rd) => format!("record {}", self.text(rd.name)),
            Decl::Fixity(f) => format!(
                "{} {}",
                self.text(f.kw),
                f.names
                    .iter()
                    .map(|&n| self.text(n))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            Decl::Mutual(_) => "mutual".into(),
            Decl::Module { .. } => "mod _".into(),
            Decl::Def { lhs, .. } => ellipsis(
                self.src[self.expr_range(*lhs).0..self.expr_range(*lhs).1].trim(),
                40,
            ),
            Decl::Use(u) => format!("use {}", self.text(first_path(&u.tree))),
            Decl::Mod { name, .. } => format!("mod {}", self.text(*name)),
            Decl::Open(_) => "open".into(),
            Decl::Ruleset { name, .. } => format!("ruleset {}", self.text(*name)),
            Decl::Unfolding { .. } => "unfolding".into(),
            Decl::Bundle { name, .. } => format!("unfolding {}", self.text(*name)),
            Decl::Marked { .. } => unreachable!(),
        }
    }

    /// The items of the block (top level, a `mod _`, `mutual` or `where` block) that holds
    /// declaration `d`, their marks taken off.
    fn block_of(&self, d: DeclId) -> Option<Vec<DeclId>> {
        fn find(p: &Parsed<'_>, ids: &[DeclId], d: DeclId) -> Option<Vec<DeclId>> {
            let items: Vec<DeclId> = ids.iter().map(|&i| p.unmarked(i)).collect();
            if items.contains(&d) {
                return Some(items);
            }
            items.iter().find_map(|&i| match p.cst.decl(i) {
                Decl::Module { body, .. } => find(p, &body.items, d),
                Decl::Mutual(b) => find(p, &b.items, d),
                Decl::Def { wh: Some(b), .. } => find(p, &b.items, d),
                _ => None,
            })
        }
        find(self, &self.cst.file, d)
    }

    /// The clauses (`Decl::Def`) that follow signature `sig` in its block, up to the next
    /// declaration that is not a clause.
    fn clauses_of(&self, sig: DeclId) -> Vec<DeclId> {
        let Some(items) = self.block_of(sig) else {
            return Vec::new();
        };
        items
            .iter()
            .skip_while(|&&i| i != sig)
            .skip(1)
            .take_while(|&&i| matches!(self.cst.decl(i), Decl::Def { .. }))
            .copied()
            .collect()
    }
}

/// Occurrences (other than the binder itself) that the scope checker resolved to the binder at
/// bytes `bs..be` of the file.
fn bound_by(resolutions: &[Resolution], bs: usize, be: usize) -> Vec<(usize, usize)> {
    resolutions
        .iter()
        .filter(|r| {
            r.site.file == antt_elab::scope::FileId(0)
                && r.site.span.start as usize == bs
                && r.site.span.end as usize == be
                && !(r.occurrence.start as usize == bs && r.occurrence.end as usize == be)
        })
        .map(|r| (r.occurrence.start as usize, r.occurrence.end as usize))
        .collect()
}

/// One edit making every replacement in `sites` ((start, end, new text); sorted, disjoint)
/// as a single replacement from the first site to the last.
fn rename_edit(src: &str, sites: &[(usize, usize, String)]) -> (usize, usize, String) {
    let (lo, hi) = (sites[0].0, sites.last().expect("nonempty").1);
    let mut text = String::new();
    let mut at = lo;
    for (s, e, new) in sites {
        text.push_str(&src[at..*s]);
        text.push_str(new);
        at = *e;
    }
    text.push_str(&src[at..hi]);
    (lo, hi, text)
}

/// Every way `kind` can be applied to the parsed file: candidate edits (the caller picks one).
/// `resolutions` is the file's resolution table, computed on first call (the renaming kinds
/// need it).
fn candidates<'r>(
    kind: Kind,
    p: &Parsed<'_>,
    file: &Path,
    rng: &mut Rng,
    resolutions: &dyn Fn() -> &'r [Resolution],
) -> Vec<Edit> {
    let mut out = Vec::new();
    let mk = |start: usize, end: usize, text: String, site: String| Edit {
        kind,
        file: file.to_path_buf(),
        start,
        end,
        text,
        site,
        last_resort: false,
    };
    match kind {
        Kind::Comment => {
            for g in p.groups() {
                let name = p.head_name(g.head);
                let indent = p.indent_of(p.decl_toks(g.head).0);
                match rng.below(3) {
                    0 => out.push(mk(
                        g.start,
                        g.start,
                        format!("{indent}-- (oracle) a comment above\n"),
                        name,
                    )),
                    1 => out.push(mk(g.start, g.start, "\n".into(), name)),
                    _ => {
                        // a trailing comment at the end of one of the group's lines
                        let ends: Vec<usize> = p.src[g.start..g.end]
                            .match_indices('\n')
                            .map(|(i, _)| g.start + i)
                            .collect();
                        if !ends.is_empty() {
                            let nl = ends[rng.below(ends.len())];
                            out.push(mk(nl, nl, " -- (oracle) trailing".into(), name));
                        }
                    }
                }
            }
        }
        Kind::BodyParens | Kind::BodyHole | Kind::BodyRetyped => {
            for d in p.all_decls() {
                if let Decl::Def { body, .. } = p.cst.decl(d) {
                    let (a, b) = p.expr_range(*body);
                    let text = match kind {
                        Kind::BodyParens => format!("({})", &p.src[a..b]),
                        Kind::BodyHole => "?".into(),
                        _ => "Type 0".into(),
                    };
                    out.push(mk(a, b, text, p.head_name(d)));
                }
            }
        }
        Kind::BodyEta => {
            for d in p.all_decls() {
                let Decl::Sig { name, ty, .. } = p.cst.decl(d) else {
                    continue;
                };
                // a function type with an explicit first argument …
                let explicit = match p.cst.expr(*ty) {
                    Expr::Arrow { .. } => true,
                    Expr::Pi { binders, .. } => {
                        matches!(binders.first(), Some(antt_elab::cst::Binder::Typed(_)))
                    }
                    _ => false,
                };
                if !explicit {
                    continue;
                }
                // … defined by exactly one pattern-free clause `f = e`
                let clauses = p.clauses_of(d);
                let [c] = clauses.as_slice() else { continue };
                let Decl::Def { lhs, body, .. } = p.cst.decl(*c) else {
                    continue;
                };
                let bare = matches!(p.cst.expr(*lhs), Expr::Seq(items) if items.len() == 1 && matches!(items[0], Item::Name(t) if p.text(t) == p.text(*name)));
                if !bare {
                    continue;
                }
                let (a, b) = p.expr_range(*body);
                let x = p.fresh("x'oracle");
                out.push(mk(
                    a,
                    b,
                    format!("λ {x}. ({}) {x}", &p.src[a..b]),
                    p.text(*name).into(),
                ));
            }
        }
        Kind::BodyWrapped => {
            // the file's own constructors `c : T → T`, as (T, c)
            let mut endo: Vec<(&str, &str)> = Vec::new();
            for d in p.all_decls() {
                let Decl::Data(dd) = p.cst.decl(d) else {
                    continue;
                };
                let t = p.text(dd.name);
                for c in &dd.cons.items {
                    if let ConDecl::Con { names, ty, .. } = c
                        && let Expr::Arrow { dom, cod, .. } = p.cst.expr(*ty)
                    {
                        let ((a1, b1), (a2, b2)) = (p.expr_range(*dom), p.expr_range(*cod));
                        if &p.src[a1..b1] == t && &p.src[a2..b2] == t {
                            endo.push((t, p.text(names[0])));
                        }
                    }
                }
            }
            for d in p.all_decls() {
                let Decl::Sig { name, ty, .. } = p.cst.decl(d) else {
                    continue;
                };
                let mut result = *ty;
                while let Expr::Arrow { cod, .. } | Expr::Pi { cod, .. } = p.cst.expr(result) {
                    result = *cod;
                }
                let (a, b) = p.expr_range(result);
                let Some(&(_, c)) = endo.iter().find(|(t, _)| *t == &p.src[a..b]) else {
                    continue;
                };
                for (k, clause) in p.clauses_of(d).into_iter().enumerate() {
                    let Decl::Def { body, .. } = p.cst.decl(clause) else {
                        continue;
                    };
                    let (a, b) = p.expr_range(*body);
                    out.push(mk(
                        a,
                        b,
                        format!("{c} ({})", &p.src[a..b]),
                        format!("{} / clause {}", p.text(*name), k + 1),
                    ));
                }
            }
        }
        Kind::ClausesSwapped => {
            for d in p.all_decls() {
                let Decl::Sig { name, .. } = p.cst.decl(d) else {
                    continue;
                };
                // (ordinal among the clauses, body range) of each clause without a where block
                let bodies: Vec<(usize, (usize, usize))> = p
                    .clauses_of(d)
                    .iter()
                    .enumerate()
                    .filter_map(|(k, &c)| match p.cst.decl(c) {
                        Decl::Def { body, wh: None, .. } => Some((k + 1, p.expr_range(*body))),
                        _ => None,
                    })
                    .collect();
                if bodies.len() < 2 {
                    continue;
                }
                let i = rng.below(bodies.len() - 1);
                let ((k1, (a1, b1)), (k2, (a2, b2))) = (bodies[i], bodies[i + 1]);
                if p.src[a1..b1] == p.src[a2..b2] {
                    continue;
                }
                let text = format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]);
                out.push(mk(
                    a1,
                    b2,
                    text,
                    format!("{} (bodies of clauses {k1} and {k2})", p.text(*name)),
                ));
            }
        }
        Kind::TypeChanged => {
            for d in p.all_decls() {
                if let Decl::Sig { name, ty, .. } = p.cst.decl(d) {
                    let (a, b) = p.expr_range(*ty);
                    out.push(mk(a, b, "Type 0".into(), p.text(*name).into()));
                }
            }
        }
        Kind::ConstructorAdded | Kind::ConstructorRemoved | Kind::ConstructorsReordered => {
            for d in p.all_decls() {
                let Decl::Data(dd) = p.cst.decl(d) else {
                    continue;
                };
                // constructor lines as whole-line byte ranges with their written type — only
                // constructors that start their own line
                let cons: Vec<(usize, usize, &str, TokIx)> = dd
                    .cons
                    .items
                    .iter()
                    .filter_map(|c| match c {
                        ConDecl::Con { names, ty, .. }
                            if p.line_of(names[0]) != p.line_of(dd.cons.kw) =>
                        {
                            let (ta, tb) = p.expr_range(*ty);
                            Some((
                                p.line_start(p.start(names[0])),
                                p.line_end(tb),
                                &p.src[ta..tb],
                                names[0],
                            ))
                        }
                        _ => None,
                    })
                    .collect();
                let dname = format!("data {}", p.text(dd.name));
                match kind {
                    Kind::ConstructorAdded => {
                        if let Some(&(_, end, ty, first)) = cons.first() {
                            let c = p.fresh("con'oracle");
                            let line = format!("{}{c} : {ty}\n", p.indent_of(first));
                            out.push(mk(end, end, line, dname));
                        }
                    }
                    Kind::ConstructorRemoved if cons.len() >= 2 => {
                        let (a, b, _, n) = cons[rng.below(cons.len())];
                        out.push(mk(a, b, String::new(), format!("{dname} / {}", p.text(n))));
                    }
                    Kind::ConstructorsReordered if cons.len() >= 2 => {
                        let i = rng.below(cons.len() - 1);
                        let ((a1, b1, _, n1), (a2, b2, _, n2)) = (cons[i], cons[i + 1]);
                        if b1 == a2 {
                            let text = format!("{}{}", &p.src[a2..b2], &p.src[a1..b1]);
                            out.push(mk(
                                a1,
                                b2,
                                text,
                                format!("{dname} / {} ↔ {}", p.text(n1), p.text(n2)),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
        Kind::ConstructorFieldDoubled
        | Kind::ConstructorFieldsSwapped
        | Kind::ConstructorImplicitMadeExplicit => {
            for d in p.all_decls() {
                let Decl::Data(dd) = p.cst.decl(d) else {
                    continue;
                };
                for c in &dd.cons.items {
                    let ConDecl::Con { names, ty, .. } = c else {
                        continue;
                    };
                    let site = format!("data {} / {}", p.text(dd.name), p.text(names[0]));
                    // down the written type: the unnamed fields `A →`, and the first implicit binder
                    let (mut doms, mut implicit, mut at) = (Vec::new(), None, *ty);
                    loop {
                        match p.cst.expr(at) {
                            Expr::Arrow { dom, cod, .. } => {
                                doms.push(p.expr_range(*dom));
                                at = *cod;
                            }
                            Expr::Pi { binders, cod, .. } => {
                                implicit = implicit.or(binders.iter().find_map(|b| match b {
                                    antt_elab::cst::Binder::Implicit(tb) => {
                                        Some((tb.open, tb.close))
                                    }
                                    _ => None,
                                }));
                                at = *cod;
                            }
                            _ => break,
                        }
                    }
                    match kind {
                        Kind::ConstructorFieldDoubled => {
                            if let Some(&(a, b)) = doms.first() {
                                out.push(mk(a, a, format!("{} → ", &p.src[a..b]), site));
                            }
                        }
                        Kind::ConstructorFieldsSwapped => {
                            if let [(a1, b1), (a2, b2), ..] = doms[..]
                                && p.src[a1..b1] != p.src[a2..b2]
                            {
                                let text = format!(
                                    "{}{}{}",
                                    &p.src[a2..b2],
                                    &p.src[b1..a2],
                                    &p.src[a1..b1]
                                );
                                out.push(mk(a1, b2, text, site));
                            }
                        }
                        _ => {
                            if let Some((open, close)) = implicit {
                                let inner = &p.src[p.end(open)..p.start(close)];
                                out.push(mk(
                                    p.start(open),
                                    p.end(close),
                                    format!("({inner})"),
                                    site,
                                ));
                            }
                        }
                    }
                }
            }
        }
        Kind::ConstructorFieldTypesCrossed => {
            for d in p.all_decls() {
                let Decl::Data(dd) = p.cst.decl(d) else {
                    continue;
                };
                // each constructor whose written type begins with an unnamed field, with that field's range
                let firsts: Vec<(TokIx, (usize, usize))> = (dd.cons.items.iter())
                    .filter_map(|c| match c {
                        ConDecl::Con { names, ty, .. } => match p.cst.expr(*ty) {
                            Expr::Arrow { dom, .. } => Some((names[0], p.expr_range(*dom))),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect();
                for w in firsts.windows(2) {
                    let ((n1, (a1, b1)), (n2, (a2, b2))) = (w[0], w[1]);
                    if p.src[a1..b1] != p.src[a2..b2] {
                        let text =
                            format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]);
                        out.push(mk(
                            a1,
                            b2,
                            text,
                            format!("data {} / {} ↔ {}", p.text(dd.name), p.text(n1), p.text(n2)),
                        ));
                    }
                }
            }
        }
        Kind::FieldTypesSwapped => {
            for d in p.all_decls() {
                let Decl::Record(rd) = p.cst.decl(d) else {
                    continue;
                };
                let tys: Vec<(TokIx, (usize, usize))> = (rd.fields.items.iter())
                    .filter_map(|f| match f {
                        FieldDecl::Field { name, ty, .. } => Some((*name, p.expr_range(*ty))),
                        _ => None,
                    })
                    .collect();
                for w in tys.windows(2) {
                    let ((n1, (a1, b1)), (n2, (a2, b2))) = (w[0], w[1]);
                    if p.src[a1..b1] != p.src[a2..b2] {
                        let text =
                            format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]);
                        out.push(mk(
                            a1,
                            b2,
                            text,
                            format!(
                                "record {} / {} ↔ {}",
                                p.text(rd.name),
                                p.text(n1),
                                p.text(n2)
                            ),
                        ));
                    }
                }
            }
        }
        Kind::FieldRemoved => {
            for d in p.all_decls() {
                let Decl::Record(rd) = p.cst.decl(d) else {
                    continue;
                };
                // the fields that start their own line, as whole-line byte ranges
                let fields: Vec<(usize, usize, TokIx)> = (rd.fields.items.iter())
                    .filter_map(|f| match f {
                        FieldDecl::Field {
                            public,
                            name,
                            ty,
                            opened: None,
                            ..
                        } if p.line_of(*name) != p.line_of(rd.fields.kw) => Some((
                            p.line_start(p.start(public.unwrap_or(*name))),
                            p.line_end(p.expr_range(*ty).1),
                            *name,
                        )),
                        _ => None,
                    })
                    .collect();
                if fields.len() >= 2 {
                    for (start, end, name) in fields {
                        let site = format!("record {} / {}", p.text(rd.name), p.text(name));
                        out.push(mk(start, end, String::new(), site));
                    }
                }
            }
        }
        Kind::FieldAdded => {
            for d in p.all_decls() {
                let Decl::Record(rd) = p.cst.decl(d) else {
                    continue;
                };
                let fields: Vec<(TokIx, antt_elab::cst::ExprId)> = rd
                    .fields
                    .items
                    .iter()
                    .filter_map(|f| match f {
                        // (the token that begins the field's line: its `pub`, if it has one)
                        FieldDecl::Field {
                            public,
                            name,
                            ty,
                            opened: None,
                            ..
                        } if p.line_of(*name) != p.line_of(rd.fields.kw) => {
                            Some((public.unwrap_or(*name), *ty))
                        }
                        _ => None,
                    })
                    .collect();
                if let (Some(&(first, ty)), Some(&(_, last_ty))) = (fields.first(), fields.last()) {
                    let (ta, tb) = p.expr_range(ty);
                    let end = p.line_end(p.expr_range(last_ty).1);
                    let f = p.fresh("fld'oracle");
                    let line = format!("{}{f} : {}\n", p.indent_of(first), &p.src[ta..tb]);
                    out.push(mk(end, end, line, format!("record {}", p.text(rd.name))));
                }
            }
        }
        Kind::LevelParamAdded => {
            for d in p.all_decls() {
                let (name, levels) = match p.cst.decl(d) {
                    Decl::Sig { name, levels, .. } => (*name, levels),
                    Decl::Data(dd) => (dd.name, &dd.levels),
                    Decl::Record(rd) => (rd.name, &rd.levels),
                    _ => continue,
                };
                let l = p.fresh("ℓ'oracle");
                match levels {
                    Some(lp) => out.push(mk(
                        p.start(lp.close),
                        p.start(lp.close),
                        format!(" {l}"),
                        p.text(name).into(),
                    )),
                    None => out.push(mk(
                        p.end(name),
                        p.end(name),
                        format!(" {{{l}}}"),
                        p.text(name).into(),
                    )),
                }
            }
        }
        Kind::FixityChanged => {
            let mut fixities = Vec::new();
            for d in p.all_decls() {
                match p.cst.decl(d) {
                    Decl::Fixity(f) => fixities.push(f),
                    Decl::Data(dd) => {
                        fixities.extend(dd.cons.items.iter().filter_map(|c| match c {
                            ConDecl::Fixity(f) => Some(f),
                            _ => None,
                        }))
                    }
                    Decl::Record(rd) => {
                        fixities.extend(rd.fields.items.iter().filter_map(|f| match f {
                            FieldDecl::Fixity(f) => Some(f),
                            _ => None,
                        }))
                    }
                    _ => {}
                }
            }
            for f in fixities {
                let site = format!(
                    "{} {}",
                    p.text(f.kw),
                    f.names
                        .iter()
                        .map(|&n| p.text(n))
                        .collect::<Vec<_>>()
                        .join(" ")
                );
                if rng.below(2) == 0
                    && let Ok(n) = p.text(f.level).parse::<u32>()
                {
                    out.push(mk(
                        p.start(f.level),
                        p.end(f.level),
                        (n + 1).to_string(),
                        site,
                    ));
                    continue;
                }
                // infixl → infixr, infixr → infixl, infix → infixl
                let changed = match p.text(f.kw) {
                    "infixl" => "infixr",
                    _ => "infixl",
                };
                out.push(mk(p.start(f.kw), p.end(f.kw), changed.into(), site));
            }
        }
        Kind::DeclRemoved => {
            for g in p.groups() {
                if !matches!(p.cst.decl(p.unmarked(g.head)), Decl::Fixity(_)) {
                    out.push(mk(g.start, g.end, String::new(), p.head_name(g.head)));
                }
            }
        }
        Kind::PubDeclInserted | Kind::PubOperatorInserted => {
            let f = p.fresh("fresh'oracle");
            for g in p.groups().into_iter().filter(|g| matches!(g.ctx, Ctx::Top)) {
                let text = if kind == Kind::PubDeclInserted {
                    format!("pub {f} : Type 1\n{f} = Type 0\n\n")
                } else {
                    format!("infixl 6 ◌{f}◌\npub ◌{f}◌ : Type 1 → Type 1 → Type 1\na {f} b = a\n\n")
                };
                out.push(mk(
                    g.start,
                    g.start,
                    text,
                    format!("above {}", p.head_name(g.head)),
                ));
            }
        }
        Kind::HeldTextAdded => {
            // (each run of marked lines is one edit)
            let mut at = 0;
            let mut run: Option<(usize, String)> = None;
            for line in p.src.split_inclusive('\n') {
                match (line.strip_prefix(TEXT_TO_ADD), &mut run) {
                    (Some(held), Some((_, text))) => text.push_str(held),
                    (Some(held), None) => run = Some((at, held.to_string())),
                    (None, _) => {
                        if let Some((start, text)) = run.take() {
                            let site = text.lines().next().unwrap_or("").to_string();
                            out.push(mk(start, at, text, site));
                        }
                    }
                }
                at += line.len();
            }
            if let Some((start, text)) = run {
                let site = text.lines().next().unwrap_or("").to_string();
                out.push(mk(start, at, text, site));
            }
        }
        Kind::DeclInserted | Kind::ModuleBlockInserted => {
            let f = p.fresh("fresh'oracle");
            for g in p.groups() {
                if kind == Kind::ModuleBlockInserted && !matches!(g.ctx, Ctx::Top | Ctx::Module) {
                    continue;
                }
                let indent = p.indent_of(p.decl_toks(g.head).0);
                let text = if kind == Kind::DeclInserted {
                    format!("{indent}{f} : Type 1\n{indent}{f} = Type 0\n\n")
                } else {
                    format!(
                        "{indent}mod _ (x{f} : Type 0) where\n{indent}  {f} : Type 1\n{indent}  {f} = Type 0\n\n"
                    )
                };
                out.push(mk(
                    g.start,
                    g.start,
                    text,
                    format!("above {}", p.head_name(g.head)),
                ));
            }
        }
        Kind::SameSpelledDataInserted => {
            // the spellings of the file's own constructors
            let spellings: Vec<&str> = p
                .all_decls()
                .into_iter()
                .filter_map(|d| match p.cst.decl(d) {
                    Decl::Data(dd) => Some(dd),
                    _ => None,
                })
                .flat_map(|dd| {
                    dd.cons.items.iter().filter_map(|c| match c {
                        ConDecl::Con { names, .. } => Some(p.text(names[0])),
                        _ => None,
                    })
                })
                .collect();
            if !spellings.is_empty() {
                let d = p.fresh("D'oracle");
                for g in p.groups() {
                    if !matches!(g.ctx, Ctx::Top | Ctx::Module) {
                        continue;
                    }
                    let c = spellings[rng.below(spellings.len())];
                    let indent = p.indent_of(p.decl_toks(g.head).0);
                    out.push(mk(
                        g.start,
                        g.start,
                        format!("{indent}data {d} : Type 0 where\n{indent}  {c} : {d}\n\n"),
                        format!("above {} (constructor {c})", p.head_name(g.head)),
                    ));
                }
            }
        }
        Kind::PubSameSpelledDataInserted => {
            // the spellings of the constructors of the file's `pub` data types, which stand at the top level
            let marked_pub = |mut d: DeclId| {
                while let Decl::Marked { mark, inner, .. } = p.cst.decl(d) {
                    if matches!(mark, Mark::Pub) {
                        return true;
                    }
                    d = *inner;
                }
                false
            };
            let spellings: Vec<&str> = (p.cst.file.iter())
                .filter(|&&d| marked_pub(d))
                .filter_map(|&d| match p.cst.decl(p.unmarked(d)) {
                    Decl::Data(dd) => Some(dd),
                    _ => None,
                })
                .flat_map(|dd| {
                    dd.cons.items.iter().filter_map(|c| match c {
                        ConDecl::Con { names, .. } => Some(p.text(names[0])),
                        _ => None,
                    })
                })
                .collect();
            let d = p.fresh("D'oracle");
            // (every spelling at the first group, so that a run over every edit meets each; one drawn at each other group)
            for (k, g) in (p.groups().into_iter().filter(|g| matches!(g.ctx, Ctx::Top))).enumerate()
            {
                let drawn = match (k, spellings.len()) {
                    (_, 0) => Vec::new(),
                    (0, _) => spellings.clone(),
                    (_, n) => vec![spellings[rng.below(n)]],
                };
                for c in drawn {
                    out.push(mk(
                        g.start,
                        g.start,
                        format!("pub data {d} : Type 0 where\n  {c} : {d}\n\n"),
                        format!("above {} (constructor {c})", p.head_name(g.head)),
                    ));
                }
            }
        }
        Kind::DeclsReordered | Kind::ComparableDefsReordered => {
            // the written type and the name of a group that is a definition
            let definition = |g: Group| match p.cst.decl(p.unmarked(g.head)) {
                Decl::Sig { name, ty, .. } => {
                    let (a, b) = p.expr_range(*ty);
                    Some((&p.src[a..b], p.text(*name)))
                }
                _ => None,
            };
            for (g1, g2) in p.group_pairs() {
                let text = format!(
                    "{}{}{}",
                    &p.src[g2.start..g2.end],
                    &p.src[g1.end..g2.start],
                    &p.src[g1.start..g1.end]
                );
                let named_below = |n: &str| {
                    (0..p.toks.len())
                        .map(|i| TokIx(i as u32))
                        .any(|t| p.start(t) >= g2.end && p.text(t) == n)
                };
                let comparable = || {
                    matches!(
                        (definition(g1), definition(g2)),
                        (Some((t1, n1)), Some((t2, n2))) if t1 == t2 && named_below(n1) && named_below(n2)
                    )
                };
                if kind == Kind::DeclsReordered || comparable() {
                    out.push(mk(
                        g1.start,
                        g2.end,
                        text,
                        format!("{} ↔ {}", p.head_name(g1.head), p.head_name(g2.head)),
                    ));
                }
            }
        }
        Kind::PubToggled => {
            for g in p.groups() {
                // (a `where`-bound function takes no mark: the edit would only stop the file at the parser)
                if !matches!(g.ctx, Ctx::Where)
                    && matches!(
                        p.cst.decl(p.unmarked(g.head)),
