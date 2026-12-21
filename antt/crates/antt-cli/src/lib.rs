// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt` — check a file of definitions, in the surface language (`.antt`, `antt-elab`) or the
//! textual core format (`.core.antt`, `antt-text`; the extension alone decides), optionally
//! print a definition's normal form or type. All kernel work runs on the kernel's large stack.
//!
//! ```text
//! antt check FILE            check every definition in FILE, in order (a surface file: per
//!                            declaration, reporting each one not admitted and every hole's goal)
//! antt check --timings FILE  … and print per-item admission time and what its check read (TSV;
//!                            a core file — a surface file's per-declaration cost is in `report`)
//! antt check -j N FILE       … checking a core file on up to N threads, the calling thread
//!                            being one: the others are started only when more items are ready
//!                            than threads are busy and the file's checking so far pays for
//!                            them (default N: the available parallelism, at most 8) — the
//!                            verdict and every line printed except times and --timings' last
//!                            line are the same for every N (docs/parallelism.md); print, nf
//!                            and type take -j too. A surface file's own elaboration takes one
//!                            thread
//! antt check -j N FILE|DIR   … and from -j 2 on with up to N modules (a library's; those a
//!                            surface file's imports reach) elaborated side by side, on
//!                            threads
//! antt check --step-limit N FILE
//!                            … each item's check (and an `nf`) refused past N kernel steps
//!                            instead of the default;
//!                            print, nf, type, report and info take it too
//! antt check --memory-limit SIZE FILE|DIR
//!                            … each item's check (and an `nf`) refused once its values take
//!                            more than SIZE of memory instead of the default, 8GiB. SIZE is a
//!                            whole number with its unit, MiB or GiB: 16GiB, 512MiB;
//!                            print, nf, type
//!                            and report take it too
//! antt … --process-memory SIZE
//!                            … the process ends, with one line and exit status 3, once it holds
//!                            more than SIZE of memory all told, instead of the default, nine
//!                            tenths of the machine's or the container's (crates/antt-meter);
//!                            every command takes it
//! antt check --arena-nodes N FILE|DIR
//!                            … each session's term arena reserves room for N term nodes (and
//!                            the other tables in proportion) instead of the default — 2²⁹, or
//!                            under an address-space limit (ulimit -v, a sandbox) what fits in
//!                            a quarter of it; it is ADDRESS SPACE, committed only as used
//!                            (except the three interner indexes, ≈0.6 GiB at 2²⁹, committed
//!                            when the session opens), so the one reason to set it is a library
//!                            larger than what the default leaves room for (about 500 million
//!                            nodes with no address-space limit; the arena-full message tells
//!                            you when); print,
//!                            nf, type and report take it too (docs/parallelism.md "The session
//!                            arena")
//! antt check --no-cache FILE|DIR
//!                            … reading and writing nothing in the cache directory: everything is
//!                            elaborated and checked in this run. Without the flag what the cache
//!                            holds of unchanged text is taken ON TRUST, neither elaborated nor
//!                            checked again (docs/packaging.md §4.3a); nf, type, report and info
//!                            take it too
//! antt check --allow-holes FILE|DIR
//!                            … a surface declaration whose signature checks but whose body has
//!                            holes is admitted BY ITS SIGNATURE, as a definition with no body,
//!                            so that what uses it is still checked (it keeps status has-holes;
//!                            the verdict is at best "accepted:with-holes", exit 0); so is a
//!                            definition that is refused, which stays refused; report
//!                            takes it too (docs/elaborator/s5-metavariables.md §5.7)
//! antt check --no-advice FILE
//!                            … with no further runs for advice on FILE, and nothing of FILE
//!                            read from the cache or written to it; report takes it too
//! antt check --allow-axioms NAME,… FILE|DIR
//!                            … with the named axioms accepted, beside those that the project
//!                            file lists under "axioms"; what declares or rests on another is
//!                            refused; report takes it too
//! antt check --allow-native-ext EXT,… FILE|DIR
//!                            … with the named native extensions enabled (Rust implementations of
//!                            chosen types, compiled in: `--help` lists them; each one's
//!                            requirements must be named too). What an enabled one computes
//!                            is trusted, not checked; print, nf, type, report, info and tokens
//!                            take it too
//! antt print FILE            check FILE, then print what the kernel holds of it, in the core text format: each item's type and term as they were
//!                            admitted, nothing unfolded. Of a surface file: the items that its own declarations were elaborated to
//! antt print FILE NAME       … only what the kernel holds for the declaration NAME: its item, the items named after it that it
//!                            mentions (`NAME.@…`), and the proposition symbols that those mention
//! antt print --standalone FILE [NAME]
//!                            … and before it everything that it mentions, at any remove, so that what is printed is a core file that checks by
//!                            itself, unless it rests on a native extension, which `antt check` does not use in a core file
//! antt nf FILE NAME          check FILE, then print NAME's β-normal form (abstract definitions unfold too, whoever may unfold
//!                            them in a proof; it is a look, and judges nothing). In a surface file a proof, such as one of
//!                            `m ≤ n`, is not computed
//! antt nf --proofs FILE NAME … with the proofs computed too
//! antt nf --whole FILE NAME  … however long it is: without this, of a surface file's normal form over 1 MiB, counting what a
//!                            print leaves out, only a beginning is printed
//! antt nf --shared FILE NAME … as the text of a module, in definitions that keep the sharing that the value has
//!                            in memory: for closed first-order data too large to print as a tree
//!                            (surface files; docs/slow-checks/4-long-run.md)
//! antt type FILE NAME        check FILE, then print NAME's type (a surface file: with its signature's braces, `{x : A} →`)
//! antt fmt FILE…             rewrite surface-language files in the canonical layout
//! antt fmt --check FILE…     … or only list the files that are not in it (exit 1 if any)
//! antt fmt --stdout FILE     … or print the canonical form of one file
//! antt fmt --turn-imports FILE…  … rewrite the imports as `from M use a`, and `module` as `mod`
//! antt lsp [--stdio]         serve the Language Server Protocol on stdin/stdout (docs/tooling.md)
//! antt info FILE:LINE:COL    what the editor would show at that position (1-based; --json for a program),
//!                            and what antt filled in for a `_` or an omitted implicit argument there
//! antt info FILE:LINE:COL-LINE:COL
//!                            the type of the term that stands in that stretch, up to but not including the second position
//! antt info FILE             the same for every `_` and omitted implicit argument of the file (docs/tooling.md)
//! antt tokens FILE           as JSON, what `antt info` shows at each token that the editor colors (docs/tooling.md)
//! antt report FILE.antt      the check of a surface file as one JSON document (docs/elaborator s7 §7.1)
//! antt report DIR            what `antt check DIR` checks, in the same way and with the same exit status, as one JSON document (docs/tooling.md);
//!                            it takes -j as `antt check DIR` does; with --declared it also lists the names that each module under DIR declares
//! antt interface DIR FILE
//!                            check the modules at DIR, and write what they show into FILE (docs/tooling.md)
//! antt print --json FILE.oantt…|FILE.iantt…|DIR…
//!                            modules' checked files, out of the cache, as JSON: one line for each file, or for each part of an interface (docs/tooling.md); it takes -j
//! antt help                  this text, with the native extensions this build offers listed
//!                            under their flag (also --help, -h; stdout, exit 0)
//! antt COMMAND --help        that command's own help, a line for each of its flags (or -h; either may stand anywhere
//!                            after COMMAND, or before it; also antt help COMMAND; stdout, exit 0)
//! ```
//! Except for lsp, a command's flags may stand anywhere among its arguments.
//!
//! Exit status: 0 on success (under `--allow-holes` also when the only
//! declarations not admitted are holed ones standing in by their signatures). 1: REFUSED: something
//! in the text is rejected (the error kind is printed in brackets, as fixtures write it; `info`
//! instead reports the rejection as a diagnostic and exits 0). 2: CALLED INCORRECTLY: usage or I/O
//! errors, a file that is no module of a library. 3: COULD NOT TELL: nothing is refused, and a limit
//! was met (the machine's memory, `--process-memory`, the term arena, the stack, `--step-limit`,
//! `--memory-limit`; also where the process's limits refuse the address space that antt needs, and
//! where the file checked and a limit kept `nf`, `type` or `print` from printing what was asked
//! for), or only a bug in antt rejected anything, or the system refused the process memory where it
//! could not go on without it.

#![forbid(unsafe_code)]
// (what a command prints goes through [`Out`], and what it says on standard error through [`say`], but for the line of [`progress`])
#![deny(clippy::print_stdout, clippy::print_stderr, clippy::dbg_macro)]

use std::process::ExitCode;

use antt_elab::report::{AXIOM_NOT_ACCEPTED, REPORT_BUGS_TO, keys_sorted};
use antt_elab::session::kernel::{self, Chosen};
use antt_elab::session::{AcceptedAxioms, CheckOptions, Enablers, enabled_by};
use antt_terms::native::{NativeRegistry, NativeSet};

/// The usage text, with the native extensions this build offers listed under their flag.
fn usage_text(registry: NativeRegistry) -> String {
    let mut s = String::from(
        "usage: antt check [--timings] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--allow-holes] [--goals] [--no-advice] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE|DIR | antt print [--standalone] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE [NAME] | antt print FILE.oantt | antt print --json [-j N] FILE.oantt…|FILE.iantt…|DIR… | antt print FILE.decls.oantt\n       \
         antt nf [--shared] [--whole] [--proofs] [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE NAME | antt type [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE NAME\n       \
         antt fmt [--check | --stdout] [--turn-imports] FILE… | antt lsp [--stdio] | antt info [--json] [--no-cache] [--step-limit N] [--allow-native-ext EXT,…] FILE[:LINE:COL[-LINE:COL]] | antt tokens [--no-cache] [--step-limit N] [--type-limit BYTES] [--allow-native-ext EXT,…] FILE | antt report [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [--allow-holes] [--no-advice] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] FILE.antt | antt report [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--declared] [--allow-holes] [--allow-axioms NAME,…] [--interfaces] [--recheck-links DIR] [--no-cache] [--allow-native-ext EXT,…] DIR\n       \
         antt interface [--step-limit N] [--memory-limit SIZE] [--arena-nodes N] [-j N] [--allow-axioms NAME,…] [--allow-native-ext EXT,…] DIR FILE\n       \
         antt help [COMMAND] | antt COMMAND --help | antt --version\n\
         Except for lsp, a command's flags may stand anywhere among its arguments, each at most once.\n\
         progress: while check, print, nf, type, info, report or interface runs, a terminal on standard error shows one line with the step's seconds, what antt is doing and any count of modules done. antt erases it before the results. TERM=dumb turns it off.\n\
         the cache: an imported (or project) module whose checked artifact in the cache is still valid is admitted on the verdicts\n\
         recorded there, neither elaborated nor checked by the kernel in this run, and so is any unchanged declaration group installed from the cache's records (the\n\
         checked file's own, or a re-elaborated module's). So the INTEGRITY of the cache directory (artifacts and record packs: nobody but antt wrote them) is part of what the verdict rests on; the summary line and `antt report`'s \"trust\" say what was taken so.\n\
         --no-cache: antt uses no cache directory: it reads and writes nothing there, and elaborates and checks everything in this run.\n\
         the cache directory: $ANTT_CACHE_DIR if it is an absolute path, else $XDG_CACHE_HOME/antt, else ~/.cache/antt. Any number of antt processes may use one directory at the same time: every file that holds results is written\n\
         whole under a temporary name and then renamed into place, and carries checksums, against which whatever a process uses of the file is checked first, so a process never uses a half-written or damaged file (it redoes the work that file would have saved). So parallel checks, agents working side by side, and several containers that mount the one directory can all use it, and nothing needs setting to allow it. They save each other work only if they run the same antt executable or copies of it (antt goes by the build id the linker wrote into the file). Different executables sharing a directory get right results but save nothing: each ignores what the other wrote and replaces it with its own, so each redoes its work after the other has run; give each its own directory with $ANTT_CACHE_DIR. Do not copy the directory to give each process of one executable its own: a copy gains nothing and takes that much more disk. A file in the directory is named after its\n\
         module, <library>.<module>.oantt (a module whose name has over 128 bytes: long/<sha256 of its name>.oantt), wherever the module's source lies, so a copy of a project at another path finds what was cached for the first. The directory holds one file a module (and a second, in the folder without-holes, if runs with and without --allow-holes make different files): two trees whose texts of a module differ each redo that module, and what rests on it, after the other has run; give each its own directory. Whoever can write to the directory is taken at their word about what each\n\
         source file elaborates to (the kernel items antt builds from its text) and about whether that is well typed (with --no-cache nothing is taken from the directory). So share a directory only among users (or agents) whose results you would accept without checking them yourself.\n\
         verdicts: `antt report`'s \"verdict\" is accepted | accepted:with-axioms | accepted:with-holes | rejected:user | rejected:elaborator-bug | out-of-memory | out-of-stack | memory-limit | step-limit | body-not-handed | no-module. accepted:with-axioms means that nothing is refused or has a hole, and that what was checked declares an axiom (`axiom f : T`, a name with a type and no definition, which nothing proves) or rests on one: `antt check` ends with a line for each such axiom, and the report lists them under \"axioms\". Each must be named in the project file's list \"axioms\" or by --allow-axioms, or the verdict is rejected:user. An imported module's axiom that nothing checked rests on does not count; the report has it under \"axioms_reached\". In a check of a whole project, the axioms of a dependency outside the project's folder count only where the project's own libraries rest on them. rejected:elaborator-bug means that, apart from refusals at a limit (below), the only errors were internal errors in antt (error kind Internal) and no other declaration has an error, hole or undetermined implicit of its own: that is a bug in antt, not a mistake in the file, so nothing in the file needs correcting because of it (an edit may still work around the bug until it is fixed); report it to REPORT_BUGS_TO. `antt check` prints a line saying the same. out-of-memory, out-of-stack, memory-limit and step-limit mean that nothing was found wrong, and that some declaration could not be checked within a limit, or needs a module that has no checked file because its check nearly met one: this run's memory (the term arena's or the machine's), the checking thread's stack, what one task may hold (--memory-limit), the steps that one task may take (--step-limit); where several were met, the first of these. They say nothing about the text but that checking it takes more. body-not-handed means that nothing was found wrong, and that a declaration has to unfold a definition whose body an interface file leaves out (--interfaces, --recheck-links). To check that declaration, give antt the library's sources in place of that file. no-module means that the file is no module of a library, so nothing of it was checked; of a project, that a library (exit status 2) or a file (1) was not checked and nothing else is refused. exit status: 0 accepted (also with axioms; with holes, under --allow-holes); 1 refused: rejected:user; 2 called incorrectly: usage, a file that cannot be read, no-module; 3 could not tell: the four limits' verdicts, body-not-handed and rejected:elaborator-bug. About no-module: antt checks a file only under an antt-project.json, in its folder or above, that reaches a library whose src holds it. For a scratch file, put one beside it that holds {\"name\": \"scratch\", \"src\": \".\"}\n\
         --type-limit BYTES: the most bytes of one hover type that antt tokens gives (4096 or more; without it a type is given whole, up to 16 MiB); it shapes the size of the answer and nothing else.\n\
         --step-limit N, --memory-limit SIZE: the most kernel steps one task may take (default 50000000; a number over 10^16 counts as 10^16) and the most memory its values may take (default 8GiB); a task is one item's check, one declaration's elaboration, the check of its written clauses, one call of a tactic, or one normal form (a call runs while the elaboration's values are still held),\n\
         a step is a term node evaluated, a definition unfolded, a rule applied, a comparison taken up, a value node read back, or a node or binder that the elaborator takes up or its substitution visits,\n\
         and a task that goes past either limit is refused with [ResourceLimit] (but a declaration whose fault antt had found, and was putting into words when the limit came, is refused with that fault's kind). Each step of the limit also allows 32 parts of very large terms (arguments on one head, dimensions or faces of one extension type, definitions of one chain in which each unfolds to the next, fields or parameters of one record or data type, levels of one reference, entries of one context beneath which something is left to be filled in) to be copied or read again, work that steps do not count; a task past that is refused the same way, and --step-limit raises both. In an item's check, values past the first 512 MiB count as steps too. SIZE is a whole number with its unit, MiB or GiB: 16GiB, 512MiB. N threads (-j N) can hold N tasks' values at once. The cache stays on under both:\n\
         a cached module states the two limits it was checked under, and the room of the term arena (--arena-nodes), and a run uses it when it has that step limit and at least that memory and room (that very memory, if the module's check met it): so the first run under another step limit checks again all that it imports. When one of the two limits is not the default, `antt check` says so on its summary line and `antt report` under \"trust\"; a rejected core file, a file that does not parse or is no module of its library, `nf`, `type` and `print` do not\n\
         --process-memory SIZE (every command takes it): the most memory that the process may hold, all told (default: nine tenths of the machine's memory, or of the container's). antt looks at least once a second, and every 10 ms near SIZE. Past SIZE it says so in one line and ends at once with exit status 3: no verdict, no report, nothing more saved. SIZE limits the whole run, not any one declaration, so the cache does not record it: a run over the cache holds less, and can pass where --no-cache is stopped. On Linux only\n\
         -j N: up to N threads at work (default: the CPUs available, at most 8). They share the kernel's check of a core file's items (.core.antt); `antt check DIR` also reads cached files ahead on as many. What is said here of `antt check DIR` holds of `antt report DIR`.\n\
         From -j 2 on `antt check DIR` also elaborates up to N modules of the project side by side, on threads; `antt check FILE`, nf, type and print do the same with the modules that FILE's imports reach. Each thread has --memory-limit to itself for a task, and up to as much again for each tactic's call that runs inside it. When some of the N are idle, they check the bodies of a long file's abstract definitions.\n\
         Verdicts and printed lines do not depend on N, except times, `antt report DIR`'s \"arena\", --timings' last line, the counts of what was opened of the cache, and a run in which the term arena fills (it takes an arena far below the default): that can end with another exit status than at -j 1, at another module and with other lines, and -j N can be refused where -j 1 passes (docs/parallelism.md, \"The exceptions\"). (docs/parallelism.md, \"Known edges\", lists three rarer differences, each met only at a memory or stack limit or where a folder of the cache cannot be written.)\n\
         --arena-nodes N: room for N term nodes per session (default 536870912, about 27 GiB of address space, used only as needed — or, under an\n\
         address-space limit, what fits a quarter of it): set it for a project larger than the default leaves room for (the arena-full message tells you when; `antt check DIR` checks all of a project's libraries in one session, or, with DIR a library's source root, that library and what it reaches)\n\
         native extensions, for --allow-native-ext EXT,… (comma-separated; an extension's requirements must be named with it;\n\
         what an enabled extension computes is trusted, not checked, and `antt report`'s \"trust\" lists it;\n\
         a project file enables them for every command on its modules, and for `antt lsp`, by \"native-extensions\": [\"EXT\", …] at its top):",
    );
    s = s.replace("REPORT_BUGS_TO", REPORT_BUGS_TO);
    // one line per extension: its name, its summary, what it requires
    let names = registry.names();
    if names.is_empty() {
        s.push_str("\n  (none in this build)");
    }
    for (_, e) in names.into_iter().filter_map(|name| registry.get(name)) {
        s.push_str(&format!("\n  {:<6} {}", e.name(), e.summary()));
        if !e.requires().is_empty() {
            s.push_str(&format!(" (requires {})", e.requires().join(", ")));
        }
    }
    s
}

/// A usage error: the text on stderr, exit 2.
fn usage(registry: NativeRegistry) -> ExitCode {
    say(format_args!("{}", usage_text(registry)));
    ExitCode::from(2)
}

/// What each command does, in a line, for its own help ([`help_for`]).
const COMMANDS: [(&str, &str); 10] = [
    (
        "check",
        "checks every declaration of FILE, or of the project or library at DIR; prints each one that is not admitted, and FILE's holes with their goals (of DIR it counts them)",
    ),
    (
        "print",
        "checks FILE, then prints its declarations, or NAME alone, as the kernel holds them: core text, nothing unfolded; lists a cached file (.oantt), or gives it or an interface (.iantt) as JSON",
    ),
    (
        "nf",
        "checks FILE, then prints NAME's normal form, with proofs left as written; abstract definitions unfold too, so it shows the value, and says nothing of what a proof may unfold",
    ),
    (
        "type",
        "checks FILE, then prints NAME's declared type, where `{x : A} →` is an implicit argument: a call gives it as `{x = …}` or leaves it out",
    ),
    (
        "fmt",
        "rewrites surface files in the canonical layout, 100 columns wide; it reads operators' fixities off the modules that a file's `use` lines name, and checks nothing",
    ),
    (
        "lsp",
        "serves the Language Server Protocol on standard input and output (docs/tooling.md)",
    ),
    (
        "info",
        "says what an editor would show at FILE:LINE:COL (both from 1), what antt filled in there or in all of FILE, or, at FILE:LINE:COL-LINE:COL, the type of the term in that stretch",
    ),
    (
        "tokens",
        "gives as JSON what `antt info` shows at each token that an editor colors",
    ),
    (
        "report",
        "gives the check of a surface file as one JSON document, with each declaration's cost; or the check of the project or library at DIR, with all that `antt check DIR` counts",
    ),
    (
        "interface",
        "checks the modules at DIR, then writes into FILE what they show, and into FILE.record what it read, checked and wrote; it takes interfaces on trust (docs/tooling.md)",
    ),
];

/// What each flag does, in a line, for a command's own help ([`help_for`]). The usage text has the defaults, and more on some of them.
const FLAGS: [(&str, &str); 25] = [
    (
        "--interfaces",
        "takes the project's interfaces on trust: interfaces that are not of one build can prove ⊥ together",
    ),
    (
        "--recheck-links",
        "takes the project's interfaces only if the records in DIR, one for each step, show them to be of one build",
    ),
    (
        "--timings",
        "for a core file (.core.antt): prints each item's admission time and what its check read, as a table, in place of the line of success",
    ),
    (
        "--step-limit",
        "the most kernel steps that one task may take; a task past it is refused with ResourceLimit",
    ),
    (
        "--memory-limit",
        "the most memory that one task's values may take, as 16GiB or 512MiB; a task past it is refused with ResourceLimit",
    ),
    (
        "--arena-nodes",
        "room for N term nodes per session; needed only for a project too large for the default, and the arena-full message says when",
    ),
    (
        "-j",
        "up to N threads; where surface modules are elaborated, from 2 on up to N of them side by side, and a long file's proofs when some of the N are idle",
    ),
    (
        "--allow-holes",
        "a definition whose signature is a type, and which has holes in its body or is refused, is admitted by its signature, so what uses it is still checked; a refused one stays refused",
    ),
    (
        "--goals",
        "prints the goals of the modules under DIR, which are otherwise only counted; a check of FILE always prints its own",
    ),
    (
        "--no-advice",
        "for a FILE with many refusals: skips the further runs that add advice; verdicts, kinds and places are the same; all of FILE is elaborated again, since the cache is not used for it",
    ),
    (
        "--allow-axioms",
        "accepts the named axioms, each by its whole name, beside those that the project file lists under \"axioms\"; what declares or rests on another axiom is refused",
    ),
    (
        "--no-cache",
        "reads and writes nothing in the cache, and checks everything in this run; without it, what the cache holds of unchanged text is trusted",
    ),
    (
        "--allow-native-ext",
        "enables the named native extensions; what one computes is trusted, not checked. `antt help` says what each is. This build has:",
    ),
    (
        "--shared",
        "prints the normal form as the text of a module, in definitions that keep the sharing that the value has in memory (surface files)",
    ),
    (
        "--whole",
        "prints the normal form however long it is; else, past 1 MiB (counting what a print leaves out), only a beginning is printed, with exit status 3 (surface files)",
    ),
    (
        "--proofs",
        "also computes the proofs in a surface file's normal form, whose calls are otherwise left as written; a computed proof can be very long (`--shared` always computes them)",
    ),
    (
        "--standalone",
        "also prints, first, everything that the printed items mention, directly or indirectly: a core file (.core.antt) that checks by itself, unless it rests on a native extension",
    ),
    (
        "--declared",
        "also lists the names that each module under DIR declares; this parses every text, even a cached one",
    ),
    (
        "--check",
        "only lists the files that are not in the canonical layout; exit status 1 if there are any",
    ),
    (
        "--stdout",
        "prints the canonical form of one file, and rewrites nothing",
    ),
    (
        "--turn-imports",
        "rewrites `use M.{a}` as `from M use a`, and so on, and `module` as `mod`; a file that is not in the canonical layout is changed in those lines alone",
    ),
    (
        "--stdio",
        "accepted, and means nothing: standard input and output are the only transport",
    ),
    ("--json", "the answer as JSON, for a program"),
    (
        "--type-limit",
        "the most bytes of one hover type that is given (4096 or more); it shapes the size of the answer and nothing else",
    ),
    (
        "--process-memory",
        "the most memory that the whole run may hold; past it antt says so in one line and ends with exit status 3 (Linux only)",
    ),
];

/// The synopses of `cmd` in `usage`, the usage text, each without its "antt ": the text's first lines, down to `antt help`'s, hold every
/// command's, parted by " | antt ". (Not by every bar: `fmt [--check | --stdout]` has one of its own.)
fn synopses<'u>(usage: &'u str, cmd: &str) -> Vec<&'u str> {
    (usage.lines())
        .map(|line| line.trim_start_matches("usage:").trim())
        .take_while(|line| !line.starts_with("antt help"))
        .flat_map(|line| line.split(" | antt "))
        .map(|one| one.strip_prefix("antt ").unwrap_or(one))
        .filter(|one| one.split(' ').next() == Some(cmd))
        .collect()
}

/// The flags that `synopsis` names, each as it is spelled there, with its argument: "--step-limit N".
fn flags_of(synopsis: &str) -> Vec<String> {
    let words: Vec<&str> = synopsis.split(' ').collect();
    let mut flags = Vec::new();
    for (n, word) in words.iter().enumerate() {
        let flag = word.trim_start_matches('[');
        if !flag.starts_with('-') {
            continue;
        }
        flags.push(match (flag.strip_suffix(']'), words.get(n + 1)) {
            (Some(alone), _) => alone.to_string(),
            (None, Some(argument)) if argument.ends_with(']') && !argument.starts_with('-') => {
                format!("{flag} {}", argument.trim_end_matches(']'))
            }
            (None, _) => flag.to_string(),
        });
    }
    flags
}

/// `cmd`'s own help: its synopses as the usage text has them, what it does, and a line for each flag that they name. `None`: antt has no
/// such command. No line passes 200 bytes, since many readers cut longer ones; the usage text has lines of over 1,600.
fn help_for(cmd: &str, registry: NativeRegistry) -> Option<String> {
    let (_, does) = COMMANDS.iter().find(|(name, _)| *name == cmd)?;
    let usage = usage_text(registry);
    let synopses = synopses(&usage, cmd);
    let mut help = String::new();
    for (n, one) in synopses.iter().enumerate() {
        // (a long one goes on two lines)
        let long = one
            .match_indices(" [")
            .find(|it| it.0 > 100 && one.len() > 180);
        let (first, rest) = one.split_at(long.map_or(one.len(), |it| it.0));
        help += &format!("{} antt {first}\n", ["usage:", "      "][n.min(1)]);
        if !rest.is_empty() {
            help += &format!("           {rest}\n");
        }
    }
    help += &format!("{does}\n");
    // (`--process-memory`: every command takes it, and no synopsis names it)
    let mut flags: Vec<String> = synopses.iter().flat_map(|one| flags_of(one)).collect();
    flags.push("--process-memory SIZE".to_string());
    for (n, flag) in flags.iter().enumerate() {
        // (were two synopses of a command to name a flag, it is told once)
        if flags[..n].contains(flag) {
            continue;
        }
        let name = flag.split(' ').next().unwrap_or_default();
        let what = FLAGS
            .iter()
            .find(|(f, _)| *f == name)
            .map_or("", |(_, what)| what);
        help += &format!("  {flag}: {what}");
        // (as at `usage_text`: a help text for this flag shows all the names)
        if name == "--allow-native-ext" {
            let names = registry.names();
            help += &match names.is_empty() {
                true => " none".to_string(),
                false => format!(" {}", names.join(", ")),
            };
        }
        help.push('\n');
    }
    if ["check", "print", "nf", "type", "report", "interface"].contains(&cmd) {
        help += "exit status: 0 accepted; 1 refused; 2 called incorrectly; 3 could not tell: a limit was met, or only a bug in antt refused anything\n";
    }
    if ["print", "nf", "type"].contains(&cmd) {
        help += "here 0 says only that it was printed: `antt check` says whether the file is accepted\n";
    }
    help += "`antt help` has every command, every default, and the rules of the cache, the limits and the verdicts at length";
    Some(help)
}

/// What `antt report` takes, in a line of usage.
const REPORT_TAKES: &str = "[flags] FILE.antt|DIR";

/// A command that was given a flag that it does not take, or too few arguments or too many: what is wrong, then its own line of usage, on stderr;
/// exit 2. An argument that begins with a dash is what is wrong, and is named: a flag that the command does not take, or one given twice.
/// (The whole usage text is long, and says nothing of what was wrong.)
fn miscalled(cmd: &str, given: &[String]) -> ExitCode {
    let (takes, line) = match cmd {
        "check" => ("one FILE or DIR", "[flags] FILE|DIR"),
        "nf" | "type" => ("a FILE and a NAME", "[flags] FILE NAME"),
        "print" => ("a FILE and perhaps a NAME", "[flags] FILE [NAME]"),
        "info" => (
            "one FILE, FILE:LINE:COL or FILE:LINE:COL-LINE:COL",
            "[flags] FILE[:LINE:COL[-LINE:COL]]",
        ),
        "report" => ("one FILE or DIR", REPORT_TAKES),
        "interface" => ("a DIR and the FILE to write", "[flags] DIR FILE"),
        "fmt" => (
            "one or more FILEs, or exactly one with --stdout",
            "[--check | --stdout] FILE…",
        ),
        _ => ("one FILE", "[flags] FILE"),
    };
    // (two dashes first: a NAME may begin with one)
    let flag = (given.iter().find(|a| a.starts_with("--")))
        .or_else(|| given.iter().find(|a| a.starts_with('-')));
    match (flag, given) {
        (Some(flag), _) => say(format_args!(
            "antt: `{flag}` is not a flag that `antt {cmd}` takes (or it was given twice)"
        )),
        (None, []) => say(format_args!(
            "antt: `antt {cmd}` takes {takes}, and none was given"
        )),
        (None, [one]) => say(format_args!(
            "antt: `antt {cmd}` takes {takes}, and `{one}` alone was given"
        )),
        (None, many) => {
            let (shown, more) = (
                &many[..many.len().min(3)],
                if many.len() > 3 { " …" } else { "" },
            );
            say(format_args!(
                "antt: `antt {cmd}` takes {takes}, and {} arguments were given: {}{more}",
                many.len(),
                shown.join(" ")
            ));
        }
    }
    say(format_args!(
        "usage: antt {cmd} {line} (`antt {cmd} --help` says what each flag does)"
    ));
    ExitCode::from(2)
}

/// What `antt fmt` does with each file's canonical form.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FmtMode {
    /// rewrite the file in place
    Write,
    /// list files that are not already canonical
    Check,
    /// print the one file's canonical form
    Stdout,
}

/// `antt fmt`: the surface language's canonical layout (`antt_elab::fmt`). A file that cannot be
/// read or is refused (it is a core file, its project file is refused, it does not parse, may use an operator whose declaration cannot be read, is nested deeper than the thread's `stack` budget lets the
/// parser read or the formatter follow, or would have a line indented past
/// `antt_elab::fmt::MAX_INDENT`; under `--turn-imports`, it does not parse, or a block would move) is reported and left alone, and the remaining files are still
/// processed; the exit status is 2 if any file could not be read or written, else 1 if any is refused, other
/// than at a limit, or (under `--check`) is not already formatted, else 3 if any met one of the two limits, else 0.
fn fmt(
    args: &[String],
    stack: antt_terms::StackBudget,
    hold: antt_meter::Hold,
    registry: NativeRegistry,
    out: &mut Out,
) -> ExitCode {
    let (mut flags, files): (Vec<_>, Vec<_>) = args.iter().partition(|arg| arg.starts_with('-'));
    // TODO: delete this flag once every file has the new import forms
    let turns = (flags.iter().position(|it| *it == "--turn-imports")).map(|at| flags.remove(at));
    let turns = turns.is_some();
    let mode = match flags[..] {
        [] => FmtMode::Write,
        [flag] if flag == "--check" => FmtMode::Check,
        [flag] if flag == "--stdout" => FmtMode::Stdout,
        _ => {
            let other =
                (flags.iter()).find(|flag| !["--check", "--stdout"].contains(&flag.as_str()));
            if let Some(other) = other {
                return miscalled("fmt", &[(*other).clone()]);
            }
            say(format_args!(
                "antt: `antt fmt` takes `--check` or `--stdout`, not both, and neither twice"
            ));
            return ExitCode::from(2);
        }
    };
    if files.is_empty() || (mode == FmtMode::Stdout && files.len() != 1) {
        return miscalled("fmt", &files.into_iter().cloned().collect::<Vec<_>>());
    }
    let natives = antt_terms::native::NativeSet::none_of(registry);
    let (mut unread, mut refused, mut at_a_limit) = (false, false, false);
    for file in files {
        if file.ends_with(".core.antt") {
            say(format_args!(
                "{file}: not formatted: `antt fmt` lays out surface files (`.antt`), not core files (`.core.antt`)"
            ));
            refused = true;
            continue;
        }
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                say(format_args!("antt: cannot read {file}: {e}"));
                unread = true;
                continue;
            }
        };
        let path = std::path::Path::new(file);
        let (plugins, width) = (Default::default(), antt_elab::fmt::WIDTH);
        let brought = antt_elab::session::operators::of_file(path, &src, natives, stack);
        let laid = (brought.as_ref())
            .map(|brought| antt_elab::fmt::format_among(&src, stack, &plugins, brought, width));
        let laid = match turns {
            true => {
                let project = antt_elab::project::Project::locate(path).ok().flatten();
                let module = project.and_then(|it| Some(it.name_of(&it.module_of(path)?)));
                let own = module.as_ref().and_then(|it| it.rsplit('.').next());
                // (an unformatted file is rewritten in place, not formatted)
                let is_laid = matches!(&laid, Ok(Ok(it)) if *it == src);
                let by = (brought.as_deref().ok().filter(|_| is_laid)).map(|it| (it, width));
                let new = antt_elab::fmt::with_the_new_imports((&src, own), stack, &plugins, by);
                let Some(new) = new.transpose() else {
                    say(format_args!(
                        "{file}: imports not rewritten, because the rewritten file would not read the same; if it is not formatted, run `antt fmt` on it first"
                    ));
                    refused = true;
                    continue;
                };
                Ok(new)
            }
            false => laid,
        };
        let formatted = match laid {
            Ok(Ok(formatted)) => formatted,
            Err(why) => {
                say(format_args!("{file}: not formatted: {why}"));
                refused = true;
                continue;
            }
            Ok(Err(e)) => {
                say(format_args!("{file}:{}", e.render(&src)));
                match e.kind {
                    antt_elab::error::SyntaxErrorKind::ResourceLimit => at_a_limit = true,
                    _ => refused = true,
                }
                continue;
            }
        };
        match mode {
            FmtMode::Stdout => out.text(format_args!("{formatted}")),
            FmtMode::Check => {
                if formatted != src {
                    out.line(format_args!("{file}"));
                    refused = true;
                }
            }
            FmtMode::Write => {
                // (under the hold: the process is not ended for its memory half-way through)
                if formatted != src
                    && let Err(e) = hold.during(|| replace(path, &formatted))
                {
                    say(format_args!("antt: cannot write {file}: {e}"));
                    unread = true;
                }
            }
        }
    }
    match (unread, refused, at_a_limit) {
        (true, ..) => ExitCode::from(CALLED_INCORRECTLY),
        (_, true, _) => ExitCode::from(1),
        (_, _, true) => ExitCode::from(COULD_NOT_TELL),
        _ => ExitCode::SUCCESS,
    }
}

/// Puts `text` in the place of the file at `path` in one step, since another run may be reading that file for its fixities. A symlink's target is replaced, and the file's
/// mode is kept. A file that may not be written is left alone.
fn replace(path: &std::path::Path, text: &str) -> std::io::Result<()> {
    let path = std::fs::canonicalize(path)?;
    let old = std::fs::OpenOptions::new().append(true).open(&path)?;
    let mut beside = path.clone().into_os_string();
    let now = std::time::UNIX_EPOCH
        .elapsed()
        .map_or(0, |it| it.as_nanos());
    beside.push(format!(".{}.{now:x}.fmt", std::process::id()));
    let mut new = std::fs::File::create_new(&beside)?;
    let written = (old.metadata())
        .and_then(|old| new.set_permissions(old.permissions()))
        .and_then(|()| std::io::Write::write_all(&mut new, text.as_bytes()))
        .and_then(|()| std::fs::rename(&beside, &path));
    written.inspect_err(|_| _ = std::fs::remove_file(&beside))
}

/// `antt check FILE.antt` on a surface file: elaborate it declaration by declaration through
/// the kernel (`antt_elab::session::check_file`) and print, per declaration that did not go
/// through, its errors as `FILE:LINE:COL: Kind: message` and its goals with their context; then
/// one summary line. The modules its imports reached come before that line, each with its errors in full,
/// the notes on what stands counted, and its holes counted, not listed (`Goals::Counted`; in one line between them where more than
/// three have holes): the goals shown are the named file's. Exit 0 iff every declaration was admitted — or, under `--allow-holes`
/// (`opts.allow_holes`), every declaration not admitted is a holed one standing in by its
/// signature.
fn check_surface(
    file: &str,
    src: &str,
    opts: CheckOptions,
    jobs: &Jobs,
    out: &mut Out,
) -> ExitCode {
    let (flagged, allow_holes, stack) = (opts.natives, opts.allow_holes, opts.limits.stack);
    let advice = !opts.no_advice;
    let opts = CheckOptions {
        session_wanted: false,
        ..opts
    };
    match checked_or_refused(file, src, opts, jobs) {
        Ok(mut checked) => {
            if advice {
                tell_where_its_names_are(file, src, &mut checked, stack);
            }
            let checked = kept_till_exit(checked);
            print_surface(file, src, &checked, flagged, allow_holes, out)
        }
        Err(exit) => exit,
    }
}

/// [`antt_elab::session::tell_where_names_are`], if one of `modules` misses a name and the process has memory to spare.
fn tell_where_names_are<'r>(
    project: impl FnOnce() -> Option<antt_elab::project::Project>,
    stack: antt_terms::StackBudget,
    modules: impl Iterator<Item = antt_elab::session::Reported<'r>>,
) {
    // (reading the libraries must not end the run at its limit)
    const ROOM: u64 = 1 << 30;
    let modules = Vec::from_iter(modules.filter(|it| !it.2.is_empty()));
    let room = || antt_meter::left(process_memory().unwrap_or(u64::MAX));
    if !modules.is_empty()
        && room().is_none_or(|left| left >= ROOM)
        && let Some(project) = project()
    {
        antt_elab::session::tell_where_names_are(&project, stack, modules);
    }
}

fn names_missed<'r>(
    decls: &'r mut [antt_elab::session::DeclReport],
    stopped: &'r mut Option<antt_elab::elab::error::ElabError>,
) -> Vec<&'r mut antt_elab::elab::error::ElabError> {
    let all = decls.iter_mut().flat_map(|d| &mut d.errors).chain(stopped);
    Vec::from_iter(all.filter(|it| antt_elab::session::misses_a_name(it)))
}

/// [`tell_where_names_are`] for the checked file `file`.
fn tell_where_its_names_are(
    file: &str,
    src: &str,
    checked: &mut antt_elab::session::Checked,
    stack: antt_terms::StackBudget,
) {
    let project = || antt_elab::project::Project::locate(file.as_ref()).ok()?;
    let missed = names_missed(&mut checked.decls, &mut checked.stopped);
    let it = (checked.module.as_deref()).map(|module| (module, src, missed));
    tell_where_names_are(project, stack, it.into_iter());
}

/// What a check hands back is not freed: the process is about to end, and freeing a large session takes seconds.
fn kept_till_exit<T>(it: T) -> std::mem::ManuallyDrop<T> {
    std::mem::ManuallyDrop::new(it)
}

/// Says on standard error which keys of `project`'s file antt did not read, if any.
fn say_unread_keys(project: &antt_elab::project::Project) {
    if let Some(note) = project.unread_note() {
        let cwd = std::env::current_dir().ok();
        let file = (cwd.as_ref()).and_then(|c| project.file.strip_prefix(c).ok());
        let file = file.unwrap_or(&project.file).display();
        say(format_args!("{file}: {note}"));
    }
}

/// [`say_unread_keys`] of the project file that governs the surface file `file`, if one does.
fn say_unread_keys_above(file: &str) {
    if let Ok(Some(project)) = antt_elab::project::Project::locate(std::path::Path::new(file)) {
        say_unread_keys(&project);
    }
}

/// The surface file `file` checked, after [`say_unread_keys_above`] — or, when its session's term
/// arena is refused although the one reserved before anything ran was not (the checking threads'
/// stacks have since taken address space of their own), the same message and exit 3.
fn checked_or_refused(
    file: &str,
    src: &str,
    opts: CheckOptions,
    jobs: &Jobs,
) -> Result<antt_elab::session::Checked, ExitCode> {
    let path = std::path::Path::new(file);
    say_unread_keys_above(file);
    let checked = progress::checking(file, |progress| {
        let opts = CheckOptions { progress, ..opts };
        antt_elab::session::try_check_path(path, src, jobs.of(opts))
    });
    let checked = checked.inspect(|it| say_the_interfaces(&it.table));
    checked.map_err(|refused| {
        say(format_args!("antt: {refused}"));
        session_refused(&refused)
    })
}

/// [`checked_or_refused`] for a command that may be given a name, with the file's verdict and the scope checker's refusal of the name. `alone`: all that is wanted of the name, if a check by need
/// can bring it. `serves`: whether that check's session did.
fn checked_naming(
    file: &str,
    src: &str,
    (name, alone): (Option<&str>, Option<antt_elab::session::Wanted>),
    serves: &mut dyn FnMut(&antt_elab::session::Checked) -> bool,
    opts: CheckOptions,
    jobs: &Jobs,
) -> Result<
    (
        antt_elab::session::Checked,
        antt_elab::session::Verdict,
        Option<antt_elab::elab::error::ElabError>,
    ),
    ExitCode,
> {
    use antt_elab::session::{check_path_for_a_name, check_path_naming};
    let text = (std::path::Path::new(file), src);
    let with = |progress| {
        jobs.of(CheckOptions {
            progress,
            ..opts.clone()
        })
    };
    let refused = |refused| {
        say(format_args!("antt: {refused}"));
        session_refused(&refused)
    };
    if let Some(asked) = name.zip(alone) {
        let by_need = progress::checking(file, |it| check_path_for_a_name(text, asked, with(it)));
        if let Ok(Some((checked, why))) = by_need
            && serves(&checked)
        {
            say_unread_keys_above(file);
            say_the_interfaces(&checked.table);
            let verdict = checked.verdict_were_its_axioms_accepted();
            return Ok((checked, verdict, why));
        }
    }
    let checked = checked_or_refused(file, src, opts.clone(), jobs)?;
    if let Some(exit) = not_a_module(file, src, &checked) {
        return Err(exit);
    }
    let verdict = checked.verdict_were_its_axioms_accepted();
    // (a name that is neither the file's own nor the kernel's is read as the end of the file reads it, in a second check)
    match name {
        Some(name) if checked.items_written(name).is_empty() => {
            progress::checking(file, |it| check_path_naming(checked, text, name, with(it)))
                .map(|(again, why)| (again, verdict, why))
                .map_err(refused)
        }
        _ => Ok((checked, verdict, None)),
    }
}

/// If the module of `name` was stopped, prints the stop and returns the exit code: its paths may be misread.
fn may_be_misread(
    (file, src): (&str, &str),
    (checked, verdict): (&antt_elab::session::Checked, antt_elab::session::Verdict),
    name: &str,
) -> Option<ExitCode> {
    let item = *checked.items_written(name).first()?;
    let whole = antt_text::session::item_name(&checked.globals, item)?;
    let above = |module: &str| (whole.strip_prefix(module)).is_some_and(|it| it.starts_with('.'));
    let own = checked.module.as_deref().filter(|it| above(it));
    let others = checked.modules.iter().chain(&checked.opened_for_nothing);
    let nearer = others.filter(|m| above(&m.name) && m.name.len() > own.map_or(0, str::len));
    let Some(m) = nearer.max_by_key(|m| m.name.len()) else {
        let why = own.and(checked.stopped.as_ref())?;
        say(format_args!("{file}:{}", why.render(src)));
        return Some(exit_status(verdict));
    };
    let at = (m.path.as_ref()).map_or(m.name.clone(), |it| it.display().to_string());
    say(format_args!("{at}:{}", m.stopped.as_ref()?.render(&m.src)));
    Some(exit_status(m.verdict_were_its_axioms_accepted()))
}

/// For a command that asks something of a checked file: if `file` is no module of a library, and so was not
/// checked, why, as `antt check` says it, and exit 2.
fn not_a_module(file: &str, src: &str, checked: &antt_elab::session::Checked) -> Option<ExitCode> {
    let no_module = antt_elab::elab::error::ElabErrorKind::NoModule;
    let why = checked.stopped.as_ref().filter(|e| e.kind == no_module)?;
    say(format_args!("{file}:{}", why.render(src)));
    Some(ExitCode::from(2))
}

/// Counts the modules that `src` declares by `mod` and this check did not read.
fn children_not_checked(src: &str, checked: &antt_elab::session::Checked) -> usize {
    use antt_elab::token::{Rw, TokIx, TokKind};
    let (Some(here), Ok(tokens)) = (&checked.module, antt_elab::token::lex(src)) else {
        return 0;
    };
    let children = (1..tokens.len() as u32)
        .filter(|k| tokens.kind(TokIx(k - 1)) == TokKind::Rw(Rw::Mod))
        .filter(|k| tokens.kind(TokIx(*k)) == TokKind::Name)
        .map(|k| (k, tokens.kind(TokIx(k + 1))))
        .filter(|(_, next)| !(next.opens_bracket() || *next == TokKind::Rw(Rw::Where)))
        .map(|it| it.0)
        .map(|k| antt_text::atoms::plain(tokens.text(src, TokIx(k))));
    let is_read =
        |child: &str| (checked.modules.iter()).any(|m| m.name == format!("{here}.{child}"));
    children.filter(|child| !is_read(child)).count()
}

/// Print a surface file's check — its own diagnostics, its imported modules', the summary line —
/// and decide the exit code. `allow_holes`: whether the check ran under `--allow-holes`.
fn print_surface(
    file: &str,
    src: &str,
    checked: &antt_elab::session::Checked,
    flagged: NativeSet,
    allow_holes: bool,
    out: &mut Out,
) -> ExitCode {
    let Counts {
        admitted,
        rejected,
        holes,
        unsolved,
        outside,
        ..
    } = print_decls(
        file,
        src,
        &checked.decls,
        checked.stopped.as_ref(),
        Goals::Blocks,
        out,
    );
    print_unused(file, src, &checked.unused, true, out);
    print_header_warnings(file, src, &checked.header_warnings, out);
    // the modules its imports made the session read, dependencies first: their own rejections
    // and stops, located in their files (a module read from no file is named by its dotted name)
    let cwd = std::env::current_dir().ok();
    // (the imported modules accepted with holes: their file, name, holes, holed declarations and how
    // many of these stand in by their signatures. Said after the loop, in one line where they are many)
    let mut holed: Vec<(String, String, usize, usize, usize)> = Vec::new();
    // (an import that only met a limit, or only waits on other modules, is counted apart: nothing in it was found wrong)
    let (mut in_error, mut at_a_limit, mut waiting) = (0, 0, 0);
    // (of each module with notes that are only counted, how many)
    let mut noted = Vec::new();
    for m in &checked.modules {
        // a module's file, relative to the working directory when it lies below it (the entry's
        // own path is printed as given)
        let mfile = m.path.as_ref().map_or_else(
            || m.name.clone(),
            |p| {
                cwd.as_ref()
                    .and_then(|c| p.strip_prefix(c).ok())
                    .unwrap_or(p)
                    .display()
                    .to_string()
            },
        );
        // an imported module's errors in full, its holes only counted: the goals being worked on
        // are the named file's, and this module's own `antt check` lists its own
        let mut reports = reports_of(m);
        let a_fault =
            |it: &antt_elab::report::Note| it.kind == antt_elab::report::NoteKind::Internal;
        let stands = |d: &antt_elab::session::DeclReport| {
            d.blame() == antt_elab::session::Blame::Nobody && !d.noted.iter().all(a_fault)
        };
        if reports.iter().any(stands) {
            let all = reports.to_mut().iter_mut().filter(|d| stands(d));
            let left_out = all.map(|d| {
                let shown = d.noted_without_goals().len();
                d.noted.retain(a_fault);
                shown.saturating_sub(d.noted.len())
            });
            noted.extend(Some(left_out.sum::<usize>()).filter(|it| *it > 0));
        }
        let mc = print_decls(
            &mfile,
            &m.src,
            &reports,
            m.stopped.as_ref(),
            Goals::Counted,
            out,
        );
        let has_holes = |goals: usize, decls: usize, assumed: usize| {
            format!(
                "{mfile}: module `{}` (imported) has {} in {decls} declaration(s){}; `antt check --allow-holes {mfile}` shows them",
                antt_elab::names::shown(&m.name),
                goals_word(goals),
                assumed_clause(assumed, decls),
            )
        };
        if mc.goals > 0 {
            let assumed = (m.decls.iter())
                .filter(|d| d.stands_in_with_holes())
                .count();
            match m.verdict() {
                antt_elab::session::Verdict::AcceptedWithHoles => {
                    holed.push((mfile.clone(), m.name.clone(), mc.goals, mc.holes, assumed));
                }
                // (one that is refused has its reason above its "has errors" line)
                _ => say(format_args!("{}", has_holes(mc.goals, mc.holes, assumed))),
            }
        }
        match m.verdict() {
            antt_elab::session::Verdict::Accepted
            | antt_elab::session::Verdict::AcceptedWithAxioms
            | antt_elab::session::Verdict::AcceptedWithHoles => {}
            verdict @ (antt_elab::session::Verdict::RejectedUser
            | antt_elab::session::Verdict::RejectedElaboratorBug
            | antt_elab::session::Verdict::OutOfMemory
            | antt_elab::session::Verdict::OutOfStack
            | antt_elab::session::Verdict::MemoryLimit
            | antt_elab::session::Verdict::StepLimit
            | antt_elab::session::Verdict::BodyNotHanded
            | antt_elab::session::Verdict::NoModule) => {
                let imported = match &m.library {
                    None => "imported".to_string(),
                    Some(lib) => format!("imported, of the dependency `{lib}`"),
                };
                // (the verdicts of which [`out_of_room_line`] says that nothing was found wrong)
                let what = match verdict {
                    antt_elab::session::Verdict::OutOfMemory
                    | antt_elab::session::Verdict::OutOfStack
                    | antt_elab::session::Verdict::MemoryLimit
                    | antt_elab::session::Verdict::StepLimit
                    | antt_elab::session::Verdict::BodyNotHanded => {
                        at_a_limit += 1;
                        format!("met a limit ({})", verdict.name())
                    }
                    // (what it waits on has a line of its own. Whether it has errors is not known: a declaration is read no further
                    // than the first name that was not admitted)
                    _ if m.only_waiting() => {
                        waiting += 1;
                        "has declarations skipped because of other modules".to_string()
                    }
                    _ => {
                        in_error += 1;
                        "has errors".to_string()
                    }
                };
                say(format_args!(
                    "{mfile}: module `{}` ({imported}) {what}",
                    antt_elab::names::shown(&m.name)
                ));
            }
        }
    }
    // In a tree of erased proofs nearly every import has holes: a line each was three quarters of what
    // an accepted check printed.
    const HOLED_SHOWN: usize = 3;
    if holed.len() <= HOLED_SHOWN {
        for (mfile, name, goals, decls, assumed) in &holed {
            say(format_args!(
                "{mfile}: module `{}` (imported) has {} in {decls} declaration(s){}; `antt check --allow-holes {mfile}` shows them",
                antt_elab::names::shown(name),
                goals_word(*goals),
                assumed_clause(*assumed, *decls),
            ));
        }
    } else {
        let (goals, decls, assumed) =
            (holed.iter()).fold((0, 0, 0), |(g, d, a), h| (g + h.2, d + h.3, a + h.4));
        let first: Vec<_> = holed
            .iter()
            .take(HOLED_SHOWN)
            .map(|h| antt_elab::names::shown(&h.1))
            .collect();
        say(format_args!(
            "{file}: {} imported modules have holes, {} in {decls} declaration(s){}: {} and {} more; `antt check --allow-holes FILE` on a module's file shows its own",
            holed.len(),
            goals_word(goals),
            assumed_clause(assumed, decls),
            first.join(", "),
            holed.len() - HOLED_SHOWN,
        ));
    }
    if !noted.is_empty() {
        say(format_args!(
            "{file}: note: {} note(s) or warning(s) in {} imported module(s) aren't shown. `antt report {file}` lists them",
            noted.iter().sum::<usize>(),
            noted.len(),
        ));
    }
    print_native_warnings(&checked.table, out);
    let verdict = checked.verdict();
    let stopped = match checked.stopped {
        Some(_) if verdict == antt_elab::session::Verdict::NoModule => {
            "; nothing of it was checked"
        }
        Some(_) => "; stopped before the end of the file",
        None => "",
    };
    // (the counts on the line are the file's own: what its imports add to the verdict comes after)
    let imported = |n: usize| match n {
        1 => "1 imported module has".to_string(),
        n => format!("{n} imported modules have"),
    };
    let mut not_accepted = Vec::new();
    if in_error > 0 {
        not_accepted.push(format!("{} errors", imported(in_error)));
    }
    match at_a_limit {
        0 => {}
        1 => not_accepted.push("1 imported module met a limit".to_string()),
        n => not_accepted.push(format!("{n} imported modules met a limit")),
    }
    if waiting > 0 {
        not_accepted.push(format!(
            "{} declarations skipped because of other modules",
            imported(waiting)
        ));
    }
    let mut imports_part = String::new();
    if !not_accepted.is_empty() {
        imports_part += &format!("; not accepted: {} (named above)", not_accepted.join(", "));
    }
    if !holed.is_empty() {
        imports_part += &format!("; {} holes (see above)", imported(holed.len()));
    }
    // how its imports entered the session (docs/packaging.md §4.3a), and
    // how many kernel items the modules loaded whole brought in unchecked (antt_terms::trust)
    let (mut from_artifact, mut source_only, mut cached, mut unwritten, mut trusted_items) =
        (0, 0, 0, 0, 0);
    for m in &checked.modules {
        match m.origin {
            antt_elab::session::ModuleOrigin::Artifact { items, .. }
            | antt_elab::session::ModuleOrigin::ArtifactInPart { items, .. } => {
                from_artifact += 1;
                trusted_items = usize::saturating_add(trusted_items, items);
            }
            antt_elab::session::ModuleOrigin::SourceOnly(_) => source_only += 1,
            antt_elab::session::ModuleOrigin::SourceUnwritten(_) => unwritten += 1,
            antt_elab::session::ModuleOrigin::SourceCached
            | antt_elab::session::ModuleOrigin::SourceCachedInPart => cached += 1,
            antt_elab::session::ModuleOrigin::Source => {}
        }
    }
    // (a cache directory that could not be written: said once, whatever else is said)
    cache_write_failure_line(checked.cache_write_failure());
    let installed =
        |groups: &[antt_elab::incr::GroupRecord]| groups.iter().filter(|g| g.installed).count();
    let cache_part = cache_part(&FromCache {
        imports: from_artifact + source_only + cached + unwritten,
        loaded: from_artifact,
        trusted_items,
        installed: installed_in(&checked.modules, |m| installed(&m.group_records)),
        own: (
            installed(&checked.group_records),
            checked.group_records.len(),
        ),
        not_cacheable: source_only,
        unwritten,
    });
    let cached = checked.cached_with_natives.len();
    let native_part = native_part(
        native_trust(&checked.globals).as_ref(),
        flagged,
        None,
        cached,
    );
    let limits_part = limits_part(&checked.globals);
    if checked.decls.is_empty() && checked.stopped.is_none() {
        match children_not_checked(src, checked) {
            0 => {}
            n => say(format_args!(
                "{file}: note: {n} module(s) that its `mod` lines declare were not checked: `antt check` on the file's folder checks them"
            )),
        }
    }
    say(format_args!(
        "{file}: {admitted} declaration(s) admitted, {rejected} rejected, {}{}{}{}{}{stopped}{imports_part}{cache_part}{native_part}{limits_part}",
        holes_part(holes, None, &checked.decls),
        unsolved_part(unsolved),
        refused_part(&checked.decls),
        axioms_part(&checked.decls),
        outside_part(outside)
    ));
    if verdict == antt_elab::session::Verdict::RejectedElaboratorBug {
        say(format_args!("{}", elaborator_bug_line(file)));
    }
    for line in caught_lines(file, &checked.all_caught()) {
        say(format_args!("{line}"));
    }
    // (the file's own declarations alone: the line speaks of the file, and an imported module's goals are not shown above it)
    let a_hole_bars_it = !allow_holes && checked.decls.iter().any(|d| !d.goals.is_empty());
    if let Some(line) = out_of_room_line(file, verdict, a_hole_bars_it) {
        say(format_args!("{line}"));
    }
    print_axioms(file, &checked.axioms_rested_on());
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    for (at, said) in antt_elab::report::axioms_not_accepted_in(checked) {
        let (l, c) = lines.line_col(src, at.start);
        say(format_args!("{file}:{l}:{c}: {AXIOM_NOT_ACCEPTED}: {said}"));
    }
    exit_status(verdict)
}

/// After a check's summary, always: a line that counts the axioms which what was checked declares or rests on, and one line for each, by its whole name
/// (`antt_elab::session::axioms_rested_on`). Nothing where there is none. `of`: the file or folder that was checked.
fn print_axioms(of: &str, axioms: &[antt_elab::session::RestedOn]) {
    match axioms.len() {
        0 => return,
        1 => say(format_args!(
            "{of}: what was checked declares or rests on 1 axiom, which nothing proves:"
        )),
        n => say(format_args!(
            "{of}: what was checked declares or rests on {n} axioms, which nothing proves:"
        )),
    }
    for axiom in axioms {
        let name = axiom.whole_name();
        say(format_args!(
            "{of}: axiom: {}",
            antt_elab::names::shown(&name)
        ));
    }
}

/// antt was called incorrectly: a usage error, a file that is no module of a library, a project file that cannot be read.
const CALLED_INCORRECTLY: u8 = 2;

/// antt could not tell: a limit was met (memory, the stack, steps, `--memory-limit`), or only a bug in antt stood in the way.
const COULD_NOT_TELL: u8 = 3;

/// The exit status of a command that gives `verdict`: 0 if it builds; 1 if something is refused; 2 if
/// antt was called incorrectly; 3 if nothing is refused and antt could not tell.
fn exit_status(verdict: antt_elab::session::Verdict) -> ExitCode {
    ExitCode::from(exit_number(verdict))
}

/// [`exit_status`], as a number.
fn exit_number(verdict: antt_elab::session::Verdict) -> u8 {
    use antt_elab::session::Verdict;
    match verdict {
        Verdict::Accepted | Verdict::AcceptedWithAxioms | Verdict::AcceptedWithHoles => 0,
        Verdict::RejectedUser => 1,
        Verdict::NoModule => CALLED_INCORRECTLY,
        Verdict::RejectedElaboratorBug
        | Verdict::OutOfMemory
        | Verdict::OutOfStack
        | Verdict::MemoryLimit
        | Verdict::StepLimit
        | Verdict::BodyNotHanded => COULD_NOT_TELL,
    }
}

/// The exit status where a session could not be opened: antt could not tell, for want of memory; but a size that can
/// never fit was asked for incorrectly.
fn session_refused(refused: &antt_elab::session::SessionRefused) -> ExitCode {
    use antt_elab::session::SessionRefused::{Arena, NotApart};
    ExitCode::from(match refused {
        Arena(refused) if refused.why != antt_terms::ReserveError::TooLarge => COULD_NOT_TELL,
        Arena(_) | NotApart(_) => CALLED_INCORRECTLY,
    })
}

/// The line after a file's summary line when its verdict is a limit's: `out-of-memory`, `out-of-stack`, `memory-limit`, `step-limit`. The limit was
/// met; or a module of a lower step of the build came so close to it that it has no checked file, or one for another value of it. `a_hole_bars_it`: the run was made without `--allow-holes`, and
/// a declaration of `file` itself that was stopped or skipped had met a hole by then. No limit fills a hole, so the line then says that more room alone will not do.
fn out_of_room_line(
    file: &str,
    verdict: antt_elab::session::Verdict,
    a_hole_bars_it: bool,
) -> Option<String> {
    let (what, remedy) = match verdict {
        antt_elab::session::Verdict::OutOfMemory => (
            "the term arena or the machine's memory, and perhaps another limit too: each `ResourceLimit:` line says which",
            "--arena-nodes N for the arena; a machine with more memory, or a smaller -j",
        ),
        antt_elab::session::Verdict::OutOfStack => (
            "the checking thread's stack, and perhaps what one task may hold or its steps too: each `ResourceLimit:` line says which",
            "a text nested less deeply; or, where an earlier run has left its result in the cache, a run that loads it, which takes less stack than elaborating",
        ),
        antt_elab::session::Verdict::MemoryLimit => (
            "what one task may hold or a fixed limit of antt, and perhaps its steps too: each `ResourceLimit:` line says which",
            "--memory-limit SIZE for memory (no option raises a fixed limit, so do what its line says); or a proof that computes less, or is split",
        ),
        antt_elab::session::Verdict::StepLimit => (
            "the steps that one task may take",
            "--step-limit N; or a proof that computes less, or is split",
        ),
        _ => return None,
    };
    let but_for_the_hole = match a_hole_bars_it {
        true => {
            ". But not as the text stands: antt met a hole in it, and accepts a text with a hole only under --allow-holes"
        }
        false => "",
    };
    Some(format!(
        "{file}: verdict {}: nothing here was found wrong. What is rejected or stopped above met a limit of this run ({what}), or needs something that met it or nearly met it. That says nothing about the text. A run with more room may accept it: {remedy}{but_for_the_hole}",
        verdict.name()
    ))
}

/// The lines that say that a check of antt's own failed in the run, and that it went on, whatever became of the declaration
/// (`antt_elab::report::Caught`: a panic that was caught, or something that the cache's writer could not read back): none for a run
/// that caught nothing. The list does not set the exit status.
fn caught_lines(of: &str, caught: &[(&str, &antt_elab::report::Caught)]) -> Vec<String> {
    if caught.is_empty() {
        return Vec::new();
    }
    let times = match caught.len() {
        1 => "an internal check of antt's failed once".to_string(),
        n => format!("internal checks of antt's failed {n} times"),
    };
    let head = format!(
        "{of}: {times} in this run, and antt went on. That is a bug in antt, not a mistake in your source. Please report the lines below, with the files that were checked, to {REPORT_BUGS_TO}. What was admitted stands: the kernel checked it. A refused declaration named below may have been refused only because of this bug."
    );
    std::iter::once(head)
        .chain(caught.iter().map(|(module, c)| caught_line(of, module, c)))
        .collect()
}

/// The line for one thing that was caught ([`caught_lines`]).
fn caught_line(of: &str, module: &str, c: &antt_elab::report::Caught) -> String {
    format!(
        "{of}:   in `{}` of module `{module}` ({}): {}",
        antt_elab::names::shown(&c.declaration),
        c.during.name(),
        c.what
    )
}

/// The line after a file's summary line when its verdict is `rejected:elaborator-bug`.
fn elaborator_bug_line(file: &str) -> String {
    format!(
        "{file}: verdict rejected:elaborator-bug: the errors marked `Internal:` above are bugs in antt, not mistakes in your source. Every other declaration of this file that was not admitted has no error of its own: it was skipped for using one that was not admitted, or refused together with the rest of its `mutual` or `mod` block. Where such an error stopped a file or a module, what stands after it there, and every file that imports it, was not checked at all. Nothing in your source needs correcting because of this. An edit may work around the bug until it is fixed: for instance renaming an implicit parameter that a name antt generates clashes with. Please report those error lines, with the files they name, to {REPORT_BUGS_TO}"
    )
}

/// "N with holes (…)" for a summary line: how many holed declarations, how many of those stand in
/// by their signatures under `--allow-holes` (none do without it), and — when the goal blocks
/// may not have been printed above the line (`goals` is then `Some(count)`) — how many
/// holes they hold, so the line carries the count the blocks would have shown.
fn holes_part(
    holes: usize,
    goals: Option<usize>,
    decls: &[antt_elab::session::DeclReport],
) -> String {
    let assumed = decls.iter().filter(|d| d.stands_in_with_holes()).count();
    // (the parenthesis lists what applies: the hole count when the blocks were not printed
    // above, and how many holed declarations stand in by their signatures)
    let mut notes: Vec<String> = Vec::new();
    if let Some(g) = goals
        && holes > 0
    {
        notes.push(goals_word(g));
    }
    if assumed > 0 && assumed == holes {
        notes.push("admitted by their signatures: --allow-holes".to_string());
    } else if assumed > 0 {
        notes.push(format!(
            "{assumed} of them admitted by their signatures: --allow-holes"
        ));
    }
    if notes.is_empty() {
        format!("{holes} with holes")
    } else {
        format!("{holes} with holes ({})", notes.join("; "))
    }
}

/// ", admitted by their signatures (--allow-holes)" for N holed declarations when all of them stand in
/// by their signatures (`assumed` of them do), ", K of them admitted …" when only some do (a holed
/// declaration with an undetermined implicit beside its hole does not count), "" when none.
fn assumed_clause(assumed: usize, holed: usize) -> String {
    if assumed == 0 {
        String::new()
    } else if assumed >= holed {
        ", admitted by their signatures (--allow-holes)".to_string()
    } else {
        format!(", {assumed} of them admitted by their signatures (--allow-holes)")
    }
}

fn goals_word(n: usize) -> String {
    if n == 1 {
        "1 hole".to_string()
    } else {
        format!("{n} holes")
    }
}

/// Modules' names.
type Names<'m> = std::collections::BTreeSet<&'m str>;

/// One library's share of a session that holds several, for [`native_part`].
struct Among<'a> {
    /// the names of all the session's modules
    all: &'a Names<'a>,
    /// of those, the modules that are reported for the library
    these: &'a Names<'a>,
    /// what the session took on trust, each item with its module ([`antt_elab::session::on_trust_of`])
    on_trust: &'a [antt_elab::session::OnTrust],
}

/// The session's trust report, if the session enabled a native extension. (The report clones a name per item, for nothing
/// in a run that enabled none.)
fn native_trust(globals: &antt_terms::Globals) -> Option<antt_terms::globals::TrustReport> {
    (!globals.natives().is_empty()).then(|| globals.trust_report())
}

/// The summary line's part about native extensions, said of a session that enabled one, as `antt
/// report`'s `trust.clean` is then false: in how many ADMITTED items' own kernel checks native code
/// answered (`TrustReport::native_answers`). A check that failed, the elaborator's own work and an
/// item admitted on trust are not among them. The count is the session's: imports included.
/// With `among` (one library of a session that holds several) it is of the items of that library's modules alone. `trust`: [`native_trust`].
/// `flagged`: the extensions that `--allow-native-ext` named. The others were enabled by the project file, and the line says so.
/// `cached`: how many of the modules spoken of were taken from the cache and import an extension's module
/// (`LibraryChecked::cached_with_natives`): native code may have answered when earlier runs checked them, and the cached
/// modules that rest on them.
fn native_part(
    trust: Option<&antt_terms::globals::TrustReport>,
    flagged: NativeSet,
    among: Option<&Among<'_>>,
    cached: usize,
) -> String {
    let Some(trust) = trust else {
        return String::new();
    };
    // (The module of an item that this run CHECKED is noted nowhere, so it is guessed: the longest of the session's modules' names that the item's
    // own begins with.)
    let counts = |item: &str| {
        among.is_none_or(|Among { all, these, .. }| {
            let mut prefixes = antt_text::show::may_be_its_module(item);
            (prefixes.find(|p| all.contains(p))).is_some_and(|module| these.contains(module))
        })
    };
    let answers = (trust.native_answers.iter()).filter(|a| counts(&a.item));
    let answered = match (answers.count(), among) {
        (0, None) => "none of the checks by which this session admitted an item".to_string(),
        (0, Some(_)) => "none of the checks by which this session admitted an item of this library or of what it reaches".to_string(),
        (n, None) => format!("the checks of {n} of the kernel item(s) this session admitted"),
        (n, Some(_)) => {
            format!("the checks of {n} kernel item(s) of this library or of what it reaches")
        }
    };
    // (the module of an item that came in on trust was noted where it came in)
    let on_trust = match among {
        None => !trust.on_trust.is_empty(),
        Some(Among {
            these, on_trust, ..
        }) => (on_trust.iter()).any(|item| these.contains(&item.module[..])),
    };
    let on_trust = match on_trust {
        false => "",
        true => ", and the items admitted on trust had no check in it",
    };
    let cached = match cached {
        0 => String::new(),
        n => format!(
            "; {n} module(s) taken from the cache import an extension's module themselves: the runs that cached them, and those that cached what rests on them, checked with native code enabled"
        ),
    };
    format!(
        "; native code enabled ({}): it answered in {answered}{on_trust}{cached}",
        enabled_by(&trust.native_extensions, flagged, &Enablers::of_antt())
    )
}

/// The summary line's part about the limits, said of a session whose step or memory limit is not the
/// default: what each of its tasks was allowed. A verdict reached under a raised limit is one that a
/// plain run may not reach.
fn limits_part(globals: &antt_terms::Globals) -> String {
    use antt_terms::store::Limits;
    let used = globals.limits();
    let mut parts = Vec::new();
    if used.max_steps != Limits::DEFAULT_MAX_STEPS {
        let (n, d) = (used.max_steps, Limits::DEFAULT_MAX_STEPS);
        parts.push(format!("{n} steps (--step-limit; the default is {d})"));
    }
    if used.max_bytes != Limits::DEFAULT_MAX_BYTES {
        // (as the flag takes a SIZE: a whole number of GiB or MiB)
        let size = |bytes: u64| match bytes % (1 << 30) {
            0 => format!("{}GiB", bytes >> 30),
            _ => format!("{}MiB", bytes >> 20),
        };
        let (n, d) = (size(used.max_bytes), size(Limits::DEFAULT_MAX_BYTES));
        parts.push(format!(
            "{n} of values (--memory-limit; the default is {d})"
        ));
    }
    match parts.is_empty() {
        true => String::new(),
        false => format!("; each task was allowed {}", parts.join(" and ")),
    }
}

/// What `nf`, `type` and `print` print on stderr with their answer: what the answer rests on besides this
/// run's own elaboration and kernel checks, a clause for each of the four lists `antt report`'s
/// `"clean"` looks at that is not empty. With `name`, which may be another module's, the axioms are those that it is or rests on; without, the file's.
/// `a_definition`: the answer is about a definition of that name.
fn rests_on(
    file: &str,
    checked: &antt_elab::session::Checked,
    (name, a_definition): (Option<&str>, bool),
) -> Option<String> {
    use antt_terms::globals::ItemRef;
    let trust = trust_of_file(checked);
    let items = name.map(|name| (name, checked.items_written(name)));
    let axioms: std::collections::BTreeSet<_> = match items.as_ref().map(|it| (it.0, &it.1[..])) {
        None => trust.assumed.into_iter().collect(),
        Some((name, [ItemRef::Def(d)])) => {
            let itself = checked.globals.def(*d).filter(|it| it.body.is_assumed());
            let itself = itself.map(|it| it.name.clone());
            itself
                .into_iter()
                .chain(checked.axioms_under(name))
                .collect()
        }
        // (the name also means a type or a constructor, which `axioms_under` finds first: so all that the session holds)
        Some(_) if a_definition => {
            let all = antt_elab::session::trust_but_for_idle_axioms(&checked.globals);
            all.assumed.into_iter().collect()
        }
        Some((name, _)) => checked.axioms_under(name).into_iter().collect(),
    };
    let on: Vec<String> = [
        // (axioms: none of the three takes `--allow-holes`, and without it no definition with holes is admitted or loaded)
        (
            axioms.len(),
            "axiom(s), which nothing proves and at which a computation can stop",
        ),
        (
            trust.on_trust.len(),
            "kernel item(s) admitted on trust, from the cache",
        ),
        (
            trust.native_extensions.len(),
            "native extension(s) enabled (--allow-native-ext, or the project file)",
        ),
        (
            checked.elaboration_from_cache().len(),
            "module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)",
        ),
    ]
    .into_iter()
    .filter(|(n, _)| *n > 0)
    .map(|(n, what)| format!("{n} {what}"))
    .collect();
    (!on.is_empty()).then(|| {
        format!(
            "{file}: note: this answer rests on {} (`antt report` has more, under `trust`)",
            on.join("; ")
        )
    })
}

/// What the check of a file rests on beside its own kernel checks ([`antt_elab::session::trust_over`]).
fn trust_of_file(checked: &antt_elab::session::Checked) -> antt_terms::globals::TrustReport {
    let axioms = checked.axioms_rested_on();
    antt_elab::session::trust_over(&checked.globals, &checked.table, &axioms)
}

/// What a check of a FILE took from the cache, for its summary line. Declaration groups (a declaration
/// with its signature, a mutual block, an `open`) are counted by the mark the session sets where it
/// installs one (`antt_elab::incr::GroupRecord::installed`).
struct FromCache {
    /// the modules the file imports, directly or through others, in a run that uses the cache
    imports: usize,
    /// of those, loaded whole from their checked files
    loaded: usize,
    /// their kernel items
    trusted_items: usize,
    /// groups installed from their records in imported modules that were elaborated this run, and
    /// in how many such modules
    installed: (usize, usize),
    /// the file's own groups installed from their records, and all its groups
    own: (usize, usize),
    /// imported modules elaborated this run that cannot be cached
    not_cacheable: usize,
    /// imported modules elaborated this run whose files the cache directory could not take
    unwritten: usize,
}

/// How a summary says that something came from the cache.
const ON_TRUST: &str =
    "ON TRUST, neither elaborated nor checked again (--no-cache checks everything)";

/// The summary line's clause on what the verdict rests on besides this run's own work
/// (docs/packaging.md §4.3a; docs/parallelism.md "Incrementality"): what was taken from the cache
/// on trust, neither elaborated nor checked again. One clause, counts only. Empty for a run that
/// uses no cache, or has no import and nothing of its own to take.
fn cache_part(c: &FromCache) -> String {
    let ((installed, in_modules), (own, groups)) = (c.installed, c.own);
    let mut out = if c.loaded + installed + own > 0 {
        let mut taken: Vec<String> = Vec::new();
        if c.imports > 0 {
            let items = match c.trusted_items {
                0 => String::new(),
                n => format!(" ({n} kernel item(s))"),
            };
            taken.push(format!(
                "{} of {} imported module(s) whole{items}",
                c.loaded, c.imports
            ));
        }
        if installed > 0 {
            // (modules read again because their source or something they read changed)
            taken.push(format!(
                "{in_modules} module(s) in part ({installed} declaration group(s))"
            ));
        }
        if own > 0 {
            taken.push(format!(
                "{own} of {groups} declaration group(s) of this file"
            ));
        }
        format!("; from the cache {ON_TRUST}: {}", taken.join(", "))
    } else if c.imports > 0 {
        format!(
            "; nothing from the cache ({} imported module(s) elaborated)",
            c.imports
        )
    } else {
        String::new()
    };
    for (n, what) in [
        (c.not_cacheable, "not cacheable"),
        (c.unwritten, "elaborated but not written to the cache"),
    ] {
        if n > 0 {
            out.push_str(&format!("; {n} imported module(s) {what}"));
        }
    }
    out
}

/// [`cache_part`] for one module's line of a directory check: how many of its declarations were
/// installed from their records. Empty when none was.
fn reused_part(decls: &[antt_elab::session::DeclReport]) -> String {
    match decls.iter().filter(|d| d.reused).count() {
        0 => String::new(),
        reused => format!("; {reused} from the cache {ON_TRUST}"),
    }
}

/// The sum of `count` over the modules elaborated this run (not loaded whole), and in how many of them
/// it is not 0.
fn installed_in<'m>(
    modules: impl IntoIterator<Item = &'m antt_elab::session::ModuleReport>,
    count: impl Fn(&antt_elab::session::ModuleReport) -> usize,
) -> (usize, usize) {
    let counts = modules.into_iter().filter(|m| !loaded(m)).map(count);
    counts.fold((0, 0), |(sum, n), c| (sum + c, n + usize::from(c > 0)))
}

/// On a summary line: how many definitions that were refused, or left with undetermined implicits, stand in by their signatures.
fn refused_part(decls: &[antt_elab::session::DeclReport]) -> String {
    let part = |rejected: bool, [of, despite]: [&str; 2]| {
        let counts = |d: &&antt_elab::session::DeclReport| {
            d.stands_in_refused() && d.status.is_rejected() == rejected
        };
        match decls.iter().filter(counts).count() {
            0 => String::new(),
            n => format!(", {n} {of}usable by signature{despite} (--allow-holes)"),
        }
    };
    part(true, ["of the rejected ", ""]) + &part(false, ["", " despite undetermined implicits"])
}

fn unsolved_part(unsolved: usize) -> String {
    if unsolved > 0 {
        format!(", {unsolved} with undetermined implicits")
    } else {
        String::new()
    }
}

/// ", 1 axiom" or ", N axioms" on the summary line of a file or a module: how many axioms it declares itself, which the count of
/// admitted declarations before it leaves out. Empty for none, so the line of a text with no axiom is what it was. `decls`: its
/// reports; of a module that came from the cache, loaded or unopened, these hold a row for each axiom ([`antt_elab::session::axioms_of`]).
fn axioms_part(decls: &[antt_elab::session::DeclReport]) -> String {
    match axioms_in(decls) {
        0 => String::new(),
        1 => ", 1 axiom".to_string(),
        n => format!(", {n} axioms"),
    }
}

/// How many of `decls` are axioms.
fn axioms_in(decls: &[antt_elab::session::DeclReport]) -> usize {
    let is_an_axiom =
        |d: &&antt_elab::session::DeclReport| d.status == antt_elab::session::Status::Axiom;
    decls.iter().filter(is_an_axiom).count()
}

/// The summary line's "; N error(s) outside any declaration" (empty for none): the errors that
/// belong to no declaration (a clause before any signature, a fixity line naming nothing,
/// `private` on a clause), which the declaration counts before it leave out.
fn outside_part(outside: usize) -> String {
    match outside {
        0 => String::new(),
        1 => "; 1 error outside any declaration".to_string(),
        n => format!("; {n} errors outside any declaration"),
    }
}

/// One library of a project, and the folder below its source root whose modules are meant, if not all.
type Only = (usize, Option<std::path::PathBuf>);

/// What `antt check DIR` checks: the project file, and which of its libraries (`None`: all). A folder that holds a project file means
/// the whole project. The source root of a library of the project file that governs it (`Project::locate`) means that library, and a folder below it the modules there. Any other folder is refused,
/// with the folders that can be given: exit 2.
fn of_a_folder(dir: &std::path::Path) -> Result<(std::path::PathBuf, Option<Only>), ExitCode> {
    use antt_elab::project::{PROJECT_FILE, Project};
    let own = dir.join(PROJECT_FILE);
    // (whatever bears the name: one that cannot be read is the check's to report)
    if own.symlink_metadata().is_ok() {
        return Ok((own, None));
    }
    let shown = dir.display();
    let project = match Project::locate(dir) {
        Ok(Some(project)) => project,
        Ok(None) => {
            say(format_args!(
                "antt: {shown}: there is no {PROJECT_FILE} in this folder or in a folder above it, and the nearest one in or above the working directory, if there is one, has no library whose `src` holds this folder"
            ));
            return Err(ExitCode::from(CALLED_INCORRECTLY));
        }
        Err(why) => {
            say(format_args!("antt: {why}"));
            return Err(ExitCode::from(CALLED_INCORRECTLY));
        }
    };
    let real = |p: &std::path::Path| std::fs::canonicalize(p).ok();
    // which library of `project` has the folder `at` for its source root
    let library_at = |project: &Project, at: &std::path::Path| {
        let at = real(at)?;
        (project.libraries.iter()).position(|l| l.src().and_then(real).as_ref() == Some(&at))
    };
    if let Some(lib) = library_at(&project, dir) {
        return Ok((project.file, Some((lib, None))));
    }
    // (the innermost source root, where one lies in another)
    let at = real(dir).unwrap_or_default();
    if let Some(lib) = at.ancestors().find_map(|above| library_at(&project, above)) {
        return Ok((project.file, Some((lib, Some(at)))));
    }
    let cwd = std::env::current_dir().ok();
    let rel = |p: &std::path::Path| {
        let p = real(p).unwrap_or_else(|| p.to_path_buf());
        let below = cwd
            .as_ref()
            .and_then(|c| p.strip_prefix(real(c)?).ok().map(|r| r.to_path_buf()));
        match below {
            Some(r) if r.as_os_str().is_empty() => ".".to_string(),
            Some(r) => r.display().to_string(),
            None => p.display().to_string(),
        }
    };
    // (only what would then be taken: a library outside the project's folder may have no project file above it)
    let roots: Vec<String> = (project.libraries.iter())
        .filter_map(|l| Some((l, l.src()?)))
        .filter(|(_, src)| {
            matches!(Project::locate(src), Ok(Some(over)) if library_at(&over, src).is_some())
        })
        .map(|(l, src)| format!("`{}` ({})", l.name, rel(src)))
        .collect();
    let folder = rel(project.file.parent().unwrap_or(dir));
    let one = match roots.is_empty() {
        true => String::new(),
        false => format!(", or the source root of one: {}", roots.join(", ")),
    };
    say(format_args!(
        "antt: {shown} is neither a project's folder (it holds no {PROJECT_FILE}) nor the source root of a library, nor a folder below one: give the project's folder ({folder}), for all its libraries{one}"
    ));
    Err(ExitCode::from(CALLED_INCORRECTLY))
}

/// The project that `path`, the FILE|DIR of `antt check` or `antt report`, names, if it names one: a folder ([`of_a_folder`]), or a project file itself, which
/// means all its libraries. `None`: it is a file to be checked by itself.
fn project_named(
    path: &std::path::Path,
) -> Result<Option<(std::path::PathBuf, Option<Only>)>, ExitCode> {
    if path.is_dir() {
        return of_a_folder(path).map(Some);
    }
    let is_a_project_file =
        path.file_name().and_then(|n| n.to_str()) == Some(antt_elab::project::PROJECT_FILE);
    Ok(is_a_project_file.then(|| (path.to_path_buf(), None)))
}

/// How a check's lines show a path: from the working directory, where it lies below that.
struct Here(Option<std::path::PathBuf>);

impl Here {
    fn now() -> Here {
        Here(std::env::current_dir().ok())
    }

    fn rel(&self, p: &std::path::Path) -> String {
        (self.0.as_ref())
            .and_then(|c| p.strip_prefix(c).ok())
            .unwrap_or(p)
            .display()
            .to_string()
    }
}

/// A project's check, before anything is said of it: what `antt check DIR` says in words ([`check_project`]) and `antt report DIR` as JSON
/// ([`report_project`]).
struct ProjectRun {
    project: antt_elab::project::Project,
    /// the libraries that were asked for, dependencies before dependents
    order: Vec<usize>,
    /// by library: whether its source root was there. (Looked at once: a folder that comes or goes while the run goes on does not part the
    /// reports from the libraries.)
    is_present: Vec<bool>,
    checked: antt_elab::session::ProjectChecked,
    began: std::time::Instant,
}

/// The source root of the library `lib` of a project that was read from its file.
fn src_of(project: &antt_elab::project::Project, lib: usize) -> &std::path::Path {
    let src = project.libraries[lib].src();
    src.expect("a library that a project file declares is one of files")
}

/// Says that the source root of the library `lib` of the project file `pf` does not exist (the likely typo in a relative path to a sibling
/// tree). That is that library's failure: the others are still checked.
fn not_there(here: &Here, pf: &std::path::Path, project: &antt_elab::project::Project, lib: usize) {
    say(format_args!(
        "{}: library `{}`: source root {} does not exist",
        here.rel(pf),
        project.libraries[lib].name,
        here.rel(src_of(project, lib))
    ));
}

/// Checks the libraries of the project file `pf`, all or `only` one, in one session ([`antt_elab::session::check_project`]). `Err`: nothing was
/// checked. Why is said on standard error, and this is the exit status: 2 if the project file cannot be read. Where the session
/// cannot be opened (its term arena refused): 3, or 2 if a library that stands before the first one with a source root has none.
fn run_project(
    pf: &std::path::Path,
    only: &Option<Only>,
    opts: CheckOptions,
    jobs: &Jobs,
    here: &Here,
) -> Result<ProjectRun, ExitCode> {
    let project = match antt_elab::project::Project::read(pf) {
        Ok(p) => p,
        Err(e) => {
            say(format_args!("antt: {e}"));
            return Err(ExitCode::from(2));
        }
    };
    say_unread_keys(&project);
    // (first remove temporaries left in the cache by interrupted checks)
    if let Some(cache) = &opts.cache {
        let swept = sweep::sweep_stale_temporaries(&cache.dir);
        if swept > 0 {
            say(format_args!(
                "antt: removed {swept} stale temporary file(s) left in the cache by earlier interrupted checks; no action needed"
            ));
        }
    }
    let began = std::time::Instant::now();
    // (dependencies before dependents)
    let (only, folder) = only.clone().unzip();
    let mut order = only.map_or_else(|| project.check_order(), |lib| vec![lib]);
    order.retain(|&lib| project.libraries[lib].src().is_some());
    let present: Vec<usize> = (order.iter().copied())
        .filter(|&lib| src_of(&project, lib).is_dir())
        .collect();
    let mut is_present = vec![false; project.libraries.len()];
    present.iter().for_each(|&lib| is_present[lib] = true);
    // (what is said afterward is made of the modules' reports; of the session it asks only its limits and what came in on trust)
    let opts = CheckOptions {
        session_wanted: false,
        ..opts
    };
    // all the libraries in one session: a module is looked at once, however many of them reach it
    let (folder, opts) = (folder.flatten(), jobs.of(opts));
    let (stack, refusals_are_shown) = (opts.limits.stack, opts.carry.is_none());
    let checked = progress::shown("checking modules", |progress| {
        let opts = CheckOptions { progress, ..opts };
        antt_elab::session::check_project_below(&project, &present, folder.as_deref(), opts)
    });
    match checked {
        Ok(mut checked) => {
            let modules = checked
                .session
                .modules
                .iter_mut()
                .filter(|_| refusals_are_shown);
            let modules = modules.map(|m| {
                (
                    &*m.name,
                    &*m.src,
                    names_missed(&mut m.decls, &mut m.stopped),
                )
            });
            tell_where_names_are(|| Some(project.clone()), stack, modules);
            // (a library that is checked by its own folder is held in full, whoever wrote it)
            for lib in project.outside_dependencies() {
                if only != Some(lib) {
                    (checked.session).count_by_use(&project.libraries[lib].name);
                }
            }
            Ok(ProjectRun {
                project,
                order,
                is_present,
                checked,
                began,
            })
        }
        Err(refused) => {
            // (said at the turn of the first library that has a source root, after those before it that have none)
            let missing: Vec<usize> = (order.iter().copied())
                .take_while(|&lib| !is_present[lib])
                .collect();
            (missing.iter()).for_each(|&lib| not_there(here, pf, &project, lib));
            say(format_args!("antt: {refused}"));
            Err(match missing.is_empty() {
                true => session_refused(&refused),
                false => ExitCode::from(CALLED_INCORRECTLY),
            })
        }
    }
}

/// Only the goals of the file that was given are shown; `check --goals` says otherwise.
fn options_under(limits: antt_terms::store::Limits) -> CheckOptions {
    CheckOptions {
        shows_goals: |_, _| false,
        ..CheckOptions::under(limits)
    }
}

/// Says on standard error on what terms the session took interfaces, if it took any.
fn say_the_interfaces(table: &antt_elab::elab::Table) {
    if let Some(met) = table.interfaces().filter(|it| !it.files.is_empty()) {
        let terms = match met.linked {
            true => "; the records show them to be of one build",
            false => {
                ", links not rechecked: what is accepted here holds only if they are of one build"
            }
        };
        let n = met.files.len();
        say(format_args!(
            "antt: {n} interface(s) taken on trust{terms} (--no-cache is refused here: to check those modules, mount their folder)"
        ));
    }
}

/// `antt interface DIR FILE`: checks the modules at DIR, and writes what they show into FILE ([`antt_elab::interface`]).
fn interface(dir: &str, to: &str, opts: CheckOptions, jobs: &Jobs) -> ExitCode {
    // (a file system may ignore case)
    let name = to.to_ascii_lowercase();
    if name.ends_with(".antt") || name.ends_with("antt-project.json") {
        say(format_args!(
            "antt: {to} looks like a source or project file, so no interface is written over it. Choose a name like `lib.iantt`."
        ));
        return ExitCode::from(CALLED_INCORRECTLY);
    }
    let (pf, only) = match of_a_folder(std::path::Path::new(dir)) {
        Ok(it) => it,
        Err(code) => return code,
    };
    // (a project's folder means its own library)
    let (library, folder) = only.unwrap_or((0, None));
    let root = antt_elab::project::Project::read(&pf).and_then(|project| {
        let at = (folder.as_deref()).unwrap_or_else(|| src_of(&project, library));
        let root = project.module_of(&at.join("Lib.antt"));
        let root = root.map(|it| project.name_of(&it));
        root.ok_or_else(|| format!("{dir} is the folder of no module"))
    });
    let root = match root {
        Ok(root) => root,
        Err(why) => {
            say(format_args!("antt: {why}"));
            return ExitCode::from(CALLED_INCORRECTLY);
        }
    };
    let carry = Some(antt_elab::session::Own {
        shows: [root.clone()].into(),
        interface: true,
        hands_back: true,
        ..Default::default()
    });
    let (opts, only) = (CheckOptions { carry, ..opts }, Some((library, folder)));
    let run = match run_project(&pf, &only, opts, jobs, &Here::now()) {
        Ok(run) => run,
        Err(code) => return code,
    };
    let status = tally(&run).status;
    if status != 0 {
        let refused = run
            .checked
            .session
            .modules
            .iter()
            .find(|it| !it.verdict().builds());
        let of = refused.map_or(format!("on {dir}"), |it| {
            format!("on the file of module {}", it.name)
        });
        say(format_args!(
            "antt: no interface was written: `antt check --interfaces` {of} says what is not accepted"
        ));
        return ExitCode::from(status);
    }
    let session = &run.checked.session;
    if let Some(Err(why)) = &session.carried {
        say(format_args!("antt: {why}"));
        return ExitCode::from(COULD_NOT_TELL);
    }
    let bytes = antt_elab::interface::written(&root, &session.handed_back.parts);
    say_the_interfaces(&session.table);
    let met = session.table.interfaces().expect("it wrote one");
    let record = antt_elab::interface::record(&root, &bytes, met);
    // (A check that has the old file open goes on reading that. And a link in either place is replaced, not written through.)
    let put = |at: &str, bytes: &[u8]| {
        let new = format!("{at}.{}.new", std::process::id());
        // (a run that was killed may have left it)
        let _ = std::fs::remove_file(&new);
        let mut file = std::fs::File::create_new(&new)?;
        (std::io::Write::write_all(&mut file, bytes))
            .and_then(|()| std::fs::rename(&new, at))
            .inspect_err(|_| _ = std::fs::remove_file(&new))
    };
    match put(&format!("{to}.record"), &record).and_then(|()| put(to, &bytes)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            say(format_args!("antt: {to}: {e}"));
            ExitCode::from(CALLED_INCORRECTLY)
        }
    }
}

/// What a project's check found of one library, in numbers: what its summary line says.
#[derive(Clone, Copy, Default)]
struct LibrarySums {
    /// its own modules
    modules: usize,
    /// its declarations that were admitted
    admitted: usize,
    /// those with holes that stand in by their signatures (`--allow-holes`)
    assumed: usize,
    /// and all its others
    rejected: usize,
    /// of `modules`: those whose verdict does not build, but for those in `at_a_limit`
    failed: usize,
    /// of `modules`: those that themselves met a limit, and in which nothing else is wrong (the verdict is a limit's)
    at_a_limit: usize,
    /// of `modules`: those that are accepted with holes
    holed: usize,
    /// of `failed`: the modules whose verdict is `rejected:elaborator-bug`
    antt_bugs: usize,
    /// of `failed`: those none of whose declarations has an error of its own (they wait on other modules' declarations)
    waiting: usize,
    /// of `failed`: the modules that stopped; some or all of their declarations are in no count
    stopped_early: usize,
    /// of `at_a_limit`: likewise
    stopped_at_a_limit: usize,
    /// of `modules`: those that were loaded from their checked artifacts
    loaded: usize,
    /// of `of_deps`: likewise
    deps_loaded: usize,
    /// how many kernel items of either came in so, on trust
    trusted_items: usize,
    /// of the modules that were loaded, its own and its dependencies': those that were left unopened
    unopened: usize,
    /// how many kernel items their files hold
    unopened_items: usize,
    /// the declarations of modules elaborated this run that were installed from their records, and in how many modules
    installed: (usize, usize),
    /// the modules of its dependencies that its imports reach
    of_deps: usize,
    /// of `of_deps`: those with holes that stand in
    holed_deps: usize,
    /// of `of_deps`: those that are not admitted in full
    failed_deps: usize,
    /// some module of the library has holes: `antt check DIR` counts its goals, and does not show them
    goals_not_shown: bool,
}

/// What became of one library in a project's check.
enum Turn<'r> {
    /// its source root does not exist: nothing of it was checked
    NotThere,
    /// its files could not be listed (why): it and the libraries after it were not checked
    NotListed(&'r str),
    /// it stands after one that could not be listed
    NotReached,
    /// It was checked. `of_this`: the reports of its own modules and of those that they reach. With no module of its own (`sums.modules` is 0)
    /// nothing of it was checked either.
    Checked {
        part: &'r antt_elab::session::LibraryPart,
        of_this: Vec<&'r antt_elab::session::ModuleReport>,
        sums: LibrarySums,
    },
}

/// What a project's check comes to: every number that `antt check DIR` says of a library or of the run, the verdict, and the exit status. It is made
/// once, here, for the words and for the JSON.
struct Tally<'r> {
    /// each library that was asked for, by its place in the project file, in the order of the check
    turns: Vec<(usize, Turn<'r>)>,
    /// how many libraries were checked, and their own modules, declarations admitted and not
    all: (usize, usize, usize, usize),
    /// what of the run is not in order ([`amiss_part`])
    amiss: Amiss<'r>,
    /// The modules' verdicts together, folded as a file's is over its imports; `no-module` in place of one that builds, if a library or a file was not checked.
    verdict: antt_elab::session::Verdict,
    /// 1 if any module of any library is not admitted in full, 3 in place of that 1 where only a limit or a bug in antt is in the way
    /// ([`exit_status`]); 2, whatever else is refused, if a library's source root is missing or holds no module (nothing of it was checked), or
    /// cannot be read, or holds what the listing refuses (`antt_elab::session::module_files`)
    status: u8,
}

/// The library that `m` is of, where that is not `library`, whose turn it is: a dependency's module, which `library`'s imports reach.
fn of_a_dependency<'m>(m: &'m antt_elab::session::ModuleReport, library: &str) -> Option<&'m str> {
    m.library.as_deref().filter(|of| *of != library)
}

/// Whether `verdict` says that a limit was met and nothing else is wrong.
fn met_a_limit(verdict: antt_elab::session::Verdict) -> bool {
    use antt_elab::session::Verdict;
    matches!(
        verdict,
        Verdict::OutOfMemory
            | Verdict::OutOfStack
            | Verdict::MemoryLimit
            | Verdict::StepLimit
            | Verdict::BodyNotHanded
    )
}

/// How many of `decls` have holes and stand in by their signatures (`--allow-holes`).
fn standing_in(decls: &[antt_elab::session::DeclReport]) -> usize {
    decls.iter().filter(|d| d.stands_in_with_holes()).count()
}

fn tally(run: &ProjectRun) -> Tally<'_> {
    use antt_elab::session::{ModuleOrigin, Verdict};
    let (project, checked) = (&run.project, &run.checked);
    let session = &checked.session;
    // (`verdict` decides where `ok` stands: a module that could not be checked, or that only waits on
    // other modules' declarations, does not clear `ok`)
    let (mut ok, verdict) = (true, Verdict::of_file(&[], None, &session.modules));
    // a library's source root is missing or holds no module, so nothing of it is checked: antt was called incorrectly
    let mut mislaid = false;
    let mut not_listed = false;
    let mut parts = checked.libraries.iter();
    let (mut turns, mut all, mut amiss) = (Vec::new(), (0, 0, 0usize, 0), Amiss::default());
    for &lib in &run.order {
        if not_listed {
            turns.push((lib, Turn::NotReached));
            continue;
        }
        if !run.is_present[lib] {
            mislaid = true;
            amiss.libraries_unchecked += 1;
            turns.push((lib, Turn::NotThere));
            continue;
        }
        if let Some((_, why)) = (checked.unlisted.as_ref()).filter(|(unlisted, _)| *unlisted == lib)
        {
            not_listed = true;
            turns.push((lib, Turn::NotListed(why)));
            continue;
        }
        let part = parts
            .next()
            .expect("a part for each library that was checked");
        assert_eq!(part.library, lib, "the parts come in the order given");
        let of_this: Vec<&antt_elab::session::ModuleReport> =
            (part.modules.iter().map(|&at| &session.modules[at])).collect();
        if !part.unusable.is_empty() {
            ok = false;
            amiss.no_modules += part.unusable.len();
        }
        let mut s = LibrarySums::default();
        for &m in &of_this {
            match m.origin.taken_from_its_file() {
                Some((items, ..)) if opened(m) => {
                    s.trusted_items = s.trusted_items.saturating_add(items)
                }
                Some((items, ..)) => {
                    s.unopened += 1;
                    // (the count is the file's word: a forged one must not overflow the sum)
                    s.unopened_items = s.unopened_items.saturating_add(items);
                }
                None => {}
            }
            // (an axiom that is not accepted is counted apart, of a module from the cache too; `verdict` has its class)
            if !m.not_accepted.is_empty() {
                amiss.over_axioms.insert(m.name.as_str());
            }
            let its = m.verdict_were_its_axioms_accepted();
            if of_a_dependency(m, &project.libraries[lib].name).is_some() {
                s.of_deps += 1;
                s.deps_loaded += usize::from(loaded(m));
                // its holes are counted here, whether or not it has errors
                s.holed_deps += usize::from(standing_in(&m.decls) > 0);
                if !its.builds() {
                    // (one that met a limit or a bug in antt, or only waits on other modules' declarations,
                    // does not clear `ok`: `verdict` has their class)
                    let refused = its == Verdict::RejectedUser;
                    ok &= !refused || m.only_waiting();
                    s.failed_deps += 1;
                    match met_a_limit(its) {
                        true => amiss.of_dependencies_at_a_limit.insert(m.name.as_str()),
                        false => amiss.of_dependencies.insert(m.name.as_str()),
                    };
                }
                continue;
            }
            s.modules += 1;
            // a module loaded from its checked artifact (its source and everything beneath it
            // unchanged since the run that wrote the artifact): counted by what it
            // records, its kernel items admitted on trust, nothing of it elaborated; what there is
            // of its report: `reports_of`
            if let ModuleOrigin::ArtifactInPart { declarations, .. } = m.origin {
                // (what was not admitted in it counts as in the run that elaborated it)
                let (c, by_signature) = (Counts::of(&m.decls), standing_in(&m.decls));
                s.loaded += 1;
                s.goals_not_shown |= c.holes > 0;
                s.admitted = s.admitted.saturating_add(declarations);
                s.assumed += by_signature;
                s.rejected += c.rejected + c.holes + c.unsolved - by_signature;
            } else if let Some((_, declarations, _)) = m.origin.taken_from_its_file() {
                s.loaded += 1;
                // (the count is the file's word: a forged one must not overflow the sum)
                s.admitted = s.admitted.saturating_add(declarations);
                let counts = Counts::of(&reports_of(m));
                s.assumed += counts.holes;
                s.goals_not_shown |= counts.holes > 0;
                if !matches!(m.origin, ModuleOrigin::ArtifactInPart { .. }) {
                    s.holed += usize::from(counts.holes > 0);
                    continue;
                }
                // (What was skipped in it counts as in the run that elaborated it, and so does its verdict, below.)
                s.rejected += counts.rejected;
            } else {
                let (c, by_signature) = (Counts::of(&m.decls), standing_in(&m.decls));
                s.goals_not_shown |= c.holes > 0;
                s.admitted = s.admitted.saturating_add(c.admitted);
                s.assumed += by_signature;
                s.rejected += c.rejected + c.holes + c.unsolved - by_signature;
            }
            match met_a_limit(its) {
                true => {
                    s.stopped_at_a_limit += usize::from(m.stopped.is_some());
                    amiss.own_at_a_limit.insert(m.name.as_str());
                }
                false => {
                    s.stopped_early += usize::from(m.stopped.is_some());
                    if !its.builds() {
                        amiss.own.insert(m.name.as_str());
                    }
                }
            }
            match its {
                Verdict::Accepted | Verdict::AcceptedWithAxioms => {}
                Verdict::AcceptedWithHoles => s.holed += 1,
                Verdict::RejectedUser => {
                    s.failed += 1;
                    // (one that only waits on other modules' declarations has their class)
                    if m.only_waiting() {
                        s.waiting += 1;
                    } else {
                        ok = false;
                    }
                }
                // (`verdict` has its class)
                Verdict::RejectedElaboratorBug => {
                    s.failed += 1;
                    s.antt_bugs += 1;
                }
                Verdict::OutOfMemory
                | Verdict::OutOfStack
                | Verdict::MemoryLimit
                | Verdict::StepLimit
                | Verdict::BodyNotHanded => s.at_a_limit += 1,
                // (a library's modules are found under its `src/`; a file there that is none is in `unusable`)
                Verdict::NoModule => {
                    ok = false;
                    s.failed += 1;
                }
            }
        }
        s.installed = installed_in(of_this.iter().copied(), |m| {
            m.decls.iter().filter(|d| d.reused).count()
        });
        // a library with no module under its source root has checked nothing: not a pass
        if s.modules == 0 {
            mislaid = true;
            amiss.libraries_unchecked += 1;
        } else {
            all.0 += 1;
            all.1 += s.modules;
            all.2 = all.2.saturating_add(s.admitted);
            all.3 += s.rejected;
            amiss.stopped_early += s.stopped_early;
            amiss.stopped_at_a_limit += s.stopped_at_a_limit;
        }
        turns.push((
            lib,
            Turn::Checked {
                part,
                of_this,
                sums: s,
            },
        ));
    }
    let status: u8 = match (mislaid || not_listed, ok) {
        (true, _) => CALLED_INCORRECTLY,
        (_, true) => exit_number(verdict),
        (_, false) => 1,
    };
    let verdict = match verdict.builds() && status != 0 {
        true => Verdict::NoModule,
        false => verdict,
    };
    Tally {
        turns,
        all,
        amiss,
        verdict,
        status,
    }
}

/// `antt check` on a project: the libraries of the project file `pf`, all or `only` one, checked in one session
/// ([`run_project`]), every module's declarations reported as
/// [`check_surface`] reports a file's (a module loaded from the cache, unchanged since the run that
/// wrote its file, gets the notes and the skipped declarations' errors that the file kept and one line saying so), then a
/// summary line per library and one for the run. The numbers on those lines and the exit status are the [`Tally`]'s.
/// `pf` is the project file itself. `only`: one of its libraries, by its place in the
/// file: that library alone is checked, with what its modules reach of the others ([`of_a_folder`]). Of a library with declared dependencies
/// (docs/packaging.md §2.2), the dependencies' modules that its imports reach
/// are listed when they have errors, which are printed once in a run (an import of one
/// that failed says only "has errors"), and summed up in one count, apart from this library's
/// totals. One that is not admitted in full fails the run here as in its own library's turn.
fn check_project(
    pf: &std::path::Path,
    only: Option<Only>,
    opts: CheckOptions,
    jobs: &Jobs,
    out: &mut Out,
) -> ExitCode {
    let (flagged, allow_holes, shown) = (opts.natives, opts.allow_holes, opts.shows_goals);
    let goals = |m: &antt_elab::session::ModuleReport| match shown(&m.name, m.asked_for) {
        true => Goals::Blocks,
        false => Goals::Counted,
    };
    let here = Here::now();
    let rel = |p: &std::path::Path| here.rel(p);
    let run = match run_project(pf, &only, opts, jobs, &here) {
        Ok(run) => kept_till_exit(run),
        Err(code) => return code,
    };
    let (only, folder) = only.unzip();
    let folder = folder.flatten().map(|it| format!(", folder {}", rel(&it)));
    let folder = folder.unwrap_or_default();
    let (project, session) = (&run.project, &run.checked.session);
    cache_write_failure_line(session.cache_write_failure());
    let tally = tally(&run);
    let native = native_trust(&session.globals);
    // (asked only where the line speaks of it)
    let on_trust = match native {
        Some(_) => antt_elab::session::on_trust_of(&session.globals, &session.table),
        None => Vec::new(),
    };
    let every_name: Names<'_> = session.modules.iter().map(|m| &m.name[..]).collect();
    // (the modules whose errors are printed in their own library's turn, or were in an earlier one)
    let mut told: Names<'_> = (tally.turns.iter())
        .flat_map(|(lib, turn)| match turn {
            Turn::Checked { of_this, .. } => Vec::from_iter(
                (of_this.iter())
                    .filter(|m| of_a_dependency(m, &project.libraries[*lib].name).is_none())
                    .map(|m| &m.name[..]),
            ),
            _ => Vec::new(),
        })
        .collect();
    for (lib, turn) in &tally.turns {
        let lib = *lib;
        let (part, of_this, sums) = match turn {
            Turn::NotThere => {
                not_there(&here, pf, project, lib);
                continue;
            }
            // (the libraries before it in the order have been reported)
            Turn::NotListed(why) => {
                print_native_warnings(&session.table, out);
                say(format_args!("antt: {why}"));
                for line in caught_lines(&rel(pf), &session.all_caught()) {
                    say(format_args!("{line}"));
                }
                return ExitCode::from(tally.status);
            }
            // (none is come to: the run's words end at the one that could not be listed)
            Turn::NotReached => continue,
            Turn::Checked {
                part,
                of_this,
                sums,
            } => (*part, of_this, sums),
        };
        for (p, why) in &part.unusable {
            say(format_args!("{}: {why}", rel(p)));
        }
        for &m in of_this {
            // (worked out where it is printed: a dependency's module that is in order prints nothing, and a library may reach many)
            let mfile = || m.path.as_ref().map_or_else(|| m.name.clone(), |p| rel(p));
            if let Some(dep) = of_a_dependency(m, &project.libraries[lib].name) {
                // a dependency's module: shown only when something in it failed, so that an
                // import reported as "has errors" can be followed to the cause
                let holed_dep = standing_in(&m.decls) > 0;
                let builds = m.verdict_were_its_axioms_accepted().builds();
                if holed_dep || !builds {
                    let mfile = mfile();
                    let (decls, stopped) = (reports_of(m), m.stopped.as_ref());
                    let mc = match told.insert(&m.name) {
                        true => print_decls(&mfile, &m.src, &decls, stopped, Goals::Counted, out),
                        false => Counts::of(&decls),
                    };
                    if mc.goals > 0 {
                        let rests = if holed_dep {
                            format!(
                                "{} — what `{}` admitted may rest on them",
                                assumed_clause(standing_in(&m.decls), mc.holes),
                                project.libraries[lib].name
                            )
                        } else {
                            String::new()
                        };
                        say(format_args!(
                            "{mfile}: (library `{dep}`, reached through `{}`'s dependencies) has {} in {} declaration(s){rests}; `antt check --allow-holes {mfile}` shows them",
                            project.libraries[lib].name,
                            goals_word(mc.goals),
                            mc.holes,
                        ));
                    }
                }
                if !builds {
                    say(format_args!(
                        "{}: (library `{dep}`, reached through `{}`'s dependencies) not admitted in full",
                        mfile(),
                        project.libraries[lib].name
                    ));
                }
                continue;
            }
            let mfile = mfile();
            let verdict = m.verdict_were_its_axioms_accepted();
            let a_hole_bars_it = !allow_holes && m.decls.iter().any(|d| !d.goals.is_empty());
            let out_of_room = out_of_room_line(&mfile, verdict, a_hole_bars_it);
            // (a module loaded from its checked artifact)
            if let Some((items, declarations, _)) = m.origin.taken_from_its_file() {
                let mc = print_decls(&mfile, &m.src, &reports_of(m), None, goals(m), out);
                print_unused(&mfile, &m.src, &m.unused, false, out);
                print_header_warnings(&mfile, &m.src, &m.header_warnings, out);
                let holes = if mc.holes > 0 {
                    format!(", {}", holes_part(mc.holes, Some(mc.goals), &m.decls))
                } else {
                    String::new()
                };
                // (a differential testing script reads the file and the count out of this sentence, in both forms)
                let how = match opened(m) {
                    true => format!(
                        ": loaded from the cache, its elaboration taken from it; {items} kernel item(s) admitted on trust, not checked again"
                    ),
                    false => format!(
                        ", and nothing that it uses has changed; its cached file was not opened, so its {items} kernel item(s) were not checked again"
                    ),
                };
                let axioms = axioms_part(&m.decls);
                // (of a module that was not admitted whole)
                let rejected = match mc.rejected {
                    0 => String::new(),
                    n => format!(", {n} rejected"),
                };
                let (unsolved, outside) = (unsolved_part(mc.unsolved), outside_part(mc.outside));
                let usable = refused_part(&m.decls);
                say(format_args!(
                    "{mfile}: {declarations} declaration(s) admitted{rejected}{holes}{unsolved}{usable}{axioms}{outside} (unchanged since it was last checked{how})"
                ));
                if let Some(line) = out_of_room {
                    say(format_args!("{line}"));
                }
                continue;
            }
            // every module's errors in full, its holes counted on its summary line but under `--goals`: a project's
            // goal blocks would run to thousands of lines on a tree of erased proofs, and one
            // module's are what `antt check` on its file (or `antt report`) gives
            let Counts {
                admitted: a,
                rejected: r,
                holes: h,
                unsolved: u,
                outside: o,
                goals: g,
            } = print_decls(&mfile, &m.src, &m.decls, m.stopped.as_ref(), goals(m), out);
            print_unused(&mfile, &m.src, &m.unused, false, out);
            print_header_warnings(&mfile, &m.src, &m.header_warnings, out);
            // one line per module, as `antt check FILE` ends a file: which modules were checked
            let stopped = if m.stopped.is_some() {
                "; stopped before the end of the file"
            } else {
                ""
            };
            let reused_part = reused_part(&m.decls);
            say(format_args!(
                "{mfile}: {a} declaration(s) admitted, {r} rejected, {}{}{}{}{}{stopped}{reused_part}",
                holes_part(h, Some(g), &m.decls),
                unsolved_part(u),
                refused_part(&m.decls),
                axioms_part(&m.decls),
                outside_part(o)
            ));
            if verdict == antt_elab::session::Verdict::RejectedElaboratorBug {
                say(format_args!("{}", elaborator_bug_line(&mfile)));
            }
            if let Some(line) = out_of_room {
                say(format_args!("{line}"));
            }
        }
        // a library with no module under its source root has checked nothing: said, and not a pass
        if sums.modules == 0 {
            say(format_args!(
                "{}: library `{}`: no module under {}",
                rel(pf),
                project.libraries[lib].name,
                rel(src_of(project, lib))
            ));
            continue;
        }
        let LibrarySums {
            modules,
            admitted,
            assumed,
            rejected,
            failed,
            at_a_limit,
            holed,
            antt_bugs,
            waiting,
            stopped_early,
            stopped_at_a_limit,
            loaded,
            deps_loaded,
            trusted_items,
            unopened,
            unopened_items,
            installed,
            of_deps,
            holed_deps,
            failed_deps,
            goals_not_shown,
        } = *sums;
        // what became of the library's modules, in one parenthesis: failures and holes, then how
        // many were unchanged since the run that wrote their files, and loaded from the cache
        let mut parts: Vec<String> = Vec::new();
        if failed > 0 {
            // (of the modules with errors, those with no error of the user's in them, when any)
            let mut of_these: Vec<String> = Vec::new();
            if antt_bugs > 0 {
                of_these.push(format!("{antt_bugs} with only internal errors in antt"));
            }
            if waiting > 0 {
                of_these.push(format!(
                    "{waiting} with no error of their own, only declarations skipped because of other modules"
                ));
            }
            if stopped_early > 0 {
                of_these.push(stopped_early_part(stopped_early));
            }
            parts.push(if of_these.is_empty() {
                format!("{failed} with errors")
            } else {
                format!("{failed} with errors, of these {}", of_these.join(" and "))
            });
        }
        // (apart: nothing was found wrong in them)
        match (at_a_limit, stopped_at_a_limit) {
            (0, _) => {}
            (n, 0) => parts.push(format!("{n} at a limit")),
            (n, stopped) => parts.push(format!(
                "{n} at a limit, of these {}",
                stopped_early_part(stopped)
            )),
        }
        if holed > 0 {
            parts.push(format!("{holed} with holes"));
        }
        if !part.unusable.is_empty() {
            parts.push(format!(
                "beside them {}",
                no_modules_part(part.unusable.len())
            ));
        }
        if loaded > 0 {
            parts.push(format!(
                "{loaded} unchanged, loaded from the cache (elaboration taken from it)"
            ));
        }
        let modules_part = if parts.is_empty() {
            String::new()
        } else {
            format!(" ({})", parts.join("; "))
        };
        let assumed_part = if assumed > 0 {
            format!(", {assumed} with holes admitted by their signatures (--allow-holes)")
        } else {
            String::new()
        };
        let deps_how = match (of_deps - deps_loaded, deps_loaded) {
            (e, 0) => format!("{e} elaborated"),
            (0, l) => format!("{l} loaded from the cache (elaboration taken from it)"),
            (e, l) => {
                format!("{e} elaborated and {l} loaded from the cache (elaboration taken from it)")
            }
        };
        let mut of_deps_notes = vec![deps_how];
        if failed_deps > 0 {
            of_deps_notes.push(format!("{failed_deps} not admitted in full"));
        }
        if holed_deps > 0 {
            of_deps_notes.push(format!(
                "{holed_deps} with holes this library rests on: --allow-holes"
            ));
        }
        let deps_part = match of_deps {
            0 => String::new(),
            n => format!(
                ", with {n} module(s) of its dependencies ({})",
                of_deps_notes.join("; ")
            ),
        };
        say(format_args!(
            "{}: library `{}`{folder}: {modules} module(s){modules_part}, {admitted} declaration(s) admitted{assumed_part}, {rejected} not{deps_part}{}",
            rel(pf),
            project.libraries[lib].name,
            [
                trusted_part(trusted_items, installed),
                unopened_part(unopened, unopened_items),
                native_part(
                    native.as_ref(),
                    flagged,
                    Some(&Among {
                        all: &every_name,
                        these: &of_this.iter().map(|m| &m.name[..]).collect(),
                        on_trust: &on_trust,
                    }),
                    (of_this.iter())
                        .filter(|m| session.cached_with_natives.contains(&m.name))
                        .count(),
                ),
                limits_part(&session.globals),
                match goals_not_shown && of_this.iter().all(|m| goals(m) == Goals::Counted) {
                    true => "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file"
                        .to_string(),
                    false => String::new(),
                }
            ]
            .concat(),
        ));
    }
    print_native_warnings(&session.table, out);
    say_the_interfaces(&session.table);
    // the run's own line: the libraries' counts together
    let (libraries, modules, admitted, rejected) = tally.all;
    say(format_args!(
        "{}: {libraries} {} checked together: {modules} module(s){}, {admitted} declaration(s) admitted, {rejected} not, in {:.2} s",
        rel(pf),
        if libraries == 1 {
            "library"
        } else {
            "libraries"
        },
        amiss_part(&tally.amiss, tally.status == 0),
        run.began.elapsed().as_secs_f64()
    ));
    for line in caught_lines(&rel(pf), &session.all_caught()) {
        say(format_args!("{line}"));
    }
    let rested_on = session.axioms_rested_on();
    print_axioms(&rel(pf), &rested_on);
    let unused = only_in_dependencies(session, only);
    if !unused.is_empty() {
        let names = unused.iter().map(|a| a.whole_name());
        let names: Vec<String> = names
            .map(|name| antt_elab::names::shown(&name).to_string())
            .collect();
        let (whose, own) = match session.table.interfaces() {
            Some(_) => (" and interfaces", "the texts that were checked"),
            None => ("", "this project's own libraries"),
        };
        say(format_args!(
            "{}: note: only dependencies outside this folder{whose} declare or rest on {}; {own} do not",
            rel(pf),
            names.join(", ")
        ));
    }
    for said in antt_elab::report::axioms_not_accepted_among(&session.modules) {
        say(format_args!("{}: {AXIOM_NOT_ACCEPTED}: {said}", rel(pf)));
    }
    // (only a check of the whole project can tell, and only one in which nothing is missing from the list: a body with a hole may name the axiom)
    let holes = tally.verdict == antt_elab::session::Verdict::AcceptedWithHoles;
    if only.is_none() && tally.status == 0 && !holes {
        let idle = |name: &&String| !rested_on.iter().any(|a| a.whole_name() == **name);
        for name in project.axioms.iter().filter(idle) {
            say(format_args!(
                "{}: warning: \"{}\" lists {name:?}, and none of this project's own libraries declares or rests on an axiom of that name: take it off the list",
                rel(pf),
                antt_elab::project::AXIOMS
            ));
        }
    }
    ExitCode::from(tally.status)
}

/// Of a check of a whole project: the axioms that its outside dependencies declare or rest on, and its own libraries do not.
fn only_in_dependencies(
    session: &antt_elab::session::LibraryChecked,
    only: Option<usize>,
) -> Vec<antt_elab::session::RestedOn> {
    if only.is_some() {
        return Vec::new();
    }
    let own = session.axioms_rested_on();
    let mut all = antt_elab::session::axioms_rested_on(&session.modules);
    all.retain(|axiom| !own.contains(axiom));
    all
}

/// What of a run over a project is not in order: all that can make its exit status other than 0.
#[derive(Default)]
struct Amiss<'m> {
    /// the modules of the libraries that were checked whose verdict does not build, by name, but for those in `own_at_a_limit`
    own: std::collections::BTreeSet<&'m str>,
    /// of those: how many stopped
    stopped_early: usize,
    /// the modules of those libraries that themselves met a limit, and in which nothing else is wrong
    own_at_a_limit: std::collections::BTreeSet<&'m str>,
    /// of those: how many stopped
    stopped_at_a_limit: usize,
    /// as `own`, for the modules that those libraries reach in their dependencies
    of_dependencies: std::collections::BTreeSet<&'m str>,
    /// as `own_at_a_limit`, for the same
    of_dependencies_at_a_limit: std::collections::BTreeSet<&'m str>,
    /// the modules that declare or rest on an axiom which the check does not accept
    over_axioms: std::collections::BTreeSet<&'m str>,
    /// the files under a library's source root that are no modules
    no_modules: usize,
    /// the libraries of which nothing was checked: no source root, or no module under it
    libraries_unchecked: usize,
}

/// Of `n` modules that stopped, with errors or at a limit. Some or all of such a module's declarations are in no count. A layout or parse error stops a file before
/// any of it is elaborated, wherever the error stands: that module has 0 admitted and 0 rejected.
/// (Not in the words of a module's own line, "stopped before the end of the file": outside scripts count that phrase.)
fn stopped_early_part(n: usize) -> String {
    format!("{n} stopped before the end, so the counts may fall short")
}

/// Of `n` files under a library's source root that are no modules: one that no `mod` line names, say.
fn no_modules_part(n: usize) -> String {
    match n {
        1 => "1 file that is no module".to_string(),
        n => format!("{n} files that are no modules"),
    }
}

/// What the last line of a run over a project says behind its count of modules. Empty where all is in order. People read that line alone, so it must
/// never look like a pass where the exit status is other than 0. `passes` says that the status is 0. The counts of declarations beside it can look
/// like one, since a module that stops has few or none in them. (A program goes by the exit status.)
///
/// The words hold no " not", " module(s)" or " declaration(s) admitted", by which antt's tests and outside scripts find the line's counts. Those that
/// also stand on a library's line hold no ", with ", at which the tests cut that line.
fn amiss_part(amiss: &Amiss<'_>, passes: bool) -> String {
    let mut parts: Vec<String> = Vec::new();
    match (amiss.own.len(), amiss.stopped_early) {
        (0, _) => {}
        (n, 0) => parts.push(format!("{n} with errors")),
        (n, stopped) => parts.push(format!("{n} with errors ({})", stopped_early_part(stopped))),
    }
    match (amiss.own_at_a_limit.len(), amiss.stopped_at_a_limit) {
        (0, _) => {}
        (n, 0) => parts.push(format!("{n} at a limit")),
        (n, stopped) => parts.push(format!("{n} at a limit ({})", stopped_early_part(stopped))),
    }
    // (a library that was checked may be another's dependency: its modules are counted once, as its own)
    let elsewhere = amiss.of_dependencies.difference(&amiss.own).count();
    if elsewhere > 0 {
        parts.push(format!(
            "{elsewhere} more with errors among the dependencies"
        ));
    }
    let elsewhere = (amiss.of_dependencies_at_a_limit)
        .difference(&amiss.own_at_a_limit)
        .count();
    if elsewhere > 0 {
        parts.push(format!(
            "{elsewhere} more at a limit among the dependencies"
        ));
    }
    if !amiss.over_axioms.is_empty() {
        parts.push(format!(
            "{} over an axiom that is not accepted",
            amiss.over_axioms.len()
        ));
    }
    if amiss.no_modules > 0 {
        parts.push(no_modules_part(amiss.no_modules));
    }
    match amiss.libraries_unchecked {
        0 => {}
        1 => parts.push("1 library left unchecked".to_string()),
        n => parts.push(format!("{n} libraries left unchecked")),
    }
    // (nothing comes here today: each thing that decides the status has its count above. It is for what may come to decide it)
    if parts.is_empty() && !passes {
        parts.push("some errors".to_string());
    }
    parts.iter().map(|part| format!(", {part}")).collect()
}

/// One line on stderr when this run could not save what it made to its cache directory (`why`:
/// the directory and the operating system's error): verdicts and exit codes do not depend on it,
/// but a cache that does not fill makes later runs cold, which should not be silent.
fn cache_write_failure_line(why: Option<&str>) {
    if let Some(why) = why {
        say(format_args!(
            "antt: cache: could not write to the cache directory ({why}). This run's verdicts are unaffected; later runs will repeat the work this run could not save until the directory is writable. Set ANTT_CACHE_DIR to a writable directory, or pass --no-cache to turn the cache off."
        ));
    }
}

/// Whether a module was loaded whole from its checked artifact (what reports it has are then of its
/// declarations that stand in by their signatures, are axioms or were skipped, and none was installed from a record).
fn loaded(m: &antt_elab::session::ModuleReport) -> bool {
    m.origin.taken_from_its_file().is_some()
}

/// The summary's clauses for what was admitted on trust among the modules of a DIRECTORY check
/// (antt_terms::trust): the kernel items of modules loaded from their
/// artifacts, and the declarations of modules elaborated this run whose unchanged groups were
/// installed from their records (`installed`: how many, and in how many modules), both without a kernel check. Empty when there were none.
fn trusted_part(items: usize, installed: (usize, usize)) -> String {
    let mut out = String::new();
    if items > 0 {
        out.push_str(&format!(
            "; {items} kernel item(s) of the loaded modules admitted on trust, not checked again (--no-cache checks everything)"
        ));
    }
    let (decls, in_modules) = installed;
    if decls > 0 {
        out.push_str(&format!(
            "; {decls} unchanged declaration(s) of {in_modules} module(s) elaborated this run installed from their records with their kernel items admitted on trust"
        ));
    }
    out
}

/// Of a module whose cached file stood ([`loaded`]): whether its items went into the session, or it was left unopened.
fn opened(m: &antt_elab::session::ModuleReport) -> bool {
    !matches!(m.checked_file, antt_elab::session::CheckedFile::Held(how) if how.unopened())
}

/// The summary's clause for the modules of a DIRECTORY check that were left unopened: unchanged, like all that they
/// had read of other modules, and reached by nothing that the run had to check. Empty when there were none.
fn unopened_part(modules: usize, items: usize) -> String {
    match modules {
        0 => String::new(),
        _ => format!(
            "; {modules} of the unchanged module(s) not opened: this run's kernel saw none of their {items} item(s) (--no-cache checks everything)"
        ),
    }
}

/// How much `antt check` says about holes. Errors, notes, undetermined implicits and the
/// `DependsOnUnadmitted` lines are printed in full either way; only the goal blocks differ, and the
/// notes that explain nothing but what those blocks show (`DeclReport::noted_without_goals`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Goals {
    /// one block per hole — its location, context, `⊢` type and boundary: the file NAMED on the
    /// command line (`antt check FILE`), whose holes are the ones being worked on
    Blocks,
    /// no block, only the count in the module's summary line: the modules a file IMPORTS, and
    /// every module of `antt check DIR` without `--goals` — a tree of erased proofs has thousands of holes, and the
    /// list of one module's is what `antt check` on that module's file (or `antt report`) gives
    Counted,
}

/// What [`print_decls`] counted: declarations by status, and the goals (holes) in the has-holes
/// ones — the report's `holes.goals`.
struct Counts {
    admitted: usize,
    rejected: usize,
    holes: usize,
    unsolved: usize,
    outside: usize,
    goals: usize,
}

impl Counts {
    /// Of one file's declarations. An axiom is in none of the counts ([`axioms_in`]).
    fn of(decls: &[antt_elab::session::DeclReport]) -> Counts {
        use antt_elab::session::Status;
        let (mut admitted, mut rejected, mut holes, mut unsolved, mut outside, mut goals) =
            (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
        for d in decls {
            match d.status {
                _ if d.kind == antt_elab::report::DeclKind::None => outside += 1,
                Status::Admitted => admitted += 1,
                // (listed after the summary: [`print_axioms`])
                Status::Axiom => {}
                Status::Rejected | Status::Skipped => rejected += 1,
                Status::HasHoles => holes += 1,
                Status::Unsolved => unsolved += 1,
            }
            // (counted as the report counts them, `HoleCounts`: the goals of declarations whose status
            // IS has-holes; a rejected declaration's leftover holes are not counted — its errors are
            // what is shown — though under `Goals::Blocks` they are still printed)
            if d.status == Status::HasHoles {
                goals += d.goals.len();
            }
        }
        Counts {
            admitted,
            rejected,
            holes,
            unsolved,
            outside,
            goals,
        }
    }
}

/// A module's declaration reports. Of a module LOADED from its cached file there are two kinds, given
/// here in file order as an elaborated module's are: those that the file keeps whole (of its declarations that stand in by
/// their signatures under `--allow-holes`, are axioms, or were plainly skipped), and, for each admitted declaration that has notes, a report
/// with just those (what its artifact kept of them, `antt_elab::artifact::NotedDecl`). So a warm
/// check shows the notes and counts the holes a cold one does, at the same places; the notes'
/// wording is that of the session that elaborated the module.
fn reports_of(
    m: &antt_elab::session::ModuleReport,
) -> std::borrow::Cow<'_, [antt_elab::session::DeclReport]> {
    let Some((_, _, notes)) = m.origin.taken_from_its_file() else {
        return std::borrow::Cow::Borrowed(&m.decls);
    };
    let mut all = m.decls.clone();
    all.extend(notes.iter().map(|d| {
        let mut report = antt_elab::session::DeclReport::new(
            d.name.clone(),
            d.kind,
            d.span,
            antt_elab::session::Status::Admitted,
        );
        report.signature = antt_elab::report::Signature::Admitted;
        report.note_each(d.noted.iter().cloned());
        report
    }));
    all.sort_by_key(|d| d.span.start);
    std::borrow::Cow::Owned(all)
}

/// Prints a warning of the leaves of the file's `use` lines that nothing uses (`antt_elab::session::ModuleReport::unused`), as
/// `FILE:LINE:COL: warning: …`. A warning refuses nothing, and moves no verdict and no exit status. It is printed for the file that was
/// named (`each`), a line for each leaf, or past a few for each line of the text, ten at most; and in a check of a folder for the modules of the libraries that are checked, one line for each
/// file, at its first such leaf: a folder's check says a line of each module, and a large tree has thousands of such leaves.
fn print_unused(
    file: &str,
    src: &str,
    unused: &[antt_elab::span::Span],
    each: bool,
    out: &mut Out,
) {
    // (made at the first warning: most files have none)
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let at = |leaf: &antt_elab::span::Span| {
        let (l, c) = lines.line_col(src, leaf.start);
        format!("{file}:{l}:{c}")
    };
    match unused {
        [first, _, ..] if !each => {
            let leaves: Vec<&str> = unused.iter().map(|leaf| leaf.text(src)).collect();
            let said = antt_elab::report::unused_uses_text(&leaves, file.trim_start_matches("./"));
            out.line(format_args!("{}: warning: {said}", at(first)));
        }
        [_, _, _, _, _, _, ..] => {
            let line = |leaf: &antt_elab::span::Span| lines.line_col(src, leaf.start).0;
            let mut by_line = unused.chunk_by(|a, b| line(a) == line(b));
            for leaves in by_line.by_ref().take(10) {
                let names = Vec::from_iter(leaves.iter().map(|leaf| leaf.text(src)));
                let said = antt_elab::report::unused_on_a_line_text(&names);
                out.line(format_args!("{}: warning: {said}", at(&leaves[0])));
            }
            let rest = by_line.collect::<Vec<_>>().concat();
            if let Some(first) = rest.first() {
                let (at, more) = (at(first), rest.len());
                out.line(format_args!("{at}: warning: nothing in this file uses {more} more name(s) that `use` lines bring in, from here on (`antt report` has each, under `unused_use`)"));
            }
        }
        _ => {
            for leaf in unused {
                let said = antt_elab::report::unused_use_text(leaf.text(src));
                out.line(format_args!("{}: warning: {said}", at(leaf)));
            }
        }
    }
}

/// Prints what else the file's header is warned of, and its paths (`antt_elab::session::ModuleReport::header_warnings`), as `FILE:LINE:COL: warning: …`, a line for each. It is
/// printed where [`print_unused`]'s warnings are.
fn print_header_warnings(
    file: &str,
    src: &str,
    warnings: &[antt_elab::scope::HeaderWarning],
    out: &mut Out,
) {
    // (made at the first warning: most files have none)
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    for w in warnings {
        let (l, c) = lines.line_col(src, w.at().start);
        let said = antt_elab::report::header_warning_text(w);
        out.line(format_args!("{file}:{l}:{c}: warning: {said}"));
    }
}

/// Prints what the session warns of in the native extensions that it enabled (`antt_elab::elab::Table::native_warnings`), as `antt: warning: …`, a line for
/// each, on standard output, as [`print_unused`]'s warnings are. A warning is about the run and about no file, so a check prints it once, after all that it
/// says of the files there. A warning moves no exit status of its own. The extensions that ship draw none.
fn print_native_warnings(table: &antt_elab::elab::Table, out: &mut Out) {
    for w in table.native_warnings() {
        let said = antt_elab::report::native_warning_text(w);
        out.line(format_args!("antt: warning: {said}"));
    }
}

/// Print one file's per-declaration errors, notes, obligations and — under `Goals::Blocks` — goals
/// (and the error that stopped it, if any) as `FILE:LINE:COL: …` lines. It returns [`Counts::of`] the declarations: the
/// counts by status, the count of errors outside any declaration (which are in none of the four),
/// and the number of goals in the holed declarations, printed or not.
fn print_decls(
    file: &str,
    src: &str,
    decls: &[antt_elab::session::DeclReport],
    stopped: Option<&antt_elab::elab::error::ElabError>,
    goals: Goals,
    out: &mut Out,
) -> Counts {
    use antt_elab::session::Status;
    // (made at the first place that is printed: a file that is in order has none)
    let lines = std::cell::LazyCell::new(|| antt_elab::span::LineMap::new(src));
    let at = |span: antt_elab::span::Span| {
        let (l, c) = lines.line_col(src, span.start);
        format!("{file}:{l}:{c}")
    };
    // A declaration that stands as `name = ?`, the hole its whole body and no binder before it: its
    // goal is its signature, and the block adds the unfolded form and the variables of the sections
    // around it. It is a stub nobody is working on: a file of erased proofs has a hundred of them, at
    // two or three thousand characters a block. Their blocks are left out, and a line says so.
    // (At first only where a file had more than three: then proving one of four turned the blocks of the
    // other three on.)
    // Told by the text: the line is `name = ?` and nothing else, it stands as far in as the signature's
    // line (a record literal's field `name = ?` stands further in), and nothing hangs under it (a
    // `where` block: then the proof is being written).
    let erased = |d: &antt_elab::session::DeclReport, g: &antt_elab::report::Goal| {
        let line_start = |at: usize| src[..at].rfind('\n').map_or(0, |n| n + 1);
        let indent = |line: &str| line.len() - line.trim_start_matches(' ').len();
        let (start, end) = (g.span.start as usize, g.span.end as usize);
        let before = &src[line_start(start)..start];
        let line_end = src[end..].find('\n').map_or(src.len(), |n| end + n);
        let under = src[line_end..].lines().find(|l| !l.trim().is_empty());
        // (not a probe, `{! e !}`: one that was not judged has no record either)
        let contents = src[start..end].strip_prefix("{!");
        d.goals.len() == 1
            && g.name.is_none()
            && g.probe.is_none()
            && contents.is_none_or(|e| e.trim_end_matches("!}").trim().is_empty())
            && src[end..line_end].trim().is_empty()
            && (before.trim().strip_suffix('=')).is_some_and(|name| {
                name.trim_end() == antt_elab::names::written(antt_text::names::bare(&d.name))
            })
            && indent(before) == indent(&src[line_start(d.span.start as usize)..])
            && under.is_none_or(|l| indent(l) <= indent(before))
    };
    const BARE_NAMED: usize = 3;
    let bare: Vec<usize> = (decls.iter())
        .flat_map(|d| d.goals.iter().map(move |g| (d, g)))
        .filter(|(d, g)| erased(d, g))
        .map(|(_, g)| lines.line_col(src, g.span.start).0)
        .collect();
    let bare = if goals == Goals::Blocks {
        bare
    } else {
        Vec::new()
    };
    // (the `use` lines that several goals suppose are said once, below the last)
    let blocks: Vec<&antt_elab::report::Goal> = (decls.iter().filter(|_| goals == Goals::Blocks))
        .flat_map(|d| d.goals.iter().filter(|g| !erased(d, g)))
        .collect();
    let gathered = (blocks.iter().filter(|g| !g.uses.is_empty()).count() > 1)
        .then(|| antt_elab::report::lines_for_all(&blocks))
        .flatten()
        .filter(|lines| !lines.is_empty());
    let cascades = antt_elab::report::cascades(decls);
    for (i, d) in decls.iter().enumerate() {
        // the declarations not checked because another was not admitted: one line per root
        // cause, at the first of them
        if let Some(c) = cascades.iter().find(|c| c.first == i) {
            // (of a module whose goals are only counted, one that the named file imports or any module
            // of `antt check DIR`, the cause and the count are what matters)
            let shown = if goals == Goals::Blocks { 12 } else { 3 };
            let words = c.words(decls, shown);
            out.line(format_args!("{}: DependsOnUnadmitted: {words}", at(d.span)));
        }
        let folded = antt_elab::report::Cascade::holds(d);
        for e in if folded { &[][..] } else { &d.errors[..] } {
            // (a scope error outside any declaration group has no name to cite)
            let declaration = antt_elab::names::shown(&d.name);
            // (a task's step or memory limit, not the machine's; said at the end of the message's first line, since the message can
            // be cut short)
            let limit = e.kind.name() == "ResourceLimit"
                && ["stopped at the step limit", "outgrew the memory limit"]
                    .iter()
                    .any(|l| e.message.finding().contains(l));
            let guide = if limit {
                " — what to try: docs/slow-checks.md in antt's source tree"
            } else {
                ""
            };
            let flags = antt_elab::message::antt_syntax::the_commands_flags(&e.message);
            print_in_lines(
                e,
                &format!("{}: {}: ", at(e.span), e.kind.name()),
                &format!("{flags}{guide}"),
                &declaration,
                out,
            );
        }
        // (where the goals are counted and not shown, the notes that explain nothing else are left out)
        let notes = match goals {
            Goals::Blocks => d.noted.clone(),
            Goals::Counted => d.noted_without_goals(),
        };
        for note in &notes {
            // (The refusal of a `mutual` block and the notes on it are all in the report of one member, and a note's place can lie in
            // another member's text. Such a note is labeled by that member. It is the last declaration whose name stands at or
            // before the note's place, a report's span being its name. It is taken for a member of the same refused block if it is
            // rejected with no error of its own, while this report has one. Every other note keeps this report's name.)
            let stands_in = (decls.iter())
                .filter(|r| !r.name.is_empty() && r.span.start <= note.at.start)
                .max_by_key(|r| r.span.start)
                .filter(|r| {
                    !d.errors.is_empty() && r.status == Status::Rejected && r.errors.is_empty()
                })
                .unwrap_or(d);
            print_note(
                note,
                &at(note.at).to_string(),
                &antt_elab::names::shown(&stands_in.name),
                out,
            );
        }
        if goals == Goals::Blocks {
            let mut before: Option<&antt_elab::report::Goal> = None;
            for g in &d.goals {
                if !bare.is_empty() && erased(d, g) {
                    continue;
                }
                let hole = g
                    .name
                    .as_deref()
                    .map_or("?".to_string(), |n| format!("?{n}"));
                out.line(format_args!(
                    "{}: goal {hole} in `{}`",
                    at(g.span),
                    antt_elab::names::shown(&d.name)
                ));
                let mut shown = g.clone();
                shown.uses.retain(|_| gathered.is_none());
                let text = antt_elab::report::goal_text_after(&shown, before.replace(g));
                out.text(format_args!("{text}"));
                let shows = antt_elab::report::holes_shown_text(g, |place| at(place).to_string());
                if !shows.is_empty() {
                    out.text(format_args!("{shows}"));
                }
            }
        }
        for block in antt_elab::report::obligations_text(&d.name, &d.obligations, at) {
            out.text(format_args!("{block}"));
        }
    }
    if let (Some(lines), Some(last)) = (&gathered, blocks.last()) {
        let said = antt_elab::report::to_paste(lines);
        out.line(format_args!(
            "{}: for each goal above: {said}",
            at(last.span)
        ));
    }
    if !bare.is_empty() {
        let first: Vec<String> = bare.iter().take(BARE_NAMED).map(usize::to_string).collect();
        let (they, at, one, all) = match bare.len() {
            1 => ("1 declaration is".to_string(), "line", "it", "it"),
            n if n <= BARE_NAMED => (format!("{n} declarations are"), "lines", "one", "them all"),
            n => (
                format!("{n} declarations are"),
                "the first at lines",
                "one",
                "them all",
            ),
        };
        out.line(format_args!(
            "{file}: {they} a bare `name = ?` ({at} {}): no goal block (it would hold the signature again, its unfolded form, the section's variables). To see {one}: name the hole, `name = ?h`, or write the binders, `name x y = ?`. `antt report` has {all}",
            first.join(", ")
        ));
    }
    let resting: Vec<_> = (decls.iter())
        .filter(|d| d.status == Status::Admitted && !d.depends_on_refused.is_empty())
        .collect();
    if let Some(first) = resting.first() {
        let shown = |name| antt_elab::names::shown(name);
        let named: Vec<String> = (resting.iter().take(BARE_NAMED))
            .map(|d| {
                format!(
                    "{} (on {})",
                    shown(&d.name),
                    shown(&d.depends_on_refused[0])
                )
            })
            .collect();
        let more = if resting.len() > BARE_NAMED {
            ", …"
        } else {
            ""
        };
        out.line(format_args!(
            "{}: note: {} admitted declaration(s) rest on a refused definition, or on one that left something undetermined, and are not proved yet: {}{more}",
            at(first.span),
            resting.len(),
            named.join(", ")
        ));
    }
    if let Some(e) = stopped {
        print_in_lines(
            e,
            &format!("{}: {}: ", at(e.span), e.kind.name()),
            &antt_elab::message::antt_syntax::the_commands_flags(&e.message),
            "",
            out,
        );
    }
    Counts::of(decls)
}

/// Prints what `e` says, in lines ([`antt_elab::report::laid_out`]): the first between `before` and `after`, the others as they are.
/// `declaration`: the name of the declaration that is refused, or nothing. A refusal that fits one line ends in it, "(in `t`)". Any other
/// begins with it, "in `t`: ", where it is seen by a reader who cuts the line.
fn print_in_lines(
    e: &antt_elab::elab::error::ElabError,
    before: &str,
    after: &str,
    declaration: &str,
    out: &mut Out,
) {
    let (first_of_all, last_of_all) = match declaration {
        "" => (String::new(), String::new()),
        name if let Some(block) = name.strip_suffix(".module.@generated") => (
            format!("in the first line of `{block}`: "),
            format!(" (in the first line of `{block}`)"),
        ),
        name => (format!("in `{name}`: "), format!(" (in `{name}`)")),
    };
    let around = before.len() + after.len() + last_of_all.len();
    let lines = e.lines(around);
    let (first, others) = lines
        .split_first()
        .map_or(("", &[][..]), |(f, o)| (&**f, o));
    match others.is_empty() && around + first.len() <= antt_elab::report::LINE {
        true => out.line(format_args!("{before}{first}{after}{last_of_all}")),
        false => out.line(format_args!("{before}{first_of_all}{first}{after}")),
    }
    for line in others {
        out.line(format_args!("{line}"));
    }
}

/// Prints `note`, which stands at `place` and is about `declaration`, in lines ([`antt_elab::report::note_laid_out`]). It begins `PLACE: note: `, or
/// `PLACE: warning: ` for a note that is a warning ([`antt_elab::report::NoteKind::is_a_warning`]), and then the
/// note's own first words, which may be fixed. The declaration's name, "(in \`t\`)", ends the first sentence. So where that sentence fits its line,
/// the first line by itself has the form of a note of one line, for whoever reads the output line by line. The other lines are two spaces in, as a
/// refusal's are.
fn print_note(note: &antt_elab::report::Note, place: &str, declaration: &str, out: &mut Out) {
    let kind = match note.kind.is_a_warning() {
        true => "warning",
        false => "note",
    };
    let before = format!("{place}: {kind}: ");
    let label = format!(" (in `{declaration}`)");
    let lines = antt_elab::report::note_laid_out(&note.words(), before.len(), &label);
    for (k, line) in lines.iter().enumerate() {
        out.line(format_args!("{}{line}", if k == 0 { &*before } else { "" }));
    }
}

/// `antt print X.decls.oantt`: a module's record pack (`antt_elab::records`) — its header lines,
/// then a line per record and per read. Exit 2 if it is not a pack of a format this build reads,
/// or is damaged.
fn print_records(file: &str, bytes: &[u8], out: &mut Out) -> ExitCode {
    match antt_elab::records::print(bytes) {
        Ok(text) => {
            out.text(format_args!("{text}"));
            ExitCode::SUCCESS
        }
        Err(e) => {
            say(format_args!(
                "antt: {file}: cannot list this record pack: {e}"
            ));
            ExitCode::from(2)
        }
    }
}

/// `antt print X.oantt`: the artifact's header lines, then its items as
/// `antt_text::binary::print` lists them, then its recorded reads of other modules in words. Exit 2, with nothing on stdout,
/// if it is not an artifact this build can decode (an older format, a damaged file); exit 3 if nothing is wrong
/// with it and an item is passed over, being nested too deep for the stack or too large to write out.
fn print_artifact(file: &str, bytes: Vec<u8>, mut out: Out) -> ExitCode {
    let header = match antt_elab::artifact::Header::parse(&bytes) {
        Ok(h) => h,
        Err(e) => {
            say(format_args!(
                "antt: {file}: not a checked-module artifact this build can read ({e})"
            ));
            return ExitCode::from(2);
        }
    };
    // a source-only marker (no body, no digest): its header lines are all there is
    if header.source_only {
        out.text(format_args!(
            "{}",
            String::from_utf8_lossy(&bytes[..header.body_start])
        ));
        return out.ends(ExitCode::SUCCESS);
    }
    if let Err(e) = header.intact(&bytes) {
        say(format_args!("antt: {file}: {e}"));
        return ExitCode::from(2);
    }
    // printing recurses as deep as the terms: on the kernel's large stack (the header lines are
    // printed there too, so that a run that cannot have the thread prints nothing but why)
    let file = file.to_string();
    printing_on_kernel_stack(out, move |stack, _, out| {
        // (nothing is written before all of it is known to be printable)
        let refused = |why: String| {
            say(format_args!("antt: {file}: {why}"));
            ExitCode::from(2)
        };
        // (a part of a module holds its items cluster by cluster: `antt_elab::carried`)
        let bodies = match header.part {
            None => vec![(None, header.kernel_items(&bytes).to_vec())],
            Some(_) => match antt_elab::carried::listed(&header, &bytes) {
                Ok(clusters) => (clusters.into_iter())
                    .map(|(key, items)| (Some(key), items))
                    .collect(),
                Err(e) => return refused(e),
            },
        };
        let (mut text, mut passed_over) = (String::new(), Vec::new());
        for (key, items) in bodies {
            if let Some(key) = key {
                // (a cluster of rows alone has a key that says so)
                let cluster = if key.starts_with("rows of ") {
                    ""
                } else {
                    "cluster "
                };
                text += &format!("-- {cluster}{}\n", antt_text::names::stated(&key));
            }
            match antt_text::binary::print_passing_over(&items, stack) {
                Ok((listing, left)) => {
                    text += &listing;
                    passed_over.extend(left);
                }
                Err(e) => return refused(e.to_string()),
            }
        }
        // the reads blob at the body's end (format 12), in words
        let reads = match header.parsed_reads(&bytes) {
            Ok(reads) => reads,
            Err(e) => return refused(e.to_string()),
        };
        out.text(format_args!(
            "{}",
            String::from_utf8_lossy(&bytes[..header.body_start])
        ));
        out.text(format_args!("{text}"));
        match reads {
            Some(reads) => {
                out.line(format_args!(
                    "-- reads of other modules' items ({}):",
                    reads.len()
                ));
                for antt_elab::artifact::OwnedRead { read: r, owner } in &reads {
                    // (a name in a comment line is written by its pieces: it cannot end the line)
                    out.line(format_args!(
                        "--   {:<12} {} {}…{}",
                        r.kind.word(),
                        antt_text::names::stated(&r.name),
                        &r.hash.to_hex()[..12],
                        (owner.as_deref()).map_or(String::new(), |module| format!(
                            " of {}",
                            antt_text::names::stated(module)
                        ))
                    ));
                }
            }
            None => out.line(format_args!(
                "-- reads of other modules' items: not recorded"
            )),
        }
        (passed_over.iter()).for_each(|e| say(format_args!("antt: {file}: {e}")));
        match passed_over.is_empty() {
            true => ExitCode::SUCCESS,
            false => ExitCode::from(COULD_NOT_TELL),
        }
    })
}

/// `antt print --json FILE.oantt… | FILE.iantt… | DIR…`: each checked file as ONE LINE of JSON on stdout, by antt's own reader ([`antt_elab::artifact::Header::json`];
/// docs/tooling.md, "A checked file as JSON", names each key), so that no program need decode the format by itself. The files come in the order given; of a
/// folder, every `.oantt` file in it or below it, by path, but for the record packs. An interface has a line for each of its parts. The kernel items are not given: [`print_artifact`] lists them.
///
/// No file is half-read. One that cannot be read, is of another format or is damaged has a line that says so in its place ([`Refused`]), and why on stderr too;
/// the run goes on, and then ends with exit status 2. On up to `jobs` threads: the files have nothing to do with one another. A reader that goes away is no failure, as
/// for any print ([`written_out`]): nothing more is written, and the run goes on through its files, so that a file refused after that point is still named on stderr and still makes the exit
/// status 2.
fn print_json(paths: &[String], jobs: usize) -> ExitCode {
    // each file, with whether it was named itself; or what is refused before any file is read
    let mut given: Vec<Given> = Vec::new();
    for path in paths.iter().map(std::path::PathBuf::from) {
        if !path.is_dir() {
            given.push((path, Ok(true)));
            continue;
        }
        let below = cached_files_below(&path);
        if below.is_empty() {
            let why = "this folder holds no .oantt file".to_string();
            given.push((path, Err(Refused::unread(why))));
        }
        given.extend(below);
    }
    let line_of = |(file, named): &Given| match named {
        Ok(named) => json_line(file, *named),
        Err(refused) => Some(Err(refused.clone())),
    };
    let (mut any_refused, mut is_read) = (false, true);
    // (a bound, so that no number given makes a thread for each file)
    let jobs = jobs.clamp(1, 64);
    // (so many at a time that what waits to be printed stays small)
    for some in given.chunks(jobs * 32) {
        let each = some.len().div_ceil(jobs);
        let lines: Vec<_> = std::thread::scope(|threads| {
            let shares: Vec<_> = (some.chunks(each))
                .map(|share| threads.spawn(move || share.iter().map(line_of).collect::<Vec<_>>()))
                .collect();
            (shares.into_iter())
                .flat_map(|share| {
                    share
                        .join()
                        .unwrap_or_else(|p| std::panic::resume_unwind(p))
                })
                .collect()
        });
        let mut text = String::new();
        for ((file, _), line) in some.iter().zip(lines) {
            match line {
                Some(Ok(line)) => text += &line,
                Some(Err(refused)) => {
                    text += &(keys_sorted(refused.line(file)).to_string() + "\n");
                    say(format_args!("antt: {}: {}", file.display(), refused.why));
                    any_refused = true;
                }
                None => {}
            }
        }
        if is_read {
            match written_out_to_a_reader("print", &text) {
                Ok(still) => is_read = still,
                Err(code) => return code,
            }
        }
    }
    ExitCode::from(if any_refused { 2 } else { 0 })
}

/// Why [`print_json`] gives nothing of a file, with what tells the reasons apart as data.
#[derive(Clone)]
struct Refused {
    why: String,
    /// the format's number that the file states, if it is a checked file or a source-only mark of any format: this build's, in a file that is damaged
    format: Option<u32>,
    /// the file begins as a record pack does
    record_pack: bool,
}

impl Refused {
    /// Of what could not be read at all.
    fn unread(why: String) -> Refused {
        Refused {
            why,
            format: None,
            record_pack: false,
        }
    }

    /// The line that stands in the file's place.
    fn line(&self, file: &std::path::Path) -> serde_json::Value {
        let file = file.display().to_string();
        let mut line =
            serde_json::json!({"file": file, "refused": self.why, "format": self.format});
        if self.record_pack {
            line["kind"] = "record-pack".into();
        }
        line
    }
}

/// What [`print_json`] was given: a file, with whether it was named itself or found in a folder; or a folder or a file of which nothing can be had, with the reason.
type Given = (std::path::PathBuf, Result<bool, Refused>);

/// Every file in `dir` or below it whose name ends in `.oantt`, by path. No link to a folder is followed. A folder that cannot be listed stands among them, refused: it
/// costs what lies in it, and no other file.
fn cached_files_below(dir: &std::path::Path) -> Vec<Given> {
    let (mut folders, mut found): (_, Vec<Given>) = (vec![dir.to_path_buf()], Vec::new());
    while let Some(folder) = folders.pop() {
        let listed = std::fs::read_dir(&folder).and_then(|entries| {
            (entries.map(|entry| entry.and_then(|e| Ok((e.file_type()?.is_dir(), e.path())))))
                .collect::<std::io::Result<Vec<_>>>()
        });
        match listed {
            Ok(entries) => {
                for (is_a_folder, path) in entries {
                    match is_a_folder {
                        true => folders.push(path),
                        false if path.extension().is_some_and(|e| e == "oantt") => {
                            found.push((path, Ok(false)))
                        }
                        false => {}
                    }
                }
            }
            Err(e) => {
                let why = format!("cannot list this folder: {e}");
                found.push((folder, Err(Refused::unread(why))));
            }
        }
    }
    found.sort_by(|a, b| a.0.cmp(&b.0));
    found
}

/// The line of [`print_json`] for `file` (of an interface, the lines), or why it is refused. `None`: it is a record pack that was not `named` itself, but lies in a folder that was.
fn json_line(file: &std::path::Path, named: bool) -> Option<Result<String, Refused>> {
    use std::io::Read;
    // (a pack is known by how it begins, and no more of it is read: packs are half of a cache's bytes)
    const PACK: &[u8] = b"--@ antt-records ";
    let mut bytes = Vec::new();
    let read = std::fs::File::open(file).and_then(|mut f| {
        (&mut f).take(PACK.len() as u64).read_to_end(&mut bytes)?;
        match bytes == PACK {
            true => Ok(0),
            false => f.read_to_end(&mut bytes),
        }
    });
    if let Err(e) = read {
        return Some(Err(Refused::unread(format!("cannot read it: {e}"))));
    }
    if bytes == PACK {
        return named.then(|| {
            Err(Refused {
                why: "`--json` gives a module's checked file, and this is a record pack: `antt print` without the flag lists it".into(),
                format: None,
                record_pack: true,
            })
        });
    }
    let line = |bytes: &[u8], root: Option<&str>| {
        let read = antt_elab::artifact::Header::parse(bytes)
            .map_err(|e| format!("not a checked-module artifact this build can read ({e})"))
            .and_then(|header| header.json(bytes));
        match read {
            Ok(mut doc) => {
                doc["antt"] = antt_json();
                doc["file"] = file.display().to_string().into();
                if let Some(root) = root {
                    doc["root"] = root.into();
                }
                Ok(keys_sorted(doc).to_string() + "\n")
            }
            Err(why) => Err(Refused {
                why,
                format: antt_elab::artifact::stated_format(bytes),
                record_pack: false,
            }),
        }
    };
    if file.extension().is_none_or(|it| it != "iantt") {
        return Some(line(&bytes, None));
    }
    let listed = antt_elab::interface::listed(&bytes).map_err(Refused::unread);
    Some(listed.and_then(|(root, parts)| {
        let of_a_part = |(module, part): (&String, &Vec<u8>)| {
            line(part, Some(&root)).map_err(|it| Refused {
                why: format!("its part of module {module}: {}", it.why),
                ..it
            })
        };
        parts.iter().map(of_a_part).collect()
    }))
}

/// The front end for core texts.
fn core_text(
    pool: antt_text::Pool,
    stack: antt_terms::StackBudget,
    kernel: Option<kernel::Given>,
) -> antt_text::ide::CoreText {
    let open = move |g: antt_terms::Globals| {
        let chosen = Chosen::of(kernel, g.limits(), NativeSet::default());
        chosen.expect("no extension").core_session(g)
    };
    antt_text::ide::CoreText::on(pool, stack, Box::new(open))
}

/// The front ends the editor commands answer from: the core text format (`.core.antt`, kernel
/// fixtures included; checking on `core`'s pool of threads) and the surface language (every
/// other `.antt`). Their claims are disjoint, so the order is immaterial.
fn front_ends<'a>(
    core: &'a antt_text::ide::CoreText,
    surface: &'a antt_elab::ide::Surface,
) -> [&'a dyn antt_ide::FrontEnd; 2] {
    [core, surface]
}

/// `antt report FILE`: the check of a surface file as ONE JSON document on stdout
/// (docs/elaborator/s7-report-and-formatter.md §7.1–§7.2): `antt`, `file`, `verdict` (one of
/// §7.1's four values), `declarations` — each with name (empty for a scope error
/// outside any group), kind, the declaring name's span, signature, status
/// (admitted/has-holes/unsolved/rejected/skipped), `depends_on_unadmitted`, `steps`, `memory`,
/// `counters`, goals (§7.2 `Goal`: structured context, cofibration, `Shown` goal, boundary,
/// probe), obligations (§7.2 `Obligation`: origin, constraints with their stuck reason,
/// `decided_by`), errors (kind/span/message), `notes` and `auxiliary` —, `counters` summed over
/// the file (the two peak figures: the largest), `stopped`, `modules`, and `origin` with `reused_declarations` on the file and on each
/// of `modules` (these and `notes` are this build's additions to §7.1; `imports` with hashes,
/// `lowering`, `first_difference` and the info tree are not built).
/// `antt check` prints the same information as text. Exit status as for `check`: 0 iff the verdict
/// is `accepted` or `accepted:with-axioms` (`axioms` lists those that the file declares or rests on) — or, under `--allow-holes`,
/// the verdict is `accepted:with-holes`: every declaration admitted or a holed one admitted by
/// its signature (its `status` still `has-holes`, `assumed` true, its users checked, and they and
/// all that rests on them carrying it in their `depends_on_holes`); `holes` counts the holed
/// declarations and their goals, on the
/// file and on each of `modules`. `trust` says, for the whole session (the file and every module
/// its imports read), which kernel items were admitted by their type alone (of the axioms, those in `axioms`), which of this file's
/// were installed without a check and how many elsewhere, and the native extensions enabled
/// (`antt_elab::session::trust_over`); which modules' elaboration was taken from the cache; and
/// the step and memory limits, when they are not the defaults.
fn report(file: &str, opts: CheckOptions) -> ExitCode {
    use antt_elab::report::{goal_json, span_json};
    use serde_json::json;
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            say(format_args!("antt report: cannot read {file}: {e}"));
            return ExitCode::from(2);
        }
    };
    if !antt_elab::ide::is_surface(file) {
        say(format_args!(
            "antt report: {file} is not a surface-language file (core-format files have no report yet)"
        ));
        return ExitCode::from(2);
    }
    let (flagged, stack, advice) = (opts.natives, opts.limits.stack, !opts.no_advice);
    let opts = CheckOptions {
        for_a_report: true,
        session_wanted: false,
