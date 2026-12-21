// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A second reading of coverage. antt compiles a function's clauses to eliminators; the kernel types
//! the result, but that the clauses are ALL the cases is the word of the compiler of matches
//! alone. This test reads coverage a
//! second time, from the parsed and scoped source, with code that shares nothing with the compiler
//! (`crates/antt-matches`), and compares the two verdicts on every function by clauses, and
//! on the cases of every `elim` expression, of the trees it is given. It is still not the kernel's
//! word: the two readings would have to fail alike.
//!
//! RED, and the test fails naming file and function: antt admits what this reading finds a case
//! missing in, or antt reports `MissingCases` where this reading finds every case covered. Where this
//! reading cannot decide it counts the function under the reason and never guesses.
//!
//! How sharp it is on a tree's own code is measured in the same run: of every function on which the
//! two agree, each clause is left out in turn and the rest read again. The figures printed per tree
//! say how often the reading then finds the case missing, how often it cannot decide (there a slip
//! of the compiler's would go unseen), and how often the rest still covers; about each of the last,
//! antt is asked what it makes of the text without that clause, and `MissingCases` there is RED too.
//!
//! The trees: the repository's `lib`, `bench`, `port/*`, `fixtures/surface/{accept,reject}`, and every
//! directory named in the environment variable `ANTT_COVER_TREES` (colon-separated). With
//! `ANTT_COVER_LIST` set, every clause that can be left out is listed by name. To ask about files of
//! one's own: `ANTT_COVER_EACH=dir:dir` reads those directories ALONE and prints, for each function
//! and each `elim` expression, both verdicts on a line that begins `EACH`.
//!
//! The test fails on RED, on a job that panics, on a `MissingCases` of antt's that it cannot lay to a
//! function, and if it compares next to nothing. Every other count is printed only, per tree in words
//! and once more as JSON on the last line, which begins `COVERAGE-JSON`.
//!
//! `read.rs` gets the patterns and declarations out of a text, `decide.rs` decides, `strikes.rs` shows
//! on small programs that the test bites.

mod decide;
#[path = "../../../antt-elab/tests/common/internal.rs"]
mod internal;
mod read;
mod strikes;

use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use antt_elab::ast::TmRef;
use antt_elab::elab::error::{ElabError, ElabErrorKind};
use antt_elab::project::{PROJECT_FILE, Project};
use antt_elab::scope::Clause;
use antt_elab::session::{self, CheckOptions, DeclReport, ProjectModules, Status};
use antt_elab::span::Span;

use decide::{Reading, Verdict, Why};
use read::{Function, Module, Reader};

/// What antt said of one function's clauses, or of one `elim` expression's cases.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Antt {
    Admits,
    /// `MissingCases`, reported at these very clauses or cases
    MissingCases,
    /// The declaration was not admitted for another reason: another error, a hole, a declaration it
    /// waits on, a `MissingCases` reported elsewhere in it.
    Otherwise,
}

/// The comparisons made in one tree, over functions by clauses or over `elim` expressions.
#[derive(Default)]
pub struct Tally {
    pub read: usize,
    /// functions in which no pattern is a constructor or a tuple: they cover whatever the types
    /// are, and are counted in `agreed_covered` too
    pub only_variables: usize,
    pub agreed_covered: usize,
    pub agreed_missing: usize,
    /// of the agreed, those where some column's type was unread and its sort was taken from the
    /// constructors that the patterns name
    pub by_patterns: usize,
    /// antt did not admit the declaration, for a reason other than this coverage: not compared
    pub not_compared: usize,
    /// per reason: how many, and the first one's place
    pub undecided: BTreeMap<Why, (usize, String)>,
    pub red: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.read += other.read;
        self.only_variables += other.only_variables;
        self.agreed_covered += other.agreed_covered;
        self.agreed_missing += other.agreed_missing;
        self.by_patterns += other.by_patterns;
        self.not_compared += other.not_compared;
        for (why, (n, example)) in other.undecided {
            self.undecided.entry(why).or_insert((0, example)).0 += n;
        }
        self.red.extend(other.red);
    }

    /// Compare the two verdicts on one function's clauses or one `elim`'s cases.
    pub fn compare(&mut self, place: &str, antt: Antt, reading: Reading) {
        self.read += 1;
        let agreed = usize::from(reading.by_patterns);
        match (antt, reading.verdict) {
            (Antt::Otherwise, _) => self.not_compared += 1,
            (_, Verdict::Undecided(why)) => {
                self.undecided.entry(why).or_insert((0, place.to_string())).0 += 1;
            }
            (Antt::Admits, Verdict::Covered) => {
                self.agreed_covered += 1;
                self.by_patterns += agreed;
            }
            (Antt::MissingCases, Verdict::Missing(_)) => {
                self.agreed_missing += 1;
                self.by_patterns += agreed;
            }
            (Antt::Admits, Verdict::Missing(row)) => self.red.push(format!(
                "{place}: antt admits it, and the second reading finds nothing for: {row}"
            )),
            (Antt::MissingCases, Verdict::Covered) => self.red.push(format!(
                "{place}: antt reports MissingCases, and the second reading finds every case covered"
            )),
        }
    }

    /// How many got a verdict from both, those apart whose patterns are all variables.
    fn compared(&self) -> usize {
        self.agreed_covered - self.only_variables + self.agreed_missing + self.red.len()
    }

    fn json(&self) -> serde_json::Value {
        let undecided: serde_json::Map<String, serde_json::Value> = (self.undecided.iter())
            .map(|(why, (n, _))| (format!("{why:?}"), (*n).into()))
            .collect();
        serde_json::json!({
            "read": self.read,
            "agreed_covered": self.agreed_covered,
            "only_variables": self.only_variables,
            "agreed_missing": self.agreed_missing,
            "by_patterns": self.by_patterns,
            "not_compared": self.not_compared,
            "undecided": undecided,
            "red": self.red.len(),
        })
    }

    fn line(&self, what: &str) -> String {
        let undecided: usize = self.undecided.values().map(|(n, _)| n).sum();
        let mut line = format!(
            "{} {what}: {} agreed covered ({} with variables only), {} agreed missing (in {} of the agreed some column's data type was read off its patterns), {} not compared, {undecided} undecided, {} RED",
            self.read,
            self.agreed_covered,
            self.only_variables,
            self.agreed_missing,
            self.by_patterns,
            self.not_compared,
            self.red.len(),
        );
        for (why, (n, example)) in &self.undecided {
            line.push_str(&format!(
                "\n      undecided {n}: {} (e.g. {example})",
                why.words()
            ));
        }
        line
    }
}

/// Everything counted in one tree.
#[derive(Default)]
struct Tree {
    clauses: Tally,
    elims: Tally,
    /// texts that antt itself stopped on (a parse error, an import it cannot resolve): what it
    /// reported before the stop is compared, the rest is nobody's
    antt_stopped: usize,
    /// texts that only THIS reading's parse or scope pass stopped on, and declaration groups that
    /// only it could not read although antt admitted them: nothing of them is read
    stopped: Vec<String>,
    unscoped: Vec<String>,
    /// functions for whose declaration antt gave no report
    unreported: Vec<String>,
    /// `elim` expressions outside functions with clauses (in data and record declarations, say),
    /// which this reading does not read
    elims_elsewhere: usize,
    /// jobs that panicked, antt's session or this reading, and faults of antt's own that its reports show: the test fails
    panicked: Vec<String>,
    /// under `ANTT_COVER_EACH`: both verdicts on each function and each `elim` expression, a line each
    each: Vec<String>,
    /// texts in which a `MissingCases` of antt's could not be laid to any function: it would go
    /// uncompared, so the test fails
    unplaced: Vec<String>,
    /// How sharp the reading is on this tree's own code. Of every function agreed covered that has
    /// two clauses or more and some constructor or tuple pattern, each clause was left out in turn
    /// and the rest read again (antt is not asked): how often the reading then finds a case
    /// missing, cannot decide, or still finds the clauses covering (the case left out is excused by
    /// an empty argument, or another clause overlaps it).
    struck_missing: usize,
    struck_undecided: BTreeMap<Why, usize>,
    /// … and of those, the ones that antt, asked about the text without that clause, admits too
    struck_covered_with_antt: Vec<String>,
    /// … and the rest, each with what antt said instead (a `MissingCases` there is RED)
    struck_covered: Vec<String>,
}

/// A clause that the reading does not miss when it is left out.
struct Spare {
    place: String,
    /// where the name of the declaration stands under which antt reports the function
    owner: Span,
    function: Span,
    clause: Span,
}

impl Tree {
    fn add(&mut self, other: Tree) {
        self.clauses.add(other.clauses);
        self.elims.add(other.elims);
        self.antt_stopped += other.antt_stopped;
        self.stopped.extend(other.stopped);
        self.unscoped.extend(other.unscoped);
        self.unreported.extend(other.unreported);
        self.unplaced.extend(other.unplaced);
        self.each.extend(other.each);
        self.elims_elsewhere += other.elims_elsewhere;
        self.panicked.extend(other.panicked);
        self.struck_missing += other.struck_missing;
        for (why, n) in other.struck_undecided {
            *self.struck_undecided.entry(why).or_default() += n;
        }
        self.struck_covered_with_antt
            .extend(other.struck_covered_with_antt);
        self.struck_covered.extend(other.struck_covered);
    }

    fn json(&self) -> serde_json::Value {
        let undecided: serde_json::Map<String, serde_json::Value> = (self.struck_undecided.iter())
            .map(|(why, n)| (format!("{why:?}"), (*n).into()))
            .collect();
        serde_json::json!({
            "functions": self.clauses.json(),
            "elims": self.elims.json(),
            "not_read": {
                "texts_antt_stopped_on": self.antt_stopped,
                "texts_only_the_reading_stopped_on": self.stopped.len(),
                "groups_only_the_reading_could_not_scope": self.unscoped.len(),
                "functions_without_a_report": self.unreported.len(),
                "elims_outside_functions_with_clauses": self.elims_elsewhere,
            },
            "a_clause_left_out": {
                "found_missing": self.struck_missing,
                "undecided": undecided,
                "still_covered_and_antt_admits": self.struck_covered_with_antt.len(),
                "still_covered_otherwise": self.struck_covered.len(),
            },
        })
    }

    fn lines(&self, tree: &str) -> String {
        let mut lines = format!(
            "COVERAGE {tree}: {}\n  and {}\n  not read: {} text(s) antt stopped on, {} text(s) only this reading stopped on, {} group(s) only it could not read, {} function(s) without a report, {} elim expression(s) outside functions with clauses\n  a clause left out: {} time(s) found missing, {} undecided, {} still covered and antt admits it so too, {} still covered otherwise",
            self.clauses.line("function(s) by clauses"),
            self.elims.line("elim expression(s)"),
            self.antt_stopped,
            self.stopped.len(),
            self.unscoped.len(),
            self.unreported.len(),
            self.elims_elsewhere,
            self.struck_missing,
            self.struck_undecided.values().sum::<usize>(),
            self.struck_covered_with_antt.len(),
            self.struck_covered.len(),
        );
        for (why, n) in &self.struck_undecided {
            lines.push_str(&format!("\n      then undecided {n}: {}", why.words()));
        }
        for first in [&self.stopped, &self.unscoped, &self.unreported]
            .into_iter()
            .filter_map(|v| v.first())
        {
            lines.push_str(&format!("\n      e.g. {first}"));
        }
        lines
    }
}

fn within(outer: Span, at: Span) -> bool {
    outer.start <= at.start && at.end <= outer.end
}

/// What antt said of each thing read of `f`, from the report of the declaration `f` belongs to: of
/// its clauses, then of the `elim` expressions `nodes`. A `MissingCases` error belongs to the
/// innermost `elim` expression it is reported inside; inside none, to the innermost function whose
/// text it is reported inside. Last, how many such errors were found to belong to `f`.
fn antt_says(
    f: &Function,
    all: &[Function],
    nodes: &[TmRef],
    report: &DeclReport,
) -> (Antt, Vec<Antt>, usize) {
    if report.status == Status::Admitted {
        return (Antt::Admits, vec![Antt::Admits; nodes.len()], 0);
    }
    let span = |n: &TmRef| f.home.ast.span(*n);
    let (mut clauses, mut elims) = (Antt::Otherwise, vec![Antt::Otherwise; nodes.len()]);
    let mut placed = 0;
    for e in report
        .errors
        .iter()
        .filter(|e| e.kind == ElabErrorKind::MissingCases)
    {
        let deeper = |g: &Function| {
            g.owner == f.owner
                && g.name != f.name
                && within(f.extent(), g.extent())
                && within(g.extent(), e.span)
        };
        if !within(f.extent(), e.span) || all.iter().any(deeper) {
            continue;
        }
        placed += 1;
        let holding = (0..nodes.len()).filter(|&k| within(span(&nodes[k]), e.span));
        match holding.min_by_key(|&k| span(&nodes[k]).end - span(&nodes[k]).start) {
            Some(k) => elims[k] = Antt::MissingCases,
            None => clauses = Antt::MissingCases,
        }
    }
    (clauses, elims, placed)
}

/// Read every function of one text and compare with antt's reports of the same text. What comes
/// back: the clauses that the reading does not miss when they are left out.
fn compare_text(
    tree: &mut Tree,
    reader: &Reader,
    shown: &str,
    module: &Module,
    reports: &[DeclReport],
    each: bool,
) -> Vec<Spare> {
    let (mut spares, mut placed): (Vec<Spare>, usize) = (Vec::new(), 0);
    tree.elims_elsewhere += module.elims_elsewhere;
    let both = |place: &str, reading: &Reading, report: &DeclReport, antt: Antt| {
        let read = match &reading.verdict {
            Verdict::Covered => "covered".to_string(),
            Verdict::Missing(row) => format!("MISSING {row}"),
            Verdict::Undecided(why) => format!("undecided ({})", why.words()),
        };
        let by = if reading.by_patterns {
            ", some column's data type read off its patterns"
        } else {
            ""
        };
        let first = report.errors.first().map_or(String::new(), |e| {
            format!(", first error {}", e.kind.name())
        });
        let compared = match antt {
            Antt::Admits => "compared as admitted",
            Antt::MissingCases => "compared as MissingCases",
            Antt::Otherwise => "not compared (antt refused the declaration, but not over this)",
        };
        format!(
            "EACH {place}: the reading: {read}{by}; antt: {}{first}; {compared}",
            report.status.name()
        )
    };
    let report_at = |at: Span| reports.iter().find(|d| within(d.span, at));
    // a group that antt refused too (a scope error is a scope error) is no gap of this reading's
    for (name, at, why) in &module.unscoped {
        if report_at(*at).is_none_or(|d| d.status == Status::Admitted) {
            tree.unscoped.push(format!("{shown}: {name} ({why})"));
        }
    }
    for (f, (readings, fixed)) in module.functions.iter().zip(module.readings(&reader.prog)) {
        let place = format!("{shown}: {}", f.spelled());
        let Some(report) = report_at(module.text.toks.span(f.owner)) else {
            tree.unreported.push(place);
            continue;
        };
        let reached = readings.reached;
        let nodes: Vec<TmRef> = readings.elims.iter().map(|(node, _)| *node).collect();
        let (of_clauses, of_elims, here) = antt_says(f, &module.functions, &nodes, report);
        placed += here;
        if let Some(reading) = readings.clauses {
            let agreed = of_clauses == Antt::Admits && matches!(reading.verdict, Verdict::Covered);
            tree.clauses.only_variables += usize::from(agreed && f.only_variables());
            tree.each
                .extend(each.then(|| both(&place, &reading, report, of_clauses)));
            tree.clauses.compare(&place, of_clauses, reading);
            // would the reading have noticed? each clause left out in turn
            if agreed && !f.only_variables() && f.clauses.len() > 1 {
                for k in 0..f.clauses.len() {
                    let struck = f.readings(&reader.prog, &fixed, Some(k));
                    // why the rest may still cover: by the leaves that each clause reaches
                    let leaves =
                        |all: &[TmRef], c: &Clause| all.iter().filter(|b| **b == c.body).count();
                    let mut others = f.clauses.iter().enumerate().filter(|(i, _)| *i != k);
                    let same =
                        others.all(|(_, c)| leaves(&struck.reached, c) == leaves(&reached, c));
                    let how = match (leaves(&reached, &f.clauses[k]), same) {
                        (0, _) => "the clause reached no case in the first place",
                        (_, false) => "another clause takes the case over",
                        (_, true) => {
                            "no other clause takes the case over: an empty argument excuses it"
                        }
                    };
                    match struck.clauses.map(|r| r.verdict) {
                        Some(Verdict::Missing(_)) => tree.struck_missing += 1,
                        Some(Verdict::Undecided(why)) => {
                            *tree.struck_undecided.entry(why).or_default() += 1;
                        }
                        _ => spares.push(Spare {
                            place: format!("{place}, clause {}: {how}", k + 1),
                            owner: module.text.toks.span(f.owner),
                            function: module.text.toks.span(f.name),
                            clause: f.clauses[k].span,
                        }),
                    }
                }
            }
