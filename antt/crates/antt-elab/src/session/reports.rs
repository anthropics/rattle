// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check says of each declaration and module, and the verdict that follows.

use super::*;

/// How a declaration ended (spec §7.1 "status").
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Admitted,
    /// an `axiom`: its type is checked, and the kernel holds it as a definition with no body. It is not proved, and nothing is
    /// left to fill in
    Axiom,
    /// elaborated, but it has holes: not given to the kernel
    HasHoles,
    /// elaborated, but an omitted implicit argument, level argument or `_` was left undetermined
    /// (spec §5.7): its body is not given to the kernel; `DeclReport::obligations` says which and why
    Unsolved,
    Rejected,
    /// not checked to the end because it mentions a declaration that was not admitted, or needs what is derived from one (its only errors are
    /// `DependsOnUnadmitted`; `DeclReport::depends_on_unadmitted` names them)
    Skipped,
}

impl Status {
    /// §7.1's spelling (`unsolved` is this build's name for a declaration withheld for
    /// obligations only).
    pub fn name(self) -> &'static str {
        match self {
            Status::Admitted => "admitted",
            Status::Axiom => "axiom",
            Status::HasHoles => "has-holes",
            Status::Unsolved => "unsolved",
            Status::Rejected => "rejected",
            Status::Skipped => "skipped",
        }
    }

    /// Rejected or skipped: the declaration has errors.
    pub fn is_rejected(self) -> bool {
        matches!(self, Status::Rejected | Status::Skipped)
    }
}

/// The kernel steps a declaration took (`antt_terms::store::Limits::max_steps`; the same
/// count on every machine and run): elaborating it is one task, the kernel's check of the
/// result another, and the step limit applies to each (`largest_task`). Zero where that task never ran (a
/// declaration with holes is not given to the kernel; a scope error elaborates nothing). `kernel` also holds
/// the tasks in which the kernel answers the questions that the declaration stated, one task for each: questions on text that was read and dropped,
/// and on a function's written clauses. A function with probes is run
/// once more for each (spec §4.7), and both sums hold those runs too, so `kernel` need not be zero beside a hole. The
/// definitions generated from a data declaration (§6.7) or a record declaration (its projection
/// functions `R.f`, §4.9) are admissions of their own, each a task under the limit; `generated` is
/// their sum, for data with the small task that reads the declaration's field levels first (zero
/// for every other kind of declaration). A generated definition refused at the limit makes the
/// declaration `Rejected` with a `ResourceLimit` error naming it, although the type (its
/// constructors, or the record and its fields) is admitted and usable: only the named companion
/// and those after it are missing.
/// The
/// language server's analysis reads a type back per identifier for hover inside the elaboration
/// task, so its `elaboration` figure for a declaration is somewhat above `antt check`'s.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeclSteps {
    pub elaboration: u64,
    pub kernel: u64,
    pub generated: u64,
    /// the most that ONE task took, of those that `elaboration` adds up and of those that `kernel`
    /// does: what the step limit is held against
    pub largest_task: LargestTask,
    /// the most toil that ONE task reported, of the same tasks: what the limit on toil is held against
    pub toil: Toil,
    /// `elaboration` split by what it was spent on ([`crate::elab::Phase`])
    pub phases: crate::elab::PhaseSteps,
}

impl DeclSteps {
    /// With what another run of the same declaration took: the sums grow, and the largest task is the larger of the two.
    pub(super) fn and_those_of(&mut self, run: DeclSteps) {
        self.elaboration += run.elaboration;
        self.kernel += run.kernel;
        self.generated += run.generated;
        let largest = &mut self.largest_task;
        largest.elaboration = largest.elaboration.max(run.largest_task.elaboration);
        largest.kernel = largest.kernel.max(run.largest_task.kernel);
        self.toil.elaboration = self.toil.elaboration.max(run.toil.elaboration);
        self.toil.kernel = self.toil.kernel.max(run.toil.kernel);
        self.phases += run.phases;
    }
}

/// [`DeclSteps::largest_task`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LargestTask {
    pub elaboration: u64,
    pub kernel: u64,
}

/// [`DeclSteps::toil`]: rows of the work that steps do not count (`TaskCost::toil`; §7.1 `steps.toil`). Counted, not
/// timed, as steps are. `None` where no task of that kind reported its toil: none ran, or a limit other than the toil
/// limit refused each.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Toil {
    pub elaboration: Option<u64>,
    pub kernel: Option<u64>,
}

/// The most row bytes held for a declaration (§7.1 `memory`): its
/// elaboration's peak and the largest peak among the kernel's checks of its items and of its written clauses
/// (`TaskCost::peak_store_bytes`). Like steps they are counted, not timed: the same on every
/// machine for one build and one set of limits. Generated definitions' checks are not included.
///
/// And the most that the memory limits were held against (`TaskCost::peak_charged_bytes`): the rows, and with them the memos, the
/// records, what conversion has parked and what a caller says that it holds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeclMemory {
    pub elaboration_peak_bytes: u64,
    pub kernel_peak_bytes: u64,
    pub elaboration_peak_charged_bytes: u64,
    pub kernel_peak_charged_bytes: u64,
}

impl DeclMemory {
    /// With what another run of the same declaration held: the larger peak of each kind.
    pub(super) fn and_that_of(&mut self, run: DeclMemory) {
        self.elaboration_peak_bytes = self.elaboration_peak_bytes.max(run.elaboration_peak_bytes);
        self.kernel_peak_bytes = self.kernel_peak_bytes.max(run.kernel_peak_bytes);
        self.elaboration_peak_charged_bytes =
            (self.elaboration_peak_charged_bytes).max(run.elaboration_peak_charged_bytes);
        self.kernel_peak_charged_bytes =
            (self.kernel_peak_charged_bytes).max(run.kernel_peak_charged_bytes);
    }

    /// With what kernel tasks of the declaration held.
    pub(super) fn and_the_kernels(&mut self, took: &Took) {
        self.kernel_peak_bytes = self.kernel_peak_bytes.max(took.peak);
        self.kernel_peak_charged_bytes = self.kernel_peak_charged_bytes.max(took.peak_charged);
    }
}

/// Counts a declaration's elaboration kept beside its steps (§7.1 `counters`, summed over the
/// file): metavariables created (holes apart) and solved by the run that is reported, and the wall-clock microseconds that
/// elaboration and the kernel's admission took in all the runs that [`DeclSteps`] counts — machine-dependent, unlike the steps.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeclCounters {
    pub metas_created: u32,
    pub metas_solved: u32,
    pub elab_micros: u64,
    pub kernel_micros: u64,
}

impl DeclCounters {
    /// With the time that another run of the same declaration took.
    pub(super) fn and_the_time_of(&mut self, run: DeclCounters) {
        self.elab_micros += run.elab_micros;
        self.kernel_micros += run.kernel_micros;
    }
}

/// One declaration's outcome: what the report is made of (§7.1 `Decl`).
#[derive(Clone, Debug)]
pub struct DeclReport {
    pub name: String,
    pub kind: crate::report::DeclKind,
    pub span: Span,
    /// how far its signature got on its own (a definition's declared type; a data or record
    /// declaration is all signature)
    pub signature: crate::report::Signature,
    pub status: Status,
    pub steps: DeclSteps,
    /// what the elaboration's evaluation did most; `None` in the cases that s7 §7.1 lists
    pub spent: Option<Box<crate::elab::Spent>>,
    /// which parameters of the `module _` blocks around it a definition uses. `None`: not asked for
    /// ([`CheckOptions::for_a_report`]); no definition by clauses or by a term, or a member of a `mutual` block; nothing to tell (under no parameter, and its signature carries
    /// nothing); not elaborated to its end in this run, as one that is refused or was installed from the cache
    pub block_use: Option<Box<crate::elab::modules::BlockUse>>,
    pub memory: DeclMemory,
    pub counters: DeclCounters,
    pub goals: Vec<Goal>,
    /// metavariables left unsolved at the declaration's end (spec §5.7), each an obligation
    pub obligations: Vec<crate::report::Obligation>,
    pub errors: Vec<ElabError>,
    /// the unadmitted declarations it mentions, when that is why it was not checked
    /// (`Status::Skipped`)
    pub depends_on_unadmitted: Vec<String>,
    /// it was admitted by its signature alone, as a definition with no body, and its users are checked against that. It is
    /// an axiom (`status` is `axiom`); or, under `--allow-holes`, it has holes (`status` stays `has-holes`), or it was refused
    /// ([`DeclReport::stands_in_refused`])
    pub assumed: bool,
    /// under `--allow-holes`: every declaration with holes that was admitted by its signature alone and stands UNDER
    /// this one. That is, one that the kernel's items for this declaration mention (its type and
    /// body and its auxiliary definitions; its signature, if it is itself so admitted), or that
    /// something they mention rests on, at any remove and in any module. For a declaration that
    /// is admitted, or stands by its signature, an empty list means that no hole stands under it.
    /// The list speaks of what the KERNEL holds, not of the text: of a declaration that itself has a hole the kernel holds at most the
    /// signature, so the list says nothing of its clauses ([`DeclReport::clauses_unconfirmed`]).
    /// (A rejected or skipped one mostly has nothing in the kernel, and an empty list.) By declared
    /// name, prefixed by the module's name for one of another module (and for one that
    /// [`crate::elab::Shared::assumed`] lacks), in the order of their numbers in the unfolding order ([`numbered`]: lower modules first, and a module's in the order of its text); where
    /// those tie, in the order the kernel admitted them. The row of an axiom of a module that is left unopened at its turn has an empty list.
    /// (A module with a hole of its own is never left so, nor one that has an item which may rest on a hole. Such a module, taken from the cache, has a row for each definition, data type and record
    /// of it under which a hole stands, beside the rows of its own holes and axioms. Where such a module stands as judged, those rows and their lists are what the run that made its line gave: the line keeps them. So in a run under the flag, no row of a cached module's declaration means that no hole stands under it; there is one limit, for a host.)
    pub depends_on_holes: Vec<String>,
    /// those of `depends_on_holes` that have no body because it was refused ([`DeclReport::stands_in_refused`])
    pub depends_on_refused: Vec<String>,
    /// every axiom that stands UNDER this one, found and named as `depends_on_holes` is, with or without the flag, in the order of
    /// [`RestedOn`]. An axiom does not list itself. For a declaration that is admitted an empty list means that it rests on no axiom. The
    /// row of an axiom of a module that is taken from the cache has the list that its checked file keeps
    pub depends_on_axioms: Vec<String>,
    /// remarks that are not errors (a clause that does not hold by conversion, …), each as its place and its words: `noted`, spelled
    /// ([`Note::spelled`]). Whoever adds a note adds it to both ([`DeclReport::note`])
    pub notes: Vec<(Span, String)>,
    /// the same remarks as data, each with its kind
    pub noted: Vec<Note>,
    /// the definitions admitted ahead of this declaration (spec §5.9): its shared implicit
    /// solutions, lifted `where` functions and compiled cases; later types and messages name
    /// them folded, so the report carries what each stands for
    pub auxiliary: Vec<AuxReport>,
    /// this declaration was not elaborated this run: its group's earlier result was INSTALLED
    /// from the cache (crate::incr::reuse), its kernel items, if it has any, admitted on TRUST, not checked by the
    /// kernel that took them in (antt_terms::trust); report and step counts are those of the run
    /// that elaborated it
    pub reused: bool,
    /// what the session did about a record for this declaration's group
    pub record: RecordUse,
    /// of a refused function whose refusal waited on abstract definitions: what came of running it again with those
    /// unfolded (spec §4.14, "What a refusal asked for")
    pub unfolding_help: Option<Box<crate::report::UnfoldingHelp>>,
}

impl DeclReport {
    /// A report with nothing in it yet but its identity and status.
    pub fn new(
        name: String,
        kind: crate::report::DeclKind,
        span: Span,
        status: Status,
    ) -> DeclReport {
        DeclReport {
            name,
            kind,
            span,
            signature: crate::report::Signature::Rejected,
            status,
            steps: DeclSteps::default(),
            spent: None,
            block_use: None,
            memory: DeclMemory::default(),
            counters: DeclCounters::default(),
            goals: Vec::new(),
            obligations: Vec::new(),
            errors: Vec::new(),
            depends_on_unadmitted: Vec::new(),
            assumed: false,
            depends_on_holes: Vec::new(),
            depends_on_refused: Vec::new(),
            depends_on_axioms: Vec::new(),
            notes: Vec::new(),
            noted: Vec::new(),
            auxiliary: Vec::new(),
            reused: false,
            record: RecordUse::NotAsked,
            unfolding_help: None,
        }
    }

    /// Adds a note: to `noted`, and spelled to `notes`.
    pub fn note(&mut self, note: Note) {
        self.notes.push(note.spelled());
        self.noted.push(note);
    }

    /// [`DeclReport::note`] for each of `notes`, in their order.
    pub fn note_each(&mut self, notes: impl IntoIterator<Item = Note>) {
        for note in notes {
            self.note(note);
        }
    }

    /// The note of the kind `kind`, or each if there are several, says `words` from now on.
    pub(super) fn says_instead(&mut self, kind: NoteKind, words: &str) {
        for (note, spelled) in self.noted.iter_mut().zip(&mut self.notes) {
            if note.kind == kind {
                *note = Note::new(note.at, kind, words);
                *spelled = note.spelled();
            }
        }
    }

    /// Whether it has holes and no undetermined implicit, and stands in by its signature (`--allow-holes`). An axiom, which also has no body, does not.
    pub fn stands_in_with_holes(&self) -> bool {
        self.assumed && self.status == Status::HasHoles && self.obligations.is_empty()
    }

    /// Whether it was refused, or left with an unsolved blank, and stands in by its signature (`--allow-holes`). It keeps its status, its errors and its obligations.
    pub fn stands_in_refused(&self) -> bool {
        self.assumed && (self.status == Status::Rejected || !self.obligations.is_empty())
    }

    /// Whether it has no body and is no axiom.
    pub(crate) fn stands_in(&self) -> bool {
        self.assumed && self.status != Status::Axiom
    }

    /// Whether nothing is held against it: it was admitted, or is an axiom, or has holes that the run allows.
    fn passes(&self) -> bool {
        self.status == Status::Admitted || (self.assumed && !self.stands_in_refused())
    }

    /// Whether antt left unchecked what it compiled for this declaration: its status is `has-holes` or `unsolved`. What its clauses
    /// were compiled to is then never held against them (that status is
    /// why). So a clause beside the hole can be one that antt refuses once the hole is filled, whatever it is filled with. True also
    /// where there is nothing to check, as for `f = ?`. False for a rejected declaration, holes or none: it is refused already.
    pub fn clauses_unconfirmed(&self) -> bool {
        matches!(self.status, Status::HasHoles | Status::Unsolved)
    }

    /// Whether a hole is among this declaration's own reasons for not being admitted: it reports a goal. The goal of a hole that had been met when
    /// a limit stopped the run ([`Goal::met_before_a_stop`]) does not count. It is shown to help the author, and blame is given as if it were not
    /// there: by the limit, at which antt could not tell.
    fn has_a_hole(&self) -> bool {
        self.goals.iter().any(|g| !g.met_before_a_stop)
    }

    /// Whether this declaration was rejected, has no hole (`DeclReport::has_a_hole`) or undetermined implicit, and carries an
    /// error of a kind that only a bug in antt produces: the elaborator's
    /// `Internal` and the kernel's own. (`ClauseNotConfirmed`, of a clause or of an `elim` expression, is not one: correct
    /// programs of a few known shapes are refused with it, matches §12.) Any other error on it says only that a limit was met.
    pub fn antt_bug(&self) -> bool {
        let a_bug = ElabError::blames_antt;
        self.status == Status::Rejected
            && !self.has_a_hole()
            && self.obligations.is_empty()
            && self.errors.iter().any(a_bug)
            && self.errors.iter().all(|e| a_bug(e) || e.at_a_limit())
    }

    /// Whether this declaration was left unadmitted only because of others. Either it was skipped, for resting on an unadmitted
    /// declaration. Or it has no hole and was not checked, for an error reported elsewhere (rejected with a note and no error of its own:
    /// [`crate::scope::ScopeErrorKind::NotChecked`]). It has no undetermined implicit. A goal on a skipped declaration is of a hole
    /// that was met before its elaboration ended. It is shown to help the author and does not count, as at a limit
    /// ([`DeclReport::has_a_hole`]): antt has not read the rest.
    fn collateral(&self) -> bool {
        self.obligations.is_empty()
            && (self.status == Status::Skipped
                || (self.status == Status::Rejected
                    && self.errors.is_empty()
                    && !self.has_a_hole()))
    }

    /// Who is to blame that this declaration was not admitted. A file's or module's rejected class
    /// ([`Verdict`], spec §5.7) is folded from these.
    pub fn blame(&self) -> Blame {
        if self.passes() {
            Blame::Nobody
        } else if self.collateral() {
            Blame::Others
        } else if self.antt_bug() {
            Blame::Antt
        } else if self.not_checked() {
            Blame::Run
        } else {
            Blame::User
        }
    }

    /// Whether this declaration was rejected, has no hole (`DeclReport::has_a_hole`) or undetermined implicit, and every error
    /// it carries says only that a limit was met ([`ElabError::at_a_limit`]).
    pub fn not_checked(&self) -> bool {
        self.status == Status::Rejected
            && !self.has_a_hole()
            && self.obligations.is_empty()
            && !self.errors.is_empty()
            && self.errors.iter().all(ElabError::at_a_limit)
    }

    /// The notes for a surface that leaves this declaration's GOALS out (a module that the checked
    /// file imports; `antt check DIR`): all of them, but for a note on what a metavariable stands
    /// for, and the one at what it waits for, where only the goals show that metavariable. It would
    /// explain what is not there. So would the note on a goal's implicit binders (`report::implicit_binders_note`).
    pub fn noted_without_goals(&self) -> Vec<Note> {
        use crate::report::{metavariables_shown, metavariables_shown_within, waiting_note};
        let of_a_term = |n: &Note| matches!(n.kind, NoteKind::WaitingTerm | NoteKind::WaitedFor);
        let of_a_goal = |n: &Note| n.kind == NoteKind::ImplicitBinders;
        if !self.noted.iter().any(|n| of_a_term(n) || of_a_goal(n)) {
            return self.noted.clone();
        }
        let mut shown = crate::hash::Set::default();
        metavariables_shown_within(&self.errors, &mut shown);
        metavariables_shown_within(&self.obligations, &mut shown);
        for n in self.noted.iter().filter(|n| !of_a_term(n)) {
            metavariables_shown(&n.words(), &mut shown);
        }
        // (the note that counts the rest has no number: it goes with the goals)
        let shows = |n: &Note| waiting_note(&n.words()).is_some_and(|k| shown.contains(&k));
        (self.noted.iter())
            .filter(|n| !of_a_term(n) || shows(n))
            .filter(|n| !of_a_goal(n))
            .cloned()
            .collect()
    }

    /// [`DeclReport::noted_without_goals`], each as its place and its words.
    pub fn notes_without_goals(&self) -> Vec<(Span, String)> {
        (self.noted_without_goals().iter())
            .map(Note::spelled)
            .collect()
    }

    /// Settle what is derived from the rest: a declaration whose only errors say it mentions
    /// something unadmitted is `Skipped`, naming those; the goals are put in the order of their places. (Their ids are given when the top-level group's admission ends:
    /// [`DeclReport::number_the_goals`].)
    pub(crate) fn settled(mut self) -> DeclReport {
        if self.status == Status::Rejected
            && !self.errors.is_empty()
            && self
                .errors
                .iter()
                .all(|e| e.kind == ElabErrorKind::DependsOnUnadmitted)
        {
            self.status = Status::Skipped;
            for e in &self.errors {
                if let Some(n) = e.name.as_deref()
                    && !self.depends_on_unadmitted.iter().any(|d| d == n)
                {
                    self.depends_on_unadmitted.push(n.to_string());
                }
            }
        }
        self.goals.sort_by_key(|g| (g.span.start, g.span.end));
        self
    }

    /// Gives each goal its id, `<name>/?<k>`. `holes`: the holes of the text of the declaration's top-level group ([`crate::scope::Scoped::holes`]). The goals stand in the order of
    /// their places ([`DeclReport::settled`]).
    pub(super) fn number_the_goals(&mut self, holes: &crate::elab::meta::HolesOfTheText) {
        // A goal's number is its hole's: the hole's rank by its place among the holes of the group's text, by which the hole is shown in a term too. So it
        // hangs neither on the order in which the elaborator reached the holes nor on which of them it reached. What is listed as a goal and is no hole of the text has a number past those.
        let mut past = holes.len();
        let numbers: Vec<usize> = (self.goals.iter())
            .map(|g| {
                (holes.binary_search_by_key(&(g.span.start, g.span.end), |(at, _)| {
                    (at.start, at.end)
                }))
                .unwrap_or_else(|_| {
                    past += 1;
                    past - 1
                })
            })
            .collect();
        // (a hole that is reported once for each branch of a disjunction has a goal for each: `f/?2.0`, `f/?2.1`)
        let mut branch = 0;
        for (k, g) in self.goals.iter_mut().enumerate() {
            let n = numbers[k];
            branch = if k > 0 && numbers[k - 1] == n {
                branch + 1
            } else {
                0
            };
            g.id = match branch > 0 || numbers.get(k + 1) == Some(&n) {
                true => format!("{}/?{n}.{branch}", self.name),
                false => format!("{}/?{n}", self.name),
            };
            // Which other holes its texts show. A number below the number of holes is a hole's, and no other metavariable's. (They are read off the printed texts, whatever
            // printed them and whenever: some are printed after the declaration's task is over.)
            g.shows.clear();
            g.shows = (g.metavariables_shown().into_sorted())
                .filter_map(|number| Some((number, holes.get(number as usize)?)))
                .filter(|(_, (at, _))| *at != g.span)
                .map(|(number, (at, name))| crate::report::ShownHole {
                    number,
                    name: name.as_ref().map(|name| name.to_string()),
                    at: *at,
                })
                .collect();
        }
    }
}

/// One definition admitted ahead of a declaration (a shared implicit solution, a lifted `where`
/// function, a compiled case or a call's term): its kernel name, what it is, and its type and body. These two are empty, or say why they are not printed; under
/// [`CheckOptions::for_a_report`] those of the checked file are printed (a body refers to the others by name, so a shared solution prints as small as it was found).
/// A type or body too deep to print reads [`antt_text::session::TOO_DEEP`].
#[derive(Clone, Debug)]
pub struct AuxReport {
    pub name: std::sync::Arc<str>,
    pub what: Words,
    pub ty: Words,
    pub body: Words,
}

/// A printed line, or one of a few fixed sentences, which are not copied for each report.
pub(super) type Words = std::borrow::Cow<'static, str>;

impl AuxReport {
    pub(super) const THE_BODY: &str = "the declaration's body, which it equals where it unfolds";
    pub(super) const THE_TWIN: &str =
        "the declaration's body, taking only the `mod _` parameters that it uses";
    pub(super) const AS_WRITTEN: &str =
        "(not printed: it is what the declaration's own text elaborates to)";
    pub(super) const THE_FORM: &str =
        "what follows the `in` of an `unfold … in`, closed over what it depends on";
    pub(super) const AFTER_IN: &str = "(not printed: it is what the text after `in` elaborates to)";
    pub(super) const THE_FORMS_CONSTANT: &str = "the constant that an `unfold … in` stands for";
    pub(super) const BUILT: &str = "(not printed: a front end built this declaration)";
    pub(super) const OF_A_CALL: &str = "(not printed: a tactic's term; `antt print` shows it)";

    pub(crate) fn words(text: &str) -> Words {
        let fixed = [
            Self::THE_BODY,
            Self::THE_TWIN,
            Self::AS_WRITTEN,
            Self::BUILT,
            Self::OF_A_CALL,
        ];
        (fixed.into_iter().find(|it| *it == text))
            .map_or_else(|| text.to_string().into(), Words::from)
    }
}

/// A module the session read besides the file it was asked about: which file, and how it fared.
#[derive(Clone, Debug)]
pub struct ModuleReport {
    pub file: FileId,
    /// its name ([`ModuleText::name`])
    pub name: String,
    pub path: Option<std::path::PathBuf>,
    /// the library it belongs to when that is not the session's own ([`ModuleText::library`]): a
    /// dependency's module, here because it was imported; or any module, in a session for a whole project
    pub library: Option<String>,
    /// what its plug-in said of it, if a plug-in supplied it ([`ModuleText::plugin`])
    pub plugin: Option<crate::plugin::Supplied>,
    /// Its text: a written place in `decls` or `stopped` is a range of it. Of a module that its plug-in builds, antt's own buffer of what the
    /// author wrote ([`crate::plugin::Stretch`]): [`ModuleReport::placed`] says such a range in the plug-in's terms.
    pub src: std::sync::Arc<str>,
    pub decls: Vec<DeclReport>,
    /// per declaration group that passed scope checking (up to where the module stopped, if it
    /// did), elaborated this run or installed from a record: its key and reads (crate::incr; no
    /// reads without [`CheckOptions::session_wanted`]); empty for a loaded module and when no cache directory is in use
    pub group_records: Vec<crate::incr::GroupRecord>,
    pub stopped: Option<ElabError>,
    /// how this module entered the session: elaborated from its source (with, when a cache is
    /// on, whether an artifact was written for it) or LOADED from its checked artifact — then
    /// `decls` has no admitted declaration's report: they were admitted by the kernel, not elaborated
    pub origin: ModuleOrigin,
    /// what this run made of the module's checked artifact in the cache directory
    pub checked_file: CheckedFile,
    /// Where the file lies that `checked_file` speaks of: at the module's place in the cache's own directory, at its second place there, or in
    /// one of [`CheckOptions::cache_below`]. `None` where no file could be read. It is where the file was READ. What
    /// the run wrote for the module, if anything, it wrote in the cache's own directory.
    pub checked_file_at: Option<std::path::PathBuf>,
    /// Whether this call wrote at the module's place in the cache's own directory ([`Cache::path_of`]). With one exception it counts as writing also where the very bytes lay there
    /// already. The exception is a checked file in part ([`ModuleOrigin::SourceCachedInPart`]): a module with a refusal is made again, and its file is left alone where it would
    /// come out the same. The call put there: the checked file of a module that it made from source ([`ModuleOrigin::SourceCached`], or in part); or the copy, brought up
    /// to date, of a checked file whose `--@ reaches` line was out of date, wherever that file was read; or a source-only
    /// mark, for a module that could have no checked file or in place of a file that failed to load. (Where not even the
    /// mark could be written, it took the failed file away.) `false`: what lies at that place, if anything, lay there before
    /// the call, unless another process has written there.
    ///
    /// In the answer of a check that started over ([`LibraryChecked::first_attempt`]) it speaks of both attempts, and what the first put there may have been removed; in the
    /// reports that are kept of the first attempt, of that attempt alone. It speaks of that one file: the one at the module's second place, its record pack
    /// ([`Cache::records_path_of`]) and the record of what was judged ([`Cache::judged_path`]) are other files, which a call
    /// may write whatever this says. (A call that ends in a panic gives no report, and may have left a mark.)
    pub file_written: bool,
    /// Of a module that has a checked file in this run, taken or written: whether that file RESTS ON A FILE IN PART, at any remove. That is: some module that it imports,
    /// names by a path or looked at was not admitted whole ([`ModuleOrigin::SourceCachedInPart`], [`ModuleOrigin::ArtifactInPart`]), or has a file of which this is true. The module's own
    /// file may be whole, and the module accepted. It is for a host that hands checked files on: such a file was made over something that another run may make otherwise.
    pub over_a_file_in_part: bool,
    /// The limit that the module's check came close to, if that is why this run wrote no checked file for it ([`crate::artifact::NotWritten::FeltTheLimit`]). A file from a run under other limits may lie there.
    /// `None` does not say that no limit was felt. It is `None` where no file was to be written (no cache, or a module that is printed or that a host fills), where the module stopped or a declaration
    /// was not admitted (under `allow_holes` one with a hole counts as admitted), and where only an import has no file.
    pub limit_felt: Option<crate::elab::error::Limit>,
    /// every panic that was caught while the module's declarations were elaborated in this run, and gone on from, in order:
    /// checks of antt's own that failed, whatever became of the declarations ([`crate::report::Caught`]). Of what this run
    /// elaborated: a module that was loaded from its checked file has none, nor has a group that was installed from its record.
    /// And each time that the cache's writer could not read back what it had written for a declaration or for the module
    /// ([`crate::report::CaughtDuring::ReadingBackWhatTheCacheWrote`]), and each panic of the printer's ([`print_modules`])
    pub caught: Vec<crate::report::Caught>,
    /// Every module that the reading of its text's names led to, sorted by name, each by its own whole name, whatever aliases, re-exports or
    /// escapes the text writes, with the place of the first name that led to it. There are two kinds ([`crate::scope::Led`]): a module that a
    /// name led into (a `use` line names it, or a path goes through it or ends in it), and a module that only declares an item that was
    /// named, where another module passes the item on. Built-in modules and plug-ins' modules are among them, `Prim` only where a name leads
    /// into it (`Prim.x`, `use Prim.{x}`). The module itself is not. Nor
    /// is a module that is reached only by a value's type: in `v.f` and `record { f = … }` the field is found by the record that the
    /// elaborator knows, not by a name's reading.
    ///
    /// A module that is taken from its checked file has the list that it had when it was elaborated: the file keeps it. So has one that stands as
    /// judged, but for one that a plug-in fills and that has no [`crate::plugin::Stretch`] with text in it, which then has none. (Where a filled module stands by
    /// its stated mark, the report may lack the text, and [`ModuleReport::placed`] then cannot say these places in the plug-in's terms.) A module that stopped
    /// part-way has what was read until then, and one whose text was never scope-checked has none.
    ///
    /// Of a module that a plug-in fills: its stated imports, and what the terms read by [`entry::Entry::term`] led to. A leaf that is given with such a term
    /// ([`entry::GuestScope::uses`]) names a module, so that module IS listed, whether or not the term names anything of it. Those places are in the
    /// terms' own texts, which may not be `src`. In such a term an item that is passed on has its declaring module listed only if that module
    /// is among the stated imports: of no other module does the term's scope check know the file. What a plug-in looks up for itself is
    /// not heard of, nor are the import lines given to [`entry::Entry::open`], but for those that a leaf given with a term names.
    pub walked: Vec<crate::scope::Walked>,
    /// The leaves of its header's `use` lines that nothing uses, by their places in `src`: what a warning is made of
    /// (it refuses nothing). A module that is taken from its checked file has the list
    /// that it had when it was elaborated. None for a module in whose text the scope checker refused something, for one that has a child
    /// module, for a plug-in's, and for one that a plug-in fills.
    pub unused: Vec<Span>,
    /// What its header is warned of, beside `unused`, in the order of the places: today, the names of a module that a member of an item of the module's
    /// spelling covers; also at a path of the text, on a `use` line or in a declaration, that ends at such a member through another module's table. It refuses nothing. A module that is taken from its checked file has the list that it had when it was
    /// elaborated. None for a module that a plug-in fills.
    pub header_warnings: Vec<crate::scope::HeaderWarning>,
    /// Under [`CheckOptions::lists_tactics`]: the tactics that its declarations call, by declaration and then by place. `None`: not known (spec §7.1b says when).
    pub tactic_calls: Option<Vec<TacticCall>>,
    /// Of a module that a host built: the host's own handle for each ticket that the module's table gave out, by the ticket's number
    /// ([`crate::names::NameTable::place`]). A module that is taken from its checked file has those that it had when it was filled.
    /// [`ModuleReport::placed`] reads them.
    pub handles: Vec<crate::span::Handle>,
    /// The axioms that the module's kernel items rest on, sorted: those that they mention, at any remove and in any module, through the bodies of
    /// abstract definitions too. An axiom that the module declares is here only if one of its items mentions it. The list
    /// is the same whether the module was elaborated, loaded, left unopened or stands as judged. [`axioms_rested_on`] reads it.
    pub rests_on: Vec<RestedOn>,
    /// Whether the check was asked for this module. `false`: it is here because something that was asked for imports it, or
    /// [`LibraryChecked::count_by_use`] said so. Then its axioms count for the check's verdict only where what was asked for rests on them.
    pub asked_for: bool,
    /// Of a module that the check was asked for: the axioms that it declares or rests on and that the check does not accept
    /// ([`CheckOptions::axioms`]), sorted. With any, its verdict is [`Verdict::RejectedUser`]. Worked out anew in every run; no file keeps it.
    pub not_accepted: Vec<RestedOn>,
}

/// [`ModuleReport::checked_file`].
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub enum CheckedFile {
    /// none could be read, or none was looked for (no [`CheckOptions::cache`], or the module stands stopped)
    #[default]
    NotFound,
    /// found valid, and the module loaded from it or left unopened ([`ModuleOrigin::Artifact`]); how it was found valid
    Held(crate::artifact::Validity),
    /// A file was found and not used. The string says why, in the words that `ANTT_CACHE_DEBUG`
    /// logs: a diagnostic, not a text for a user. The module was elaborated from source, or stopped
    /// with an error. A source-only marker, which an earlier run wrote in the file's place, counts
    /// as a file.
    PassedOver(String),
}

/// [`ModuleReport::origin`].
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub enum ModuleOrigin {
    /// elaborated from source, and nothing written: no cache is in use, or the module was filled to be printed ([`print_modules`])
    #[default]
    Source,
    /// elaborated from source and its artifact written
    SourceCached,
    /// Elaborated from source and NOT ADMITTED WHOLE, and a checked file written all the same, which holds what was admitted and states what was not. The file is for
    /// what reads the module, so that it can have a checked file of its own; and for the module itself in a later run, if every declaration that was not admitted was plainly skipped
    /// ([`crate::incr::reuse::is_plainly_skipped`]). It is no file of an admitted module: nobody is to hand it on as one.
    SourceCachedInPart,
    /// elaborated from source, and no artifact could be written (why): "source-only"
    SourceOnly(String),
    /// elaborated from source, and a checked file was made for the module, whole or in part, but could not
    /// be put in the cache directory (the directory and the operating system's error), or the
    /// artifact of a module it imports could not, so it has no import hash to record. (Whether its declarations were admitted is told by its rows, not by this.)
    SourceUnwritten(String),
    /// loaded from its artifact: this many kernel items, admitted on trust with no kernel check of
    /// them this run (`antt_terms::trust`). The module had admitted this many surface declarations when
    /// the artifact was written. `decls` holds only the reports of its declarations that have holes
    /// and stand in by their signatures (`--allow-holes`; none otherwise); what the artifact kept
    /// of the others' reports is `notes`: those that have notes, with them, as the run that
    /// elaborated the module printed them ([`crate::artifact::NotedDecl`]).
    ///
    /// So also for a module that was left UNOPENED ([`crate::artifact::Validity::Unopened`], in the report's
    /// `checked_file`): the session does not hold its items, and what is said here is what the head of its file says.
    Artifact {
        items: usize,
        declarations: usize,
        notes: Vec<crate::artifact::NotedDecl>,
    },
    /// As [`ModuleOrigin::Artifact`], from the checked file of a module that was NOT ADMITTED WHOLE ([`ModuleOrigin::SourceCachedInPart`]): each declaration of it that was not admitted was
    /// plainly skipped, for resting on what was not admitted, and still rests on that; or neither the module nor anything that it reaches has changed, and its refusals were kept.
    /// `decls` has a row for each of those declarations, as the run that elaborated the module had it.
    ArtifactInPart {
        items: usize,
        declarations: usize,
        notes: Vec<crate::artifact::NotedDecl>,
    },
}

/// A tactic that a declaration calls, once or more often, as the scope check resolved it (spec §7.1b).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TacticCall {
    pub declaration: String,
    /// its whole name, however the text spells it
    pub tactic: String,
    /// every call stands in the body of a definition that is marked neither `abbrev` nor `unfoldable`
    pub in_an_abstract_body: bool,
    /// the tactic's name in the first call that stands elsewhere, or else in the first call
    pub at: Span,
}

impl TacticCall {
    /// The value of a checked file's `tactics` line.
    pub(crate) fn line(all: &[TacticCall]) -> String {
        let row = |it: &'_ TacticCall| {
            serde_json::json!([
                it.declaration,
                it.tactic,
                it.in_an_abstract_body,
                it.at.start,
                it.at.end
            ])
        };
        serde_json::Value::from_iter(all.iter().map(row)).to_string()
    }

    pub(crate) fn read(line: &str) -> Option<Vec<TacticCall>> {
        let rows: Vec<(String, String, bool, u32, u32)> = serde_json::from_str(line).ok()?;
