































                                let unfolded = help.added.iter().map(found::asked_for).collect();
                                Some(crate::matter::Added::ATrialBoreTheHintOut { unfolded })
                            crate::message::Message::drop_the_hint_on_native_operations,
                            |message| message.a_trial_bore_the_hint_out(&added),
                            || Some(crate::matter::Added::HintsOnUnfoldingDropped { why }),
                            || {
                            },
                        "antt ran this declaration again with what it asked for unfolded, and in that run {why}"
                        );
                        );
                        .collect();
                        .map(|asked| asked.definition.as_str())
                        crate::message::Message::drop_the_hints_on_unfolding,
                        let why = crate::matter::WhyDropped::ATrialPassed;
                        refusal.message.adding(
                        refusal.message.adding(
                        todo.push(clauses);
                        || Some(crate::matter::Added::HintsOnUnfoldingDropped { why }),
                    && why.starts_with(crate::report::HELP_MET_A_BUG)
                    (outcome.report).note(Note::new(at, NoteKind::Internal, note));
                    ));
                    );
                    .flat_map(|a| (0..a.len()).map(|k| a.span(crate::ast::TmRef(k as u32))));
                    arenas.push(&g.ast);
                    clippy::disallowed_fields,
                    first.entry(place).or_insert(member);
                    first.message.adding(
                    for refusal in &mut outcome.report.errors {
                    for refusal in outcome.report.errors.iter_mut().skip(usize::from(led)) {
                    help.waits_on_native_operations_alone(),
                    if let ScopedKind::Function { clauses, .. } = &g.kind {
                    let added: Vec<&str> = (help.added.iter())
                    let note = crate::report::internal_note(format_args!(
                    let why = crate::matter::WhyDropped::TheNoteSaysWhatToDo;
                    outcome.report.errors.first_mut(),
                    reason = "it writes the group's own entry, as the group is admitted"
                    }
                    }
                    }
                #[expect(
                (outcome.report).note(Note::new(at, NoteKind::UnfoldingHelp, words));
                (self.at_tickets.get_or_init(at_tickets).get(&at).copied()).or_else(in_the_text)
                (vec![*ast], vec![*clauses]);
                ) {
                )]
                ..self.pending
                .enumerate()
                .filter(|(_, at)| is_a_ticket(at))
                .iter()
                .names
                // (nothing of the run is kept, so its error stands nowhere: a gate that goes by the mark hears it here)
                // (The declaration was refused no more: a hint of a refusal that advises all that the runs added bears on it, and may lead it. So for each of the
                // (The note says what to do about a native operation: the refusal's own hint would say it a second time. The note speaks for the first refusal.)
                // declaration's refusals: the run got past them all. Not for one that leads with the line itself, which is shorter.)
                clippy::disallowed_fields,
                counters,
                DeclKind::Data | DeclKind::Record | DeclKind::Set,
                DeclKind::Data | DeclKind::Record | DeclKind::Set,
                first.entry(*name).or_insert(member);
                for g in clauses.iter().flat_map(|c| &c.where_) {
                for place in nodes.filter(is_a_ticket) {
                if let (true, Some(first)) = (
                if let Admitted | HolesLeft = &help.outcome {
                if let crate::report::HelpOutcome::NotKnown(why) = &help.outcome
                let at = outcome.report.span;
                let led = lead_with_the_line(help, &mut outcome.report.errors);
                let nodes = (arenas.iter())
                let words = crate::report::unfolding_help_text(help);
                reason = "it writes the group's own entry, as the group is admitted"
                self.table.axioms.insert(d);
                Signature::Admitted
                Status::HasHoles | Status::Unsolved,
                Status::Rejected | Status::Skipped,
                use crate::report::HelpOutcome::{Admitted, HolesLeft};
                {
                }
                }
                }
                }
                }
            #[expect(
            &mut self.decls[from..],
            &mut self.rests_on,
            &mut self.table,
            &self.globals,
            &self.kernel_prefix,
            &self.table,
            (
            (
            (DeclKind::Data | DeclKind::Record | DeclKind::Set, Status::Admitted) => {
            (outcome.kernel, outcome.assumed) = (stands.kernel, stands.assumed);
            (outcome.skeleton, outcome.determined) = (stands.skeleton, stands.determined);
            ) => Signature::HasHoles,
            ) if self.pending.signature != Signature::Admitted => Signature::Rejected,
            )]
            ..DeclReport::new(name, self.pending.kind, span, status)
            ..Figures::default()
            // (of an admitted definition alone: a run that was refused later may have got as far as the analysis)
            // (the names first: what stands at a member's name is that member's, whoever else has a node there)
            _ => self.pending.signature,
            _ => unreachable!("all members are definitions"),
            arenas
            arenas: specs.iter().map(arenas).collect(),
            assumed,
            at_tickets: Default::default(),
            block_use: (self.block_use.clone()).filter(|_| status == Status::Admitted),
            counters: DeclCounters::default(),
            counters: self.pending.counters,
            dealt[self.at(at(&x))].push(x);
            determined,
            determined,
            false => in_the_text(),
            false => n.at,
            first
            for (member, arenas) in self.arenas.iter().enumerate() {
            for (member, name) in self
            GlobalKind::Def,
            if let Some(help) = &help {
            if report.status == Status::Axiom {
            kernel,
            kernel,
            kind: crate::report::DeclKind::Definition,
            let (mut arenas, mut todo): (Vec<_>, Vec<&'g [crate::scope::Clause]>) =
            let help = self.try_what_was_asked_for(tk, group, of);
            let mut first: Map<Span, usize> = Map::default();
            let of = (&outcome.report, &mut *scope);
            let whole = format!("{}{}", self.kernel_prefix, outcome.report.name);
            memory: self.memory,
            mut filled,
            mut info,
            name,
            name,
            names: specs.iter().map(|(name, ..)| tk.span(*name)).collect(),
            None => self.at(e.span),
            outcome.report.assumed = true;
            outcome.report.auxiliary = stands.report.auxiliary;
            outcome.report.unfolding_help = help;
            pending: Pending {
            report,
            return;
            return;
            scope,
            ScopedKind::Function { name, ty, clauses } => (*name, *ty, clauses.as_slice(), &m.ast),
            self.file,
            self.stand_in_if_refused(tk, group, &mut outcome);
            self.table.assumed.insert(d, entry);
            self.table.refused_bodies_mut().insert(whole);
            signature,
            signature: crate::report::Signature::Rejected,
            since,
            skeleton,
            skeleton,
            Some(tree) => self.of_what_was_made_in(tree, e.span),
            spent: self.spent.clone(),
            Status::HasHoles
            Status::Unsolved
            steps: self.steps,
            true => self.names[lead],
            true => {
            while let Some(clauses) = todo.pop() {
            {
            || (r.errors.iter()).any(|e| e.at_a_limit() || e.blames_antt())
            || (r.status != Status::Rejected && r.obligations.is_empty())
            || group.sealing.axiom
            || group.sealing.bundle
            || r.blame() != Blame::User
            || r.signature != crate::report::Signature::Admitted
            }
            }
            }
            }
            }
            }
            }
            },
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        (rep.settled(), kref)
        (self.arenas.iter().position(has)).unwrap_or_else(|| self.at(at))
        (self.rests_on).of_a_module(session, &own_since(session, mark, own), passed_on)
        );
        );
        .collect()
        .iter()
        .map(|m| match &m.kind {
        assumed: Option<Assumed>,
        assumed: Option<Assumed>,
        dealt
        DeclReport {
        e: ElabError,
        e: ElabError,
        enter(
        enter: &mut Enter<'_>,
        enter: &mut Enter<'_>,
        figs: &Figures,
        Figures {
        for x in all {
        found.unwrap_or(0)
        from: usize,
        goals: Vec<Goal>,
        goals: Vec<Goal>,
        goals: Vec<Goal>,
        goals: Vec<Goal>,
        helped: Option<&Scoped>,
        if !self.refused_bodies_stand()
        if let Some((d, entry)) = assumed {
        if let Some(group) = helped {
        if stands.report.status == Status::Axiom {
        kref
        let (rep, kref) = figs.with_holes(tk, tok, goals, unsolved, notes, assumed);
        let arenas = |(_, _, clauses, ast): &MemberSpec<'g>| {
        let at_tickets = || {
        let counters = DeclCounters::default();
        let found = match is_a_ticket(&at) {
        let FunctionOutcome {
        let has = |arenas: &Vec<&crate::ast::Ast>| arenas.iter().any(|a| a.tree() == tree);
        let in_the_text = || self.names.iter().rposition(|name| name.start <= at.start);
        let is_a_ticket = |at: &Span| matches!(at.placed(), crate::span::Placed::Ticket(_));
        let kref = rep.take_assumed(assumed);
        let mut dealt: Vec<Vec<X>> = self.names.iter().map(|_| Vec::new()).collect();
        let mut rep = self.report(tk.text(tok).to_string(), tk.span(tok), status);
        let mut rep = self.report(tk.text(tok).to_string(), tk.span(tok), Status::Rejected);
        let r = &outcome.report;
        let refused = &mut self.table.refused_bodies_mut();
        let ScopedKind::Function { .. } = &group.kind else {
        let session = (&self.globals, &self.table);
        let signature = match (self.pending.kind, status) {
        let stands = self.signature_by_the_core(tk, group);
        let status = if goals.is_empty() && !unsolved.is_empty() {
        mark: usize,
        match e.made_in() {
        mut outcome: Box<FunctionOutcome>,
        name_the_refused(refused, &self.kernel_prefix, &mut self.decls[from..]);
        None => (group, [].into(), Ok(())),
        notes: Vec<Note>,
        notes: Vec<Note>,
        notes: Vec<Note>,
        notes: Vec<Note>,
        outcome: FunctionOutcome,
        own: &dyn Fn(&str) -> bool,
        Owners {
        passed_on: &[antt_terms::globals::ItemRef],
        Pending {
        rep
        rep.errors = e.with_the_others();
        rep.goals = goals;
        rep.goals = goals;
        rep.note_each(notes);
        rep.note_each(notes);
        rep.obligations = unsolved;
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        self.commit_function(scope, *outcome, enter);
        self.dealt(notes, |n| match n.at == self.names[0] {
        self.decls.push(rep);
        self.decls.push(report);
        self.filled.append(&mut filled);
        self.info.append(&mut info);
        self.memory.and_the_kernels(&took);
        self.of_a_sibling().report(name, span, status).settled()
        self.rejected_unsettled(tk, tok, e, goals, notes).settled()
        self.stands_in(stands, outcome);
        self.steps.kernel = self.steps.kernel.saturating_add(took.steps);
        self.steps.largest_task.kernel = self.steps.largest_task.kernel.max(took.largest);
        self.steps.toil.kernel = self.steps.toil.kernel.max(took.toil);
        settle_depends_on_holes(
        since: Option<crate::elab::RowMark>,
        Some(Err(refusal)) => (group, [].into(), Err(refusal.clone())),
        Some(Ok((whole, patterns))) => (whole, patterns.clone(), Ok(())),
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tok: TokIx,
        tok: TokIx,
        tok: TokIx,
        tok: TokIx,
        unsolved: Vec<crate::elab::meta::Unsolved>,
        unsolved: Vec<crate::elab::meta::Unsolved>,
        use crate::report::{DeclKind, Signature};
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
        } = outcome;
        } else {
        })
        })
        };
        };
        };
        };
        };
        };
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    &'g [crate::scope::Clause],
    &'g crate::ast::Ast,
    &'w Scoped,
    ) -> (DeclReport, KernelRef) {
    ) -> DeclReport {
    ) -> DeclReport {
    ) -> KernelRef {
    ) -> Vec<RestedOn> {
    ) {
    ) {
    ) {
    /// ([`crate::elab::shows::meta::MadeIn`]). For what says no arena of the block, the member that the place `at` lies in.
    /// (another member reports the steps and the errors).
    /// [`Figures::rejected`], for a caller that has more to put in before `settled`.
    /// [`ModuleReport::rests_on`] of the modules of `own`, by the kernel items that they have brought since `mark` and those that they pass on.
    /// [`Self::dealt`]. A note on the block's run as a whole stands at the first member's name, and goes to the member `lead`.
    /// `all`, by the member that each one's place lies in.
    /// `since`: where the table stood before those declarations were admitted; `None` looks every report up in the whole file.
    /// Add what kernel tasks of the declaration took.
    /// block) left ([`FunctionOutcome`]): the one place where such a function's report, hover
    /// by id, for definitions, data declarations and records: the number of the answer, 0 for the empty one
    /// caller to fill before `settled`. A data or record declaration is all signature: its
    /// declaration RESTS ON: that it mentions, or that something it mentions rests on, in this
    /// declarations admitted by their signature alone, for their holes (`--allow-holes`) or as axioms, that what the kernel holds for each
    /// information, row and `assumed` entry are written.
    /// module or another. It is read off the kernel's own mention lists. Names are as declared;
    /// never submitted. Under `--allow-holes` it is entered by its signature alone (`assumed`),
    /// one from another module carries that module's name, and so does one that the table lacks.
    /// Record a declaration that elaborated but has holes or unsolved metavariables: reported,
    /// refused, which member reads as rejected does.)
    /// signature state follows its status unless set already.
    /// The `depends_on_holes` and the `depends_on_axioms` of the reports from `from` on. Those are the
    /// the answers but for the empty one, each once and sorted: number 1 is the first
    /// The member that has the arena of the number `tree`: what was made with that arena in hand is the member's
    /// The member that the place `at` lies in. For what holds a place and nothing else: a goal, a note, an error that says no arena. In a text that is the last member
    /// The member whose the error `e` is: by the arena that it was raised in, where it says one.
    /// the number of each of `lists`; locked only to number a list
    /// The report of a declaration with holes or undetermined implicits, and what its row refers
    /// The report of a rejected declaration, with whatever goals were found before the error.
    /// The report of a sibling in a `mutual` block: the group's status under its own name
    /// The report of the declaration these figures are of; goals, errors and the rest for the
    /// The signature is elaborated again by itself, so that nothing which the refused body solved is in it.
    /// These figures without what the block took, which one member reports.
    /// to: the definition admitted by its signature (`assumed`), if there is one.
    /// Under `--allow-holes`, a text's definition whose signature is a type and which was refused for its author's error, or left with an unsolved blank, is admitted by the signature alone.
    /// where a host puts two members at one ticket, what is reported there is listed with the first. Whether the block is admitted does not go by this. Of a block that is
    /// which the report then carries. Gives the kernel object to enter the name with.
    /// whose name begins at or before the place. A ticket lies in nothing: it is the member whose name stands there, else the first that has a node there, else as the tickets' numbers go. (So
    /// Write into the session what the admission of a function declaration (one outside a `mutual`
    [const { std::sync::atomic::AtomicUsize::new(0) }; 2];
    crate::ast::TmRef,
    fn commit_function(
    fn default() -> Pending {
    fn rejected_unsettled(
    fn stand_in_if_refused(&mut self, tk: Toks<'_>, group: &Scoped, outcome: &mut FunctionOutcome) {
    fn stands_in(&mut self, stands: FunctionOutcome, outcome: &mut FunctionOutcome) {
    group: &'w Scoped,
    made: &'w Option<Result<crate::elab::written_out::WrittenOut, ElabError>>,
    match made {
    members
    pub(super) fn add_kernel(&mut self, took: Took) {
    pub(super) fn at(&self, at: Span) -> usize {
    pub(super) fn axioms_under_its_own(
    pub(super) fn dealt<X>(&self, all: Vec<X>, at: impl Fn(&X) -> Span) -> Vec<Vec<X>> {
    pub(super) fn has_holes(
    pub(super) fn help_and_commit(
    pub(super) fn notes_dealt(&self, notes: Vec<Note>, lead: usize) -> Vec<Vec<Note>> {
    pub(super) fn of(specs: &[MemberSpec<'g>], tk: Toks<'_>) -> Owners<'g> {
    pub(super) fn of_a_sibling(&self) -> Figures {
    pub(super) fn of_the_error(&self, e: &ElabError) -> usize {
    pub(super) fn of_what_was_made_in(&self, tree: u32, at: Span) -> usize {
    pub(super) fn rejected(
    pub(super) fn report(&self, name: String, span: Span, status: Status) -> DeclReport {
    pub(super) fn settle_depends_on_holes(
    pub(super) fn sibling_report(&self, name: String, span: Span, status: Status) -> DeclReport {
    pub(super) fn with_holes(
    pub(super) lists: crate::appended::Appended<std::sync::Arc<[u32]>>,
    pub(super) numbers: std::sync::Mutex<Map<std::sync::Arc<[u32]>, u32>>,
    pub(super) of: [crate::sparse::Numbers; 3],
    Result<(), ElabError>,
    std::sync::Arc<[crate::elab::written_out::StandsFor]>,
    TokIx,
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
    }
    }
    }
    }
#[derive(Default)]
) -> (
) {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A function's report and rows, once the core and the kernel have answered (`refining.rs`).
/// (name token, type, clauses, arena) for each member of a `mutual` block of functions.
/// A member of a `mutual` function block as the block's admission reads it: name token, type,
/// An answer never changes, and the mentions have no cycle: the kernel refuses a term that names an
/// An entry of [`crate::elab::Shared::assumed`]: the kernel id, then the declaring module's kernel prefix and the
/// assertions, as for `crate::evacuate`'s audit. (A constant, and no `cfg` on the code: it compiles in every build, and a build without the audit drops it.)
/// clauses, arena.
/// data item, or definitions that do not name each other. On a cycle one member's answer would lack
/// declared name.
/// For each kernel item asked about: the definitions with no body that it rests on, by kernel id.
/// How many calls [`audit_shown_calls`] has held against their eliminators, and how many it came to and could not hold. (Of the whole process.)
/// item not prepared before its own (`antt_terms::published::Bound`), and a `mutual` block is one
/// The most bytes of a computed form that is told beside a short quote ([`crate::elab::NfSide::told_beside`]).
/// What [`Known`] shares. Walks side by side read it with no lock; two that ask for one item at once both work it out, and the first answer stays.
/// What an elaborator of `group` reads, given what writing out its patterns made of it: the group, its [`crate::elab::shows::Elab::patterns`], and the refusal if a pattern could not be written out.
/// what the others rest on, so [`rests_on`] panics.
/// Whether this build audits the calls that it shows, wherever a normal form is computed to be shown ([`audit_shown_calls`]): one with debug
impl Default for Pending {
impl Elaborating {
impl Elaborating {
impl Figures {
impl<'g> Owners<'g> {
pub(crate) const SHOWN_CALLS_ARE_AUDITED: bool = cfg!(debug_assertions);
pub(crate) static SHOWN_CALLS_AUDITED: [std::sync::atomic::AtomicUsize; 2] =
pub(super) const MOST_TOLD_BESIDE: usize = 1024;
pub(super) fn as_written_out<'w>(
pub(super) fn member_specs<'g>(members: &[&'g Scoped]) -> Vec<MemberSpec<'g>> {
pub(super) struct Answers {
pub(super) type AssumedEntry = (u32, (Option<String>, String));
pub(super) type Known = std::sync::Arc<Answers>;
pub(super) type MemberSpec<'g> = (
use super::*;
}
}
}
}
}
}
}
}
