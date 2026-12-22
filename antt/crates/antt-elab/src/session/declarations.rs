








                                        "admitted by its signature with its `mutual` block: {why}"
                                    (refining::standing(it), Some((d.0, whose)))
                                    )
                                    clippy::disallowed_fields,
                                    format!(
                                    format!("not admitted, with its `mutual` block: {why}")
                                    reason = "it writes the group's own entry, as the group is admitted"
                                "the hole is in `{h}`, and what was not determined is in `{u}`"
                                #[expect(
                                )]
                                if rep.assumed {
                                it => (refining::standing(it), None),
                                it @ KernelRef::Def(d) => {
                                NoteKind::WithItsBlock,
                                self.table.assumed.insert(d, entry);
                                tk.span(*name),
                                }
                                } else {
                                },
                            (None, None) => None,
                            (None, Some(u)) => Some(format!("what was not determined is in `{u}`")),
                            (Some(h), None) => Some(format!("the hole is in `{h}`")),
                            (Some(h), Some(u)) => Some(format!(
                            )),
                            ));
                            block_status,
                            if let Some((d, entry)) = entry {
                            let (assumed, entry) = match by_the_core[j] {
                            let whose = (Some(self.kernel_prefix.clone()), tk.text(*name).into());
                            rep.note(Note::new(
                            Some(assumed)
                            tk.span(*name),
                            tk.text(*name).to_string(),
                            }
                            };
                        && e.name == tk.text(n.field)
                        &mut self.table,
                        &mut this.table,
                        (Some(_), true) => {
                        );
                        *name,
                        *name,
                        *name,
                        .find_map(|((n, ..), w)| w.then(|| crate::names::shown(tk.text(*n))))
                        // (a member with nothing open shares the block's fate: say where the hole
                        // is, and where what was not determined is)
                        _ => None,
                        determined,
                        figs = figs.of_a_sibling();
                        figs.clone()
                        figs.of_a_sibling()
                        GlobalKind::Def,
                        GlobalKind::Def,
                        if let Some(why) = why {
                        KernelRef::Unadmitted,
                        kind,
                        kref
                        kref
                        kref,
                        kref,
                        let kref = rep.take_assumed(assumed);
                        let kref = self.has_holes(&figs, tk, *name, gs, us, mine, assumed);
                        let mut rep = figs.sibling_report(
                        let why = match (first(&holed), first(&open)) {
                        out.determined,
                        out.map_or((Vec::new(), Vec::new()), |o| (o.skeleton, o.determined));
                        out.skeleton,
                        rep.note_each(mine);
                        scope,
                        scope,
                        scope,
                        self.decls.push(rep.settled());
                        skeleton,
                        std::mem::take(&mut goals_by[j]),
                        std::mem::take(&mut unsolved_by[j]),
                        table,
                        Vec::new(),
                        Vec::new(),
                        }
                        }
                        };
                    "refused with its `mutual` block: see `{}`",
                    && block_status == Status::HasHoles
                    && outs.len() == specs.len();
                    && unsolved_by.iter().all(Vec::is_empty)
                    (specs.iter().zip(which))
                    );
                    );
                    );
                    );
                    .position(|(goals, unsolved)| !goals.is_empty() || !unsolved.is_empty());
                    crate::names::shown(&tk.text(specs[failed].0))
                    enter(
                    enter(
                    enter(
                    fixity: None,
                    labels: Vec::new(),
                    let (gs, us) = (
                    let (skeleton, determined) =
                    let (table, kind) = (&mut self.table, GlobalKind::Def);
                    let assumed = match (&out, assume) {
                    let below = format!("{}.", self.cx().kernel_name(&text));
                    let figs = if k == 0 {
                    let its = |a: &mut AuxReport| k == 0 || a.name.starts_with(&below);
                    let kref = if gs.is_empty() && us.is_empty() {
                    let mine = std::mem::take(&mut notes_by[j]);
                    let mine = std::mem::take(&mut notes_by[k]);
                    let mine = with_what_is_shown(mine, &waiting, (&gs, &us, None));
                    let mut rep = figs.report(text, tk.span(*name), Status::Admitted);
                    let out = outs.next();
                    let text = tk.text(*name).to_string();
                    matches!(e.kind, GlobalKind::Field { record: of, .. } if of == *record)
                    rep.auxiliary = built.auxiliary.extract_if(.., its).collect();
                    rep.note_each(with_what_is_shown(mine, &waiting, (&[], &[], None)));
                    reports.push(rep.settled());
                    row: found.map(|it| it.0),
                    Status::HasHoles
                    Status::Unsolved
                    } else {
                    } else {
                    };
                    };
                    };
                ),
                // (`outs` holds one entry per member exactly when every SIGNATURE stood on its
                // (a member with neither shares the block's verdict: holes if any member has
                // (the first member of which `which` is true, as a message states a name)
                // condition for admitting by signature)
                // each goal and obligation is reported on the member it lies in; members with none share the status
                // EVERY member is admitted by its own signature with no body (the signatures
                // one, else unsolved — as `has_holes` decides it for one declaration)
                // own — a hole or an open placeholder in one leaves it empty — which is also the
                // settled before any body was touched), the holed ones and their siblings alike
                // under `--allow-holes`, a block with holes and no undetermined implicit:
                at,
                clippy::disallowed_methods,
                crate::scope::FieldOpened {
                enter_all_unadmitted(self, scope, enter);
                for (((name, ..), out), kref) in specs.iter().zip(outs).zip(by_the_core) {
                for (j, (name, ..)) in specs.iter().enumerate() {
                for (k, (name, ..)) in specs.iter().enumerate().rev() {
                for (name, ..) in &specs {
                format!(
                lent,
                let assume = self.allow_holes
                let block_status = if goals_by.iter().all(Vec::is_empty) {
                let first = |which: &[bool]| {
                let first_open = (goals_by.iter().zip(&unsolved_by))
                let found = after_it().find(|(_, e)| {
                let holed: Vec<bool> = goals_by.iter().map(|g| !g.is_empty()).collect();
                let mut figs = figs;
                let mut goals_by = owners.dealt(std::mem::take(&mut built.goals), |g| g.span);
                let mut notes_by = owners.notes_dealt(built.notes, 0);
                let mut notes_by = owners.notes_dealt(notes, first_open.expect("one of them is"));
                let mut outs = outs.into_iter();
                let mut reports = Vec::new();
                let mut unsolved_by = owners.dealt(std::mem::take(&mut built.unsolved), |u| u.span);
                let notes = std::mem::take(&mut built.notes);
                let open: Vec<bool> = unsolved_by.iter().map(|u| !u.is_empty()).collect();
                let told = (built.goals, built.notes, Vec::new());
                NoteKind::WithItsBlock,
                place: &self.place_here(),
                reason = "the group's record has a read of each of these rows"
                rec: &self.recorder,
                self.decls.extend(reports.into_iter().rev());
                self.reject_a_block(&figs, tk, block, (failed, e), told);
                table: &self.table,
                }
                }
                }
                }
                }
                } else {
                });
                };
                };
            #[expect(
            && let (Some(_), [(_, defined)]) = (defines.take(), entered)
            && names.iter().all(|n| n.under.is_empty())
            && self.table.whether_it_waits_or_not(*defined).kernel != KernelRef::Unadmitted
            ));
            )]
            ..
            _ => failed,
            admitted: by_the_core,
            asked.ast.replace(*openee, crate::ast::Tm::Head(defined));
            Err(e) => {
            Err(e) if e.cut_short.is_some() => owners.of_the_error(e),
            failed,
            false => g.span,
            figs,
            let after_it = || scope.from(*record);
            let at = tk.span(*name);
            let defined = crate::ast::Head::global(*defined);
            let field = |n: &crate::scope::OpenedName| {
            let mut rep = figs.sibling_report(tk.text(*name).to_string(), at, Status::Rejected);
            let teller = crate::elab::Teller {
            mut built,
            names,
            Ok(outs) => {
            Ok(outs) if !built.goals.is_empty() || !built.unsolved.is_empty() => {
            openee, defines, ..
            record: Some(record),
            rep.goals = goals;
            rep.note(Note::new(
            rep.note_each(with_what_is_shown(notes, waiting, (&goals, &[], None)));
            return;
            return;
            self.decls.push(rep.settled());
            self.fields_opened = Some(names.iter().map(field).collect());
            specs,
            teller.tell(&self.globals, refused)
            true => owners.names[failed],
            |this: &mut Self, scope: &mut GlobalTable, enter: &mut Enter<'_>| {
            || (self.decls[reports_before..].iter()).any(|d| d.status.is_rejected())
            || self.fields_opened.is_some()
            }
            }
            }
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        (failed, e): (usize, ElabError),
        (goals, notes, auxiliary): (Vec<Goal>, Vec<Note>, Vec<AuxReport>),
        (group, entered): (&Scoped, &[(TokIx, GlobalId)]),
        (specs, owners, waiting): (&[MemberSpec<'_>], &Owners<'_>, &[crate::report::Waits]),
        // (a front end has said which record it is)
        // (a goal on a refused member blames the author, and on a skipped one it does not: [`DeclReport::blame`])
        // (A refusal of the kernel's that stands in a limit's place was put there after the task, which had named the first member for the limit.)
        _ = self.admit_group(tk, scope, &asked, declared);
        answered.map_err(|refused| {
        answered: Result<T, antt_terms::Error>,
        answered: Result<T, antt_terms::Error>,
        declared: &Declared,
        e: ElabError,
        e: ElaboratedFunctionGroup<'_>,
        enter: &mut Enter<'_>,
        figs: &Figures,
        figs: &Figures,
        for (_, ((name, ..), (goals, notes))) in others.filter(|(j, _)| *j != failed) {
        goals: Vec<Goal>,
        if let ScopedKind::Open {
        if let ScopedKind::Open {
        if names_opened(group).is_empty()
        lent: crate::elab::Lent<'_>,
        let (goals, notes) = std::mem::take(&mut told[failed]);
        let before = (self.decls.len(), self.info.len(), self.filled.len());
        let block = (&specs[..], &owners, &waiting[..]);
        let ElaboratedFunctionGroup {
        let enter_all_unadmitted =
        let errors = self.decls.drain(before.0..).flat_map(|d| d.errors);
        let failed = match &built.result {
        let goals = owners.dealt(goals, |g| match skipped {
        let limits: Vec<Limit> = errors.filter_map(|e| e.limit).collect();
        let mut asked = group.clone();
        let mut rep = figs.rejected(tk, specs[failed].0, e, goals, notes);
        let mut told: Vec<_> = (goals.into_iter().zip(owners.notes_dealt(notes, failed))).collect();
        let notes = with_what_is_shown(notes, waiting, (&goals, &[], Some(&e)));
        let others = specs.iter().zip(told).enumerate();
        let owners = Owners::of(&specs, tk);
        let skipped = e.kind == ElabErrorKind::DependsOnUnadmitted;
        let waiting = std::mem::take(&mut built.waiting);
        limits.into_iter().for_each(|limit| self.feels(limit));
        match built.result {
        notes: Vec<Note>,
        rep.auxiliary = auxiliary;
        reports_before: usize,
        scope: &mut GlobalTable,
        scope: &mut GlobalTable,
        self.decls.push(figs.rejected(tk, tok, e, goals, notes));
        self.decls.push(rep);
        self.filled.truncate(before.2);
        self.info.truncate(before.1);
        self.open_refused = false;
        self.stands_here.clone()
        self.told_here_of(answered, crate::elab::Lent::default())
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tok: TokIx,
        {
        {
        {
        }
        }
        }
        }
        }
        } = &group.kind
        } = &mut asked.kind
        } = e;
        })
        });
        };
    ) -> Result<T, Refusal> {
    ) -> Result<T, Refusal> {
    ) {
    ) {
    ) {
    ) {
    /// [`Self::told_here`] of the call that hands a data declaration over. `lent`: [`crate::elab::Teller::lent`].
    /// `answered`, with any refusal printed for the group at hand ([`crate::elab::Teller::tell`]).
    /// After `group` has been admitted, if it is an `open` that was not refused and whose fields are not known yet: it came from a record, or it defines its value.
    /// elaborator's knows is left out: the symbols of the body, and the bodies that the task has read. So no stuck eliminator is shown as a call.
    /// Record a `mutual` block that is refused by `e`, in its member `failed`.
    /// Record a rejected declaration, with whatever goals were found before the error.
    /// Reports the block and enters its members.
    /// The definition, if the kernel has it, or else the value is typed for them. That reads what the group's own elaboration has read, and leaves no report; a limit that it meets counts as felt.
    /// Where the group at hand stands, for what is said when the kernel refuses it after its elaboration. What only a task of an
    fn reject_a_block(
    pub(super) fn find_the_fields_opened(
    pub(super) fn finish_function_group(
    pub(super) fn place_here(&self) -> crate::elab::Place {
    pub(super) fn reject(
    pub(super) fn told_here<T>(
    pub(super) fn told_here_of<T>(
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The reports and rows of `open` lines, records, data types and `mutual` blocks.
impl Elaborating {
use super::*;
}
