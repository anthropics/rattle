



















































                                .number(u64::from(self.depth))
                                .number(u64::from(self.fits))
                                .term(field)
                                .words(" (`depth n` at the end of the call sets it)");
                                .words(" (`fits n` at the end of the call sets it)");
                                .words("`, is a lemma only where it is listed");
                            .number(*after)
                            .number(*after)
                            .term(goal)
                            .words(" steps, and to see what a field says, or to hold it against a goal, may take much computing. List the field that is meant, or apply it by hand");
                            .words(" steps. Apply the lemma that is meant by hand");
                            .words(". The search with them broke off: it may take ")
                            .words("` fits a part of `")
                            .words("` stands for, or apply that equation by hand");
                            .words("`, which the search came to"),
                            .words(whose)
                            by_omega,
                            by_the_closure,
                            false => came_to.say(". ", to),
                            met,
                            part,
                            path,
                            shown: Some(shown), ..
                            to.words(", where not every way was tried: `search` written at that part says why");
                            to.words(", where the search met the call's depth of ")
                            to.words(", where the search spent the call's count of ")
                            to.words(". A field that is a function, such as `")
                            to.words(". Running the listed lemmas of one premise forward broke off, so what they yield was not all tried: list fewer such lemmas, or apply the one that is meant by hand");
                            to.words(". The listed lemmas of one premise yield more than was tried: list fewer such lemmas, or apply the one that is meant by hand");
                            to.words("the constructor's congruence")
                            true => untold = Some((came_to, true)),
                        ", of ",
                        ". It takes no data type apart whose declaration has an index or a path constructor",
                        "`, and it is not among the values that could be read off for atoms",
                        "function, from a proof of what is left to a proof of what stood (or back, for `simp L at h`),",
                        "The function",
                        .number(*after)
                        .number(*after)
                        .number(*after)
                        .number(*after)
                        .number(*after)
                        .number(*after)
                        .number(*after)
                        .number(*more_wanted as u64)
                        .number(ONE_LOOK)
                        .quoted(&lemma.written)
                        .term(&one.premise)
                        .term(ty))
                        .words(" more premises");
                        .words(" steps together: write the record or the pair out, with a call of `search` at each part");
                        .words(" steps. Give that argument by hand");
                        .words(" steps. If it is wanted, write the lemma, applied to its arguments, in the call's list");
                        .words(" steps. List the lemma that is meant with its arguments, or apply it by hand");
                        .words(" steps. Prove the arguments' paths by hand");
                        .words(" steps. Rewrite by hand, with `rw` or `simp`");
                        .words(" steps. Write the record or the pair yourself, with `search` at its fields");
                        .words(" steps: if the goal should follow from a hypothesis that ends in one, apply that by hand");
                        .words("` yields, and maybe others, was left out: looking at it took over ")
                        .words("`");
                        .words("`, and the list names no constructor of `")
                        .words("name that evaluator in the `unfolding` line");
                        .words("the clause has to be the look-up alone; if it is, name the look-up in the `unfolding` line");
                        came_to.say(to);
                        false => "list a term of each type",
                        Fitting::Hypothesis { shown }
                        Fitting::Lemma { entry, shown: None } => to.quoted(&entry.written),
                        Fitting::Rewriting => to.words("rewriting by the list's equations"),
                        Fitting::TheConstructorsCongruence => {
                        Fitting::TheGoalsConstructor => to.words("record { … }"),
                        if let Some(field) = a_function {
                        match refused(came_to) {
                        None => to.words("` fits a part of the goal"),
                        None => to.words("a hypothesis"),
                        None => {}
                        OfItsParts::Left {
                        omega_was_asked = true;
                        Some(entry) => to.words("`").quoted(&entry.written).words("`"),
                        Some(goal) => to
                        Some(Met::Count { .. }) => {
                        Some(Met::Depth) => {
                        Some(Met::OfALaterSearch | Met::ByGrind) => {
                        Some(WalkStoppedAt::Count) => {
                        Some(WalkStoppedAt::Depth) | None => {}
                        Some(WalkStoppedAt::Steps) => {
                        to.quoted(written)
                        to.quoted(written).words(" … i`, or prove it by `search ");
                        to.quoted(written).words(" …).0 t` or `(");
                        to.quoted(written).words(" …).1 t`");
                        to.quoted(written).words("`");
                        to.words(", so `simp` does not rewrite by it").advice();
                        to.words(". A search with what the listed lemmas of one premise yield broke off: it may take ")
                        to.words(". In the search that rewrites, ").clause(stop);
                        to.words(". So much for the search without the fields ")
                        to.words("`").quoted(&entry.written).words("`");
                        to.words("apply the half that you need yourself, as `(");
                        to.words("write the argument that the bare side of `");
                        to.words("write the path itself where you need it, `λ i. ");
                        to.words(FOR_EVER).advice();
                        to.words(FOR_EVER).advice();
                        true => "list a term of that type",
                        | Fitting::Lemma {
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        } => to.term(shown),
                        },
                    " lemma had"
                    " lemmas had"
                    " rounds in a row, and stops here by a rule of thumb, without proof that `",
                    " rounds in a row. `simp` stops here by a rule of thumb, without proof that `",
                    ". `search` needs the goal fully determined before it looks for a proof",
                    ". Congruence closure does not join the two sides: `cc` in place of `search` ",
                    "list a lemma or a term that proves what is left, `hlevel (lemma)`, or bind a hypothesis that does",
                    (0, _) => {}
                    (_, None) => {
                    (_, Some(after)) => {
                    (to.advice_that_may_not_bear())
                    (to.advice_that_may_not_bear())
                    ),
                    ),
                    );
                    ..
                    ..
                    ..
                    .clause(why);
                    .held(refusal)
                    .held(refusal)
                    .held(refusal)
                    .list(entries, ", ", |to, entry| {
                    .number(*after)
                    .number(*rounds as u64)
                    .number(u64::from(self.fits));
                    .quoted(&entry.written)
                    .quoted(entry)
                    .term(goal)
                    .term(term);
                    .what_it_found(refusal);
                    .words(" (`fits n` at the end of the call sets that count)");
                    .words(" fully determined before it searches ")
                    .words(" rounds, and that goal was left as it stood. Rewrite it by hand, with `rw` or `simp`");
                    .words(" steps, which is what `search` gives it. Written in place of `search`, `omega` may take all the steps that a call may take");
                    .words(" undo one another, so it would apply them for ever. Take one of them out of the list");
                    .words(", with its arguments and levels written; to apply lemmas, or to prove a record whose later fields depend on earlier ones, call `search`");
                    .words(". `assumption` needs the goal fully determined");
                    .words(". `hlevel` needs the goal fully determined");
                    .words(". `reify` waits until that is known");
                    .words("` for atoms"),
                    .words("` is no name of a constructor for atoms, which has one field, a number; or its type has one in the list already");
                    .words("` out of the list; if the proof needs it, apply it by hand");
                    .words("` out of the list; if the proof needs it, apply it by hand");
                    .words("` rewrites a term to computes back to that term, so `simp` would apply it for ever. Take it out of the list; if the proof needs it, apply it by hand");
                    .words("`");
                    .words("keep the operations from unfolding here, or write the expression");
                    .words(match also_left.is_empty() {
                    .words(whole);
                    // (`rw` refuses such an equation too, so it is not advised)
                    a_path_of_fields(to, before);
                    a_path_of_fields(to, path);
                    came_to:
                    came_to: OfItsParts::BrokeOff { after, before },
                    ended,
                    ended: Ended::BrokeOff { after },
                    ended: Ended::BrokeOff { after },
                    ended: Ended::BrokeOff { after },
                    ended: Ended::BrokeOff { after },
                    ended: Ended::BrokeOff { after },
                    ended: Ended::BrokeOff { after },
                    ended: Ended::FoundNothing,
                    ended: Ended::FoundNothing,
                    EntryIs::AConstructor => {
                    EntryIs::ADefinitionOrATerm => {
                    EntryIs::ConverseFunctions => {
                    false => ". These fit the goal, but a premise of each was left unproved: ",
                    false => "goes further, and says which equations it took",
                    false => "of the hypotheses that are records",
                    false => came_to.say(". ", to),
                    for stop in stopped {
                    Gives::AFunction => (
                    Gives::ALineOfTypes => ("line of types", "The line", ", beneath "),
                    if let Some(came_to) = by_omega {
                    if let Some(came_to) = by_the_closure {
                    if let Some(Ended::BrokeOff { after }) = ended {
                    let cut = cut_short_by.iter().map(|bound| (bound, Some(e))).collect();
                    match &one.fits_a_part_of {
                    match at {
                    match met {
                    match rule {
                    match walk_stopped_at {
                    None => to.words(
                    None => to.words("` both read a part of the goal"),
                    Some(term) => to.words("` both read `").term(term).words("`"),
                    Some(ty) => (to
                    stopped,
                    to.clause(&**shut);
                    to.name(constructor).words("`");
                    to.term(&looked.whole).words("`");
                    to.words(
                    to.words(" (").clause(&CutShort(cut)).words(")");
                    to.words(" (`simp L at h` needs no goal: it rewrites the type of a term `h` that you already have)");
                    to.words(" has a premise on other terms than its goal's. That might lead on for ever, so the premise must be at hand: state it as a lemma, and list it");
                    to.words(" lemmas deep, with lemmas still to try")
                    to.words(" lemmas had fitted")
                    to.words(" stopped ").number((*most).into());
                    to.words(" stopped after ").number((*most).into());
                    to.words(", `").term(its_type).words("`");
                    to.words(", `").term(part).words("`");
                    to.words(", and was not applied there: no proof was found of its premise `")
                    to.words(", nor `").term(part).words("`");
                    to.words(", nor that of some further part");
                    to.words(", since the parts may take ")
                    to.words(", whose type is `").term(of_type).words("`");
                    to.words(". ").clause(&AtANumeral(e));
                    to.words(". `").quoted(&one.equation.written);
                    to.words(". `").term(field);
                    to.words(". A fact that `")
                    to.words(". A last search, which reads what stands under binders too, broke off: it may take ")
                    to.words(". Each part of the goal was then searched for by itself. That broke off before ");
                    to.words(". Not every way was tried: ");
                    to.words(". Rewritten, the goal is `").term(left).words("`");
                    to.words(". Searched for by itself, the first part that is left is ");
                    to.words(". So it is with ")
                    to.words(". So much for the searches that build no record. The last search, which proves a record or a pair by its fields, broke off: it may take ")
                    to.words(". The clause for `").name(constructor);
                    to.words(". The clause for atoms names a field of the goal, but is no look-up in it that computes here");
                    to.words(". The last search, in which a goal that nothing else proves is rewritten by the list's equations, broke off: it may take ")
                    to.words(". The last search, in which a path between two applications of one constructor is proved by its arguments' paths, broke off: it may take ")
                    to.words(". The look for a proof of an empty type, which comes last, broke off after ")
                    to.words(". The search in which each premise that shows an argument which the goal does not show is looked to in its turn broke off: it may take ")
                    to.words(". The search that reads under binders takes no field: list the field that is meant");
                    to.words("` hands an expression to no evaluator that unfolds here");
                    to.words("` has that type, but `simp` takes no hypothesis apart");
                    to.words("`").quoted(given).words("`");
                    to.words("`");
                    to.words("`");
                    to.words("`. `simp` looks at what that computes to: a term that the print shows may have computed away");
                    to.words("`.").name(field).words("`");
                    to.words("`simp`: ");
                    to.words("in ").words(whole).words(" `").term(&looked.whole);
                    to.words("the list");
                    to.words("where it is tried in ").words(whole).words(" `");
                    to.words(if n == 0 { reify::NOT_USED[0] } else { ", `" });
                    to.words(reify::NOT_USED[1]);
                    to.words(TRIED_WITH_OMEGA);
                    true => ". These fit the goal, and were not applied: ",
                    true => "goes further, and says what it left out",
                    true => "of the hypotheses and of the listed terms that are records",
                    true => untold = Some((came_to, false)),
                    walk_stopped_at,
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
                    })
                    })
                    };
                    };
                    };
                && !to_list.contains(&&field.written)
                (to.advice_that_may_not_bear()).words("prove that path apart");
                )
                );
                );
                );
                );
                ..
                ..
                .list(&self.fields_left_unproved, ", ", |to, field| {
                .what_it_found(refusal);
                .words("write the argument that an equation leaves open, or list a term of its type or a lemma that proves it");
                .words(match cut_short {
                // (a bound of 0 lets no lemma be applied, so none has had its premises looked at)
                // (two of the clauses begin with the tactic's name themselves)
                // (what is left is to be read first)
                _ => {}
                _ => {}
                _ => {}
                a_field_has_it,
                a_field_has_it: Some(field),
                a_function,
                a_way_takes: Some(way),
                a_way_was_cut,
                also_left,
                and_more,
                at,
                at_a_numeral,
                BoundMet::Count { most } => {
                BoundMet::Depth { most } => {
                broke_off_after,
                by,
                const FOR_EVER: &str = ", so `simp` would apply it to its own result for ever";
                could_apply,
                cut_short_by,
                entries(to, by);
                entries(to, could_apply);
                false => antt_elab::message::A_CALL_THAT_WAS_READ_NO_ADVICE,
                false => to.words("`").name(&binder.name).words("`"),
                fields,
                fields.say(to, ". ", "");
                for (n, constructor) in not_used.iter().enumerate() {
                for one in wanted {
                for part in also_left {
                gives,
                if !cut_short_by.is_empty() {
                if !not_used.is_empty() {
                if *a_way_was_cut {
                if *and_more {
                if *at_a_numeral {
                if *look_up_is_shut {
                if *more_wanted > 0 {
                if *of_no_plain_type {
                if by.is_empty() {
                if let ForEver::PutsItsOwnTermBack { .. } | ForEver::FitsItsOwnResult { .. } = **how
                if let OfIff::EveryEquation = looked.of_iff {
                if let Rewritten::TheGoal = rewrites {
                if let Some(FieldToList { field, .. }) = a_field_has_it {
                if let Some(its_type) = its_type {
                if let Some(left) = rewritten_to {
                if let Some(of_type) = of_type {
                if let Some(shut) = shut {
                if omega_was_asked {
                lead = ". At the first part that is left, ";
                left,
                left,
                let (what, it, over) = match gives {
                let e = &entry.written;
                let e = &entry.written;
                let whole = looked.rewrites.in_words();
                let whole = rewrites.in_words();
                let whose = match self.has_a_list {
                let written = &entry.written;
                line,
                line,
                line.word(", beneath ", to);
                line.word(over, to);
                look_up_is_shut,
                looked.where_an_iff_is_tried(to);
                match (*tried, broke_off_after) {
                match entry_is {
                match no_atoms_of {
                match refused(came_to) {
                match term {
                more_wanted,
                no_atoms_of,
                not_evaluated,
                not_looked_into,
                not_looked_into.say(to, ". ", "");
                not_used,
                of_no_plain_type,
                of_type,
                omega_was_asked = true;
                Pass::AFactLeftOut { lemma } => {
                Pass::AnEmptyType {
                Pass::BuildingRecords {
                Pass::Closure { came_to } => came_to.say(to),
                Pass::Congruence {
                Pass::EveryPremise {
                Pass::Forward {
                Pass::ItsParts {
                Pass::ItsParts {
                Pass::Rewriting {
                Pass::Rewriting {
                Pass::UnderBinders {
                Pass::UnderBinders {
                refusal,
                refusal,
                refusal.sentence(to);
                refusal.sentence(to);
                refusal.whose_and_then(to);
                refusal.whose_and_then(to);
                rewrites,
                rewritten_to,
                shut,
                term,
                to.advice_that_may_not_bear()
                to.advice_that_may_not_bear()
                to.advice_that_may_not_bear().words(
                to.clause(&**how);
                to.list(&self.fitting, ", ", |to, rule| {
                to.list(by, ", ", |to, given| {
                to.name(&both[0]).words("` and `").name(&both[1]);
                to.number(*rounds as u64).words(
                to.number(*rounds as u64).words(
                to.number(u64::from(*way))
                to.quoted(&entry.written).words("` ends in a path over a line of types that varies: transport with `coe`/`com` and a line of types that you write yourself");
                to.quoted(e)
                to.quoted(e)
                to.quoted(e).words("` would be applied for ever. Take `");
                to.quoted(e).words("` would be applied for ever. Take `");
                to.quoted(e);
                to.quoted(e);
                to.quoted(e);
                to.quoted(e);
                to.quoted(e);
                to.quoted(e);
                to.quoted(e);
                to.quoted(e);
                to.quoted(e);
                to.term(left).words("`");
                to.words(
                to.words(" deep, with lemmas still to try (`depth n` at the end of the call sets that bound)");
                to.words(" fitted (`fits n` at the end of the call sets that bound)");
                to.words(" gives: ");
                to.words(" in ").words(rewrites.in_words());
                to.words(" of `").quoted(of).words("`");
                to.words(" only where the kernel refuses what is rewritten (as it does where the type of something beside the place depends on the place): ");
                to.words(" settled for it the instance is ill typed there: write its arguments, or take that entry out of the list");
                to.words(" that rewriting by ");
                to.words(" was spent: each lemma that fits takes 1, and each hypothesis, listed term or field that is taken to close a premise which holds an argument that the goal does not show takes ");
                to.words(", and neither is a special case of the other");
                to.words(". Congruence closure joins the goal's two sides, but no proof that it gives is well typed: `cc` in place of `search` may prove the goal, and otherwise tells more");
                to.words(". If the type hides one, state it as `a ≡ b` or `A ↔ B`, or name what hides it in an `unfolding` line; else leave the mark out");
                to.words(". It proves a record of expressions, perhaps a list of values, and paths `run … e ≡ t`, one for each expression");
                to.words(". No hypothesis and no lemma of the list was found to fit the goal as it stands");
                to.words(". No hypothesis fits the goal as it stands");
                to.words("` applied to what that part becomes is ill typed: it may fix a universe level, or ask that two parts become the same type. List a congruence that is general enough");
                to.words("` does not end in a path `a ≡ b` with both its ends");
                to.words("` does not hold by `refl` with what was found");
                to.words("` fits only where it would leave the term as it is written");
                to.words("` leads to a part that the list rewrites, but `");
                to.words("` permutes or repeats its variables, and is applied only where that makes the term smaller in `simp`'s order, which it does nowhere here (to apply it anyway, write its arguments or use `rw`)");
                to.words("` that is to be found is a bare variable, which everything fits");
                to.words("`").quoted(&entry.written).words("`");
                to.words("`").quoted(&entry.written).words("`");
                to.words("`").quoted(&entry.written).words("`");
                to.words("`").quoted(e).words("` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result ");
                to.words("`").quoted(e).words("` has rewritten a term to one that contains that same term, and then that copy too, ");
                to.words("`");
                to.words("`");
                to.words("`, but `simp` could not confirm that what stands there for one of its arguments has that argument's type: write its arguments");
                to.words("`, but does not show one of its arguments, and `simp` proves no side condition for a congruence: write that argument");
                to.words("`, but neither that part nor a listed record shows one of its level parameters: write its level arguments");
                to.words("`, but the match does not settle one of its arguments, and nothing supplies that argument");
                to.words("`, but with the arguments that ");
                to.words("`assumption`: ")
                to.words("`assumption`: nothing at hand has the type `");
                to.words("`hlevel` proves `IsProp T`, `IsSet T`, `Discrete T`, `Dec (a ≡ b)`, a path, or a statement in which an entry of its list ends. The goal is `")
                to.words("`hlevel`: ")
                to.words("`hlevel`: nothing proves `").term(left).words("`");
                to.words("`reify`: ")
                to.words("`reify`: ").clause(&**why);
                to.words("`reify`: `")
                to.words("`reify`: `").term(path);
                to.words("`reify`: no clause of the evaluator reads `")
                to.words("`reify`: the evaluator's clauses for `");
                to.words("`search`: ").held(refusal).words(
                to.words("`simp` came back to a goal that it had already rewritten: ")
                to.words("`simp` came back to a goal that it had already rewritten: what `")
                to.words("`simp` could apply ");
                to.words("`simp` found no instance of an equation of the list ");
                to.words("`simp` needs an equation in its list: none of these entries has a type that ends in a path `a ≡ b`, or in a pair of converse functions `(A → B) × (B → A)`");
                to.words("`simp` needs homogeneous paths `a ≡ b` (both ends in one type), and the entry `");
                to.words("`simp`: ").held(refusal).words(". `simp` needs ");
                to.words("`simp`: the entry `").quoted(&entry.written);
                to.words("`simp`: the kernel refuses the ").words(what);
                to.words("`simp`: the side of `").quoted(written);
                to.words("`←` turns an equation round, and `simp` finds none in this entry's type");
                to.words("`←` turns an equation round, and the type of this entry ends in no path `a ≡ b`. `search` applies a lemma as it is stated; the mark counts only where it rewrites a goal by the list's equations");
                to.words("A deeper search would find nothing either");
                to.words("a goal was left as it stood, because to rewrite it, as `simp` does, would never end. ")
                to.words("a part looks like an instance of `");
                to.words("a part looks like an instance of `");
                to.words("a part looks like an instance of `");
                to.words("a part looks like an instance of `");
                to.words("a part looks like an instance of the congruence `");
                to.words("It stopped ").number(u64::from(self.depth));
                to.words("It stopped after ").number(u64::from(self.fits));
                to.words("It stopped when its count of ")
                to.words("Not every way was tried");
                to.words("Not every way was tried");
                to.words("Not every way was tried: `grind`, which it asks because the list holds `arith`, ran on in one computation and was broken off");
                to.words("the congruence `");
                to.words("The line of types that the kernel refused");
                to.words("the rewriting of a goal was given up after ")
                to.words(if self.depth == 1 { " lemma" } else { " lemmas" });
                to.words(if self.fits == 1 {
                to.words(it);
                to.words(lead).words("`omega` ran too long or too deep in one computation, so `search` went on without it. If a hypothesis computes long and the proof does not need it, bind it as `_`");
                to.words(lead).words("`omega` was tried too, since the list holds its set, and it found no proof. In its own words: ")
                to.words(lead).words("`omega` was tried too, since the list holds its set, and was given up after ")
                to.words(match self.depth == 0 || self.fits == 0 {
                to.words(TRIED_WITH_A_LIST[0]);
                to.words(TRIED_WITH_A_LIST[1]);
                to.words(TRIED_WITH_NO_LIST);
                to.words(whole)
                to_list.push(&field.written);
                tried,
                true => antt_elab::message::A_CALL_THAT_WAS_READ,
                true => to.words("`(").name(&binder.name).words(" : 𝕀)`"),
                wanted,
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
                } => {
                } => {
                } => {
                } => {
                } => {
                } => {
                } => {
                } => {
                } => {
                } => {
                } else if let Some(constructor) = not_evaluated {
                } else {
                } else {
                } if any_field => {
                });
                });
                });
                });
                });
                });
                };
                };
                };
                };
            && !(self.passes.iter()).any(|it| matches!(it, Pass::UnderBinders { .. }));
            (false, _) => {
            (to.quoted(&one.entry.written)).words(")`, or list an equation about the numeral");
            (true, _) if !self.sought_what_fits => {}
            (true, false) => {
            (true, true) => {
            .any(|one| matches!(one.why, WhyNot::ArgumentNotSupplied { .. }));
            .any(|pass| matches!(pass, Pass::WithFields { tried, .. } if *tried > 0));
            .term(&self.goal)
            .words("` was found. ");
            // (in this and the next, the kernel's reason comes first: every surface cuts a long message at its end, and the line can be long)
            _ => false,
            _ => None,
            ByOmega::GivenUp { after } => {
            ByOmega::GoalIsNotRead => {}
            ByOmega::RanToTheCeiling => {
            ByOmega::Refused { refusal } => {
            ByTheClosure::DoesNotJoinTheSides { cut_short } => {
            ByTheClosure::NoProofIsWellTyped => {
            ByTheClosure::NothingToGoBy => {}
            came_to.say(lead, to);
            false => {
            Finding::AppliesOnlyWhereTheKernelRefuses {
            Finding::AssumptionWaits { refusal } => {
            Finding::EntryLiesOverALineThatVaries { entry } => {
            Finding::EntryShowsNotBothEnds { entry } => {
            Finding::GoalIsNotDetermined { refusal } => {
            Finding::GoalSaysNoLevel { goal } => {
            Finding::GoesOnForEver { how } => {
            Finding::KernelRefusesARound {
            Finding::LevelIsNotDetermined { refusal } => {
            Finding::ListHasNoEquation => {
            Finding::MarkOnNoEquation { its_type, .. } => {
            Finding::MarkOnWhatEndsInNoPath { .. } => {
            Finding::NoConstructorForAtoms { entry } => {
            Finding::NoEquationApplies { none } => none.word(to),
            Finding::NoEvidence {
            Finding::NoInstance { looked } => {
            Finding::NoProof { searched } => searched.say(None, to),
            Finding::NoProofWithinItsBounds { met, searched } => searched.say(Some(met), to),
            Finding::NotAtHand {
            Finding::NothingReads {
            Finding::OutsideWhatReifyTakes { why } => {
            Finding::PathDoesNotHold { path } => {
            Finding::ReifyWaits { refusal } => {
            Finding::SideToFindIsABareVariable { entry, entry_is } => {
            Finding::TwoClausesRead { both, term } => {
            Finding::WhatItRewritesIsNotDetermined { rewrites, refusal } => {
            ForEver::ComputesBack { entry } => {
            ForEver::FitsItsOwnResult { entry, rounds } => {
            ForEver::PutsItsOwnTermBack { entry, rounds } => {
            ForEver::UndoOneAnother { entries } => {
            if let Pass::Omega { came_to } = pass {
            if let Pass::Rewriting {
            if let Pass::WithFields {
            if let Some((_, true)) = by_omega {
            if let Some(of) = of {
            if let WhyNot::ArgumentNotSupplied {
            match binder.a_dimension {
            match bound {
            match pass {
            match pass {
            match pass {
            None => {
            None if settled => {
            Pass::Grind { checked: true, .. } => true,
            Pass::Grind { refusal, .. } => grind::told::tells_of_a_private_field(refusal),
            Pass::Grind { refusal, checked } => Some((refusal, *checked)),
            return;
            return;
            RewritingStopped::AfterItsRounds { rounds } => {
            RewritingStopped::WouldNeverEnd { why } => {
            Some(Met::ByGrind) => {
            Some(Met::Count {
            Some(Met::Count { a_way_takes: None }) => {
            Some(Met::Depth) => {
            Some(Met::OfALaterSearch) => {
            to.advice().words("if a hypothesis computes long and the proof does not need it, bind it as `_`; or take `arith` out of the list; or give more steps by a larger `fits n` at the end of the call, or `steps n` where it has one");
            to.clause(one);
            to.clause(shut);
            to.further_advice()
            to.further_advice().words("list `");
            to.further_advice().words("use `rw (");
            to.held(refusal);
            to.list(&self.at_listed_terms, ", ", |to, entry| {
            to.list(&self.end_alike, ", ", |to, entry| {
            to.list(entries, ", ", |to, entry| {
            to.number(FITS.into());
            to.number(HEIGHT.into());
            to.quoted(written).words("`");
            to.what_it_found(refusal).words(". ");
            to.words(" around that part, and those of the variables in scope that can be written where the call stands: not one bound as `_`, an implicit argument that the text does not bind, an `elim`'s scrutinee inside its cases, or an induction hypothesis that no pattern names, which in a clause is the result of a recursive call; and a `where`-bound definition is no variable");
            to.words(" lemmas deep and ");
            to.words(" lemmas in all); and for a function type, the same again with its argument taken as a hypothesis. And last, the term that stands in its place inside a λ, a Π or a record type of that part, if the argument appears there by itself and that term does not mention the bound variable, or applied to bound variables, no two alike, and that term mentions no other bound variable. The hypotheses are the variables bound inside ");
            to.words(". `grind` was asked too, since the list holds `arith`. In its own words: ")
            to.words(". An argument that a lemma's conclusion does not show, such as the middle term of a transitivity, is taken only from a hypothesis or a listed term that proves a premise: list the lemma for that premise with its arguments");
            to.words(". Besides, ");
            to.words(". Its searches took these lemmas only at the listed terms that fit an argument of a record type: ");
            to.words(". Of the goal's own fields, no proof was found of ")
            to.words(". These lemmas end in the goal's relation, but no arguments were found that make them prove it. If you meant one, give it its arguments in the list: ");
            to.words(". To have them at other terms too, leave those terms out of the list, and bind by `let` those that are no hypotheses");
            to.words(". Where an equation, other than a congruence, fits a part and leaves an argument open, this is tried for the argument: an entry of the list that has exactly its type; for a path, `refl`, then `simp` by the same list. If nothing later in the equation depends on the argument, these too: a hypothesis of its type; a hypothesis that is a function, or a lemma of the list or of its sets that ends in no path, if that proves an instance of it (the lemma's own premises are proved in the same way, at most ");
            to.words(". Where it enters a `→` of the goal itself, it does not use the fields or the equations of the hypotheses there, nor an empty type among them: bind them, `λ x. search …`");
            to.words("the search for a side condition");
            to.words(match self.lists_a_bare_name {
            to.words(over);
            to.words(whole);
            true => {
            WhyNot::ArgumentNotOfItsType => {
            WhyNot::ArgumentNotSupplied {
            WhyNot::ArgumentOfACongruenceNotShown => {
            WhyNot::CongruenceDoesNotTakeTheResult => {
            WhyNot::IllTypedAsSettled { by } => {
            WhyNot::LevelNotShown => {
            WhyNot::WouldLeaveItAsWritten => {
            WhyNot::WouldNotMakeItSmaller => {
            {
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
            }
            } = &one.why
            } = pass
            } = pass
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            }) => {
            });
            });
            });
            });
            };
            };
        &self,
        &self,
        (omega_was_asked, untold)
        // (`grind` does use them)
        // (`omega`'s own words are long, and a refusal is cut at its end: where it has refused the part that is left, those alone are told)
        // (`omega`'s refusal goes last: a refusal is cut at its end, and this is what can best be lost)
        // (a refusal is cut at its end: so values that break the goal come first)
        // (an argument under a binder is passed over at first too, and then read)
        // (each field once; this advice goes before what the held refusal advises)
        // (last: what the held refusal advises begins "name it", of the definition that the finding ends with)
        // (the parts are searched last. Of a part, only a bound met, and what the closure and `omega` said, are told here)
        // (What is tried for such an argument is said once, behind the reasons. Its opening names what it goes on to speak of, the argument, the part and the equation, since the reason before it may be
        // A search that found nothing is told only where the reader can do something about it. First, of the goal itself, what the search that rewrites remembers.
        // another equation's, or of another kind: a congruence's, for which none of this is tried. Said with each, it filled a report's message by the third, and the reasons after that were cut off.)
        // EACH SENTENCE FROM HERE ON OPENS WITH ". " AND ENDS WITH NO FULL STOP: any of them may be the last, and what was found ends in none (the printer puts "; " after it).
        // the list holds `omega`'s kit: so a front end that passes several refusals on can give it once.
        // The standing paragraph says what `search` does, not what is wrong here: so in lines it comes after what was found. It is the same for every call with a list, but for a sentence more where
        /// `left` speaks, as it is written, of a data type that is declared with an index or a path constructor
        /// `None`: they yielded nothing, and no search was made
        /// a constructor whose clause hands an expression to no evaluator that unfolds here
        /// a field of a hypothesis that has the argument's type
        /// a look-up of atoms names a field of the goal, and is not stuck on it
        /// a numeral stood where the equation has a constructor, which `simp` does not read so
        /// a rule has a premise on other terms than its goal's, and that was not at hand
        /// how many facts they yielded
        /// how many fields there are. With none, no search was made.
        /// how many more there are
        /// how many more there are
        /// how many steps that is
        /// It broke off after so many steps; or the search with fields and unknowns did.
        /// its refusal, whole, with its own matter
        /// its small share of computing has left something out, so that `cc` would compute more, or the laws of constructors were broken off
        /// none, if the type has levels of the entry's own
        /// rewritings that were stopped, each kind once
        /// that part, under the variables that the goal binds around it
        /// that part, unless it stands under a binder that it names
        /// that rule, if it is an entry of the list; else it is a hypothesis
        /// the argument's type; `None` if that mentions a variable which is bound inside what is rewritten
        /// the bound that the part's searches met, if they met one
        /// the bounds that cut a search for it short, each once
        /// the constructors whose clauses are not used
        /// The entries whose equations were applied since the earlier round, in the order in which they were applied, each text once. There may be one only: an entry can give several equations. Of two entries whose texts are cut
        /// the equations that were applied in the round, each once
        /// the equations, each once
        /// the fields that lead from a proof of the goal to the part, from the outside in
        /// the first few of the list's equations, each once
        /// the first few premises for want of which an equation that fits was not applied
        /// the first field that is a function and is not itself listed: such a one is no rule
        /// the first part, if the call cannot build it from its fields
        /// the first such lemma
        /// the kernel has checked the values at which it says that the goal fails
        /// The lemma as a term where the call stands. `None` of a constructor, which is told as the list writes it and not as the function that it is taken for.
        /// the listed terms that settled them, as they are written, each once; perhaps none
        /// the next such parts, likewise
        /// the part that was not begun, by the fields that lead to it
        /// the part's type
        /// the statement that is left, under the variables that the goal binds around it
        /// the type of expressions of which the list names no constructor; `None`: the values are given, and do not hold the term
        /// the walk that ran them forward stopped before it had run them all
        /// to the same 60 bytes only the first is here.
        /// what `omega` came to at the part, if it was asked
        /// what congruence closure came to at the part, if it was asked
        /// what the call's own goal was rewritten to
        /// what the walk over the fields could not look into
        /// Where a search kept unknowns: what each way of closing a premise that holds one takes of the count. A lemma that fits takes 1.
        /// whether more were found than are named
        a_field_has_it: Option<FieldToList>,
        a_function: Option<ShownTerm>,
        a_way_takes: Option<u32>,
        a_way_was_cut: bool,
        after: u64,
        also_left: Vec<ShownTerm>,
        and_more: bool,
        at: Option<Box<Entry>>,
        at_a_numeral: bool,
        before: Vec<NamedItem>,
        both: Vec<NamedItem>,
        broke_off_after: Option<u64>,
        by: Vec<Entry>,
        by: Vec<Quoted>,
        by_omega: Option<ByOmega>,
        by_the_closure: Option<ByTheClosure>,
        checked: bool,
        could_apply: Vec<Entry>,
        cut_short: bool,
        cut_short_by: Vec<BoundMet>,
        ended: Ended,
        ended: Option<Ended>,
        entries: Vec<Entry>,
        entry: Box<Entry>,
        entry: Entry,
        equations: Vec<Entry>,
        fields: NotLookedInto,
        for one in &self.not_applied {
        for pass in passes {
        for pass in passes {
        for pass in passes {
        for pass in passes {
        for pass in passes {
        for pass in passes {
        for written in to_list {
        gives: Gives,
        if !self.end_alike.is_empty() {
        if !self.fields_left_unproved.is_empty() {
        if an_argument_is_wanted {
        if an_argument_is_wanted {
        if let OfIff::NoEquation = self.of_iff {
        if let Some((came_to, _)) = by_omega {
        if let Some((refusal, false)) = by_grind {
        if let Some((refusal, true)) = by_grind {
        if let Some(binder) = &self.beneath {
        if let Some(Met::ByGrind) = met {
        if let Some(one) = self.not_applied.iter().find(at_a_numeral) {
        if let Some(refusal) = &self.besides {
        if let Some(shut) = (self.shut.as_ref()).filter(|_| !self.grind_tells_of_it()) {
        if self.besides.is_some() {
        if self.entered_the_goal && !by_grind {
        if self.fitting.is_empty() && self.shows_a_call_that_was_read {
        if settled {
        if unknowns && met.is_none() && self.lists_a_bare_name && !self.fitting.is_empty() {
        its_type: Option<ShownTerm>,
        left: ShownTerm,
        left: ShownTerm,
        lemma: Entry,
        let (mut omega_was_asked, mut untold) = (false, None);
        let (omega_was_asked, by_omega) = self.say_what_it_came_to(met, to);
        let an_argument_is_wanted = (self.not_applied.iter())
        let any_field = (passes.iter())
        let at_a_numeral = |one: &&NotApplied| matches!(one.why, WhyNot::ArgumentNotSupplied { at_a_numeral, .. } if at_a_numeral);
        let by_grind = (self.passes.iter()).any(|it| matches!(it, Pass::Grind { .. }));
        let by_grind = self.passes.iter().find_map(|pass| match pass {
        let e = &self.entry.written;
        let e = self.0;
        let entries = |to: &mut Wording, entries: &[Entry]| {
        let mut lead = ". ";
        let mut to_list: Vec<&Quoted> = Vec::new();
        let passes = &self.passes;
        let refused = |came_to: &ByOmega| matches!(came_to, ByOmega::Refused { .. });
        let settled = !self.at_listed_terms.is_empty() && !by_grind;
        let unknowns = (self.passes.iter()).any(|it| matches!(it, Pass::WithUnknowns))
        let whole = self.looked.rewrites.in_words();
        let whole = self.rewrites.in_words();
        line: Box<RefusedLine>,
        line: Box<RefusedLine>,
        look_up_is_shut: bool,
        match &self.why {
        match (self.fitting.is_empty(), self.has_a_list) {
        match met {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.has_a_list {
        met: Option<&Met>,
        met: Option<Met>,
        more_equations: usize,
        more_wanted: usize,
        no_atoms_of: Option<ShownTerm>,
        not_evaluated: Option<NamedItem>,
        not_looked_into: NotLookedInto,
        not_used: Vec<NamedItem>,
        of_no_plain_type: bool,
        of_type: Option<ShownTerm>,
        part: ShownTerm,
        path: Vec<NamedItem>,
        refusal: Box<KernelsRefusal>,
        refusal: Box<KernelsRefusal>,
        refusal: HeldMessage,
        rewrites: Rewritten,
        rewritten_to: Option<ShownTerm>,
        self.looked.where_an_iff_is_tried(to);
        self.passes.iter().any(|pass| match pass {
        self.say_what_was_tried_besides(to)
        shown: Option<ShownTerm>,
        shut: Option<Box<Shut>>,
        stopped: Vec<RewritingStopped>,
        term: Option<ShownTerm>,
        term: ShownTerm,
        to.advice_that_may_not_bear();
        to.list(&self.not_applied, "; ", |to, one| {
        to.quoted(e);
        to.quoted(e);
        to.quoted(e);
        to.words(" itself, and at the parts that `→` and `×` build it from: a codomain, a domain that its codomain does not mention, a field's type that no later field's type mentions, and the last fields of a record type of three fields or more, read as a pair (`A × B × C` as `A × (B × C)`, and `B × C`). In an argument of anything else, such as `F A`, it is tried only if the list holds a congruence for that: a lemma of the form `(X ↔ Y) → (F X ↔ F Y)`");
        to.words(")` does read it so; or list an equation about that numeral");
        to.words(". An entry whose type ends in `A ↔ B` is tried at ");
        to.words(".").name(field);
        to.words(": `").term(&self.shown).words("`");
        to.words("` at a part where a numeral stands in the place of a constructor in `");
        to.words("`. Why each equation of the list was not applied: ");
        to.words("`: it does not read a numeral as a constructor applied to a smaller numeral (`5` as `suc 4`), since rewriting again and again would take every numeral apart. `rw (");
        to.words("`search`: no proof of `")
        to.words("`simp` did not apply `");
        to.words("`simp`: ").list(&self.0, "; ", |to, (bound, of)| {
        to.words("`simp`: no equation of the list can be applied in ");
        to.words(whole).words(" `").term(&self.looked.whole);
        to.words(whole);
        to: &mut Wording,
        to: &mut Wording,
        tried: usize,
        walk_stopped_at: Option<WalkStoppedAt>,
        wanted: Vec<Wanted>,
        yielded: usize,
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
        })
        });
        });
        });
        };
    " antt's docs/primer-tactics.md has the order and the bounds, under `search L`. List the lemma that is missing, or apply one by hand",
    " At a goal of arithmetic `omega` is tried too, since the list holds its set.";
    "what is tried: the hypotheses, which are the variables that can be written where the call stands, and the list's lemmas, applied backward (not one that ends in a variable of its own, as `{P : Type 0} → … → P` does); the hypotheses' fields; then rewriting by the list's paths, and congruence closure.",
    ) -> (bool, Option<(&ByOmega, bool)>) {
    ) -> (bool, Option<(&ByOmega, bool)>) {
    /// (A refusal that is made while the list is being read goes by what was read so far: there an entry has the set that brought it, though the list writes it further on. So it has in what `simp` finds of its
    /// [`Searched::say_what_it_came_to`]'s sentences on what was tried after the first search. It answers whether `omega` was asked, at `goal` or at a part of it.
    /// [`Searched::say`]'s sentences after the first: how the searches for `goal` ended. With no full stop at the end. It answers as [`Searched::say_what_was_tried_besides`] does.
    /// `assumption`: no listed term, no hypothesis and no field of one has the type of a part of the goal.
    /// `assumption`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    /// `grind`, asked because the list holds `omega`'s set
    /// `grind`, which the call asked, ran on in one computation and was broken off
    /// `hlevel`: no hypothesis, no entry of the list and no rule proves a part of the goal.
    /// `hlevel`: the goal is no `IsProp T`, `IsSet T`, `Discrete T` or path, and no entry of the list ends as it does.
    /// `hlevel`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    /// `most` had fitted
    /// `omega`, asked at the call's own goal, since the list holds its set
    /// `reify`: an entry of the list is no bare name of a constructor whose one field is a number, or the second such of one type. The error's place is the entry.
    /// `reify`: no clause reads a part of a path's right end, and it cannot be an atom.
    /// `reify`: the clauses of two constructors read a part of a path's right end, and neither is the more special.
    /// `reify`: the goal is no record of data and of paths that tell each of them.
    /// `reify`: the goal, or the type of a variable that it names, is not determined yet. The elaborator's own refusal says which unknown is open.
    /// `reify`: with what was found, the two ends of a path are not equal.
    /// `search` found no proof, and met no bound: a deeper search would find nothing either.
    /// `search` found no proof, and not every way was tried: it stopped at a bound.
    /// `search`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    /// `search`: the mark `←` stands on an entry whose type ends in no path. The error's place is the entry, or the name of the set that brought it. (No word shows the entry.)
    /// `simp` rewrote nothing, though parts of what it was to rewrite look like instances of equations of the list: each such equation is told with why it was not applied.
    /// `simp` rewrote nothing: at each place where an equation could be applied, the kernel refused what would be rewritten. The first such refusal is told. The error's place is the term that the kernel
    /// `simp` rewrote nothing: no part of what it was to rewrite looks like an instance of an equation of the list.
    /// `simp`: its rounds go on for ever, or are taken to (spec §4.13, "What goes on for ever"), by the equations that `how` names.
    /// `simp`: no entry of the list is an equation: none has a type that ends in a path, or in a pair of converse functions. The error's place is the list.
    /// `simp`: the kernel refuses what a round of rewriting gives. The error's place is the term that the kernel blames, or else the call.
    /// `simp`: the mark `←` stands on an entry in whose type it reads no path and no pair of converse functions. The error's place is the entry, or the name of the set that brought it.
    /// `simp`: the side of an entry of the list that is to be found is a bare variable, one of the arguments that the entry leaves open, which everything fits: `simp` would apply it to its own result for
    /// `simp`: the type of an entry of the list ends in a path over a line of types that varies, and `simp` rewrites by a path whose two ends lie in one type. The error's place is the list.
    /// `simp`: the type of an entry of the list ends in a path type that does not show both its ends. The error's place is the list.
    /// `simp`: what it is to rewrite is not determined yet. The elaborator's own refusal says which unknown is open.
    /// a branch came to be `most` deep, with more still to try
    /// a branch came to be as many lemmas deep as the call lets it ([`Searched::depth`]), with lemmas still to try
    /// A definition or an axiom that the list names has fitted nothing as a lemma, and cannot be opened where the call stands either: the refusal to open it. (Told here only where an argument was not supplied. Else it is the call's refusal.)
    /// a fact that a lemma yielded forward was left out, since one look at it took too many steps
    /// a function from a proof of what is left to a proof of what stood, or back: a round of lemmas that end in `A ↔ B`
    /// a hypothesis that is a function
    /// a lemma of the list or of one of its sets
    /// a lemma whose type ends in a pair of converse functions, `(A → B) × (B → A)`
    /// a line of types from what stood to what is left
    /// a search for a proof of an empty type, from which any goal follows: made where something in reach is one or ends in one
    /// a search in which a goal that nothing else proves is rewritten by the list's equations
    /// a search in which a path between two applications of one constructor is proved by its arguments' paths
    /// a search in which a record or a pair is proved by its fields
    /// a search in which a rule may keep an unknown: an argument that the goal does not show
    /// a search in which each premise that shows an argument which the goal does not show is looked to in its turn
    /// a search with the fields and with unknowns. (If it broke off, [`Pass::WithFields`] says so.)
    /// a search with the fields of the hypotheses and of the listed terms that are records
    /// a search with the matcher's second reading, which goes under binders; it takes no field
    /// a search with what the listed lemmas of one premise yield, run forward from the hypotheses, the listed terms and the fields
    /// all do
    /// at its count of facts
    /// at its count of steps
    /// at the call's depth
    /// blames, or else the call.
    /// congruence closure, asked at the call's own goal
    /// each part of the goal, a record or a pair, searched for by itself, as the call's own goal is
    /// ever. Two sorts of entry are passed over for it, and this is found of the first such only if the list then holds no equation: one with no mark `←` that `simp` may also fill an argument with, and one
    /// Go by `whole()`. The item may be private to another module, so a text that writes its whole name need not be admitted.
    /// how many lemmas deep a branch may go, in each of the searches: the call's `depth n`, or the default
    /// how many lemmas may fit, in each of the searches: the call's `fits n`, or the default
    /// how the list can write it
    /// If none fits: the lemmas of the list that take arguments and end in the relation in which the goal ends, if they are at most three. (Not of a path.)
    /// In the order in which they were met; never empty. An entry can stand here more than once: with another reason, or where it gives several equations.
    /// It also returns `omega`'s refusal, which the caller tells, and whether that is of the part.
    /// it broke off after so many steps
    /// It found no proof. Its refusal, whole: with its own matter, an `omega::Finding`. The sentence quotes what it found, and not its advice.
    /// it found nothing
    /// it had made as many rounds as one rewriting may make
    /// it permutes or repeats its variables, and would not make the term smaller
    /// it was given up after so many steps, which is what `search` gives it
    /// it would leave the part as it is written
    /// it would never end, or is taken not to
    /// Its binder after `over`, if it has one, and then what is shown.
    /// its binder; none where it is shown whole
    /// its body, beneath the binder; or the whole of it
    /// Its sentences in a refusal of `search`'s, as [`Searched::say_what_was_tried_besides`] wants them.
    /// Its sentences in a refusal of `search`'s, with no full stop at the end. `lead` ends the sentence before, and may begin this one.
    /// like of its one equation: `rw-side-to-find-is-a-bare-variable`.)
    /// list, since `simp` goes by the first mention of a name.)
    /// neither `depth` nor `fits`: one of the later searches, the walk over the fields or a tactic that `search` asks broke off or was cut short ([`Searched::passes`] says which), or was left to a part's parts, or the call's `parts n` left a record whole
    /// neither the part nor a listed record shows one of its level parameters
    /// No proof was found of a part: the first such. Of its searches only this much is kept; `search` written at that part tells the rest.
    /// none does
    /// of a congruence: applied to what the part beneath it becomes, it is ill typed
    /// of a congruence: the part does not show one of its arguments
    /// of a goal that is itself a record or a pair: the fields of which no search found a proof, each looked for by itself
    /// one computation in it ran on, so it was broken off
    /// one equation does it alone: what it rewrites a term to computes back to that term
    /// some do, and some do not
    /// some lemma of the list is a bare name, so that one could give it its arguments
    /// the bare name of a constructor, of a path
    /// the bare name of a definition, or any other term
    /// the call has a list
    /// the call's count was spent ([`Searched::fits`])
    /// the congruence of the constructor at both ends of the goal, a path
    /// the constructor of the goal's own type, a record or a pair
    /// The declaration that the entry names, with its whole name and its module, if the entry is the bare name of a definition or of a constructor. `None` of any other term: an application, a
    /// The entry as messages write it: its text in the list, with its mark, cut after 60 bytes. Of a set's member, which is written nowhere in the call: as the call could write it.
    /// the equation has rewritten a term to one that contains that same term, and then that copy too, `rounds` rounds in a row
    /// the equations join the goal's sides, and the kernel takes no proof that is read off
    /// the equations undo one another
    /// the goal as it is shown shows a stuck eliminator as the call that the author wrote, where a tactic sees no call
    /// The goal is no path between terms of one type, or something in it is open, or there is no equation. (No word says so.)
    /// the goal is none that it reads
    /// the goal rewritten by the list's equations
    /// the goal that it fits a part of, if that is not the call's own: one that the search came to
    /// the goal's two sides are apart at the end
    /// the goal, or the hypothesis's type
    /// the goal, or the part of it that was left, if the call cannot build it from its fields
    /// the goal, or the part of it that was left, is written as a function type, whose binders the searches have entered
    /// the lemmas that the searches took only at listed terms, since such a term fits an argument of a record type (`omega` and `grind` get them whole)
    /// the match does not settle one of its arguments (most often a side condition), and nothing supplies that argument
    /// the name by which it is shown
    /// the premise of which no proof was found
    /// The refusal's sentences, and the standing paragraph as advice. `met`: the bound that was met, if one was.
    /// The rules that fit the goal as it stands. A premise of each was left unproved; or, under a bound of 0, none was applied.
    /// The set that brought the entry, as its name is written in the list, cut after 60 bytes. `None` of an entry that the list writes itself, whether or not a set of the list holds it too.
    /// the steps that the parts may take together were spent
    /// those were sought, which the run for advice does
    /// variable, a `where`-bound function. It is spelled by the last part of its name, and whether a text can write that where the call stands is not asked: so `is_out_of_reach()` is never set.
    /// what stands at the part for one of its arguments could not be confirmed to have that argument's type
    /// what the equation rewrites a term to holds an instance of the side that it rewrites, whatever its arguments are, and it has been applied to its own result `rounds` rounds in a row
    /// what was tried after the first search, in the order in which it was tried
    /// Where an equation that ends in `A ↔ B` is tried at all, if the list holds one.
    /// Whether `grind`'s refusal, which is quoted, has [`Searched::shut`] too, or values that break the goal.
    /// whose type ends in a pair of converse functions. Of any other it is found at once. The error's place is the list. Which side is to be found is not kept but as the mark in `entry.written`. (`rw` finds the
    /// with the arguments that the list settled for it the instance is ill typed
    AConstructor,
    ADefinitionOrATerm,
    AFactLeftOut {
    AfterItsRounds { rounds: usize },
    AFunction,
    ALineOfTypes,
    AnEmptyType { ended: Ended },
    AppliesOnlyWhereTheKernelRefuses = "simp-applies-only-where-the-kernel-refuses" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
    ArgumentNotOfItsType,
    ArgumentNotSupplied {
    ArgumentOfACongruenceNotShown,
    AssumptionWaits = "assumption-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    BrokeOff {
    BrokeOff { after: u64 },
    BuildingRecords { ended: Ended },
    ByGrind,
    Closure { came_to: ByTheClosure },
    ComputesBack { entry: Entry },
    Congruence { ended: Ended },
    CongruenceDoesNotTakeTheResult,
    ConverseFunctions,
    Count {
    Count { most: u32 },
    Count,
    Depth { most: u32 },
    Depth,
    Depth,
    DoesNotJoinTheSides {
    EntryLiesOverALineThatVaries = "simp-entry-lies-over-a-line-that-varies" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    EntryShowsNotBothEnds = "simp-entry-shows-not-both-ends" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    EveryEquation,
    EveryPremise { ended: Ended },
    FitsItsOwnResult { entry: Entry, rounds: usize },
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    Forward {
    FoundNothing,
    GivenUp { after: u64 },
    GoalIsNotDetermined = "search-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    GoalIsNotRead,
    GoalSaysNoLevel = "hlevel-goal-says-no-level" in TacticRefused, CallIllFormed { goal: ShownTerm },
    GoesOnForEver = "simp-goes-on-for-ever" in RewriteUndetermined, EntryUnusable { how: Box<ForEver> },
    Grind {
    Hypothesis { shown: ShownTerm },
    IllTypedAsSettled {
    ItsParts { came_to: OfItsParts },
    KernelRefusesARound = "simp-kernel-refuses-a-round" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
    Left {
    Lemma {
    LevelIsNotDetermined = "hlevel-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    LevelNotShown,
    ListHasNoEquation = "simp-list-has-no-equation" in RewriteNeedsPath, CallIllFormed,
    MarkOnNoEquation = "simp-mark-on-no-equation" in RewriteNeedsPath, EntryUnusable {
    MarkOnWhatEndsInNoPath = "search-mark-on-what-ends-in-no-path" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    NoConstructorForAtoms = "reify-no-constructor-for-atoms" in TacticRefused, EntryUnusable { entry: Quoted },
    NoEquation,
    NoEquationApplies = "simp-no-equation-applies" in RewriteNoOccurrence, NothingFound { none: Box<NoneApplied> },
    NoEvidence = "hlevel-no-evidence" in NoProofFound, NothingFound {
    NoInstance = "simp-no-instance" in RewriteNoOccurrence, NothingFound { looked: Box<LookedIn> },
    NoProof = "search-no-proof" in NoProofFound, NothingFound { searched: Box<Searched> },
    NoProofIsWellTyped,
    NoProofWithinItsBounds = "search-no-proof-within-its-bounds" in NoProofFound, BoundMet { met: Met, searched: Box<Searched> },
    NotAtHand = "assumption-not-at-hand" in NoProofFound, NothingFound {
    NothingReads = "reify-nothing-reads-a-term" in NoProofFound, NothingFound {
    NothingToGoBy,
    OfALaterSearch,
    Omega { came_to: ByOmega },
    OutsideWhatReifyTakes = "reify-goal-is-outside-its-fragment" in TacticRefused, CallIllFormed { why: Box<reify::Outside> },
    PathDoesNotHold = "reify-path-does-not-hold" in NoProofFound, NothingFound { path: ShownTerm },
    pub a_dimension: bool,
    pub at_listed_terms: Vec<Entry>,
    pub beneath: Option<BinderOfALine>,
    pub besides: Option<HeldMessage>,
    pub brought_by: Option<Quoted>,
    pub depth: u32,
    pub end_alike: Vec<Entry>,
    pub entered_the_goal: bool,
    pub entry: Entry,
    pub equation: Entry,
    pub field: ShownTerm,
    pub fields_left_unproved: Vec<NamedItem>,
    pub fits: u32,
    pub fits_a_part_of: Option<ShownTerm>,
    pub fitting: Vec<Fitting>,
    pub goal: ShownTerm,
    pub has_a_list: bool,
    pub item: Option<NamedItem>,
    pub lists_a_bare_name: bool,
    pub looked: LookedIn,
    pub name: NamedItem,
    pub not_applied: Vec<NotApplied>,
    pub of_iff: OfIff,
    pub passes: Vec<Pass>,
    pub premise: ShownTerm,
    pub rewrites: Rewritten,
    pub shown: ShownTerm,
    pub shows_a_call_that_was_read: bool,
    pub shut: Option<Shut>,
    pub sought_what_fits: bool,
    pub whole: ShownTerm,
    pub why: WhyNot,
    pub written: Quoted,
    pub written: Quoted,
    pub(crate) fn grind_tells_of_it(&self) -> bool {
    pub(crate) fn say(&self, lead: &'static str, to: &mut Wording) {
    pub(crate) fn say(&self, met: Option<&Met>, to: &mut Wording) {
    pub(crate) fn say(&self, to: &mut Wording) {
    pub(crate) fn say_what_it_came_to(
    pub(crate) fn say_what_was_tried_besides(
    pub(crate) fn where_an_iff_is_tried(&self, to: &mut Wording) {
    pub(crate) fn word(&self, over: &'static str, to: &mut Wording) {
    PutsItsOwnTermBack { entry: Entry, rounds: usize },
    RanToTheCeiling,
    Refused { refusal: HeldMessage },
    ReifyWaits = "reify-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    Rewriting {
    Rewriting,
    SideToFindIsABareVariable = "simp-side-to-find-is-a-bare-variable" in RewriteUndetermined, EntryUnusable { entry: Box<Entry>, entry_is: EntryIs },
    SomeEquations,
    Steps,
    TheConstructorsCongruence,
    TheGoalsConstructor,
    to.words("`").list(path, "", |to, field| {
    to.words("`");
    TwoClausesRead = "reify-two-clauses-read-a-term" in TacticRefused, CallIllFormed {
    UnderBinders { ended: Ended },
    UndoOneAnother {
    WhatItRewritesIsNotDetermined = "simp-what-it-rewrites-is-not-determined" in RewriteUndetermined, NotDeterminedYet { rewrites: Rewritten, refusal: HeldMessage },
    WithFields {
    WithFieldsAndUnknowns,
    WithUnknowns,
    WouldLeaveItAsWritten,
    WouldNeverEnd { why: ForEver },
    WouldNotMakeItSmaller,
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
    });
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `simp` finds, as data and in words.
/// A field of a hypothesis that is a pair or a record, or of such a field. `simp` takes no hypothesis apart, but the list can name the field.
/// A line of types, or a function, that the kernel refused.
/// a refusal that is about one entry stands at that entry.)
/// A rule that fits the goal of a `search`.
/// An entry of a tactic's list, or a member of a set that the list names. (Its place in the text is not kept. The tactics hold an entry's text and not its place once the list is read; and
/// An equation of the list fits a part of a goal, and was not applied there for want of a premise.
/// An equation of the list that may fit a part, and was not applied.
/// As `simp`'s refusal says it, and as `simp`'s note and `search`'s refusal and note quote it. It holds no term, no place and no advice apart: a note can say it ([`Wording::of_a_clause_alone`]).
/// determined, that its rounds go on for ever, that they have rewritten nothing, and that the kernel refuses what they give. Whose call it was: [`antt_elab::matter::ByATactic::tactic`]. (What `simp` and `rw` find alike by this file's `closed`: [`super::Finding`].)
/// How a search that may take only so many steps ended, if it found no proof.
/// How far the search for one side condition goes (spec §4.13, "Side conditions"): the height of a branch, and how many
/// How many of a list's equations end in `A ↔ B`. Those are tried at fewer places than the others.
/// How many steps one look at a fact that the listed lemmas have yielded may take, and the work for the note on a proof.
/// How the rounds of a rewriting go on for ever (spec §4.13, "What goes on for ever"). The first two are seen: a round begins with the goal that an earlier round began with. The other two are rules of thumb: the rounds are stopped
/// One thing that `search` tried after its first search had found nothing (spec §4.13, "`search`"), with what it came to. Each is tried only where it can add something, so a refusal lists few.
/// rules may fit.
/// That the equation was not applied where a numeral stands in the place of a constructor: in `simp`'s refusal, and in its note.
/// The binder of a [`RefusedLine`].
/// The bound for which `search` did not try every way.
/// The bound that cut short a search for the proof of a side condition, of `simp`'s or of `rw`'s.
/// The searches for a side condition that a bound cut short, each with the equation that it was for, if that is known: in `simp`'s refusal, and in its note.
/// The standing paragraph on what a `search` with a list tries, up to where `omega` is spoken of, if it is; and from there on.
/// The standing paragraph on what a `search` with no list tries.
/// What `omega` came to when `search` asked it.
/// What `search` had come to when it found no proof.
/// What a `simp` found where equations of its list may fit, and none was applied.
/// What a round of `simp` gives.
/// What an entry is whose side that is to be found is a bare variable ([`Finding::SideToFindIsABareVariable`]): what to do instead goes by it.
/// What came of searching for each part of a goal by itself, if that gave no proof.
/// What congruence closure came to when `search` asked it.
/// What stands between the two where the list holds `omega`'s kit.
/// What the code of this file finds: what `search` finds, what `search` and `simp` find alike of an entry of their lists, what `simp` finds of its list, that what it is to rewrite is not
/// Where a `simp` that rewrote nothing has looked.
/// Where the walk that runs lemmas forward stopped.
/// Why an equation was not applied at a part that it may fit.
/// Why the rewriting of a goal of `search`'s was stopped, and the goal left as it stood.
/// without proof that they would never end.
];
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
const TRIED_WITH_NO_LIST: &str = "what is tried: the hypotheses, which are the variables that can be written where the call stands, applied backward; their fields; then congruence closure. antt's docs/primer-tactics.md has the order and the bounds, under `search L`. No lemma is tried, because this `search` has no list: give it the lemmas that it may apply, `search (lemma₁, lemma₂)`, or apply one by hand";
impl ByOmega {
impl ByTheClosure {
impl LookedIn {
impl RefusedLine {
impl Searched {
impl Worded for AtANumeral<'_> {
impl Worded for CutShort<'_> {
impl Worded for Finding {
impl Worded for ForEver {
impl Worded for NoneApplied {
impl Worded for NotApplied {
impl Worded for RewritingStopped {
pub enum BoundMet {
pub enum ByOmega {
pub enum ByTheClosure {
pub enum Ended {
pub enum EntryIs {
pub enum Finding of a tactic {
pub enum Fitting {
pub enum ForEver {
pub enum Gives {
pub enum Met {
pub enum OfIff {
pub enum OfItsParts {
pub enum Pass {
pub enum RewritingStopped {
pub enum WalkStoppedAt {
pub enum WhyNot {
pub mod reify;
pub struct BinderOfALine {
pub struct Entry {
pub struct FieldToList {
pub struct LookedIn {
pub struct NoneApplied {
pub struct NotApplied {
pub struct RefusedLine {
pub struct Searched {
pub struct Wanted {
pub(crate) const FITS: u32 = 200;
pub(crate) const HEIGHT: u32 = 3;
pub(crate) const ONE_LOOK: u64 = 50_000;
pub(crate) const TRIED_WITH_A_LIST: [&str; 2] = [
pub(crate) const TRIED_WITH_OMEGA: &str =
pub(crate) fn a_path_of_fields(to: &mut Wording, path: &[NamedItem]) {
pub(crate) struct AtANumeral<'a>(pub(crate) &'a Quoted);
pub(crate) struct CutShort<'a>(pub(crate) Vec<(&'a BoundMet, Option<&'a Quoted>)>);
use super::*;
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
