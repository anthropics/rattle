
























                            .map_or(String::new(), |it| it.con(c).name.to_string()),
                        "argument {} of `{}`",
                        &el.data_read(c.data)
                        (0..n).filter(|&k| marked(k).is_none()).count(),
                        .0,
                        .el
                        .map_or(String::new(), |it| it.sorts[sort as usize].name.to_string()),
                        .shown_tm(&by.cx, by.t.st, by.t.el.terms().add(K::Lam(x, body)))
                        format!("elim {name}")
                        name
                        shown(&name)
                    " Not searched inside: {}; any occurrence inside was left as it is.",
                    "`{kw}` made no use of an entry: {}. It can be left out of the list",
                    "`{tactic}` took the first instance of this equation's side in {whole}, `{taken}`; {others} other part(s) of {whole} are instances that differ from it"
                    "`{tactic}` took the first part that it could confirm to be an instance of this equation's side in {whole}, `{taken}`; {others} other part(s) of {whole} look like instances that differ from it"
                    "for another part, write the arguments of the equation around this call: `{kw}` took `{taken}`, one of several parts that fit, and this call's goal may come from it"
                    && el.seen.native_bindings().scalar(ts.get_lit(one).ext).is_some_and(|it| it.print(&ts.get_lit(one).bytes) == "1")
                    && let (K::App(f, _), K::Lit(one)) = (ts.get(f), ts.get(one))
                    && let K::Def(f, _) = ts.get(f)
                    &by.cx,
                    &by.t
                    &el.data_read(DataId(*d))
                    &endpoint.part().plain(),
                    &goal.plain(),
                    ),
                    ),
                    .said_by_the_kernel_in(&by.cx, by.t.st, &no, at, asker);
                    an_end_is_open,
                    antt_text::atoms::atoms(&name).all(|p| words().any(|w| w == p || heads(w, p)));
                    by.held(field(fields, "refusal")?)?.message.finding()
                    by.t.st,
                    con,
                    crate::elab::termmap::shifted(ts, t, 0, here.saturating_sub(depth)),
                    data: DataId(*d),
                    gave_up,
                    if form == "elim" {
                    it_is,
                    item: by.t.el.named_as_said(&whole),
                    its_type,
                    its_type,
                    its_type,
                    left_unsearched,
                    marks([KernelRef::Con(c); 2]),
                    None => format!(
                    occurrences,
                    only_lines,
                    part,
                    places.join(", ")
                    plus = plus.or(el.def_read(f).filter(|it| &**it.name == "Prim.Native.Nat.◌+◌").map(|it| it.ty));
                    refusal,
                    refusal,
                    refusal,
                    rewrites,
                    rewrites,
                    rewrites,
                    rewrites,
                    shown,
                    Some(mark) => format!("implicit {} of `{}`", mark.shown(), shown(&name)),
                    stated(
                    tactic,
                    tactic,
                    tactic,
                    tactic,
                    tactic,
                    tactic,
                    tactic,
                    to_write: by.t.el.quoted_as_kept(&name),
                    under,
                    variable,
                    Vec::new(),
                    where_they_stand,
                    whole,
                    whose,
                    whose,
                    whose,
                    } else {
                    },
                "`{kw}` looks inside a term of a record type, so it also rewrote its field at {at}. Rewrite the proof too, as in `{kw} L ({kw} L at t)`, or use {SIMP}, which leaves such a term whole"
                "`{}` applied to its first {n} argument{}",
                &mut endpoint,
                &mut whole,
                (
                (
                (of(by, fields, "whole")?, of(by, fields, "tactic")?);
                (two(by, it, ["whole", "side"])?, of(by, it, "rewrites")?);
                )
                )
                )
                )
                )),
                ),
                ),
                );
                );
                .0,
                .el
                .found(F::NoOccurrenceOfTheEndpoint { what })
                .found(forms::Finding::RewritesIntoAPretype {
                .of_a_term_that_failed_its_check(),
                .shown_tm(
                .with_sides(Some(goal), None)
                .with_sides(Some(side), None)
                _ => {
                argument,
                at: At(blamed),
                beside: &beside,
                bound: &[(x, false)],
                by.held(field(fields, "refusal")?)?,
                by.placed(field(fields, "whole")?)?.1,
                by.t.el
                by.t.el.terms(),
                by.t.el.whose(&metas),
                by.unnamed.extend(metas.not_in_scope);
                crate::message::antt_syntax::shows,
                endpoint,
                F::PartCannotBeCheckedYet { looks_like }
                F::PartIsNotOfTheArgumentsType { looks_like }
                faces(by),
                field(fields, "it_is").and_then(|it| Datum::of_part(it, by)),
                field(fields, "part").and_then(|it| Datum::of_part(it, by)),
                format!(
                format!("`{kw}` rewrote `{taken}`, one of several parts that fit. For another, write the equation's arguments; to go on with this one, ")
                format!("`{kw}` rewrote {n} occurrence{}.", s(n)),
                if let K::App(f, one) = node
                is: Box::new(el.undetermined_as_data(meta)),
                its_type,
                left_as_they_stand: of(by, it, "left_as_they_stand")?,
                let (name, marks) = head(by, of);
                let c = ConRef {
                let it = format!("{A_BOX} at {}", place(by, &whole, it));
                let marked = |k: u64| marks.get(k as usize).and_then(Option::as_ref);
                let name = shown(by.t.el.can_write(&by.cx, &whole)?).into_owned();
                let name = stated(
                let Part::Ref(0, d) = it else { return None };
                let stands =
                let whole = by.whole(0, *d)?;
                looked_inside: of(by, it, "looked_inside")?,
                looked_inside_in_all: of(by, it, "looked_inside_in_all")?,
                match marked(n - 1) {
                meta,
                motive: Box::new(rw::IllTypedMotive {
                None => F::EquationLiesOverALineThatVaries {
                None => F::WhatItRewritesIsNotDetermined {
                None => refusal,
                None => return Ok(refusal),
                None => ShownTerm::of(
                None if code.ends_with("ends") => F::EquationShowsNotBothEnds {
                not_tested: of(by, it, "not_tested")?,
                NoteKind::TacticIdleEntry,
                of(by, fields, "an_end_is_open")?,
                of(by, fields, "rewrites")?,
                of(by, fields, "rewrites")?,
                of(by, it, "rewrites")?,
                ours(by, field(it, "left_unsearched")),
                ours(by, field(it, "where_they_stand"))?,
                place: el.place_of(meta),
                places.extend((!places.contains(&it)).then_some(it));
                refusal.message.advise(advice);
                return None;
                return None;
                rewrites,
                rewrites,
                rewrites: of(by, it, "rewrites")?,
                s(n)
                said += " At least one position was searched inside but not compared itself, because the search could not derive its type: if such a position is itself the rewritten term, it was left as it is.";
                said += &format!(
                said,
                said_of_those: ours(by, field(it, "said_of_those")),
                shown(&head(by, of).0),
                shown.plain().clipped(4_000),
                ShownTerm::of(&shown)
                ShownTerm::of(&shown),
                side,
                side,
                side: of(by, it, "side")?,
                Some(_) => ShownTerm::of(&beside[0]),
                Some(false) => "leave it out, since it computes here already",
                Some(it_is) => F::EquationIsNoPath {
                Some(part) => F::PathIsNotDetermined {
                Some(Part::Flag(true)) => {
                Some(taken) => refusal.advise(format!(
                Some(true) => "name it instead on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block)",
                stands.then(|| rw::ShutCall {
                stands_inside_a_call_of: shut,
                stands_there,
                tactic,
                tactic,
                tactic,
                tactic,
                the_other_endpoint_occurs: of(by, it, "the_other_endpoint_occurs")?,
                the_other_side_fits: of(by, fields, "the_other_side_fits")?,
                the_whole_shows_the_endpoint: crate::message::antt_syntax::shows(
                two(by, fields, ["whole", "side"])?,
                under: faces(by),
                Vec::new(),
                whole,
                whole,
                whole,
                whose,
                {
                }
                }
                }
                }
                })
                })
                }),
                },
                },
                },
                },
                },
                };
            ". It was inside calls of {names}. To keep one from unfolding, take `abbrev` off it, or its name off the `unfolding` line, or move its use into a lemma"
            "`{kw}` also rewrote in the cases of a stuck `elim`, or in what a call computes to. {SIMP} leaves those as they are"
            "`{kw}` broke off a look into the cases of stuck matches, or into what calls compute to, so it may have missed a place there: state what the call computes to as a lemma, and rewrite by that first"
            "`{kw}` did not rewrite inside a record that is passed whole, because the kernel refuses that rewrite"
            "`{kw}` kept the calls as they are written, since the kernel refuses the rewrite with them opened. An occurrence that only a call's body shows is not rewritten"
            "`{kw}` unfolds a call that has computed, and a clause may have taken the term apart. {SIMP} rewrites the calls as they are written"
            "`{tactic}` leaves out the parts of the goal that lack a variable of the endpoint's normal form (with a dimension in scope, those that mention no variable). So it reads that normal form as far as its first variable, all of it if there is none, before it searches the goal, and again under each face that may change it, so the cost is the size of the part that it reads, not of the endpoint as written",
            "`{tactic}` left {left} of the {all} occurrences: rewriting {it} would make {whole} ill typed, since the type of another term depends on {it}",
            "`{tactic}` looks for that endpoint at every position of the goal once the goal has computed, the cases of a stuck `elim` too (`simp` enters those last), but in parts that cannot hold it: it opens every definition that unfolds here but a call whose own eliminator is stuck, so its cost is the size of what the goal unfolds to, not of the goal as written",
            "again" => format!("(a term met before, holding {n} occurrence{})", s(n)),
            "applied" => format!(
            "applied" if n == 0 => format!("`{}`", shown(&head(by, of).0)),
            "argument" => {
            "face" | "tube" => format!("{form} {n} {}", by.said(of)),
            "projection" => format!("projection .{}", by.said(of)),
            "the endpoint",
            "the goal or the endpoint",
            "where the {side} endpoint of `{tactic}`'s path `{path}` occurs in the goal",
            "whether the normal form of the {side} endpoint of `{tactic}`'s path `{path}` mentions a variable",
            "write the argument that a recursive call leaves to `{kw}`: the match has chosen it, and this call's goal may come from that choice"
            "write this equation's argument: `{tactic}` took `{taken}`, at type `{its_type}`, where the equation's side computes to that argument and so fits any term",
            "{}, use {SIMP}: {}",
            &by.t
            ("con", Some(Part::Ref(_, d)), con) => {
            ("local", Some(of), _) => (by.said(of), Vec::new()),
            (form, Some(Part::Ref(_, d)), sort) => {
            )
            ));
            ),
            );
            );
            );
            );
            );
            );
            );
            );
            );
            .any(|it| back(row(field(fields, it))));
            .filter(|it| it.0)
            .filter(|it| it.len() <= 80)
            .into_iter()
            .iter()
            .iter()
            .map(|(shown, metas)| {
            .map(|it| by.said(it))
            .map(|it| format!("{A_BOX} (at {})", place(by, &whole, it))),
            .map(|it| it.1),
            .map_or(Vec::new(), |row| row.telescope.to_vec())
            .row_of_kernel(&of)
            .shown_together(&by.cx, by.t.st, None, [&a, &b], false, false)
            _ => ("a stuck cubical operation".into(), Vec::new()),
            _ => format!("{form} `{}`", shown(&by.said(of))),
            At(at)
            At(at)
            At(at).found(F::NoPartIsAnInstance {
            At(at).found(if code.ends_with("yet") {
            At(at).found_about(unknown, |its_type| F::EquationHasAnUnknownType {
            At::told_anew(held, |refusal| match part {
            by,
            by,
            by,
            by.t.el.metas.unsolved_in(by.t.el.terms(), t, &mut open);
            el.said(name).to_string()
            field(it, "of").unwrap_or(&Part::Absent),
            filled(by, "if `{entry}` is to rewrite, and not to fill an argument"),
            filled(by, AN_IFF)
            for it in list(fields, "places") {
            format!(
            format!(" [{}]", aside(by, row(Some(it))))
            if !places.is_empty() {
            if !refusal.words().contains(&advice) {
            if number(fields, "untested") > 0 {
            if refusal.words().contains(&advice) { refusal } else { refusal.advise_perhaps(advice) }
            if suc { super::sentences::added(by, refusal, "one-more", &[]) } else { refusal }
            it.with_sides(None, Some(shown))
            last
            let ([whole, side], rewrites) =
            let ([whole, side], rewrites) = (
            let (blamed, said, beside, bound, whose) =
            let (el, mut plus, mut suc) = (&*by.t.el, None, false);
            let (goal, printed) = (whole.part(), whole.part().print());
            let (held, rewrites) = (
            let (its_type, legend, it_is) = (
            let (kernel, x) = (field(it, "refusal")?, by.t.el.terms().name("x"));
            let (meta, el) = (*open.first()?, &*by.t.el);
            let (mut said, mut places) = (
            let (occurrences, gave_up) = (of(by, it, "occurrences")?, of(by, it, "gave_up")?);
            let (part, an_end_is_open) = (
            let (Part::Kernel(body, _), (_, no)) = (kernel, by.denied(kernel)?) else {
            let (Part::Term(ty, _) | Part::Written(ty, _)) = field(fields, "its_type")? else {
            let (shown, metas, _) = by.t.el.shown_with_its_term(&by.cx, by.t.st, &ty, false);
            let (shown, under, rewrites) = (
            let (side, rewrites) = (whole.part(), of(by, fields, "rewrites")?);
            let (stands_there, argument) = (of(by, it, "stands_there")?, of(by, it, "argument")?);
            let (t, mut open) = (by.placed(field(fields, "its_type")?)?.1, Vec::new());
            let (where_they_stand, left_unsearched) = (
            let (whole, tactic): (ShownTerm, _) =
            let [mut whole, mut endpoint] = two(by, it, ["whole", "endpoint"])?;
            let [sum, other] = ["sum", "other"].map(|it| Some(by.placed(field(fields, it)?)?.1));
            let advice = filled(by, "give `{entry}` a recursive call's arguments, to take it there: `{tactic}` took it at the call as the goal writes it");
            let advice = or_else + &filled(by, "list `{arrow}{entry}` once more: what `{tactic}` left of the goal computes to a term that holds the rewritten side again");
            let asker = Asker {
            let at = place(by, &whole, field(fields, "place")?);
            let beside = [(1, by.t.el.as_shown(by.t.st, body))];
            let body = by.placed(body)?.1;
            let by_a_tactic = refusal.message.matter().and_then(|it| it.by_a_tactic());
            let heads = |w: &str, p: &str| w.strip_prefix(p).is_some_and(|it| it.starts_with('.'));
            let how = match by.t.el.computes_under_a_line(&by.cx, DefId(*d)) {
            let it = At(at).found_with(legend, |whose| match it_is {
            let it = row(field(fields, "looks_like"));
            let it = row(field(fields, "motive"));
            let it = row(field(fields, "what"));
            let looks_like = Box::new(rw::LooksLikeAnInstance {
            let mut numbers = None;
            let n = number(fields, "rewrote");
            let name = filled(by, "{name}");
            let no = by_a_tactic.is_some_and(|it| matches!(it.class(), matter::Class::NothingFound | matter::Class::BoundMet));
            let only_lines = crate::elab::shows::only_lines(
            let or_else = short(by).map_or(String::new(), |taken| {
            let said = "`{tactic}` made no use of `{entry}`: it is no equation, and it has filled no argument and proved no side condition. It can be left out of the list";
            let said = format!("`{kw}` made no use of an entry: {}", filled(by, AN_IFF));
            let said = format!("{said}; `simp` takes it. It can be left out of the list");
            let said = KernelSaid {
            let shown = match variable {
            let shut = list(fields, "@shut").iter().find_map(|it| {
            let Some(Part::Ref(0, d)) = field(fields, "definition") else { return Ok(refusal) };
            let ts = el.terms();
            let ty = by.t.val(Shown(*ty));
            let unknown = crate::tactic::Unknown {
            let variable = bound.first().map(|name| by.t.el.named_bare(name, None));
            let what = Box::new(rw::NoOccurrence {
            let words = || printed.split(|c: char| c.is_whitespace() || "(){}⦃⦄,".contains(c));
            marks([KernelRef::Def(DefId(*d)), KernelRef::Sealed(DefId(*d))]),
            match field(fields, "passed_a_place") {
            match short(by).filter(|_| no) {
            name.to_string()
            None => refusal,
            number(it, "number"),
            refusal
            refusal.advise(format!("write out the blank that `{kw}` cannot look for here, because it is written under a `λ` or comes from outside the entry"))
            refusal.advise_perhaps(format!("if `{name}` is listed so that it computes, {how}; if both sides then compute alike, write `refl` in place of the call"))
            return by.said(it);
            return Some((
            return Some((NoteKind::TacticIdleEntry, filled(by, said)));
            return Some((NoteKind::TacticIdleEntry, said));
            said + " Nothing else about the declaration changes; to rewrite there too, write the motive yourself with `subst`."
            said.found(|refusal| F::MotiveIsIllTyped {
            ShownTerm::tell_apart(
            Some(shut) => besides(refusal, &shut),
            stated(&by.whole(*table, *id).unwrap_or_default()),
            stated(&by.whole(0, *d).unwrap_or_default()),
            t
            ts.for_each_reachable(other.as_slice(), |_, node| suc |= matches!(node, K::Con(c, args) if Some(c.data) == numbers && !args.is_empty()));
            ts.for_each_reachable(plus.as_slice(), |_, node| numbers = if let K::DataTy(sort, _) = node { Some(sort.data) } else { numbers });
            ts.for_each_reachable(sum.as_slice(), |_, node| {
            Vec::new(),
            }
            }
            }
            }
            }
            }
            }
            }
            } else {
            })
            })
            })
            })
            })
            }),
            });
            });
            });
            });
            });
            });
            },
            };
            };
            };
            };
            };
            };
            };
        "besides" => match field(fields, "refusal").and_then(|it| by.held(it)) {
        "left-unsearched" => Some((Outstanding::WhatASearchLeftUnsearched, aside(by, fields))),
        "one-more-if" => {
        "rw-a-blank-is-not-sought" => {
        "rw-a-walk-was-cut" => refusal.advise_perhaps(format!(
        "rw-after-a-choice" => {
        "rw-equation-has-an-unknown-type" => {
        "rw-equation-is-no-path"
        "rw-found-for-a-recursive-call" if refusal.message.matter().is_some_and(|it| it.by_a_tactic().is_some()) => refusal.advise_perhaps(format!(
        "rw-left-records-whole" => format!(
        "rw-left-some-occurrences" => filled(
        "rw-left-unsearched" => {
        "rw-list-it-once-more" if refusal.kind == crate::elab::shows::error::ElabErrorKind::TypeMismatch => {
        "rw-list-it-once-more" | "rw-took-it-as-written" | "rw-found-for-a-recursive-call" => refusal,
        "rw-made-no-use-of" => {
        "rw-motive-is-ill-typed" => {
        "rw-no-occurrence-of-the-endpoint" => {
        "rw-no-part-is-an-instance" => {
        "rw-part-cannot-be-checked-yet" | "rw-part-is-not-of-the-arguments-type" => {
        "rw-path-is-not-determined" | "rw-what-it-rewrites-is-not-determined" => {
        "rw-reading" => (
        "rw-takes-no-iff" => refusal.advise(format!(
        "rw-takes-no-iff" => {
        "rw-took-a-side-that-computes-away" => filled(
        "rw-took-it-as-written" if refusal.undetermined().is_none() => {
        "rw-took-the-first-instance" => filled(
        "rw-unfolded-a-call" => format!(
        "rw-went-into-cases" => format!(
        "shut-and-idle" => {
        "tactic-kept-the-calls" => format!(
        "tactic-rewrites-into-a-pretype" => {
        "to-compute-with" => {
        "where-occurrences-stand" => Some((Outstanding::WhereOccurrencesStand, stand(by, fields))),
        "{@inside}"
        "{start}; {all} occurrence{}: {stand}{left}{looked}; {} steps{aside}",
        "{untested} position(s) whose type the search could not derive were searched inside but not tested themselves"
        "{why}{}. If one term in {wherein} is what grows large when unfolded, do the `{{tactic}}` in a function that takes that term as a parameter (a `where`-function will do), so that `{{tactic}}` meets only a variable there; or write the motive yourself with `subst`, which searches nothing",
        "{} position(s) of a shape this version does not search inside were left as they stand: {told}",
        &[]
        &[]
        (place, through) => format!("({k}) {place}, after unfolding {through}"),
        (place, through) if through.is_empty() => format!("({k}) {place}"),
        )
        )),
        )),
        )),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        *n
        .assumed
        .clone()
        .cx
        .filter(|it| !matches!(ts.get(last(it.0)), K::CofSym(_)));
        .filter(|it| **it != Part::Absent)
        .into_iter()
        .map_or(String::new(), |it| {
        .plain()
        0
        [(!places.is_empty(), left), (untested > 0, untyped)]
        _ => (
        _ => (by.said(part), Vec::new()),
        _ => None,
        _ => return Err(refusal),
        _ => return None,
        _ => return None,
        advice.iter().for_each(|part| parts.push(part));
        all
        by.said(field(it, "whole").unwrap_or(&Part::Absent)),
        by.said(field(it, "whole").unwrap_or(&Part::Absent)),
        by.t.el
        by.tactic.clone(),
        by.tactic.clone(),
        el.seen
        field(fields, "taken")
        format!("; looked inside {looked}")
        format!("; {left} not rewritten")
        if let K::CofAnd(_, last) = ts.get(t) {
        if name.contains('.') {
        INTO_A_RECORD => {
        it
        let (of, n) = (
        let mut parts = crate::message::Parts::default();
        let Part::Form(form, it) = it else {
        list(it, "places"),
        list(it, "places"),
        looked
        match &**form {
        names => format!(
        none if none.is_empty() => none,
        number(fields, "all"),
        number(fields, "left"),
        number(fields, "steps")
        number(it, "all"),
        number(it, "untested"),
        Part::Form(form, it) => match (&**form, field(it, "of"), number(it, "at") as u32) {
        Part::Ref(0, d) => (
        Part::Ref(table, id) => (
        place(by, &whole, it),
        places
        places.len()
        refusal.message.advise(parts);
        return None;
        return refusal;
        s(all),
        ShownTerm::of(
        Some(Part::Term(a, _) | Part::Written(a, _)),
        Some(Part::Term(b, _) | Part::Written(b, _)),
        stand(by, row(field(fields, "stand"))),
        String::new()
        super::sentences::filled(by, "`{tactic}`: motive `{motive}`", fields),
        ticked(by, list(fields, "looked")),
        ticked(by, list(row(Some(it)), "through")),
        | "rw-equation-lies-over-a-line-that-varies" => {
        | "rw-equation-shows-not-both-ends"
        |by: &mut Maker<'_, '_, '_, '_, '_>, text| super::sentences::filled(by, text, fields),
        |by: &mut Maker<'_, '_, '_, '_, '_>, text| super::sentences::filled(by, text, fields),
        || ["looks_like", "what", "motive"]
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
        } else {
        } else {
        });
        },
        },
        };
    )
    )
    )
    )
    ) {
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .join(", ");
    .join("; ")
    [vec![whole.to_string()], steps].concat().join(" › ")
    [what, &about].map(|it| super::sentences::filled(by, it, &fields))
    ] = names.map(|it| field(fields, it))
    all.map(one).collect()
    at: Span,
    by.said(&Part::List(all.to_vec()))
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    by: &mut Maker<'_, '_, '_, '_, '_>,
    code: &str,
    code: &str,
    code: &str,
    code: &str,
    code: &str,
    else {
    fields: &Fields,
    fields: &Fields,
    fields: &Fields,
    fields: &Fields,
    fields: &Fields,
    fields: &Fields,
    fields: &Fields,
    format!(
    if let Some(advice) = shut.message.advice() {
    if let Some(Part::List(all)) = field(fields, name) {
    if let Some(Part::Number(_, n)) = field(fields, name) {
    if let Some(Part::Row(it) | Part::Form(_, it)) = part {
    if n == 1 { "" } else { "s" }
    if refusal.message.finding().contains(&said) {
    items.extend((more > 0).then(|| format!("… and {more} more")));
    items.join("; ")
    let (all, left, looked) = (
    let (code, fields) = matter::form_of(part?)?;
    let (kw, filled) = (
    let (kw, filled) = (
    let (stand, start) = (
    let (ts, here) = (by.t.el.terms(), by.cx.k.lvl().0);
    let (what, why, wherein) = match code {
    let (whole, places, all) = (
    let (whole, places, untested) = (
    let [
    let [a, b] = [a, b].map(|it| by.t.val(Shown(*it)));
    let about = format!(
    let all = by
    let aside = field(fields, "aside")
    let back = back(fields)
    let back = |it: &Fields| matches!(field(it, "tactic"), Some(Part::Word(it)) if it == "rw⁻¹");
    let el = &*by.t.el;
    let fields = [fields, &[("@inside".into(), Part::Word(inside))]].concat();
    let inside = match ticked(by, list(fields, "inside")) {
    let last = |t| {
    let left = format!(
    let left = if left == 0 {
    let looked = if looked.is_empty() {
    let marks = |of: [KernelRef; 2]| {
    let more = all - items.len() as u64;
    let mut items = Vec::from_iter(places.iter().take(6).zip(1..).map(one));
    let one = |(it, k): (&Part, u32)| match (
    let one = |(t, depth): (_, u32)| {
    let said = match code {
    let said = shut.message.finding();
    let short = |by: &mut Maker<'_, '_, '_, '_, '_>| {
    let stated = |name: &str| {
    let step = |it: &Part| {
    let steps = Vec::from_iter(list(row(Some(it)), "way").iter().map(step));
    let tactic = NamedItem::as_code_spells_it(if back { "rw⁻¹" } else { "rw" });
    let told = Vec::from_iter(
    let untyped = format!(
    let whole = field(fields, "whole").map_or(String::new(), |it| by.said(it));
    match code {
    match part {
    matter::field(fields, name, by)
    mut refusal: ElabError,
    name: &'static str,
    names: [&str; 2],
    not_yet(by, code, fields).map(|(what, said)| NotYet::of_our_tactics(what, said.into()))
    Ok(match code {
    part: &Part,
    refusal
    refusal.message.append(format!(". Besides, {said}"));
    refusal.related.extend(shut.related.iter().cloned());
    Some(
    Some((NoteKind::Tactic, said))
    Some(match code {
    use rw::Finding as F;
    Vec::from_iter(
    }
    }
    }
    }
    }
    }
    }
    } else {
    } else {
    } else {
    } else {
    } else {
    })
    })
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
    };
    };
    };
) -> (String, Vec<Option<crate::ast::ImplicitBinder>>) {
) -> [String; 2] {
) -> Option<(NoteKind, String)> {
) -> Option<(Outstanding, String)> {
) -> Option<[ShownTerm; 2]> {
) -> Option<ElabError> {
) -> Option<T> {
) -> Result<ElabError, ElabError> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The words of `rw` that its pages' fields do not give by themselves.
/// A head's name, and the marks of its arguments.
/// The note that stands first.
/// The refusal with what the code adds; `Err`: the code is none of these.
/// The refusal, which says besides that a definition of the list cannot be opened.
/// The refusals that are not made of their fields alone.
const A_BOX: &str = "the components of a box (formal composite introduction)";
const AN_IFF: &str = "`{entry}` states an `↔`, and `{tactic}` rewrites by paths alone";
const SIMP: &str = "`simp` with the same list (`simp (← e)` for `rw⁻¹ e`)";
fn aside(by: &mut Maker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
fn faces(by: &mut Maker<'_, '_, '_, '_, '_>) -> Vec<ShownTerm> {
fn head(
fn list<'f>(fields: &'f Fields, name: &str) -> &'f [Part] {
fn number(fields: &Fields, name: &str) -> u64 {
fn of<T: Datum>(
fn ours(by: &mut Maker<'_, '_, '_, '_, '_>, part: Option<&Part>) -> Option<NotYet> {
fn place(by: &mut Maker<'_, '_, '_, '_, '_>, whole: &str, it: &Part) -> String {
fn row(part: Option<&Part>) -> &Fields {
fn s(n: u64) -> &'static str {
fn stand(by: &mut Maker<'_, '_, '_, '_, '_>, it: &Fields) -> String {
fn ticked(by: &mut Maker<'_, '_, '_, '_, '_>, all: &[Part]) -> String {
fn two(
pub(super) const INTO_A_RECORD: &str = "rw-went-into-a-record";
pub(super) fn account(by: &mut Maker<'_, '_, '_, '_, '_>, fields: &Fields) -> String {
pub(super) fn added(
pub(super) fn besides(mut refusal: ElabError, shut: &ElabError) -> ElabError {
pub(super) fn doing(
pub(super) fn not_yet(
pub(super) fn note(
pub(super) fn refusal(
use antt_terms::syntax::{ConRef, DataId, DefId, Tm as K};
use antt_tree::finding::Shown;
use crate::elab::shows::forms::{self, rw};
use crate::elab::shows::{Asker, ElabError, KernelRef};
use crate::matter::{self, Datum, NamedItem, NotYet, Outstanding, Part, ShownTerm};
use crate::names::shown;
use crate::report::NoteKind;
use crate::span::Span;
use crate::tactic::{At, KernelSaid};
use super::{Fields, Maker, field};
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
