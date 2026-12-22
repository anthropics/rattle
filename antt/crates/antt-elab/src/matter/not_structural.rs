







                                        .name(&call.caller)
                                        .number(u64::from(pair.from))
                                        .words(" of `")
                                        .words("`");
                                        to.number(u64::from(pair.from));
                                    ", or pass the part of the pattern at an argument on which `",
                                    .list(&pairs, " or ", |to, pair| {
                                    .name(&alone.caller)
                                    .name(&call.caller)
                                    .name(&call.caller)
                                    .number(u64::from(pair.from))
                                    .quoted(&other.written)
                                    .words(" of `")
                                    .words(" of `")
                                    .words(" the call `")
                                    .words("` can recurse");
                                    .words("` neither gets smaller nor passes its clause's pattern again"),
                                    .words("`"),
                                    .words("`");
                                    .words("at argument ")
                                    at_the_callees(to, call, pair.to);
                                    matches_words::cannot_recurse_on(to, function, argument, bar);
                                    to.words(", a proper part of the pattern at argument ")
                                    to.words("the recursion cannot go there");
                                    })
                                && matches!(place.holds, SkeletonHolds::Con { .. })
                                )
                                .clause(&**generalizes_from)
                                .clause(&**generalizes_from)
                                .clause(closed_by);
                                .name(function)
                                .quoted(&call.written)
                                .words(" as a module's parameter, or take the function out of the block");
                                .words(" unchanged at the call `")
                                .words("` matches");
                                .words("`: a recursion cannot change a parameter of the type that it goes by");
                                .words("declare ")
                                .words("pass ")
                                false => to.words("there"),
                                None => to.words(" antt found no recursion that serves every call"),
                                None => {
                                Some((function, argument, bar)) => {
                                Some(other) => to
                                Some(shown_as)
                                to.words(
                                to.words(" gets smaller at argument ")
                                to.words(" gets smaller at no argument on which `")
                                to.words(" passes, ").list(&pairs, ", or ", |to, pair| {
                                to.words("`").name(x).words("`");
                                true => to
                                }
                                }
                                });
                            "write out argument "
                            "write out arguments "
                            && c.place.path.is_empty()
                            && matches!(c.does, Descent::Repeats)
                            *k != decided.place.argument
                            ..
                            .clause(&**entry)
                            .clause(&**generalizes_from);
                            .clause(&**generalizes_from);
                            .clause(&of.label)
                            .clause(first)
                            .list(&unbound, ", ", |to, x| {
                            .number(u64::from(one))
                            .words(" as well"),
                            .words(" at argument ")
                            .words(" before ")
                            .words(" on the left, and ");
                            .words(" on the left, as in `")
                            .words("`, and ");
                            .words("declare ")
                            .words("declare what the parameter depends on before ")
                            _ => None,
                            _ => None,
                            at(to, c);
                            at_the_callees(to, alone, pair.to);
                            Clause::NotInScope { variables } => Some(variables),
                            if matches!(bar, Bar::NoConstructor) {
                            if pairs.is_empty() {
                            let pairs: Vec<&Across> = call.descends.iter().filter(free).collect();
                            match &c.barred_by {
                            match alone.of_a_sibling {
                            match the_barred_side(alone, pair) {
                            matches_words::so_that_it_can_recurse_on(to, function, argument, bar);
                            matches_words::the_index_as_a_variable(to);
                            None => to.term(actual),
                            of.label.at(&c.place).map(|place| &place.holds),
                            Some(binder) => to.braced_given_as(binder, actual),
                            Some(SkeletonHolds::Decided { .. })
                            to.advice()
                            to.advice()
                            to.advice();
                            to.number(u64::from(*k));
                            to.quoted(&call.call.written);
                            to.words(" after ").clause(&**recursed_on);
                            to.words(" at the argument that the equations make it one with as well")
                            to.words(" is a proper part of the pattern ");
                            to.words(" is passed over, since another argument is split first and its type ")
                            to.words(" is passed over, since its type does not compute to a data type there");
                            to.words(", but ");
                            to.words("`").name(callee).words(" ").braced_given(binder).words("`");
                            to.words("`").quoted(&call.call.written).words("`");
                            to.words("at ");
                            to.words("pass a proper part of a pattern at an argument on which the function that is called matches");
                            to.words("What it passes ");
                            Unnamed::Variable { shown_as } | Unnamed::Dimension { shown_as } => {
                            written: WrittenAs::Named { name },
                            }
                            }
                            }
                            }
                            } else if call.of_a_sibling {
                            } else {
                            })
                            };
                            };
                        " (antt reads the text of the call against the patterns, and no value)",
                        " as a module's parameter, and with it every other argument that is a dimension or stands at a pretype: `mod _ (…) where` around the `mutual` block",
                        " unwritten, which counts as passing it on unchanged, and changes it: it passes ",
                        ", which no recursion generalizes, since its type is a pretype: it passes ",
                        "; if that is refused too, declare the argument that gets smaller first",
                        && matches!(
                        (of.label.places.iter()).any(|place| matches!(&place.holds, SkeletonHolds::Variable { name: Some(y) } if y.spelled() == x.spelled()))
                        )
                        .advice()
                        .advice()
                        .advice()
                        .advice()
                        .advice()
                        .advice()
                        .advice()
                        .advice();
                        .clause(&**compared)
                        .clause(&**compared)
                        .clause(&**entry)
                        .clause(&compared.reason)
                        .clause(&compared.reason)
                        .collect()
                        .collect();
                        .filter(|(place, k)| {
                        .filter_map(|clause| match clause {
                        .filter_map(|one| match one {
                        .flatten()
                        .list(&alone.descends, ". ", |to, pair| {
                        .list(&left_out, ", or ", |to, binder| {
                        .list(&smaller, "; ", |to, c| {
                        .list(calls, "; ", |to, call| {
                        .list(calls, "`, `", |to, call| {
                        .list(repeats_at, ", ", |to, k| {
                        .map(|(_, k)| k)
                        .name(callee)
                        .name(callee)
                        .name(callee)
                        .name(callee)
                        .name(path)
                        .number(u64::from(place.index))
                        .number(u64::from(stands.argument))
                        .quoted(&alone.call.written)
                        .quoted(&call.written)
                        .quoted(&call.written)
                        .quoted(&call.written)
                        .quoted(&call.written)
                        .quoted(&call.written)
                        .quoted(&call.written)
                        .quoted(&call.written)
                        .quoted(&call.written)
                        .quoted(&other.written)
                        .term(&leaf.ty)
                        .term(&leaf.value)
                        .term(subtype)
                        .words(" at the call `")
                        .words(" itself: no order of the arguments lets a call change it");
                        .words(" of that field's type is neither a variable nor free of the function's arguments")
                        .words(" …)`");
                        .words(", on which antt cannot recurse, since index ")
                        .words(", since the call changes something that the recursion keeps as in the clause's pattern")
                        .words("` (a `where` function cannot call it)");
                        .words("` as a module's parameter, with whatever its type names, if every call passes it on as it is; else give it the type `")
                        .words("` changes");
                        .words("` does not fit the induction hypothesis: its index ");
                        .words("` does not fit the induction hypothesis: what it passes at ");
                        .words("` is not structural: it gets smaller only where the recursion cannot go. ")
                        .words("` is not structural: the name stands here with no argument, so nothing gets smaller")
                        .words("` names a hypothesis that cannot be had: its field's type is no instance of the type that is matched on: index ");
                        .words("` pass ")
                        .words("` so that at ");
                        .words("` with its arguments, in parentheses if the call is itself an argument: `(")
                        .words("`");
                        .words("`");
                        .words("`");
                        .words("`, at an argument on which it matches, a variable that a pattern of the clause binds at a recursive field");
                        .words("`, or a part of one, write the call's value in its place (define it above if it is long): an end is no part of the pattern. Else ")
                        .words("`, or the patterns of its clause, so that all of them get smaller along one argument of each function");
                        .words("`: a recursion binds the variables in its argument's indices again, and one at a pretype cannot be bound again")
                        .words("change one of the calls `")
                        .words("declare `")
                        .words("declare the argument that gets smaller before those that the call `")
                        .words("move the inner recursion into a function of its own, or write out each blank in ");
                        .words("write ");
                        .words("write `")
                        .words(if repeats_at.len() == 1 {
                        .words(PASS_A_PART);
                        .words(PASS_A_PART);
                        [one] => to
                        _ => {
                        c.place.argument as usize == k + 1
                        match binder {
                        matches!(place.holds, SkeletonHolds::Con { .. }) && again(*k)
                        None => {
                        PassedWhy::NoBelow { closed_by } => {
                        PassedWhy::NoHeadForm => {
                        PatStep::Con {
                        ReachStart::Block => {
                        ReachStart::Call { call, .. } => {
                        ReachStart::Index { .. } => {
                        Sides::Demanded { actual, .. },
                        Some((function, argument, bar)) => {
                        to.advice()
                        to.advice()
                        to.words(" of `").name(callee).words("`");
                        to.words(", argument ").number(u64::from(one));
                        to.words(", as `").braced_given_as(name, actual).words("`");
                        to.words(", as `");
                        to.words("`");
                        to.words("bind ")
                        to.words("name ")
                        to.words("write the match by clauses, and ");
                        |pair: &&Across| pair.from_barred.is_none() && pair.to_barred.is_none();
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
                        })
                        })
                        })
                        });
                        });
                        },
                        };
                    " among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)",
                    &**starts_there_for,
                    &entry.kind,
                    (&call.callee, left_out.is_empty(), bound_by_a_local_elim)
                    (of.label.columns_places().into_iter().zip(1..))
                    (recursed_on.stands.as_ref().filter(unnamed), a_variable_at)
                    (smaller.iter()).find_map(|c| Some((c, c.barred_by.as_ref()?)))
                    )
                    )
                    ) = (last, &compared.sides)
                    );
                    );
                    );
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .advice_that_may_not_bear()
                    .clause(&**compared)
                    .clause(&**compared)
                    .clause(&**compared)
                    .clause(&**compared);
                    .clause(&**entry)
                    .clause(&**field)
                    .clause(&**generalizes_from)
                    .clause(&**generalizes_from)
                    .clause(&**recursed_on)
                    .clause(&**recursed_on)
                    .clause(&**recursed_on)
                    .clause(&**recursed_on)
                    .clause(&**recursed_on);
                    .clause(&**recursed_on);
                    .clause(&compared.reason)
                    .clause(&compared.reason)
                    .clause(&compared.reason);
                    .clause(closed_by)
                    .collect();
                    .collect();
                    .filter(|(k, place)| {
                    .filter(|c| matches!(c.does, Descent::Descends))
                    .filter_map(|(_, place)| place.implicit.as_ref())
                    .name(data_type)
                    .name(function)
                    .name(function)
                    .name(named)
                    .name(wanted)
                    .name(wanted)
                    .number(u64::from(*depth))
                    .number(u64::from(*parameter))
                    .number(u64::from(place.index))
                    .number(u64::from(place.index))
                    .quoted(&call.written)
                    .quoted(&call.written)
                    .quoted(&call.written)
                    .term(&leaf.value)
                    .term(&leaf.value);
                    .term(&value.value)
                    .words(" after ")
                    .words(" constructors deep, which `")
                    .words(" gives ")
                    .words(" must generalize every argument from ")
                    .words(" must generalize every argument from ")
                    .words(" of its type depends on ");
                    .words(" of its type holds `")
                    .words(" of the type of ")
                    .words(" on");
                    .words(" on");
                    .words(")` as a further argument after ")
                    .words(", a field of another type of the `mutual` block that is matched on here. Nothing is computed at that type here: no motive is written for it, so its motive is the constant `Unit`, and there is no hypothesis to use")
                    .words(", and take the equation `Id _ v (")
                    .words(": index ")
                    .words("` at ");
                    .words("` descends ")
                    .words("` does not support, because the type ")
                    .words("` gives level arguments other than `")
                    .words("` leaves ");
                    .words("` names the induction hypothesis of ")
                    .words("`")
                    .words("`'s own level parameters; an induction hypothesis is not level-polymorphic, so a structural call is at the declaration's own levels");
                    .words("`, or declare it after the argument that gets smaller");
                    .words("`, where the pattern has the constructor `")
                    .words("declare ")
                    .words("pass ");
                    .words("pass a value that begins with `")
                    .words("put a new variable `v` at index ")
                    .words("recurse one constructor at a time, through a helper function");
                    .words("write ");
                    .words("write ");
                    .words("write the recursion into the other type as another function of a `mutual` block, or give a motive for each type of the block and a case for each constructor of each: `elim e as P Q [ … ]`");
                    // (all at once: with the one alone moved, the next such argument draws the same refusal)
                    // (Not `(r → h)`: that is the `elim`'s own recursion. It is admitted, and computes another function.)
                    // (The arguments are another function's: each is held to every pattern of the clause, 11.9.1.)
                    // (which of the two helps hangs on what the call is for, which antt does not know)
                    // What is to be written names variables that the clause does not bind: the label shows where each can be bound, be it at a constructor's implicit field.
                    at(to, c);
                    at(to, c);
                    columns.iter().any(|c| {
                    entry.name == generalizes_from.name,
                    if !(entry.stands.as_ref()).is_none_or(|stands| stands.named_in_the_text) {
                    if *bound_by_a_local_elim {
                    if let (
                    if let (true, Sides::Demanded { actual, .. }) = (to_bind, &compared.sides) {
                    if let [one] = elsewhere(decided)[..] {
                    if let Some(callee) = &call.call.callee {
                    if to_bind {
                    let binder = of.label.argument(*column).and_then(|p| p.implicit.as_ref());
                    let free =
                    let mut sides = alone.descends.iter();
                    let shown = |x: &&NamedItem| {
                    let to_bind = !unbound.is_empty() && unbound.iter().all(shown);
                    let unbound: Vec<&NamedItem> = (compared.reason.0.iter())
                    match elsewhere(decided)[..] {
                    match sides.find_map(|pair| the_barred_side(alone, pair)) {
                    match why {
                    matches!(c.does, Descent::Descends)
                    matches_words::argument(to, of, call, *column);
                    matches_words::argument(to, of, call, *column);
                    matches_words::argument(to, of, call, *column);
                    matches_words::argument(to, of, call, *column);
                    matches_words::argument(to, of, call, *column);
                    matches_words::argument(to, of, call, *column);
                    matches_words::argument(to, of, call, *column);
                    matches_words::the_place(to, *column, within);
                    matches_words::the_place(to, *column, within);
                    matches_words::the_place(to, c.place.argument, &c.place.path)
                    matches_words::the_place(to, decided.place.argument, &decided.place.path);
                    matches_words::the_place(to, decided.place.argument, &decided.place.path);
                    matches_words::the_place(to, place.argument, &place.path);
                    None => {
                    return need_not_be_in_the_block(to, &it.call, &it.caller, cut);
                    return need_not_be_in_the_block(to, call, caller, cut);
                    return;
                    return;
                    return;
                    return;
                    return;
                    return;
                    return;
                    return;
                    return;
                    return;
                    return;
                    return;
                    Some(_) => match &**starts_there_for {
                    Some(first) if first.name != generalizes_from.name => {
                    to.advice()
                    to.advice().words("declare ").clause(&**entry).words(
                    to.advice().words("write the field's pattern alone, or match at a type whose index is a variable, or write the motive: `elim e as (λ k x. …) [ … ]`");
                    to.advice();
                    to.words(
                    to.words(
                    to.words(
                    to.words(
                    to.words(" (antt reads the text of the call against the patterns; a blank argument counts as what unification forces, any other blank as the pattern again)");
                    to.words(" after the first argument that the calls change");
                    to.words(" at the call `").quoted(&call.written).words("`");
                    to.words(" has the type ")
                    to.words(" is a proper part of the pattern there; but the index equations decide what stands there, so that pattern is a match on another argument");
                    to.words(" it passes a proper part of its clause's pattern, or that pattern again; if it gets smaller only at a field inside the pattern, recurse in a function that takes the field as an argument of its own");
                    to.words(" on as the clause has it");
                    to.words(" out at the call `")
                    to.words(" out at the call");
                    to.words(" out at the call, as the clause has it (a `_` on the left needs a name first)");
                    to.words(" that does the inner match and stands in a `mutual` block with `")
                    to.words(", a proper part of its clause's pattern, or that pattern again");
                    to.words(", and after each argument whose type is a pretype (a cofibration, a cubical subtype); if such a type names it, pass it on as the clause has it instead");
                    to.words(", at which the clause writes no such pattern");
                    to.words(", or before ").clause(&**generalizes_from);
                    to.words(", or declare it after the first argument that the calls change");
                    to.words(", which no recursion generalizes, since its type is a pretype")
                    to.words(". It passes a variable that a case of an `elim` binds, and only the clause's own patterns count");
                    to.words(": it passes ")
                    to.words("; ").clause(candidate);
                    to.words("; the call leaves that argument unwritten");
                    to.words("` belongs to a recursion inside another one, and changes what the outer one holds fixed in ");
                    to.words("` gets smaller, but at no place where the recursion can go: ")
                    to.words("` is not structural. What it passes at ");
                    to.words("` is not structural: at no argument is what it passes a proper part of that argument's own pattern");
                    to.words("` is not structural: nothing that it passes is a proper part of a pattern of the clause in which it stands");
                    to.words("` is not structural: the function's clause writes no pattern, so no argument of the call is a part of one");
                    to.words("` leaves ");
                    to.words("` leaves out ");
                    to.words("`")
                    to.words("`, a variable at the pretype `")
                    to.words("at argument ").number(u64::from(argument));
                    to.words("change the call `")
                    to.words("declare ");
                    to.words("each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: ")
                    to.words("if the call passes an end of `")
                    to.words("in the call `")
                    to.words("make every recursive call pass, at ");
                    to.words("pass `")
                    to.words("the call `")
                    to.words("the call `")
                    to.words("the call `")
                    to.words("the call `")
                    to.words("this call is not structural: it gets smaller only at a field inside the pattern of argument ")
                    to.words("write ");
                    to.words("write a clause for each case of the `elim`, with the case's pattern in place of the variable that the `elim` matches on: `f (suc n) = elim n [ … | suc m ↦ f m ]` becomes `f (suc (suc m)) = f m`");
                    to.words("write the function by clauses that match on the argument that gets smaller; or, if its body is an `elim [ … ]`, name the hypothesis in the case, `(r → h)`, and write `h` for the call");
                    to.words("write the implicit argument that gets smaller at the call, set to a part of its pattern: ")
                    to.words("write the pattern that stands at ");
                    to.words(PASS_A_PART);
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
                    })
                    })
                    },
                    };
                    };
                ) {
                );
                ..
                ..
                ..
                ..
                ..
                // "at argument 1 of `g`", of the function that is called
                // (`double = elim [ zero ↦ zero | suc n ↦ suc (suc (double n)) ]`: the clause has no pattern at all, so none can get smaller. The data does not say whether an `elim` stands in the body:
                // (a block generalizes all that it does not share, wherever it is declared)
                // (a dimension stays where such an argument follows it: the matches specification, 15.3)
                // (a field that no clause names, as inside what a `pattern abbrev` stands for: its type is the constructor's, and no text can change it)
                // (all at once: with the one alone moved, the next such argument that the recursion generalizes draws the same refusal)
                // (in an `elim` expression the call is the name `(r → h)` itself, which is served whether the body uses it or not: 12.4)
                // (what the parameter hangs on can be declared earlier, unless it is the very entry at which the reach starts)
                // 21.2.68). With it: the other arguments that the match has taken apart.
                // `f = λ n. f n` has no pattern either. So nothing is said of one but under an "if".)
                // `mk : (v : Vec n) → S n v`. The field is one with argument 2, so the pattern on it is a match on that argument, where the clause writes a variable (the matches specification,
                // A place at which the call's text IS a proper part of the pattern, and where the index equations have decided what stands: `g n w (mk (cons x xs)) = g _ xs (mk xs)` at `S n w`,
                // pattern again" (11.2; the matches specification, 21.2.6). What to write is then the argument itself.
                // The implicit arguments at which the clause has a constructor's pattern and the call has that pattern again: left out at the call, such an argument is a blank, which "counts as the
                a_variable_at,
                argument,
                argument: column,
                at_a_pretype,
                blank,
                bound_by_a_local_elim,
                by_an_outer_recursion,
                call,
                call,
                call,
                call,
                call,
                call,
                closed_by,
                compared,
                compared,
                data_type,
                depth,
                entry,
                for Passed { candidate, why } in passed {
                generalizes_from,
                generalizes_from,
                has_no_argument,
                holds: leaf,
                if !repeats_at.is_empty() {
                if *at_a_pretype && (*blank || *left_out) {
                if *at_a_pretype {
                if *blank {
                if *blank {
                if *by_an_outer_recursion {
                if a_name {
                if compared.ty.is_none() {
                if entry.name != generalizes_from.name {
                if let (ClosedBy::Mutual, Some(callee)) = (closed_by, &call.callee) {
                if let (ReachStart::Call { call, .. }, EntryKind::Variable, true) = (
                if let (Some(cut), Some(caller)) = (parted, &of.label.head) {
                if let (Some(stands), None) =
                if let (true, Some(callee)) = (*has_no_argument, &call.callee) {
                if let [alone] = &calls[..] {
                if let Some((it, cut)) = calls.iter().find_map(|it| Some((it, it.parted.as_ref()?)))
                if let Some(decided) = decided {
                if let Some(decided) = decided {
                if let Some(last) = within.last() {
                if let Some(place) = type_at {
                if let Some(subtype) = a_variable_at {
                if matches!(**starts_there_for, ReachStart::Block) {
                if matches_words::write_the_variable_itself(to, starts_there_for, generalizes_from)
                if matches_words::write_the_variable_itself(to, starts_there_for, generalizes_from)
                if no_pattern || !smaller.is_empty() {
                index,
                left_out,
                let a_name = matches!(of.written_as, Form::LocalElim);
                let again = |k: usize| {
                let at = |to: &mut Wording, c: &Column| {
                let at_the_callees = |to: &mut Wording, call: &Pulls, argument: u32| {
                let decided = columns.iter().find(|c| {
                let elsewhere = |decided: &Column| -> Vec<u32> {
                let left_out: Vec<&NamedItem> = (of.label.columns_places().into_iter().enumerate())
                let no_pattern = of.label.arguments == 0 && matches!(of.written_as, Form::Clauses);
                let smaller: Vec<&Column> = (columns.iter())
                let unnamed = |stands: &&Stands| !stands.whole && !stands.named_in_the_text;
                match not_before.first() {
                matches::hangs_on(to, not_before);
                matches_words::argument(to, of, call, *argument);
                matches_words::argument(to, of, call, *argument);
                matches_words::argument(to, of, call, *column);
                matches_words::argument(to, of, call, place.argument);
                matches_words::argument(to, of, call, place.argument);
                matches_words::why_the_reach_starts_there(to, of, starts_there_for);
                matches_words::why_the_reach_starts_there(to, of, starts_there_for);
                not_before,
                of,
                of,
                of,
                of,
                of,
                of,
                of,
                of_a_sibling,
                parameter,
                parted,
                passed,
                path_constructor,
                place,
                place,
                places: columns,
                recursed_on,
                recursed_on,
                recursed_on,
                repeats_at,
                starts_there_for,
                starts_there_for,
                to.advice()
                to.advice();
                to.clause(&compared.reason).advice();
                to.number(u64::from(*index))
                to.words(" for the tactic to find, but the induction hypothesis holds only at the value that this clause has there")
                to.words(" is `")
                to.words(" out at the call `")
                to.words(", and ").clause(&**entry).words(
                to.words(", and parameter ")
                to.words(", or declare the argument on which the function recurses before it");
                to.words(", which stands before all that the recursion generalizes: it passes ")
                to.words("; and so every other argument among them that is a dimension or stands at a pretype");
                to.words("` changes ");
                to.words("`")
                to.words("`, which is neither a variable nor free of the function's arguments")
                to.words("antt cannot recurse on ")
                to.words("in the call `").quoted(&call.written).words("`, ");
                to.words("the call `")
                to.words("the call `")
                to.words("the call `").quoted(&call.written);
                to.words("the call `").quoted(&call.written);
                to.words("the recursion on ")
                to.words("the recursion on ")
                to.words("this call of `")
                type_at,
                value,
                wanted,
                within,
                {
                {
                {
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
                } else if !smaller.is_empty() {
                } else if *bound_by_a_local_elim {
                } else if *bound_by_a_local_elim {
                } else if *of_a_sibling {
                } else if *of_a_sibling {
                } else if a_name {
                } else if let (Some(callee), false, false) =
                } else if let (true, Some(callee)) = (*of_a_sibling, &call.callee) {
                } else if let Some((c, other)) =
                } else if let Some(c) = smaller.first() {
                } else if let Some(path) = path_constructor {
                } else if no_pattern {
                } else if no_pattern {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                });
                };
                };
                };
                };
            Finding::MatchCallChangesAnArgumentThatTheRecursionKeeps {
            Finding::MatchCallLacksTheConstructorOfThePattern {
            Finding::MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps {
            Finding::MatchCallTooDeepForItsType {
            Finding::MatchEquationOfACallFails {
            Finding::MatchHypothesisWhereNoMotiveIsWritten { named, field, .. } => {
            Finding::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable {
            Finding::MatchNoChoiceOfArgumentsServesTheCalls { calls, .. } => {
            Finding::MatchNotStructural {
            Finding::MatchNotStructural { of, .. }
            Finding::MatchParameterDependsOnWhatTheRecursionGeneralizes {
            Finding::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
            Finding::RecursiveCallAtOtherLevels { .. } => None,
            Finding::RecursiveCallAtOtherLevels { function } => {
            | Finding::MatchCallChangesAnArgumentThatTheRecursionKeeps { of, .. }
            | Finding::MatchCallLacksTheConstructorOfThePattern { of, .. }
            | Finding::MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps { of, .. }
            | Finding::MatchCallTooDeepForItsType { of, .. }
            | Finding::MatchEquationOfACallFails { of, .. } => Some(of),
            | Finding::MatchHypothesisWhereNoMotiveIsWritten { of, .. }
            | Finding::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable { of, .. }
            | Finding::MatchNoChoiceOfArgumentsServesTheCalls { of, .. }
            | Finding::MatchParameterDependsOnWhatTheRecursionGeneralizes { of, .. }
            | Finding::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype { of, .. }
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
        (None, Some(bar), Some(callee)) => Some((callee, pair.to, bar)),
        (Some(bar), ..) => Some((&call.caller, pair.from, bar)),
        .advice();
        .name(callee)
        .name(caller)
        .quoted(&call.written)
        .words("` counts as recursive, and it does not get smaller as the block's recursion needs")
        .words("` never calls `")
        .words("`, directly or through another function, so the two need not share a `mutual` block. Inside one the call `")
        /// a path constructor in the patterns of the clause in which the call stands
        /// for each argument, and each field on the way, what the call does there; of a call in another clause than the case of `of`, for each argument on which that clause matches
        /// from 1
        /// from 1
        /// how many constructors deep in the pattern the call's argument lies
        /// if the function that is called never calls the caller: the cut that puts it first
        /// it calls another function of the `mutual` block than the one in whose clause it stands
        /// the argument on which the function recurses
        /// the argument on which the function recurses
        /// the argument on which the function recurses
        /// the argument's type is a pretype, so no order of the arguments lets a call change it
        /// the arguments on which the recursion might have gone, each with why not
        /// the arguments, from 1, at which the call repeats the pattern
        /// the call belongs to a recursion inside another one, and it is the outer one that keeps the argument, or a part of it
        /// the call is the bare name, and the clauses take an explicit argument
        /// the call passes a variable that is bound by a case of an `elim` on a variable of the clause
        /// the call writes a blank there, or leaves an implicit argument out
        /// the call writes nothing there
        /// the calls, in the order of the text, each with where it gets smaller; one alone gets smaller only at arguments on which its caller or its callee cannot recurse
        /// the constructor that the pattern has there
        /// the data type of the argument on which the function would recurse
        /// the dimension, or the argument at a pretype
        /// the field `r`
        /// the first argument that the recursion generalizes
        /// the first argument that the recursion generalizes
        /// the function, as the call writes it
        /// the index at the call, and that of the part of the pattern that the call passes
        /// the name `h`
        /// the pattern into which the call's argument goes down; at some makers the call, or the clause
        /// the place in the patterns: the argument, and the way down so far
        /// the recursive call
        /// the recursive call
        /// the recursive call
        /// the recursive call
        /// the recursive call
        /// the recursive call
        /// the way down from that argument to a blank inside it; empty: the argument itself
        /// what stands there, with its type
        /// what the call has there, with its type
        /// what the call passes, and what the clause has there
        /// what was asked, and the no: on what it depends, and what that stands after
        /// Where it is no index that differs, but the type of what the call passes at this place. Then `compared` holds that type and the one that the induction hypothesis wants, and `index` says nothing.
        /// Where that is a variable that stands at a cubical subtype of the index's type: the subtype. It is a pretype, so the recursion cannot bind the variable again.
        /// which argument, from 1, the implicit ones counted
        /// which argument, from 1, the implicit ones counted
        /// which index, and the way down in it
        /// why it generalizes from there
        /// why it generalizes from there
        /// why that type supports no recursion deeper than one constructor
        _ => None,
        a_variable_at: Option<Box<ShownTerm>>,
        argument: u32,
        argument: u32,
        at_a_pretype: bool,
        blank: bool,
        bound_by_a_local_elim: bool,
        by_an_outer_recursion: bool,
        call: Box<Call>,
        call: Box<Call>,
        call: Box<Call>,
        call: Box<Call>,
        call: Box<Call>,
        call: Box<Call>,
        calls: Vec<Pulls>,
        closed_by: ClosedBy,
        compared: Box<ComparedAt>,
        compared: Box<ComparedAt>,
        data_type: Box<NamedItem>,
        depth: u32,
        entry: Box<Entry>,
        field: Box<Entry>,
        function: NamedItem,
        generalizes_from: Box<Entry>,
        generalizes_from: Box<Entry>,
        has_no_argument: bool,
        holds: Box<Valued>,
        index: u32,
        left_out: bool,
        match self {
        match self {
        named: Box<NamedItem>,
        not_before: Box<NotBefore>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of: Box<Of>,
        of_a_sibling: bool,
        parameter: u32,
        parted: Option<Box<Cut>>,
        passed: Vec<Passed>,
        path_constructor: Option<Box<NamedItem>>,
        pattern: Span,
        place: Box<PatPlace>,
        place: Box<TargetPlace>,
        places: Vec<Column>,
        recursed_on: Box<Entry>,
        recursed_on: Box<Entry>,
        recursed_on: Box<Entry>,
        repeats_at: Vec<u32>,
        return;
        starts_there_for: Box<ReachStart>,
        starts_there_for: Box<ReachStart>,
        type_at: Option<Box<PatPlace>>,
        value: Box<Valued>,
        wanted: Box<NamedItem>,
        within: Vec<PatStep>,
        }
        }
    /// `(r → h)` names the hypothesis of a field whose type is another data type of the `mutual` block than the one for which the `elim … as` has its one motive (the matches specification, 12.4).
    /// `mutual` block (the matches specification, 11.4).
    /// A parameter of the type of the argument on which the function recurses depends on an argument that the recursion generalizes: one that the induction hypothesis binds again, so that a recursive
    /// A recursive call in a tactic's list leaves an argument for the tactic to find, and the recursion keeps that argument as the clause has it (the matches specification, 11.2a).
    /// A recursive call is left that no recursion serves: there is no argument on which the function can recurse and at which that call passes a proper part of the clause's pattern (the matches
    /// A recursive call is made at other indices than the part of the pattern that it passes has: an equation between the two, which the induction hypothesis asks for, does not hold by `refl` at the
    /// A recursive call passes a part of the pattern that lies more than one constructor deep, and the data type supports no such recursion: it has an index or a path constructor, or stands in a
    /// A recursive call passes, at an argument that stands before all that the recursion generalizes, something other than the clause has there (the matches specification, 11.8).
    /// A recursive call writes level arguments other than the function's own level parameters, in their order. The error's place is the function's name with those arguments.
    /// Among the arguments that the recursion generalizes, those that the induction hypothesis binds again so that a recursive call may pass other values for them, is a dimension, or an argument at a
    /// An index of the type of the argument on which the function recurses holds, beneath constructors and records, something that is neither a variable nor free of the function's arguments, or a
    /// argument of the function that it calls, a proper part of the pattern at the argument of the function in whose clause it stands. As far as the text and the declarations tell, no smaller set of the block's calls has that fault (the
    /// call (the matches specification, 11.8, 12.4).
    /// call may pass another value for it (the matches specification, 11.5). `starts_there_for` says why the recursion generalizes from where it does.
    /// Each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: under each choice one of them fails to pass, at the
    /// matches specification, 11.9.2). The error's place is the first of the calls.
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    /// On the way down to the part of the pattern that a recursive call passes, the pattern has a constructor where the call's own argument has another value (the matches specification, 11.8).
    /// pretype: neither can be bound again (the matches specification, 11.5, 14.8). `starts_there_for` says why the recursion generalizes from where it does.
    /// specification, 11.3, 12.6). If some call gets smaller nowhere, it is such a call, and it may stand in another clause than the case that `of` shows. In a `mutual` block: the first call
    /// that passes no proper part of any pattern of its clause (11.9.2).
    /// variable at a pretype (the matches specification, 11.5).
    /// Which call, or which argument of the recursion, and what stands against it. What to write or to declare elsewhere is the advice.
    fn word(&self, to: &mut Wording) {
    let Some(callee) = &call.callee else {
    match (&pair.from_barred, &pair.to_barred, &call.call.callee) {
    MatchCallChangesAnArgumentThatTheRecursionKeeps = "match-call-changes-an-argument-that-the-recursion-keeps" {
    MatchCallLacksTheConstructorOfThePattern = "match-call-lacks-the-constructor-of-the-pattern" {
    MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps = "match-call-leaves-to-a-tactic-an-argument-that-the-recursion-keeps" {
    MatchCallTooDeepForItsType = "match-call-too-deep-for-its-type" {
    MatchEquationOfACallFails = "match-equation-of-a-call-fails" {
    matches_words::cut_the_block(to, cut, true);
    MatchHypothesisWhereNoMotiveIsWritten = "match-hypothesis-where-no-motive-is-written" {
    MatchIndexOfTheRecursionIsNeitherFixedNorAVariable = "match-index-of-the-recursion-is-neither-fixed-nor-a-variable" {
    MatchNoChoiceOfArgumentsServesTheCalls = "match-no-choice-of-arguments-serves-the-calls" {
    MatchNotStructural = "match-not-structural" {
    MatchParameterDependsOnWhatTheRecursionGeneralizes = "match-parameter-depends-on-what-the-recursion-generalizes" {
    MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype = "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype" {
    NotBefore, Of, Passed, PassedWhy, PatPlace, PatStep, Pulls, ReachStart, Sides, SkeletonHolds,
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    RecursiveCallAtOtherLevels = "recursive-call-at-other-levels" {
    self, Across, Bar, Call, ClosedBy, Column, ComparedAt, Cut, Descent, Entry, EntryKind, Form,
    Stands, TargetPlace, Valued, WrittenAs,
    to.words("`")
    }
    }
    }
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
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `NotStructural`: a recursive call that antt cannot serve by an induction hypothesis. All but `RecursiveCallAtOtherLevels` are the compiler of matches' (the matches specification, 18.3).
/// A call of another function of the block, which never calls back.
/// For a pair of arguments between which a call gets smaller, the side on which the recursion cannot go, as the function, the argument's position, and the bar that forbids it.
/// The caller's side is checked first, then the callee's; `None` when neither side is barred (or the callee is unknown). A call reported on its own has a bar at every pair, or it would be accepted.
/// What is found.
const PASS_A_PART: &str = "write the pattern's own variable at the argument that gets smaller; if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call";
fn need_not_be_in_the_block(to: &mut Wording, call: &Call, caller: &NamedItem, cut: &Cut) {
fn the_barred_side<'a>(call: &'a Pulls, pair: &'a Across) -> Option<(&'a NamedItem, u32, &'a Bar)> {
impl Finding {
impl Worded for Finding {
pub enum Finding in NotStructural {
shaped! {
use crate::span::Span;
use super::matches::{
use super::reason::{Clause, Unnamed};
use super::{NamedItem, ShownTerm, Worded, Wording, matches_words};
}
}
}
}
}
}
};
