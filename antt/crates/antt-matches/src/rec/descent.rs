








































                        && (given_by_name.iter()).all(|(at, _)| position(at, j).is_some()))
                        let fields = 0..declared.cons[i].fields.len();
                        let fields = 0..declared.cons[i].fields.len();
                        let given = field_of_a_call(&declared.cons[i], nth, explicit, named, k)?;
                        pairs.push((r, None));
                        places.extend(fields.map(|k| above.then(PatStep::Con(*con, k))));
                        return false;
                        Some((place.then(PatStep::Con(*c, k)), *part, given))
                        to_look.extend(fields.map(|k| place.then(PatStep::Con(*con, k))));
                    && declared.cons[i].dims == 0
                    && let Some((declared, i)) = declaration(s, *c, call.at)?
                    (named().all(|n| position(&n.positions, i).is_some())
                    ..
                    ..
                    .filter(|(_, r)| !matches!(r, CallArg::Again(_)));
                    .filter(|(k, _)| labels.part(parts, given.step(*k)).is_none())
                    .find(|n| n.positions.first() == Some(&Some(binder)));
                    .iter()
                    .named
                    .then_some((i, j))
                    cons,
                    cons,
                    cons,
                    cons,
                    cons: called,
                    explicit,
                    explicit,
                    explicit,
                    explicit,
                    explicit: given,
                    field_of_a_call(&declared.cons[i], nth, explicit, named, *k)
                    field_of_a_pattern(&declared.cons[i], nth, explicit, named, *k)
                    if !named().any(|n| position(&n.positions, i) == k) {
                    if let Some((declared, i)) = declaration(s, *con, c.call.at)? {
                    if let Some((declared, i)) = declaration(s, *con, c.call.at)? {
                    let again = (given_by_name.iter()).find(|(at, _)| position(at, j) == k);
                    let given = field_of_a_value(args, labels, step)?;
                    let j = called.iter().position(|d| d == c)?;
                    let k = position(&n.positions, i);
                    let k = position(at, j);
                    let Some(r) = given.part_or_rest(args, labels.step(k)) else {
                    named,
                    named,
                    named,
                    named,
                    named: given_by_name,
                    pairs.extend(again.map(|(_, r)| (r, Some(&n.pat))));
                    pairs.extend(still_to_pair(r, std::slice::from_ref(part)));
                    return false;
                    return false;
                    Some((place.then(step), part, given))
                    todo.extend(parts.iter().enumerate().rev().filter_map(|(k, part)| {
                    |positions: &[Option<usize>], nth: usize| positions.get(nth).copied().flatten();
                    }
                    }
                    }
                    }));
                    };
                && *n == field.recursive.binders
                && a_part_by_some_candidate(s, r, p, c.call.at)?
                && let Pat::Variable { name, .. } = under_its_name(q)
                && z == name
                &next[0]
                (Some(nth), Some((declared, i))) => {
                (Some(nth), Some((declared, i))) => {
                .collect(),
                .find(|(positions, _)| positions.get(nth) == Some(&Some(k)));
                .find(|n| !n.passed_over && n.positions.get(nth) == Some(&Some(k)));
                .iter()
                .iter()
                .map(|k| above.then(labels.step(k)))
                .map(|part| part.map_or(Written::Unwritten, Written::Pat)),
                // A candidate that the two share and that has every name that they write: by it a name of
                // A field that the call writes and the pattern does not.
                // An implicit that the call writes and the pattern does not.
                // An implicit that the pattern writes: the call writes it again, or leaves it out.
                // candidates pair the names alike, and their order decides nothing.)
                // the one text is found in the other. (A name is one field of a candidate, so all such
                _ => None,
                _ => None,
                again = true;
                by_a_label = labels.written().map(|_| steps).or(by_a_label);
                CallArg::Con {
                CallArg::Con {
                con: decl.con,
                cons.iter().position(|d| d == c),
                declaration(s, *c, call.at)?,
                explicit, named, ..
                field.of
                field: k,
                field_of_a_value(args, labels, *step)
                for (at, r) in given_by_name {
                for (k, part) in parts.iter().enumerate() {
                for con in cons {
                for con in cons {
                for n in named() {
                Given::Text(CallArg::Con {
                if args.len() == parts.len() || labels.rest() =>
                if args.len() == parts.len() || labels.rest() || given.rest() =>
                if given.len() != explicit.len() {
                if let Some(nth) = cons.iter().position(|d| d == c)
                let beside = (args.iter().enumerate())
                let mut places = Vec::new();
                let named = || named.iter().filter(|n| !n.passed_over);
                let position =
                let shared = cons.iter().enumerate().find_map(|(i, c)| {
                let Some((i, j)) = shared else {
                let written = clause
                nth: recursive.nth,
                of: x.clone(),
                pairs.extend(beside.map(|(_, r)| (r, None)));
                pairs.extend(still_to_pair(given, explicit));
                part,
                Parts::Con(c, parts),
                Pat::Con {
                Pat::Con {
                PatStep::Con(c, k),
                PatStep::Con(c, k),
                places
                recursive,
                return Ok(Some((field.steps, *n)));
                return Ok(true);
                return Some(written.map_or(Written::Unwritten, |n| Written::Pat(&n.pat)));
                s.declared(field.of.signature[field.recursive.member], at)?
                steps,
                to_look.extend((0..parts.len()).map(|k| place.then(labels.step(k))));
                todo.extend(whole.steps().rev().filter_map(|(step, part)| {
                {
                || (0..parts.len()).all(|k| given.part_or_rest(args, labels.step(k)).is_some()))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }));
                }),
                });
                },
                },
                },
                },
                };
            && (part.is_some()
            && let Pat::Tuple { parts, labels, .. } = under_its_name(p)
            && let Some(part) = labels.part_or_rest(parts, place.path[steps])
            (
            (
            (
            (
            (_, None) => return false,
            (_, Some(p)) => under_its_name(p),
            (CallArg::Blank, _) => continue,
            (CallArg::Blank, _) => return Ok(CallAtPlace::Blank(by_a_label)),
            (CallArg::Tuple(args, given), Pat::Tuple { parts, labels, .. })
            (CallArg::Tuple(args, labels), _) => {
            (CallArg::Variable(x, 0), Pat::Dimension { name, .. }) if Some(*x) == *name => {}
            (CallArg::Variable(x, 0), Pat::Variable { name, .. }) if x == name => {}
            (Descent::Descends, _) => return Ok(Some(place)),
            (Descent::Neither, Pat::Con { cons, .. }) => {
            (Descent::Neither, Pat::Tuple { parts, labels, .. }) => {
            (field_of_a_call(decl, nth, explicit, named, k), &field.part),
            (Given::Text(CallArg::Blank) | Given::LeftOut, _) => blanks.push((place, slot)),
            (Given::Text(CallArg::Tuple(args, labels)), whole @ Parts::Tuple(parts, _))
            (Pat::Tuple { parts, labels, .. }, _) => (labels.part_or_rest(parts, *step))
            (Some(Given::Text(CallArg::Variable(x, 0))), Written::Pat(Pat::Variable { name, .. })) if x == name
            ) => match (
            ) => match (cons.iter().position(|d| d == c), declaration(s, *c, at)?) {
            ) => {
            ) => {
            ) {
            // (address: borrowed for longer than the set)
            // An infinitary field: pₖ is a variable z, and the part is z with an argument for each
            // of the field's binders.
            // The field's type ends in X, or in a sort of X's `mutual` signature.
            _ => None,
            _ => None,
            _ => return false,
            _ => Vec::new(),
            _ => {}
            _ => {}
            call_at(s, c.call, &place)?,
            CallArg::Blank | CallArg::Variable(..) | CallArg::Again(_) | CallArg::Other => {}
            CallArg::Con {
            CallArg::Local => return true,
            CallArg::Tuple(args, _) => to_read.extend(args),
            CallAtPlace::Blank(_) | CallAtPlace::Undefined => None,
            CallAtPlace::Text(r, _) => Some(std::ptr::from_ref(r)),
            cons,
            continue;
            continue;
            continue;
            continue;
            continue;
            determined: true, ..
            explicit,
            if let (Written::Pat(q), CallArg::Variable(z, n)) = (&field.part, r)
            if let Reads::Other { r, p } = reads(s, f, c, &place)?
            let fields = decl.fields.len();
            let inner = if field.of.mutual() {
            let mut steps = above.to_vec();
            let part = field_of_a_pattern(decl, nth, explicit, named, k)?;
            let recursive = field.recursive?;
            let written = named
            let written = named
            named,
            None if !again => return Ok(CallAtPlace::Undefined),
            Pat::Con { cons, .. } => {
            Pat::Tuple { parts, labels, .. } => (0..parts.len())
            pattern_at(s, f, c.clause, &place, c.call.at)?,
            Plicity::Constraint => continue,
            Plicity::Explicit => explicit += 1,
            Plicity::Explicit if columns == j => break,
            Plicity::Implicit => {}
            Plicity::Implicit if columns == j => {
            Reads::Other { r, p }
            Reads::Other { r, p }
            return Ok(None);
            return Ok(None);
            return Ok(Reads::Neither);
            return Ok(Some((field.steps, 0)));
            return Ok(true);
            return Ok(true);
            return Ok(true);
            Some(Given::LeftOut) | None => return Ok(CallAtPlace::Blank(by_a_label)),
            Some(Given::Text(CallArg::Again(next))) => {
            Some(Given::Text(next)) => next,
            Some(RecursiveField {
            Some(written.map_or(Given::LeftOut, |(_, arg)| Given::Text(arg)))
            Some(written.map_or(Written::Unwritten, |n| Written::Pat(&n.pat)))
            Stands::Explicit(explicit_before(fields) + (k - fields))
            steps.push(Down {
            to_look.push(place);
            to_try.extend(recursive_fields(&inner, q, &field.steps).into_iter().rev());
            Written::Pat(p) => Some(p),
            Written::Unwritten => None,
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
            } => to_read.extend(explicit.iter().chain(named.iter().map(|n| &n.1))),
            } else {
            })
            });
            },
            },
            };
        )
        ) else {
        *self
        ..
        .collect()
        .explicit
        .filter(move |(r, p)| !determined(r, p))
        .filter_map(|(k, field)| {
        .get(explicit + (j - columns))
        .map(Written::Pat)
        .map(|(r, p)| (r, Some(p)))
        // (address: both are borrowed for longer than the set)
        // (address: the same)
        // A dimension: it stands after all the explicit fields.
        // Only a constructor's pattern has a proper part.
        /// `p|π`.
        /// `r|π`.
        _ => &[],
        _ => matches!(r, CallArg::Again(_)),
        _ => Reads::Neither,
        _ if again => Reads::Repeats,
        CallArg::Blank => CallAtPlace::Blank(by_a_label),
        CallArg::Con {
        CallAtPlace::Blank(_) => return Ok(Reads::Repeats),
        CallAtPlace::Blank(Some(steps)) if !taken_apart(s, f, c.call, place, steps)? => {
        CallAtPlace::Text(r, again) => (r, again),
        CallAtPlace::Undefined => return Ok(Reads::Neither),
        clause.calls.iter().map(in_it)
        column: place.column,
        columns += 1;
        cons,
        explicit,
        for place in beneath {
        here = match next {
        here = next;
        if !seen.insert((std::ptr::from_ref(p), r)) {
        if !seen.insert((std::ptr::from_ref(r), std::ptr::from_ref(p))) {
        if field.recursive.binders > 0 {
        if keeps(&s.declared_by(*c, at)?, r, p) {
        if let Some(Written::Pat(p)) = pattern_at(s, f, clause, &whole, call.at)?
        if let Written::Pat(q) = field.part {
        if proper_part(s, &x, r, p, at)?.is_some() {
        if same(r, &field.part) {
        let (CallAtPlace::Text(r, _), Some(Written::Pat(p))) = (
        let beneath: Vec<PatPlace<S::T>> = match under_its_name(p) {
        let in_it = move |call| InClause { clause, call };
        let k = field.steps[0].field;
        let next = match (here, step) {
        let next = match (under_its_name(p), step) {
        let p = match (r, p) {
        let r = match call_at(s, c.call, &above)? {
        let Some(next) = next else {
        let Some(Written::Pat(p)) = pattern_at(s, f, c.clause, &above, c.call.at)? else {
        let Written::Pat(p) = here else {
        let x = s.declared_by(*c, at)?;
        match (does(s, f, c, &place)?, under_its_name(p)) {
        match (given, &label.row(slot).parts) {
        match (r, p) {
        match p {
        match plicity {
        match r {
        matches!(
        named,
        None => Reads::Neither,
        None => {
        None | Some(CallArg::Blank) => return Ok(Reads::Neither),
        p = field;
        p: &'a Pat<T>,
        Pat::Blank {
        Pat::Con { cons, .. } => cons,
        Pat::Tuple { parts, labels, .. } if parts.is_empty() && !labels.rest() => true,
        path: place.path[..steps].into(),
        r,
        r: &'a CallArg<T>,
        Reads::Neither | Reads::Other { .. } => Descent::Neither,
        Reads::Other { r, p } if a_part_by_some_candidate(s, r, p, c.call.at)? => Descent::Descends,
        Reads::Repeats => Descent::Repeats,
        return false;
        return false;
        return Ok(CallAtPlace::Undefined);
        return Ok(false);
        return Ok(None);
        return Vec::new();
        return Vec::new();
        Some((_, _, decl)),
        Some(_) => Reads::Neither,
        Some(_) => Stands::Explicit(explicit_before(k)),
        Some(field) if field.implicit => Stands::ByName,
        Some(p) if same(r, &p) => Reads::Repeats,
        Some(r) => r,
        Some(Written::Pat(p)) if again && a_part_by_some_candidate(s, r, p, c.call.at)? => {
        Some(Written::Pat(p)) if is_a_constructors(p) => Reads::Other { r, p },
        Some(Written::Pat(p)) if matches!(under_its_name(p), Pat::Con { .. }) => {
        Stands::ByName => {
        Stands::ByName => {
        Stands::Explicit(i) => explicit.get(i).map(Given::Text),
        Stands::Explicit(i) => explicit.get(i).map(Written::Pat),
        text => CallAtPlace::Text(text, again),
        unreachable!("the way met a record's value there")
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
        } => true,
        })
        },
        },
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
    (decl.fields.iter().enumerate())
    (given.into_iter().zip(parts))
    (labels.part_or_rest(args, step)).map(|it| it.map_or(Given::LeftOut, Given::Text))
    ) = (r, x.pick(candidates(p)))
    )];
    // a field's own fields are put on top of its later siblings, so each is tried before what lies beneath it,
    // A loop: a pattern nests as deep as the text does. The fields that are still to be tried, the next one last:
    // A loop: a pattern nests as deep as the text does. The places beneath which it is still to be looked.
    // A loop: a text nests as deep as it is written. The pairs that are still to be held together.
    // and all that before the next.
    // Each pair of texts once: the candidates of an overloaded name lead to the same pairs, by twice as many places at each level.
    // Each pair of texts once: the candidates of an overloaded name lead to the same pairs, by twice as many places at each level.
    /// A blank was met on the way, or stands there; and after how many steps the way last met a record's value.
    /// Among the explicit arguments, at this position.
    /// An implicit that is not written, or a field for which `..` stands.
    /// It descends if r is a proper part of p at the type of what stands there, and does neither
    /// It does neither: `r|π` or `p|π` is not defined, or `p|π` is no constructor's pattern, and so has
    /// It is an implicit field: written by name, or not at all.
    /// It repeats: `r|π` is a blank, or is `p|π` written again.
    /// no proper part.
    /// otherwise: [`proper_part`].
    /// pₖ.
    /// Something else was met on the way.
    /// The call.
    /// The clause.
    /// The data type whose constructor it is a field of.
    /// The steps down to it, outermost first.
    /// The text there, and whether it lies in an argument that stands again.
    /// Written.
    above: &[Down<T>],
    above: &PatPlace<S::T>,
    all_calls(f).filter(|c| ids.contains(&c.call.id)).collect()
    args: &'a [CallArg<T>],
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    Blank(Option<usize>),
    ByName,
    c: Con<S>,
    c: InClause<'_, S::T>,
    c: InClause<'_, S::T>,
    c: InClause<'_, S::T>,
    c: InClause<'_, S::T>,
    c: InClause<'a, S::T>,
    c: InClause<'a, S::T>,
    Call, CallArg, CallId, Clause, Function, Labels, Named, Pat, PatPlace, PatStep, Plicity,
    call: &'a Call<S::T>,
    call: &Call<S::T>,
    call: &Call<S::T>,
    clause
    clause: &'a Clause<S::T>,
    clause: &'a Clause<T>,
    decl: &ConDecl<T>,
    decl: &ConDecl<T>,
    else {
    else {
    Explicit(usize),
    explicit: &'a [CallArg<T>],
    explicit: &'a [Pat<T>],
    f.clauses.iter().flat_map(|clause| {
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<T>,
    false
    fields.len() == declared.count() && fields.iter().all(again)
    fn clone(&self) -> Self {
    for (binder, plicity) in f.binders.iter().enumerate() {
    for (steps, step) in place.path.iter().enumerate() {
    for c in candidates(p) {
    for c in cons {
    for clause in &f.clauses {
    for step in place.path.iter() {
    from: &PatPlace<S::T>,
    given: impl IntoIterator<Item = &'r CallArg<T>>,
    j: usize,
    j: usize,
    k: usize,
    k: usize,
    label: &Label<S::T>,
    labels: &Labels<T>,
    LeftOut,
    let (
    let (mut again, mut by_a_label) = (false, None);
    let (mut columns, mut explicit) = (0, 0);
    let (mut todo, mut blanks): (Vec<_>, _) = (whole.into_iter().collect(), Vec::new());
    let (r, again) = match call_at(s, c.call, place)? {
    let again = |field: &RecursiveField<'_, T>| {
    let CallAtPlace::Text(CallArg::Tuple(args, given), _) = call_at(s, call, &whole)? else {
    let columns = (0..c.call.args.len()).rev();
    let declared = decl.fields.iter().filter(|f| f.recursive.is_some());
    let declared = s.declared_by(c, at)?;
    let determined = |r: &CallArg<T>, p: &Pat<T>| match p {
    let explicit_before = |n: usize| decl.fields[..n].iter().filter(|f| !f.implicit).count();
    let fields = recursive_fields(x, p, &[]);
    let ids: HashSet<CallId> = ids.iter().copied().collect();
    let mut pairs: Vec<(&CallArg<T>, Option<&Pat<T>>)> = vec![(
    let mut seen = HashSet::new();
    let mut seen = HashSet::new();
    let mut to_look = vec![above.clone()];
    let mut to_look: Vec<PatPlace<S::T>> = columns.map(PatPlace::column).collect();
    let mut to_read = vec![r];
    let mut to_try = recursive_fields(x, p, &[]);
    let Pat::Con {
    let Pat::Con { cons, .. } = under_its_name(p) else {
    let position = declared.con(c).map(|(position, _)| position);
    let r = match c.call.args.get(to) {
    let Some((nth, _, decl)) = x.pick(cons) else {
    let Some(mut here) = call.args.get(place.column) else {
    let Some(mut here) = column(f, clause, place.column) else {
    let Some(nth) = cons.iter().position(|c| *c == decl.con) else {
    let whole = call.args.get(j).zip(label.columns.get(j));
    let whole = PatPlace {
    let whole = whole.map(|(text, slot)| (PatPlace::column(j), *slot, Given::Text(text)));
    match decl.fields.get(k) {
    match stands(decl, k) {
    match stands(decl, k) {
    match under_its_name(p) {
    matches!(under_its_name(p), Pat::Con { .. })
    matches!(under_its_name(p), Pat::Con { cons, .. } if cons.contains(&c))
    named: &'a [(Vec<Option<usize>>, CallArg<T>)],
    named: &'a [Named<T>],
    Neither,
    nth: usize,
    nth: usize,
    of: Rc<Declared<T>>,
    Ok(blanks)
    Ok(false)
    Ok(false)
    Ok(false)
    Ok(false)
    Ok(match here {
    Ok(match pattern_at(s, f, c.clause, from, c.call.at)? {
    Ok(match pattern_at(s, f, c.clause, place, c.call.at)? {
    Ok(match reads(s, f, c, place)? {
    Ok(matches!(reads(s, f, c, place)?, Reads::Repeats))
    Ok(None)
    Ok(None)
    Ok(position.map(|position| (declared, position)))
    Ok(Some(here))
    Other {
    p
    p: &'a Pat<T>,
    p: &Pat<S::T>,
    p: &Pat<S::T>,
    p: &Pat<S::T>,
    part: Written<'a, T>,
    parts: &'p [Pat<T>],
    Pat(&'a Pat<T>),
    place: &PatPlace<S::T>,
    place: &PatPlace<S::T>,
    place: &PatPlace<S::T>,
    place: &PatPlace<S::T>,
    place: &PatPlace<S::T>,
    place: &PatPlace<S::T>,
    pub call: &'f Call<T>,
    pub clause: &'f Clause<T>,
    r: &CallArg<S::T>,
    r: &CallArg<S::T>,
    r: &CallArg<S::T>,
    recursive: Recursive,
    Repeats,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    step: PatStep<T>,
    steps: usize,
    steps: Vec<Down<T>>,
    Text(&'a CallArg<T>),
    Text(&'a CallArg<T>, bool),
    to: usize,
    to_try.reverse();
    true
    Undefined,
    Unwritten,
    while let Pat::WithHypothesis { field, .. } = p {
    while let Some((place, slot, given)) = todo.pop() {
    while let Some((r, p)) = pairs.pop() {
    while let Some(above) = to_look.pop() {
    while let Some(field) = to_try.pop() {
    while let Some(place) = to_look.pop() {
    while let Some(r) = to_read.pop() {
    x: &Rc<Declared<S::T>>,
    x: &Rc<Declared<T>>,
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
    } = under_its_name(p)
    })
    })
    })
    })
    })
    },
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
) -> Ask<bool> {
) -> Ask<bool> {
) -> Ask<bool> {
) -> Ask<bool> {
) -> Ask<bool> {
) -> Ask<CallAtPlace<'a, S::T>> {
) -> Ask<Descent> {
) -> Ask<Option<(Rc<Declared<S::T>>, usize)>> {
) -> Ask<Option<(Vec<Down<S::T>>, usize)>> {
) -> Ask<Option<PatPlace<S::T>>> {
) -> Ask<Option<Written<'a, S::T>>> {
) -> Ask<Reads<'a, S::T>> {
) -> Ask<Reads<'a, S::T>> {
) -> Ask<Vec<(PatPlace<S::T>, Slot)>> {
) -> impl Iterator<Item = (&'r CallArg<T>, Option<&'p Pat<T>>)> {
) -> Option<Given<'a, T>> {
) -> Option<Given<'a, T>> {
) -> Option<Written<'a, T>> {
) -> Option<Written<'a, T>> {
) -> Vec<RecursiveField<'a, T>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! **A constructor's name can be overloaded,** so a pattern and a call hold candidates, and a type
//! asked: the operations of [`Sem`] that are used are [`Sem::declared`] and [`Sem::declared_by`],
//! Call, column, pattern place (11.1); descends, repeats (11.2).
//! constructor. "Written again" needs no pick: the two texts are held against each other, and must
//! declaration, which says which candidate is X's and which of its fields are recursive: so that half
//! Everything here reads the clauses' text and declarations. No value is read and no judgment is
//! is a function of its own, [`proper_part`], and whoever asks it brings X.
//! picks among them. Along a place's path the step names the
//! share a candidate that has the names they write. "A proper part at X" (11.2) needs X's
//! which give declared facts (2.8).
///
/// "A blank reads as the pattern again": a blank inside a constructor or a tuple that the call writes, a
/// "repeats".
/// `_` or an implicit left out, is whatever the pattern writes at that field, named or not. (Where
/// `p|π` (11.1): a clause's pattern at a place. `None`: it is not defined, since the clause's pattern
/// `r|π` (11.1): the call's text at a place.
/// `r|π` itself is a blank the call repeats, and this function is not asked.) A part that a `pattern abbrev`
/// A `..` has it if the call's value has the pattern's other labels, since the pattern may stand at another type.
/// A call of a SIBLING, in a clause of the function f (11.9.1): it descends from the place `from`, of f, to
/// A call with the clause in whose body it stands.
/// A call's text at a position: written, or left out, which is a blank (11.1).
/// A clause's pattern at a column. A column is a binder of the declared telescope that a pattern can
/// A pattern as a clause has it at a position: written, or left out, which is a blank (4.1).
/// A place of its own clause's patterns at which a call descends. None: no node can serve it. For a refusal's words.
/// A recursive field of a pattern's constructor.
/// at π's column does not write the path's constructors.
/// c's declaration, with c's position in it.
/// constructor that the clause writes at `above`, or deeper. No type is in hand, so "a proper part" is read at
/// declaration's order, each before what lies beneath it. It gives the steps, outermost first, and
/// determines, in either text, is passed over. 11.8's step 3 compares the values in any case.
/// Every call in a function's clauses, in the text's order, each with its clause.
/// explicit arguments (11.1).
/// Field k of a constructor pattern whose `nth` candidate is `decl`'s constructor. `None`: the text has
/// fill: a `[φ]` binder is none, and a binder beyond the written list's end is explicit (3.8). A named
/// how many arguments the part `z t̄` of an infinitary field is applied to.
/// implicit ones by name: c's dimensions count as its last fields, and are written last among the
/// no constructor's.
/// number in that telescope.
/// one at no X.
/// pattern of a constructor of x's. `above` are the steps down to p.
/// pattern of the clause itself has no candidates to pick among: its first position is its binder's
/// refusal's words.
/// such a variable is part of no pattern of the function, so a call cannot descend on it (12.6). For a
/// that is declared recursive, r is `pₖ` or a proper part of `pₖ`. The fields are tried in the
/// The blanks of the call's text at column j, from the left, each with its place and its slot: as far as the text and `label` go down together
/// The candidates of a constructor's pattern: what the name that it writes can be (4.6, 18.7). Empty where the pattern is
/// the clause's pattern at `from`. This is the half of that which needs no type; across two functions nothing
/// the column `to`, of the sibling, if its text at that column is defined, is no blank, and is a proper part of
/// the data type of a candidate of the pattern's; an overloaded name is followed under each of its candidates.
/// The fields of p's constructor that are declared recursive, in the declaration's order; none where p is no
/// The first half of 11.2, which needs no type.
/// The listed calls, in the text's order.
/// The part of a call's tuple or record value to which `step` leads.
/// The parts of two texts, side by side, but for an argument that stands again and an empty record.
/// The pattern under a name for its hypothesis: `(r → h)` is r's pattern (12.4).
/// The same of a call's constructor.
/// through point constructors and tuples.
/// too few explicit arguments, which 4.6 refuses.
/// What a call does at a place where no type is in hand. For a refusal's words.
/// What the text alone says of a call at a place (11.2).
/// Where field k of a constructor stands in a text that writes explicit arguments in order and
/// Where no type is in hand: whether r is a proper part of p at the data type of some candidate of p's. If not, it is
/// Where no type is in hand: whether r keeps p at the data type of some candidate of p's.
/// Whether a call descends at some place beneath `above` in its own clause (11.3, the pool): at a field of the
/// Whether a call repeats at a place (11.2).
/// Whether a call's text names, at any depth, a variable that a local `elim` of the clause's body binds:
/// Whether a pattern is a constructor's.
/// Whether a pattern writes the constructor c: it is a constructor's pattern, and c is among its candidates.
/// Whether r is a proper part of p at X (11.2), and by which steps: for a field k of p's constructor
/// Whether r keeps p at X (11.3): one constructor, and at each recursive field p's variable again.
/// Whether some clause's tuple or record's pattern, after so many steps of `place`, has the label of the next: only there is a call's record value read (11.1).
/// Whether the text r is the pattern p, constructor for constructor and binder for binder (11.2).
enum CallAtPlace<'a, T: Types> {
enum Given<'a, T: Types> {
enum Stands {
fn call_at<'a, S: Sem>(
fn declaration<S: Sem>(
fn field_of_a_call<'a, T: Types>(
fn field_of_a_value<'a, T: Types>(
fn recursive_fields<'a, T: Types>(
fn stands<T: Types>(decl: &ConDecl<T>, k: usize) -> Stands {
fn still_to_pair<'r, 'p, T: Types + 'r>(
fn taken_apart<S: Sem>(
fn under_its_name<T: Types>(mut p: &Pat<T>) -> &Pat<T> {
impl<T: Types> Clone for InClause<'_, T> {
impl<T: Types> Copy for InClause<'_, T> {}
pub(crate) enum Written<'a, T: Types> {
pub(crate) fn field_of_a_pattern<'a, T: Types>(
pub(super) enum Reads<'a, T: Types> {
pub(super) fn a_part_by_some_candidate<S: Sem>(
pub(super) fn all_calls<T: Types>(f: &Function<T>) -> impl Iterator<Item = InClause<'_, T>> {
pub(super) fn blanks_at<S: Sem>(
pub(super) fn calls<'f, T: Types>(f: &'f Function<T>, ids: &[CallId]) -> Vec<InClause<'f, T>> {
pub(super) fn candidates<T: Types>(p: &Pat<T>) -> &[T::Con] {
pub(super) fn column<'a, T: Types>(
pub(super) fn descends_beneath<S: Sem>(
pub(super) fn descends_somewhere<S: Sem>(
pub(super) fn does<S: Sem>(
pub(super) fn is_a_constructors<T: Types>(p: &Pat<T>) -> bool {
pub(super) fn keeps<T: Types>(x: &Rc<Declared<T>>, r: &CallArg<T>, p: &Pat<T>) -> bool {
pub(super) fn keeps_by_some_candidate<S: Sem>(
pub(super) fn names_a_local<T: Types>(r: &CallArg<T>) -> bool {
pub(super) fn pattern_at<'a, S: Sem>(
pub(super) fn proper_part<S: Sem>(
pub(super) fn reads<'a, S: Sem>(
pub(super) fn reads_across<'a, S: Sem>(
pub(super) fn repeats<S: Sem>(
pub(super) fn same<T: Types>(r: &CallArg<T>, p: &Written<'_, T>) -> bool {
pub(super) fn writes<T: Types>(p: &Pat<T>, c: T::Con) -> bool {
pub(super) struct InClause<'f, T: Types> {
struct RecursiveField<'a, T: Types> {
use crate::sem::{Ask, At, Con, ConDecl, Declared, Recursive, Sem, Types};
use crate::state::{Down, Label, Parts, Slot};
use crate::text::{
use crate::why::Descent;
use std::collections::HashSet;
use std::rc::Rc;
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
};
