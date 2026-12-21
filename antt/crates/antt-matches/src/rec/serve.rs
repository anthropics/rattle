























                            earlier.push(s.project(here.value, *f)?);
                            None => return Err(telling.broken(s)),
                            Some(field) => *field,
                            step.position(fields.len(), |k| s.label_of(fields[k], k)) =>
                            ty: s.tele_type(&tele, &earlier)?,
                            value: s.project(here.value, fields[k])?,
                        (has.value, Some(has.ty))
                        call: telling.call(),
                        for f in &fields[..k] {
                        if con == wanted =>
                        if let Some(k) =
                        let has = what_the_call_has(s, &telling, args, place)?;
                        let mut earlier = Vec::new();
                        match fields.get(k) {
                        path: path.clone(),
                        return Err(telling.broken(s));
                        Typed {
                        value: here,
                        wanted,
                        }
                        }
                        }
                    && !(place.path.is_empty() && is_kept(s, telescope, columns[place.column])?)
                    && con == c
                    &mut after
                    &mut sigma
                    (fields(called, of_the_call)?, fields(now, ty)?)
                    .iter()
                    .map(|(was, new)| (*was, new.1)),
                    .zip(&dims)
                    // (A place's step names a field of the constructor's declaration: one that the value lacks
                    // (the label is the caller's, and at a block's root nothing inside a column is kept)
                    // is antt's own fault, not the call's.)
                    _ => return Err(no_head(s, &so_far).into()),
                    above: false,
                    above: false,
                    blank: matches!(call.args.get(j), Some(CallArg::Blank)),
                    blank: true,
                    call: telling.call(),
                    call: telling.call(),
                    differs,
                    differs,
                    Formed::Record { fields, tele, .. }
                    head => return Err(no_record(s, here, HeadKind::from(&head)).into()),
                    judge::converts(s, r.value, demanded, ty)?
                    judge::formed_unsettled(s, here.ty, |s| no_head(s, &so_far))??
                    let (_, Elements::MoreThanOne(data)) = formed else {
                    let formed = judge::formed_unsettled(s, ty, |s| telling.fault(s))??;
                    let pair = |&k: &usize| (a[k].value, b[k].value, Some((a[k].ty, b[k].ty)));
                    let ty = s.under_type(ty, &theta)?;
                    let why = Why::CallHasNoHead {
                    None => (present.held.read(s, trail)?.0, None),
                    None => j..j + 1,
                    None if not_yet_compared.contains(&j) => not_yet_compared.clone(),
                    Ok(judge::value_head_for_a_call(s, value, &data)?)
                    pairs = recursive.iter().map(pair).collect();
                    place,
                    place: PatPlace::column(j),
                    return Err(no_head(s, &so_far).into());
                    return Ok(Some((kept.place.as_ref(), differs)));
                    Some(_) => 0..0,
                    Some(place) => {
                    telling.failed(s, why)
                    ValueHead::Con { con, fields } | ValueHead::PathCon { con, fields }
                    {
                    {
                    }
                    }
                    }
                    };
                    };
                && judge::types_convert(s, has.ty, ty)?.is_ok()
                && let Err(differs) = judge::converts(s, has.value, kept, ty)?
                // (a type with a `Below` has no path constructor)
                // (The call's earlier arguments can make the type another one than the pattern's.)
                // the call has no head there and is refused without reading the value.
                // The step wants a constructor: if the value's type is not a data type, or its form is not yet settled,
                2 * down.nth
                2 * down.nth + 1
                _ => continue,
                binders.push((new.var, Some(s.quote_type(ty)?)));
                continue;
                continue;
                continue;
                dims.push(s.quote(*value)?);
                else {
                fields[down.field]
                if con == down.con && down.field < fields.len() =>
                if let (ValueHead::Con { con, fields: a }, ValueHead::Con { con: c, fields: b }) =
                if let Err(differs) = compared(s, called, now, types)? {
                let (_, Elements::MoreThanOne(data)) =
                let (value, ty) = match &present.place {
                let at_none = |s: &mut S| no_record(s, here, HeadKind::Stuck);
                let list = if present.part == Part::Reach {
                let mut fields = |value, ty| -> Made<S, _> {
                let new = Bound::fresh(s, ty, Hint::Like(present.was));
                let no_head = |s: &mut S, path: &PatPlace<S::T>| {
                let ours = (record.telescope.iter()).find(|ours| ours.was == present.was);
                let theta = s.bind(&sends);
                let ty = s.under_type(was_ty, &theta)?;
                let was_ty = present.was_ty.expect("a variable's row has its type (3.5)");
                let which = match member {
                let why = fails(equations + asked - 1, present.place.as_ref(), differs);
                let why = Why::CallDiffers {
                let why = Why::CallDiffers {
                list.push((present, value, ty));
                match judge::formed_unsettled(s, here.ty, at_none)??.0 {
                match judge::value_head_for_a_call(s, here.value, &data)? {
                None => judge::dims_equal(s, r.value, demanded)?,
                None => s.pi_dim(x, ty),
                None => SegEntry::Cube(vec![(var, value)]),
                of_the_cube
                of_the_cube.push(next.was);
                ours.unwrap_or(present).held.read(s, trail)?.0
                Part::Before => None,
                Part::Before if record.telescope.get(nth).is_some_and(still) => continue,
                Part::Field(k) if row(node, Part::Hypothesis(k)).is_some() => None,
                Part::InHand if rec => recursive.as_ref(),
                return Err(telling.refused(s, why));
                return refused(s, why, not_yet_compared.clone());
                return refused(s, why, which);
                sends.push((present.was, new.value));
                Some(dom) => s.pi(x, dom, ty),
                Some(ty) => SegEntry::Variable(Bound { var, value, ty }),
                Some(ty) => {
                spine.push(s.quote(*value)?);
                spine.push(s.var(new.var));
                value
                {
                || recursion.solved.iter().any(meets)
                }
                }
                }
                }
                }
                } else {
                };
                };
                };
                };
                };
                };
                };
                };
            &member.columns,
            &member.indices,
            &member.telescope,
            &record.columns,
            &record.telescope,
            &recursion.indices,
            );
            // (θ sends what `record` keeps to what it is now)
            // A member's own rows are as they stood at its root. What stands before its reach is a
            // of fᵢ's state too: its present value is in fᵢ's record.
            // parameter column, under the block's one binder for that position, which is an entry
            // What a case or the node itself has bound: the label as it stood at 𝒩 names none.
            _ => return Err(telling.broken(s)),
            above: true,
            applied = lower::apply(s, applied, std::mem::take(&mut spine));
            applied = s.ext_app(applied, dims);
            binders.extend(dims.iter().map(|new| (new.0, None)));
            blank: matches!(call.args.get(column), Some(CallArg::Blank)),
            blanks.extend(descent::blanks_at(s, &nodes.label, call, j)?);
            bound_by_a_local_elim: false,
            call: telling.call(),
            call: telling.call(),
            call: telling.call(),
            call: telling.call(),
            columns: Vec::new(),
            continue;
            continue;
            differ => Ok(differ),
            differs,
            differs,
            entries.push(match row.was_ty {
            for (called, now, types) in pairs {
            function = s.lam(x, function);
            head,
            if let (kept, Some(ty)) = nodes.label.read(s, slot)?
            if let (Some(recursive), Some((of_the_call, ty))) = (by_its_fields, pairs[0].2) {
            if let Err(differs) = compared {
            if let Err(differs) = judge::types_convert(s, has, given)? {
            if taken().chain([in_hand]).any(meets)
            invariant: Invariant::Slots,
            judge::formed_unsettled(s, part.ty, |s| telling.fault(s))??
            let (_, decl) = declared.con(c).expect("a constructor of its type");
            let (called, (now, ty)) = (s.under(was, theta)?, kept.held.read(s, trail)?);
            let (r, p) = (&args[j], &columns[j]);
            let (var, itself) = (row.was, s.var(row.was));
            let (was, was_ty) = kept.held.read(s, &trail[..then])?;
            let by_its_fields = match kept.part {
            let compared = match p.ty {
            let component = if j == last {
            let declared = s.declared_by(c, telling.call.at)?;
            let demanded = s.under(p.value, &theta)?;
            let dims = dims.iter().map(|new| s.var(new.0)).collect();
            let dims = s.fresh_dims(&hints);
            let fields = decl.fields.iter().enumerate();
            let fields = fields.filter(|(_, field)| field.recursive.is_some());
            let given = s.under_type(was, &theta)?;
            let has = what_the_call_has(s, &telling, args, &place)?;
            let hints: Vec<Hint<S::T>> = of_the_cube.iter().map(|was| Hint::Like(*was)).collect();
            let meets = |other| at_or_beneath(&place, other) || at_or_beneath(other, &place);
            let mut dims = vec![s.quote(*value)?];
            let mut of_the_cube = vec![present.was];
            let mut pairs = vec![(called, now, of_the_call.zip(ty))];
            let of_the_call = was_ty.map(|ty| s.under_type(ty, theta)).transpose()?;
            let Some(cube) = present.cube else {
            let Some(cube) = present.cube else {
            let still = |it: &Present<S::T>| it.was == kept.was && it.part == Part::Before;
            let value = s.eval(&itself)?;
            member.goal,
            NodeKind::Ind(recursion) => (recursion, false),
            NodeKind::Rec(recursion) => (recursion, true),
            NodeKind::Split | NodeKind::Opening(_) => return None,
            None => present.held.read(s, trail)?.1,
            None => return Err(telling.broken(s)),
            Ok(_) => judge::converts(s, called, now, ty),
            Part::Before if member.is_some() => {
            Part::Before | Part::Stays | Part::BroughtIn => present.held.read(s, trail)?.0,
            Part::Index(_)
            Part::InHand => part.value,
            Part::Reach | Part::After => {
            passed: Vec::new(),
            PatStep::Con(wanted, k) => {
            PatStep::Tuple(..) => {
            place: PatPlace::column(column),
            position: position as u32,
            pr = s.proj_nth(pr, component);
            rec,
            record,
            recursion,
            recursion.goal,
            recursive = Some(fields.map(|(k, _)| k).collect::<Vec<usize>>());
            refused(s, fails(k, None, differs), not_yet_compared.clone())?;
            return Err(telling.broken(s));
            return Err(telling.broken(s));
            sends.extend(
            served,
            Some(_) => has,
            Some(_) if halts.is_none() => return Ok(()),
            Some(member) => Some(member),
            state: Vec::new(),
            term = lower::apply(s, term, std::mem::take(&mut spine));
            term = s.ext_app(term, dims);
            to_write_out: entry.repeats.clone(),
            ty = match dom {
            ty: s.inst(cod, t.value)?,
            type_at: type_at.cloned(),
            value: s.apply(part.value, t.value)?,
            value: slot,
            ValueHead::Con { con, fields } | ValueHead::PathCon { con, fields }
            while let Some((_, value, _)) = rows.next_if(|(next, ..)| next.cube == Some(cube)) {
            while let Some(next) = rows.next_if(|next| next.cube == Some(cube)) {
            {
            {
            {
            | Part::Below
            | Part::Component(_) => continue,
            | Part::Equation(_)
            | Part::Field(_)
            | Part::Hypothesis(_)
            }
            }
            }
            }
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
            });
            };
            };
            };
            };
            };
            };
        (_, steps) => (Part::InHand, steps),
        (false, [down]) => (Part::Field(down.field), &[][..]),
        (false, [down]) => row(record, Part::Hypothesis(down.field)),
        (true, []) | (false, _) => None,
        (true, [_, ..]) => row(record, Part::Below),
        ),
        ),
        .and_then(|y| y.place.as_ref())
        .collect();
        .filter(|place| place.column < columns.len())
        .filter(|present| present.part == Part::BroughtIn)
        .find(|present| present.part == Part::InHand)
        // (a node that serves no call has its hypotheses for faces alone, which the kernel holds: 11.4)
        // (y's present value, and each part of it on the way down, stands at X.)
        // A call is served where it descends, so by a step at least; at an `ind` node by just one (11.4).
        // A node on a variable at no place serves no call (11.3, 1).
        // New binders for Δᵍ, each variable's type over the earlier ones; and the term applied to them as P binds them.
        // No node above the leaf has it: 11.3, 6. The tree refuses such a call before the body is
        // read, so this is met only by a call that the elaborator did not list among the clause's calls.
        // The recursive fields of the constructor that stands for the node's variable here, if one does.
        applied_tms.push(s.quote(t.value)?);
        asked += 1;
        blanks.sort_by_key(|(place, _)| !place.path.is_empty());
        call,
        CallAt::of(self.call)
        else {
        else {
        Err(telling.refused(s, why))
        for (j, down) in entry.steps.iter().enumerate() {
        for (nth, kept) in node.telescope.iter().enumerate() {
        for (place, slot) in blanks {
        for (x, dom) in binders.into_iter().rev() {
        for j in which {
        for j in which {
        has_its_type(s, present, *has)?;
        has_its_type(s, present, *has)?;
        here = match *step {
        if let (Some(has), Some(was)) = (has, present.was_ty) {
        if let Err(differs) = judge::converts(s, side, v.value, ty)? {
        if let Some(c) = taken_at(&nodes.label, &recursion.place) {
        if matches!(row.part, Part::Reach | Part::InHand | Part::After) {
        if recursion.serves.is_empty() || recursive.as_ref().is_some_and(Vec::is_empty) {
        judge::formed_unsettled(s, part.ty, |s| telling.fault(s))??.0
        label: &nodes.label,
        let (_, Elements::MoreThanOne(data)) =
        let (mut applied, mut spine) = (term, Vec::new());
        let (mut ty, mut function) = (s.quote_type(goal)?, applied);
        let (NodeKind::Ind(recursion) | NodeKind::Rec(recursion)) = &node.kind else {
        let (recursion, rec) = match &record.kind {
        let (side, ty) = (s.under(e.value, &theta)?, s.under_type(e.ty, &theta)?);
        let applied = lower::apply(s, applied, spine);
        let column = place.map_or(own, |place| place.column);
        let fault = Fault::StateBroken {
        let Formed::Pi { cod, .. } = judge::formed_unsettled(s, part.ty, |s| telling.fault(s))??.0
        let goal = s.under_type(goal, &theta)?;
        let has = match &present.place {
        let last = entry.steps.len() - 1;
        let mut binders: Vec<(Var<S>, Option<Tm<S>>)> = Vec::new();
        let mut blanks = Vec::new();
        let mut recursive = None;
        let mut rows = brought_in.iter().peekable();
        let mut rows = rows.iter().peekable();
        let rec = matches!(node.kind, NodeKind::Rec(_));
        let served = served_among(&recursion.serves, call.id)?;
        let theta = s.bind(&sends);
        let value = match present.part {
        let why = Why::ArgumentOfACallAtNoRecord {
        let why = Why::CallDiffers {
        let why = Why::NotStructural {
        None => (
        None => judge::dims_equal(s, called, now),
        None => None,
        Ok(())
        Ok(())
        Ok(s.ascribe(ty, function))
        part = match judge::value_head_for_a_call(s, part.value, &data)? {
        part = Typed {
        pr = s.proj_nth(pr, j);
        rec,
        record,
        recursion,
        return Err(telling.broken(s));
        return Err(telling.broken(s));
        return Err(telling.broken(s));
        return Err(telling.broken(s));
        return Err(telling.broken(s));
        return Err(telling.broken(s));
        return Err(telling.broken(s));
        return Err(telling.broken(s));
        return Err(telling.refused(s, why));
        return Err(telling.refused(s, why));
        return Ok(false);
        return Ok(term);
        self.failed(s, why).into()
        self.failed(s, Why::Internal(fault))
        self.fault(s).into()
        self.label.refused(s, why, self.call.at)
        sends.push((present.was, value));
        served: entry,
        so_far = so_far.then(*step);
        Some((of_the_call, ty)) => match judge::types_convert(s, of_the_call, ty)? {
        Some(block) => match block.get(entry.of) {
        Some(member) => (
        Some(Server {
        spine.extend((0..equations).map(|_| s.refl()));
        telling.failed(s, why)
        while let Some((present, value, _)) = rows.next() {
        while let Some(present) = rows.next() {
        |position: usize, type_at: Option<&PatPlace<S::T>>, differs| Why::CallsEquationFails {
        }
        }
        }
        }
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
        };
        };
        };
        };
    // (9.3): the kernel has an application for each, and the term says which.
    // **It halts too before the first column that may name what 𝒩 binds again,** other than as that entry itself: θ's values are not yet known to
    // 1: the projection, read from the place at which the call descends.
    // 2: what the call has, for each entry that 𝒩 binds again; and θ (3), which sends y to the part,
    // 3 goes on, as far as it can; then the rest of 5, and the rest of 3.
    // 3: the columns are compared, from the left, each at the column's type under θ. **It halts before y's own
    // 4: the term follows the motive's order: pr s̄ refl̄ d̄. What 15.4 brought into Δ at the root
    // 5, in the motive's order. An argument with no place is asked to have the type that P gives it there; each
    // `position` numbers the equations first and then the arguments whose types are asked, those of s̄
    // `refl` is asked: ē[ρ ≔ s̄]ₖ ≡ v̄ₖ, v̄ being the indices in the head form of the part's type.
    // `refl`s have said that the two are one, neither what the call wrote nor the part is known to have the type at
    // another than the fᵢ at whose leaf it stands. The node keeps each member's root telescope,
    // At an `ind` node it is a field of the case itself, and is read as that: under a face of the body, a path
    // before those of d̄; they are asked in another order: s̄'s, the equations, d̄'s.
    // between 𝒩 and the leaf have given that value the shape of the clause's pattern.
    // column, for 5's `refl`s.** That column's type under θ is `X ps ē[θ]`, and the part's is `X ps v̄`: until the
    // columns and indices: it is fₖ's that steps 2 to 5 go by. The part and the hypothesis are
    // columns first. Where 𝒩 keeps all that stands at π, `p|π[θ]` is the label's present value, and wants nothing of θ.
    // constructor's value is what its face says.
    // each of those entries to what was found, and every other entry of 𝒩's telescope to its present
    // fᵢ's own.
    // fₖ is member j at its sort; where the sort has one member there is no tuple, and no `.j`.
    // have their entries' types, so such a column cannot be read under θ. There the types are asked first.
    // In a block of functions declared together (11.9.7) the call is of a member fₖ, which may be
    // P binds a variable by a Π, and each cube by an extension type over all its dimensions
    // stands last and is no column: d̄ stops before it, and the call's term is a function of it.
    // The call is refused, for `why`. If it has a blank in these columns that differs from what 𝒩 keeps there, that is told instead: whole
    // The part: y's present value, followed down the steps at which the call descends. The splits
    // value.
    // which they would be compared; and a later column can be typed over y.
    /// [`Telling::fault`], as how the call's serving ends.
    /// A `rec` node (11.7); otherwise `ind` (11.6).
    /// the clause's own pattern has there: antt's own fault (18.4).
    /// The node's record lacks what its maker owes it, or a present value lacks the constructor that
    applied: &[Typed<V<S>>],
    applied: &[Typed<V<S>>],
    args: &[Typed<V<S>>],
    args: &[Typed<V<S>>],
    args: &[Typed<V<S>>],
    as_asked(the_calls_term(s, nodes, call, args, applied))
    Ask, Bound, Hint, Rho, SegEntry, Segment, Sem, Tm, Typed, Types, V, ValueHead, Var,
    brought_in: &[&Present<S::T>],
    call: &'a Call<T>,
    call: &Call<S::T>,
    call: &Call<S::T>,
    ColumnThen, Label, NodeKind, NodeRecord, Nodes, Part, Present, Recursion, Served, served_among,
    else {
    else {
    else {
    fn broken<S: Sem<T = T>>(&self, s: &mut S) -> Ended<T, S::Here> {
    fn call(&self) -> CallAt<T> {
    fn failed<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>) -> FailedOf<S> {
    fn fault<S: Sem<T = T>>(&self, s: &mut S) -> FailedOf<S> {
    fn refused<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>) -> Ended<T, S::Here> {
    for (k, (e, v)) in indices_then.iter().zip(&indices).enumerate() {
    for (present, _, has) in &after {
    for (present, _, has) in &sigma {
    for (rows, equations) in [(&sigma, equations), (&after, 0)] {
    for down in steps {
    for node in (nodes.list.iter()).take_while(|node| !std::ptr::eq(&***node, record)) {
    for present in telescope {
    for row in telescope {
    for step in place.path.iter() {
    for t in applied {
    for t in applied {
    goal: V<S>,
    if args.len() != columns.len() || applied.len() != entry.applied {
    if brought_in.iter().all(|present| present.cube.is_none()) {
    if indices.len() != indices_then.len() {
    if let Some((place, differs)) = moved_under_a_hypothesis(s, &telling, nodes, record, &theta)? {
    if let Some(j) = member.and_then(|member| member.component) {
    if rec {
    judge::converts_with_its_copy(s, Typed { value, ty }, &Segment { entries })
    label: &'a Label<T>,
    let (from, steps) = match (rec, &entry.steps[..]) {
    let (hypothesis, _) = hypothesis.held.read(s, trail)?;
    let (mut sigma, mut after) = (Vec::new(), Vec::new());
    let (mut term, mut spine) = (pr, Vec::new());
    let (telescope, columns, indices_then, goal_then) = match member {
    let (value, Some(ty)) = from.held.read(s, trail)? else {
    let brought_in: Vec<&Present<S::T>> = (telescope.iter())
    let compared = |s: &mut S, called, now, types: Option<(V<S>, V<S>)>| match types {
    let equations = indices_then.len();
    let fails =
    let first_halt = halts.map_or(own, |halts| halts.min(own));
    let Formed::Data { indices, .. } =
    let halts = halts.unwrap_or(columns.len());
    let halts = may_name.map(|place| place.column).min();
    let hypothesis = match (rec, &entry.steps[..]) {
    let may_name = (taken().filter(|place| !place.path.is_empty())).chain(&recursion.solved);
    let member = match &recursion.block {
    let mut applied_tms = Vec::new();
    let mut asked = 0;
    let mut entries = Vec::new();
    let mut has_its_type = |s: &mut S, present: &Present<S::T>, has| -> Made<S, ()> {
    let mut part = Typed { value, ty };
    let mut pr = s.quote(hypothesis)?;
    let mut sends = Vec::new();
    let mut so_far = PatPlace::column(place.column);
    let no_record = |s: &mut S, slot, head| {
    let not_yet_compared = halts.map_or(0..0, |_| first_halt..columns.len());
    let own = in_hand.column;
    let refused = |s: &mut S, why, which: Range<usize>| -> Made<S, ()> {
    let Some(from) = row(record, from) else {
    let Some(hypothesis) = hypothesis else {
    let Some(in_hand) = (telescope.iter())
    let Some(mut here) = args.get(place.column).copied() else {
    let Some(Server {
    let Some(ty) = column.ty else {
    let taken = || (sigma.iter().chain(&after)).filter_map(|it| it.0.place.as_ref());
    let telling = Telling {
    let term = lower::apply(s, term, spine);
    let the_columns_agree = |s: &mut S, which: Range<usize>| -> Made<S, ()> {
    let then = row(record, Part::InHand).map_or(0, |y| y.held.made_after());
    let theta = s.bind(&sends);
    let trail = &nodes.label.trail;
    let trail = &nodes.label.trail;
    let value = column.value;
    mut sends: Vec<(Var<S>, V<S>)>,
    nodes.list.iter().find_map(|record| {
    nodes: &'n Nodes<S::T>,
    nodes: &Nodes<S::T>,
    nodes: &Nodes<S::T>,
    Ok(as_a_function_of(s, term, &brought_in, sends, goal_then)?)
    Ok(here)
    Ok(None)
    place: &PatPlace<S::T>,
    pr = lower::apply(s, pr, applied_tms);
    rec: bool,
    record.telescope.iter().find(|present| present.part == part)
    record: &'a NodeRecord<T>,
    record: &NodeRecord<S::T>,
    recursion: &'a Recursion<T>,
    s.scope(|s| {
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    sends.retain(|(was, _)| brought_in.iter().all(|present| present.was != *was));
    served: &'a Served<T>,
    telling: &Telling<'_, S::T>,
    telling: &Telling<'_, S::T>,
    term: Tm<S>,
    the_columns_agree(s, 0..first_halt)?;
    the_columns_agree(s, first_halt..halts)?;
    the_columns_agree(s, halts..columns.len())?;
    theta: &Rho<S::T>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }) = server(nodes, call)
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
    };
    };
    };
    };
    };
#[allow(clippy::type_complexity)]
) -> Ask<Result<Tm<S>, FailedOf<S>>> {
) -> Ask<Tm<S>> {
) -> Made<S, Option<(Option<&'n PatPlace<S::T>>, Differs<S::T>)>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Typed<V<S>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How a call is served (11.8).
///
///
/// **Nothing is settled here.** A stop goes out as it came and no refusal is made of it (11.8's
/// 11.8, 2: from the value at the place's column, down along the path: at a step `c.k` by the head
/// 11.8, 4: "the call's term is a function of them, as `f r̄` is". P binds a dimension of Δᵍ as a line (15.4: a motive
/// 11.8, 6. The term hands on the hypotheses of the nodes above `record` as they are, and each holds only at what its node keeps and at its own part. So θ must fix those:
/// `nodes` is the handle that [`crate::sem::Leaf`] gave. `call` is the call as text. `args` are
/// and the body applies the call. `sends` is θ; `goal` is G as it stood at the node.
/// as they stood at `record`, under θ, they are what they are now. The first that is not, with its place.
/// column that the call leaves out at the variable of its η-expansion (11.1). `applied` are
/// form, which must be c, or the call is refused; at a step `.k` by the projection of that label.
/// How a call is served (11.8, 19.8). Finding a recursive call is the elaborator's; serving it is
/// its arguments' values, **one for each column**: an implicit one and a blank at its value, a
/// lands in a universe, and a Π at 𝕀 is a pretype), while `f r̄` is a function from 𝕀. So where Δᵍ has a dimension the
/// last paragraph); the function keeps no state, and may be called again for the same call.
/// part's value; [`super::descends_at`] says where they stand and how many there are.
/// term is η-expanded: `the (Π Δᵍ. G[θ]) (λ Δᵍ. term Δᵍ)`. The type is stated because a λ is checked and not inferred,
/// the arguments t̄ of a part `z t̄` of an infinitary field, which no judgment can take out of the
/// The node 𝒩 that 11.3 gave the call to.
/// The refusals' common parts.
/// this crate's.
/// Whether a column's value, as it stood at the node, hangs on nothing that the node binds again.
fn as_a_function_of<S: Sem>(
fn is_kept<S: Sem>(s: &mut S, telescope: &[Present<S::T>], column: ColumnThen<S::T>) -> Ask<bool> {
fn moved_under_a_hypothesis<'n, S: Sem>(
fn row<T: Types>(record: &NodeRecord<T>, part: Part) -> Option<&Present<T>> {
fn server<'a, T: Types>(nodes: &'a Nodes<T>, call: &Call<T>) -> Option<Server<'a, T>> {
fn the_calls_term<S: Sem>(
fn what_the_call_has<S: Sem>(
impl<T: Types> Telling<'_, T> {
pub fn serve<S: Sem>(
struct Server<'a, T: Types> {
struct Telling<'a, T: Types> {
use crate::judge::{self, Differs, Elements, Formed};
use crate::lower;
use crate::sem::{
use crate::state::{
use crate::text::{Call, CallArg, PatPlace, PatStep};
use crate::why::{CallAt, Ended, FailedOf, Fault, HeadKind, Invariant, Made, Why, as_asked};
use std::ops::Range;
use super::{at_or_beneath, descent, taken_at};
}
}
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
};
