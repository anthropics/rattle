

























































































































































































































































































































                                    close,
                                    Label(&field.name),
                                    Name(names[at + 1]),
                                    Name(names[at]),
                                    Name(names[at]),
                                    open,
                                    T(" "),
                                    T(" ("),
                                    T(" = "),
                                    T(" → "),
                                    T(")"),
                                && opener + 1 < words.len()
                                ]);
                                ]);
                                ARGUMENT,
                                let (open, close) = brackets(field);
                                N(*a, Prec::Binder),
                                Name(x),
                                s.extend([
                                s.extend([
                                s.push(T(", "));
                                T(" : "),
                                T("("),
                                T(")"),
                                word.depth = depth.saturating_sub(1);
                                words[opener].closes_at = Some(words.len());
                                || term.home.short(name).len() < name.len()) =>
                            && (!name.contains('.')
                            // (a list with nothing in it is none either)
                            ]);
                            body = under;
                            BODY,
                            CaseBinder::Field(None)
                            CaseBinder::Field(None) if named => {
                            CaseBinder::Field(Some(field)) => {
                            CaseBinder::Field(Some(field)) if field.has_no_name() => {}
                            CaseBinder::Hypothesis(_) => {}
                            if at_a_word {
                            if k > 0 {
                            if let Some(opener) = open.pop().flatten().filter(|_| at_a_word)
                            matches!(case.binders.get(at + 1), Some(CaseBinder::Hypothesis(true)));
                            N(*body, Prec::Binder),
                            N(*phi, Prec::Binder),
                            N(*phi, Prec::Binder),
                            Name(x),
                            s.extend([
                            s.extend([N(whole, Prec::And), T(" "), prim(), cof(), T("∧ ")]);
                            s.extend([T(" ("), Name(x), T(" : "), N(a, Prec::Binder), T(")")]);
                            s.push(N(*phi, Prec::Eqn));
                            s.push(R(member));
                            T(" ↦ "),
                            T(" ↦ "),
                            T("("),
                            T(")"),
                            T(". "),
                            T(if k == 0 { " " } else { " | " }),
                            T(if k == 0 { " " } else { " | " }),
                            Tube(*tube),
                            Tube(*tube),
                            {
                            | CaseBinder::Applied(_) => s.extend([T(" "), Name(names[at])]),
                            | CaseBinder::Dimension
                            }
                            }
                            }
                            }
                            }
                        && (start == from || self.text[end..].starts_with(')')) =>
                        &self.text[from..to],
                        (_, false) => {}
                        (None, None) => s.extend([T(" "), Name(x)]),
                        (None, Some((a, under))) => {
                        (Note::Closes, at_a_word) => {
                        (Note::Item, true) => word.item_start = true,
                        (Note::May(joint), true) => word.before = Break::May(*joint),
                        (Note::Opens, at_a_word) => open.push(at_a_word.then_some(words.len())),
                        (Some(at), _) => binder_in_brackets(&mut s, at, x),
                        (term.implicit_position(body)).filter(|_| syntax == Syntax::Surface);
                        .count();
                        .filter(|binder| matches!(binder, CaseBinder::Applied(_)))
                        0 => Prec::Binder,
                        ]);
                        ]);
                        ]);
                        _ => break,
                        _ => Prec::App,
                        _ if quiet => {}
                        args.push(*u);
                        ARGUMENT,
                        at += 1;
                        COMPONENT,
                        continue;
                        false => Joint::Field,
                        for (k, member) in several.iter().enumerate() {
                        I(&case.constructor),
                        if term.is_quiet(syntax, id)
                        if term.is_quiet(syntax, id) && term.own_name(id).is_some() =>
                        ITEM,
                        ITEM,
                        let named =
                        mark(k).map_or(FieldLabel(f), |it| R(it.1)),
                        match &case.binders[at] {
                        N(*phi, Prec::Binder),
                        N(*phi, Prec::Binder),
                        N(*phi, Prec::Binder),
                        N(*phi, Prec::Binder),
                        N(*side, Prec::Binder),
                        N(*side, Prec::Proj),
                        N(*u, Prec::Binder),
                        N(*v, Prec::Binder),
                        name.is_none().then_some(*a),
                        Node::CLam(x, b) => (x, " : 𝔽)", b),
                        Node::Def(Item::Known(r), _) | Node::DataTy(r, _) | Node::RecordTy(r, _),
                        Node::ILam(x, b) => (x, " : 𝕀)", b),
                        None => s.push(N(*a, Prec::Or)),
                        None => s.push(N(*phi, Prec::Binder)),
                        None if bare_in_a_product(term, *a, syntax) => s.push(N(*a, Prec::Op)),
                        None,
                        return false;
                        s.extend([
                        s.extend([
                        s.extend([
                        s.extend([Name(x), T(". "), BODY, N(*body, Prec::Binder)]);
                        s.extend([NameOf(id), Name(term.home.short(name))]);
                        s.extend([NameOf(id)]);
                        s.extend([T(" "), N(*part, Prec::Proj)]);
                        s.extend([T(" "), N(*part, Prec::Proj)]);
                        s.extend([T(" "), Name(x)]);
                        s.extend([T("PathP ("), Name(x), T(". "), N(*a, Prec::Binder), T(")")])
                        s.extend(term.own_name(id).map(R));
                        s.push(ARROW);
                        s.push(CloseBrace);
                        s.push(T(open_brace(&several[0].text())));
                        self.line(laid, at, &mark, text, "");
                        sep(k, " | "),
                        sep(k, " | "),
                        sep(nth, "; "),
                        Some(whole) => {
                        Some(whole) if faces.len() == 1 => s.push(N(whole, Prec::Binder)),
                        Some(x) => {
                        T(" "),
                        T(" "),
                        T(" = "),
                        T(" ↦ "),
                        T(" ↦ "),
                        T(" ↦ "),
                        T(" ↦ ("),
                        T(") "),
                        T(if k == 0 { " " } else { " | " }),
                        T(if k == 0 { "" } else { "| " }),
                        T(if k == 0 { "" } else { "| " }),
                        true => Joint::Closer,
                        Tube(*tube),
                        Tube(*tube),
                        u32::try_from(nodes.len()).expect("a term of fewer than 2^32 nodes"),
                        || mark(k).is_some()
                        }
                        }
                        }
                        }
                        }
                        }
                    "internal error: the operator `{}` was noted as written in operator form, and its spelling stands behind a qualifier; this is a bug in antt, not in the file being checked: please report this",
                    && (0..).zip(levels).all(itself) =>
                    && levels.len() == takes.0 as usize
                    && rest.is_empty()
                    && self.text.get(from..from + text.len()) == Some(text) =>
                    (
                    (_, Node::Lam(x, b)) => (x, b),
                    (_, Some(name)) => name,
                    (body, k) = (*b, k + 1);
                    (CaseBinder::Dimension, _) => return None,
                    (CaseBinder::Dimension, Node::ExtLam(x, b)) => (x, b),
                    (groups[group].2, groups[group].3) = (at, None);
                    (Syntax::Core, Node::Con(..)) => s.extend([T("("), N(*f, prec), T(")")]),
                    ) => r.operators_text(),
                    ));
                    ));
                    .flatten();
                    .map(move |start| Spelling::Behind(start.text.clone(), dot as u32 + 1))
                    .map(|mark| (from, mark)),
                    .mark(names, &term.home.mounts)
                    .then(|| built_from(&term.nodes, fields))
                    // (By the bare name in its own module only. What the header brings under the bare name may be the other data type's
                    // (the mark stands behind it whether or not a bracket is open there: without one, `f x y` of `f x y z` would read as the whole part)
                    // constructor alone, `use M.{K.c}`: the two have one whole name.)
                    0 => format!("{before}{text}"),
                    1 if name.starts_with(crate::atoms::HOLE) => Place::First,
                    [one] => s.push(R(one)),
                    ]);
                    ]);
                    ]);
                    ]);
                    ]);
                    ]);
                    _ => "cap",
                    _ => "fcoe ",
                    _ => format!("{:column$}{text}", ""),
                    _ => head,
                    _ => None,
                    _ => Place::Between,
                    _ => return !has_levels(&head),
                    _ => return None,
                    _ => s.extend([NameOf(id), I(item)]),
                    _ => s.push(N(*f, prec)),
                    _ => s.push(N(id, Prec::Atom)),
                    _ => s.push(N(id, Prec::Binder)),
                    _ => unreachable!("a name follows"),
                    _ => unreachable!("the copier notes an application of a named item"),
                    _ if k == places && name.ends_with(crate::atoms::HOLE) => Place::Last,
                    ARGUMENT,
                    ARGUMENT,
                    ARGUMENT,
                    ARGUMENT,
                    ARGUMENT,
                    ARROW,
                    ARROW,
                    ARROW,
                    ARROW,
                    at + c.len_utf8(),
                    before: (indent + lead.len(), indent + lead.chars().count()),
                    before: Break::May(match after_a_closer {
                    before: Break::No,
                    body = *b;
                    body = *b;
                    body = *b;
                    both.is_none_or(|((_, base), its)| !one_path(&term.nodes, base, its))
                    break;
                    break;
                    chain = chain_of(term, id);
                    close,
                    close,
                    closes_at: None,
                    closes_at: None,
                    cof(),
                    cof(),
                    continue;
                    continue;
                    depth,
                    depth: depth.saturating_sub(1),
                    false => head_prec(term.node(*f)),
                    for (k, (phi, tube)) in tubes.iter().enumerate() {
                    for (k, (phi, tube, _)) in sides.iter().enumerate() {
                    for part in [r, to, a] {
                    for part in [r, to, a] {
                    for x in &names[names.len() - applied..] {
                    from = to + TIMES.len();
                    head = *f;
                    head = *f;
                    if !left_out(term, head, *u, syntax) {
                    if end != CUT_WITHIN
                    if k > 0 {
                    if quiet(head) || implicit(*u) {
                    inner = Some(NodeId(
                    Item::BySort(..)
                    Item::BySort(_, name)
                    item_start: false,
                    item_start: false,
                    joints.push((out.len(), note));
                    Label(&x.name),
                    laid.lines[last].push_str(" )");
                    laid.stopped = true;
                    laid.whole = false;
                    let (x, sort, b) = match term.node(body) {
                    let applied = (case.binders.iter())
                    let both = base.zip(kept_from(&term.nodes, it));
                    let cut = format!("{text} {LEFT_OUT_OF_A_SHAPE}");
                    let far = (now + k + 1, most);
                    let implicit =
                    let last = laid.lines.len() - 1;
                    let mut at = 0;
                    let prec = match applied {
                    let quiet = term.is_quiet(syntax, body);
                    let rest = self.text[from..].trim_end_matches(crate::print::CUT_MARKER);
                    let rest = self.text[from..].trim_end_matches(crate::print::CUT_MARKER);
                    let to = end + usize::from(start > from);
                    Line(*line),
                    Line(*line),
                    line: laid.lines.len(),
                    mark.map_or(FieldLabel(f), |it| R(it.1)),
                    match (implicit, annotation_kept(term, syntax, *b)) {
                    match (note, *noted == from + at) {
                    match within {
                    match x {
                    N(*a, domain),
                    N(*a, Prec::And),
                    N(*a, Prec::App),
                    N(*a, Prec::Binder),
                    N(*a, Prec::Binder),
                    N(*a, Prec::Or),
                    N(*a0, Prec::Proj),
                    N(*a1, Prec::Proj),
                    N(*b, codomain(term, *b, syntax)),
                    N(*b, codomain(term, *b, syntax)),
                    N(*b, codomain(term, *b, syntax)),
                    N(*b, Prec::And),
                    N(*b, Prec::Eqn),
                    N(*r, Prec::Proj),
                    N(*r, Prec::Proj),
                    N(*sys, Prec::Binder),
                    N(*to, Prec::Proj),
                    N(*to, Prec::Proj),
                    N(*ty, Prec::Binder),
                    N(*u, Prec::Binder),
                    N(*u, Prec::Binder),
                    N(*u, Prec::Proj),
                    N(args[0], Prec::Proj),
                    N(args[3], Prec::Proj),
                    N(args[4], Prec::Binder),
                    Name(&x.name),
                    Name(x),
                    Name(x),
                    Name(x),
                    Name(x),
                    Name(x),
                    names.push(&**x);
                    Node::App(_, u) if implicit(u) => return false,
                    Node::App(f, _) | Node::Sibling(f, _) => *f,
                    Node::App(g, _) => Some(*g),
                    Node::Bind(x, body) => {
                    Node::Bind(x, body) => {
                    Node::Coe(..) => "coe ",
                    Node::Con(_, args) => return !args.iter().any(implicit),
                    Node::HCom(..) => "hcom",
                    Node::Sibling(written, _) => *written,
                    nodes.push(node);
                    nodes[at] = node;
                    None => Node::Con(zero.clone(), Box::new([])),
                    None => Prec::App,
                    None => s.extend([T("Path "), ARGUMENT, N(*a, Prec::Proj)]),
                    None => {
                    noted.push((id, from..out.len()));
                    open,
                    open,
                    open.len(),
                    out.push(' ');
                    out.push(' ');
                    out.push(Part::Begun(*a, rest.trim_end()));
                    out.push(Part::CutShort(rest.trim_end()));
                    out.push(Part::Whole(
                    out.push_str(&ls.join(", "));
                    out.push_str(name);
                    out.push_str(open_brace(first));
                    out.truncate(at);
                    parts.push((id, from..out.len()));
                    prim(),
                    prim(),
                    prim(),
                    prim(),
                    return false;
                    s.extend([
                    s.extend([
                    s.extend([
                    s.extend([
                    s.extend([
                    s.extend([
                    s.extend([N(base, Prec::Atom), T(" ")]);
                    s.extend([sep(k, " "), Name(x)]);
                    s.extend([sep(k, " "), Name(x)]);
                    s.extend([sep(k, " "), Name(x)]);
                    s.extend([sep(k, " | "), N(*phi, Prec::Binder), T(" ↦ "), Tube(*tube)]);
                    s.extend([sep(k, ", "), COMPONENT, N(*v, Prec::Binder)]);
                    s.extend([sep(k, ", "), N(*e, Prec::Binder)]);
                    s.extend([sep(k, "; "), COMPONENT, FieldLabel(f)]);
                    s.extend([T(" "), ARGUMENT, N(*a, Prec::Proj)]);
                    s.extend([T(" "), ARGUMENT, N(*motive, Prec::Proj)]);
                    s.extend([T(" "), ARGUMENT, N(*r, Prec::Atom)]);
                    s.extend([T(" "), ARGUMENT, N(*x, Prec::Proj)]);
                    s.extend([T(" "), ARGUMENT, N(a, Prec::Proj)]);
                    s.extend([T(" "), ITEM, T(if k == 0 { "" } else { "| " })]);
                    s.extend([T(" "), N(*a, Prec::Proj)]);
                    s.extend([T(" "), N(*a, Prec::Proj)]);
                    s.extend([T(" "), N(*a, Prec::Proj)]);
                    s.extend([T(" "), N(*x, Prec::Proj)]);
                    s.extend([T(" "), N(*x, Prec::Proj)]);
                    s.extend([T(" "), N(a, Prec::Proj)]);
                    s.extend([T(" "), Name(x)]);
                    s.extend([T(" ("), Name(x), T(sort)]);
                    s.extend([T(" : "), N(*a, Prec::Binder)]);
                    s.extend([T(" ] = "), N(*u, Prec::Binder), T(" in "), Name(x), T(")")]);
                    s.extend([T(" in "), Name(x)]);
                    s.extend([T(" in "), Name(x)]);
                    s.extend([T(" ↦ "), ARGUMENT, N(*u, Prec::Binder)]);
                    s.extend([T(" ↦ "), ARGUMENT, N(body, prec)]);
                    s.extend([T("("), N(*u, Prec::Binder), FIELD, T(")")]);
                    s.extend([T("(let "), Name(x), T(" : hcom")]);
                    s.extend([T("let "), Name(x), T(" : "), N(*ty, Prec::Binder), T(" = ")]);
                    s.extend([T("let "), Name(x), T(" : hcom")]);
                    s.extend(apart.iter().flat_map(|x| [T(" as "), Name(x)]));
                    s.push(N(*u, Prec::Atom));
                    s.push(N(*u, Prec::Bracketed));
                    s.push(N(*u, Prec::Proj));
                    s.push(sep(k, " × "));
                    s.push(T(" @"));
                    s.push(T(" ["));
                    s.push(T(" ["));
                    s.push(T(" ] = "));
                    s.push(T("record "));
                    self.line(laid, at, &mark, &cut, "");
                    self.listed_at_levels_to(node).to_vec(),
                    self.listed_to(node).to_vec(),
                    self.mark(laid, at, &format!("{mark}( "));
                    self.mark(laid, at, &mark);
                    self.name
                    self.nest(laid, node, (at, &format!("{mark}( "), false), far);
                    several => {
                    shown: shown.len(),
                    Some(_) => Prec::Op,
                    Some(closer_of(c)),
                    Some(I(item)) => an_item(item, &mut out),
                    Some(id) => Node::Con(suc.clone(), Box::new([id])),
                    Some(n) => n,
                    Some(Name(name)) => write(names, name, &mut out),
                    Some(R(r)) => reference(r, &mut out),
                    Some(x) => {
                    T(" "),
                    T(" "),
                    T(" "),
                    T(" "),
                    T(" "),
                    T(" "),
                    T(" "),
                    T(" "),
                    T(" "),
                    T(" (let "),
                    T(" (let "),
                    T(" : "),
                    T(" : "),
                    T(" : "),
                    T(" : "),
                    T(" : 𝕀) → "),
                    T(" = "),
                    T(" = "),
                    T(" = "),
                    T(" in "),
                    T(" in "),
                    T(" → "),
                    T(" → "),
                    T(" ⟨"),
                    T("("),
                    T(") "),
                    T(") → "),
                    T(")"),
                    T("."),
                    T("tcoe "),
                    T("tcoe "),
                    T("V"),
                    T("vproj "),
                    T("∧ "),
                    T("∨ "),
                    text.len(),
                    text: (from, from + text.len()),
                    todo.push(close_brace());
                    true => Prec::Atom,
                    while at < names.len() {
                    width: 0,
                    width: 0,
                    write(names, &sort.name, out)
                    {
                    {
                    |(p, up): (_, u64)| Some((p, up.min(theirs.iter().find(|it| it.0 == p)?.1)));
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }),
                    };
                    };
                !ls.is_empty()
                !quiet(head) && self.opened_as(Syntax::Surface, head).is_none()
                && (whole.strip_prefix(parent)).and_then(|it| it.strip_prefix('.')) == Some(child)
                && let Node::App(..) = self.node(written)
                && type_and_ends(&self.nodes, NodeId(k as u32)) == Some([a, a0, a1])
                '(' | '{' | '⦃' | '[' if outside => depth += 1,
                ')' | '}' | '⦄' | ']' if outside => depth = depth.saturating_sub(1),
                (*told, any) = (false, true);
                (0..it.items.places()).for_each(|place| behind.add((k, place), &mut all));
                (before, Step::Levels(levels.iter().map(at).collect()))
                (begun, after_a_closer) = (false, false);
                (broken, all) = filled;
                (laid.whole, laid.stopped) = (false, true);
                (least.min(its), over)
                (part.root, part.cap) = (root, cap);
                (self.ways.covered.binary_search_by(|c| (**c).cmp(&*text))).is_err()
                (self.ways.to(&name[..dot]).filter(|start| start.module))
                )
                ));
                );
                *told = false;
                ..self.clone()
                .as_ref()
                .chain(self.applied.iter().map(|it| &it.0));
                .collect(),
                .collect();
                .extend([
                .filter(free)
                .filter(|_| leaves_the_first_open(text))
                .filter_map(|(at, library)| Some(told(at, library, behind(at, path)?)));
                .find_map(|(child, library)| Some(format!("{library}{}", behind(child, whole)?)))
                .is_some_and(|(_, names)| names > at.split('.').count())
                .iter()
                .iter()
                .last()
                .map(|(k, (column, text))| match k {
                .map(|it| &short[it.len()..])
                .map(|it| [it[0].clone(), fewer.to_vec()].into()),
                .rev()
                .starts
                .take_while(|(_, it)| *it.0.module == *module);
                .take_while(|j| fitted.of(*j) == line)
                .unwrap_or(k);
                // (a sibling's name is the node that is written for it)
                // (an update writes a field in a mark too, so that the mark shows)
                // (as `print.rs`: a point constructor has its fields already, and the parentheses end its application)
                // (behind the dot a reserved word is read as a label)
                // (its open brackets are closed behind a mark: [`cut_by_brackets`])
                // (so that a part that is longer than all that is printed still shows how it begins)
                // (the arrow binds looser than every operator: `a ≡ b → c`)
                // (the surface language has one application, `p i`)
                // (to go into any other part is one further: so every call of this function by itself goes further)
                // (What is noted of a byte before this word's stands inside the word before: `([`. No line can be broken there. Such a list is none for the
                // (what stands before the part's own text is `(` or `(x : `, and then a `)` stands after it, unless the text is cut just there)
                // breaker, but its closer is still its own.)
                // the arguments that are written, the last first, and the head
                0 => (indent, format!("{lead}  ")),
                0 if goes_on => (indent, lead.to_string()),
                ]),
                ]);
                ]);
                ]);
                ]);
                ]);
                ]);
                ]);
                ]);
                ]);
                ]);
                ]);
                ]);
                _ => (column, "× ".to_string()),
                _ => None,
                _ => out.push(Part::Lost),
                _ => reference(&dotted(sort), out),
                _ => roots.push(id),
                _ => sort.name.rfind('.').map_or(0, |dot| dot + 1),
                _ => {}
                an_item(item, &mut out);
                args.reverse();
                ARGUMENT,
                ARGUMENT,
                ARGUMENT,
                ARGUMENT,
                ARGUMENT,
                ARGUMENT,
                ARGUMENT,
                ARGUMENT,
                ARROW,
                ARROW,
                assoc: Assoc::Right,
                at.end = usize::MAX;
                begins.push(at);
                begins.push(at);
                begun = true;
                body = *under;
                BODY,
                Box::new((ordered.starts.to_vec(), ordered.applied.to_vec()))
                break;
                break;
                calls_read: Vec::new(),
                CLOSES,
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                depth = depth.saturating_sub(1);
                emptied_an_open_one |= closes.is_some();
                End(id, from) => Some((*id, *from..usize::MAX)),
                false => T("Prim."),
                false => {
                false if now + k == most => {
                field
                for (k, (_, v)) in fields.iter().enumerate() {
                for (k, (case, names, body)) in written.cases.into_iter().enumerate() {
                for (k, (f, a, apart)) in fields.iter().enumerate() {
                for (k, (phi, _, side)) in sides.iter().enumerate() {
                for (k, (phi, tube)) in tubes.iter().enumerate() {
                for (k, (phi, tube)) in tubes.iter().enumerate() {
                for (k, (phi, tube, side)) in sides.iter().enumerate() {
                for (k, (phi, u)) in faces.iter().enumerate() {
                for (k, (phi, u)) in faces.iter().enumerate() {
                for (k, (x, a)) in parts.iter().enumerate() {
                for (k, e) in indices.iter().enumerate() {
                for (k, x) in xs.iter().enumerate() {
                for (k, x) in xs.iter().enumerate() {
                for (nth, (k, (f, v))) in fields.iter().enumerate().filter(given).enumerate() {
                for a in &args[..4] {
                for a in &args[..4] {
                for a in [args[0], args[4], args[3]] {
                for a in [args[0], args[4], args[5]] {
                for a in args {
                for a in args.iter().filter(|a| !is_told(term, **a, syntax)) {
                for motive in &written.motives {
                for r in dims {
                for x in [r, to, cap] {
                for x in head {
                for x in head {
                format!("{text} {}+{up}", p.0)
                from = *ends;
                glued.push(false);
                glued.push(true);
                groups.push((
                head = match self.node(head) {
                head.is_some_and(|it| matches!(term.node(it), Node::Elim(..)))
                if !given.gives_terms() && (takes.1 > 0 || takes.0 as usize != last.len()) =>
                if args.len() == 5 && term.let_name(syntax, id).is_some() =>
                if args.len() == 6 && term.let_name(syntax, id).is_some() =>
                if chain.last().is_none_or(|(next, _)| *next != id) {
                if chain.pop().is_some_and(|(_, anew)| anew) {
                if depth == 0 {
                if from <= self.text.len()
                if given.is_empty()
                if k == value {
                if let CaseBinder::Applied(x) = binder {
                if let Some((_, base)) = base {
                if let Some(first) = ls.first() {
                if let Some(group) = open.pop() {
                if let Some(joints) = joints.as_deref_mut() {
                if let Some(noted) = noted.as_deref_mut() {
                if let Some(parts) = parts.as_deref_mut() {
                if let Some(x) = typed {
                if let Some(x) = typed {
                if let Some(x) = typed {
                if let Some(x) = typed {
                if name.chars().all(char::is_alphabetic) && out[at..] == format!("«{name}»") {
                if out.ends_with(close_brace_needs_a_space_after) {
                if syntax == Syntax::Core {
                if syntax == Syntax::Surface {
                if term.is_quiet(syntax, id) {
                in_marks.extend(mark_of(item).map(|mark| (*from, mark)));
                in_marks.extend(r.mark(names, &term.home.mounts).map(|mark| (*from, mark)));
                in_operator_form(&mut s, id, name, &args, bare_under(term, id, syntax));
                in_operator_form(&mut s, named, name, &args, bare_under(term, id, syntax));
                ITEM,
                ITEM,
                k += 1;
                laid.cut.push(CutLine {
                laid.stopped = true;
                leaves.written[k].1 = Some(out.len());
                let (least, over) = most.as_ref()?.summands();
                let (mut args, mut head) = (Vec::new(), id);
                let (mut body, mut k) = (id, 0);
                let (open, close) = brackets(x);
                let (open, close) = brackets(x);
                let (p, up) = word.split_once('+')?;
                let (x, under) = match (binder, self.node(body)) {
                let arg = *args.next().expect("an argument for each place");
                let args: Vec<NodeId> = args.iter().copied().filter(written).collect();
                let at = out.len();
                let bare = bare(place, arg);
                let base = (term.is_quiet(syntax, id))
                let below = format!("{child}{}", &whole[first.len()..]);
                let domain = match operator_written(term, *a, syntax) {
                let first = fields.iter().enumerate().find(given);
                let from = out.len();
                let given = last.get(p.0 as usize)?.as_ref()?;
                let given = |&(k, it): &(usize, &(_, NodeId))| {
                let head = std::iter::successors(Some(*f), heads).last();
                let heads = |f: &NodeId| match term.node(*f) {
                let in_both =
                let less = |&(p, up): &(_, u64)| Some((p, up.checked_sub(n)?));
                let mark = term.marked_fields(id).next();
                let mark = term.marked_fields(id).next();
                let mark = |k: usize| term.marked_fields(id).find(|it| it.0 == k);
                let mut all = (
                let mut body = id;
                let mut body = id;
                let mut body = id;
                let mut head = *id;
                let mut word = Word {
                let n = on.as_ref()?.summands().1.iter().find(|it| it.0.0 == k)?.1;
                let name = match (term.node(head), term.opened_as(syntax, head)) {
                let name = r.operators_text();
                let name = term.opened_as(syntax, id).expect("asked just now");
                let named = match term.node(head) {
                let node = match inner {
                let noted = self.notes.partition_point(|(noted, _)| *noted < from + at);
                let ordered = Ways::in_order(all);
                let over = over.into_iter().filter_map(in_both).collect();
                let over = Vec::from_iter(over.iter().filter_map(less));
                let place = match k {
                let prec = match is_a_written_at(term, *f, syntax) {
                let text = way.text(name);
                let typed = (term.let_name(syntax, id)).filter(|_| !term.is_quiet(syntax, id));
                let typed = (term.let_name(syntax, id)).filter(|_| !term.is_quiet(syntax, id));
                let wider = (term.wider_faces).binary_search_by_key(&id, |(system, _)| *system);
                let within = wider.ok().map(|k| term.wider_faces[k].1);
                let written = term.elim_written(syntax, id).expect("just asked");
                let written = |a: &NodeId| !is_told(term, *a, syntax);
                let x = term.let_name(syntax, id).expect("just asked");
                let x = term.let_name(syntax, id).expect("just asked");
                let x = term.let_name(syntax, id).expect("just asked");
                let x = term.let_name(syntax, id).expect("just asked");
                level: TIMES_LEVEL,
                Line(*line),
                Line(*line),
                loop {
                match &members[..] {
                match (syntax, term.node(*f)) {
                match item {
                match term.node(id) {
                match term.node(id) {
                match todo.pop() {
                match x {
                N(*a, Prec::App),
                N(*a, Prec::Atom),
                N(*a, Prec::Binder),
                N(*a, Prec::Binder),
                N(*a, Prec::Proj),
                N(*a0, Prec::Binder),
                N(*a1, Prec::Binder),
                N(*b, Prec::Atom),
                N(*body, Prec::Binder),
                N(*d, Prec::Binder),
                N(*phi, Prec::Binder),
                N(*phi, Prec::Binder),
                N(*r, Prec::Proj),
                N(*r, Prec::Proj),
                N(*to, Prec::Proj),
                N(*to, Prec::Proj),
                N(*u, Prec::Binder),
                N(*u, Prec::Binder),
                N(*u, Prec::Binder),
                N(*u, Prec::Proj),
                N(*u, Prec::Proj),
                Name(x),
                Name(x),
                Name(x),
                Name(x),
                Name(x),
                Name(x),
                names.push(&**x);
                Node::Pi(_, a, b) | Node::ImplicitPi(_, a, b) => todo.extend([*b, *a]),
                Node::RecTy(fields) => todo.extend(fields.iter().rev().map(|(_, t, _)| *t)),
                Node::Times(parts) => todo.extend(parts.iter().rev().map(|(_, t)| *t)),
                None => (within + 2).min(FURTHEST_IN.max(within)),
                None => self.mark(laid, indent, lead),
                open.pop();
                open.push(groups.len());
                OPENS,
                out.push('.');
                out.push('}');
                out.push_str(&n.to_string());
                out.push_str(&text[from..*begins]);
                out.push_str(mark);
                out.push_str(text);
                Part::Begun(..) | Part::CutShort(_) | Part::Lost => {
                Part::Begun(_, text) | Part::CutShort(text) if !text.is_empty() => {
                Part::Begun(n, _) if self.is_laid_out(n) => n,
                Part::Whole(text, node) => match node.filter(|n| self.is_laid_out(*n)) {
                places().for_each(|it| behind.add(it, &mut all));
                plain: None,
                print(part)
                reference(r, &mut out);
                return (way.clone(), 0);
                return false;
                return Passes::default();
                return Passes::new(vec![None]);
                return self.clone();
                return self.line(laid, indent, lead, domain, " → …");
                return Some(None);
                return write(names, name, out);
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([
                s.extend([ARGUMENT, N(*body, Prec::Binder), T(" "), CLOSES, T("]")]);
                s.extend([N(*a, Prec::App), T(" "), ARGUMENT, N(*u, Prec::Binder)]);
                s.extend([Name("_"), T("@0")]);
                s.extend([NameOf(id), I(item), Levels(heard(syntax, term, id, ls))]);
                s.extend([NameOf(id), Name(name)]);
                s.extend([NameOf(id), R(r), Levels(heard(syntax, term, id, ls))]);
                s.extend([OPENS, T("[ "), ITEM, N(*phi, Prec::Binder), T(" ↦ ")]);
                s.extend([OPENS, T("[")]);
                s.extend([prim(), T("cap ")]);
                s.extend([prim(), T("vproj")]);
                s.extend([prim(), T(kw)]);
                s.extend([T(" "), ARGUMENT, N(*u, Prec::Proj)]);
                s.extend([T(" "), CLOSES, T("]")]);
                s.extend([T(" "), CLOSES, T("]")]);
                s.extend([T(" "), CLOSES, T("]")]);
                s.extend([T(" "), OPENS, T("[")]);
                s.extend([T(" "), OPENS, T("[")]);
                s.extend([T(" = "), prim(), T("vin")]);
                s.extend([T(" ], "), N(*cap, Prec::Binder), T(")")]);
                s.extend([T(" in "), Name(x)]);
                s.extend([T("("), N(*u, Prec::Proj), T(")."), FieldLabel(f)]);
                s.extend([T(". "), BODY, N(body, Prec::Binder)]);
                s.extend([T(". "), BODY, N(body, Prec::Binder)]);
                s.extend([T(". "), BODY, N(body, Prec::Binder)]);
                s.extend([T(". "), N(*a, Prec::Binder), T(") "), N(*sys, Prec::Atom)]);
                s.extend([T("."), mark.map_or(Projected(f), |it| R(it.1))]);
                s.extend([T("[ "), N(*phi, Prec::Binder), T(" ]")]);
                s.extend([T("] "), N(*last, Prec::Proj)]);
                s.extend([T("] "), N(*last, Prec::Proj)]);
                s.extend([T("elim "), N(written.scrutinee, Prec::Proj), T(" as")]);
                s.extend([T("Ext "), Name(x), T(". "), N(*b, Prec::Binder)]);
                s.extend([T("let "), Name(x), T(" : "), prim(), T("V")]);
                s.extend([T("the "), N(*a, Prec::Proj), T(" "), N(*u, Prec::Proj)]);
                s.extend([T("⟩ "), N(*u, Prec::Proj)]);
                s.extend([T("⟩ "), N(body, Prec::Binder)]);
                s.push(close_brace());
                s.push(close_brace());
                s.push(N(*a, Prec::Binder));
                s.push(N(*head, head_prec(term.node(*head))));
                s.push(N(*parted, Prec::Binder))
                s.push(N(body, Prec::Binder));
                s.push(N(u, Prec::Binder));
                s.push(T(" ["));
                s.push(T(" ["));
                s.push(T("("));
                s.push(T("("));
                s.push(T("(["));
                s.push(T(")"));
                s.push(T("["));
                s.push(T("]"));
                s.push(T("box"));
                s.push(T("Ext ("));
                s.push(T("hcom"));
                s.push(T("record "));
                s.push(T("λ"));
                s.push(T("λ"));
                s.push(T("λ"));
                s.push(T("Υ "));
                s.push(T("⟨"));
                s.push(T(fields.first().map_or("{", |(f, ..)| open_brace(f))));
                s.push(T(first.map_or("{", |(_, (f, _))| open_brace(f))));
                s.push(T(match term.node(id) {
                s.push(Todo::Node(arg, if bare { Prec::Op } else { Prec::App }));
                self.mark(laid, at, &mark);
                self.nodes[k] = Node::Path(None, a, a0, a1);
                self.nodes[k] = Node::Sibling(whole, whole);
                self.notes.get(noted) == Some(&(from + at, Note::May(Joint::Field)))
                self.written_by_the_top(&below).into_owned().into()
                Some((_, CUT_WITHIN)) => {
                Some((_, CUT_WITHIN)) if name.is_none() => {
                Some((least.saturating_sub(n), over))
                Some((LevelParam(p.parse().ok()?), up.parse().ok()?))
                Some((start, end))
                Some(_) => within,
                Some(format!("‹where-bound {}›", written(&self.name)))
                Some(l.max(&given.plus(u32::try_from(*up).ok()?)?))
                Some(prefix) if prefix.is_empty() || prefix.ends_with('.') => prefix.len(),
                Some(text) => self.line(laid, indent, lead, text, ""),
                space_after(k)
                Spelling::As(_) | Spelling::Behind(..) if *sort.text() != *short => {
                T(" "),
                T(" "),
                T(" "),
                T(" "),
                T(" "),
                T(" "),
                T(" "),
                T(" "),
                T(" "),
                T(" "),
                T(" : "),
                T(" : "),
                T(" : 𝕀) → "),
                T(" = "),
                T(" = "),
                T(" = 0 ↦ "),
                T(" = 1 ↦ "),
                T(" ["),
                T(" in "),
                T(" in "),
                T(" ↦ "),
                T("("),
                T("[ "),
                T("]"),
                T("]"),
                T("]. "),
                T("let "),
                T("let "),
                T("Sub "),
                T("tcoe "),
                T("| "),
                T("λ ["),
                T("⟪ExtBody "),
                T("⟫"),
                T(match term.node(id) {
                tail
                todo.extend(s.drain(..).rev());
                todo.extend(s.drain(..).rev());
                true => self.nest(laid, node, (at, "× ( ", true), far),
                true => T("package.Prim."),
                unreachable!(
                while let Node::App(f, u) = self.node(head) {
                while let Node::App(f, u) = term.node(head) {
                while let Node::ExtLam(x, b) = term.node(body) {
                while let Node::ExtLam(x, b) = term.node(body) {
                while let Node::Lam(x, b) = term.node(body) {
                while let Some((noted, note)) = notes.next_if(|(noted, _)| *noted <= from + at) {
                words.push(Word {
                words.push(word);
                write(labels, name, &mut out);
                write(labels, name, &mut out);
                write(names, &sort.name, out);
                write(names, name, &mut out);
                {
                || self.listed().eq(other.listed()))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if takes_the_dot(term, *u, f) {
                } else {
                } else {
                } else {
                })
                }));
                }),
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
                };
                };
                };
                };
            "=" => None,
            "a copy that shows calls was handed over as another copy's plain copy"
            && !(value.0 + 1..=body.0).any(needs_its_type)
            && !taken(first_name(short))
            && !term.nodes.iter().any(left_out)
            && !text.ends_with(crate::print::CUT_MARKER),
            && (&self.covered, &self.taken) == (&other.covered, &other.taken)
            && (fewest.first()).is_none_or(|it| !a_let(it) || Some(it) == all.first())
            && (std::sync::Arc::ptr_eq(&self.items, &other.items)
            && before_the_dot(term, *id) == *id
            && before_the_dot(term, head) == head
            && let Some(level) = level(head)
            && met.insert((level, labels.clone()))
            && parts.iter().all(|(name, _)| name.is_none())
            && self.blocks == other.blocks
            && self.marked_fields(id).next().is_none()
            && self.ways.to(name).all(|start| start.module);
            && self.whole(name).is_none()
            && syntax == Syntax::Surface
            && term.opened_as(Syntax::Surface, head).is_none()
            '(' => depth += 1,
            '(' => depth += 1,
            '(' | '{' | '⦃' | '[' => open.push(closer_of(c)),
            '(' | '{' | '⦃' | '[' => {
            ')' => depth = depth.checked_sub(1)?,
            ')' => {
            ')' | '}' | '⦄' | ']' => {
            ')' | '}' | '⦄' | ']' => {
            (!matches!(term.node(*value), Node::Var(..))).then_some(*body)
            (&a.node, Ways::rank(&a.text)).cmp(&(&b.node, Ways::rank(&b.text)))
            (end, closers) = (at, open.iter().rev().collect());
            (folder, past) = (past, &path[..end]);
            (format!("{library}{rest}"), at.split('.').count())
            (left, bytes_left) = (left + 1 - lines.len(), bytes_left - more);
            (name.strip_prefix(&**b)).is_some_and(|rest| !goes_on_as_a_helper(rest))
            (Node::Proj(x, f), Node::Proj(y, g)) if f == g => (a, b) = (*x, *y),
            (Node::Var(i, _), Node::Var(j, _)) => return i == j,
            (None, name) => name.into_owned(),
            (ordered.starts, ordered.applied)
            (self.children.iter())
            (self.whole(&crate::atoms::canonical(&path)))
            (Some(write), name) => write(&name).into_owned(),
            (term.nodes).extend([Node::Written("_".into()), Node::Parted(blank, as_it_is)]);
            (ty, of_ty.end)
            (value, of_value.end)
            );
            ..self.less(&|first| gone.contains(first))
            ..Ways::new(more)
            ..Ways::new(starts.cloned().collect())
            .binary_search_by_key(&id, |(id, _)| *id)
            .binary_search_by_key(&id, |(id, _)| *id);
            .cap
            .collect()
            .collect();
            .collect();
            .collect();
            .field(&layout(self, None, None))
            .filter(|&k| open(&self.written[k]))
            .filter(|(dot, _)| *dot >= beneath && own.is_some_and(|own| *dot < own as usize))
            .filter(|group| !emptied_an_open_one || group.0 <= keep + 1)
            .filter(|way| {
            .filter_map(move |k| Some((format!("{text}.{}", items.name(k)?), items.number(k))))
            .filter_map(|(_, case)| mark_of(&case.constructor));
            .filter_map(|group| group.3)
            .find(|known| *known == word)
            .find_map(|(at, rest)| Some(told(at, self.top.at(at)?, rest)))
            .finish()
            .flat_map(|(dot, _)| {
            .implicit_binders
            .into_iter()
            .is_some_and(|(own, its)| own.takes_bare(place, its))
            .is_some_and(|cap| out.len() >= cap || out.len() + whole > cap)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
            .iter()
            .map(|(column, text)| format!("{:column$}{text}", ""))
            .map(|(id, _)| *id)
            .map(|end| path.split_at(end))
            .map(|start| Spelling::As(start.text.clone()));
            .ok()?;
            .own_names
            .peekable();
            .push(format!("{:indent$}{lead}{shown}{after}", ""));
            .take_while(|(_, at)| (of_ty.start..end).contains(at))
            .take_while(|(at, _)| *at < to)
            .written_cases()
            // (`let x : A = hcom r s a [ … ] in x` where its type is to be written)
            // (`v` before the equivalence, and no types)
            // (a binder is kept: `(x : List (…))`, and not `(…)`)
            // (a dotted name is read as a whole: its first word is no part of an operator's name)
            // (a level after `Type` is an atom)
            // (a part that a read-back which stops did not come to)
            // (a path type over a line of types is an extension type like any other)
            // (A run of arrows stays in one column, as a chain of pairs does, so that the margin does not grow with the number of hypotheses. What follows
            // (A variable named `_` is a label's or a declared field's. Core text means it by `_`. The surface language has no spelling for it,
            // (as `print.rs`: a sort's bare name before a dot would be read with the label, as a constructor by its sort)
            // (as one writes it)
            // (as one writes it)
            // (Behind its sort the constructor loses the prefix that the sort's short form loses: theirs is one module.
            // (both connectives are read left-nested)
            // (in the surface language `record {x : A; y : B x}`)
            // (never written)
            // (no indices)
            // (nor does this format know a later way: where the best is hidden, the sort is whole)
            // (quiet where its system's faces cover its cofibration: they say it again, cut down to it if they are wider)
            // (so that no parameter of the module at hand is taken for one of that line's)
            // (the brackets need spaces: `[φ` is read as one name, and `[]` too)
            // (the cap first and no type, and the brackets need spaces)
            // (The core format is as it was before that decision: a sort that would stand behind a qualifier is written whole, and so
            // (the first bracket is closed before the end)
            // (the nodes that were there keep their places)
            // (the outermost constructor takes the numeral's place, so that what refers to it still does)
            // (the parentheses, if any, are this node's)
            // (the parentheses, if any, are this node's)
            // (The surface language has no ascription: one writes a typed `let`. Neither the type nor the term stands under its binder.)
            // (the surface language reads `⊤` and `⊥` as names, and has these for the two)
            // (the symbol is written by the definitions that unfold under it, each as a reference to it is written there)
            // (the symbol of an item of the reader's own module is written bare)
            // (what was begun and not ended: what is still to be ended, and what the cut back has taken the end of)
            // (with the space after it, if there is one; behind the last stands what follows the text)
            // `([ φ ↦ u ], a)`, `let x : hcom r s A [ φ ↦ z. B ] = ([ φ ↦ u ], a) in x`
            // `as` name: then the module's name goes, as in the surface's form.)
            // `cap u`, `cap (let x : hcom r s A [ φ ↦ z. B ] = u in x)`
            // `elim e as P [ c x (y → h) i ↦ t | … ]`; over a `mutual` block `as P Q`
            // `let x : V r A B e = vin r u v in x`, `vproj r (let x : V r A B e = v in x) e`
            // `tcoe r s (i. X p̄) (let x : X p̄[r/i] ē = u in x)`
            // and reads a bare `_` as something to be found out: so `_@0`, which it refuses. So too in core text for one that no text can name.)
            // is the constructor.)
            // the last arrow stands two columns further in, up to [`FURTHEST_IN`].)
            // Whether the header brings the constructor too does not matter here. A short form that does not end the sort's name behind a dot is an
            [before @ .., Step::Levels(last)] => (before, &last[..]),
            [Step::Let(it, _), ..] => Some(*it),
            [Step::Levels(first), ..] => &first[..],
            [Step::Levels(levels)] => levels,
            ]),
            ]),
            ]),
            ]),
            ]),
            ]),
            ]),
            ]),
            _ => &[],
            _ => &[],
            _ => &[],
            _ => 0,
            _ => Assoc::Right,
            _ => false,
            _ => false,
            _ => false,
            _ => hidden(text),
            _ => name,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return false,
            _ => self.steps(),
            _ => Some(Passes::of_text(&levels.replace(',', " "), &|_| None)?),
            _ => T(""),
            _ => T("Cof."),
            _ => true,
            _ => {
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ if !quoting.is_outside(c) => {}
            _ if !quoting.is_outside(c) => {}
            _ if !quoting.is_outside(c) => {}
            _ if !quoting.is_outside(c) => {}
            _ if self.private && crate::names::lifted_out(&self.name) => {
            _ if self.private => Some(format!("‹private {}›", written(&self.name))),
            after_a_closer = outside && c == ')';
            all => (all, &[][..]),
            all,
            all.dedup_by(|a, b| first_name(a) == first_name(b));
            all.into()
            all.iter().map(|_| Cells::new()).collect(),
            all.skip(1).any(constructor)
            all.sort_unstable_by(|a, b| first_name(a).cmp(first_name(b)));
            all[place / 64].get_or_init(|| cells(64))[place % 64].get_or_init(|| {
            antt_terms::level::Level::from_summands(least, &over)
            applied: (self.applied.iter().filter(|it| live(&&it.0)).cloned()).collect(),
            applied: Default::default(),
            applied: self.applied,
            args.push(*u);
            behind: None,
            behind: Unlisted::of(behind.cloned().collect()),
            behind_prim: self.behind_prim.clone(),
            behind_prim: Vec::new(),
            blocks: None,
            blocks: self.blocks,
            blocks: self.blocks.clone(),
            break;
            break;
            break;
            break;
            break;
            break;
            broken.iter().map(|(_, lines)| bytes_of(lines)).sum()
            broken.push((cut.line, written));
            calls_read: self.calls_read.clone(),
            calls_read: Vec::new(),
            cap,
            cap: self.cap,
            cases,
            cases.push((case, names, body));
            changed |= written.write_in_full(after, leaves.roots[k]);
            CloseBrace => {
            closed: None,
            continue;
            continue;
            continue;
            continue;
            continue;
            covered: Default::default(),
            covered: self.covered,
            covered: self.covered.clone(),
            crate::atoms::Piece::Atom(part) => s.extend([Todo::NameOf(head), Todo::Name(part)]),
            crate::atoms::Piece::Hole => {
            cut: Vec::new(),
            Default::default(),
            elims: self.elims.clone(),
            elims: Vec::new(),
            end -= 1;
            End(id, from) => {
            false
            false => " )",
            false => 0,
            false => all,
            false => fitted.fit(column),
            false => given,
            false => it.has(path, word),
            false => laid.lines[last].push_str(bracket),
            false => laid.whole = false,
            false => self.listed() == other.listed(),
            false => Some(own.at((self.takes, 0), row.levels.as_ref()?)),
            false => starts.push(start),
            false => within,
            FieldLabel(name) => {
            first => (given.steps(), first.clone()),
            first if first.len() < text.len() => hidden(text) + hidden(first),
            first if given.is_empty() => (&none[..], first.clone()),
            firsts: Default::default(),
            firsts: Default::default(),
            firsts: Firsts(std::sync::Arc::new(Box::from_iter(left().cloned()).into())),
            fixity,
            for (_, at) in parts.iter_mut().filter(|(_, at)| at.end > out.len()) {
            for (k, (it, _)) in behind.all.iter().enumerate() {
            for binder in &case.binders {
            for k in 0..=value {
            found.push((level, labels));
            head = *f;
            head = *f;
            head = before_the_dot(term, *of);
            home,
            home: self.home.clone(),
            I(item) => {
            if !all || (filled.1 && bytes(&broken) > 3 * bytes(&filled.0)) {
            if !begun {
            if !self.broken(cut.text, place, (left + 1, filled), &mut lines) {
            if !self.lie_below(past) {
            if !sort.private && short.contains('.') && *short != *sort.name {
            if c == ' ' && outside {
            if ends - begins > mark.len() {
            if filled && begun && outside && c == ')' && (after_a_closer || in_a_chain()) {
            if hiders == 0 {
            if let Node::Implicit(_, _, told @ true) = node {
            if let Node::Implicit(_, _, told) = node {
            if let Node::Sibling(written, whole) = self.nodes[k]
            if let Some(&Node::Path(None, a, a0, a1)) = self.nodes.get(k + 1)
            if margin + more + written.len() + tail > self.room.width {
            if more > bytes_left {
            if now + k > most || (full && k > 0) {
            if now == most || full {
            if text == "_" {
            implicit_binders: self.implicit_binders.clone(),
            implicit_binders: Vec::new(),
            in_faces: self.in_faces.clone(),
            in_faces: Vec::new(),
            in_marks.extend(
            infix: self.infix.clone(),
            infix: Vec::new(),
            instance: false,
            item: 2,
            Item::BySort(sort, _) => Some(&sort.name),
            Item::Known(_) | Item::Lost(_) => None,
            its.filter_map(|(k, it)| Some((k, it.0.items.place(name)?)))
            joints.clear();
            k = last + 1;
            labels.push(label.to_string());
            laid.lines.splice(line..=line, written);
            leads: name.starts_with(crate::atoms::HOLE),
            leads_down: starts.iter().any(|start| start.module),
            leads_down: starts.iter().any(|start| start.module),
            LeafEnd(k) => {
            leaves.written[k].0 = true;
            left_out.push(*id);
            lent: self.lent.clone(),
            lent: Vec::new(),
            let (a, b) = (a.text(name), b.text(name));
            let (at, mark) = match k {
            let (before, after) = (&line[..cut.before.0], &line[cut.before.0 + cut.shown..]);
            let (least, over) = bounds.reduce(below_both).unwrap_or_default();
            let (least, over) = l.as_ref()?.summands();
            let (mut names, mut body) = (Vec::with_capacity(case.binders.len()), args[methods + k]);
            let [zero, suc] = &**items;
            let after = if k + 1 == words.len() {
            let after = k.checked_sub(1).map(|before| leaves.roots[before]);
            let all = paths_in(&it.around).filter(|path| it.has(path, last));
            let all = self
            let as_it_is = std::mem::replace(ty, NodeId(blank.0 + 1));
            let at = |name: &str| all.binary_search_by(|it| (**it).cmp(name)).ok();
            let atom = out[from..].find(['.', crate::atoms::HOLE]);
            let begun = (self.top.iter())
            let behind = self.all_behind().map(|it| &it.0.text);
            let below_both = |(least, over): (u64, Vec<_>), (its, theirs): (u64, Vec<(_, u64)>)| {
            let bounds = on.iter().zip(at_most).filter_map(|(on, most)| {
            let call = Some(print(call, Some(most))).filter(&wanted)?;
            let constructor = |path| it.named([path, last, ""]).iter().any(|it| it.2);
            let far = (now + k, most);
            let filled = self.cut_lines_broken(laid, true);
            let firsts = asked.iter().map(|name| first_name(self.home.short(name)));
            let fixity = Fixity {
            let hiders = hiding(&way.text(name));
            let in_a_chain = || {
            let its = (behind.all.iter().enumerate().skip(from))
            let last = (k..words.len())
            let least = Level::from_summands(least, &[])?;
            let least = words.next()?.parse().ok()?;
            let levels = Some(Passes::new(own.collect()));
            let line = &laid.lines[cut.line];
            let line = fitted.of(k);
            let margin = fitted.margin(line).unwrap_or(column);
            let module = sort.name.rfind('.').map_or(0, |dot| dot + 1);
            let more = bytes_of(&written).saturating_sub(line.len() + 5);
            let more = if k == 0 { more } else { 0 };
            let mut all = (self.starts.to_vec(), self.applied.to_vec());
            let mut all = Vec::from_iter(all.map(|start| &start.text).chain(behind).cloned());
            let mut head = *id;
            let mut inner = None;
            let mut lines = Vec::new();
            let mut print = |root, cap| {
            let mut words = text.split(' ');
            let mut written: Vec<String> = (lines.iter().enumerate())
            let name = text.strip_prefix(&*self.text)?.strip_prefix('.')?;
            let node = match part {
            let Node::Numeral(digits, items) = &self.nodes[at] else {
            let ordered = Ways::in_order(all);
            let outside = quoting.is_outside(c);
            let over: Option<Vec<_>> = words.map(summand).collect();
            let own = (0..takes).map(|k| Some(Level::param(LevelParam(k), 0)));
            let own = name.strip_prefix(&sort.name[..module]).unwrap_or(name);
            let own = name.strip_prefix(&sort.name[..prefix]).unwrap_or(name);
            let part = part.get_or_insert_with(|| Term {
            let path = format!("{at}{}", &whole[library.len()..]);
            let place = (cut.before.1, cut.before.0 - cut.before.1, after.len());
            let prefix = match sort.name.strip_suffix(short) {
            let short = term.home.written(&sort.name);
            let summand = |word: &str| {
            let tail = if last + 1 == words.len() { tail } else { 0 };
            let those = std::collections::BTreeSet::from_iter(firsts.filter_map(at));
            let to = atom.map_or(out.len(), |len| from + len);
            let value: u64 = digits.parse().expect("the copier's own digits");
            let within = match self.arrow(codomain) {
            let written = &text[begins[k]..ends(last)];
            lets: self.lets.clone(),
            lets: Vec::new(),
            Level::from_summands(least, &over?).map(Some)
            Levels(ls) => {
            levels: levels.filter(Passes::all_given),
            Line(id) => {
            lines.push((margin, written.to_string()));
            lines: Vec::new(),
            listed,
            loop {
            marked_fields: self.marked_fields.clone(),
            marked_fields: Vec::new(),
            match &sort.written {
            match c {
            match k > 0 && k + 1 == all.len() {
            match self.at[a.0 as usize] {
            match term.node(id) {
            matches!(term.node(*d), Node::Var(..)).then_some((*a, *u))
            max_indent: self.room.width.saturating_sub(40),
            max_levels: 250,
            met,
            module: false,
            motives,
            N(id, ctx) => (id, ctx),
            Name(name) | Label(name) => {
            name: name.into(),
            NameOf(id) => {
            node: format!("{}.{name}", it.module).into(),
            Node::App(..) if term.elim_written(syntax, id).is_some() => {
            Node::App(..) if term.is_infix(syntax, id) => {
            Node::App(f, _) | Node::ExtApp(f, _) | Node::Proj(f, _) | Node::OutS(f) => is_x(f),
            Node::App(f, u) => {
            Node::App(f, u) if is_x(u) && !is_x(f) => {
            Node::App(f, u) if left_out(term, id, *u, syntax) => s.push(N(*f, Prec::Binder)),
            Node::Bind(..) => s.push(Line(id)),
            Node::Box([r, to, a], sides, cap) if term.let_name(syntax, id).is_some() => {
            Node::Box(head, sides, last) => {
            Node::Cap([r, to, a], tubes, u) if term.let_name(syntax, id).is_some() => {
            Node::Coe(r, to, line, u) | Node::FCoe(r, to, line, u) => s.extend([
            Node::CofAnd(a, b) => {
            Node::CofBot => s.push(T("⊥")),
            Node::CofBot if syntax == Syntax::Surface => s.push(T("0 = 1")),
            Node::CofEq(a, b) => s.extend([N(*a, Prec::Proj), T(" = "), N(*b, Prec::Proj)]),
            Node::CofOr(a, b) => {
            Node::CofSym(_, members) if syntax == Syntax::Surface && !members.is_empty() => {
            Node::CofSym(c, _) => s.extend([T("Υ "), Name(term.home.written(c))]),
            Node::CofSym(name, _) => Some(name),
            Node::CofTop => s.push(T("⊤")),
            Node::CofTop if syntax == Syntax::Surface => s.push(T("0 = 0")),
            Node::CofType => s.push(T("𝔽")),
            Node::Con(_, args) => !quiet(*id) && !args.iter().any(|a| implicit(*a)),
            Node::Con(item, args) => {
            Node::Con(Item::Known(r), args) if term.is_infix(syntax, id) => {
            Node::Cut | Node::Uncopied | Node::TooLong(_) => {}
            Node::DataTy(r, _) | Node::RecordTy(r, _) | Node::Elim(r, _) => {
            Node::DataTy(r, ls) | Node::RecordTy(r, ls) => {
            Node::Def(_, ls) | Node::DataTy(_, ls) | Node::RecordTy(_, ls) | Node::Elim(_, ls) => {
            Node::Def(it, _) | Node::PathCon(it, _) | Node::Con(it, _) => std::slice::from_ref(it),
            Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => {
            Node::Def(item, ls) | Node::PathCon(item, ls) => {
            Node::Elim(sort, ls) => s.extend([T("elim "), NameOf(id), R(sort), Levels(ls)]),
            Node::Ext(xs, a, sys) => {
            Node::Ext(xs, a, sys) if as_written(term, *sys, syntax) => {
            Node::ExtApp(head, dims) => {
            Node::ExtBody(a, b) => s.extend([
            Node::ExtLam(..)
            Node::ExtLam(..) => {
            Node::ExtLam(..) if term.is_quiet(syntax, id) => {
            Node::ExtLayer(x, b) => {
            Node::HCom(..) => self.stands_in_a_face(id),
            Node::HCom([r, to, ty], tubes, cap) if term.let_name(syntax, id).is_some() => {
            Node::HCom(head, tubes, last) | Node::Cap(head, tubes, last) => {
            Node::I0 => s.push(T("0")),
            Node::I1 => s.push(T("1")),
            Node::ILam(..) | Node::CLam(..) => {
            Node::Implicit(_, u, _) if syntax == Syntax::Core => s.push(N(*u, Prec::Binder)),
            Node::Implicit(x, u, _) => {
            Node::ImplicitPi(x, a, b) if syntax == Syntax::Surface => {
            Node::InS(a) => s.extend([T("in_s "), N(*a, Prec::Proj)]),
            Node::InS(a) | Node::OutS(a) if term.is_quiet(syntax, id) => {
            Node::IType => s.push(T("𝕀")),
            Node::Lam(..) => {
            Node::Lam(..) if let Some(body) = written_for(term, id, syntax) => {
            Node::LamP(_, body) if term.is_quiet(syntax, id) => s.push(N(*body, Prec::Binder)),
            Node::LamP(phi, body) => s.extend([
            Node::LamP(phi, body) if syntax == Syntax::Surface => {
            Node::Let(..) if let Some(u) = written_for(term, id, syntax) => {
            Node::Let(x, a, d, u) => s.extend([
            Node::Lit(text) | Node::Numeral(text, _) => s.push(T(text)),
            Node::Meta(LEFT_OUT) => s.extend([T(NOT_REACHED)]),
            Node::Meta(m) => s.extend([T("?"), Number(*m)]),
            Node::Numeral(_, two) => &two[..],
            Node::Numeral(text, _) | Node::Lit(text) | Node::TooLong(text) => text.len(),
            Node::OutS(a) => s.extend([T("out_s "), N(*a, Prec::Proj)]),
            Node::Parted(_, as_it_is) => s.push(N(*as_it_is, Prec::Binder)),
            Node::Parted(parted, _) if syntax == Syntax::Surface => {
            Node::Path(Some(x), a, a0, a1) if syntax == Syntax::Surface => s.extend([
            Node::Path(x, a, a0, a1) => {
            Node::Pi(None, a, b) => {
            Node::Pi(Some(x), a, b) | Node::ImplicitPi(ImplicitName { name: x, .. }, a, b) => s
            Node::Prf => s.push(T("*")),
            Node::PrfType(phi) => s.extend([T("["), N(*phi, Prec::Binder), T("]")]),
            Node::PrfType(phi) if syntax == Syntax::Surface => {
            Node::Proj(..) if term.opened_as(syntax, id).is_some() => {
            Node::Proj(u, _) if term.is_quiet(syntax, id) => s.push(N(*u, Prec::Binder)),
            Node::Proj(u, f) => {
            Node::Proj(u, f) if matches!(term.node(*u), Node::DataTy(_, ls) if ls.is_empty()) => {
            Node::Proj(u, f) if syntax == Syntax::Surface => {
            Node::Rec(fields) => {
            Node::Rec(fields) if syntax == Syntax::Surface && term.is_a_tuple(id) => {
            Node::RecTy(fields) => {
            Node::Sibling(written, _) => s.push(N(*written, Prec::Binder)),
            Node::SubTy(a, _, u) if term.is_quiet(syntax, id) => {
            Node::SubTy(a, phi, u) => s.extend([
            Node::Sys(faces) => {
            Node::Sys(faces) if syntax == Syntax::Surface => {
            Node::TCoe(r, to, line, _, _, u) if term.is_quiet(syntax, id) => s.extend([
            Node::TCoe(r, to, line, _, Some(ty), u) if term.let_name(syntax, id).is_some() => {
            Node::TCoe(r, to, line, indices, _, u) => {
            Node::The(a, u, _) => {
            Node::The(a, u, x) if syntax == Syntax::Surface => s.extend([
            Node::Times(parts) => {
            Node::Type(l) => s.extend([T("Type "), T(l)]),
            Node::Type(l) if l.contains(' ') => s.extend([T("Type ("), T(l), T(")")]),
            Node::Unbound(i) => s.extend([T("#"), Number(*i)]),
            Node::Univalence("vin", args)
            Node::Univalence("vproj", args)
            Node::Univalence("vproj", args) if term.is_quiet(syntax, id) && args.len() == 5 => {
            Node::Univalence(kw, args) => {
            Node::Var(_, r) => s.extend([NameOf(id), R(r)]),
            Node::Var(_, r) => Some((at.start, &*r.name)),
            Node::Var(_, r) => variables.push((*from, r.name.to_string())),
            Node::Var(_, r) if &*r.name == "_" && (syntax == Syntax::Surface || r.private) => {
            Node::Written(text) => s.push(T(text)),
            nodes,
            nodes,
            None => "_".to_string(),
            None => (own.then_some(short), Vec::new()),
            None => (Spelling::ByName, 0),
            None => (text.split(';').map(one).collect::<Option<_>>()).map(Step::Levels),
            None => args[shape.parameters..methods].to_vec(),
            None => break,
            None => cut_by_brackets(text, room).into_owned(),
            None => out.push_str(name),
            None => return true,
            None => self.written(whole),
            None => self.written_by_the_top(whole),
            None if c == '"' => self.until = Some('"'),
            None if c == '«' => self.until = Some('»'),
            None if text == ".." => Some(Step::Same),
            None if text.is_empty() => Some(Step::Levels(Vec::new())),
            noted.clear();
            noted.retain(|(_, at)| at.end <= out.len());
            Number(n) => {
            of_the_context: self.of_the_context.clone(),
            of_the_context: Vec::new(),
            Ok(at) if syntax == Syntax::Surface => match term.behind_prim[at].1 {
            open: 0,
            opened: self.opened.clone(),
            opened: Vec::new(),
            out.insert(from, crate::atoms::ESCAPE_OPEN);
            out.insert(to, crate::atoms::ESCAPE_CLOSE);
            out.push('(');
            out.push(')');
            out.push('.');
            out.push('.');
            out.push('.');
            out.push_str(&format!("@{}", r.past));
            out.push_str(mark);
            out.push_str(mark);
            out.push_str(ROOT_WORD);
            over.iter().try_fold(least, |l, (p, up)| {
            own_names: self.own_names.clone(),
            own_names: Vec::new(),
            parts.clear();
            parts.extend(todo.iter().filter_map(|next| match next {
            parts.retain(|(_, at)| at.start <= out.len());
            past.get_or_insert(hiders);
            paths.min_by(|a, b| (covered(a), Ways::rank(a)).cmp(&(covered(b), Ways::rank(b))));
            piece: 2,
            Place::First => Assoc::Left,
            plain.cap = None;
            plain.plain.is_none(),
            plain: (self.plain.as_ref()).map(|p| Box::new(p.with_numerals_written_out())),
            plain: None,
            plain_has_its_calls: false,
            plain_has_its_calls: self.plain_has_its_calls,
            Prec::Atom
            Prec::Atom
            Prec::Atom
            Prec::Binder
            Projected(name) => {
            projected_from.insert(before_the_dot(term, *of));
            quiet: self.quiet.clone(),
            quiet: Vec::new(),
            R(r) => {
            r.written,
            reference(&dotted(sort), out);
            rest
            rest.strip_prefix('.')?
            return (&self.starts, &self.applied);
            return all;
            return bare.collect();
            return begun.max_by_key(|(_, names)| *names);
            return false;
            return false;
            return false;
            return given.clone();
            return Gives { takes, levels };
            return match self.whole(id) {
            return next;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return out.into();
            return out.push_str(&mark);
            return Passes::default();
            return Prec::Op;
            return self.clone();
            return self.lay(laid, codomain, (within, "", false), (now + 1, most));
            return self;
            return Some(operator);
            return Some(Operator::named("◌×◌", Some(fixity)));
            return text;
            return true;
            return;
            root,
            root: self.root,
            roots: Vec::new(),
            s.push(End(id, from));
            s.push(LeafEnd(k));
            s.push(T("("));
            s.push(T(")"));
            s.push(Todo::Note(Note::May(crate::lines::Joint::Part)));
            s.push(Todo::Text(" "));
            scrutinee: *args.last()?,
            self.0
            self.items.place(name)
            self.line(laid, indent, lead, domain, " →");
            self.of == plain || (self.declared.binary_search_by(|it| (**it).cmp(&plain))).is_ok();
            shared
            Some('"') if c == '\\' => self.escaped = true,
            Some((at, _)) => format!("{at}{}", &whole[first.len()..]).into(),
            Some((least, over)) => (over.iter()).fold(least.to_string(), |text, (p, up)| {
            Some((own, _)) => vec![*args.get(shape.parameters + own)?],
            Some([_, fewer]) if !fewer.is_empty() => fewer,
            Some([call, print(function, self.cap), print(on, self.cap)])
            Some(_) => {}
            Some(_) if std::mem::take(&mut self.escaped) => {}
            Some(blocks) => (None, self.in_blocks(blocks, short).unwrap_or_default()),
            Some(child) => {
            Some(end) if c == end => self.until = None,
            Some(inner) => format!("({})", cut_by_brackets(inner, room - 2)),
            Some(name) => row(name).map(Step::Terms),
            Some(past) => (Spelling::Whole, past),
            Some(short) if !goes_on_as_a_helper(short) && !self.beneath.iter().any(under) => short,
            Some(Step::Levels(first)) => first.iter().flatten().all(|l| l.params_below(levels)),
            Some(write) => out.push_str(&write(name)),
            Some(written) => id = written,
            some_pass_levels,
            Spelling::As(text) | Spelling::Through(text) => Borrowed(text),
            Spelling::Behind(text, at) => Owned(format!("{text}.{}", &name[*at as usize..])),
            Spelling::ByName | Spelling::Whole | Spelling::OutOfReach(_) => Borrowed(name),
            Spelling::ByName | Spelling::Whole | Spelling::Through(_)
            Spelling::From(at) => Borrowed(&name[*at as usize..]),
            Spelling::OutOfReach(_) => Some(format!("‹out of reach {}›", written(&self.name))),
            Spelling::Used(path, _) => Borrowed(path.rsplit('.').next().unwrap_or(path)),
            starts,
            starts: starts.into(),
            std::borrow::Cow::Borrowed(text) => text,
            std::borrow::Cow::Owned(_) => {
            std::iter::repeat_with(T::default).take(n).collect()
            Step::Let(_, row) => format!("let {}", name(*row)),
            Step::Levels(_) | Step::Same => None,
            Step::Levels(levels)
            Step::Levels(levels) => Vec::from_iter(levels.iter().map(one)).join(";"),
            Step::Levels(levels) if !given.gives_terms() => {
            Step::Levels(levels) if !rest.is_empty() && levels.iter().all(closed) => {
            Step::Same => "..".to_string(),
            Step::Terms(_)
            Step::Terms(row) => format!("={}", name(*row)),
            Step::Terms(row) | Step::Let(_, row) => Some(*row),
            stopped = Some(out.len());
            stopped = Some(out.len());
            stopped: false,
            supposes_a_line: false,
            supposes_a_line: self.supposes_a_line,
            syntax, written, names, labels, noting, parting, jointing, leaves,
            T("") => T(""),
            T(text) => {
            taken,
            taken: Default::default(),
            taken: self.taken,
            taken: self.taken.clone(),
            takes: row.takes,
            term.home.escape_an_opener(out, from);
            term.node(head)
            text.strip_prefix('(')
            text: format!("{}.{name}", it.text).into(),
            texts.filter_map(|text| Some((text.to_string(), self.items.number(place(text)?))));
            those.into_iter().map(|at| all[at].clone()).collect()
            Todo::Note(note) => {
            trails: name.ends_with(crate::atoms::HOLE),
            true => !it.named([path, word, "."]).is_empty(),
            true => ")",
            true => &nothing,
            true => (&self.starts, &self.applied) == (&other.starts, &other.applied),
            true => all.by_way_of(fewer.steps()),
            true => applied.extend(may_pass.then(|| (start, it.passes.clone()))),
            true => fitted.fill(column),
            true => indent,
            true => laid.lines.push(")".to_string()),
            true => self.prefix.len(),
            true => Some(own.clone()),
            true => {}
            Tube(id) => {
            unreachable!("a product has parts");
            untold_field: false,
            untold_field: self.untold_field,
            untyped.push(*id);
            values: self.values.clone(),
            values: Vec::new(),
            Ways::rank(&a).cmp(&Ways::rank(&b))
            whole.len() == parent.len() + 1 + child.len()
            whole: true,
            wider_faces: self.wider_faces.clone(),
            wider_faces: Vec::new(),
            width: self.room.width,
            words[k].width = ends(k) - begins[k] + after + if k == 0 { more } else { 0 };
            write(names, own, out);
            write(names, own, out);
            written.last_mut().expect("a line").push_str(after);
            written: Vec::new(),
            {
            {
            {
            {
            {
            {
            {
            | Node::App(..)
            | Node::InS(_)
            | Node::Lam(..)
            | Node::LamP(..)
            | Node::Let(..) => true,
            | Node::OutS(_)
            | Node::PathCon(..)
            | Node::SubTy(..)
            |(child, library): &(String, String)| library == name && first_name(child) == self.of;
            || (!term.is_quiet(syntax, *id) && term.opened_as(syntax, *id).is_none());
            || args.len() != methods + shape.cases.len() + shape.indices + 1
            || matches!(term.node(*ty), Node::Written(it) if &**it == "_"))
            || matches!(term.node(id), Node::Cut | Node::Uncopied)
            || self.ways.blocks.as_ref().is_some_and(in_a_block)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            }));
            }),
            }),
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
            };
            };
            };
            };
            };
        ![all, fewest].iter().any(|it| it.iter().skip(1).any(a_let))
        !self.a_block_takes(first_name(&start.text))
        !self.applied.is_empty() || self.behind.iter().any(|it| it.some_pass_levels)
        !self.instance && &*self.name == "_"
        !self.steps().iter().any(lacks)
        "" => mark.into(),
        && !term.nodes.iter().any(left_out)
        && !text.contains(NOT_REACHED)
        && !text.ends_with(crate::print::CUT_MARKER)
        && let Some(lines) = shape.all_filled((0, 0))
        && let Some(written) = written_for(term, id, syntax)
        && matches!(term.node(u), Node::Implicit(x, _, told) if *told || x.has_no_name())
        && term.opened_as(Syntax::Surface, id).is_none()
        &'s self,
        &'s self,
        &'t self,
        &mut leaves,
        &rest[..rest.partition_point(|it| it.0 == name)]
        &self,
        &self,
        &self,
        &self.applied[from..upto]
        &self.home
        &self.nodes[id.0 as usize]
        &self.paths
        &self.starts[from..upto]
        &short[own.map_or(0, |it| it.down_to(short).last().map_or(0, |it| it.len()))..]
        &term,
        '(' => ')',
        '{' => '}',
        '⦃' => '⦄',
        (!gone.is_empty()).then(|| Ways {
        (!it.all.is_empty()).then(|| it.into())
        (!its.leads && !its.trails) || its.fixity.is_some_and(|f| f.level > TIMES_LEVEL)
        (&self.text, &self.module, &self.passes) == (&other.text, &other.module, &other.passes)
        (0..items.places())
        (0..self.items.places()).any(is)
        (0..self.roots.len())
        (["", "."].iter()).any(|dot| !self.named([path, name, dot]).is_empty())
        (all.filter_map(|it| it.0.strip_suffix('.'))).filter(|it| !it.contains('.'))
        (all.take_while(move |it| it.1 == library)).map(|it| &*it.0)
        (at == path).then_some(library)
        (behind.and_then(|it| it.strip_prefix(label)))
        (best.lines, best.whole) = (lines, true);
        (broken, all)
        (bytes_of(&written) <= self.room.bytes).then_some(written)
        (Chain(before + own), anew)
        (column, more, tail): (usize, usize, usize),
        (crate::atoms::canonical(next) == name).then(|| &rest[next.len()..])
        (false, false) => (Todo::Text("{"), Todo::CloseBrace),
        (false, true) => (Todo::Text("{ "), Todo::CloseBrace),
        (fewer > 1).then_some((below, fewer))
        (from, to): (usize, usize),
        (had == all.len() || !all.is_empty()).then_some(all)
        (id, anew)
        (indent, lead, goes_on): (usize, &str, bool),
        (its.take_while(move |it| it.0 == id)).map(|(_, k, mark)| (*k as usize, mark))
        (matches!(term.node(head), Node::Meta(m) if *m != LEFT_OUT)
        (most, filled): (usize, bool),
        (most, wanted): (usize, impl Fn(&R) -> bool + 't),
        (now, most): (usize, usize),
        (own.zip(operator_written(term, operand, syntax)))
        (past, folder)
        (paths.is_sorted_by_key(|it| &it.0)).then(|| AtTheTop::over(paths))
        (self.at((takes, 0), &given) == *wanted).then_some(given)
        (self.behind, self.firsts) = (Unlisted::of(all), Default::default());
        (self.blocks.iter()).any(|it| !it.named(["", name, "."]).is_empty())
        (self.blocks.iter()).any(|it| self.paths_around().any(|path| has(it, path)))
        (self.blocks.iter_mut()).for_each(|it| it.around = path.into());
        (self.cases.iter().enumerate()).filter(move |(k, _)| own.is_none_or(|own| own.contains(k)))
        (self.children.iter()).filter(|(child, _)| first_name(child) == self.of)
        (self.marked_fields, self.untold_field) = (fields, untold);
        (self.plain_has_its_calls, self.supposes_a_line) = (!calls, used);
        (self.top.get(self.top.partition_point(before))).is_some_and(|(at, _)| below(at))
        (self.top.of(name).next().is_some() || self.children.iter().any(is_own))
        (self.values, self.lent) = (values, lent);
        (self.ways.covered.binary_search_by(|c| (**c).cmp(last))).is_ok()
        (Some(_), Syntax::Surface) => Leaves::of(term),
        (starts, applied)
        (std::iter::once(path.len()).chain(dots))
        (text.split('.').count(), text.chars().count(), text)
        (true, _) => (Todo::Text("⦃"), Todo::Text("⦄")),
        (word, anew) = word.then(label);
        )
        )
        )
        )
        );
        );
        );
        ..sort.clone()
        .collect()
        .collect();
        .collect();
        .filter(|(dot, _)| !goes_on_as_a_helper(&whole[dot + 1..]))
        .filter(|(id, _)| matches!(term.node(**id), Node::Var(..)))
        .filter_map(|(id, at)| match &term.nodes[id.0 as usize] {
        .filter_map(|(k, base)| Some((k, (*base)?)))
        .into_iter()
        .map(|(_, name)| name.to_string())
        .map(|(dot, _)| &whole[..dot])
        .map(|(id, at)| (*id, at.start))
        .max_by_key(|(_, base)| kept(*base).count())?;
        .then_some((x, *ty, *value, *body))
        // (a line that is cut for width alone may yet be broken: then nothing of it is left out)
        // (a long chain closes more brackets than a line has room for: they go on, on a line of their own)
        // (a pair has its own parentheses)
        // (a row of a qualifier's own module has a start of its own too, of the same text)
        // (a run of binders or arguments is written without a look at the cap: cut back to it)
        // (a run with too many lines is thrown away: it only has to end)
        // (a whole path: behind `package.` where a nearer name hides its first segment)
        // (After anything else in a run of terms the surface language reads a system as a boundary of what stands before it. So a
        // (Also where they do fit by their shapes, and take more than three times the bytes so: a nest of some dozens stands each item further in, and most of it is blanks.)
        // (asked of each node that is come to: what is written for a node may be in operator form though the node is not)
        // (Brackets that the text leaves open lie one inside the other. Those that are still written are closed, behind a mark.)
        // (deeper in, less fits; further on, with a bracket closed, more may)
        // (each step leads into a dependency, and those make no cycle)
        // (from the bottom, so that the numbers of the lines above stay)
        // (however far in it stands, a line keeps room for some words)
        // (Not through the module's own name, for an own item or an item of a module beneath: a path is read as the module's own only from the roots.)
        // (of several, the best that no longer mount covers)
        // (the brackets that are open may all be closed on this line, as far as a line keeps room for them)
        // (the last line but for those that hold closing brackets alone)
        // (the last node that is no longer written, and where its text ends)
        // (The surface language reads a constructor behind its data type, however the type is written there: `N.c`, `Q.N.c`,
        // (what is left is in order)
        // (what stands in one bracket from end to end; or, of a part that was cut short, behind its opening bracket, which nothing closes)
        // (what the text is, is not known: it may be an application, an operator applied, a λ)
        // (whether a bracket that the text leaves open was emptied: what is open inside it is then gone with the rest)
        // (with brackets left open it comes out longer than reckoned, so it is measured)
        // `)` behind another is a word too, with no space before it (`glued`): a deep nest ends in more of them than a line holds. So is one in a long chain of projections.
        // `lib.M.N.c`. The two are of one module, so the constructor's own name is what follows the prefix
        // a capped display: past the cap nothing more is written, and a numeral or a native literal, or the mark for one, is written whole or
        // not at all, since the first digits of a number read as another number
        // system that is no such boundary stands in parentheses wherever it does not start a run: as an argument, after a `×`.)
        // that stands before the type's.)
        // The words: what stands between the spaces that lie in no string or escaped name. Each with the byte at which it begins. Where the text is filled, a
        ["V", "vin", "vproj"]
        _ => "{",
        _ => ']',
        _ => Leaves::none(),
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => Prec::App,
        _ => Prec::App,
        _ => Prec::Binder,
        _ => return false,
        a_part: false,
        after_a_part = matches!(piece, crate::atoms::Piece::Atom(_));
        alike
        all.but_behind(behind)
        all.filter_map(|step| match step {
        all.iter().filter(|it| self.holds_here(&it.0))
        all.iter().filter(|it| self.holds_here(it))
        all.retain(|it| !it.contains('.') || free(it));
        all.sort_by(|a, b| a.module.cmp(&b.module));
        any || marks != self.quiet.len() + self.infix.len() + self.opened.len()
        App(a, b),
        Applied(a),
        applied.dedup();
        applied.sort_by(|(a, _), (b, _)| {
        applied.sort_by(|a, b| (&a.0.node, &a.0.text).cmp(&(&b.0.node, &b.0.text)));
        args.reverse();
        As(a),
        assert!(
        at,
        at.ok().map(|at| term.of_the_context[at].1)
        at: vec![None; term.nodes.len()],
        at[id.0 as usize] = Some((range.start, range.end));
        AtTheTop { paths, by_library }
        AtTheTop::over(paths.into())
        Behind(a, b),
        below.iter().all(shows).then_some(())?;
        best = next;
        best.map_or(whole.into(), Into::into)
        Bind(a, b),
        blocks.is_some_and(|it| short.len() < name.len() && self.in_blocks(it, short).is_none())
        Box(a, b, c),
        Box<[NodeId]>,
        broken.sort_by_key(|(line, _)| std::cmp::Reverse(*line));
        by_library.sort_by_key(|&at| &paths[at].1);
        ByName,
        BySort(a, b),
        Cap(a, b, c),
        carried
        carried.home.ways = Ways {
        chain.push((id, f));
        CLam(a, b),
        CloseBrace, End, FieldLabel, Item as I, Label, LeafEnd, Levels, Line, Name, NameOf,
        Coe(a, b, c, d),
        CofAnd(a, b),
        CofBot,
        CofEq(a, b),
        CofOr(a, b),
        CofSym(a, b),
        CofTop,
        CofType,
        Con(a, b),
        covered.sort();
        Cut,
        DataTy(a, b),
        Def(a, b),
        Dimension,
        Elim(a, b),
        Ext(a, b, c),
        ExtApp(a, b),
        ExtBody(a, b),
        ExtLam(a, b),
        ExtLayer(a, b),
        f.debug_tuple("Term")
        false
        false => ls,
        FCoe(a, b, c, d),
        Field(a),
        fields: Vec<(NodeId, u32, Ref)>,
        fn cells<T: Default>(n: usize) -> Box<[T]> {
        for (_, begins, ends, closes) in groups.iter().filter(|group| group.0 == keep + 1) {
        for (at, c) in text.char_indices() {
        for (k, case) in shape.written_cases() {
        for (k, part) in parts.into_iter().enumerate() {
        for (line, written) in broken {
        for (name, a) in parts {
        for at in 0..self.nodes.len() {
        for cut in &order {
        for end in (path.match_indices('.').map(|(dot, _)| dot)).chain([path.len()]) {
        for k in 0..self.nodes.len() {
        for k in 0..words.len() {
        for k in leaves.cut_short(shown) {
        for k in nodes {
        for node in &mut self.nodes[from..=last.0 as usize] {
        for node in &mut term.nodes {
        for way in ways {
        for_it.map(|start| &*start.text).chain(own)
        format!("{}.{}", self.module, self.rest)
        found
        found.dedup();
        found.into_iter().map(|(_, name)| name).collect::<Vec<_>>()
        found.retain(|(_, name)| met.insert(name.clone()));
        found.sort();
        found.sort();
        From(a),
        given_up[*depth] += (to - from).saturating_sub(mark.len());
        Gives {
        Gives { takes, levels }
        HCom(a, b, c),
        hidden: &dyn Fn(&str) -> usize,
        hidden: &dyn Fn(&str) -> usize,
        Hypothesis(a),
        I0,
        I1,
        id = before_the_dot(term, *u);
        id = written;
        id = written;
        id = written_for(term, id, syntax)?;
        id: NodeId,
        if !changed {
        if !closers.is_empty() && !out.ends_with(mark) {
        if !cut {
        if !labels.is_empty()
        if !laid.cut.is_empty() {
        if !matches!(self.node(head), Node::Elim(..))
        if !self.broken(whole, (0, lead, tail), (self.room.lines, true), &mut lines) {
        if after_a_part {
        if all {
        if at + 1 + mark.len() > room {
        if fitted.failed() {
        if given.is_same() {
        if has(&all) || !(has(self) || has(given)) {
        if in_parentheses {
        if in_parentheses {
        if let (Some((from, _)), true) = (shape.at[id.0 as usize], by_its_label) {
        if let Node::Let(_, ty, ..) = &mut term.nodes[id.0 as usize] {
        if let Node::Proj(of, _) = term.node(*id)
        if let Node::Times(parts) = term.node(id)
        if let Node::TooLong(mark) = term.node(id) {
        if let Ok(k) = leaves.roots.binary_search(&id) {
        if let Some((domain, codomain)) = self.arrow(id) {
        if let Some(joints) = joints.as_deref_mut() {
        if let Some(mark) = r.mark(names, &term.home.mounts) {
        if let Some(noted) = noted {
        if let Some(noted) = noted.as_deref_mut() {
        if let Some(operator) = term.operator(syntax, id) {
        if let Some(parts) = parts {
        if let Some(parts) = parts.as_deref_mut() {
        if let Some(plain) = &mut self.plain {
        if more.is_empty() {
        if next.lines.len() > room.lines || bytes_of(&next.lines) > room.bytes {
        if out.len() <= room {
        if paren {
        if paren {
        if parts.is_some() {
        if passes.is_same() {
        if path.contains(crate::atoms::ESCAPE_OPEN) {
        if place == Place::Between || (!operand.leads && !operand.trails) {
        if quoting.until.is_none() && at + 1 + mark.len() + closing <= room {
        if r.past > 0 && r.written == Spelling::ByName {
        if r.rooted && syntax == Syntax::Surface && whole {
        if s.len() > before {
        if self.is_same() {
        if self.opens_syntax(&out[from..]) {
        if self.top.is_empty() {
        if self.top.is_empty() {
        if self.ways.starts.is_empty() && self.ways.behind.is_none() {
        if syntax != Syntax::Surface {
        if syntax != Syntax::Surface {
        if syntax != Syntax::Surface {
        if syntax != Syntax::Surface {
        if syntax == Syntax::Surface {
        if term
        if term.is_infix(syntax, id) {
        if text.len() - given_up[keep + 1] > room {
        ILam(a, b),
        Implicit(a, b, c),
        ImplicitName {
        ImplicitPi(a, b, c),
        in_marks.extend(marks.map(|mark| (from, mark)));
        in_marks: once(in_marks),
        InS(a),
        Item::BySort(sort, name) => {
        Item::BySort(sort, name) if syntax == Syntax::Surface => {
        Item::Known(r) => reference(r, out),
        Item::Known(r) | Item::BySort(r, _) => r.mark(names, &term.home.mounts),
        Item::Lost(_) => None,
        Item::Lost(text) => out.push_str(text),
        its.level > own.level || (its == own && own.assoc == side && infix(self) && infix(operand))
        IType,
        jointing,
        kept => format!("{kept} {mark}{closers}").into(),
        kept if kept.ends_with(['(', '{', '⦃', '[']) => format!("{kept}{mark}{closers}").into(),
        Known(a),
        labels,
        labels,
        labels.reverse();
        laid
        laid.closed = Some(laid.lines.len() - 1);
        laid.cut.clear();
        laid.lines
        laid.open += 1;
        laid.open -= 1;
        laid.whole &= all;
        laid.whole = false;
        laid: &mut Laid,
        Lam(a, b),
        LamP(a, b),
        lay_out_once(
        Leaves {
        Leaves { roots, written }
        leaves.written.fill((false, None));
        Left,
        lent: Vec<std::sync::Arc<str>>,
        let (all, fewest) = (self.steps(), self.fewest());
        let (all, taken): (_, Option<Vec<_>>) = (Ways::new(Wire::take(from)?), Wire::take(from)?);
        let (at, library) = self[..self.partition_point(|(at, _)| **at <= *path)].last()?;
        let (before, first) = match first {
        let (before, last) = match given.steps() {
        let (below, _) = self.whole(&self.written_by_the_top(whole))?;
        let (blocks, short) = (self.ways.blocks.as_ref(), self.short(name));
        let (child, _) = self.own().find(|(_, library)| *library == name)?;
        let (from, to) = self.at[id.0 as usize].filter(|(_, to)| *to != CUT_WITHIN)?;
        let (id, ctx) = match next {
        let (it, may_pass) = &self.all[k];
        let (k, place) = places().next()?;
        let (last, end) = if !shown.range(value..=body).any(|(id, _)| is_x(id)) {
        let (met, listed) = (
        let (module, name) = node.rsplit_once('.')?;
        let (mut args, mut head) = (Vec::new(), id);
        let (mut broken, mut all) = self.cut_lines_broken(laid, false);
        let (mut depth, mut quoting, mut open) = (0u32, Quoting::default(), Vec::new());
        let (mut folder, mut past) = ("", "");
        let (mut glued, mut after_a_closer) = (Vec::new(), false);
        let (mut head, mut labels) = (*id, Vec::new());
        let (mut out, mut from) = (String::new(), 0);
        let (mut roots, mut todo) = (Vec::new(), vec![term.root]);
        let (mut words, mut begins): (Vec<Word>, Vec<usize>) = Default::default();
        let (names, around) = (names.into(), "".into());
        let (next, cut) = again(&written, &mut leaves);
        let (Node::Pi(_, _, b) | Node::ImplicitPi(_, _, b)) = self.term.node(id) else {
        let (noting, parting) = (noted.as_deref_mut(), parts.as_deref_mut());
        let (one, many) = match self.ways.blocks.as_ref().filter(|_| own) {
        let (own, fewer) = text.split_once("\n>\n").unwrap_or((text, ""));
        let (shared, below) = down.split_at(down.partition_point(|it| self.around.starts_with(it)));
        let (Some(of_ty), Some(of_value)) = (laid_out.get(&ty), laid_out.get(&value)) else {
        let (Some(own), Some(its)) = (self.fixity, operand.fixity) else {
        let (starts, applied) = behind.listed.get_or_init(|| {
        let (takes, levels) = text.split_once(':')?;
        let (text, items) = (&self.text, &self.items);
        let [on, at_most] = [self, wanted].map(|it| match it.steps() {
        let a_let = |it: &Step| matches!(it, Step::Let(..));
        let above = (name.rmatch_indices('.'))
        let address = |it: &Ways| it.behind.as_ref().map(std::sync::Arc::as_ptr);
        let alike = match address(self) == address(other) {
        let all = !next.stopped;
        let all = all.map_or_else(|| self.listed_at_levels_to(node), |it| &it.1);
        let all = all.map_or_else(|| self.listed_to(node), |it| &it.0);
        let all = behind.met[k].get_or_init(|| cells(behind.all[k].0.items.places().div_ceil(64)));
        let all = broken.len() == order.len();
        let all = self.0.iter().flat_map(|it| it.iter().flatten());
        let all = self.at_a_node_behind(node);
        let all = self.at_a_node_behind(node);
        let all = self.blocks.iter().flat_map(|it| &*it.names);
        let all = self.by_library[from..].iter().map(|&at| &self[at]);
        let all = self.firsts.0.get_or_init(|| {
        let all = self.own_steps_at(takes, given);
        let all = self.ways.taken.as_deref().unwrap_or_default();
        let all = Ways {
        let anew = self.0 > 0 && self.0 + own > LONGEST_CHAIN;
        let anew;
        let asked = Vec::from_iter(sorts.chain(symbols));
        let at = self
        let at = self
        let at = self.elims.binary_search_by_key(&id, |(id, _)| *id).ok()?;
        let at = self.fixities.binary_search_by(|(o, _)| (**o).cmp(name));
        let at = self.infix.binary_search_by_key(&id, |(node, _)| *node);
        let at = self.lets.binary_search_by_key(&id, |(id, _)| *id).ok()?;
        let at = self.opened.binary_search_by_key(&id, |(node, _)| *node);
        let at = term.of_the_context.binary_search_by_key(&id, |(id, _)| *id);
        let at = |l: &Option<Level>| {
        let at = |own: &Passes| match own.levels().iter().flatten().all(|l| l.params_below(0)) {
        let at_it = (self.ways.to(name).filter(|start| !start.module))
        let bare = (self.bare(name)).map(|it| Spelling::From((name.len() - it.len()) as u32));
        let before = if anew { 0 } else { self.0 };
        let before = |(at, _): &(String, String)| at.bytes().lt(path.bytes().chain(*b"."));
        let begins = |name: &&str| (all.binary_search_by(|it| first_name(it).cmp(name))).is_ok();
        let behind = (self.all_behind()).filter(|it| !hidden(first_name(&it.0.text)));
        let behind = (self.all_behind()).map(|(it, may)| (it.clone(), *may && closed(&it.passes)));
        let behind = behind.collect();
        let behind = name.strip_prefix(head).and_then(|it| it.strip_prefix('.'));
        let behind = self.all_behind().cloned().collect();
        let behind = self.all_behind().cloned().collect();
        let behind = self.behind.as_ref()?;
        let behind = |path: &str| first_name(&short[path.len()..]);
        let below = |at: &str| at.strip_prefix(path).is_some_and(|it| it.starts_with('.'));
        let beneath = match name.starts_with(&*self.prefix) {
        let best =
        let blank = NodeId(term.nodes.len() as u32);
        let bracket = match laid.closed == Some(last) {
        let by_its_label = matches!(term.node(*id), Node::Rec(_))
        let by_library = by_library.into();
        let by_name = self.top.of(library).next().is_none().then_some(library);
        let by_name = || (!self.hide(first_name(path))).then(|| path.to_string());
        let bytes = |broken: &[(usize, Vec<String>)]| -> usize {
        let cases = self.elims.iter().flat_map(|it| &it.1.cases);
        let closed = gives.levels().iter().flatten().all(|l| l.params_below(0));
        let closed = |it: &Passes| it.levels().iter().flatten().all(|l| l.params_below(0));
        let closed = |l: &Option<Level>| l.as_ref().is_some_and(|l| l.params_below(0));
        let closers = |line: &String| line.bytes().all(|b| b == b')');
        let closers: String = (groups.iter().rev())
        let closing: usize = open.iter().map(|c| c.len_utf8()).sum();
        let cof = || match prim() {
        let column = match goes_on {
        let covered = |path: &str| self.meant(path).as_deref() != Some(whole);
        let declares = |it: &&str| it.is_empty() || self.has(it, first_name(&short[it.len()..]));
        let domain = self.text[self.start(id)?..self.start(*b)?].strip_suffix(ARROW)?;
        let dot = |it: &&str| if Some(it) == down.last() { "" } else { "." };
        let dots = path.rmatch_indices('.').map(|(dot, _)| dot);
        let down = self.down_to(short);
        let ends = |k: usize| (begins.get(k + 1)).map_or(text.len(), |next| next - space_after(k));
        let fewer = (names(whole) + 1).checked_sub(names(&below))?;
        let fewer = (self.0.iter().flat_map(|it| &it[1])).map(step);
        let fewer = fewest(self).own_steps_at(takes, &fewest(given));
        let fewest = |it: &Passes| Passes::by(it.fewest().to_vec());
        let first = first_name(whole);
        let first = first_name(whole);
        let first = first_name(whole);
        let first = self.notes.partition_point(|(at, _)| *at < from);
        let for_it = self.ways.to(name).filter(|start| !start.module);
        let found =
        let free = |it: &&&str| !paths_in(&self.around).any(|near| hides(near, it));
        let free = |it: &str| (self.ways.covered.binary_search_by(|c| (**c).cmp(it))).is_err();
        let from = (self.by_library).partition_point(|&at| *self[at].1 < *library);
        let from = (self.for_themselves).partition_point(|(_, library)| **library < *plain);
        let from = (text.as_ptr() as usize).wrapping_sub(self.text.as_ptr() as usize);
        let from = after.map_or(0, |after| after.0 as usize + 1);
        let from = behind.all.partition_point(|it| *it.0.module < *module);
        let from = out.len() + usize::from(paren);
        let from = out.len();
        let from = self.applied.partition_point(|it| *it.0.node < *node);
        let from = self.marked_fields.partition_point(|it| it.0 < id);
        let from = self.starts.partition_point(|start| *start.node < *node);
        let full = laid.lines.len() > self.room.lines;
        let further = |whole: &String| {
        let given = match *given == Passes::wanting() {
        let given = Passes::new((0..takes).map(one).collect());
        let gives = self.gives.levels.as_ref()?;
        let gone = std::collections::BTreeSet::from_iter(names.filter(begins));
        let had = all.len();
        let has = |it: &Blocks, path: &str| match alone || path.is_empty() {
        let has = |it: &Passes| it.fewest().len() < it.steps().len();
        let has_levels = |id: &NodeId| match self.node(*id) {
        let has_none = |(id, _): &(NodeId, Operator)| {
        let hides = |near: &str, it: &str| near.len() > it.len() && self.takes(near, behind(it));
        let hiding = |text: &str| match first_name(text) {
        let implicit = |id: &NodeId| matches!(self.node(*id), Node::Implicit(..));
        let implicit = |id: NodeId| matches!(self.node(id), Node::Implicit(..));
        let in_a_block = |it: &Blocks| {
        let in_parentheses = r.a_part && syntax == Syntax::Surface;
        let infix = self.infix.iter().copied().filter(whole).collect();
        let infix = |o: Operator| o.leads && o.trails;
        let inner = in_one_bracket(text).filter(|_| text.len() > room);
        let inner = inner.or_else(|| {
        let is = |k| self.items.number(k) == number && self.items.name(k).is_some();
        let is = |whole: &str| {
        let is_own =
        let is_x = |id: &NodeId| matches!(term.node(*id), Node::Var(_, named) if named.name == *x);
        let it = Unlisted {
        let items = self.nodes.iter().flat_map(|node| match node {
        let its = its.take_while(|(_, library)| !near && *library == plain);
        let its = self.for_themselves[from..].iter();
        let its = self.marked_fields[from..].iter();
        let itself = |(k, l): (u32, &Option<Level>)| *l == Some(Level::param(LevelParam(k), 0));
        let jointing = joints.as_deref_mut();
        let lacks = |step: &Step| matches!(step, Step::Levels(levels) if levels.contains(&None));
        let last = (laid.lines.iter().rposition(|line| !closers(line))).unwrap_or(0);
        let last = laid.lines.len() - 1;
        let last = name.rsplit('.').next().unwrap_or(name);
        let left = || all.iter().filter(|it| !gone.contains(first_name(it)));
        let levels = levels.then(|| passes.clone());
        let levels = match levels {
        let levels = passes.is_empty() || (passes.all_given() && !passes.levels().is_empty());
        let levels = self.levels.as_ref().and_then(at);
        let levels = self.levels.as_ref().map_or("=".to_string(), text);
        let library = first_name(whole);
        let live = |start: &&Start| !hidden(first_name(&start.text));
        let mark = fewer.peek().map(|_| ">".to_string());
        let marks = self.quiet.len() + self.infix.len() + self.opened.len();
        let marks = written
        let methods = shape.parameters + shape.motives;
        let motives = match &shape.alone {
        let mut all = blocks.own(short)?;
        let mut any = false;
        let mut begun = false;
        let mut broken: Vec<(usize, Vec<String>)> = Vec::new();
        let mut by_library = Vec::from_iter(0..paths.len());
        let mut bytes_left = self.room.bytes.saturating_sub(bytes_of(&laid.lines));
        let mut carried = self.clone();
        let mut cases = Vec::with_capacity(shape.cases.len());
        let mut changed = false;
        let mut emptied_an_open_one = false;
        let mut end = stopped.unwrap_or(usize::MAX).min(cap).min(out.len());
        let mut fewer = fewer.peekable();
        let mut fitted = Lines::new(&words, style, antt_terms::StackBudget::UNLIMITED);
        let mut found = Vec::from_iter(found);
        let mut from = self.start(id)?;
        let mut head = *value;
        let mut k = 0;
        let mut laid = Laid {
        let mut left = self.room.lines.saturating_sub(laid.lines.len());
        let mut lines = Vec::new();
        let mut met = std::collections::BTreeSet::new();
        let mut met = std::collections::BTreeSet::new();
        let mut named = self.paths_around().filter(|it| !it.is_empty());
        let mut nodes = self.nodes.clone();
        let mut notes = self.notes[first..]
        let mut order: Vec<&CutLine> = laid.cut.iter().collect();
        let mut out = Vec::with_capacity(parts.len());
        let mut part: Option<Term> = None;
        let mut past = None;
        let mut paths = Vec::from_iter(all);
        let mut quiet = std::mem::take(&mut self.quiet);
        let mut term = self.clone();
        let mut term = self.with_every_implicit_written();
        let mut term = self.with_every_implicit_written();
        let mut ways: Vec<Spelling> = at_it.chain(bare).chain(above).collect();
        let name = &*crate::atoms::canonical(name);
        let name = crate::atoms::canonical(name);
        let name = parts.concat();
        let names = |path: &str| path.split('.').count();
        let near =
        let needs_its_type = |id: u32| match term.node(NodeId(id)) {
        let next = first_name(rest);
        let next = shape.as_far_as(far);
        let Node::Let(x, ty, value, body) = term.node(id) else {
        let Node::Times(all) = self.term.node(id) else {
        let Node::Times(parts) = self.term.node(id) else {
        let none = [Step::Levels(Vec::new())];
        let nothing = Passes::default();
        let one = |k: u32| {
        let one = |l: &Option<antt_terms::level::Level>| match l.as_ref().map(|l| l.summands()) {
        let one = |text: &str| {
        let open = |(begun, end): &(bool, Option<usize>)| *begun && end.is_none_or(|end| end > len);
        let own = (self.ways.blocks.as_ref()).filter(|_| short.len() < name.len());
        let own = 1 + label.len();
        let own = self.alone.as_ref().map(|(_, own)| own);
        let own = self.bare(name);
        let own = short.len() < name.len()
        let paren = prec(term, id, syntax) < ctx;
        let passed = gives.levels().len();
        let path = &*crate::atoms::canonical(path);
        let paths = (self.top.of(&plain)).map(|at| format!("{at}{}", &whole[first.len()..]));
        let paths = std::sync::Arc::<[(String, String)]>::take(from)?;
        let place = |text: &str| {
        let places = || {
        let plain = crate::atoms::canonical(first);
        let plain = crate::atoms::canonical(first);
        let prim = || match term.behind_prim.binary_search_by_key(&id, |(id, _)| *id) {
        let quiet = |id: NodeId| self.quiet.binary_search(&id).is_ok();
        let rest = &self.names[self.names.partition_point(|it| it.0 < name)..];
        let rest = if k == 0 {
        let room = self.room.width.saturating_sub(taken).max(40);
        let sep = |k: usize, between: &'static str| T(if k == 0 { "" } else { between });
        let shape = &*self.elims[at].1;
        let short = self.short(name);
        let short = self.short(name);
        let shown = match inner {
        let shown = text.len() - crate::print::CUT_MARKER.len() - 1;
        let shows = |it: &&str| self.named([it, behind(it), dot(it)]).iter().any(|it| it.1);
        let side = match place {
        let Some((first, rest)) = self.steps().split_first() else {
        let Some((from, _)) = at else { continue };
        let Some((from, _)) = shape.at[id.0 as usize] else {
        let Some((x, ty, value, body)) = of_a_blank(*id) else {
        let Some(behind) = &self.behind else {
        let Some(name) = it.items.name(place) else {
        let Some(parts) = self.product(id) else {
        let some_pass_levels = all.iter().any(|it| it.1 && !it.0.passes.is_empty());
        let sorts = (items.chain(cases.map(|it| &it.constructor))).filter_map(|it| match it {
        let space_after = |k: usize| usize::from(!glued.get(k + 1).is_some_and(|glued| *glued));
        let start = Start {
        let starts = asked.iter().flat_map(|name| ways.to(name));
        let starts: std::sync::Arc<[Start]> = self.starts.iter().filter(live).cloned().collect();
        let step = |step: &Step| match step {
        let step = |text: &str| match text.strip_prefix('=') {
        let steps = Vec::from_iter(steps);
        let steps = |text: &str| text.lines().map(step).collect::<Option<Vec<_>>>();
        let style = Style {
        let symbols = self.nodes.iter().filter_map(|node| match node {
        let taken = indent + lead.len() + after.len() + (laid.open + 1).min(FOR_CLOSERS);
        let taken = taken.map(Into::into);
        let taken = ways.taken.as_ref().map(|all| {
        let taken = |first: &str| all.binary_search_by(|it| (**it).cmp(first)).is_ok();
        let takes = if closed { 0 } else { self.gives.takes };
        let takes = takes.parse().ok()?;
        let text = &self.text[from..to];
        let text = |it: &Passes| it.text(&|_| String::new()).replace(' ', ",");
        let told = |at: &str, library: &str, rest: &str| {
        let under = |b: &std::sync::Arc<str>| {
        let upto = from + self.applied[from..].partition_point(|it| *it.0.node == *node);
        let upto = from + self.starts[from..].partition_point(|start| *start.node == *node);
        let wanted = Passes::new(levels.get(..passed)?.iter().cloned().map(Some).collect());
        let ways = &self.home.ways;
        let whole = (0, self.text.len());
        let whole = (self.whole(path)).map_or(path.to_string(), |(whole, _)| whole);
        let whole = match term.node(id) {
        let whole = matches!(
        let whole = |(id, _): &(NodeId, Operator)| match self.node(*id) {
        let with_it: Vec<NodeId> = (shown.range(..=last).rev())
        let within = indent + lead.chars().count();
        let within = |id: NodeId| after.is_none_or(|after| after < id) && id <= last;
        let word = String::take(from)?;
        let written = vec![(false, None); roots.len()];
        let written = |name: &str| match (names, mounts.in_a_mark(name)) {
        let written: Vec<String> = (lines.iter())
        Let(a, b, c, d),
        lines.len() <= most
        lines: &mut Vec<(usize, String)>,
        lines: best.lines,
        Lit(a),
        Lost(a),
        match !it.passes.is_empty() && it.items.takes(place, &it.passes) {
        match &self.written {
        match (&nodes[a.0 as usize], &nodes[b.0 as usize]) {
        match c {
        match c {
        match c {
        match c {
        match fewer.all_given() && fewer.steps().len() < all.steps().len() {
        match filled {
        match its.min_by_key(|(at, _)| Ways::rank(at)) {
        match laid.lines[last].len() + bracket.len() > self.room.width {
        match name.strip_prefix(&*self.prefix) {
        match node {
        match past {
        match piece {
        match self {
        match self.0.as_deref() {
        match self.node(id) {
        match self.only_a_child(first) {
        match self.steps() {
        match self.steps() {
        match self.steps().first() {
        match self.text() {
        match self.until {
        match shown.len() == text.len() {
        match term.node(id) {
        match w {
        match written_for(term, id, syntax) {
        matches!(self, Spelling::OutOfReach(_))
        matches!(self.node(id), Node::Rec(fields) if is_a_tuple(fields))
        matches!(self.steps().last(), Some(Step::Terms(_) | Step::Let(..)))
        Meta(a),
        more.extend(self.starts.iter().cloned());
        mut self,
        mut self,
        name: &str,
        name: &str,
        name: &str,
        named.any(|path| self.blocks.iter().any(|it| it.takes(path, word)))
        names,
        names,
        names.extend(self.blocks.iter().flat_map(|it| &*it.names).cloned());
        names.sort();
        Node as N, Number, Projected, Ref as R, Text as T, Tube,
        node: &str,
        Node::App(f, u) => Some((f, u)),
        Node::App(f, u) if left_out(term, id, *u, syntax) => Some(*f),
        Node::Box(..) if term.is_quiet(syntax, id) => Prec::Atom,
        Node::Box(..) if term.let_name(syntax, id).is_some() => Prec::Binder,
        Node::CofAnd(..) => Prec::And,
        Node::CofEq(..) => Prec::Eqn,
        Node::CofOr(..) => Prec::Or,
        Node::CofTop | Node::CofBot if syntax == Syntax::Surface => Prec::Eqn,
        Node::Con(_, args) if args.iter().all(|a| is_told(term, *a, syntax)) => Prec::Atom,
        Node::DataTy(_, ls) | Node::RecordTy(_, ls) if ls.is_empty() => Prec::Atom,
        Node::Def(_, ls) | Node::PathCon(_, ls) if heard(syntax, term, id, ls).is_empty() => {
        Node::Def(Item::Known(r), _) | Node::DataTy(r, _) | Node::RecordTy(r, _) => Some(&*r.name),
        Node::Def(Item::Known(r), ls) if heard(syntax, term, id, ls).is_empty() => r,
        Node::Ext(_, _, sys) if as_written(term, *sys, syntax) => Prec::Binder,
        Node::HCom(..) if term.let_name(syntax, id).is_some() && !term.is_quiet(syntax, id) => {
        Node::ILam(..) | Node::CLam(..) | Node::LamP(..) | Node::ExtLam(..) => Prec::Binder,
        Node::Implicit(..) => Prec::Atom,
        Node::Implicit(_, a, _) => Some([a, a0, a1]),
        Node::Implicit(_, u, _) if syntax == Syntax::Core => Some(*u),
        Node::InS(a) | Node::OutS(a) | Node::Proj(a, _) if term.is_quiet(syntax, id) => Some(*a),
        Node::IType
        Node::Lam(..) | Node::Let(..) | Node::Pi(..) | Node::ImplicitPi(..) => Prec::Binder,
        Node::LamP(_, body) | Node::Lam(_, body) if term.is_quiet(syntax, id) => Some(*body),
        Node::Let(_, _, value, body) if term.is_quiet(syntax, id) => {
        Node::Let(_, a, d, u) if term.is_quiet(syntax, body) => {
        Node::Lit(_) | Node::TooLong(_) | Node::Numeral(..) | Node::Cut | Node::Uncopied => {
        Node::Parted(_, as_it_is) if syntax == Syntax::Core => Some(*as_it_is),
        Node::Parted(parted, _) => Some(*parted),
        Node::Path(Some(_), ..) if syntax == Syntax::Surface => Prec::Binder,
        Node::Proj(..) => Prec::Proj,
        Node::Proj(..) => return term.opened_as(syntax, id).is_none_or(free),
        Node::Proj(..) if syntax == Syntax::Surface => Prec::Atom,
        Node::Rec(_) => return term.is_a_tuple(id),
        Node::Rec(_) if term.is_quiet(syntax, id) => Prec::App,
        Node::Sibling(written, _) => Some(*written),
        Node::SubTy(..) if term.is_quiet(syntax, b) => Prec::App,
        Node::SubTy(..) if term.is_quiet(syntax, id) => Prec::Binder,
        Node::Sys(_) if syntax == Syntax::Surface => Prec::Binder,
        Node::The(..) if syntax == Syntax::Surface => Prec::Binder,
        Node::Times(_) => Prec::Times,
        Node::Type(_) | Node::Ext(..) | Node::Path(..) | Node::ExtLayer(..) => Prec::Atom,
        Node::Univalence("vin", _) if term.let_name(syntax, id).is_some() => Prec::Binder,
        Node::Var(..) | Node::Unbound(_) | Node::RecTy(_) | Node::Rec(_) | Node::Meta(_) => {
        Node::Var(_, r) => r,
        Node::Written(_) => Prec::Binder,
        Node::Written(text) if !text.contains(char::is_whitespace) => Prec::Atom,
        NodeId,
        NodeId,
        NodeId,
        NodeId,
        nodes.sort_unstable();
        Non,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        notes,
        notes,
        noting,
        Numeral(a, b),
        one.into_iter().chain(many)
        Operator {
        Option<NodeId>,
        order.sort_by_key(|cut| (cut.line != last, cut.line));
        out.push(' ');
        out.push_str(&closers);
        out.push_str(&text[from..]);
        out.push_str(crate::print::CUT_MARKER);
        out.truncate(end);
        out.truncate(out.trim_end().len());
        OutOfReach(a),
        OutS(a),
        own: Option<u32>,
        Parted(a, b),
        parting,
        Passes(
        Passes((!steps.is_empty()).then(|| [steps, Vec::new()].into()))
        Passes::by((!levels.is_empty()).then_some(Step::Levels(levels)))
        Passes::by([Step::Levels(Vec::new()), Step::Levels(vec![None])])
        Passes::by([Step::Same])
        Passes::by(before.iter().chain([&first]).chain(rest).cloned())
        Passes::of_text(&String::take(from)?, &|_| None)
        Path(a, b, c, d),
        PathCon(a, b),
        paths.sort_by(|a, b| a.0.cmp(&b.0));
        paths_in(self.blocks.as_ref().map_or("", |it| &it.around)).rev()
        paths_in(short).take_while(declares).collect()
        Pi(a, b, c),
        Prf,
        PrfType(a),
        print: impl Fn(&Term) -> R + 't,
        Proj(a, b),
        quiet.retain(|id| !within(*id) || self.is_read_in_one_spelling(*id));
        Rec(a),
        RecordTy(a, b),
        RecTy(a),
        return again(&term.with_every_implicit_written(), &mut leaves).0;
        return None;
        return None;
        return None;
        return None;
        return Prec::Binder;
        return term;
        return term;
        return text.into();
        return text;
        Right,
        room,
        room,
        root = *of;
        s.extend([Todo::Text(" = "), Todo::Name(x)]);
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self.0.as_deref().map_or(&[], |it| &it[0])
        self.0.is_none()
        self.applied = (self.applied.iter().filter(|it| closed(&it.1)).cloned()).collect();
        self.applied = applied.into();
        self.arrow(id).is_some() || self.product(id).is_some()
        self.at[id.0 as usize].map(|(from, _)| from)
        self.behind.iter().flat_map(|it| &it.all)
        self.behind_prim = nodes;
        self.blocks = Some(Blocks { names, around });
        self.blocks.is_some()
        self.but_behind(all.into_iter().map(|it| (it, true)).collect())
        self.but_behind(behind)
        self.but_behind(behind)
        self.calls_read = calls;
        self.calls_read.iter().map(move |&[call, function, on]| {
        self.cap
        self.cap = None;
        self.children.iter().find(|(it, _)| is(it))
        self.children.iter().find(|(it, _)| it == child)
        self.covered = covered.into();
        self.elims = elims;
        self.has(path, name) || !self.named([path, name, " "]).is_empty()
        self.implicit_binders = binders;
        self.in_faces = nodes;
        self.in_faces.binary_search(&id).is_ok()
        self.infix = nodes;
        self.infix.retain(|(id, _)| !within(*id));
        self.lay(&mut laid, self.term.root, (0, "", false), (0, far));
        self.lay(laid, id, place, far);
        self.leads_down
        self.lets = lets;
        self.line(laid, indent, lead, LEFT_OUT_OF_A_SHAPE, "");
        self.nodes.iter()
        self.of_the_context = nodes;
        self.opened = names;
        self.opened.retain(|(id, _)| !within(*id));
        self.openers.iter().any(|it| word.starts_with(it))
        self.operator(syntax, id).is_some()
        self.operators.binary_search_by(|o| (**o).cmp(name)).is_ok()
        self.own().any(|(_, library)| !met.insert(library))
        self.own().map(|(_, library)| &**library).collect()
        self.own_names = names;
        self.paths.put(to)
        self.plain = self.plain.map(|p| Box::new(p.with_no_fold()));
        self.plain = Some(Box::new(plain));
        self.plain = Some(Box::new(stated.plain().clone()));
        self.plain.as_deref().unwrap_or(self)
        self.plain.is_some()
        self.plain.is_some() && !self.plain_has_its_calls
        self.plain_has_its_calls = false;
        self.quiet = nodes;
        self.quiet = quiet;
        self.root
        self.roots.is_sorted()
        self.rows().next().is_none().then_some(())?;
        self.short(name).len() < name.len() && self.bare(name).next().is_none()
        self.starts.iter().filter(|it| self.holds_here(it))
        self.starts.to_vec().put(to)?;
        self.steps() == [Step::Same]
        self.steps() == other.steps()
        self.supposes_a_line
        self.taken = Some(taken.into());
        self.taken.as_deref().map(<[_]>::to_vec).put(to)
        self.taken.is_some()
        self.text(&|_| String::new()).put(to)
        self.texts(name).next().unwrap_or(name)
        self.to_string().put(to)
        self.top.is_empty() && self.own().next().is_none()
        self.top.iter().map(|(at, _)| first_name(at)).collect()
        self.top.of(&name).next().is_none().then_some(child)
        self.top.of(library).chain(by_name).any(|at| {
        self.untold_field
        self.ways.at_levels_to(name).map(|it| &*it.0.text)
        self.whole(&crate::atoms::canonical(&self.written(whole)))?;
        self.whole(path).map(|(whole, _)| whole).or_else(by_name)
        self.whole_below(whole)
        self.wider_faces = systems;
        self.write_paths_in_full(from..last.0 as usize + 1);
        self.written.text(&self.name)
        Self::first_free(&self.ways_to(name, own), name, hidden)
        Sibling(a, b),
        Some(
        Some(
        Some(&mut notes),
        Some(&mut parts),
        Some(&mut parts),
        Some(&mut parts),
        Some(&self.implicit_binders[at.ok()?].1)
        Some(&self.lets[at].1)
        Some(&self.opened[at.ok()?].1)
        Some(&self.own_names[at].1)
        Some(&self.text[from..to])
        Some((domain, *b))
        Some((gives.given_for(takes, &wanted)?, passed))
        Some(ElimWritten {
        Some(Gives { takes, levels })
        Some(out)
        Some(Passes::by(steps(own)?).by_way_of(&steps(fewer)?))
        Some(self.fixities[at.ok()?].1)
        Some(self.infix[at.ok()?].1)
        Some(Ways { taken, ..all })
        starts.dedup();
        starts.sort_by(|a, b| (&a.node, Ways::rank(&a.text)).cmp(&(&b.node, Ways::rank(&b.text))));
        std::iter::successors(Some(whole), further).take(self.children.len() + 1)
        SubTy(a, b, c),
        syntax == Syntax::Surface && self.quiet.binary_search(&id).is_ok()
        syntax,
        syntax,
        Syntax::Core => T("}"),
        Syntax::Surface => CloseBrace,
        Syntax::Surface if first.starts_with(open_brace_needs_a_space_before) => "{ ",
        Syntax::Surface,
        Syntax::Surface,
        Sys(a),
        taken.sort();
        TCoe(a, b, c, d, e, f),
        term
        term
        term
        Term {
        Term {
        term,
        term,
        term,
        term,
        term,
        term.infix = infix;
        term.infix = self.infix.iter().copied().filter(has_none).collect();
        term.infix.clear();
        term.opened = self.opened.clone();
        term.opened.clear();
        term.plain = (self.plain.as_ref()).map(|p| Box::new(p.in_full_with_whole_operators_kept()));
        term.plain = (self.plain.as_ref()).map(|p| Box::new(p.with_every_implicit_written()));
        term.quiet = self.quiet.clone();
        term.quiet.retain(|id| !has_levels(id));
        term.quiet.retain(|id| self.is_read_in_one_spelling(*id));
        term.write_paths_in_full(0..self.nodes.len());
        text = next;
        text: &text,
        text: &text,
        The(a, b, c),
        Through(a),
        Times(a),
        todo.extend(s.drain(..).rev());
        TooLong(a),
        true => &[],
        Type(a),
        Unbound(a),
        Uncopied,
        Univalence(a, b),
        untold: bool,
        use antt_terms::level::{Level, LevelParam};
        use antt_terms::level::{Level, LevelParam};
        use antt_terms::level::{Level, LevelParam};
        use crate::lines::{Break, Joint, Lines, Style, Word};
        use crate::wire::Wire;
        use std::borrow::Cow::{Borrowed, Owned};
        Used(a, b),
        values: Vec<NodeId>,
        Var(a, b),
        variables: once(variables),
        Vec::from_iter(self.steps().iter().map(step).chain(mark).chain(fewer)).join("\n")
        ways
        Ways {
        Ways {
        ways.dedup_by(|a, b| a.text(name) == b.text(name));
        ways.sort_by(|a, b| {
        ways: &[Spelling],
        Ways::new(starts).and_at_levels(applied)
        while !out.is_char_boundary(end) {
        while k < words.len() {
        while let Node::App(f, _) | Node::ExtApp(f, _) | Node::Proj(f, _) | Node::OutS(f) =
        while let Node::App(f, u) = self.node(head) {
        while let Node::Proj(of, label) = term.node(head)
        while let Some(id) = todo.pop() {
        Whole,
        whole: best.whole
        with_it.iter().for_each(|id| _ = shown.remove(id));
        write!(f, "{}:{levels}", self.takes)
        write(names, &r.text(), out);
        Written(a),
        x.instance,
        x.name.starts_with(open_brace_needs_a_space_before),
        {
        {
        {
        {
        {
        {
        {
        {
        | Node::Bind(..) => Prec::Atom,
        | Node::CofBot
        | Node::CofTop
        | Node::CofType
        | Node::I0
        | Node::I1
        | Node::Prf
        | Node::PrfType(_)
        | Node::Sys(_)
        |id| matches!(term.node(id), Node::Proj(..)) && term.opened_as(syntax, id).is_some();
        |node: &Node| matches!(node, Node::Cut | Node::TooLong(_) | Node::Meta(LEFT_OUT));
        |node: &Node| matches!(node, Node::Cut | Node::TooLong(_) | Node::Meta(LEFT_OUT));
        || !term.infix.is_empty()
        || !term.opened.is_empty()
        || (parts.iter().filter_map(|it| level(&it.0))).any(unwritable)
        || (term.values.binary_search(&id).is_ok() && free(&r.text()))
        || term.nodes.iter().any(left_out);
        || text.contains(NOT_REACHED)
        || text.ends_with(crate::print::CUT_MARKER)
        || text.matches('‹').count() > text.matches(ENDS_A_FOLD).count()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if text[of_ty.clone()].contains(['‹', '@'])
        } else {
        } else {
        })
        })
        })
        })
        })
        })
        });
        });
        });
        });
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
    !matches!(made_first(rest), None | Some(Made::Symbol(_)))
    #[allow(clippy::type_complexity)]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    ((2..fields.len()).contains(&kept(base).count()) && !is_a_tuple(fields)).then_some((k, base))
    (at.split('.').enumerate()).try_fold(path, |rest, (k, name)| {
    (f == label && matches!(nodes[root.0 as usize], Node::Var(..))).then_some(*base)
    (lead, tail): (usize, usize),
    (out, cut)
    (r.a_part && r.mark(None, &term.home.mounts).is_none())
    (text, noted)
    (text, whole.map(|(_, at)| at).collect())
    (whole.rmatch_indices('.'))
    ) -> (Spelling, usize) {
    ) -> (Spelling, usize) {
    ) -> bool {
    ) -> impl Iterator<Item = &'s (Start, Passes)> + Clone + use<'s> {
    ) -> impl Iterator<Item = &'s str> + use<'s> {
    ) -> impl Iterator<Item = Option<[R; 3]>> + 't {
    ) -> Term {
    ) -> Term {
    ) {
    ) {
    ),
    );
    );
    );
    );
    // (a deep nest costs its length once, and not once for each depth: how much each depth gives up is added up in one pass)
    // (a line is broken between two fields before it is broken inside one)
    // (a line may be broken before what is written next, which an arrow, or a function or an argument, stands before)
    // (a name may begin or end with `-` or `!`: a space keeps a brace of the surface language from such a name)
    // (a node binds as what is written for it does)
    // (A node is made after its parts, so a `let` in another's body comes first, and the body's nodes are those after the value's. Nothing in the scope of a binder hides its name.)
    // (a part of an operator's name has its parentheses)
    // (a text with no cap stops too, at a literal that is too long to be written)
    // (a type that is no function type and no product is one line, which is broken if it is too wide)
    // (each once, in the order of the text)
    // (first with nothing emptied: that serves a text that fits, and only leaves brackets open)
    // (Further means more lines. At most `room.lines` runs, each of which stops when it has too many lines.)
    // (of a text that is cut it is not known what the rest shows)
    // (one line that is cut for width shows less than the form on one line, which is cut by the cap alone)
    // (only a capped text is cut, and only the surface syntax leaves anything out)
    // (the constructors that the cases of a written `elim` name stand in no node)
    // (what is left of the chain of projections that is being written)
    // (what one node writes, in order; moved onto `todo` last first)
    // (where in the text, and what)
    // (Written in full a leaf is nearly always longer, and the cut stays in it. An opened name can be longer than its projection, so the cut can move on
    // A display that leaves something out gives way to the whole text, filled, if the text leaves nothing out and fits the room so.
    // An implicit argument or a level group is left out on the strength of an argument that is printed after it, and the cut may have
    // Each pair of brackets: how deep it stands (the outermost: 1), where what stands in it begins and ends, and what closes it if the text does not.
    // into the next leaf: that one is then written in full too.)
    // one is not counted. Not by the text: a name may hold `‹`.
    // taken that one away. So the LEAF in which a text is cut is printed in full, operators prefix.
    // The leaves before it are shown whole, and read as they would in the whole text.
    // The longest beginning that leaves room for the mark and for closing what it opens, and that does not end within a quotation.
    // What the text shows, by the NODES that were written. An implicit argument that the surface syntax leaves out is none of them, so what stands only in
    ///
    ///
    /// # Panics
    /// ([`crate::copy::Copier::for_the_text_of_a_data_declaration`]). antt reads a face by a grammar of its own, which has `hcom r s cap [ … ]` and no `let`
    /// ([`crate::copy::Copier::knowing_what_lies_out_of_reach`]). It is read through its first name, a library's, as a whole name is
    /// ([`crate::copy::Copier::marking_what_cannot_be_written`]). antt writes its whole name in a mark, `‹private lib.M.f›` or
    /// ([`crate::lines`]), at the places that the writer noted: by the text's shape, or, if `filled`, with as many words on each line as fit. `false`: it takes
    /// ([`Ref::mark`]): each mark as it is written, once, in the order of the text. A text that holds one does not read back
    /// (`Copier::knowing_implicits`): the position's name, the argument, and whether a printed argument determines it, so that
    /// (docs/kernel/hits.md, "Faces"). So there a composition is written without its type, in full too ([`Self::is_read_in_one_spelling`]). What stands in a
    /// (from, to); `to` is [`CUT_WITHIN`] for a node that the text begins and does not end; nothing for one that it does not come to
    /// (spec §2.4, "The parser"). Between two parts anything is: what stands there is read to the next part, whatever its level. So
    /// [`Blocks::own`], less what a member covers of a type that is spelled like a block.
    /// [`Home::short`] of an own item, if that is a way to write it: not where a host's term has another name for it, or means something else by this one.
    /// [`Home::short`], and an item that the header brings is written in the best way that the header gives for the item itself: by the name that a line
    /// [`Home::short`], less the named blocks around an own item's declaration.
    /// [`Home::written_where`], given [`Home::ways_to`].
    /// [`Mounts::child`], by the name of its parent and its own.
    /// [`Mounts::whole_below`], if the path by which the text writes `whole` begins with a mount at the top.
    /// [`Mounts::whole`] of a path that came to a library by another way than its first names: `whole` is the path from that library's name on. `None`: it leads to no mount below that.
    /// [`Node::App`] of the spine, or the [`Node::Con`]. Each with what decides the parentheses around it.
    /// [`Node::Cut`].
    /// [`Passes::text`], read back.
    /// [`Ref::text`] of an operator that is written in operator form: that is by one name alone, its own or an `as` name, with nothing before it.
    /// [`Self::in_full_with_whole_operators_kept`].
    /// [`Self::is_read_in_one_spelling`]), nothing in operator form and no projection under an opened name, so that [`Syntax::Surface`] writes them all,
    /// [`Self::lets`]'s name for `id`, for a reader of the surface syntax.
    /// [`Self::supposes_a_line`]
    /// [`Self::with_every_implicit_written`], except that an application of an operator of which nothing is left out stays in
    /// [`Syntax::Surface`] leaves it out. The core text format writes it like any argument.
    /// [`Term::has_a_field_of_no_known_record`]
    /// [`Term::plain`], if it is another
    /// [`Term::stands_in_a_face`]'s nodes, in order
    /// [`Ways::less`] those whose first name is one of `names`. `None`: there is none such, listed or not. Only the first call goes through the ways to find that out.
    /// [`Ways::listed`]
    /// `(a.b ..)`: what the module at hand is given, whose parameters are those of `a.b`. It stands alone ([`Passes::same`])
    /// `(i. body)`: the line of a coercion
    /// `[ φ ] → A`, a subtype `A [ φ ↦ u ]` if the faces cover its cofibration. An application of
    /// `A × B`
    /// `calls`: this copy shows a call that was read. `used`: it has a [`Spelling::Used`].
    /// `elim`'s case begins within a run: that its binders are dimensions of an extension type, which the expected
    /// `i. body`: the line of a coercion, the tube of a composition
    /// `i. body`: the tube of a composition
    /// `let _ : A = x in u` with `x` the λ's variable, which antt's elaborator makes of `λ (x : A). u` in a definition's body, and it is written so again.
    /// `most` bytes; `None` stands for one that is not `wanted`.
    /// `None` for any other use. `names` writes a name as the text's reader wants it.
    /// `None`: it is over a parameter for which nothing was given, and the scope checker refuses the name
    /// `None`: the place is empty.
    /// `Path A a₀ a₁`, or with a name `PathP (i. A) a₀ a₁`
    /// `paths` must be sorted by path.
    /// `plain` shows the same calls
    /// `starts` and `applied` as the fields of those names have them. A start that is there twice counts once.
    /// `starts` and `applied`, with each start made.
    /// `V`, `vin` or `vproj`, and its arguments
    /// `where`-bound function, or something of the file's ([`crate::copy::Copier::knowing_what_hides_a_library`]). Where antt writes the
    /// `}`, kept from a `-` or a `!` before it by a space
    /// `‹where-bound lib.M.f.@where.g›`. Of a variable: it is a binder `_` that was taken for unused and is not written, which should not happen. antt writes `_@0`,
    /// `◌x◌` ([`crate::copy::Copier::knowing_the_parts_of_operators`]). The surface language reads such a word as the part, and in parentheses
    /// A [`Node::TCoe`]: its indices, which are those of its term's type, and the term's text fixes
    /// a bound variable: its de Bruijn index, and how it is named where it stands
    /// a closed term of a data type shaped like the natural numbers ([`crate::copy::unary_shape`]), as a
    /// a constructor that antt writes by its sort, `X.c`: another declaration in view has its name too, or it is the reader's own
    /// a dimension that the method does not bind, because it is a path, not an abstraction: the name that the pattern gives it. The case's body is
    /// A display that asks `home` about another name has to be listed here.
    /// A face's proof is not written, `u 0`; a partial element is its body; `in_s` and `out_s` are not written; a
    /// a field: for an implicit one the name by which a pattern gives it, `{n = k}`
    /// A function type's domain as it is written, binder and brackets and all, and its codomain: if the text comes to the codomain, and that
    /// a label behind the dot of a projection
    /// a line may be broken before it
    /// A line that says that something is left out.
    /// a module of an import graph: those that it reaches through its imports
    /// A native literal that is too long to be written: the mark that stands for it ([`crate::print::literal`]). A text ends with it, and is cut there.
    /// a native literal, in its extension's syntax
    /// a nearer name is spelled like the first segment of the item's whole name, its library's, and hides it: a variable, a label, a
    /// A part of the term as its author wrote it (`Copier::showing_as_written`): the text. Both syntaxes write it as it is, in parentheses where it is
    /// A product's parts, as far as the text comes.
    /// A projection is `r.f` where that is read so, and else `(r).f`. A record value whose fields are `0`, `1` and so on is the tuple `(a, b)`.
    /// A record type in which a label cannot bind its field. For the surface's syntax: the type with such binders apart, `record {x as x' : ℕ; y : Vec ℕ x}`.
    /// a record type whose fields are `0`, `1` and so on; a component is named exactly when a later one
    /// a record's label
    /// A Π at an implicit position of a declared type's own telescope (`Copier::term_of_a_signature`). [`Syntax::Surface`] writes it `{x : A} → B` or `⦃x : A⦄ → B`, as the
    /// Adds the starts for the item at `place` of the `k`th.
    /// alike, and the operand stands on the side to which they associate.
    /// All the starts at `node`, if one of them is not listed.
    /// alone, the one that the mark chooses: `λ i. t` for an abstraction over dimensions, `A [ φ ↦ u ]` for a subtype, `push a i` for a path constructor, without
    /// An abstraction over dimensions is `λ i j. t`.
    /// An argument, of an [`Node::App`] or a [`Node::Con`], that stands at an implicit position of its head's telescope
    /// An extension type is `(i j : 𝕀) → A [ φ ↦ u ]`, a system `[ φ ↦ u ]`, a partial element's type
    /// An implicit argument is written `{x = t}`, or left out where a printed argument determines it ([`Node::Implicit`]).
    /// an implicit argument's name, in its braces
    /// an index that no binder in view answers to
    /// An item of a `module _` block applied to the block's own level parameters and variables, shown at a place
    /// An item's name as it is written inside the module: one of the module's own items loses the prefix. A name
    /// an operator in operator form, `a + b`: in parentheses wherever anything else could bind it
    /// an operator is `a + b` where the file reads it so. A field of a value that an `open` line opened is
    /// and the leaf in which a text is cut is written so ([`Leaves`]). A term that is shown because it did not pass its check has
    /// Any other [`Node::Let`]: all but its body ([`without_the_lets_that_show_no_variable`]). A [`Node::Rec`]: the fields that it keeps from the
    /// application is marked only for a face's proof, a path constructor's parameter or an implicit argument that no text can write, and a `let` only for such an annotation.) Without the mark a form
    /// application, and what reads like one
    /// as it is written, with its name and its brackets; and its node, if it has no name
    /// as many words on a line as fit. A line that does not fit then either stays cut.
    /// As text, for a hash or a file: `2 0+1 1+0;_` is `{2 ⊔ (ℓ₀ + 1) ⊔ ℓ₁, _}`. A row stands by its `name` behind a `=`, [`Step::Same`] is `..`, and a line ends between two steps. A line `>` stands before the fewer steps.
    /// as the name: antt writes `(x)`
    /// at the top: each begins a path in every text of the library
    /// be broken before the closing one.
    /// Before it, what is left without the named blocks around the place; and none that a nearer block hides.
    /// begins. `(column, more, tail)`: at which column the first line's text begins, how many more bytes than columns stand before it, and how many bytes
    /// Breaks the lines that were cut for width over the lines that the display has left of its room, so that nothing of them is left out
    /// brings it under, or behind its module's qualifier. It is how the item is written at the module's top level, except for an item of a module below a
    /// build words of is made of this too, and a reader may see that string.
    /// by [`Ref::name`], with `@k` behind it where `k` nearer names of that spelling hide it ([`Ref::past`]): the term was copied for no
    /// by its whole name from this byte on: an own item of the module, by its own name
    /// by its whole name, with no mark: shorter texts stand for it in the module, and none can be written at the place. A nearer name
    /// by module, each with whether a name that passes levels is a way
    /// By node, all but those of [`Ways::and_behind`], each of which has a dot.
    /// by node, and the starts of one node the best first
    /// by the first of them that has the item, and by its place there, 64 at a time
    /// by the last name of this path, which a `use` line would bring, with the fixity that it would have ([`crate::copy::Copier::supposing_use_lines`])
    /// by this text, which stands for a node above the item, a dot, and the item's whole name from this byte on: `Q` and `S.x`
    /// by this text, which stands for the item itself ([`Start::text`])
    /// by this text: the whole path of a module that passes the item on, a dot, and the item's name there, `face.S.x` for `home.A.x`; or a path that goes on from
    /// comes what is left of the whole name: `x` at `lib.M.S.x`, `S.x` at `lib.M.S`, `Q.S.x` at `lib.M` after `use lib.M as Q`. An own item of
    /// composition is `hcom r s a [ φ ↦ j. u ]`, its cap first and without its type; a path type over a line of types is the
    /// constructor that is given all its data type's parameters is written without them and without its level arguments.
    /// constructor's other fields is a term like any other.
    /// copy itself unless [`Self::reads_otherwise_plainly`]. For whoever reads the print in the term's stead, to choose words by what the
    /// declared under begins in `name`, so that what stands before it is its module's name; `None` for an item that was declared under no
    /// determines. A [`Node::PathCon`]: its
    /// Each `vin` and `vproj`, and each `tcoe` that holds its term's type, in order, with a name that no variable in view and no level parameter has.
    /// each as a use of it is written at the place, which the surface syntax writes: `Υ g`, `Υ {even, odd}`. None of them for a
    /// Each by its shape. If one of them is left too wide so, as a deep nest is by its closing brackets, or does not fit in what is left, or they
    /// Each name behind its blocks, `X.f`, each block as `X.Y.`, and what a line brings as `X.f `, with whether it is `pub` and whether it is a constructor's; sorted. Of the names outside every block, those that constructors may share.
    /// each other where one is cut: a cut may take away the argument that tells,
    /// each part is what the shape says. Should one not be, the answer is `None`, and the kernel's form is written.)
    /// Each text, with the number of its item.
    /// end whose syntax has no numerals.
    /// Escapes the first atom of the name that `out` holds from the byte `from` on, if [`Home::opens_syntax`] says yes of it: `«⟦x»` is read as a name.
    /// Every node of the term, in no order that means anything.
    /// Every way to write the item `name` in the module otherwise than whole, the best first. `own`: the byte at which the name that the item was
    /// extension type. A coercion along a data type's parameters is `tcoe r s (i. X p̄) u`, without the indices of `u`.
    /// field is of; else it is written like an explicit one. The level arguments of an application's head are left
    /// follow the last line's. The lines are broken by the one breaker
    /// for each: whether its text was begun, and at which byte of the text it ended, if it did
    /// For the core text's: the type as it is, `record {x : ℕ; y : Vec ℕ x@1}`. Or the type of a blank's `let` that the surface's syntax leaves to antt: `_`, and the type. Or what an `elim` matches on, with its type stated and without.
    /// for what hides a text at a place, and wants the first text that passes it. ([`Home::written_where`] has the copier's test, and knows the
    /// From now on the place lies in the named block `path`, `X.Y.`.
    /// From now on the text has named blocks, which have `names` too ([`Blocks`]).
    /// gives; without the mark it is written as a system of one row. A [`Node::InS`] and a [`Node::OutS`]: all but what stands under it. A [`Node::Proj`]: its label, that of a record's parent, which antt puts back
    /// goes on in that column. `(now, most)`: how far its first line lies from the display's first, which is not too far, and how far the run
    /// goes. (Each call of it by itself is one further at least: so it goes `most` deep at most, which is at most the room's lines.)
    /// hides each, or the place lies inside the blocks that the item was declared under, where its own name means something else
    /// How a mark shows the whole name of an item that the text cannot write: by the path at which the item's library is mounted for itself, if it has one and is neither the text's own library
    /// how antt writes it
    /// how many brackets of the layout's own are open
    /// how many bytes of the line stand before the text, and at which column the text begins
    /// how many bytes the cut text has
    /// how many level parameters the module's `module` line has
    /// how many nearer names of the same spelling hide it (antt writes `c@k`); 0 for nearly all. For an item that can be written
    /// How the item `name` is written at a place where `hidden` says of a spelling how many nearer names have it: in the best way that
    /// how the items of OTHER modules (in a host's term: lent own items too) can be written in the module otherwise than by their whole names, because a `use` line of
    /// How the text writes the whole name, or the path from a library's name on, `whole`.
    /// If [`Syntax::Surface`] writes the application `id` as an `elim`: its parts. (The copier notes none in a copy whose room was used up, so
    /// If `path` begins with one of the paths, the longest: `path` with the library's name in its stead, and how many names that path has.
    /// If the nodes would then be 2³² or more.
    /// If the λ `id` stands at an implicit position of a declared telescope by which antt reads the text: that position's name. For a position
    /// in a host's term, the names that mean something else, sorted ([`Ways::but_no_own_item_by`])
    /// In a library's own tree, of whatever library: each by the whole name of the child that it is. The child of that name is the mounted library's root, for every reader.
    /// in a mark, `‹out of reach home.A.x›`: no path leads to the item's module, and no module that the file reaches and could name passes the item or that module on, but by
    /// inside the block (`Copier::inside_blocks`). There the item's name alone means that. First the item as it is
    /// is a closed operator anywhere. Any other has to bind tighter than this one; or as tightly, where both are infix, associate
    /// it begins an item of such a list
    /// it is asked for, and one copy of the term serves them all, of which only the root moves: a long print shows thousands of calls. The call is cut at
    /// it is the bracket that closes the list
    /// it is the bracket that opens a list whose items a separator sets apart
    /// it is written by one bare word, and where the term is shown that word is a part of the name of an operator in scope: `x` under
    /// it the type's members are read first, so `List.x` is no way to the module's `x` where the type has a member `x`. A text with no dot is a constructor's name that the module shares with its header.
    /// it: 0 if a way is free or there is none, else how many names hide the best.
    /// its header brings them, or brings their module, or a module above theirs, under a qualifier. Whoever sets it answers for this: nowhere in the module does
    /// its type's levels and parameters, `λ (x : A). u` for a binder's annotation, and nothing at all for a face's proof, its binder, a binder at `{_ : A}`, `in_s` and `out_s`. (An
    /// itself. At its module's node, and at each module's above that, stand the starts for those modules, and behind such a start's text
    /// Lays out `id` in brackets of the layout's own.
    /// Lays out the node `id`. `(indent, lead, goes_on)`: its first line begins with `lead` at the column `indent`, and whether it is a last part, which
    /// left of the room is not among them.
    /// level arguments, and a [`Node::App`] of it to a parameter of its data type: that argument. The type that is expected
    /// levels and terms that a host's `let` lists: the number of its binder, and of the row of the definition that its value applies. It stands first, and in no table
    /// levels and terms: the number of the row of the definition that lists them
    /// like the short name of one of the module's items ([`Home::short`]), and then hides it: [`Ref::past`].
    /// Likewise each `box` and `cap`, with the parts of its composite type, and each `hcom`, with its type. (An `hcom` is not in `quiet` where antt
    /// may hide an own item, or a name does that a reader takes the first name for
    /// may name it, is not asked.
    /// mentions it
    /// module's and a nearer name hides it
    /// module, or no shorter text stands for the item in the module
    /// more starts, each made when its item is asked about ([`Ways::and_behind`])
    /// more than `most` lines, or a line is still too wide. Then `lines` is of no use.
    /// name that is not so made.
    /// name without the module's prefix, where that is a way. Empty if only the whole name will do. It is for whoever asks with a name alone, has a test of their own
    /// name, in order (`Copier::term_read_by_a_signature`). [`Syntax::Surface`] writes such a binder in the position's brackets.
    /// name, sorted. One has a fixity that is in scope in the whole file, or is closed and needs none
    /// name, which antt made.
    /// named `x`, the surface language binds `y` by `{x = y}`, or `{x}` for `{x = x}`, and takes a plain binder for the next explicit position.
    /// names hide the best of them. antt then writes the item's whole name, with no mark
    /// nested and is more than one word.
    /// no form binds so: where it is asked for, parentheses are written
    /// No place is past this.
    /// nor a declared dependency; else by the text's own mounts.
    /// not come here, unless the copy turned out to hold something that is always written. A text that does come here, as one that is written in full, is cut here, as at a
    /// nothing hides ([`Home::ways_to`], which says what `own` is). A way is hidden by what is spelled like it, or like its first name. With
    /// Nothing is left out, here or by whoever made the term. The lines are then the type's text with line breaks in it.
    /// nothing out.
    /// Nothing, to a module that wants terms and to which no line has given any.
    /// numeral: the digits, then the type's zero and its successor
    /// Of a term that was read back from bytes, the ways have only what a display asks for.
    /// of a text that has named blocks
    /// of an ill-typed term may be the very thing that is wrong with it, and the operator form of such an application leaves
    /// Of the [`Node::Con`]s of a shared spelling, in order: those that are written by the short name of the reader's own module where that word is a part of the name of an
    /// Of the calls that this shows, that are stuck eliminators in the term and that mention no variable that it binds itself, those that are stuck
    /// of the constructor gives those. The outermost [`Node::ExtLam`] of a run, and the one at which the body of an
    /// of their nodes.
    /// Of two texts for one thing the better is the one of fewer names, then of fewer characters, then the first in the order of the texts.
    /// on a variable or a definition, or on a field or an application of one: the call, the function, and what it is stuck on, each as `print` gives it, in the
    /// one layer of an extension type that is not well formed
    /// One line: `lead` at the column `indent`, then `text`, cut to the room, then `after`.
    /// one of them is a module's
    /// operator form: `T (n + 0)`, not `T (◌+◌ n 0)`. For a term that is shown because it did not pass its check: what is left out
    /// operator in scope, each with that name. Each is in `quiet` too, and while it is, [`Syntax::Surface`] writes the name in parentheses, `(x)`.
    /// operators prefix. An `elim` stays as one writes it, for the same reason as those nodes. For two texts that are held against
    /// or those of a named block around the place with what has that name further out.
    /// order in which they are shown. (A call that is stuck on another stuck eliminator waits for what that one waits for.) Nothing is made of a call until
    /// order. Among them, in the same order, each [`Node::Var`] and [`Node::Sibling`] that is an operator of the blocks around the
    /// otherwise than whole in the module that the term was copied for ([`Term::home`]): 0 if one of those ways is free, else how many
    /// out where its arguments determine them. A path or a cube applied to its dimensions is `p i`. A path
    /// over those; `None`: it gives terms
    /// parts in the order in which they are printed (`Copier`). So the nodes of leaf k are among those after root k - 1, up to root k; the others
    /// place can write: that argument. A [`Node::LamP`]: its face, which the expected type
    /// place, with its own name: only an application in operator form asks for those.
    /// place. Where the node is not in `quiet`, [`Syntax::Surface`] writes them in the type of a `let` of that name.
    /// projection
    /// Puts `Path A a b` for each of `nodes` that writes it by an operator (`Copier::writing_paths_by`): the next node is that form, over the same parts.
    /// qualifier's, which only [`Home::ways_to`] knows a way for.
    /// r, s and the type; the faces with their tubes; the cap
    /// r, s and the type; the faces with their tubes; the term
    /// r, s and the type; the faces, each with its tube and its side; the cap
    /// r, s, the line, the indices, the type of the term if [`Syntax::Surface`] writes it (the line at r, applied to the indices), the term
    /// Returns whether there was one.
    /// say again, cut down to it where they are wider. A [`Node::App`] to a face's proof: that proof. A [`Node::App`] to a [`Node::Implicit`] that no text at the
    /// signature has it. It is always named: an argument is given to it by that name. The core text format writes it like a named Π.
    /// So is an implicit argument of a record's field where the text tells which record the
    /// So too on a composition in a face of a boundary, where its type could only be written in a `let` ([`Self::stands_in_a_face`]).
    /// something lay too far to be shown
    /// spelling: its data type, likewise. A [`Node::SubTy`]: its cofibration, which the faces of its system
    /// stands bare behind the arrow.
    /// starts that stand for an item at certain levels alone, in the order of `starts` ([`Ways::and_at_levels`])
    /// such a module through rows that denote modules, `face.S.A.x`. No shorter text can be written at the place, and no path leads from there to the item's own module
    /// such arguments (`Copier::with_output_cap`). So it stands in the argument of a [`Node::Implicit`]. That is left out, and the surface's text does
    /// synthesizes a type, as for an `elim`'s scrutinee, nor where a metavariable or a cut stands in its type.)
    /// take more than three times the bytes together that they take filled, all of them again, filled:
    /// Takes away every mark of [`Self::with_every_implicit_written`] that stands on a node after `after` (if there is one) and up to `last`.
    /// term binds itself, each with its head and the argument that the function matches on
    /// term HOLDS: whether it holds an elimination, which names it mentions, whether two terms are one. A string that antt makes of a term to
    /// texts that a module's start would give for an item of the module and that mean something else, sorted ([`Ways::but_not`])
    /// that are just those parameters, in order, pass nothing, so that they can be written at the item. Terms over parameters that are not given come to one level, `None`.
    /// that is cut for width, or rule 7, may then have left one out.) For whoever knows which of them can be written where the term is shown
    /// that. A [`Node::Box`] and a [`Node::Cap`]: the parts of the composite type, which the expected type gives, or the
    /// The [`Node::Lam`]s that stand at an implicit position of a declared telescope by which antt reads the text, each with the position's
    /// The [`Node::Proj`]s that [`Syntax::Surface`] writes by a name that an `open` line gave the field, each with that name, in
    /// the [`Node::Var`]s that are variables of the context, in order, each with its level
    /// The `cap`s, `V`s, `vin`s, `vproj`s, `∧`s and `∨`s (and the systems whose faces get a `∧`), in order, at which the bare word means something else than the prelude's: [`Syntax::Surface`] writes `Prim.cap` there, or, if so marked, `package.Prim.cap`.
    /// The applications of an eliminator up to its scrutinee that [`Syntax::Surface`] writes as one writes an `elim` with its motive, in the order
    /// The applications of operators that [`Syntax::Surface`] writes in operator form, `a + b`, in order: the outermost
    /// the binder is named exactly when the codomain mentions it
    /// The binder of [`Step::Let`].
    /// the binders, the type and the faces, which the binders scope over too
    /// The blocks around the declaration of the own item `short`, from the text on. (A type may be spelled like a block: its members are not the block's.)
    /// The caller's id for the item at the place.
    /// the calls that are stuck eliminators in the term, on a variable or on a field or an application of one, and mention no variable that the
    /// The cases that are written, each with its place among `cases`: all, or in the short form those of the eliminated type.
    /// The chain with `label` behind it, and whether what stands before the label is put in parentheses first. It is where the word would grow too long, so that a line can
    /// The child by which these texts write the library `name`, if it is mounted in their own tree alone: the first that is listed.
    /// The child of the whole name `child` and the library that it is, if one is mounted there.
    /// the cofibration connectives, loosest first: ∨, then ∧, then an equation
    /// the copy stopped here: a display of the term is cut before it comes this far
    /// The core text format, but for the forms that lose nothing by being spelled as the surface language reads them.
    /// the core text format, which `crate::parser` reads
    /// The display with all that lies at most `far` lines from the first: counted down each branch by itself.
    /// The ends of `short`, an own item's name, by which it can be written at the place, the shortest first. `None`: a block keeps it.
    /// The fields of `id`, a projection or a record value, that no text can write where the term is shown: each with its place in the node, and its whole name in a mark.
    /// The fields that are private to another module, in order: the [`Node::Proj`] or [`Node::Rec`], the field's place in it, and the mark that is written for its label.
    /// the first line on that line, and after the last. `None` if that takes more than the room has, or a word is wider than a line.
    /// the fixities of those of [`Home::operators`] that have one (a closed operator needs none): each one's whole name, sorted
    /// The fixity of the item of that whole name, if it is one of [`Home::fixities`].
    /// the head and the dimensions
    /// the hypothesis of the recursive field before it, and whether the body mentions it: `(x → h)` if so
    /// the item is private to another module, or a `where` block binds it, so no text can name it where the term is shown
    /// The items that that text shows in a mark, such as `‹private lib.M.f›` or `‹out of reach lib.M.f›`, because no text can name them where the term is shown
    /// The kernel's form of a `vin` or a `vproj` carries the V type's parts, and that of a `tcoe` its term's indices, for which the surface's form has no
    /// the leaf of this number is written ([`Leaves`])
    /// The leaves that a text of `len` bytes begins and does not end.
    /// The levels for a `module` line with `takes` level parameters at which these steps come to `wanted`, if there are any: the largest, and 0 for a parameter that they do not name.
    /// The levels for the module, none if the path needs none, at which the item gets the first of `levels`; and how many it gets.
    /// The levels, if one step of levels is all.
    /// The libraries that are mounted in these texts' own tree.
    /// the library whose texts these are
    /// the line that ends in closing brackets of the layout's own, if the last one does
    /// The lines of `laid` that were cut for width, each by its number with the lines that it is broken over, by its shape or `filled`; and whether that is all of
    /// the lines that were cut for width
    /// the module has its own name, unless a host's term has another name for it or means something else by that one.
    /// The module that the term was copied for. Every item's name in the term is whole. A binder may be spelled
    /// the most bytes a display of this term should hold (`Copier::with_output_cap`)
    /// The most bytes that a display of this term should hold, if its copier was told ([`crate::copy::Copier::with_output_cap`]).
    /// the most bytes that the lines take together, each with a line break and a margin of four columns
    /// The name by which `syntax` writes the projection `id`, if it writes it by one; or the name of the blocks' own operator `id`.
    /// The names of the blocks that stand in no other named block, sorted.
    /// the names of the declared dependencies, sorted
    /// the names that a host has put behind theirs, or behind a name in `opened`, where the term is shown: `x.old`
    /// The names that pass something to the data type `name`. They pass nothing to a constructor, so any of them can stand before one, `T.c`.
    /// The names with which the paths at the top begin.
    /// the nearest block around the place, `X.Y.`
    /// the node is a module: behind the text, what lies below the node can be written too
    /// the node's whole name
    /// The nodes of which [`Syntax::Surface`] leaves something out, in order. A head: its level arguments, which the rest of the text
    /// the openers of the syntax that the module's header brings, `⟦` of `⟦◌⟧`, sorted ([`Home::opens_syntax`])
    /// The operator that the node `id` is an application of, if that is written in operator form.
    /// the operators, the module's own and others', that can be used in operator form everywhere in the module: each one's whole
    /// The own name of the constructor at `id`, if that is one of `own_names`.
    /// The paths at which `library` is mounted.
    /// The paths at which libraries are mounted for themselves, sorted by the library's name: one list for all texts. Those of undeclared libraries lead nowhere from here, and it serves [`Mounts::in_a_mark`] alone.
    /// The paths of the named blocks around the place, the nearest first, and then the empty one.
    /// the places in `paths`, in the order of the libraries' names
    /// The position is declared `{_ : A}`: no text can bind it or give its argument, and antt takes such a binder only where `A` has one value.
    /// The proposition symbol under which some definitions unfold: its kernel name, `lib.M.{g}`, which the core format writes; and those definitions,
    /// The rows of the steps that give terms, among the fewer too.
    /// the same for each module beneath it whose items can stand in a term shown to that reader: `lib.M.S.`. For
    /// The same term with each eliminator shown as the eliminator that it is: the copy that is made where no call is shown at all, and no `use` line is supposed. It is this
    /// The shortest beginning of `path` that is no folder on the way to a mount, or all of it; and the folder in which that would lie.
    /// The starts at the node `node`, the best first.
    /// The starts for whose first name `hidden` answers no: the ways that are left where the other first names are bound anew.
    /// The starts in any order; one that is given twice counts once.
    /// The starts that pass levels to the item `node`, the best first.
    /// The steps by which to work out what is passed.
    /// The systems, in order, whose faces are wider than the cofibration of the subtype that they belong to, each with that cofibration. [`Syntax::Surface`] cuts each face down to it.
    /// the tables hold no such item: a placeholder, written as it stands
    /// The term with each [`Node::Numeral`] written out as the constructors that it stands for, for a front
    /// The term with its implicit arguments, its level arguments and the types of its paths written. An operator that has such arguments is written prefix.
    /// The term with nothing marked as left out that the surface language can write (implicit arguments, and the nodes in `quiet` but for those of
    /// The text by which antt writes it, without any mark or [`ROOT_WORD`].
    /// The text from `from` to `to`, a term or a run of terms, over lines of at most the room's width: onto `lines`, each with the column at which it
    /// the text is cut before it
    /// the text is cut within it, and it has a name: what there is of it, from its opening bracket on
    /// the text is cut within it, and it has no name: its node, and what there is of it
    /// The text of a node that is written whole.
    /// The text, without any mark or [`ROOT_WORD`], for the item of the whole name `name`.
    /// the type, the term, and a name that no variable in view and no level parameter has, for the `let` that the surface syntax writes
    /// The variables and definitions under a projection, in order, whose name is read as the value's also before a dot (`Copier::knowing_what_is_no_value_before_a_dot`).
    /// The variables that the type's text on one line shows, bound in it or not, by the names that it shows them by: each once, in the order of the text. (A line
    /// The walk goes from the item's node up the tree of whole names. At the item's node stand the starts that the header gives for the item
    /// The ways to write `name` in this module other than its whole name, the best first: the header's ways for the item itself, then an own item's
    /// The whole names that `path` from the top may come to: by the mounts at the top, and then through each child at which a library is mounted. Whether a line declares the child, and who
    /// The whole text filled: as many words on a line as fit, every line but the first two columns in ([`Self::broken`]). `(lead, tail)`: how many bytes stand before
    /// their roots, in the order in which they are printed. That is also the order of their numbers: a node is copied after its parts, and the
    /// them. The last line comes first, which is the conclusion, then the others from the top. A line whose broken form does not fit what those before it have
    /// there are Πs, tuple types and record types, of which nothing is left out, and nodes that no text writes.
    /// these paths, which give arguments
    /// These steps, which begin over the parameters of a `module` line that `takes` so many levels and terms, where `given` is passed for those. With nothing given, levels
    /// These steps, worked out by `fewer`, which must come to the same and name no parameter that these do not.
    /// These ways and `more`.
    /// These ways with `applied` for the listed names that pass levels to their items, and so write an item only where its first level arguments are those.
    /// These ways, for a host's term in which the names `taken` mean something else: an own item whose short name begins with one of them is not written by that name.
    /// These ways, for a term whose level parameters may be others than the module's own: a name that passes one of those is no way.
    /// These ways, of which none is written by one of the texts `covered`. A module's start `List` may be spelled like a type that the header brings too. Behind
    /// These ways, with `all` for those that are not listed.
    /// This capped copy, for a sentence that shows only how the term begins. Its text runs to where the copy stopped, and leaves out what the whole text would leave out.
    /// This copy with the arguments written out that were shown as one mark (`Copier::folding_what_is_passed_on`).
    /// This copy, shown in the place of `stated`, a copy of a term that converts with this one's. Read plainly ([`Self::plain`]) it is `stated` still.
    /// this node, whose text began at this byte, is written
    /// This term with those ways alone for which a display of it asks by name. All else that it mentions was spelled when it was copied ([`Ref::written`]).
    /// Those of [`Behind::listed`] whose text is one of `texts`, each once.
    /// type gives too. A [`Node::Con`] of a shared
    /// type of what the cap is taken of. A [`Node::Let`] of a variable, directly under a [`Node::Lam`]: all but its type `A` and its body `u`. It is
    /// under one of the prefixes in `beneath` is another module's, and stays whole. So does a helper of a definition that is spelled like this module.
    /// value that it is [`built_from`], as in `record r { f = e }`.
    /// variables, plain references, bracketed forms
    /// ways that go down from a module's start too.)
    /// What `Display` wrote.
    /// What `use (a.b ..)` gives. [`Passes::at`] drops it on either side.
    /// What a name gives that is taken through `row`, which denotes the module of this row.
    /// What a text means by `path`, which begins at the top: the path from a library's name on. `None`: it begins with a name that is hidden.
    /// What antt writes for it where no text can name it: a mark, by which the text says of itself that it cannot be read back.
    /// what is written for it
    /// what is written mean anything else, but where a variable, a label or a `where`-bound function hides its first name, as one
    /// what is written next is noted as this, for the breaker of lines
    /// what is written next is the name by which this node refers to something
    /// What it gives is `name` itself only if the name is written whole.
    /// What stands here was not copied. It is an implicit argument that [`Syntax::Surface`] leaves out, or a part of one, for which a capped copy has no room left among
    /// what the names of the module's own items begin with: `lib.M.`
    /// what the writer noted for the breaker of lines, in the order of the text
    /// when it reads the label after it (`Copier::knowing_the_parents`). A [`Node::HCom`]: its type, which the expected type gives.
    /// where its text stands, whole
    /// where libraries are mounted for the module's text
    /// Whether [`Self::plain`] is another copy.
    /// Whether `c`, the next character of the text, stands outside every quotation. The quotation marks themselves do not.
    /// Whether `name` is an own item that a named block keeps from the place: it, or a block on the way to it, is not `pub`, or a member covers it.
    /// Whether `name` is an own item whose short name must not be written here.
    /// Whether `operand`, itself in operator form, is read back as this operator's operand at `place` with no parentheses around it
    /// Whether `word` is the name of a named block at the place; unless `alone`, also whether a named block around the place has a name so spelled.
    /// Whether `word`, written bare below the header, is read as the beginning of a use of imported syntax.
    /// Whether a copier that marks private fields met one whose record the declared types did not tell. It has no mark, and may be private all the same.
    /// Whether a mount at the top lies on `whole`, a path from a library's name on, below a place where that library stands: a mount of it, or else its name.
    /// Whether a name in it is written as if a `use` line brought it ([`Spelling::Used`]). Known only of a copy that has a plain one beside it.
    /// Whether a named block around the place declares or brings `word`.
    /// Whether how an own item is written can hang on these ways. It holds in every host's term.
    /// Whether no [`Step::Let`] stands but the first step, among the fewer too.
    /// Whether no named block around the place has taken the start's first name.
    /// Whether nothing is mounted for these texts, at the top or in their own tree.
    /// Whether one library is mounted at two places of these texts' own tree.
    /// Whether one of the paths goes on below `path`.
    /// Whether one of the starts is a module's, so that it matters where an item's module ends in its whole name ([`Home::ways_to`]).
    /// Whether some call that this shows is a stuck eliminator or a constructor in the term (`Copier::showing_calls`), or this is shown [`Self::in_the_place_of`] another.
    /// Whether some start may pass levels ([`Self::and_at_levels`]).
    /// Whether the first step names no level parameter but the first `levels`.
    /// Whether the item itself gets terms.
    /// Whether the item of that whole name is one of [`Home::operators`].
    /// Whether the last part of the whole name `name` is a name that the module's constructors share with constructors of its header ([`Ways::but_not`]),
    /// Whether the library `name` is mounted, and nothing stands at its name: so the text cannot write that.
    /// Whether the mark in `quiet` on the node `id` stays where antt prints in full. It stays on a form that the surface language reads in one spelling
    /// Whether the name at the place stands for its item at these levels alone ([`Ways::and_at_levels`]).
    /// Whether the node `id`, a composition, stands in a face of a path constructor's boundary, in the text of the constructor's own declaration
    /// Whether the roots stand in the order of their numbers, as they should: if not, nothing is known of which nodes are a leaf's.
    /// Whether the surface language writes `id` as a tuple, `(a, b)`, which has no place for a mark.
    /// which line
    /// which no reader takes
    /// whole name it then writes it behind [`ROOT_WORD`], `package.lib.M.f`, which nothing hides
    /// With it: how many names of `whole` the new library's name stands for.
    /// would be written that antt refuses when it is pasted.
    /// written applied to it, `merid a i ↦ p a i`. Such binders come last
    /// written by the name that the line gave it. The true and the false cofibration are `0 = 0` and `0 = 1`.
    /// written there, which is what antt writes; then the whole application. Or an item with a mark for its arguments (`Copier::folding_what_is_passed_on`), and the whole
    /// λ, let, →
    all: Vec<(Behind, bool)>,
    And,
    App(NodeId, NodeId),
    App,
    Applied(std::sync::Arc<str>),
    applied: std::sync::Arc<[(Start, Passes)]>,
    args: &[NodeId],
    around: std::sync::Arc<str>,
    As(std::sync::Arc<str>),
    at: Vec<Option<(usize, usize)>>,
    Atom,
    bare: impl Fn(Place, NodeId) -> bool,
    before: (usize, usize),
    Begun(NodeId, &'t str),
    Behind(std::sync::Arc<str>, u32),
    behind: Option<std::sync::Arc<Unlisted>>,
    behind_prim: Vec<(NodeId, bool)>,
    Between,
    Bind(std::sync::Arc<str>, NodeId),
    Binder,
    blocks: Option<Blocks>,
    Box([NodeId; 3], Box<[(NodeId, NodeId, NodeId)]>, NodeId),
    Bracketed,
    by_library: std::sync::Arc<[usize]>,
    ByName,
    BySort(Ref, std::sync::Arc<str>),
    calls_read: Vec<[NodeId; 3]>,
    Cap([NodeId; 3], Box<[(NodeId, NodeId)]>, NodeId),
    cap: Option<usize>,
    cases: Vec<(&'t ElimCase, Vec<&'t str>, NodeId)>,
    CLam(std::sync::Arc<str>, NodeId),
    CloseBrace,
    closed: Option<usize>,
    Closes,
    Coe(NodeId, NodeId, NodeId, NodeId),
    CofAnd(NodeId, NodeId),
    CofBot,
    CofEq(NodeId, NodeId),
    CofOr(NodeId, NodeId),
    CofSym(std::sync::Arc<str>, Box<[Ref]>),
    CofTop,
    CofType,
    Con(Item, Box<[NodeId]>),
    const ARGUMENT: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Argument));
    const ARROW: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Arrow));
    const BODY: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Binder));
    const CLOSES: Todo<'static> = Todo::Note(Note::Closes);
    const COMPONENT: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Separator));
    const FIELD: Todo<'static> = Todo::Note(Note::May(crate::lines::Joint::Field));
    const ITEM: Todo<'static> = Todo::Note(Note::Item);
    const OPENS: Todo<'static> = Todo::Note(Note::Opens);
    Core,
    covered: std::sync::Arc<[std::sync::Arc<str>]>,
    Cut,
    cut: Vec<CutLine>,
    CutShort(&'t str),
    DataTy(Ref, Box<[Level]>),
    Def(Item, Box<[Level]>),
    Dimension,
    Elim(Ref, Box<[Level]>),
    elims: Vec<(NodeId, std::sync::Arc<ElimShape>)>,
    End(NodeId, usize),
    enum Assoc {
    enum CaseBinder {
    enum Item {
    enum Node {
    enum Spelling {
    Eqn,
    escaped: bool,
    Ext(Box<[std::sync::Arc<str>]>, NodeId, NodeId),
    ExtApp(NodeId, Box<[NodeId]>),
    ExtBody(NodeId, NodeId),
    ExtLam(std::sync::Arc<str>, NodeId),
    ExtLayer(std::sync::Arc<str>, NodeId),
    FCoe(NodeId, NodeId, NodeId, NodeId),
    Field(Option<ImplicitName>),
    FieldLabel(&'t str),
    fields.len() >= 2 && (fields.iter().enumerate()).all(|(k, (f, _))| **f == *k.to_string())
    fields: &[(std::sync::Arc<str>, NodeId)],
    First,
    firsts: Firsts,
    fn add(&self, (k, place): (usize, usize), (starts, applied): &mut AtANode) {
    fn all_behind(&self) -> impl Iterator<Item = &(Behind, bool)> {
    fn all_filled(&self, (lead, tail): (usize, usize)) -> Option<Vec<String>> {
    fn arrow(&self, id: NodeId) -> Option<(&str, NodeId)> {
    fn as_far_as(&self, far: usize) -> Laid {
    fn as_it_is_carried(&self) -> Term {
    fn at(&self, path: &str) -> Option<&str> {
    fn at_a_node_behind(&self, node: &str) -> Option<&AtANode> {
    fn bare<'s>(&self, name: &'s str) -> impl Iterator<Item = &'s str> + use<'s> {
    fn break_what_was_cut(&self, laid: &mut Laid) {
    fn broken(
    fn but_behind(mut self, all: Vec<(Behind, bool)>) -> Ways {
    fn cut_lines_broken(&self, laid: &Laid, filled: bool) -> (Vec<(usize, Vec<String>)>, bool) {
    fn cut_short(&self, len: usize) -> Vec<usize> {
    fn deref(&self) -> &Self::Target {
    fn down_to<'s>(&self, short: &'s str) -> Vec<&'s str> {
    fn elim_written(&self, syntax: Syntax, id: NodeId) -> Option<ElimWritten<'_>> {
    fn eq(&self, other: &Behind) -> bool {
    fn eq(&self, other: &Passes) -> bool {
    fn eq(&self, other: &Ways) -> bool {
    fn escape_an_opener(&self, out: &mut String, from: usize) {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn from(name: &str) -> ImplicitName {
    fn from_iter<I: IntoIterator<Item = (String, String)>>(all: I) -> AtTheTop {
    fn has(&self, path: &str, name: &str) -> bool {
    fn holds_here(&self, start: &Start) -> bool {
    fn in_blocks<'s>(&self, blocks: &Blocks, short: &'s str) -> Option<Vec<&'s str>> {
    fn in_order(&self) -> bool {
    fn in_order((starts, mut applied): AtANode) -> Ways {
    fn is_a_tuple(&self, id: NodeId) -> bool {
    fn is_infix(&self, syntax: Syntax, id: NodeId) -> bool {
    fn is_laid_out(&self, id: NodeId) -> bool {
    fn is_outside(&mut self, c: char) -> bool {
    fn is_quiet(&self, syntax: Syntax, id: NodeId) -> bool {
    fn is_read_in_one_spelling(&self, id: NodeId) -> bool {
    fn lay(
    fn let_name(&self, syntax: Syntax, id: NodeId) -> Option<&std::sync::Arc<str>> {
    fn line(&self, laid: &mut Laid, indent: usize, lead: &str, text: &str, after: &str) {
    fn listed(&self) -> (&std::sync::Arc<[Start]>, &std::sync::Arc<[(Start, Passes)]>) {
    fn listed_at_levels_to(&self, node: &str) -> &[(Start, Passes)] {
    fn listed_to(&self, node: &str) -> &[Start] {
    fn mark(&self, laid: &mut Laid, indent: usize, lead: &str) {
    fn name(&self, place: usize) -> Option<&str>;
    fn named(&self, parts: [&str; 3]) -> &[(String, bool, bool)] {
    fn nest(&self, laid: &mut Laid, id: NodeId, place: (usize, &str, bool), far: (usize, usize)) {
    fn none() -> Leaves {
    fn number(&self, place: usize) -> u32;
    fn of(all: Vec<(Behind, bool)>) -> Option<std::sync::Arc<Unlisted>> {
    fn of(term: &Term) -> Leaves {
    fn opened_as(&self, syntax: Syntax, id: NodeId) -> Option<&str> {
    fn operator(&self, syntax: Syntax, id: NodeId) -> Option<Operator> {
    fn operators_text(&self) -> &str {
    fn over(paths: std::sync::Arc<[(String, String)]>) -> AtTheTop {
    fn own(&self) -> impl Iterator<Item = &(String, String)> {
    fn own<'s>(&self, short: &'s str) -> Option<Vec<&'s str>> {
    fn own_name(&self, id: NodeId) -> Option<&Ref> {
    fn own_steps_at(&self, takes: (u32, u32), given: &Passes) -> Passes {
    fn place(&self, name: &str) -> Option<usize>;
    fn places(&self) -> usize;
    fn product(&self, id: NodeId) -> Option<Vec<Part<'_>>> {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
    fn stands_in_a_face(&self, id: NodeId) -> bool {
    fn start(&self, id: NodeId) -> Option<usize> {
    fn take(from: &mut crate::wire::In<'_>) -> Option<&'static str> {
    fn take(from: &mut crate::wire::In<'_>) -> Option<AtTheTop> {
    fn take(from: &mut crate::wire::In<'_>) -> Option<Passes> {
    fn take(from: &mut crate::wire::In<'_>) -> Option<Ways> {
    fn takes(&self, path: &str, name: &str) -> bool {
    fn takes(&self, place: usize, passes: &Passes) -> bool;
    fn whole(&self, id: NodeId) -> Option<&str> {
    fn write_in_full(&mut self, after: Option<NodeId>, last: NodeId) -> bool {
    fn write_paths_in_full(&mut self, nodes: std::ops::Range<usize>) {
    fn written_by_the_top<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
    fn written_cases(&self) -> impl Iterator<Item = (usize, &ElimCase)> {
    for (at, c) in text.char_indices() {
    for (at, c) in text.char_indices() {
    for (depth, from, to, _) in &groups {
    for (id, _) in &parts {
    for (id, _) in parts.iter().filter(|(id, _)| !projected_from.contains(id)) {
    for (id, _, field) in &term.marked_fields {
    for (id, range) in parts {
    for (id, written) in &term.elims {
    for (node, at) in term.nodes.iter().zip(&shape.at) {
    for c in inner.chars() {
    for c in text.chars() {
    for far in 1..=room.lines {
    for id in laid_out.keys() {
    for id in untyped {
    for keep in (0..=deepest).rev() {
    for piece in crate::atoms::pieces(name) {
    found
    found
    found.retain(|(_, name)| met.insert(*name));
    found.sort_unstable();
    From(u32),
    HCom([NodeId; 3], Box<[(NodeId, NodeId)]>, NodeId),
    head: &str,
    head: NodeId,
    home: Home,
    Hypothesis(bool),
    I0,
    I1,
    id
    if !(0..term.nodes.len()).any(|id| of_a_blank(NodeId(id as u32)).is_some()) {
    if !(cut && syntax == Syntax::Surface && any_left_out) {
    if !best.whole
    if !leaves.in_order() {
    if *position.name != *x {
    if cut {
    if shapeless && !best.whole {
    if shapeless && text.len() <= room.width {
    if term.elim_written(syntax, id).is_some() {
    if term.nodes.iter().any(left_out)
    if text.ends_with(crate::print::CUT_MARKER) {
    if text.len() <= room && open.is_empty() {
    ILam(std::sync::Arc<str>, NodeId),
    Implicit(ImplicitName, NodeId, bool),
    implicit_binders: Vec<(NodeId, ImplicitName)>,
    ImplicitPi(ImplicitName, NodeId, NodeId),
    in_faces: Vec<NodeId>,
    infix: Vec<(NodeId, Operator)>,
    InS(NodeId),
    is_told(term, u, syntax) || syntax == Syntax::Surface && term.is_quiet(syntax, app)
    Item(&'t Item),
    Item,
    IType,
    Known(Ref),
    Label(&'t str),
    label: &str,
    labels: Option<NameWriter>,
    labels: Option<NameWriter>,
    labels: Option<NameWriter>,
    labels: Option<NameWriter>,
    labels: Option<NameWriter>,
    labels: Option<NameWriter>,
    labels: Option<NameWriter>,
    Lam(std::sync::Arc<str>, NodeId),
    LamP(NodeId, NodeId),
    Last,
    lay_out(
    lay_out(syntax, term, names, labels, None, None, None)
    lay_out(syntax, term, None, None, None, Some(&mut parts), None);
    lay_out(syntax, term, None, None, Some(&mut names), None, None);
    lay_out(Syntax::Core, term, names, labels, None, None, None)
    leads_down: bool,
    LeafEnd(usize),
    leaves: &mut Leaves,
    Left,
    lent.any(|name| {
    lent: Vec<std::sync::Arc<str>>,
    let (f, a0) = applied(f)?;
    let (f, a1) = applied(id)?;
    let (k, base) = (bases.iter().enumerate().rev())
    let (mut depth, mut quoting) = (0usize, Quoting::default());
    let (mut depth, mut quoting) = (0usize, Quoting::default());
    let (mut end, mut closers) = (0, String::new());
    let (mut found, mut met) = (Vec::new(), std::collections::BTreeSet::new());
    let (mut left_out, mut untyped) = (Vec::new(), Vec::new());
    let (mut names, syntax) = (Vec::new(), Syntax::Surface);
    let (mut open, mut quoting): (Vec<char>, _) = (Vec::new(), Quoting::default());
    let (mut open, mut quoting): (Vec<usize>, _) = (Vec::new(), Quoting::default());
    let (mut parts, mut notes) = (Vec::new(), Vec::new());
    let (mut parts, syntax) = (Vec::new(), Syntax::Surface);
    let (mut text, cut) = lay_out_once(
    let (mut variables, mut in_marks): (Found, Found) = Default::default();
    let (noting, parting) = (noted.as_deref_mut(), parts.as_deref_mut());
    let (open, close) = brackets(position);
    let (places, before) = (args.len(), s.len());
    let (syntax, id) = (Syntax::Surface, before_the_dot(term, id));
    let an_item = |item: &Item, out: &mut String| match item {
    let any_left_out = (term.quiet.iter()).any(|id| !term.is_read_in_one_spelling(*id))
    let applied = |id: NodeId| match nodes[id.0 as usize] {
    let bases: Vec<Option<NodeId>> = fields.iter().map(|it| kept_from(nodes, it)).collect();
    let by_a_name =
    let cap = term.cap.unwrap_or(usize::MAX);
    let close_brace = || match syntax {
    let cut = stopped.is_some() || out.len() > cap;
    let deepest = groups.iter().map(|group| group.0).max().unwrap_or(0);
    let dotted = |sort: &Ref| Ref {
    let free = |name: &str| !is_lent_behind(term.lent.iter().map(|it| &**it), name, label);
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let jointing = joints.as_deref_mut();
    let kept = |base: NodeId| (bases.iter().flatten()).filter(move |b| one_path(nodes, base, **b));
    let labels = labels.or(Some(crate::print::a_label_as_it_is));
    let laid_out: std::collections::BTreeMap<_, _> = parts.into_iter().collect();
    let left_out =
    let left_out =
    let left_out = |node: &Node| matches!(node, Node::Implicit(_, _, true));
    let level = |id: NodeId| {
    let level = |id| Some(of[of.binary_search_by_key(id, |it| it.0).ok()?].1 as usize);
    let mark = LEFT_OUT_OF_A_SHAPE;
    let mark_of = |item: &Item| match item {
    let mut after_a_part = false;
    let mut again = |written: &Term, leaves: &mut Leaves| {
    let mut args = args.iter();
    let mut at = vec![None; term.nodes.len()];
    let mut best = shape.as_far_as(0);
    let mut chain = Vec::new();
    let mut chain = Vec::new();
    let mut found: Vec<(usize, &str)> = (parts.iter())
    let mut given_up = vec![0usize; deepest + 2];
    let mut groups: Vec<(usize, usize, usize, Option<char>)> = Vec::new();
    let mut id = id;
    let mut k = 0;
    let mut leaves = match (term.cap, syntax) {
    let mut met = std::collections::BTreeSet::new();
    let mut noted = Vec::new();
    let mut notes = Vec::new();
    let mut out = String::new();
    let mut parts = Vec::new();
    let mut parts = Vec::new();
    let mut parts = Vec::new();
    let mut parts = Vec::new();
    let mut projected_from = std::collections::BTreeSet::new();
    let mut root = *base;
    let mut s: Vec<Todo<'_>> = Vec::new();
    let mut shown: std::collections::BTreeMap<NodeId, usize> = (laid_out.iter())
    let mut stopped = None;
    let mut todo = vec![N(term.root, Prec::Binder)];
    let mut word = Chain::default();
    let mut written = term.clone();
    let names = names.or(Some(crate::print::as_it_is));
    let Node::Proj(base, f) = &nodes[v.0 as usize] else {
    let of = &term.of_the_context;
    let of_a_blank = |id: NodeId| {
    let once = |mut found: Found| {
    let open_brace = |first: &str| match syntax {
    let own = term.operator(syntax, id);
    let r = match term.node(id) {
    let reference = |r: &Ref, out: &mut String| {
    let settled = chain.into_iter().rev().map(|(id, label)| {
    let shape = Shape {
    let shape = Shape {
    let shapeless = !shape.is_laid_out(term.root);
    let syntax = Syntax::Surface;
    let text = lay_out(
    let text = lay_out(
    let text = lay_out(syntax, term, names, labels, None, None, Some(&mut notes));
    let text = lay_out(syntax, term, names, labels, None, Some(&mut parts), None);
    let text = lay_out(syntax, term, names, labels, Some(&mut noted), None, None);
    let text = lay_out(syntax, term, None, None, None, Some(&mut parts), None);
    let whole = parts.into_iter().filter(|(_, at)| at.end != usize::MAX);
    let write = |w: Option<NameWriter>, name: &str, out: &mut String| {
    Let(std::sync::Arc<str>, NodeId, NodeId, NodeId),
    Let(u64, u32),
    lets: Vec<(NodeId, std::sync::Arc<str>)>,
    Levels(&'t [Level]),
    Levels(Vec<Option<antt_terms::level::Level>>),
    Line(NodeId),
    line: usize,
    lines.iter().map(|line| line.len() + 5).sum()
    lines: Vec<String>,
    listed: std::sync::OnceLock<Listed>,
    Lit(Box<str>),
    loop {
    loop {
    loop {
    loop {
    Lost(Box<str>),
    Lost,
    marked_fields: Vec<(NodeId, u32, Ref)>,
    match (
    match head {
    match nodes[applied(f)?.1.0 as usize] {
    match open {
    match term.is_quiet(syntax, id) {
    match term.node(b) {
    match term.node(body) {
    match term.node(id) {
    match term.node(id) {
    match text[..end].trim_end() {
    matches!(last, '-' | '!')
    matches!(next, '-' | '!')
    May(crate::lines::Joint),
    met: Vec<Cells<Cells<std::sync::OnceLock<Box<AtANode>>>>>,
    Meta(u32),
    motives: Vec<NodeId>,
    move |place, operand| {
    mut joints: Option<&mut Vec<(usize, Note)>>,
    mut joints: Option<&mut Vec<(usize, Note)>>,
    mut lent: impl Iterator<Item = &'n str>,
    mut noted: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    mut noted: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    mut parts: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    mut parts: Option<&mut Vec<(NodeId, std::ops::Range<usize>)>>,
    Name(&'t str),
    name: &'t str,
    NameOf(NodeId),
    names.into_iter().filter_map(|(id, _)| match term.node(id) {
    names: Option<NameWriter>,
    names: Option<NameWriter>,
    names: Option<NameWriter>,
    names: Option<NameWriter>,
    names: Option<NameWriter>,
    names: Option<NameWriter>,
    names: Option<NameWriter>,
    names: std::sync::Arc<[(String, bool, bool)]>,
    Node(NodeId, Prec),
    nodes, root, cap, home, quiet, own_names, elims, infix, opened, lets, implicit_binders, behind_prim, wider_faces, marked_fields, untold_field, in_faces, values, of_the_context, lent, plain, plain_has_its_calls, supposes_a_line, calls_read,
    nodes: &[Node],
    nodes: Vec<Node>,
    Non,
    Note(Note),
    notes: Vec<(usize, Note)>,
    Number(u32),
    Numeral(Box<str>, Box<[Item; 2]>),
    of_the_context: Vec<(NodeId, u32)>,
    Op,
    open: usize,
    opened: Vec<(NodeId, std::sync::Arc<str>)>,
    Opens,
    operator_written(term, id, syntax).is_some_and(|its| {
    Or,
    OutOfReach(std::sync::Arc<[Applying]>),
    OutS(NodeId),
    own_names: Vec<(NodeId, Ref)>,
    Parted(NodeId, NodeId),
    parts.sort_by_key(|(_, at)| at.start);
    Path(Option<std::sync::Arc<str>>, NodeId, NodeId, NodeId),
    PathCon(Item, Box<[Level]>),
    paths: std::sync::Arc<[(String, String)]>,
    Pi(Option<std::sync::Arc<str>>, NodeId, NodeId),
    plain: Option<Box<Term>>,
    plain_has_its_calls: bool,
    Prf,
    PrfType(NodeId),
    Proj(NodeId, std::sync::Arc<str>),
    Proj,
    Projected(&'t str),
    pub a_part: bool,
    pub alone: Option<(usize, Vec<usize>)>,
    pub assoc: Assoc,
    pub beneath: Vec<std::sync::Arc<str>>,
    pub binders: Vec<CaseBinder>,
    pub bytes: usize,
    pub cases: Vec<ElimCase>,
    pub children: std::sync::Arc<[(String, String)]>,
    pub constructor: Item,
    pub declared: std::sync::Arc<[String]>,
    pub fixities: std::sync::Arc<[(std::sync::Arc<str>, Fixity)]>,
    pub fixity: Option<Fixity>,
    pub fn a_block_has(&self, word: &str, alone: bool) -> bool {
    pub fn a_block_keeps(&self, name: &str) -> bool {
    pub fn a_block_takes(&self, word: &str) -> bool {
    pub fn a_library_is_several_children(&self) -> bool {
    pub fn all_given(&self) -> bool {
    pub fn among_blocks(&mut self, mut names: Vec<(String, bool, bool)>) {
    pub fn and(self, mut more: Vec<Start>) -> Ways {
    pub fn and_at_levels(mut self, mut applied: Vec<(Start, Passes)>) -> Ways {
    pub fn and_behind(self, mut all: Vec<Behind>) -> Ways {
    pub fn as_a_beginning(mut self) -> Term {
    pub fn at(&self, takes: (u32, u32), given: &Passes) -> Passes {
    pub fn at_levels_to<'s>(
    pub fn at_other_parameters(mut self) -> Ways {
    pub fn bear_on_own_items(&self) -> bool {
    pub fn begins_below(&self, levels: u32) -> bool {
    pub fn below_as_written(&self, whole: &str) -> Option<(String, usize)> {
    pub fn binder(&self) -> Option<u64> {
    pub fn but_no_own_item_by(mut self, mut taken: Vec<std::sync::Arc<str>>) -> Ways {
    pub fn but_not(mut self, mut covered: Vec<std::sync::Arc<str>>) -> Ways {
    pub fn by(steps: impl IntoIterator<Item = Step>) -> Passes {
    pub fn by_way_of(&self, fewer: &[Step]) -> Passes {
    pub fn calls_that_wait<'t, R>(
    pub fn cap(&self) -> Option<usize> {
    pub fn child(&self, child: &str) -> Option<&(String, String)> {
    pub fn child_of(&self, parent: &str, child: &str) -> Option<&(String, String)> {
    pub fn cover(&self, whole: &str) -> bool {
    pub fn fewest(&self) -> &[Step] {
    pub fn first_names(&self) -> std::collections::BTreeSet<&str> {
    pub fn fixity(&self, name: &str) -> Option<Fixity> {
    pub fn given_for(&self, levels: &[antt_terms::level::Level]) -> Option<(Passes, usize)> {
    pub fn given_for(&self, takes: u32, wanted: &Passes) -> Option<Passes> {
    pub fn gives_terms(&self) -> bool {
    pub fn has(&self, number: u32) -> bool {
    pub fn has_a_field_of_no_known_record(&self) -> bool {
    pub fn has_blocks(&self) -> bool {
    pub fn has_no_later_let(&self) -> bool {
    pub fn hide(&self, name: &str) -> bool {
    pub fn home(&self) -> &Home {
    pub fn implicit_position(&self, id: NodeId) -> Option<&ImplicitName> {
    pub fn in_a_mark<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
    pub fn in_full_with_whole_operators_kept(&self) -> Term {
    pub fn in_its_block<'s>(&self, name: &'s str) -> &'s str {
    pub fn in_operator_form(&self, name: &str) -> bool {
    pub fn in_the_place_of(mut self, stated: &Term) -> Term {
    pub fn is_an_outermost_block(&self, name: &str) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn is_out_of_reach(&self) -> bool {
    pub fn is_same(&self) -> bool {
    pub fn leads_down(&self) -> bool {
    pub fn less(&self, hidden: &dyn Fn(&str) -> bool) -> Ways {
    pub fn less_these<'n>(&self, names: impl Iterator<Item = &'n str>) -> Option<Ways> {
    pub fn levels(&self) -> &[Option<antt_terms::level::Level>] {
    pub fn lie_below(&self, path: &str) -> bool {
    pub fn listed(&self) -> impl Iterator<Item = (String, u32)> {
    pub fn listed_among<'t>(&self, texts: impl Iterator<Item = &'t str>) -> Vec<(String, u32)> {
    pub fn mark(&self, names: Option<NameWriter>, mounts: &Mounts) -> Option<String> {
    pub fn marked_fields(&self, id: NodeId) -> impl Iterator<Item = (usize, &Ref)> {
    pub fn meant(&self, path: &str) -> Option<String> {
    pub fn named(name: &str, fixity: Option<Fixity>) -> Operator {
    pub fn new(levels: Vec<Option<antt_terms::level::Level>>) -> Passes {
    pub fn new(mut starts: Vec<Start>) -> Ways {
    pub fn node(&self, id: NodeId) -> &Node {
    pub fn nodes(&self) -> impl Iterator<Item = &Node> {
    pub fn of(takes: u32, passes: &Passes) -> Gives {
    pub fn of<'s>(&'s self, library: &'s str) -> impl Iterator<Item = &'s str> {
    pub fn of_text(text: &str, row: &dyn Fn(&str) -> Option<u32>) -> Option<Passes> {
    pub fn only_a_child(&self, name: &str) -> Option<&str> {
    pub fn opens_syntax(&self, word: &str) -> bool {
    pub fn outermost_blocks(&self) -> impl Iterator<Item = &str> {
    pub fn own_libraries(&self) -> std::collections::BTreeSet<&str> {
    pub fn past_the_folders<'p>(&self, path: &'p str) -> (&'p str, &'p str) {
    pub fn path(&self) -> String {
    pub fn paths_around(&self) -> impl Iterator<Item = &str> + Clone {
    pub fn plain(&self) -> &Term {
    pub fn rank(text: &str) -> (usize, usize, &str) {
    pub fn read(text: &str) -> Option<Gives> {
    pub fn readings(&self, path: &str) -> impl Iterator<Item = String> {
    pub fn reads_otherwise_plainly(&self) -> bool {
    pub fn root(&self) -> NodeId {
    pub fn rows(&self) -> impl Iterator<Item = u32> {
    pub fn same() -> Passes {
    pub fn shares_with_the_header(&self, name: &str) -> bool {
    pub fn short<'s>(&self, name: &'s str) -> &'s str {
    pub fn shows_a_call_that_was_read(&self) -> bool {
    pub fn stand_in(&mut self, path: &str) {
    pub fn starts(&self) -> impl Iterator<Item = &Start> {
    pub fn steps(&self) -> &[Step] {
    pub fn supposes_a_line(&self) -> bool {
    pub fn takes_bare(self, place: Place, operand: Operator) -> bool {
    pub fn text(&self) -> std::borrow::Cow<'_, str> {
    pub fn text(&self, name: &dyn Fn(u32) -> String) -> String {
    pub fn text<'s>(&'s self, name: &'s str) -> std::borrow::Cow<'s, str> {
    pub fn texts<'s>(&'s self, name: &'s str) -> impl Iterator<Item = &'s str> {
    pub fn texts_before_a_constructor<'s>(
    pub fn then(self, label: &str) -> (Chain, bool) {
    pub fn through(&self, row: &Gives) -> Gives {
    pub fn to<'s>(&'s self, node: &str) -> impl Iterator<Item = &'s Start> + use<'s> {
    pub fn wanting() -> Passes {
    pub fn ways_to(&self, name: &str, own: Option<u32>) -> Vec<Spelling> {
    pub fn whole(&self, path: &str) -> Option<(String, usize)> {
    pub fn whole_below(&self, whole: &str) -> Option<(String, usize)> {
    pub fn with_every_implicit_written(&self) -> Term {
    pub fn with_no_fold(mut self) -> Term {
    pub fn with_numerals_written_out(&self) -> Term {
    pub fn written<'s>(&'s self, name: &'s str) -> &'s str {
    pub fn written<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
    pub fn written_where(
    pub for_themselves: std::sync::Arc<[(String, String)]>,
    pub gives: Gives,
    pub in_marks: Vec<String>,
    pub indices: usize,
    pub instance: bool,
    pub items: std::sync::Arc<dyn Many>,
    pub leads: bool,
    pub level: u32,
    pub levels: Option<Passes>,
    pub lines: usize,
    pub lines: Vec<String>,
    pub module: bool,
    pub module: std::sync::Arc<str>,
    pub module: String,
    pub motives: usize,
    pub mounts: Mounts,
    pub name: std::sync::Arc<str>,
    pub name: std::sync::Arc<str>,
    pub node: std::sync::Arc<str>,
    pub of: String,
    pub openers: std::sync::Arc<[String]>,
    pub operators: std::sync::Arc<[std::sync::Arc<str>]>,
    pub parameters: usize,
    pub passes: Passes,
    pub past: u32,
    pub prefix: std::sync::Arc<str>,
    pub private: bool,
    pub rest: String,
    pub rooted: bool,
    pub takes: u32,
    pub text: std::sync::Arc<str>,
    pub text: std::sync::Arc<str>,
    pub top: AtTheTop,
    pub trails: bool,
    pub variables: Vec<String>,
    pub ways: Ways,
    pub whole: bool,
    pub width: usize,
    pub written: Spelling,
    pub(crate) fn beside_the_plain(mut self, plain: Term, (calls, used): (bool, bool)) -> Term {
    pub(crate) fn first_free(
    pub(crate) fn has_no_name(&self) -> bool {
    pub(crate) fn is_own_and_not_bare(&self, name: &str) -> bool {
    pub(crate) fn new(nodes: Vec<Node>, root: NodeId, cap: Option<usize>, home: Home) -> Term {
    pub(crate) fn some_pass_levels(&self) -> bool {
    pub(crate) fn with_elims(mut self, elims: Vec<(NodeId, std::sync::Arc<ElimShape>)>) -> Term {
    pub(crate) fn with_implicit_binders(mut self, binders: Vec<(NodeId, ImplicitName)>) -> Term {
    pub(crate) fn with_implicits_shown(&self) -> Term {
    pub(crate) fn with_infix_nodes(mut self, nodes: Vec<(NodeId, Operator)>) -> Term {
    pub(crate) fn with_lets(mut self, lets: Vec<(NodeId, std::sync::Arc<str>)>) -> Term {
    pub(crate) fn with_marked_fields(
    pub(crate) fn with_nodes_in_faces(mut self, nodes: Vec<NodeId>) -> Term {
    pub(crate) fn with_opened_names(mut self, names: Vec<(NodeId, std::sync::Arc<str>)>) -> Term {
    pub(crate) fn with_own_names(mut self, names: Vec<(NodeId, Ref)>) -> Term {
    pub(crate) fn with_quiet_nodes(mut self, nodes: Vec<NodeId>) -> Term {
    pub(crate) fn with_the_calls_read(mut self, calls: Vec<[NodeId; 3]>) -> Term {
    pub(crate) fn with_the_contexts_variables(mut self, nodes: Vec<(NodeId, u32)>) -> Term {
    pub(crate) fn with_what_takes_a_dot(
    pub(crate) fn with_wider_faces(mut self, systems: Vec<(NodeId, NodeId)>) -> Term {
    pub(crate) fn with_words_behind_prim(mut self, mut nodes: Vec<(NodeId, bool)>) -> Term {
    quiet: Vec<NodeId>,
    Rec(Box<[(std::sync::Arc<str>, NodeId)]>),
    RecordTy(Ref, Box<[Level]>),
    RecTy(Box<[FieldOfAType]>),
    Ref(&'t Ref),
    Right,
    room: Room,
    room: Room,
    room: Room,
    root: NodeId,
    roots: Vec<NodeId>,
    s.extend([Todo::Text(" "), open, Todo::Label(&position.name)]);
    s.push(close);
    s: &mut Vec<Todo<'t>>,
    Same,
    scrutinee: NodeId,
    settled.collect()
    shape.all_filled((lead, tail))
    shape.break_what_was_cut(&mut best);
    shown: usize,
    Sibling(NodeId, NodeId),
    Some(ByShape {
    Some(inner)
    some_pass_levels: bool,
    starts: std::sync::Arc<[Start]>,
    std::iter::once("").chain(name.match_indices('.').map(|it| &name[..=it.0]))
    stopped: bool,
    SubTy(NodeId, NodeId, NodeId),
    supposes_a_line: bool,
    Surface,
    syntax == Syntax::Core && matches!(term.node(id), Node::ExtApp(..))
    syntax == Syntax::Surface
    syntax == Syntax::Surface && matches!(term.node(sys), Node::Sys(_))
    syntax: Syntax,
    syntax: Syntax,
    syntax: Syntax,
    syntax: Syntax,
    syntax: Syntax,
    syntax: Syntax,
    syntax: Syntax,
    Sys(Box<[(NodeId, NodeId)]>),
    taken: Option<std::sync::Arc<[std::sync::Arc<str>]>>,
    TCoe(
    term
    term.quiet.extend(left_out);
    term.quiet.sort_unstable();
    term: &'t Term,
    term: &Term,
    term: &Term,
    term: &Term,
    term: &Term,
    term: &Term,
    term: &Term,
    term: &Term,
    Terms(u32),
    Text(&'t str),
    text.ends_with(crate::print::CUT_MARKER)
    text.split_once('.').map_or(text, |(first, _)| first)
    text.starts_with('(') && depth > 0
    text: &'t str,
    text: (usize, usize),
    The(NodeId, NodeId, std::sync::Arc<str>),
    Through(std::sync::Arc<str>),
    Times(Box<[(Option<std::sync::Arc<str>>, NodeId)]>),
    Times,
    TooLong(Box<str>),
    Tube(NodeId),
    type Found = Vec<(usize, String)>;
    type Target = [(String, String)];
    Type(Level),
    Unbound(u32),
    Uncopied,
    Univalence(&'static str, Box<[NodeId]>),
    until: Option<char>,
    untold_field: bool,
    use crate::names::{Made, made_first};
    use Todo::{
    Used(std::sync::Arc<str>, Option<Fixity>),
    values: Vec<NodeId>,
    Var(u32, Ref),
    while !(term.is_infix(syntax, id) || by_a_name(id))
    while let Node::Proj(of, _) = &nodes[root.0 as usize] {
    while let Node::Proj(u, f) = term.node(id)
    while let Some(next) = todo.pop() {
    while let Some(written) = written_for(term, id, syntax) {
    Whole(&'t str, Option<NodeId>),
    Whole,
    whole: bool,
    wider_faces: Vec<(NodeId, NodeId)>,
    Written(std::sync::Arc<str>),
    written: Vec<(bool, Option<usize>)>,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
    })
    })
    });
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default, Debug)]
#[derive(Clone, Default, Debug)]
#[derive(Clone, Default, PartialEq, Eq, Debug)]
#[derive(Clone, Default, PartialEq, Eq, Debug)]
#[derive(Clone, Default, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Debug)]
#[derive(Default)]
) -> (String, bool) {
) -> (String, Vec<(NodeId, std::ops::Range<usize>)>) {
) -> (String, Vec<std::ops::Range<usize>>) {
) -> bool {
) -> Option<(usize, NodeId)> {
) -> Option<ByShape> {
) -> Option<Vec<String>> {
) -> String {
) -> String {
) {
);
);
);
);
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (No name is imported for the whole file: a test in antt-elab reads this file's type definitions to see
//! A core term as data, and antt's spelling of it.
//! arena into a [`Term`], which owns everything it holds. [`layout`] then spells a `Term` in the core text
//! format. A front end with another syntax writes its own function in `layout`'s place.
//! Printing a term takes two steps. [`crate::copy::Copier`] walks a kernel term and copies it out of the
//! reader of the surface language: [`Syntax::Surface`].)
//! that none can hold a handle into a session.)
//! The two together print what `crate::print::Printer` prints, byte for byte. ([`layout_as`] spells two forms otherwise for a
///
///
/// ([`Chain::then`]).
/// ([`LEFT_OUT_OF_A_SHAPE`]), then what stands in the next, until it fits. So what is left still shows the term's shape: `f (…) x`. What is no longer
/// (`parts`); and before which bytes a line may be broken, a list opens and closes, and an item begins (`joints`, for [`crate::lines`]).
/// (`tests/lex.rs`, `the_lexer_says_what_a_brace_is_kept_from`).
/// (and not, say, where the copy was cut).
/// [`in_operator_form`]'s `bare`, for the application `id`.
/// [`lay_out`]'s text, and whether it is cut. What it notes as it writes, if it is asked to: where names are written (`noted`); where each node is written
/// [`layout_as`]'s text, and the bytes of each node that the text writes whole, without the parentheses around it. So a run of
/// [`layout_as`]'s text, and where it names what the term refers to: for each variable, definition, constructor,
/// [`layout`] for a reader of `syntax`.
/// [`lines_by_shape`]'s answer.
/// [`Mounts::top`], in the order of the paths.
/// [`Term::elim_written`]'s answer: each case with its binders' names and its body.
/// ` {position = x}` where the two differ.
/// `alone`: where nothing is computed at the other types of the block, the one motive and the cases that are written, by their places among
/// `motives` and `cases`.
/// `None`: there is nothing to lay out. The type is no function type and no product (or it is a function type whose codomain stands in brackets, or to
/// `Q.x` for each row `x` of the table behind `Q`, an item of that module or one that it passes on from another.
/// `room` is too small, are in the code below. At most `room.lines` lines, if that is two or more, and at most `room.bytes` bytes.
/// `term` in the core text format, its names written through `names` and a field's name, where the field is
/// `term`, without the `let`s whose value is a metavariable with its spine, or whose type is written `_`, and whose variable the surface's text does not show. antt reads a metavariable as a blank, and only
/// `text`, a term on one line, in at most `room` bytes. What stands in its innermost brackets, round, curly or square, gives way to `…`
/// A bracket inside a string or an escaped name `«…»` is none. A text that was cut short before, and so leaves brackets open, has them closed behind
/// A constructor as a case names it, and what the case's pattern names, in order: what its method binds, and then [`CaseBinder::Applied`].
/// A core term copied out of the arena. It holds no handle into a session.
/// A definition or a constructor that a term mentions.
/// A field of a [`Node::RecTy`]: its label, its type, and the name that binds it if the label does not, `x as x' : A` (only in the surface's part of a [`Node::Parted`]).
/// A line of a display that was cut for width, and whose text stands in [`Shape::text`]: it may be broken instead ([`Shape::break_what_was_cut`]).
/// a mark, also if it fits. So the brackets of what this gives are balanced. (A `room` under four bytes gives the mark.)
/// A node of a [`Term`]. Of two, the one made later is the greater.
/// A part of a product.
/// A path to an item through rows that give arguments: `use (module {σ}).{rest}` brings it at what `gives` comes to.
/// A position in braces.
/// a subtype that is a codomain stands in parentheses: it is not to be read with the binder before it.
/// A term with its text on one line, and where in that text each node stands (without the brackets around it).
/// A term's whole text FILLED: as many words on a line as fit the room's width, every line but the first two columns in. The lines are the text with line breaks in
/// A type laid out BY THE SHAPE OF ITS PROOFS: a line for each thing that a proof of it supplies or is given. The rules, with what is left out where
/// A universe level, as antt writes it, its parameters' names already written as the copier was told to
/// A use of a name that cannot be renamed: an item's, a label's.
/// among them.
/// An operator's fixity, as a fixity line of the surface language states it: `infixl 6`.
/// and `C`. Everything that [`Syntax::Surface`] leaves out of a leaf rests on the application that it stands in, which lies inside the leaf; on a binder
/// argument is left out, as its function; a partial element, a λ at `{_ : A}` or a `let` that is written as its body, as the body; an `in_s`, an `out_s` or a projection that is not
/// argument tells, or the type of such a `let`. Of a `let` that stays, a type that holds a mark, or a name that antt made (with an `@`), is written `_`, unless the variable is applied, projected from or eliminated.
/// as it would be in the whole text.
/// at which its name is written (a constructor written by its sort: `X.c` whole). Binders and labels are not
/// At which precedence the head of an application, or of `@`, is written: as `print.rs`'s function
/// Beside them may stand fewer steps that come to the same ([`Passes::by_way_of`]). Two are equal if their own steps are.
/// Binding strength of a printed form, for parentheses (weakest first).
/// bytes that is none of these is no part of the term, though it may read like one: `g x` in `f g x`.
/// component stays in parentheses: `A × (B × C)` and `A × B × C` are different types.)
/// data type, record type and eliminator in the text, in the text's order, the node and the bytes of the text
/// declared, given or projected, through `labels` (`None`: as they are). It does not recurse, so a
/// Fails on steps that give terms.
/// fixity, if it has one.
/// From this column on, what follows a run of arrows stands in the run's own column.
/// goes by the nodes that are written: what stands only in an implicit argument that the surface syntax leaves out, or after a cut, is not counted.
/// How a function type's codomain `b` must bind. In the surface syntax `(i : 𝕀) → A [ φ ↦ u ]` is ONE form, the extension type. So
/// How a name is written into the format that a text is meant to be read back by.
/// How a use of an item is written ([`Ref::written`]). It is settled where the term is copied, since it hangs on the names in view there.
/// How an operator associates (`infix`, `infixl`, `infixr`).
/// How many bytes `lines` take of a [`Room`].
/// How many bytes the labels of a chain of projections take at most in one word, with their dots.
/// How much room a display by shape has ([`lines_by_shape`]): how many lines, and how many bytes a line, its indentation among them.
/// How the mark ends that stands for the arguments which are passed on to an item, `‹g..›` (`Copier::folding_what_is_passed_on`).
/// If `body`, which stands directly under `λ x.`, is the `let _ : A = x in u` that keeps the binder's annotation (`Term`'s `quiet`): `A` and `u`.
/// In [`Shape::at`]: the text was cut before the node's end.
/// it. It is for a text that stands under or beside a goal's own form, and is to take few lines. `(lead, tail)`: how many bytes the caller writes before the first line on that
/// its place, that it is read back as that operand without them.
/// Likewise between `last` and a closing brace after it: `-}` closes a block comment and `!}` a probe. These count only inside a comment or a probe,
/// line, and after the last. `None` if something is left out of the text, here or by whoever made the term, if a word is wider than a line, or if the lines take
/// line, where the space does no harm). Whoever writes a brace group for that language asks this. A test in `antt-elab` checks it against the lexer
/// module: `x` for the item `lib.M.x` after `use lib.M.{x}`; `M` for the module `lib.M` after `use lib.M`, or `Q` after `use lib.M as Q`;
/// more than an application stands in parentheses, unless it is in operator form itself and `bare` says of it, at
/// more than the room has.
/// motives there are (one for each type of a `mutual` block), the constructors in the order of their methods, and how many indices come before the scrutinee.
/// named, `A × B`, is: `×` is read as an operator. (One with a named component, `(x : A) × B`, binds its name to the end of the
/// next one counts ([`Home::written_where`]).
/// not the item's module. (A symbol does stand behind its module's name.)
/// Nothing is stored for a place. A nearer name that is spelled like a start's first name hides the start there, and the
/// of its module, and its helpers are not the child's.
/// of this name, which says why.
/// One form of core syntax. A binder holds the name chosen for it, which nothing in its scope hides.
/// One text of [`Ways`] for each first name, sorted by that name. It is made when it is first asked for.
/// One word: `1:1,0+1` is `{ℓ₀ + 1}` over one parameter ([`Passes::text`] with commas for spaces), and `1:=` gives terms.
/// Puts on `s` the operator `name`, which the node `head` refers to, with `args` in its places: `a + b` for `◌+◌`. An argument that is
/// run of terms that it stands in, and keeps its parentheses wherever it is an operand or a domain.)
/// something other than a brace and what follows: `{-` opens a block comment wherever it stands, and `{!` a probe (except after the dot of a `use`
/// Tells which characters of a term's text stand in a string or in an escaped name `«…»`, where a bracket is none. In a string `\` escapes the character after it.
/// term of any depth is safe. A term copied with `Copier::with_output_cap(bytes)` is cut at `bytes`, and the
/// text then ends in `crate::print::CUT_MARKER`.
/// than the mark stays: `[]` and `(x)` are not emptied. If the text is too long with every bracket emptied, as much of its beginning is kept as fits, and ` …` follows.
/// that is printed earlier, with its type; or on a line of the goal's context. Nothing rests on a later leaf. So a leaf that a cut text shows whole is read
/// the `Debug` form of its errors for the metavariables that they show.
/// The arguments of `f {a} a0 a1`, if the node `id` is that.
/// The beginnings of `name` that end in a dot, from the empty one on.
/// The beginnings of the kernel name `whole` that may be the name of the item's module, the longest first: the first that is a module's name is it. A definition may be spelled like a child
/// The binder `x` of a λ at the implicit position `position` ([`Term::implicit_position`]), in the position's brackets: ` {x}`, or
/// The brackets in which the surface language writes what stands at the implicit position `x`, its name first.
/// The chain of projections that the surface syntax writes for the projection `id`, the innermost first. With each: whether what stands before its dot is put in parentheses
/// The chains of projections from a variable of the context that `term`'s text in the surface syntax shows, as far as the text goes: the variable's level, and the labels that are
/// The first name of a dotted text, through which the text is read.
/// The items of a module, where they are too many to list. Each has a place.
/// The labels that stand in one word at the end of a chain of projections: how many bytes they take.
/// The LEAVES of a term: what stands under its Πs, its tuple types and its record types, from the root down. `(x : A) → B x × C` has three: `A`, `B x`
/// The level arguments `ls` of the head `id` that are written.
/// The level of the built-in `×`, which the surface language reads as an operator, `infixr 2` (spec §2.3).
/// The lines of one run of [`Shape::as_far_as`].
/// The module that a term is shown to a reader of (`Copier::at_home`). The default is no module.
/// The most bytes that a line of a display keeps free for closing brackets of the layout's own.
/// The name of an implicit position, and whether its brackets are `⦃ ⦄` and not `{ }`.
/// The node that is written where `id` stands, if that is another: a sibling is written as what stands for it; an application whose
/// The node that the surface syntax writes where `id` stands.
/// The number of the metavariable that stands for a part which a read-back left out (`antt_terms::quote::LEFT_OUT`).
/// The operator in whose form the node `id` is written, if it is written in operator form. A product none of whose components is
/// The paths at which libraries are mounted for the texts of one library, each with that library's name. Such a text writes the path for the name.
/// The starts `text.x` for the items `x` of `module`, which pass `passes`.
/// The starts that a module's header gives ([`Start`]): the one structure from which a printer reads off how an item is written at a place.
/// The term as [`layout`] spells it, which is what a person wants to read. antt-elab also looks through
/// The value from which a literal that is no tuple keeps the most fields, two at least and not all: the first such field's number, and the value's node there.
/// The variables that `term`'s text on one line shows, bound in it or not, by the names that it shows them by: each once, in the order of the text. It
/// The whole names of a program make a tree: `lib`, `lib.M`, `lib.M.x`. A start is a text that stands for one node of it at the top level of a
/// The whole names of the definitions and declared types whose names `term`'s text in the surface syntax shows.
/// The word of a [`Node::Univalence`]: no other is read back.
/// The word that stands for the roots of the names, the libraries, in the surface language: `package.lib.M.x` reads `lib` among them alone,
/// What a `use` line gives to a module, over the parameters in scope where the line stands.
/// What a display by shape writes for a part that it leaves out.
/// What a name passes for the parameters of its item's `module` line: a step for each `use` line on the way to the item, the nearest first. Lines in a row that give levels alone are one step, and what stands before levels that name no parameter is left out if more steps follow.
/// What a row of a module's table gives to what it denotes.
/// What closes the bracket `open`.
/// What follows `at`, a path of plain names, in `path`, if that begins with it: nothing, or a dot and names.
/// What is still to be written.
/// What stands in a text for a part that a read-back did not reach within its steps.
/// What stands inside the brackets, if `text` is one round bracket from its first byte to its last.
/// What the copier tells of an eliminator that is applied up to its scrutinee: how many parameters come before the motives, how many
/// What the layout knows of an operator that is written in operator form: whether its name begins and ends with a place, and its
/// What the named blocks of a text declare, and where among them a term is shown.
/// what the text says of the variable decides it. A variable is not shown if it stands only in parts that are left out: an implicit argument that another
/// What the writer notes of the byte at which something begins, for the breaker of lines ([`crate::lines`]).
/// whatever stands around it. It is a reserved word of that language (formerly the
/// Where an operand stands in an operator's name: before its first part, after its last, or between two parts.
/// Whether `rest`, what stands behind a dot of a kernel name, begins with a segment that antt made, as `f.@where.g` and `f.@1` go on from `f`: then what stands before that dot is
/// Whether `term`'s text in the surface syntax is cut, or shows a mark or a variable of the context whose level is `unwritable`. (The mark of a fold does not count.)
/// Whether `text` begins with a round bracket that it does not close.
/// Whether `u` is an implicit argument or field that is not written in `syntax`, since the reader finds it.
/// Whether a space must stand between an opening brace of the surface language and `next`, the character after it. Without one the two are read as
/// Whether an extension type whose boundary is `sys` is laid out as one writes it: in the surface syntax, if the boundary is a system
/// Whether one of the names `lent`, which a host has put behind others, is `head.label` or goes on from it: a reader takes that before a field.
/// Whether the argument `u` of the application `app` is not written in `syntax`.
/// Whether the component `id` of a product stands bare: it is in operator form, and binds tighter than `×`. (A product that is a
/// Whether the labels are `0`, `1`, …, two at least.
/// Whether the surface language reads `.label` right behind what is written for `id` as a projection from it. If not, `id` stands in parentheses.
/// Whether the value at `v` is the field `label` of a variable or of a path of fields from one: that path's node.
/// Whether what is written for `id` is `e @ r̄`, which is the core format's form alone. Every atom after `@` is a dimension, so where more is
/// which is where a reader may paste what is printed.
/// Which language's reader a term is spelled for ([`layout_as`]).
/// while the rest is written, and the address may be another's then.
/// whose codomain the text does not come), and its text fits a line, or cannot be broken over the room's lines with nothing left out.
/// word was `root`, whence the constant's name, which other crates use).
/// write them: the kernel gives a level's text and not its parts.
/// Writes `starts` and `taken` alone, so it serves the ways of [`Term::as_it_is_carried`] only. The lists are not shared by address: they are freed
/// written after it on the same spine, it stands in parentheses: `(e @ r) x`. (The surface syntax writes `e r x`.)
/// written, as what stands under it; in the core format an implicit argument, as its term; and a record type that was copied for each syntax, as that syntax's copy.
/// written. Each once, in the order of the text; the beginning of a chain only if it also stands alone. Like [`variables_shown`] it goes by the nodes that are written.
const ARROW: &str = " → ";
const CUT_WITHIN: usize = usize::MAX;
const FOR_CLOSERS: usize = 40;
const FURTHEST_IN: usize = 96;
const LEFT_OUT: u32 = antt_terms::quote::LEFT_OUT.0;
const LONGEST_CHAIN: usize = 64;
const TIMES: &str = " × ";
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(struct Applying { module, rest, gives });
crate::wire!(struct ElimCase { constructor, binders });
crate::wire!(struct ElimShape { parameters, motives, cases, indices, alone });
crate::wire!(struct Fixity { assoc, level });
crate::wire!(struct Gives { takes, levels });
crate::wire!(struct Home { prefix, beneath, ways, operators, fixities, mounts, openers });
crate::wire!(struct ImplicitName { name, instance });
crate::wire!(struct Mounts { top, children, for_themselves, declared, of });
crate::wire!(struct NodeId(number));
crate::wire!(struct Operator { leads, trails, fixity });
crate::wire!(struct Ref { name, past, private, rooted, written, a_part });
crate::wire!(struct Start { node, text, module });
crate::wire!(struct Term as Term::as_it_is_carried, {
enum Note {
enum Part<'t> {
enum Prec {
enum Todo<'t> {
fn annotation_kept(term: &Term, syntax: Syntax, body: NodeId) -> Option<(NodeId, NodeId)> {
fn as_written(term: &Term, sys: NodeId, syntax: Syntax) -> bool {
fn bare_in_a_product(term: &Term, id: NodeId, syntax: Syntax) -> bool {
fn bare_under(term: &Term, id: NodeId, syntax: Syntax) -> impl Fn(Place, NodeId) -> bool + '_ {
fn before_the_dot(term: &Term, mut id: NodeId) -> NodeId {
fn behind<'p>(at: &str, path: &'p str) -> Option<&'p str> {
fn binder_in_brackets<'t>(s: &mut Vec<Todo<'t>>, position: &'t ImplicitName, x: &'t str) {
fn brackets(x: &ImplicitName) -> (Todo<'static>, Todo<'static>) {
fn bytes_of(lines: &[String]) -> usize {
fn chain_of(term: &Term, mut id: NodeId) -> Vec<(NodeId, bool)> {
fn closer_of(open: char) -> char {
fn codomain(term: &Term, b: NodeId, syntax: Syntax) -> Prec {
fn goes_on_as_a_helper(rest: &str) -> bool {
fn head_prec(head: &Node) -> Prec {
fn heard<'t>(syntax: Syntax, term: &'t Term, id: NodeId, ls: &'t [Level]) -> &'t [Level] {
fn in_one_bracket(text: &str) -> Option<&str> {
fn in_operator_form<'t>(
fn is_a_tuple(fields: &[(std::sync::Arc<str>, NodeId)]) -> bool {
fn is_a_written_at(term: &Term, mut id: NodeId, syntax: Syntax) -> bool {
fn is_told(term: &Term, u: NodeId, syntax: Syntax) -> bool {
fn kept_from(nodes: &[Node], (label, v): &(std::sync::Arc<str>, NodeId)) -> Option<NodeId> {
fn lay_out(
fn lay_out_once(
fn leaves_the_first_open(text: &str) -> bool {
fn left_out(term: &Term, app: NodeId, u: NodeId, syntax: Syntax) -> bool {
fn one_path(nodes: &[Node], mut a: NodeId, mut b: NodeId) -> bool {
fn operator_written(term: &Term, mut id: NodeId, syntax: Syntax) -> Option<Operator> {
fn prec(term: &Term, id: NodeId, syntax: Syntax) -> Prec {
fn takes_the_dot(term: &Term, id: NodeId, label: &str) -> bool {
fn written_for(term: &Term, id: NodeId, syntax: Syntax) -> Option<NodeId> {
impl Applying {
impl AtTheTop {
impl Behind {
impl Blocks {
impl Chain {
impl crate::wire::Wire for &'static str {
impl crate::wire::Wire for AtTheTop {
impl crate::wire::Wire for Passes {
impl crate::wire::Wire for Ways {
impl ElimShape {
impl Eq for Passes {}
impl Eq for Ways {}
impl From<&str> for ImplicitName {
impl FromIterator<(String, String)> for AtTheTop {
impl Gives {
impl Home {
impl ImplicitName {
impl Leaves {
impl Mounts {
impl Operator {
impl PartialEq for Behind {
impl PartialEq for Passes {
impl PartialEq for Ways {
impl Passes {
impl Quoting {
impl Ref {
impl Shape<'_> {
impl Spelling {
impl std::fmt::Debug for Term {
impl std::fmt::Display for Gives {
impl std::ops::Deref for AtTheTop {
impl Term {
impl Term {
impl Unlisted {
impl Ways {
pub const ENDS_A_FOLD: &str = "..›";
pub const LEFT_OUT_OF_A_SHAPE: &str = "…";
pub const NOT_REACHED: &str = "…[not reached]";
pub const ROOT_WORD: &str = "package";
pub const TIMES_LEVEL: u32 = 2;
pub enum Assoc {
pub enum CaseBinder {
pub enum Item {
pub enum Node {
pub enum Place {
pub enum Spelling {
pub enum Step {
pub enum Syntax {
pub fn close_brace_needs_a_space_after(last: char) -> bool {
pub fn cut_by_brackets(text: &str, room: usize) -> std::borrow::Cow<'_, str> {
pub fn first_name(text: &str) -> &str {
pub fn is_lent_behind<'n>(
pub fn items_shown(term: &Term) -> impl Iterator<Item = &str> {
pub fn layout(term: &Term, names: Option<NameWriter>, labels: Option<NameWriter>) -> String {
pub fn layout_as(
pub fn layout_noting_names(
pub fn layout_noting_parts(
pub fn lines_by_shape(
pub fn lines_filled(
pub fn may_be_its_module(whole: &str) -> impl Iterator<Item = &str> {
pub fn open_brace_needs_a_space_before(next: char) -> bool {
pub fn paths_in(name: &str) -> impl DoubleEndedIterator<Item = &str> + Clone {
pub fn projections_shown(term: &Term) -> Vec<(u32, Vec<String>)> {
pub fn variables_shown(syntax: Syntax, term: &Term) -> Vec<String> {
pub mod trial;
pub struct Applying {
pub struct AtTheTop {
pub struct Behind {
pub struct Blocks {
pub struct ByShape {
pub struct Chain(usize);
pub struct ElimCase {
pub struct ElimShape {
pub struct Fixity {
pub struct Gives {
pub struct Home {
pub struct ImplicitName {
pub struct Mounts {
pub struct NodeId(pub(crate) u32);
pub struct Operator {
pub struct Passes(Option<std::sync::Arc<[Vec<Step>; 2]>>);
pub struct Ref {
pub struct Room {
pub struct Start {
pub struct Term {
pub struct Ways {
pub trait Many: Send + Sync + std::panic::RefUnwindSafe + std::fmt::Debug {
pub type FieldOfAType = (std::sync::Arc<str>, NodeId, Option<std::sync::Arc<str>>);
pub type Level = Box<str>;
pub type NameWriter = for<'s> fn(&'s str) -> std::borrow::Cow<'s, str>;
pub(crate) fn built_from(
pub(crate) fn shows_a_hindrance(term: &Term, unwritable: &dyn Fn(usize) -> bool) -> bool {
pub(crate) fn type_and_ends(nodes: &[Node], id: NodeId) -> Option<[NodeId; 3]> {
pub(crate) fn without_the_lets_that_show_no_variable(mut term: Term) -> Term {
struct CutLine {
struct ElimWritten<'t> {
struct Firsts(std::sync::Arc<std::sync::OnceLock<Box<[std::sync::Arc<str>]>>>);
struct Laid {
struct Leaves {
struct Quoting {
struct Shape<'t> {
struct Unlisted {
type AtANode = (Vec<Start>, Vec<(Start, Passes)>);
type Cells<T> = std::sync::OnceLock<Box<[T]>>;
type Listed = (std::sync::Arc<[Start]>, std::sync::Arc<[(Start, Passes)]>);
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
