






















































































































































































































































































































































































































































































                                antt_text::show::cut_by_brackets(&t.glued, STATED_UNDER_A_SHAPE);
                                bound[k + 1] = from(arrow + 1);
                                bound[k + 3] = from(arrow + 1);
                                bound[k + 3] = from(arrow + 1);
                            "(" => depth -= 1,
                            "(" if two_names && is(k + 2, "→") && is(k + 4, ")") => {
                            ")" => depth += 1,
                            "{" if two_names && is(k + 2, "=") && is(k + 4, "}") => {
                            _ => {}
                            _ => {}
                            _ if a_name(k) => bound[k] = from(arrow + 1),
                            a_name(binder) && !antt_text::atoms::is_a_number(token(binder));
                            antt_text::show::cut_by_brackets(&t.glued, STATED_UNDER_A_SHAPE);
                            bound[binder] = Some(Bound { scope, label });
                            break;
                            end = j;
                            let scope = (end + 1, close);
                            let stated =
                            None => on_a_line,
                            out.push_str(&format!("{next}(computed from: {stated})"));
                            out.push_str(&format!("{next}(computed from: {})", t.glued));
                            Some(lines) => format!("{} ↦ {}", f.face, lines.join("\n  ")),
                            }
                            }
                        "  try the edit for {}, {}, first: what it asks for has the type `{ty}`, so what is written there may decide this too\n",
                        "; {it} has the stated and the computed type, up to {GOAL_CAP} bytes each"
                        "`f` does not",
                        "`g` has hole",
                        "as printed, ",
                        "but this has"
                        "expected typ",
                        "record",
                        "With {} added to the file's header, the line under this declaration's signature could read `{}`.{passed_on} antt has not tried {tried}. (A `use` line that cannot be written stops the check of the whole file: if in doubt, add one at a time.)",
                        "{CLAUSE}: expected type `A`, but this has type `B`"
                        "{}  (computed: {})",
                        "{}.{}",
                        "{}{next}(computed from: {})",
                        &r.mentions,
                        .collect();
                        .collect::<Vec<_>>()
                        .into();
                        .map(|u| format!(" (This file cannot name `{0}`. `{1}` passes on the definitions of `{0}` that the line names.)", crate::names::shown(&u.declares), with.own_scope.written(&u.named)))
                        .map(|x| related_json(x, span))
                        // (a bare number binds no word of the text: its mention is `«0»`)
                        0 => how.push(format!("A `use` line that brings the definition itself in from its own module gives it one, {WHERE}")),
                        _ => {}
                        arrow = part_end(arrow);
                        at = end + 1;
                        break false;
                        break;
                        crate::names::shown(declared)
                        cut -= 1;
                        depth += 1;
                        depth += 1;
                        depth -= 1;
                        depth -= 1;
                        false => "these lines".to_string(),
                        format!("{computed}{next}(computed from: {stated})")
                        format!("{}{}", in_text(computed, room), computed_from(lines, &next))
                        how.insert(0, format!("{BY_ANOTHER_NAME}."));
                        if a_word && is(binder + 1, ":") && end < close {
                        if depth == 0 {
                        if j < i { "above" } else { "below" }
                        in_text(&t.glued, room)
                        in_text(&t.glued, room),
                        in_text(computed, room)
                        in_text(computed, room),
                        k = before;
                        k = part_end(k);
                        kept.record_hash(id).expect(held).to_hex(),
                        let (a, b) = (format!("{head}{a}"), format!("{head}{b}"));
                        let a_word =
                        let binder = if label { at } else { at + 2 };
                        let end = items[at];
                        let label = !is(at + 1, "as");
                        let stated =
                        let two_names = a_name(k + 1) && a_name(k + 3);
                        match t[k] {
                        match token(k) {
                        n if n < nameless_here.len() => how.push(format!("Each of the others gets one from a `use` line that brings the definition itself in from its own module, {WHERE}")),
                        name,
                        None => {
                        None if stated_too => {
                        None,
                        obligations[j].id,
                        out.push_str(&unfolded(g, normal, &next, room));
                        self.made_from[*of].under,
                        Some(lines) => out.push_str(&computed_from(lines, &next)),
                        start = j + 1;
                        true => format!("that: it needs {} to be `pub`, in a module that this file can name", names(&nameless_here)),
                        uses.join(" and "),
                        Vec::new(),
                        where_they_differ("types", ("expected", &a), ("found", &b));
                        with.line,
                        | "."
                        | ":"
                        | "="
                        | "as"
                        | "elim"
                        | "in"
                        | "let"
                        | "record"
                        | "|"
                        | "λ"
                        | "→"
                        | "↦"
                        |(f, on_a_line)| match whole_in_lines(&f.term, &f.lines, room) {
                        }
                        }
                        }
                        }
                        }
                        }
                        },
                    != b.quote(*from_b, *to_b, DIFFERENCE_CAP)
                    " A name from a private module can be written only by the path of a module that passes it on as `unfoldable pub`."
                    " That run's refusal may wait on {}. That was not tried, or not to its end: antt makes {TRIAL_RUNS} trial runs at most, and none once they have taken a fifth of the steps that one task may take; past {TRIALS_OF_A_TACTIC} steps, if a tactic has refused again, it makes three more at most, and short ones.",
                    "" => {}
                    ", in the words of the declaration's own refusal. So antt cannot tell whether what was added brought it further".to_string(),
                    ", which the module {} declares or rests on",
                    ", which the modules {} declare or rest on",
                    "," | ";"
                    "0" => marks.field = true,
                    "?0".into(),
                    "?ℓ0".into(),
                    "[" | ")" | "}" | "]" | "," | ";" | "|" => 0,
                    "`{}…[740 bytes]…{}`",
                    "as printed, the two types differ only where one has `{x}` (expected), right after `{at}`"
                    "as" if read == 1 => 2,
                    "close": walk.text(syntax.close()),
                    "dead end: it will then be refused for this: {CLAUSE}: expected type `{a}`, but this has type `{b}`"
                    "elim" => 1,
                    "export": walk.text(syntax.export()),
                    "found".into(),
                    "It differs at one place of those that it has in all: for \"`{a}`\" it has \"`{b}`\". The end."
                    "It was refused for `f \": as printed, the x; y\" {a}` and for more words still. So it goes."
                    "module": walk.text(syntax.module()),
                    "open": walk.text(syntax.open()),
                    "t".repeat(100),
                    "t".repeat(60)
                    "word": syntax.word().map(|word| walk.text(word)),
                    "x".repeat(SHOWN_CAP + 3),
                    "zero".into(),
                    "zero".into(),
                    "{expected} / {found}:\n  {says}\n  {}",
                    "{lines:#?}"
                    "{lines:#?}"
                    "{lines:#?}"
                    "{next}(`{mark}` marks what is left out, so {what} does not paste back. A hole further in shows more{rest})"
                    "{text}: {i}"
                    "{tried} was refused in the same words. It had the line `{line}`, which may be needed all the same."
                    && (g.by_shape.as_ref()).is_none_or(|laid| laid.in_marks.is_empty())),
                    && (g.context.iter()).all(|e| e.in_scope || names().all(|name| name != e.name))
                    && marks_in(&t.glued) == Marks::default()
                    && self.at(after).len() > 1
                    && self.at(after).starts_with('.');
                    && self.spans[after].0 == self.spans[after - 1].1
                    '"' => in_string = false,
                    '(' => unclosed += 1,
                    ')' => unopened += 1,
                    ')' if unclosed > 0 => unclosed -= 1,
                    '\\' => escaped = true,
                    (
                    ("data", own, sorts, hash, None, &d.mentions)
                    ("data", own, sorts, hash, None, &d.mentions)
                    ("def", d.name.to_string(), Vec::new(), i, b, &d.mentions)
                    (*from..*end).contains(at) && *name == self.head(*at)
                    (a.name.to_string(), i, b)
                    (false, false) => None,
                    (false, true) => Some("`unfolded:`"),
                    (outcome == HelpOutcome::StillRefused).then_some(lines.len() - 2),
                    (p.group_start(i), p.group_end(i)),
                    (start, end),
                    (true, false) => Some("`computed from:`"),
                    (true, true) => Some("`computed from:` and `unfolded:`"),
                    )
                    )
                    )
                    )
                    )
                    )),
                    ));
                    ),
                    ),
                    *bound = from(if is(i + 1, "}") { i + 2 } else { i });
                    *site,
                    .any(|mark| rest.starts_with(mark))
                    .as_slice()
                    .collect();
                    .collect::<Vec<_>>()
                    .filter(|(j, _)| *j != i);
                    .find(|(here, there)| here != there && !here.contains('?'));
                    .find_map(|ty| asks_for.get(ty.as_str()).map(|&j| (j, ty)))
                    .first()
                    .into();
                    .is_some_and(|sentence| fits(sentence))))
                    .iter()
                    .iter()
                    .map(
                    .map(|(here, there)| (&here.slot_type.glued, &there.slot_type.glued))
                    .map(|w| json!({"site": span(w.site), "text": w.text}))
                    .map_or(value, |lines| lines.join("\n").into()),
                    .map_or(Value::Null, |tactic| of(walk, tactic, left));
                    .position(|l| l.starts_with("  That run's refusal: "));
                    .tactic()
                    .to_string(),
                    // (one that is cut in any case is cut short)
                    // (the constructor comes first)
                    // (what the line needs is said of the modules that declare the definitions: where another stands for one, the
                    // session has looked at both, and the words would deny what was just said)
                    [
                    ]
                    _ => marks.hidden = true,
                    _ => n,
                    _ => read,
                    _ => {}
                    _ => {}
                    _ if std::mem::take(&mut escaped) => {}
                    added: Vec::new(),
                    all(&h.asks_still)
                    apart_at: None,
                    arrow = part_end(arrow);
                    as_declared: false,
                    asks_still: Vec::new(),
                    at = end + 1;
                    at,
                    at,
                    at,
                    bare(&text(std::slice::from_ref(part))).to_string(),
                    beside.len() - 1
                    beside.push(term.clone());
                    block.push_str(&format!(
                    block.push_str(&format!("  {line}\n"));
                    block.push_str(&format!("; what is written must also have the type `{ty}`"));
                    bound[i + 1..=k].fill(from(k + 1));
                    bound[i + 1..k].fill(from(groups[i + 1].1 + 1));
                    bound[i + 1] = from(close + 1);
                    bound[i + 1] = from(its_in + 1);
                    break false;
                    break;
                    closed if closed < n => groups[closed + 1].1,
                    const WHERE: &str = "where such a line can be written: the definition must be `pub`, and its module one that this file can name.";
                    ConstraintKind::Level,
                    ConstraintKind::Value,
                    ConstraintKind::Value,
                    crate::names::shown(&u.under),
                    d["related"] = (r.related.iter())
                    end: at + 1,
                    first_words(&message),
                    for head in [&long, &format!("{long} (λ x. elim x as x [")] {
                    format!(
                    format!(
                    format!(
                    format!("  That run had the line `{a_long_line}`"),
                    format!(" That run's refusal: {}.", abridged(words)),
                    format!(" That run's refusal: {}.", summary(words)),
                    format!(", in the words of the declaration's own refusal but at one place: for \"{own}\" it has \"{run}\""),
                    format!("{forms}{then}(normal form not shown: {why})")
                    format!("{forms}{then}({})", &why[READS_THE_SAME.len()..])
                    found.push((open, from(arrow + 1)));
                    found.push((open, from(close + 1)));
                    found_no_proof: false,
                    head.insert("form".into(), hyphened(shaped.variant()).into());
                    how.join(" ")
                    if !h.no_use_line.is_empty() && (barred.is_empty() || lists_them) {
                    if depth > 0 {
                    if let Some(normal) = unfolded_too {
                    if p.opens(j) && depth == 0 {
                    if p.opens(j) {
                    j["met"] = (&**name).into();
                    k += 1;
                    leads_to: Vec::new(),
                    let (end, mut arrow) = (items[at], at);
                    let (i, b) = hashes(*id, a);
                    let (i, b) = hashes(id, d);
                    let d = g.data(c.data)?;
                    let d = g.data(s.data)?;
                    let d = g.def(id)?;
                    let hash = kept.data_hash(c.data).expect(held).to_hex();
                    let hash = kept.data_hash(s.data).expect(held).to_hex();
                    let mut at = i + 1;
                    let mut cut = BRIEF_SPAN;
                    let mut depth = 1;
                    let mut how: Vec<String> = (h.no_use_line.iter().map(|s| format!("{s}."))).collect();
                    let mut k = part_end(at);
                    let name = r.name.to_string();
                    let own = sorts.first()?.clone();
                    let own = sorts.get(s.sort as usize)?.clone();
                    let passed_on: String = (with.made_from.iter().filter(|u| u.named != u.declares))
                    let r = g.record(id)?;
                    let sorts: Vec<String> = d.sorts.iter().map(|x| x.name.to_string()).collect();
                    let sorts: Vec<String> = d.sorts.iter().map(|x| x.name.to_string()).collect();
                    let these = (f.implicit.iter()).filter(|b| b.instance || !only_instances);
                    let tried = match passed_on.is_empty() {
                    let ty = elide_middle(here);
                    let uses: Vec<String> = with.uses.iter().map(|u| format!("`{u}`")).collect();
                    line: Some(a_long_line.clone()),
                    line["instance"] = json!(names(true));
                    lines[1],
                    lines[3], "  antt tried what this refusal may wait on.",
                    mark.ends_with(antt_text::show::ENDS_A_FOLD) && !mark.contains(' ')
                    match h.no_use_line.len() {
                    match stated_whole(g, t, room) {
                    name["instance"] = json!(true);
                    name["module"] = walk.unit(module);
                    name["out_of_reach"] = json!(true);
                    name["whole"] = walk.unit(whole);
                    no_use_line: Vec::new(),
                    None => break,
                    None => break,
                    None => format!(
                    None => format!("; {it} has the type on one line, up to {GOAL_CAP} bytes"),
                    None => json!(binders),
                    None => later.push((of, vec![i])),
                    None => module.to_string(),
                    None => n,
                    None if !not_whole && !is_whole_within(&t.glued, room.whole) => {
                    NoteKind::WaitedFor,
                    of_a_mismatch: true,
                    of_an_abbreviation: false,
                    on_the_line: None,
                    out.push('…');
                    out.push_str(&format!("{next}(normal form not shown: {why})"));
                    out.push_str(&format!("{next}(what follows {whole} leaves nothing out)"));
                    out.push_str(&format!("{next}({})", &why[READS_THE_SAME.len()..]));
                    out.push_str(&unfolded(g, normal, &next, room));
                    out.push_str(span);
                    out.push_str(span[..cut].trim_end());
                    outcome: outcome.clone(),
                    quoted,
                    refusal: Some(format!(
                    refused_alike: false,
                    renamed.bind(a.name(k), b.name(l), bound.scope);
                    return (i, j);
                    runs,
                    self.cut.set(true);
                    self.own_scope.written(&u.named),
                    shape(walk, by.finding(), serde_json::Map::new(), left),
                    shut: Vec::new(),
                    Some((_, all)) => all.push(i),
                    Some(_) => format!(
                    Some(after) => end = src.len() - after.len(),
                    Some(before) => start = before.len(),
                    Some(inner) => json!(format!("{binders} {inner}")),
                    Some(lines) => {
                    Some(path) => format!("{}.", crate::names::shown(path)),
                    Some(wrapper) => wrapper.to_string(),
                    spans.push((b, i));
                    spans.push((i, i + c.len_utf8()));
                    start: at,
                    steps: 0,
                    stopped,
                    String::new(),
                    String::new(),
                    String::new(),
                    String::new(),
                    Stuck::Deferred,
                    Stuck::Deferred,
                    Stuck::Deferred,
                    super::note_laid_out(&super::unfolding_help_text(&help), 60, " (in `t`)");
                    t[k],
                    the_first_few(&modules)
                    the_first_few(&modules)
                    these.map(|b| &*b.name).collect::<Vec<_>>()
                    under_what_is_shown: false,
                    usize::MAX,
                    waited_for_text(*n, what),
                    where_they_differ("types", ("expected", a), ("found", b));
                    while !span.is_char_boundary(cut) {
                    while arrow < end && k < arrow {
                    while arrow < end && token(arrow) != "↦" {
                    while at < close {
                    while let (true, Some(before)) = (depth > 0, k.checked_sub(1)) {
                    with_use_lines: None,
                    written(said)
                    || !fits && is_too_wide(e.value.as_ref(), around_a_value(e)))
                    || family.iter().any(|(_, a)| &*a.name == n)
                    || sorts.iter().any(|s| s == n)
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if p.closes(j) {
                    } else if p.closes(j) {
                    } else if p.opens(j) {
                    };
                "  (an aside)".to_string(),
                "  (An aside.".to_string(),
                "  a reason".to_string(),
                "  and for more words still.".to_string(),
                "  but this has type".to_string(),
                "  computed as far as they go, the two types differ only where one has `p` (expected) and the other has `q` (found)".to_string(),
                "  computed as far as they go, the two types differ only where one has `p` (expected) and the other has `q` (found)".to_string(),
                "  expected type".to_string(),
                "  He said \"no.\"".to_string(),
                "  It may go."
                "  Its second sentence.)".to_string(),
                "  Mark it so.".to_string(),
                "  So it goes.".to_string(),
                "  So it goes.".to_string(),
                "  The end.".to_string(),
                "  The end.".to_string(),
                "  the sentence".to_string(),
                "  These suffice.".to_string(),
                "  These suffice; fewer may do.".to_string(),
                " apart from the names of bound variables and levels that are not solved yet"
                " If this declaration is to compute all the way through them, add these names to that `unfolding` line too: `{}`. antt has not tried that, and fewer may do.{through}",
                " — `f` does not unfold here: if the body needs it, name it",
                ""
                ""
                "(" | "[" | "]" | "," | ";" => break false,
                "(" | "{" | "[" => depth += 1,
                "(" | "{" | "[" => match groups[i + 1].1 {
                "(u : ℕ) → (w : ℕ) → {L} u w u a",
                "(u : ℕ) → T \";\" → {L} u a",
                "(v : ℕ) → (u : ℕ) → {L} v u v b",
                "(v : ℕ) → T \";\" → {L} v b",
                "(w : V (record {w : ℕ; k : {L} w})) → P w a",
                "(x : V (record {w : ℕ; k : {L} w})) → P x b",
                "(x : {H}) → {L}",
                "(x : {L}) → (y : {L}) → {L}",
                "(x : {L}) → B x",
                "(x : {L}) → P x → {L}",
                "(x : {L}) → {L}",
                "(y : {L}) → P y → {L}",
                "({H} a {L}).0",
                "({H} b {L}).1",
                "({u : ℕ} → (v w : 𝕀) → {L} u v w) → {L}",
                "({x : ℕ} → (y z : 𝕀) → {L} x y z) → {L}",
                ")" => {
                ")" | "}" | "]" => depth -= 1,
                ")" | "}" | "]" => i,
                ")" | "}" | "]" if depth == 0 => return j,
                "," | ";" | "|" => return j,
                "?1".into(),
                "?1".into(),
                "?2 stands for `r.0`, which waits, e.g. for `A.b`, i.e. version 1.5 of it."
                "[ x x ↦ x ]",
                "`cc` stands in …, so it is part of what others read".to_string(),
                "`f` does not unfold here: name it; or use a lemma".to_string(),
                "`f` does not",
                "`f` does not",
                "`f` is open",
                "`reify` stands in …, so these are part of what others read".to_string(),
                "`simp` made 2 round(s) and never applied `f`. (in `t`)",
                "a reason"
                "a reason"
                "actual": {"glued": "Bool"},
                "advice": "use a typed `let`",
                "as printed, ",
                "as printed, ",
                "as printed, ",
                "as printed, ",
                "as printed, the first 4096 bytes of the two types are identical: ",
                "as printed, the two have `{}` here: ",
                "as printed, the two types are identical apart from the names of bound variables: ",
                "as printed, the two types are identical apart from the names of bound variables: ",
                "as printed, the two types are identical apart from the names of bound variables: ",
                "as printed, the two types are identical: ",
                "as printed, the two types differ only where one has `((x : ℕ))` (expected), right after `{H}`, and the other has `zero` (found): ",
                "as printed, the two types differ only where one has `((y : ℕ) → g)` (expected), right after `… {0} mathlib.Core.Nat.ℕ (λ y. {L}`, and the other has `zero` (found): ",
                "as printed, the two types differ only where one has `(f _)` (expected), right after `… {0} mathlib.Core.Nat.ℕ (λ _. {L}`, and the other has `zero` (found): ",
                "as printed, the two types differ only where one has `(f x y)` (expected), right after `{H}`, and the other has `(f x)` (found): ",
                "as printed, the two types differ only where one has `(f {L} {L} Algebra.Structures.Comm…[30 bytes]…es.CommutativeMonoid {L} a)` (expected), right after `… {L} {L}`, and the other has `x` (found): ",
                "as printed, the two types differ only where one has `(f {L} {L} Algebra.Structures.Comm…[34 bytes]….CommutativeMonoid z {L} a)` (expected), right after `P (λ y z. {L}`, and the other has `x` (found), the one beneath the binder `z`: ",
                "as printed, the two types differ only where one has `(g (λ y. y))` (expected), right after `… {0} mathlib.Core.Nat.ℕ (λ y. {L}`, and the other has `zero` (found): ",
                "as printed, the two types differ only where one has `(g a).0` (expected), right after `{H}`, and the other has `(f a b)` (found): ",
                "as printed, the two types differ only where one has `(g a).0` (expected), right after `{H}`, and the other has `x` (found): ",
                "as printed, the two types differ only where one has `(suc y)` (expected), right after `… {0} mathlib.Core.Nat.ℕ (λ y. {L}`, and the other has `y` (found), both beneath the binder `y`: ",
                "as printed, the two types differ only where one has `(x + y)` (expected), right after `{H}`, and the other has `(x + y, w)` (found): ",
                "as printed, the two types differ only where one has `+` (expected), right after `… {L} {L} a`, and the other has `*` (found): ",
                "as printed, the two types differ only where one has `0` (expected), right after `F {0,`, and the other has `1` (found): ",
                "as printed, the two types differ only where one has `1 ∷ 2 ∷ {L}` (expected), right after `{L} ≡`, and the other has `keep {L}` (found): ",
                "as printed, the two types differ only where one has `\"a \\\" b\"` (expected), right after `{H}`, and the other has `\"a \\\" c\"` (found): ",
                "as printed, the two types differ only where one has `\"a;b\"` (expected), right after `{H}`, and the other has `\"a;c\"` (found): ",
                "as printed, the two types differ only where one has `a + b + c` (expected), right after `{H} (`, and the other has `d + b` (found): ",
                "as printed, the two types differ only where one has `a + b` (expected), right after `{H} (`, and the other has `a * b` (found): ",
                "as printed, the two types differ only where one has `a` (expected) and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected) and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected) and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `(u : ℕ) → (w : ℕ) → {L} u w u`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `(u : ℕ) → T \";\" → {L} u`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `(w : V (record {w : ℕ; k : {L} w})) → P w`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `elim c as (λ x. {L}) [ p ↦ λ u. u | q ↦ v`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `{`, and the other has `c` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `{H} (g`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `{H} (List.◌∷◌`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `{H} (λ u. dd \")\" u)`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `A` (expected), right after `{H} record {x :`, and the other has `D; y : B x` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `{L} (λ u. let x : ℕ = (λ w. w) in f w u`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… (g _) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… (g n) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… (g n) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… (g n) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… (λ n e. f (g n) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} (h`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ) {L} {L} (h n`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… ; v : ℕ; g : {L} v; h : V`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `A` (expected), right after `… {L} (f {X =`, and the other has `B` (found): ",
                "as printed, the two types differ only where one has `a` (expected), right after `… {L} (let x : ℕ = λ w. w in f w`, and the other has `b` (found): ",
                "as printed, the two types differ only where one has `b / a` (expected), right after `f {L} {L} ≡`, and the other has `a ⁻¹ / b ⁻¹` (found): ",
                "as printed, the two types differ only where one has `b c` (expected), right after `{H} (f a + g`, and the other has `x` (found): ",
                "as printed, the two types differ only where one has `B x` (expected), right after `(x : {L}) →`, and the other has `{L}` (found), the one beneath the binder `x`: ",
                "as printed, the two types differ only where one has `b` (expected), right after `{H} (a +`, and the other has `d` (found): ",
                "as printed, the two types differ only where one has `b` (expected), right after `{H} (a ×`, and the other has `(b × c)` (found): ",
                "as printed, the two types differ only where one has `b` (expected), right after `{H} (◌+◌ a`, and the other has `c` (found): ",
                "as printed, the two types differ only where one has `C` (expected), right after `… {0} mathlib.Core.Nat.ℕ record {x : A; y : B x; z :`, and the other has `D` (found): ",
                "as printed, the two types differ only where one has `e (lf a) && e (lf {L})` (expected), right after `{L} ≡`, and the other has `e (nd (lf a) (lf {L}))` (found): ",
                "as printed, the two types differ only where one has `e (lf a) ⊕ c` (expected), right after `{H} (`, and the other has `e (lf a) c` (found): ",
                "as printed, the two types differ only where one has `f a b` (expected), right after `{H} (`, and the other has `f a` (found): ",
                "as printed, the two types differ only where one has `f {L} (h ^⟦ n ⟧) k` (expected), right after `f {L} h ^⟦ n ⟧ ≡`, and the other has `f {L} h ^⟦ n ⟧` (found): ",
                "as printed, the two types differ only where one has `f` (expected), right after `P {L} (λ (x : N).`, and the other has `g` (found): ",
                "as printed, the two types differ only where one has `f` (expected), right after `… {L} {L} (`, and the other has `g` (found): ",
                "as printed, the two types differ only where one has `g. g` (expected), right after `{H} (λ`, and the other has `g x. x` (found): ",
                "as printed, the two types differ only where one has `plus x y` (expected), right after `… (k (λ y. z)) (λ x. k (λ y. {L} (`, and the other has `suc (plus x y)` (found), both beneath the binders `x y`: ",
                "as printed, the two types differ only where one has `t` (expected), right after `{H} (λ s t. g s`, and the other has `c` (found), the one beneath the binder `t`: ",
                "as printed, the two types differ only where one has `x` (expected), right after `{H} (λ x.`, and the other has `x` (found), the one beneath the binder `x`: ",
                "as printed, the two types differ only where one has `y` (expected), right after `… {0} mathlib.Core.Nat.ℕ (λ y. {L} (λ y.`, and the other has `f {y = zero}` (found), the one beneath the binder `y`: ",
                "as printed, the two types differ only where one has `zero` (expected), right after `P {L} (record {m = λ {A} a. f a`, and the other has `one` (found): ",
                "as printed, the two types differ only where one has `zero` (expected), right after `P {L} (λ {B = a} (x : N) y. f a x y`, and the other has `one` (found): ",
                "as printed, the two types differ only where one has `zero` (expected), right after `{H} (hf n)`, and the other has `(hf n)` (found): ",
                "as printed, the two types differ only where one has `zero` (expected), right after `… {0} mathlib.Core.Nat.ℕ (λ y. {L}`, and the other has `(f y)` (found), the other beneath the binder `y`: ",
                "as printed, the two types differ only where one has `{0, 1}` (expected), right after `F`, and the other has `{0}` (found): ",
                "as printed, the two types differ only where one has `{L}·snd` (expected), at the start, and the other has `{L}·fst` (found): ",
                "as printed, the two types differ only where one has `{x}` (expected), right after `{at}`, and the other has `{y}` (found): "
                "as printed, the two types differ only where one has `{}` (expected), right after `{H}`, and the other has `{a + b}` (found): ",
                "as printed, the two types differ only where one has `∅ ∪ t` (expected), right after `{H} (s ≡`, and the other has `compl ∅ ∪ t` (found): ",
                "as printed, the two types differ only where one has `𝟙; inv = {L}; law = a + b` (expected), right after `{H} record {val =`, and the other has `h x; inv = {L}; law = a * b` (found): ",
                "as printed, the two types first differ where one has `(suc big)` (expected), right after `{H}`, and the other has `big` (found): ",
                "as printed, the two types first differ where one has `1 0` (expected)"
                "as printed, the two types first differ where one has `a` (expected), right after `"
                "as printed, the two types first differ where one has `a` (expected), right after `({H}`, and the other has `b` (found): ",
                "as printed, the two types first differ where one has `a` (expected), right after `{H} (`, and the other has `x` (found): ",
                "as printed, the two types first differ where one has `a` (expected), right after `{H} (f`, and the other has `x` (found): ",
                "as printed, the two types first differ where one has `a` (expected), right after `{H}`, and the other has `b` (found): ",
                "as printed, the two types first differ where one has `a` (expected), right after `{H}`, and the other has `b` (found): ",
                "as printed, the two types first differ where one has `a` (expected), right after `… {L} (f {X = A} x)`, and the other has `b` (found), past a difference in implicit arguments: ",
                "as printed, the two types first differ where one has `A` (expected), right after `… {L} (f {X =`, and the other has `B` (found): ",
                "as printed, the two types first differ where one has `A` (expected), right after `… {L} (record (x.f).g {a =`, and the other has `B` (found): ",
                "as printed, the two types first differ where one has `e (lf a) && e (lf b)` (expected), right after `{H} (`, and the other has `e (nd (lf a) (lf b))` (found): ",
                "as printed, the two types first differ where one has `u` (expected), right after `record {`, and the other has `w` (found): ",
                "as printed, the two types first differ where one has `u` (expected), right after `… (λ u. elim u as Q [ k v ↦ {L} (f`, and the other has `y` (found), the one beneath the binder `u`, the other beneath the binder `y`: ",
                "as printed, the two types first differ where one has `Vc n → Id {L} e → ℕ` (expected), right after `{H} (λ n e.`, and the other has `Id {L} e → ℕ` (found), the one beneath the binders `n e`, the other beneath the binder `e`: ",
                "as printed, the two types first differ where one has `x` (expected), right after `Listℓ {?ℓ7} {L}`, and the other has `y` (found): ",
                "as printed, the two types first differ where one has `x` (expected), right after `S`, and the other has `y` (found): ",
                "as printed, the two types first differ where one has `{L}` (expected), right after `(x :`, and the other has `{H}` (found): ",
                "as printed, the two types first differ where one has `{L}` (expected), right after `M`, and the other has `{H}` (found): ",
                "as printed, the two types first differ where one has `{X = a]` (expected), right after `P {L} {L} (f`, and the other has `{X = a}` (found): ",
                "as printed, the two types first differ where one has `κ' ⊔ κ'' ⊔ ℓ ⊔ ℓ'` (expected), right after `{H} F {`, and the other has `κ'' ⊔ ℓ` (found): ",
                "but this has"
                "but this has"
                "but this has"
                "but this has",
                "but this has",
                "bytes": [bytes.start, bytes.end],
                "came to no verdict: a reason.",
                "computed as far as they go, the two types differ only where one has `"
                "computed as far as they go, the two types differ only where one has `x` (expected) and the other has `y` (found), in 2 places"
                "computed as far as they go, the two types {says} where one has `bytes` (expected) and the other has `hbits` (found)"
                "do this; wri",
                "elim c as (λ x. {L}) [ p ↦ λ u. u | q ↦ v a ]",
                "elim c as (λ x. {L}) [ p ↦ λ v. v | q ↦ v b ]",
                "elim x as x [ x ( x → x ) { x = x }",
                "elim x as x [",
                "end": [l1 - above, c1],
                "expected typ",
                "expected typ",
                "expected typ",
                "expected typ",
                "expected typ",
                "expected": {"glued": "ℕ"},
                "extension": w.extension,
                "F {0, 0} {L} {L}",
                "F {0, 1} {L} {L}",
                "F {0, 1} {L} {L}",
                "F {0} {L} {L}",
                "f {L} h ^⟦ n ⟧ ≡ f {L} (h ^⟦ n ⟧) k",
                "f {L} h ^⟦ n ⟧ ≡ f {L} h ^⟦ n ⟧",
                "f {L} {L} ≡ a ⁻¹ / b ⁻¹",
                "f {L} {L} ≡ b / a",
                "fields": r.fields.iter().map(field).collect::<Vec<_>>(),
                "file": file,
                "finding": "a tuple needs a type here",
                "handle": stretch.0,
                "in" => lets -= 1,
                "in" if lets == 0 => return j,
                "It was refused too. (in `t`)".to_string(),
                "kind": c.kind.name(),
                "kind": w.met.kind(),
                "large solution: the implicit argument {x} was filled in with a large term (9 steps; not few) `a; b`".to_string(),
                "left_out": r.left_out,
                "let" => lets += 1,
                "lhs": c.lhs,
                "Listℓ {?ℓ4} {L} y {L}",
                "Listℓ {?ℓ7} {L} x {L}",
                "M {H} → D",
                "M {L} → {L} → C",
                "Mark {} `abbrev`, or name it on the operation's `unfolding` line, or write the operation without it.",
                "mathlib.Mathlib.Order.Lat.◌≡◌ {0} mathlib.Core.Nat.ℕ",
                "mend it — `f: g` is open",
                "mend it — `f` is open",
                "mend it — `f` is open",
                "mend it — `f` is open.",
                "mend it — `rw`: no room",
                "mend it",
                "mend it",
                "mend it",
                "message": "expected type `ℕ`, but this has type `Bool`",
                "message": native_warning_text(w),
                "module": r.module,
                "name": n, "interface_hash": i, "body_hash": b,
                "No line is given: antt knows no name that this declaration's `unfolding` line may write for {}. {how}{others}",
                "operation": &*w.operation,
                "P  big",
                "P ((i j : 𝕀) → f {L} {L} (g j) {L} (h a))",
                "P ((i j : 𝕀) → f {L} {L} (g j) {L} (h b))",
                "P (coe 0 1 (n. f {L} {L} (g n) {L} (h a)) c)",
                "P (coe 0 1 (n. f {L} {L} (g n) {L} (h b)) c)",
                "P (elim c as Q [ k {l = u} (v → w) n ↦ f {L} {L} (g u) (g v) (g w) (g n) {L} (h a) ])",
                "P (elim c as Q [ k {l = u} (v → w) n ↦ f {L} {L} (g u) (g v) (g w) (g n) {L} (h b) ])",
                "P (hcom 0 1 c [ i = 0 ↦ n. f {L} {L} (g n) {L} (h a) ])",
                "P (hcom 0 1 c [ i = 0 ↦ n. f {L} {L} (g n) {L} (h b) ])",
                "P (let n : ℕ = c in f {L} {L} (g n) {L} (h a))",
                "P (let n : ℕ = c in f {L} {L} (g n) {L} (h b))",
                "P (let n : ℕ = f {L} {L} (g n) {L} (h a) in n)",
                "P (let n : ℕ = f {L} {L} (g n) {L} (h b) in n)",
                "P (record {n : ℕ; m : f {L} {L} (g n) {L} (h a)})",
                "P (record {n : ℕ; m : f {L} {L} (g n) {L} (h b)})",
                "P (record {n = c; m = f {L} {L} (g n) {L} (h a)})",
                "P (record {n = c; m = f {L} {L} (g n) {L} (h b)})",
                "P ({n : ℕ} → f {L} {L} (g n) {L} (h a))",
                "P ({n : ℕ} → f {L} {L} (g n) {L} (h b))",
                "P (λ _. f {L} {L} (g _) {L} (h a))",
                "P (λ _. f {L} {L} (g _) {L} (h b))",
                "P (λ n e. f {L} {L} (g n) {L} (h a))",
                "P (λ n e. f {L} {L} (g n) {L} (h b))",
                "P (λ n e. f {L} {L} {L} n a)",
                "P (λ n e. f {L} {L} {L} n b)",
                "P (λ n. f {L} {L} (λ m. g n m {L} (h m a)))",
                "P (λ n. f {L} {L} (λ m. g n m {L} (h m b)))",
                "P (λ n. g n) {L} {L} (h n a)",
                "P (λ n. g n) {L} {L} (h n b)",
                "P (λ y z. {L} (f {L} {L} {L} y {L} z {L} a))",
                "P (λ y z. {L} x)",
                "P [ n = 0 ↦ f {L} {L} (g n) {L} (h a) ]",
                "P [ n = 0 ↦ f {L} {L} (g n) {L} (h b) ]",
                "P big",
                "P {CUT}",
                "P {CUT}",
                "P {L} (record {m = λ {A} a. f a zero})",
                "P {L} (record {m = λ {A} b. f b one})",
                "P {L} (λ (u : N). g u zero)",
                "P {L} (λ (x : N). f x zero)",
                "P {L} (λ {B = a} (x : N) y. f a x y zero)",
                "P {L} (λ {B = c} (u : N) v. f c u v one)",
                "P {L} {L} (f {X = A {CUT}",
                "P {L} {L} (f {X = a]b} x) c",
                "P {L} {L} (f {X = A} x) a",
                "P {L} {L} (f {X = A} x) a",
                "P {L} {L} (f {X = a} x) d",
                "P {L} {L} (f {X = B {CUT}",
                "P {L} {L} (f {X = B} x) a",
                "P {L} {L} (f {X = g B} x) b",
                "P {L} {L} (record (x.f).g {a = A}) a",
                "P {L} {L} (record (x.f).g {a = B}) b",
                "P {L} {L} (λ n e. f (g n) {L} (h a))",
                "P {L} {L} (λ n e. f (g n) {L} (h b))",
                "P {L} {L} {L} (f {L} {L} {L} {L} {L} a)",
                "P {L} {L} {L} (f {L} {L} {L} {L} {L} a)",
                "P {L} {L} {L} (g {L} {L} {L} {L} {L} a)",
                "P {L} {L} {L} x",
                "record {f : (u : ℕ) → {L} u; v : ℕ; g : {L} v; h : V a}",
                "record {f : (v : ℕ) → {L} v; v : ℕ; g : {L} v; h : V b}",
                "record {u : {L}; v : {L} u}",
                "record {w : {L}; v : {L} w}",
                "record": r.record,
                "rhs": c.rhs,
                "S x ≡ T x {L} {L}",
                "S y ≡ T y {L} {L}",
                "s".repeat(50)
                "site": span(c.site),
                "start": [l0 - above, c0],
                "stuck": c.stuck.name(),
                "this call is not structural — no split above it expresses it:\n  (long table)"
                "through": listed(&w.through),
                "under": c.under,
                "variable": crate::names::shown(&r.variable),
                "was not refused: it has holes, as the text has.",
                "what the two",
                "what the two",
                "write it out",
                "x".repeat(100)
                "x".repeat(SHOWN_CAP)
                "{" | "}" | "=" => {}
                "{a : {L}; b : {L}} → {L}",
                "{c : {L}; b : {L}} → {L}",
                "{FIRST} at a computation that waits for {names}"
                "{H} ((x : ℕ)) {L}",
                "{H} (a * b) {L}",
                "{H} (a + b * c) {L}",
                "{H} (a + b + c) {L}",
                "{H} (a + b) (c + d)",
                "{H} (a + b) {L}",
                "{H} (a + d * c) {L}",
                "{H} (a × (b × c), {L})",
                "{H} (a × b, {L})",
                "{H} (d + b) {L}",
                "{H} (e (lf a) && e (lf b)) tt",
                "{H} (e (lf a) c) {L}",
                "{H} (e (lf a) ⊕ c) {L}",
                "{H} (e (nd (lf a) (lf b))) ff",
                "{H} (f a + c) {L}",
                "{H} (f a + g b c) {L}",
                "{H} (f a + g x) {L}",
                "{H} (f a b + c) {L}",
                "{H} (f a b) {L}",
                "{H} (f a) (g c)",
                "{H} (f x y) z",
                "{H} (f x) (g y)",
                "{H} (f x) z",
                "{H} (g a).0 y {L}",
                "{H} (g a).0 {L}",
                "{H} (g a).0 {L}",
                "{H} (g b).0 {L}",
                "{H} (hf n) (hf n)",
                "{H} (hf n) zero",
                "{H} (k (λ y. z)) (λ x. k (λ y. {L} (plus x y)))",
                "{H} (k (λ y. z)) (λ x. k (λ y. {L} (suc (plus x y))))",
                "{H} (List.◌∷◌ a List.[]) {L}",
                "{H} (List.◌∷◌ b List.[]) {L}",
                "{H} (s ≡ compl ∅ ∪ t) {L}",
                "{H} (s ≡ ∅ ∪ t) {L}",
                "{H} (suc big) ℕ",
                "{H} (x + b) (c + y)",
                "{H} (x + y) {L}",
                "{H} (x + y, w) {L}",
                "{H} ({L} {L} {L} a * {L} {L}) x",
                "{H} ({L} {L} {L} a + {L} {L}) x",
                "{H} (λ _. {L} (f _))",
                "{H} (λ _. {L} zero)",
                "{H} (λ a b. g a c) (λ s. s)",
                "{H} (λ g x. x)",
                "{H} (λ g. g)",
                "{H} (λ n e. Id {L} e → ℕ) y",
                "{H} (λ n e. Vc n → Id {L} e → ℕ) x",
                "{H} (λ s t. g s t) (λ s. s)",
                "{H} (λ u. dd \")\" u) a",
                "{H} (λ u. elim u as Q [ k v ↦ {L} (f u v) ])",
                "{H} (λ v. dd \")\" v) b",
                "{H} (λ x. elim x as Q [ k y ↦ {L} (f y x) ])",
                "{H} (λ x. x)",
                "{H} (λ y. x)",
                "{H} (λ y. {L} ((y : ℕ) → g))",
                "{H} (λ y. {L} (f y))",
                "{H} (λ y. {L} (g (λ y. y)))",
                "{H} (λ y. {L} (suc y))",
                "{H} (λ y. {L} (λ y. f {y = zero}))",
                "{H} (λ y. {L} (λ y. y))",
                "{H} (λ y. {L} y)",
                "{H} (λ y. {L} zero)",
                "{H} (λ y. {L} zero)",
                "{H} (λ y. {L} zero)",
                "{H} (◌+◌ a b) {L}",
                "{H} (◌+◌ a c) {L}",
                "{H} \"a \\\" b\" x",
                "{H} \"a \\\" c\" x",
                "{H} \"a;b\" x",
                "{H} \"a;c\" x",
                "{H} a b",
                "{H} a {L} {CUT}",
                "{H} b a",
                "{H} b {L} {CUT}",
                "{H} big ?0",
                "{H} F {κ' ⊔ κ'' ⊔ ℓ ⊔ ℓ'} {L} x",
                "{H} F {κ'' ⊔ ℓ} {L} y",
                "{H} record {val = h x; inv = {L}; law = a * b}",
                "{H} record {val = 𝟙; inv = {L}; law = a + b}",
                "{H} record {x : A; y : B x; z : C}",
                "{H} record {x : A}",
                "{H} record {x as x' : A; y : B x'; z : D}",
                "{H} record {x as x' : D; y : B x}",
                "{H} x y {L}",
                "{H} zero {L}",
                "{H} {a + b} {L}",
                "{H} {} {L}",
                "{H}",
                "{kind:?}"
                "{L} (let n : ℕ = c in elim n as Q [ k {l = o} (p → q) ↦ coe 0 1 (r. hcom 0 1 n [ r = 0 ↦ s. f n o p q r s ]) b ])",
                "{L} (let u : ℕ = c in elim u as Q [ k {l = v} (w → x) ↦ coe 0 1 (y. hcom 0 1 u [ y = 0 ↦ z. f u v w x y z ]) a ])",
                "{L} (λ u. let x : ℕ = (λ w. w) in f w u a)",
                "{L} (λ v. let x : ℕ = (λ z. z) in f w v b)",
                "{L} {L} (let x : ℕ = λ w. w in f w a)",
                "{L} {L} (let x : ℕ = λ z. z in f w b)",
                "{L} ≡ 1 ∷ 2 ∷ {L}",
                "{L} ≡ e (lf a) && e (lf {L})",
                "{L} ≡ e (nd (lf a) (lf {L}))",
                "{L} ≡ keep {L}",
                "{L}·fst x {L}",
                "{L}·snd x {L}",
                "{n}"
                "{ours}"
                "{place}: unsolved {}{dots} {} in {name}, {} in all: decided by the same edit as {first}, above\n",
                "{said}"
                "{says}"
                "{the_two} differ, and at least one is too long to quote (over {SHOWN_CAP} bytes)"
                "{theirs}"
                "{tried} was refused too{alike}. {had} {WHY}{still}{led_to}{shut}{no_line}{quoted}"
                "{word}: look first for a lemma about a definition in the two types as written, since they reach the operation only through one. Else: {laws}"
                "{x} / {y}: {said}"
                "{} and {} more",
                "{}…[cut: the first 100 of 16385 bytes are shown; `host check --goal` has all of it]",
                "{}…[cut: the first 4096 of 16385 bytes are shown; `antt report` has all of it]",
                "λ x. f x",
                "λ y. f y",
                "λ" => break true,
                "…[cut: the first 4096 of more than 65536 bytes are shown; `antt report` has the first 65536]"
                "‹out of reach a.b›",
                && !beneath.is_empty()
                && !Cascade::holds(r)
                && !closes(k)
                && !matches!(
                && !matches!(r.status, Status::Admitted | Status::Axiom)
                && !names_the_one_place
                && !opens(k)
                && !self.label(at)
                && (marks_in(&v.glued).form
                && (rest[..line()].split_inclusive('›').next()).is_some_and(|mark| {
                && ["‹private ", OUT_OF_REACH, "‹where-bound "]
                && a.quote(*from_a, *to_a, DIFFERENCE_CAP)
                && a_name(i)
                && begins < ends.min(to)
                && end < close
                && finished();
                && from < ends
                && from_b < to_b
                && is(close + 1, "→")
                && is(i + 1, ":")
                && items(open).len() == 1
                && items(open)[0].1 == close
                && label.starts_with('.')
                && let Some(part) = part.and_then(|part| part.quoted_whole())
                && matches!(in_scope.get(self.head(at)), Some([outer, 0]) if *outer > 0)
                && prose
                && rest.contains(" bytes of the two ")
                && rest.contains(" identical")
                && rest[..line()].contains('›') =>
                && room.whole <= WHOLE_IN_TEXT
                && self.at(at) != "_"
                && sides.iter().any(|(_, half)| *half == part)
                && tried.contains("(λ x. x)  end`: both sides"),
                &*long,
                &["(", ")", "{", "}", "=", ",", ".", "|", "λ", "x", "y.", ":"],
                &["M.f"],
                &[ItemRef],
                &format!(
                &format!(
                &format!(
                &format!("({long})"),
                &format!("`rw`: {long}"),
                &format!("Added: `{a}` (`{b}`), `{a}` (`{c}`). These suffice."),
                &format!("It was refused too. The end. That run's refusal: {refusal}."),
                &format!("large solution: the implicit argument {{x}} was filled in with a large term (9 steps; not few) `a; b`; {words}, so writing it may help — {words}"),
                &format!("one (`x`: y) {long}"),
                &format!("One has `{a}` and the other `{b}`. So it goes."),
                &format!("{words} for \"`a`; `b`\" it has {words}; "),
                &format!("{words}. These suffice; fewer may do. {words}."),
                &format!("{{0}} (f a) {x} {cut}"),
                &format!("{{?ℓ2}} (f a) {y} {cut}"),
                &long,
                &long,
                &long,
                &map,
                &rep.name,
                &self.text[self.spans[from].0..self.spans[to - 1].1],
                (1, "a trial run of this declaration"),
                (3, "the last of 3 trial runs of this declaration"),
                (_, Some(computed)) => match stated_whole(g, t, room) {
                (i == open + 3).then_some(open)
                (i, j) = (k, l);
                (i, j) = closed;
                (i, j) = closed;
                (in_a_clause, in_prose),
                (later.0, later.1) = agree(&a, &b, &mut later.2, a.group_end(p), b.group_end(q));
                (left_out.iter()).any(|(name, (from, end))| {
                (line, holds_a_long_span) = ("  ".to_string(), false);
                (lines(&span, clause), lines(&span, prose)),
                (None, _) => (String::new(), String::new()),
                (None, None) => shown_text_in(t, room),
                (None, None) => words.to_string(),
                (None, None) => {}
                (None, None) if under.is_some() => in_text(&t.glued, room).into_owned(),
                (None, Some(normal)) => {
                (None, Some(rest)) => format!("{words}`{rest}"),
                (rest[..line].find(ESCAPE_CLOSE)).map_or(line, |i| i + ESCAPE_CLOSE.len_utf8())
                (Some(_), _) => {
                (Some(_), _) if h.refused_alike => (
                (Some(_), Some((own, run))) => (
                (Some(computed), None) => {
                (Some(one), Some(other)) => one != other,
                (Some(span), _) => format!("{words}`{span}`"),
                (Some(words), None) => (
                (Some(words), None) if h.found_no_proof && h.line.is_some() => (
                (walk.span)(at)
                (walk.span)(place.at())
                )
                )),
                )),
                ));
                ));
                ));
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
                ),
                ),
                ),
                );
                );
                );
                );
                );
                );
                );
                *count = if begins { *count + 1 } else { *count - 1 };
                *name = LineName::Here(here.to_string());
                ..
                .all(|k| fixed.iter().any(|(kind, _)| *kind == k))
                .as_str()
                .chain(family.iter().flat_map(|(_, a)| a.mentions.iter()))
                .clone()
                .collect()
                .collect()
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .ends_with("…[+3 bytes]")
                .filter(|(at, _)| *at == k)
                .filter(|(name, _)| *name != "_")
                .filter(|n| !own(n))
                .filter_map(|at| Some((self.name(at), self.bound[at]?.scope)))
                .filter_map(|a| g.lookup(&a.name))
                .filter_map(|id| Some((id, g.def(id)?)))
                .filter_map(|r| name_of(*r))
                .find(|(at, end)| (*at..*end).contains(&part));
                .find(|at| taken_from(*at) && self.made_from[*at].named == u.named)
                .flat_map(|t| pieces.iter().map(move |p| format!("{t} {p}")))
                .flat_map(|t| pieces.map(|p| format!("{t} {p}")))
                .into_iter()
                .into_iter()
                .is_some_and(|clause| clause.contains(" bytes of the two types are identical"))
                .iter()
                .iter()
                .map(move |name| (line.path.clone(), name))
                .map(|(id, a)| {
                .map(|a| a.written_as.clone().unwrap_or_else(|| whole_name(a)))
                .map(|line| line.trim().chars().take(12).collect())
                .map(|line| line.trim().chars().take(12).collect())
                .map(|n| match crate::elab::twin::wrapper_name(&n) {
                .map(|term| term_entry(term, "matter", TERM_CAP, &mut room)),
                .map_or("", |(_, label)| label);
                .map_or(ty, |lines| lines.join("\n  ").into());
                .position(|one| one == term)
                .to_string()
                .unwrap()
                .unwrap_or_else(|| {
                // (a bracket in a name, `a]b`, is taken for the end of a group)
                // (a clause that covers several cases is checked in each)
                // (a level constraint's sides do not go through the printer: only the cut at the cap)
                // (a twin goes by the name of the `abbrev` that it holds the body of, which is what the text mentions)
                // (beside a normal form: what a call in it waits for)
                // (from the two closing braces; a text that is cut before its own stops at its end, which ends the loop)
                // (of a module that was loaded by need: an axiom, say, that nothing asked for)
                // (one level ends where the other goes on: `{1}` against `{1 ⊔ ?ℓ0}`)
                // (only a run that was refused too has a refusal to quote, and it comes last)
                // (that there is no normal form is nothing to say under a computed form that is shown)
                // (the display is the stated type's own; its normal form stands under it as it stood behind it)
                // (the module's name too as a text must write it, `«package».open.`)
                // (the normal form reads as the type does: what is said is why the type computes no further)
                // (to write the line shows the whole of it)
                0 => String::new(),
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                1
                1 + number
                1 => format!(
                1 => format!("`{text}`"),
                100,
                185,
                4,
                40,
                50,
                ["do this", "expected typ", "but this has", &first]
                [open + 1, open + 3].contains(&i).then_some(open)
                _ => false,
                _ => format!(
                _ => format!(
                _ => groups[i + 1].1,
                _ => n,
                _ => {}
                _ => {}
                _ => {}
                _ => {}
                _ if depth > 0 => {}
                _,
                _,
                _,
                a.group_end(p),
                a.operand(p).0,
                after + usize::from(a_label)
                all.push((at, item_end_by_a_search(t, at)));
                ArenaTable::Args => "args",
                ArenaTable::Fields => "fields",
                ArenaTable::LevelArgs => "level-args",
                ArenaTable::LevelAtoms => "level-atoms",
                ArenaTable::Levels => "levels",
                ArenaTable::LiteralBytes => "literal-bytes",
                ArenaTable::Literals => "literals",
                ArenaTable::NameBytes => "name-bytes",
                ArenaTable::Names => "names",
                ArenaTable::Nodes => "nodes",
                assert!(60 + lines[0].len() <= super::LINE, "{lines:#?}");
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(*end, item_end_by_a_search(&tokens, i), "{text}: {i}");
                assert_eq!(lines[0], format!("{begins} {words} (in `t`)"), "{lines:#?}");
                assert_eq!(lines[2], "  under its signature.", "{lines:#?}");
                assert_eq!(p.bound[i], bound_by_a_search(&tokens, i), "{text}: {i}");
                at = all[all.len() - 1].1 + 1;
                at = before(i).and_then(|(closes, _)| before(p.group_start(closes)));
                at,
                at,
                at,
                auxiliaries,
                b.group_end(q),
                b.operand(q).0,
                begins.push(at);
                beneath,
                binder: None,
                binder: Some("a".into()),
                block.push('\n');
                block.push_str(&format!("  decided by the same edit as {first}, above"));
                block.push_str(&format!("  {line}\n"));
                block.push_str(&obligation_lines(o, shown_applied));
                body_hash,
                break false;
                break;
                c.len_utf8()
                c.len_utf8()
                closed if closed < n => items[closed + 1],
                closes_at.push(None);
                ConstraintKind::Value,
                ConstraintKind::Value,
                ConstraintRef::new(
                ConstraintRef::new(
                ConstraintRef::new(
                continue;
                continue;
                continue;
                continue;
                crate::message::PathCame::AsData => "as-data",
                crate::message::PathCame::BehindPackage => "behind-package",
                crate::message::PathCame::Plain => "plain",
                crate::span::Span {
                cut -= 1;
                cut |= shown != *u;
                cut |= sides_json(&mut d, r.expected.as_deref(), r.actual.as_deref());
                declares,
                depends_on,
                depth += usize::from(closes(*j));
                depth += usize::from(opens(*j));
                depth -= usize::from(closes(*j) && !found);
                depth -= usize::from(opens(*j) && !found);
                describe: "`_`".into(),
                describe: "the implicit argument {a} of `f`".into(),
                edges.push((begins, true, self.name(at), at < from));
                edges.push((ends, false, self.name(at), at < from));
                edit: "f {a = ▢}".into(),
                elims.push(0);
                elims[level] = 0;
                else {
                end => end,
                end,
                entry["beneath"] = json!(beneath);
                entry["beneath"] = match entry["beneath"].as_str() {
                face["lines"] = json!(lines);
                false => "  ",
                false => " The other added names are given as this file can write them there.",
                false => "",
                false => "",
                false => &next,
                false => (i, end_a, j, end_b),
                false => (whole_in_lines(&e.value, &e.value_lines, room))
                false => assert_eq!(first_words(&message), hedged, "{unfolded:?}"),
                false => bare(piece).to_string(),
                false => format!("{next}(unfolded: {})", in_text(normal, room)),
                false => in_text(&v.glued, room),
                false => json!({"face": f.face, "term": shown}),
                false => k,
                false => parts.any(|shown| shown),
                first: i,
                first_words(&message(pointing, &wide), 40)[0],
                first_words(&message),
                for b in texts.iter().step_by(7) {
                for j in (0..i).rev() {
                for j in i..p.len() {
                for line in tried_lines(o) {
                format!(
                format!("    `{a}`."),
                format!("    `{b}`"),
                format!("  (`{b}`)"),
                format!("  `{a}` (`{c}`)."),
                format!("  and the other `{b}`. (in `t`)"),
                format!("  and the other has `{y}` (found)"),
                format!("  but this has type `{b}`")
                format!("  but this has type `{b}`"),
                format!("  but this has type `{b}`."),
                format!("  expected type `{a}`"),
                format!("  expected type `{a}`"),
                format!("  expected type `{a}`, but this has type `{b}` (in `t`)"),
                format!("  it has \"`{b}`\". (in `t`)"),
                format!("  That run's refusal: {CLAUSE}"),
                format!("  That run's refusal: {CLAUSE}"),
                format!("  {CLAUSE}"),
                format!("  {words} (in `t`)"),
                format!("  {words}, so writing it may help"),
                format!("  {words}."),
                format!("  {} ‹out of reach a.b› c", words(78)),
                format!("  {}.", "w".repeat(150)),
                format!("`f: g` is open: {long}"),
                format!("`f` is open ({long})"),
                format!("`f` is open — {long}"),
                format!("`f` is open — {long}"),
                format!("`f` is open. {long}"),
                format!("`grind`{}", super::CHOSE_DATA_NOTE),
                format!("`rw`: no room: {long}"),
                format!("`rw`: {long}"),
                format!("Added: `{a}`"),
                format!("dead end: it will then be refused for this: {CLAUSE}"),
                format!("expected type `{a}`"),
                format!("It differs at one place of those that it has in all: for \"`{a}`\""),
                format!("It was refused for `f \": as printed, the x; y\" {a}`"),
                format!("one (`x`: y) {long}"),
                format!("One has `{a}`"),
                format!("use {named} as {under}")
                format!("Write `{a}`. (in `t`)"),
                format!("{package}{module}{}", crate::names::shown(short))
                format!("{said}(another note on ?{n} marks the place){then}"),
                format!("{said}in the header of a `mod _` round this declaration{then}"),
                format!("{words}. (in `t`)"),
                format!("{} …", super::LARGE_SOLUTION_NOTE),
                format!("{} …", super::PROBE_NOT_JUDGED_NOTE),
                format!("{} …", super::SOLVED_LATE_NOTE),
                format!("{}{MARK}{note}", &line[..end])
                found
                found
                found.push((i - 1, from(its_in + 1)));
                found.push((open, from(after + 1)));
                found.push((open, from(closer(i) + 1)));
                found.push((open, super::Bound { scope, label: true }));
                found.push(at);
                found.push(self.name(at));
                from: None,
                from: None,
                g.computed.is_none() && together > BY_SHAPE.width
                head -= 1;
                head.insert(
                head.insert("class".into(), by.class().name().into());
                head.insert("since".into(), "says-more".into());
                head.insert("since".into(), "says-other".into());
                head.insert("tactic".into(), tactic);
                head.insert(name.into(), of(walk, datum, left));
                head: None,
                head: Some("f".into()),
                HelpOutcome::HolesLeft,
                HelpOutcome::NotKnown("a reason".into()),
                hint(),
                hint: hint.to_string(),
                if !after_record && items[i + 1] == close && is(close + 1, "→") {
                if !is(i + 1, "=") {
                if !r.related.is_empty() {
                if (later.0, later.1) == (k, l) {
                if alone {
                if at < part && part < arrow && arrow < end {
                if f.implicit.iter().any(|b| b.instance) {
                if i == open + 1 {
                if is(its_in, "in") {
                if item.is_instance() {
                if item.is_out_of_reach() {
                if k > i + 1 && is(k, ":") {
                if let Some((here, _)) = other {
                if let Some((j, ty)) = asked {
                if let Some(b) = start.take() {
                if let Some(bound) = a.bound[k] {
                if let Some(module) = item.module() {
                if let Some(whole) = item.whole() {
                if let Some(whole) = whole {
                if self.room.get() == 0 {
                if shaped.has_forms() {
                if span.len() > BRIEF_SPAN {
                import_json(line)
                import_refused_json(why)
                in_the_header,
                in_the_header: false,
                in_the_run = !word.ends_with('.');
                interface_hash,
                is_whole_within(&t.glued, room.whole)
                item,
                its_in if its_in < n && token(its_in) == "in" => items[its_in + 1],
                j["abridged"] = json!(true);
                json!({
                json!({"kind": held.kind().name(), "matter": matter.map(Value::Object)})
                json!({"not_yet_data": hyphened(&format!("{:?}", clause.what()))})
                json!({"term": walk.place_of(term)})
                k = part_end(k);
                keep -= 1;
                KernelRef::Con(c) => {
                KernelRef::Def(id) | KernelRef::Sealed(id) | KernelRef::Field(id) => {
                KernelRef::Record(id) => {
                KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => return None,
                KernelRef::Sort(s) => {
                KernelRef::Waiting(_) => return None,
                kind.name().is_none_or(|name| name == kind.key()),
                kind: OriginKind::Implicit,
                kind: OriginKind::Placeholder,
                label
                label
                label
                label
                label
                label
                label
                leads,
                let (close, mut at) = (groups[i + 1].1, i + 1);
                let (mut depth, mut end) = (0, p.len());
                let (named, under) = (
                let a_label = after < self.len()
                let after = (self.group_end(i + 1) + 1).min(self.len());
                let after_record = i > 0 && token(i - 1) == "record";
                let asked = (types.iter())
                let close = groups[i + 1].1;
                let closes = next.len() - next.trim_start_matches(['.', ')', '"']).len();
                let count = &mut in_scope.entry(name).or_default()[usize::from(!outer)];
                let end = line.floor_char_boundary(room.saturating_sub(MARK.len()));
                let faces: Vec<String> = (g.boundary.iter().zip(faces))
                let first = &earlier.id.as_str();
                let found = closes(*j) && depth == 0;
                let found = opens(*j) && depth == 0;
                let help = UnfoldingHelp {
                let its_in = items[i + 1];
                let line = line();
                let lines =
                let mark = antt_text::show::LEFT_OUT_OF_A_SHAPE;
                let matter = (message.matter()).map(|matter| whole(walk, message, matter, left));
                let message = held.message();
                let module = match module.strip_suffix('.') {
                let module = whole.strip_suffix(short.as_str()).unwrap_or("");
                let mut arrow = at;
                let mut d = json!({"kind": r.kind.name(), "span": span(r.span)});
                let mut depth = 0;
                let mut head = serde_json::Map::new();
                let mut k = i + 1;
                let mut line = json!({"labels": f.labels, "term": r.term(f), "type": shown_json(&f.ty), "implicit": names(false)});
                let mut name = json!({"spelled": walk.unit(item.spelled())});
                let mut open = crate::hash::Set::default();
                let mut start = 0;
                let names = |only_instances: bool| {
                let names = || t.glued.split(|c| !crate::token::is_name_char(c));
                let number = rest[1..].bytes().take_while(u8::is_ascii_digit).count();
                let of = (*first, place);
                let other = (o.decided_by.iter().zip(&earlier.decided_by))
                let quoted = lines
                let rest = room.elsewhere.map_or(String::new(), |it| match g.computed {
                let scope = (end + 1, close);
                let shown = abridged(u);
                let Some(closed) = an_open_level(a, b, i, j).filter(|closed| *closed != (i, j))
                let span = &rest[..close];
                let tactic = by
                let text = antt_text::quoted::extent(rest);
                let text = format!("boundary {}", faces.join("\n  | "));
                let together = t.glued.len() + normal.len() + "  (unfolded: )".len();
                let types = [o.id.clone(), format!("Type {}", o.id)];
                let what = whole.map_or("this text", |_| "a form that holds it");
                let whole = match (stated_too, unfolded_too.is_some()) {
                limit_met_json(met)
                line
                line += &next[..closes];
                LineName::Behind { of, declared } => {
                LineName::Here(here) => here.clone(),
                lines.push(line.trim_end().to_string());
                list.push(of(self, item, left));
                long.clone(),
                marks.folded = true;
                marks.form = true;
                marks.item = true;
                match &rest[1..1 + number] {
                match c {
                match c {
                match later.iter_mut().find(|(it, _)| *it == of) {
                match src[..start].trim_end().strip_suffix('(') {
                match src[end..].trim_start().strip_prefix(')') {
                may_do(" — `g` has holes", &[])
                may_do.push((
                members: vec![member],
                Message::from(crate::m!["see ", place(0), format!(" {filler}— a remark")]);
                Met::Assumed { name } | Met::Abstract { name } | Met::Symbol { name } => {
                Met::NotAbstract => {}
                Met::OpenedOutside { by } => j["by"] = listed(by).into(),
                metavariables_shown(&v.glued, &mut open);
                most,
                n == name
                n => format!("`{text}` ({n} places)"),
                name
                name,
                named: declares.clone(),
                names(&nameless_here)
                names.join(" ")
                next.drain(..closes);
                None => "` (found)".to_string(),
                None => all.push(line),
                None => format!("`{}`", whole_name(a)),
                None => format!("`{}`", whole_name(a)),
                None => forms,
                None => forms,
                None => texts.push((&w.text, 1)),
                None => x == y,
                None => {
                None,
                not_had_json(bars)
                NoteKind::ImplicitBinders,
                NoteKind::LargeSolution,
                NoteKind::ProbeNotJudged,
                NoteKind::SolvedLate,
                NoteKind::TacticChoseData,
                NoteKind::TacticReadByOthers,
                NoteKind::TacticReadByOthers,
                NoteKind::VariableLikeAConstructor,
                NoteKind::WaitingTerm,
                o["abridged"] = json!(true);
                o["of_the_child"] = json!(words);
                o["owed"] = (p.owed.iter())
                o["refusal"] = d;
                o["unchecked"] = json!(shown);
                obligations[*from].id,
                obligations[*to].id,
                on_natives: false,
                on_unfolding: !unfolds.is_empty(),
                open.is_empty() && !v.glued.contains("?ℓ")
                ours.contains("see 1:1") && ours.contains("look at 2:1"),
                out.extend(text.lines().map(str::to_string));
                out.push('-');
                out.push('`');
                out.push('`');
                out.push_str("  (that refusal stands outside the hole, and has the names of its own place)\n");
                out.push_str(&elide_middle(&rest[..close]));
                out.push_str(&format!(
                out.push_str(&format!("\n{:columns$}({note})", ""));
                out.push_str(&format!("{next}({AN_ITEM_IN_A_MARK})"));
                out.push_str(&format!("{next}({note})"));
                Part::AsPrinted(format!("{clauses}: ")),
                Part::AsPrinted(format!("{CLAUSE}: ")),
                Part::AsPrinted(format!("{silent}: ")),
                Part::ToDo(" — do this".to_string())
                read = match t[k] {
                renamed.levels = true;
                renamed.levels = true;
                rep.span,
                rep.status == crate::session::Status::Admitted || rep.assumed,
                rest = &rest[close + 1..];
                rest = &rest[close + 1..];
                return (i, j);
                return (i, j);
                return (i, j);
                return format!(
                return line;
                return line;
                return None;
                return None;
                return sentences(&sentence[..i])[0];
                return Some(k);
                return true;
                return Value::Null;
                rhs.into(),
                root: root.to_string(),
                said.contains("first differ where one has `a` (expected)"),
                said.contains(&format!(
                said.push((o, decided));
                self.cut.set(true);
                self.cut.set(true);
                self.members.len() - shown
                self.members[..shown].join(", "),
                sentence.clone(),
                sentence.clone(),
                sentence.to_string()
                shape(walk, shaped, head, left)
                shared.len()
                shown(name)
                shown_json(&unfolded)["abridged"].clone()
                sides: Some(sides),
                site,
                site,
                site: at,
                site: at,
                slot_type: Shown::text("A"),
                Some("(" | "{" | "[") => open.push(i),
                Some(")" | "}" | "]") => drop(open.pop()),
                Some(here) => format!("`{here}` (`{}`)", whole_name(a)),
                Some(k) => self.bound[k].0 == x && self.bound[k].1 == y,
                Some(kept.body_hash(id).expect(held).to_hex())
                Some(known) => known.names.extend(line.names),
                Some(names) => format!("` (found): the comparison waits for {names}"),
                Some(normal) => format!("{forms}{}", unfolded(g, normal, &next, room)),
                Some(Note::new(
                Some(short) => format!("`{}` (`{}`)", crate::names::shown(short), whole_name(a)),
                Some(t) => t.1 += 1,
                Some(why) => format!("{forms}{then}({why})"),
                Some(why) if g.computed.is_none() => {
                Some(why) if t.normal.is_none() && why.starts_with(READS_THE_SAME) => {
                Some(why) if t.normal.is_none() && why.starts_with(READS_THE_SAME) => {
                Some(why) if t.normal.is_none() => {
                Some(why) if t.normal.is_some() => out.push_str(&format!("{next}({why})")),
                Some(with) => {
                sorts,
                src,
                start = at + 1;
                start = Some(i);
                StoppedBy::ABug => "bug",
                StoppedBy::ALimit => "limit",
                StoppedBy::Errors => "errors",
                String,
                Stuck::FlexFlex,
                Stuck::FlexFlex,
                super::implicit_binders_note(&[&crate::ast::ImplicitBinder::in_braces("m")]),
                super::like_a_constructor_note("zero", "ℕ"),
                tail += 1;
                term
                term.plain()
                text
                texts_close = text.is_some();
                texts_of(&["elim", "as", "x", "(", ")", "[", "]", ","], 5),
                texts_of(&["x", "(", ")", "→", "{", "}", "=", "↦", "|", "]"], 5),
                texts_of(&["x", "(", ")", "↦", "|", "]", "let", "in"], 4),
                theirs.contains("see <0>") && theirs.contains("look at <3>"),
                then,
                then: ". Until then …".to_string(),
                told.push(self);
                true => " (in the names of the place that compares them)",
                true => "",
                true => "…".into(),
                true => &*next,
                true => (i, part_a, j, part_b),
                true => aside_in_text(&v.glued, "\n", room),
                true => assert_eq!(
                true => format!("{next}(unfolded: {})", aside_in_text(normal, next, room)),
                true => json!({"face": f.face, "term": null, "call": shown}),
                true => k + 2,
                true => next.trim_start_matches(joins),
                true => parts.all(|shown| shown),
                true => with_long_spans_elided(bare(piece)),
                true => {
                under,
                unfolded.normal.is_some(),
                unfolds: unfolds.iter().map(|name| name.to_string()).collect(),
                used.insert(self.head(at));
                Vec<String>,
                waiting_note_text(2, "`f x`", "which waits: …"),
                walk.spend(16 * EACH);
                walk.spend(16 * EACH);
                walk.spend(16 * EACH);
                walk.spend(8 * EACH);
                walk.spend(8 * EACH);
                walk.spend(8 * EACH);
                walk.spend(8 * EACH);
                what,
                what: "this hole".to_string(),
                while a_name(k) && !token(k).ends_with('.') {
                while arrow < end && t[arrow] != "↦" {
                while at < close {
                word == "record" || before(i).is_some_and(|it| it.1 == "record")
                word if word.ends_with('.') => break false,
                wrong.push(format!(
                |computed: &String| t.glued.len() + computed.len() + "  (computed: )".len();
                || (marks.item
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if a_name(k) {
                } else {
                } else {
                })
                })
                })
                })
                }) =>
                });
                });
                },
                },
                },
                };
                };
                };
                };
                };
                };
                };
            !s.contains("(at") && s.contains("…` …[+") && s.len() <= SUMMARY_CAP + 24,
            "  accepted for now, checked again when this hole is filled: {}{more}\n",
            "  and {more} more (antt's JSON report has them all, under `shows`)\n"
            " and so on",
            " This declaration is an `abbrev`: with a line it unfolds only where all that the line names does, for whoever uses it."
            " What {whose} may wait on and no `unfolding` line can name: {}.",
            " What {whose} may wait on and no module but its own may unfold: {}. If two terms there {DIFFER_IN_PROOFS}.",
            " What {whose} may wait on and no module but its own may unfold: {}. {}.",
            " What {whose} may wait on and this check has no body for: {}. (A lower step of the build hands a body on only if one of its modules passes the definition on by a line marked `unfoldable pub`. Add such a line there, or use a lemma.)",
            " What {whose} may wait on and this module may not unfold by name: {}. ({RIGHT}. {BY_ANOTHER_NAME}.)",
            " — a reason"
            " — a reason",
            " — a reason",
            " — a reason",
            ""
            ""
            "(" => around.push(std::mem::take(&mut in_the_run)),
            "(" => {
            "(" | "{" => elims.push(0),
            "(" | "{" | "[" => match groups[i + 1].1 {
            "(", ")", "{", "}", "[", "]", ",", ";", ":", "=", ".", "|", "↦", "→", "λ", "let", "in",
            "(and 1 more equation: antt's JSON report has them all, under `constraints`)".to_string(),
            "(and 2 more equations, each different: antt's JSON report has them all, under `constraints`)"
            "(and {more} more equations, each different: antt's JSON report has them all, under `constraints`)"
            ")" => in_the_run = around.pop().unwrap_or(false),
            ")" | "}" | "]" if level > 0 => drop(elims.pop()),
            ")" | "}" | "]" | "," | ";" | "|" => elims[level] = 0,
            ")" | "}" | "]" | "," | ";" | "|" | "in" => i,
            ", past a difference in implicit arguments"
            "." | "[" | "]" | "," | ";" => in_the_run = false,
            "1 more metavariable that is shown for this declaration stands for a term"
            "12 stands for",
            "2 more metavariables that are shown for this declaration stand for terms"
            "; ",
            "? stands for nothing",
            "?12 is solved",
            "?2 stands for `r.0`, which waits, e.g. for `A.b`, i.e. version 1.5 of it. (An aside. Its second sentence.) He said \"no.\" {}.",
            "?x stands for y",
            "[" => {
            "[" if elims[level] == 2 => {
            "`f` does not",
            "`g` has hole",
            "`{name}`, a constructor of {}",
            "a native operation computes only at literals. Rewrite by its laws: the modules below `Prim.Native.Nat` state the clauses of the operations (`use Prim.Native.Nat.compare`, then `compare.suc-suc`; likewise `div` and `mod`; `bit_and-bitwise`, `shift_right-div` and their kin stand in `Prim.Native.Nat` itself), and the library `native` proves more (`native.Nat` and the modules beside it)"
            "a native operation computes only at literals. Rewrite by the laws that its own module and the modules below it state"
            "a proposition symbol that does not hold where the operation is unfolded",
            "a tuple needs a type here",
            "a".repeat(100)
            "a".repeat(3 * super::SPAN_CAP),
            "antt found no way to write {names} here{so}. It can miss a module that this file does not import: a `use` line for one that passes the item on may help"
            "as printed, ",
            "as printed, the first 4096 bytes of the two types are identical apart from levels that are not solved yet: "
            "as printed, the first 4096 bytes of the two types are identical",
            "as printed, the first 4096 bytes of the two types are identical: "
            "as printed, the first 4096 bytes of the two types are identical; computed as far as they go, the two types are `a` (expected) and `b` (found): ",
            "as printed, the two types agree until one ends (expected), and the other goes on with `× Path A (h x) []` (found): "
            "as printed, the two types agree until one ends (found), and the other goes on with `× Path A (h x) []` (expected): "
            "as printed, the two types differ only where one has `(x : A)` (expected), right after `P`, and the other has `b; c` (found): ",
            "as printed, the two types"
            "as" if elims[level] == 1 => elims[level] = 2,
            "at": span(e.at),
            "auxiliaries": v.auxiliaries.iter().map(|(n, i, b)| json!({
            "b".repeat(super::SHOWN_CAP),
            "beneath": beneath,
            "binders": binders,
            "binders": part.binders.iter().map(|(name, ty)| json!({"name": name, "type": crate::message::antt_syntax::part(ty)})).collect::<Vec<_>>(),
            "body_hash": v.body_hash,
            "but this has",
            "by": span(*by),
            "call": head.call.as_ref().map(call_json),
            "computed as "
            "computed as far as they go, the first 4096 bytes of the two types are identical",
            "computed as far as they go, the two types differ only where one has `{unfolded}` (expected) and the other has `ℕ` (found)"
            "computed": part.computed.as_ref().map(crate::message::antt_syntax::part),
            "definition": definition,
            "describe": describe,
            "Each added name stands on that line as this file can write it there.".to_string()
            "edit": e.edit,
            "elim" => elims[level] = 1,
            "elim", "as", "record",
            "expected typ",
            "expected type `A`, but this has type `B`",
            "expected type `F {}`, but this has type `G`",
            "expected type `ℕ`, but this has type `Bool`",
            "f.@0",
            "g.@where.go",
            "hcom: two tubes disagree on their overlap: `f a` versus `{big}END` (at `hcom 0 1 A [{big}] a`) (in `h`)"
            "in_marks": laid.in_marks,
            "in_scope": e.in_scope,
            "interface_hash": v.interface_hash,
            "item": v.item,
            "kind": "beneath",
            "kind": "clause",
            "kind": "does-not-unfold",
            "kind": "head-of",
            "kind": "metavariable-introduced",
            "kind": "not-in-scope",
            "kind": "only-difference",
            "kind": "part-left",
            "kind": "pattern",
            "kind": "placeholder-decided",
            "kind": "refused-at",
            "kind": e.kind.name(),
            "let" => match items[i + 1] {
            "let" if a_name(i + 1) && (is(i + 2, ":") || is(i + 2, "=")) => {
            "lines": laid.lines,
            "name": crate::names::shown(&e.name),
            "name": name,
            "name": name,
            "name": v.name,
            "nodes": nodes,
            "nodes_are_a_floor": written_out.is_none(),
            "normal": part.normal.as_ref().map(crate::message::antt_syntax::part),
            "note": e.note,
            "nothing in this file uses `{}`: take them off the `use` line",
            "out_of_scope": laid.out_of_scope,
            "p",
            "places": places,
            "pruning the arguments it cannot depend on would leave an ill-typed metavariable".into()
            "shown": crate::message::antt_syntax::term(head.shown.plain()),
            "sides": sides.iter().flat_map(|sides| sides.iter()).map(|(is, half)| json!({"is": is, "text": &*half.print()})).collect::<Vec<_>>(),
            "sides": sides.iter().map(|(is, half)| json!({"is": is, "text": &*half.print()})).collect::<Vec<_>>(),
            "slot_type": shown_json(&e.slot_type),
            "sorts": v.sorts,
            "span": span(*at),
            "span": span(*at),
            "span": span(*at),
            "span": span(*placeholder),
            "stand for open places of sections, which have no names in the text, so that type does not paste back as it stands: to name one, write its section as a λ"
            "stands for the open place of a section, which has no name in the text, so that type does not paste back as it stands: to name it, write the section as a λ"
            "stated": &*part.stated.print(),
            "Take the symbol out of the definition, or seal the operation under it too.",
            "term": if row.whose.is_some() { "found" } else { "term" },
            "That run had more unfolded, which is listed after \"Added:\".".to_string()
            "the `where`-bound function `go`",
            "the implicit argument {A} of `f`",
            "the metavariable is applied to something other than distinct variables".into()
            "the metavariable stands under an elimination the solver does not invert".into()
            "the sentence"
            "the sentence",
            "the solution still mentions an undetermined metavariable, so its universe cannot be read yet".to_string()
            "the two sides may simply be different. If they should be equal, what stands between them may be {}. {}.",
            "this call is not structural — no split above it expresses it: …[+15 bytes]"
            "This file cannot write that constructor; to bind a variable, give it another name"
            "To match that, bind another name here and take it apart with `elim`, or write clauses, with the pattern `{written}`; to bind a variable, give it another name. (The pattern of a λ or a `let` matches no constructor.)"
            "Type 0",
            "type": e.ty.as_ref().map(shown_json),
            "types",
            "unfolding {}",
            "value": e.value.as_ref().map(shown_json),
            "w".repeat(150)
            "waits_for": waits_for,
            "what the two types compute to is not shown, because one could not be computed (expected: computing it took more than 200000 steps): ",
            "what the two types compute to is not shown, because one could not be computed (it holds an `unfold … in`)",
            "where a refusal may wait on definitions that do not unfold, antt runs the declaration again with them unfolded, to see whether that is all it needs. Here it could not.{shut}"
            "which has no body: it is an axiom, or has holes",
            "which is abstract and which the operation does not unfold",
            "whole": laid.whole,
            "within": part.within.as_ref().map(|(under, record)| json!({"under": under, "record": crate::message::antt_syntax::part(record)})),
            "word ".repeat(40)
            "write `simp unary_clauses at h` to rewrite the type of a term `h`, or `simp unary_clauses t` to rewrite the goal for `t` to prove, with `from native.Numerals use unary_clauses`. A native operation computes only at literals. That set serves `a + suc n`. For `0 + n` and `suc a + n` put `zero-add` and `suc-add` of `native.Nat` beside it, `simp (unary_clauses, zero-add, suc-add) t`, or rewrite by an equation that `omega` proves"
            "Write `{a}`. That run's refusal: {CLAUSE}: expected type `{b}`, but this has type `{a}`. Mark it so."
            "written_out_at_most": written_out.filter(|it| *it < 10u64.pow(15)),
            "x".repeat(GOAL_CAP - 60),
            "x".repeat(GOAL_CAP),
            "x".repeat(super::LINE)
            "{" if a_name(i + 1) && (is(i + 2, ":") || is(i + 2, "as")) => {
            "{" | "}" | "=" => {}
            "{CLAUSE}; computed as far as they go, the two types differ only where one has `p` (expected) and the other has `q` (found): expected type `{a}`, but this has type `{b}`"
            "{COMPUTED} two {what} are `{x}` ({}) and `{y}` ({})",
            "{dotted}{more} {means} in the block `mod {q} … where`: to reach {that}, give another name in the block"
            "{dotted}{more} {means} of the module `{module}`, which is brought in as `{as_a_module}` too: for {that}, write {rooted}{so_on}, or bring the module in `as` another name"
            "{dotted}{more} {means} of the module `{module}`, which the module `{}` passes on under the same name: for {that}, bring the module in under another name, `use {q} as …`, or write {rooted}{so_on} if that module can be named from here",
            "{e}"
            "{head}: a text outside the extension's module can unfold the operation, by an `unfolding` line that names {}. {alone} Take `unfoldable` off, and export lemmas.",
            "{head}: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: {through}it reaches {}, {which}. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes ({page}, duty 7). {remedy}",
            "{head}: the operation is not abstract, so it equals its definition in every file. {alone} Take `abbrev` off the operation, and export lemmas."
            "{IMPLICIT_BINDERS_NOTE} the binder {} is the signature's implicit argument: a λ here leaves it out, or writes `{}` at its place",
            "{IMPLICIT_BINDERS_NOTE} the binders {} are the signature's implicit arguments: a λ here leaves them out, or writes each {brackets} at its place",
            "{lead} two {what} agree until one ends ({ends}), {GOES_ON}`{rest}` ({longer}){beneath}: "
            "{lines:#?}"
            "{names} {are} not in scope at this hole{so}. An implicit argument can be bound in the clause first"
            "{next}(computed from:{next}  {})",
            "{next}(unfolded:{next}  {})",
            "{NOT_COMPUTED} {what} compute to is not shown, because {failed} be computed ({why})"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{s}"
            "{s}"
            "{text}"
            "{the_two} are `{}` ({}) and `{}` ({})",
            "{tried} was admitted by the kernel. {had} {WHY} Nothing of the trial is kept: the declaration stays refused{until}. Added: {}. These suffice; fewer may do. {as_written}{abbreviation}",
            "{tried} was not refused: it has holes, as the text has. {had} {WHY} Nothing of the trial is kept. Added: {}. {as_written}{abbreviation}",
            "{tried}"
            "{}  (unfolded: {})",
            "{} {}",
            "{} {}",
            "{} {}",
            "{}",
            "{}",
            "{}",
            "{}",
            "{}",
            "λ" => in_the_run = true,
            "λ" | "(" | ")" | "{" | "}" | "=" | "." | "[" | "]" | "," | ";"
            "ℕ → ℕ",
            "ℕ",
            "↦" if a_name(i + 1) && token(i + 1).ends_with('.') => bound[i + 1] = from(i + 2),
            && !bare(said).is_empty()
            && !self.lines.iter().any(|line| marks_in(line).folded)
            && !self.over(i + 1)
            && !text.contains('`')
            && !text.ends_with(antt_text::print::CUT_MARKER);
            && ((*p, *q) != (0, 0) || (a.part_end(*p), b.part_end(*q)) != ends)
            && (a.projected(*p).zip(b.projected(*q))).is_some_and(|(x, y)| x != y)
            && a_name(i)
            && a_name(open + 1)
            && is(open + 2, ":")
            && let [from, between @ .., to] = shared
            && let Some(next) = decls[earlier].depends_on_unadmitted.first()
            && let Some(open) = opener(part)
            && match last(self.of_the_first.get(x)).max(last(self.of_the_second.get(y))) {
            && matches!(self.at(i + 1), ":" | "=" | "as")
            && matches!(self.at(i - 1), "{" | ";")
            && self.binds(i).is_none()
            && self.in_marks.is_empty()
            && self.out_of_scope.is_empty()
            && t[open] == "("
            && t[open] == "["
            && t[open] == "{"
            &["(", ")", ",", "λ", "x.", "?0", ":", "ℕ", "+"][..],
            &["[", "]", "{", "}", "let", "in", "↦", "x.", "x", ":", "|"][..],
            &b[b.len() - 30..]
            &body,
            &format!(
            &format!("Define {}, or write the operation without it.", shown(name)),
            &format!("{{0}} (f a) {cut}"),
            &format!("{{?ℓ2}} (f a) {cut}"),
            &in_text(&stopped, &room)[SHOWN_CAP..]
            &long.glued[GOAL_CAP - 5..]
            &mut o,
            &mut short,
            &mut within,
            &pair[pair.len() - 60..]
            &vec!["?9", "x?1", "a\n?10 b\t?11", "say \"?12\""],
            '"' => antt_text::quoted::scan(rest).map_or_else(|_| line(), |(len, _)| len),
            '"' if !quoted => said = !said,
            '"' if texts_close => {
            '(' => (opens, depth) = (if depth == 0 { i } else { opens }, depth + 1),
            '(' if !quoted => depth += 1,
            '(' if !quoted => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ')' if !quoted => depth -= 1,
            ')' if !quoted => depth -= 1,
            '.' if matches!(Made::at_the_start_of(&rest[1..]), Some((Made::Form(_), _))) => {
            ':' if depth == 0 && sentence[i..].starts_with(": ") && sentence[..i].contains(' ') => {
            '@' if crate::token::is_name_char(before) || before == ESCAPE_CLOSE => {
            '`' => quoted = !quoted,
            '`' => quoted = !quoted,
            '`' => quoted = !quoted,
            '…' if rest.starts_with("…[") => upto(']'),
            '‹' => upto('›'),
            '‹' if !crate::token::is_name_char(before)
            '‹' if !crate::token::is_name_char(before)
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("  ", 2)
            ("", around)
            ("?0 {L} → ?1 {L}", "Pair {L} {L}", ""),
            ("Big", "Big", "as printed, the two types are identical: "),
            ("differ only", "computed as "),
            ("expected", &under(&format!("{one} × P y"))),
            ("f {L} {L} ≡ ?0 + b", "f {L} {L} ≡ c", ""),
            ("f {L} {L} ≡ c * d", "f {L} {L} ≡ ?0 a", ""),
            ("first differ", "expected typ"),
            ("found", &under(&one)),
            ("plus (x", "plus (x y) z"),
            ("plus x y", "plus x"),
            ("plus x", "pl"),
            ("Type 0", "Type 1", ""),
            ("{0, κ + 1}", "{0, ?ℓ1 + 1}"),
            ("{0, κ + 1}", "{?ℓ0, ?ℓ1}"),
            ("{1 ⊔ ?ℓ0, κ}", "{1, κ}"),
            ("{1}", "{1 ⊔ ?ℓ0}"),
            ("{1}", "{?ℓ0 + 1}"),
            ("{?ℓ1}", "{?ℓ2}"),
            ("{?ℓ2}", "{0}"),
            ("{H} (List ℕ) x", "{H} (?1 a) y", ""),
            ("{H} a`b {L}", "{H} c {L}", ""),
            ("{H} ℕ (suc big)", "{H} ?0 big", ""),
            ("{L} {L} {L}", "{L} {L} {L} x", ""),
            ("{L} → {L} → {L} → {L}", "Bool", ""),
            ("{κ + 1}", "{?ℓ2}"),
            ("{κ + 2}", "{?ℓ0 + 1}"),
            ("{κ ⊔ 1}", "{?ℓ0 ⊔ ?ℓ1}"),
            (&["M.f", "M.secret"][..], false),
            (&["M.f"][..], true),
            (&["M.secret"][..], false),
            (&[][..], false),
            (' ', _) if line[at..].starts_with(|next| next != ' ') => {
            ('`', None) => opened = Some(begins.len() - 1),
            ('`', Some(word)) => (closes_at[word], opened) = (Some(begins.len() - 1), None),
            (0..k).rev().find(|j| {
            (0..self.made_from.len())
            (a.group_end(i) + 1).min(a.len()),
            (b.group_end(j) + 1).min(b.len()),
            (BY_SHAPE, (lead, note))
            (false, false) => "",
            (false, true) => " apart from levels that are not solved yet",
            (first.kind, second.kind),
            (first.spelled(), Some(second.spelled()))
            (format!("    x : P {text} {}", words(90)), &text),
            (format!("  so `f {text} {}`", words(90)), &text),
            (format!("  {} `{}`.", words(70), words(70)), &*words(70)),
            (format!("  {} …[+691 bytes]", words(78)), "…[+691 bytes]"),
            (format!("  {}\t {}", words(79), words(90)), "word\t"),
            (from, n) = (self.part_end(from), n + 1);
            (from, rest) = (sentence.len() - after.len(), after);
            (from..end).contains(&self.at)
            (HelpOutcome::Admitted, "was admitted by the kernel."),
            (HelpOutcome::StillRefused, "was refused too."),
            (long.clone(), 0, "mend it", &long),
            (message[at..].split(": ").next())
            (NoteKind::Internal, super::internal_note("a fault")),
            (NoteKind::WaitedFor, waited_for_text(2, "this hole")),
            (NoteKind::WaitingTerm, waiting_more_text(3)),
            (o.decided_by.iter().map(|e| (e.edit.clone(), e.at))).collect()
            (passer.to_string(), under.to_string());
            (piece, *long, label)
            (r.fields.get(k + 1)).is_some_and(|next| next.labels.len() > f.labels.len());
            (root, before) = (next.as_str(), earlier);
            (self.context.iter().chain(&self.opened)).flat_map(|e| e.ty.iter().chain(&e.value));
            (self.context.iter_mut()).for_each(Entry::keep_a_value_with_a_form);
            (self.names.iter()).any(|name| matches!(name, LineName::Behind { of, .. } if *of == at))
            (Some([p, q]), Some([wide_p, wide_q])) => [(p.0, wide_p.1), (q.0, wide_q.1)],
            (Some(p), Some(q)) if a.at(a.group_start(p)) == b.at(b.group_start(q)) => {
            (start_a, end_a, start_b, end_b)
            (super::laid_out(message, 0).iter())
            (super::laid_out(message, around).iter())
            (super::NoteKind::WaitingTerm, super::NoteKind::WaitedFor)
            (true, false) => " apart from the names of bound variables",
            (true, serde_json::json!(true))
            (true, true) => {
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            ) = match by_place.of(
            )),
            )),
            ));
            ))]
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
            );
            );
            );
            );
            );
            );
            );
            );
            );
            );
            )? {
            )],
            ..
            ..e.clone()
            ..little
            ..room
            ..waits(false)
            .and_then(clause_in_front)
            .as_array()
            .chain(&self.computed)
            .chain(&self.normal_note)
            .chain(advice)
            .chain(found)
            .chain(probe)
            .chain(self.context.iter().filter_map(stated_if_it_fits))
            .collect()
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .expect("a list")
            .filter(|(at, u)| first(u) == Some(*at))
            .filter(|(p, q)| !a.list(*p) && !b.list(*q))
            .filter(|at| *at >= from)
            .filter(|d| d.depends_on_axioms.contains(listed_as))
            .filter(|k| k.is_a_warning())
            .filter(|needed| !needed.is_empty())
            .filter(|rest| begins_with_a_clause(rest))
            .filter_map(|entry| entry["text"].as_str())
            .find(|(_, d)| !decided.0.is_empty() && *d == decided)
            .find(|(p, q)| match (a.ended_by(*p), b.ended_by(*q)) {
            .find(|at| p.at(*at) == ",")
            .find(|d| own && d.status == crate::session::Status::Axiom && d.name == axiom.name);
            .find(|joint| sentence[i..].starts_with(joint));
            .into();
            .into();
            .into();
            .into();
            .into_iter()
            .into_iter()
            .is_some_and(|&(_, c)| c.is_alphanumeric() || matches!(c, '_' | '-' | '\'' | '′'));
            .iter()
            .iter()
            .iter()
            .map(equation)
            .map(str::len)
            .map(String::as_str)
            .map(|(_, u)| {
            .map(|(declares, under)| UseAs {
            .map(|(text, places)| match places {
            .map(|at| self.at(at))
            .map(|a| match &a.declared_as {
            .map(|a| match &a.written_as {
            .map(|blank| obligation_json(blank, span))
            .map(|c| c.get("abridged").cloned())
            .map(|e| (e.edit.as_str(), e.at))
            .map(|h| json!({"shown_as": format!("?{}", h.number), "name": h.name, "site": span(h.at)}))
            .map(|k| format!(" — remark {k} {}", "word ".repeat(200)))
            .map(|line| line.len() + 1 + columns)
            .map(|name| format!("`{}`", crate::names::shown(name)))
            .map(|name| format!("`{}`", crate::names::shown(name)));
            .map(|name| match name {
            .map(|needed| format!("({})", self::to_paste(&needed)))
            .map(|piece| (piece.to_string(), 60)),
            .map(|p| json!({"variable": p.variable, "labels": p.labels}))
            .map(|w| json!({"site": span(w.site), "text": w.text}))
            .map(|x| write(&crate::names::shown(x)))
            .map_or(start, |at| at + 1);
            .map_or_else(String::new, |stretch| format!(", right after `{stretch}`,")),
            .replace("{CUT}", antt_text::print::CUT_MARKER)
            .replace("{L}", "Algebra.Structures.CommutativeMonoid")
            .rev()
            .sum();
            .sum();
            .then(|| format!("{more}{}", &self.text[self.spans[first].0..end]))
            .then(|| from(if is(i + 1, "}") { i + 2 } else { i }))
            .to_vec();
            // (`call` is absent where the face is listed by its value)
            // (`‹` may stand in a name: a mark begins a name, and is closed on its line)
            // (A `;` ends a record's field. Alone, it leaves the word before it whole, so that a bound variable there still reads as that variable.)
            // (a `_` further on is a blank, and no use of a binder `_`)
            // (a `λ`'s binders end on one side only)
            // (a binder, a label and a blank are no uses of a name)
            // (a clause that is made of words and terms, as where a text was cut)
            // (a display that is not shown, nor the computed form in its place: what it would have said of that form holds of what is shown of it here)
            // (a field's binder stands apart from the label on one side only: `x as x' : A` against `x : A`)
            // (a level that is not solved yet is passed over, and the next difference is the first and never the only one)
            // (a list of items is read as it was: no operator is looked for in a record value, a tuple or a system)
            // (a name in prefix form is no operator between operands)
            // (a name of that spelling past the binder's scope is another name)
            // (a nameless report is a scope error outside any group: it declares nothing)
            // (a tactic's finding, whose author antt may not know: its fields stand under a key of their own, so that one may be called `class` or `tactic`)
            // (absent where nothing of that text waits for a hole outside the contents)
            // (absent where the value stands on one line)
            // (after an operator that both have, the halves begin behind it)
            // (an operand begins after the binders: the operators are the body's)
            // (as a text writes it, `«use»`)
            // (as text: it may have up to 39 digits, and a field that is now a number and now a string would be worse than either)
            // (behind a qualifier's dot a square bracket is a part of the name, `List.[]`)
            // (each an object of several values, with a file's or a module's name)
            // (every other chunk is a quoted span; a last backtick with no partner quotes nothing)
            // (halves are not widened to the two texts whole, which would say nothing: a variable that is wrong twice keeps its pointer)
            // (how far an `elim e as P` has been read when the bracket comes)
            // (no half is empty: `∅` is taken for an operator, so the operand before it would be)
            // (no text can write the constant that an `unfold … in` stands for)
            // (no word shows this term, so the message's `use` lines may not cover it: it keeps its whole paths)
            // (nor for a binder with nothing in its scope)
            // (nor for a name in the middle of a part that is left out)
            // (nor is a typed binder inside the part a use of an outer name so spelled)
            // (nor where the wider halves leave a later difference too)
            // (not for what only looks like one: a face of a system binds nothing, nor does a label of a record value or of a named argument, and a `let`'s name is not bound in what it stands for)
            // (nothing of its words, which stand in the error's own message: the kind that its error was of, and its matter: `null` where the place that made it is not converted, or
            // (one of the two groups is a list: both are read by brackets alone)
            // (one that shows a hole or an open blank tells where that stands)
            // (Punctuation alone begins no line. What closes the words before it stays with them: a sentence's full stop, a bracket, a quotation
            // (so too for a label of a record type, which the later fields' types name)
            // (the braces of a record update hold no implicit argument)
            // (The display's items in marks have been told of by name, so [`goal_type_text_in`] says nothing of such items. The forms under the display may hold some too.)
            // (the first clause is one piece with the words before it, "That run's refusal: ")
            // (the last piece of a mixfix name stands right before an operator)
            // (the normal form has a line of its own too, where it does not fit behind the stated type)
            // (the outermost binder's name comes first, whatever was bound and closed before it)
            // (the probe's words abridged as an error's message is: `message_json`)
            // (the run ends at a full stop that stands alone, behind a binder with its type: what follows is the body)
            // (the run unfolded something else, or more than the hint names: to follow the hint is not what was tried)
            // (The same words are not said twice: they stand in the error that this note stands under. Nor a long refusal for a few words' difference.
            // (the two go on with other operators: from the operand on)
            // (Two forms that do not fit on a line together have a line each, the computed form first. The stated type stands WHOLE under it, and is not cut
            // (two halves that would read alike, the operator in the middle that is left out: by brackets alone)
            // (two operands differ: the halves take in both, with the operator)
            // (what comes after the operator that ends the operand is not asked)
            // (what follows the `let` ends at its `in`, and what stands before it goes on behind that)
            // (what would give it one: spelled out where it can be)
            // (where the stretch begins in the buffer)
            // a `let`'s `in` ends the scope of what is bound between the `let` and it, and of nothing else
            // a binder apart from its label on one side alone is no difference, also where the other side's label is its record's last
            // a difference inside two implicit arguments of one name gives way to a later one, and is told where there is none
            // a long part keeps its head and its end, and the text before it its end
            // a name bound at the same place on both sides is no difference, as far as its scope goes: under a second binder
            // a projection stands after its brackets, and belongs to the part
            // a quoted part that shows a name whose binder stands before it says so: both parts, one of them, or each with its own spelling; not for a name that the part itself binds
            // A refusal that is quoted comes last, after what may be done.)
            // a string is one token: a `;` or a bracket in it ends nothing, and it is quoted whole
            // a text that the printer cut: never "only"
            // a λ's run, a binder with its type, a line
            // an `elim`'s cases, and what tells them from a system
            // an implicit function type and a record type
            // an operator stands after its first operand: two groups with other operators are what differs, and no half reaches beyond an operand
            // each of those binders may be spelled unlike on the two sides, and is no difference; a label may not
            // identical: always said, however short
            // mark, which right after a span can only close.)
            // more than one part differs: "first", never "only"
            // names bound at the same place are no difference; a bound name never matches a free one, and a record's field is not bound
            // nor in its binder's own type
            // not past the item of a list in which its binder stands: a later label, and a use of it, are other names
            // nothing is left of it, at once or because the binder of `m` is left out in its turn: no place is said
            // nothing is said where the first difference has an unsolved `?N`, alone or applied, on either side
            // nothing to add: the texts whole, one going on where a short one ends, short ones, a `?N` in front, a backtick in a name
            // one part differs, and nothing else
            // short as under a display: nothing that stood on the one line is left out. What is said after them then has a line too.)
            // so for every binder that antt prints: several names with one type, an implicit function type's, a `let`'s, those of an `elim`'s case, a line's, a tube's
            // the names that a λ binds past an implicit binder, or in one, are bound names too: two sides that spell them unlike do not differ there
            // the same error as data, beside the message: absent when it fits
            // the sides fall out of step: the rest of the group, or both groups whole where one ends
            // the text before it begins after the last name whose binder it would leave out; a binder that it holds keeps its names
            // where it is held with its words alone)
            0 => head,
            0 => String::new(),
            0 => String::new(),
            0,
            1 => ("1 declaration that depends".to_string(), "was"),
            1 => format!(", on which {} rests", the_first_few(&names)),
            2
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            [
            ["  to deci", "  note: a", "  ⊢ ?1 ", "  tried: "],
            ["a-definition-with-a-long-name"; 8].join(" ")
            ["as printed, ", "computed as "]
            ["as printed, ", "expected typ", "but this has"]
            ["do this", "`f` does not", "expected typ", "but this has"]
            ["do this", "expected typ", "computed as "]
            ["expected typ", "but this has", "`f` does not", "a reason"]
            ["expected type `A`, but this has type `B`", "  a reason"]
            ["One. (in `t`)", "  Two."]
            ["∷".repeat(100), "  a reason".to_string()]
            [format!("{short}{label}")]
            [format!("{words} for \"`a`; `b`\" it has {words} (in `t`)")]
            [one_line]
            [words.to_string(), format!("  {words} (in `t`)")]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ]
            ] {
            ])
            ])
            ]);
            ],
            _ => [head(x), head(y)],
            _ => break (k, l) != (i, j),
            _ => format!(", on which {} rest", the_first_few(&names)),
            _ => items[i + 1],
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => Some(figures.bytes),
            _ => Some(figures.limit),
            _ => Vec::new(),
            _ => with_its_texts_masked(&text),
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ if !in_the_run => {}
            _ if quoted => {}
            a.group_start(i).saturating_sub(1),
            after(
            after(
            after("record { x :", texts_of(&["x", ":", ";", "}", "→", "{"], 5)),
            after("{ x :", texts_of(&["x", ":", ";", "}", "→", "{"], 5)),
            all
            all
            all(&h.added)
            all(&h.added)
            all.push(&sentence[from..i]);
            all.push(&text[from..end]);
            all.push(i);
            all.sort_unstable();
            AN_ITEM_IN_A_MARK,
            antt_text::print::CUT_MARKER
            antt_text::print::CUT_MARKER
            ArenaFull::Commit => "not-committed",
            ArenaFull::IdSpace => "ids-spent",
            ArenaFull::ScratchIds => "scratch-ids-spent",
            ArenaFull::Table { .. } => "table-full",
            as_declared(&barred)
            as_declared(&left_out)
            as_declared(&nameless)
            as_declared(&native),
            as_declared(&native).replace("), `", ") or `"),
            as_declared(&of_omega)
            asks_for.entry(e.slot_type.glued.as_str()).or_insert(j);
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(filled.contains('\n') && filled.contains(whole), "{filled}");
            assert!(filled.lines().all(fits), "{filled}");
            assert!(lines[0].ends_with("mend it"), "{lines:?}");
            assert!(said.contains(&format!("`{short}`")), "{said}");
            assert!(super::agree_as_far_as_read(&said), "{x} / {y}: {said}");
            assert!(super::filled(&odd.repeat(200_000)).contains('\n'));
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!((&*lines[0], lines[1].trim()), (first, second.trim()));
            assert_eq!(again, said, "{x} / {y}");
            assert_eq!(crate::message::antt_syntax::message(&message), one_line);
            assert_eq!(DeclKind::from_name(k.name()), Some(k));
            assert_eq!(filled.replace(&format!("\n{:margin$}", ""), " "), line);
            assert_eq!(K::from_name(k.name()), Some(k));
            assert_eq!(kind.is_a_warning(), super::is_a_warning(words), "{words}");
            assert_eq!(kind.name(), note_kind(words), "{words}");
            assert_eq!(lines(&span, to_do), 2, "{n}");
            assert_eq!(lines.last(), Some(&format!("  {line}")));
            assert_eq!(note_kind(&waiting_more_text(k)), Some("waiting-term"));
            assert_eq!(note_kind(other), None, "{other}");
            assert_eq!(NoteKind::of_key(kind.key()), Some(kind));
            assert_eq!(summary(&format!("{clauses}{own}")), own, "{clauses}");
            assert_eq!(waiting_note(&waiting_more_text(k)), None);
            assert_eq!(waiting_note(other), None, "{other}");
            at = self.part_end(at);
            at = self.part_end(at);
            at = self.part_end(at);
            at,
            at,
            at.is_some_and(|(i, word)| {
            at.map_or(Span::default(), |d| d.span),
            at_natives("Then")
            at_natives("What to do")
            b.group_start(j).saturating_sub(1),
            b.starts_with(&"x".repeat(SHOWN_CAP)) && b.ends_with("…[+904 bytes]"),
            before + label.len()
            before = Some(d);
            before(
            before,
            behind_package,
            behind_package,
            beneath,
            beside
            beside.item
            binders = first;
            body: body.to_string().into(),
            bound,
            break false;
            break;
            by.entry(axiom).or_default().push(&m.name);
            c => c.len_utf8(),
            c.kind == ConstraintKind::Value && c.lhs.len() + c.rhs.len() <= BRIEF_SPAN * 2
            came,
            CaughtDuring::AHolesNormalForm => "a-holes-normal-form",
            CaughtDuring::ASidesNormalForm => "a-sides-normal-form",
            CaughtDuring::ATrialOfTheUnfoldingHelp => "a-trial-of-the-unfolding-help",
            CaughtDuring::HoldingWhatWasFilledIn => "holding-what-was-filled-in",
            CaughtDuring::ItsOwnRun => "its-own-run",
            CaughtDuring::PrintingWhatWasBuilt => "printing-what-was-built",
            CaughtDuring::ReadingBackWhatTheCacheWrote => "reading-back-what-the-cache-wrote",
            CaughtDuring::Recording => "recording",
            CaughtDuring::ShowingAComparison => "showing-a-comparison",
            chars.next();
            child,
            child,
            child,
            children_given,
            children_given,
            children_given,
            ConstraintKind, ConstraintRef, Edit, Obligation, Origin, OriginKind, Shown, Stuck,
            ConstraintKind, ConstraintRef, Edit, Obligation, Origin, OriginKind, Shown, Stuck,
            ConstraintKind::Level => "level",
            ConstraintKind::Universe => "universe",
            ConstraintKind::Value => "value",
            ConstraintRef::new(
            constraints: vec![
            constraints: vec![ConstraintRef::new(
            continue;
            continue;
            continue;
            continue;
            continue;
            covered |= COVERED.contains(&name);
            crate::m![words(format!(
            crate::message::Message::from(format!("expected type `{a}`, but this has type `{b}`"));
            crate::message::Part::Import(import) => Some(import),
            crate::message::Part::NotHad(not_had) => Some(not_had),
            crate::message::Since::SaysMore => {
            crate::message::Since::SaysOther => {
            crate::message::Since::Whole => {}
            crate::message::words(
            crate::message::words("` (expected) and the other has `q` (found): "),
            crate::names::written(through)
            cut |= shown != s;
            cut,
            cut,
            cut: lhs_cut || rhs_cut,
            Data::Absent => Value::Null,
            Data::Declared(syntax) => walk.text(syntax.text()),
            Data::EndingToken(token) => walk.text(token.text()),
            Data::Flag(flag) => json!(flag),
            Data::Held(held) => {
            Data::Import(line) => {
            Data::ImportRefused(why) => {
            Data::KernelsKind(kind) => json!(format!("{kind:?}")),
            Data::Level(level) => walk.unit(level.as_str()),
            Data::Limit(limit) => json!(limit.name()),
            Data::LimitMet(met) => {
            Data::Many(items) => walk.list(items, left),
            Data::Meta(name) => walk.unit(name.as_str()),
            Data::Name(item) => {
            Data::NamePart(part) => walk.text(part.text()),
            Data::NotHad(bars) => {
            Data::NotYet(clause) => {
            Data::Number(n) => json!(n),
            Data::Path(file) => walk.text(file.text()),
            Data::Place(place) => {
            Data::Quoted(text) => text.text().map_or(Value::Null, |text| walk.text(text)),
            Data::Shaped(shaped) => {
            Data::Signed(n) => json!(n.to_string()),
            Data::Span(at) => {
            Data::Syntax(syntax) => {
            Data::Term(ShownTerm::NotWritten(why)) => json!({"not_written": why.name()}),
            Data::Term(ShownTerm::Term(term) | ShownTerm::Clipped(term, _)) => {
            Data::WordsOfATactic(said) => walk.text(said.text()),
            decided_by: vec![Edit {
            decided_by: Vec::<Edit>::new(),
            DeclKind::Data => "data",
            DeclKind::Data => Some(DeclKind::Record),
            DeclKind::Definition => "definition",
            DeclKind::Definition => Some(DeclKind::Data),
            DeclKind::Lifted => "lifted",
            DeclKind::Lifted => Some(DeclKind::Set),
            DeclKind::None => "none",
            DeclKind::None => None,
            DeclKind::Record => "record",
            DeclKind::Record => Some(DeclKind::Lifted),
            DeclKind::Set => "ruleset",
            DeclKind::Set => Some(DeclKind::None),
            DefBody::Assumed | DefBody::Sealed | DefBody::Symbol(_) => None,
            DefBody::Checked(_) | DefBody::Withheld => {
            depends_on.dedup();
            depends_on.sort();
            depth += word.matches(['(', '{', '⦃', '[']).count() as i32;
            depth -= word.matches([')', '}', '⦄', ']']).count() as i32;
            depth < 0 || (outside && !word.is_empty() && !word.chars().any(char::is_alphanumeric))
            e.contains("bytes]…") && e.starts_with("ℕ → ℕ") && e.ends_with("→ ℕ"),
            e.len()
            elsewhere: None,
            elsewhere: Some("`antt report`"),
            elsewhere: Some("`host check --goal`"),
            end: t.len() as u32,
            entry["type_lines"] = json!(lines);
            entry["value_lines"] = json!(lines);
            entry[mark] = json!(true);
            EntryKind::Cof => "cof",
            EntryKind::Def => "def",
            EntryKind::Dim => "dim",
            EntryKind::Prf => "prf",
            EntryKind::Term => "term",
            ESCAPE_OPEN => {
            expected,
            face
            false => (i, group_a, j, group_b),
            false => crate::names::shown(&c.spelling),
            false => cut(line, implicit_arguments(&f.implicit)),
            false => format!(", and more of the same term ({})", more.join(", ")),
            false => format!("through {} ", listed(&w.through)),
            false => format!("{word}: {laws}"),
            false => i + 1,
            false => k + 1,
            false => line + &note,
            false => out.push(line),
            false => pieces.extend(parts(left).into_iter().map(|part| (part.to_string(), 60))),
            false => Some(""),
            false => String::new(),
            false => String::new(),
            false => String::new(),
            false => text.len(),
            false if self.cut && end >= self.len() => None,
            first = (first..from).rev().find(cut_off).map_or(first, |at| at + 1);
            first,
            first,
            first_words(&advised),
            first_words(&after_advice),
            first_words(&after_what_is_known),
            first_words(&alike),
            first_words(&alone),
            first_words(&message(computed.clone(), &long), 0)[0],
            first_words(&Message::from(parts), around + 1)[..3],
            first_words(&with_a_clause),
            first_words(&with_a_silent_clause),
            first_words(&with_both),
            first_words(&with_the_printed, 0)[..2],
            for (i, end) in (super::item_ends(&|i| p.at(i), &p.groups).iter()).enumerate() {
            for (runs, begins) in [
            for _ in 0..unclosed {
            for _ in 0..unopened {
            for a in &texts {
            for c in whole.chars() {
            for i in 0..=p.len() {
            for i in 0..p.len() {
            for item in items {
            for line in lines_of_what_was_tried(tried) {
            for note in (g.by_shape.iter()).flat_map(|laid| what_cannot_be_written(laid, true)) {
            for note in what_cannot_be_written(laid, laid.whole) {
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!("  here ?{} is the hole{named} at {}\n", h.number, at(h.at))
            format!(" and {more} more (antt's JSON report has them all, under `header_warnings`)"),
            format!("(unreachable: it stands where `{phi}` would have to hold)")
            format!(", for `{lhs}` to be `{rhs}`{whose}")
            format!("expected `{term}`")
            format!("expected `{term}`")
            format!("expected type `{a}`, but this has type `{b}`"),
            format!("more than {GOAL_CAP}"),
            format!("the first {GOAL_CAP}"),
            format!("the universe of {}'s solution ≟ `{}`", c.lhs, c.rhs)
            format!("this `{t1}` lands at index `{t2}` but the expected type `{t3}` has it there");
            format!("To match that, write `{written}`; to bind a variable, give it another name")
            format!("{name} ≔ {value}\n  : {ty}{note}")
            format!("{tried} came to no verdict: {why}. {had} {WHY}{led_to}{shut}{no_line}")
            format!("{} (via {})", shown(&d.name), shown(cause))
            format!("{} and {}", quoted(first), quoted(&[last]))
            found,
            found.push((i - 1, from(i + 1)));
            found.unwrap_or(n)
            from = end + 1;
            from = i + at.len();
            from = i + joint.len();
            from_a < to_a
            glued,
            group.0 = open.last().map_or(0, |at| at + 1);
            groups,
            groups[i].1 = match token(i) {
            halves[0].len()
            halves[0].len() > 400 && halves[0].len() < 440,
            head.insert("added".into(), walk.list(added, left));
            HelpOutcome::Admitted => "admitted",
            HelpOutcome::HolesLeft => "holes-left",
            HelpOutcome::MayNot => "may-not-unfold",
            HelpOutcome::NotKnown(_) => "not-known",
            HelpOutcome::StillRefused => "still-refused",
            hint()
            hint()
            hint()
            holds_a_long_span |= span.is_some_and(|span| span.len() > *long);
            i = self.group_start(i) - 1;
            id: "?0".into(),
            id: "?1".into(),
            if !after_record
            if !d.is_ascii_digit() {
            if !laid.whole {
            if !p.owed.is_empty() {
            if !told.contains(&self) {
            if a.at(i) != b.at(j) {
            if a.at(i) != b.at(j) {
            if between && !self.opens(at) && !self.at(at).chars().any(spelled) {
            if c.cut {
            if c.is_ascii_uppercase() && !out.is_empty() {
            if c.is_whitespace() || alone {
            if crate::message::antt_syntax::holds_what_was_not_reached(term) {
            if cut {
            if fits && !left_out {
            if holds_a_long_span && taken + line.len() + next.len() > LINE && says_something {
            if i >= a.len() || j >= b.len() {
            if in_string {
            if is(after, ":") {
            if is(its_in, "in") {
            if k - i != l - j && k < a.len() && l < b.len() {
            if keep < text.len() {
            if left_out && line.len() <= BY_SHAPE.width {
            if let (2, Some((at, end))) = (read, item) {
            if let (Some(line), true, true) = (&h.line, h.refused_alike, no_more) {
            if let crate::elab::error::Related::Beneath { binders } = place {
            if let crate::elab::error::Related::RefusedAt {
            if let Some((begins, ends)) = self.bound[at].map(|bound| bound.scope)
            if let Some((i, label)) = at
            if let Some(closed) = an_open_level(a, b, i, j) {
            if let Some(k) = self.listed.iter().position(|listed| **listed == *term) {
            if let Some(lines) = &f.lines {
            if let Some(r) = &p.refusal {
            if let Some(u) = &p.unchecked {
            if let Some(words) = of_the_child {
            if marked_under && !laid.in_marks.is_empty() {
            if matches!(name, LineName::Behind { of, declared: d } if *of == at && d == declared) {
            if matches!(token, "," | ";" | "=" | ":" | "↦" | "|") {
            if p.refusal.as_ref().is_some_and(outside) {
            if rep.name.is_empty() {
            if says != written(said) {
            if self.at(at).ends_with('.') {
            if self.bound[at].is_none()
            if text.len() > UNIT_CAP {
            if used.contains(self.name(at)) && !found.contains(&self.name(at)) {
            in_marks: laid.in_marks,
            in_marks: laid.in_marks.clone(),
            in_string = c == '"';
            in_text(&over, &little),
            in_text(&over, &room),
            in_text(&over, &silent).ends_with("…[cut: the first 100 of 16385 bytes are shown]")
            in_text(&s.glued, room),
            in_text(&stopped, &room).ends_with(
            in_text(n, room)
            into.insert(name.into(), of(walk, datum, left));
            j
            j
            j["constraints"][2]["rhs"]
            json!(text)
            json!(text[..keep])
            json!({
            json!({
            json!({"argument": term, "call": call.as_ref().map(call_json)})
            json!({"file": file})
            k < n
            k = before;
            k => (format!("{k} declarations that depend"), "were"),
            K::ConType => None,
            K::Field => Some(K::Level),
            K::Implicit => Some(K::ResultDetermined),
            K::Level => Some(K::Pruned),
            K::Placeholder => Some(K::Implicit),
            K::Projected => Some(K::Refined),
            K::Pruned => Some(K::Projected),
            K::Refined => Some(K::ConType),
            K::ResultDetermined => Some(K::Field),
            kind,
            kind,
            label: false,
            label: false,
            last.push_str(label);
            last_before_the_cut,
            leaves.join("`, `")
            let (_, _, (from, end)) = self.bound[**k];
            let (alike, quoted) = match (&h.refusal, &h.apart_at) {
            let (close, mut at, mut all) = (closer(open + 1), open + 1, Vec::new());
            let (e, f) = (written(expected), written(found));
            let (first, last) = (one_line(&whole[..head]), one_line(&whole[tail..]));
            let (item, name, sorts, interface_hash, body_hash, own_mentions): (
            let (k, l) = (binder(a, i), binder(b, j));
            let (l0, c0) = lines.line_col(&m.src, from + bytes.start);
            let (l1, c1) = lines.line_col(&m.src, from + bytes.end);
            let (lhs, rhs) = (&c.lhs, &c.rhs);
            let (mut head, mut tail) = (40, whole.len() - 20);
            let (mut read, mut k) = (0, opener(open).map_or(0, |outer| outer + 1));
            let (mut unopened, mut unclosed) = (0, 0);
            let (part_a, part_b) = (a.part_end(i), b.part_end(j));
            let (Some(scope), Some(_)) = (a.binds(i), b.binds(j)) else {
            let (x, y) = (format!("{long} ({x}) z"), format!("{long} ({y}) z"));
            let (x, y) = (format!("{long} {x}"), format!("{long} {y}"));
            let (x, y) = (format!("{long} {x}"), format!("{long} {y}"));
            let (x, y) = (Part::AsPrinted(x.into()), Part::AsPrinted(y.into()));
            let above = lines.line_col(&m.src, from).0 - lines.line_col(&m.src, 0).0;
            let added = (message.added().iter()).map(|one| one as &dyn Datum);
            let after = (i..n).find(|k| !a_name(*k) || ends_a_run(*k)).unwrap_or(n);
            let after_record = open > 0 && t[open - 1] == "record";
            let again = told(
            let alone = "(){}⦃⦄,;".contains(c) || "[]".contains(c) && !in_a_name();
            let apart = (g.computed.as_ref()).filter(|form| together(form) > BY_SHAPE.width);
            let auxiliaries = (family.iter())
            let before = |i: usize| i.checked_sub(1).map(|i| (i, p.at(i)));
            let between = at > start && at + 1 < end;
            let binder = |p: &Printed<'s>, k: usize| match p.label(k) && p.at(k + 1) == "as" {
            let by = match modules.len() {
            let close = closer(i);
            let cut_off = |at: &usize| {
            let display_ends = out.len();
            let dots = if between.is_empty() { "," } else { ", …," };
            let dropped: usize = pieces[k..].iter().map(|(piece, ..)| piece.len()).sum();
            let end = sentence.len() - rest.len() + clause.len();
            let error = p.error.as_deref().map(abridged);
            let family: Vec<(DefId, &Def)> = (rep.auxiliary.iter())
            let field = |f: &FieldLine| {
            let filled = super::filled(&line);
            let finished = || {
            let first: String = silent.chars().take(12).collect();
            let fits = line.len() <= BY_SHAPE.width;
            let fits = |it: &str| it.len() <= super::LATER_LINE || it.contains(&text);
            let forms = match (&g.computed, apart) {
            let forms = match under {
            let found = (k..n).find(|j| {
            let from = s.start - bytes.start;
            let how = match &h.with_use_lines {
            let in_a_name = || start.is_some_and(|b| text[b..=i].contains(".["));
            let item = items(open)
            let its_in = item_end_by_a_search(t, i);
            let k = beside
            let label = label
            let lead = crate::names::written(&e.name).len() + " : ".len();
            let left_out = e.value_is_spare
            let left_out: Vec<(&str, (usize, usize))> = (binders..first)
            let line = format!("{name} ≔ {value} : {ty}{note}");
            let line = format!("{name} ≔ … : {ty}{note}");
            let lines = super::laid_out(&message, 0);
            let lines = super::laid_out(&message, around);
            let margin = if line.starts_with("    ") { 6 } else { 4 };
            let marked_under = not_whole && marks_in(&out[display_ends..]).item;
            let message = Message::from(crate::m![
            let mut all = h.asks_still.iter().chain(&h.leads_to);
            let mut all: Vec<char> = text.chars().filter(|c| !super::joins(*c)).collect();
            let mut at = before(p.group_start(*k) - 1);
            let mut beside = self.beside.borrow_mut();
            let mut block = format!(
            let mut cut = error.as_deref() != p.error.as_deref();
            let mut cut = left;
            let mut depends_on: Vec<String> = (own_mentions.iter())
            let mut depth = 0;
            let mut depth = 0;
            let mut face = match f.is_the_call {
            let mut j = json!({
            let mut j = json!({
            let mut keep = text.len().min(TEXT_CAP);
            let mut list = Vec::new();
            let mut message =
            let mut message = both();
            let mut message = crate::message::Message::from("no ".repeat(words) + "proof");
            let mut message = crate::message::Message::from(found);
            let mut next = match (span, chunks.get(n + 1)) {
            let mut o = json!({"fits": p.fits, "error": error});
            let mut out = laid.lines.join(&next);
            let mut out = match &g.normal_note {
            let named = h.name.as_ref().map_or(String::new(), |n| format!(" ?{n}"));
            let names: Vec<String> = (h.asks_still.iter().chain(&h.leads_to))
            let next = format!("\n{:columns$}", "");
            let next = format!("\n{:columns$}", "");
            let no_more = still.is_empty() && led_to.is_empty() && shut.is_empty();
            let others = match nameless_here.len() == h.added.len() {
            let ours = super::laid_out(&message, 0).join("\n");
            let outside = depth == 0;
            let outside = |it: &Refusal| it.span.start < g.span.start || g.span.end < it.span.end;
            let own = |n: &str| {
            let p = super::Printed::of(text, super::SHOWN_CAP);
            let p = super::Printed::of(text, super::SHOWN_CAP);
            let piece = make(format!("as printed, the two {filler}have `{span}` here: "));
            let piece = match abridged {
            let pointing = format!(
            let said = said.expect("a pair");
            let said = told(&format!("{x} (f a) c"), &format!("{y} (f b) c"));
            let said = told(x, y);
            let says = where_they_differ("types", ("expected", &e), ("found", &f));
            let says_it_all = |t: &Shown| {
            let says_something = next.chars().any(|c| c.is_alphanumeric() || c == '`');
            let shown = elide_middle(s);
            let shown = f.term.as_ref().map(shown_json);
            let Some(before) = k.checked_sub(1) else {
            let Some(term) = listed_as_a_term(part) else {
            let span = "s".repeat(n);
            let span = chunks.get(n + 1).filter(|_| n + 2 < chunks.len());
            let spelled = |c: char| c.is_alphanumeric() || matches!(c, '_' | '◌' | '?' | '…' | '"');
            let stated_too = not_whole && is_whole_within(&t.glued, room.whole);
            let still = match h.asks_still.len() {
            let taken = if lines.is_empty() { around } else { 0 };
            let term = if term.supposes_a_line() {
            let term = term.as_ref().map(|it| it.print().into_text());
            let text = entry_text_in(e, room);
            let text = format!("{first}…[{} bytes]…{last}", tail - head);
            let text = String::new();
            let texts = texts_of(pieces, 3);
            let theirs = super::laid_out_placing(&message, 0, &written).join("\n");
            let then = match apart.is_some() || under.is_some() {
            let through = match all.any(|a| a.written_as.is_none()) {
            let together =
            let token = self.at(at);
            let tokens: Vec<&str> = (0..p.len()).map(|i| p.at(i)).collect();
            let tried = shared.iter().flat_map(|j| &obligations[*j].constraints);
            let ty = (whole_in_lines(&e.ty, &e.ty_lines, room))
            let ty = in_text(&ty.glued, room);
            let under = (t.normal.as_deref()).filter(|normal| {
            let under = under.or(unfolded_too);
            let value = match e.in_scope {
            let value = match left_out {
            let whose = match c.under_other_binders {
            let x = format!("(longer : ℕ) → {long} longer × {x} {cut}");
            let y = format!("(y : ℕ) → {long} y × {y} {cut}");
            lhs,
            library,
            library,
            line += match line.trim().is_empty() {
            line.names
            line: String::new(),
            lines,
            lines,
            lines.join(&format!("{next}  "))
            lines.join(&format!("{next}  "))
            lines.last().unwrap().contains("…[+") && lines.last().unwrap().ends_with(" bytes]"),
            lines.push(format!("{margin}{piece}{label}"));
            lines.push(line.trim_end().to_string());
            lines: laid.lines,
            lines: vec![form.clone()],
            lines[3],
            list.into()
            listed(by)
            long.glued.ends_with("…[+10 bytes]"),
            long["expected"]["glued"].as_str().unwrap(),
            long["message"].as_str().unwrap(),
            longest = (longest.iter())
            longest = (longest.iter())
            m.len() <= SHOWN_CAP + 20 && e.len() <= SPAN_CAP + 40,
            m.len(),
            made_from,
            match &g.normal_note {
            match &w.met {
            match (&g.computed, &t.normal) {
            match (i < n).then(|| token(i)) {
            match *token {
            match a.parts(part_a, end_a) == b.parts(part_b, end_b) {
            match all.iter_mut().find(|known| known.path == line.path) {
            match g.computed.is_none() && g.goal.as_ref().is_some_and(says_it_all) {
            match leads {
            match t[k] {
            match texts.iter_mut().find(|t| t.0 == w.text) {
            may_do(
            message.a_trial_bore_the_hint_out(unfolded);
            message.add_a_line(format!("\n{line}"));
            message.advise("mend it");
            message.advise("mend it");
            message.advise(crate::m!["look at ", place(3)]);
            message: words.into().into(),
            Message::from(crate::m![
            Message::from(crate::m![
            modules.sort_unstable();
            n => format!(", and {n} more (antt's JSON report has them all, under `waiting`)"),
            n => format!("{} …[+{n} bytes]", head.trim_end()),
            n: 2,
            name,
            name,
            name,
            name: name.into(),
            named
            names,
            None
            None => "was not admitted",
            None => (said.clone(), None),
            None => break,
            None => break,
            None => format!("{name} : {}{note}", in_text(&ty.glued, room)),
            None => format!("{package}{}", crate::names::shown(whole)),
            None => lines.push((blank, Vec::new())),
            None => matter.fields(&mut |name, datum| {
            None => out += &rest[at..end],
            None => out.push(Cascade {
            None => return message,
            None => {
            None | Some(' ' | '\n' | '\t' | '(' | '{' | ',' | '`' | '⟨' | '[' | '"')
            normal: None,
            not_accepted_text(&axiom.whole_name(), &by)
            not_accepted_text(&whole, &by),
            not_reached,
            note: None,
            note: None,
            note: Some("a note".into()),
            NoteKind::CasesNotChecked => "cases-not-checked",
            NoteKind::ElimOnATerm => "elim-on-a-term",
            NoteKind::ImplicitBinders => "implicit-binders",
            NoteKind::Internal
            NoteKind::Internal => "internal",
            NoteKind::LargeSolution => "large-solution",
            NoteKind::NeverHolds => "never-holds",
            NoteKind::NotChecked => "not-checked",
            NoteKind::NoTypesRecorded => "no-types-recorded",
            NoteKind::PatternRead => "pattern-read",
            NoteKind::ProbeNotJudged => "probe-not-judged",
            NoteKind::SignatureNotAdmitted => "signature-not-admitted",
            NoteKind::SolvedLate => "solved-late",
            NoteKind::Tactic => "tactic",
            NoteKind::TacticChoseData => "tactic-chose-data",
            NoteKind::TacticIdleEntry => "tactic-idle-entry",
            NoteKind::TacticReadByOthers => "tactic-read-by-others",
            NoteKind::UnfoldingHelp => "unfolding-help",
            NoteKind::UnfoldsNothing => "unfolds-nothing",
            NoteKind::VariableLikeAConstructor => "variable-like-a-constructor",
            NoteKind::WaitedFor => "waited-for",
            NoteKind::WaitingTerm => "waiting-term",
            NoteKind::WhichRunIsTold => "which-run-is-told",
            NoteKind::WithItsBlock
            NoteKind::WithItsBlock => "with-its-block",
            o
            o,
            o["abridged"] = json!(true);
            o["behind_package"] = json!(behind_package);
            o["behind_package"] = json!(behind_package);
            o["bottom"] = json!({"module": bottom.module(), "kind": bottom.error().kind.name()});
            o["by"] = json!(match by {
            o["came"] = json!(match came {
            o["child"] = json!(child);
            o["child"] = json!(child);
            o["child"] = json!(child);
            o["children_given"] = json!(children_given);
            o["children_given"] = json!(children_given);
            o["entries"] = json!(entries);
            o["first"] = json!(first);
            o["first"] = json!(first);
            o["library"] = json!(library);
            o["library"] = json!(library);
            o["limit"] = json!(limit.name());
            o["of_the_parent"] = json!(of_the_parent);
            o["on"] = json!(on);
            o["parent"] = json!(parent);
            o["parent"] = json!(parent);
            o["parent"] = json!(parent);
            o["table"] = json!(match table {
            o["words"] = json!(words);
            o["words"] = json!(words);
            o["words"] = json!(words);
            o[key] = json!({"glued": shown});
            of_the_child,
            of_the_header,
            of_the_numbers = true;
            of_the_parent,
            one.0,
            one.0, other.0
            one.shown()
            origin: Origin {
            origin: Origin {
            OriginKind::ConType => "constructor-type",
            OriginKind::ConType,
            OriginKind::Field => "field",
            OriginKind::Field,
            OriginKind::Implicit => "implicit",
            OriginKind::Implicit,
            OriginKind::Level => "level",
            OriginKind::Level,
            OriginKind::Placeholder => "placeholder",
            OriginKind::Placeholder,
            OriginKind::Projected => "projected",
            OriginKind::Projected,
            OriginKind::Pruned => "pruned",
            OriginKind::Pruned,
            OriginKind::Refined => "refined",
            OriginKind::Refined,
            OriginKind::ResultDetermined => "result-determined",
            OriginKind::ResultDetermined,
            other => format!("{other:?}"),
            other.0
            out
            out
            out += &format!("\n{:further$}", "");
            out.push('\n');
            out.push('\n');
            out.push(c.to_ascii_lowercase());
            out.push_str("  the term in the hole does not fit: ");
            out.push_str("  the term in the hole is not refused; ");
            out.push_str(&abridged(e).replace('\n', "\n  "));
            out.push_str(&abridged(u));
            out.truncate(out.trim_end_matches(' ').len());
            out[*from] = block;
            out_of_scope,
            out_of_scope: laid.out_of_scope.clone(),
            own_scope: Default::default(),
            pair.starts_with("f x  (unfolded: xxx") && pair.ends_with("has all of it])"),
            parent,
            parent,
            parent,
            part => rest.push_str(&text(std::slice::from_ref(part))),
            part.split(' ').next().map(str::to_string),
            Part::AsPrinted("as printed, the two types are identical: ".to_string()),
            Part::AsPrinted(format!(
            Part::AsPrinted(format!(
            Part::AsPrinted(format!("{CLAUSE}: ")),
            Part::AsPrinted(format!("{CLAUSE}: ")),
            Part::AsPrinted(format!("{CLAUSE}; ")),
            Part::AsPrinted(format!("{CLAUSE}; {SILENT}: ")),
            Part::AsPrinted(format!("{SILENT}: ")),
            Part::MayDo(_) => {
            Part::MayDo(Box::new(crate::message::MayDo {
            Part::Term(_) | Part::Clipped(..) => text.replace('`', BACKTICK_IN_A_TERM),
            Part::ToDo(" — do this".to_string())
            Part::ToDo(" — do this".to_string()),
            Part::ToDo("`f` does not unfold here: name it".to_string())
            Part::ToDo(_) => to_do.push(bare(&text(std::slice::from_ref(part))).to_string()),
            pieces.push(&text[from..i]);
            pieces.push((sentence[from..end].to_string(), 20));
            pieces.push((sentence[said.len()..].to_string(), 60));
            pieces.truncate(k + 1);
            pieces[0].0 += &format!(" — {}", bare(said));
            pieces[k].0 += &format!("…[+{} bytes]", dropped - cut);
            pieces[k].0.truncate(cut);
            place: None,
            place: Some(WaitedFor {
            Place::new(
            plain.join(", ")
            plain[0],
            prose.next();
            quoted(&nx),
            quoted(&ny),
            quoted_refusal(sentence).map_or(sentence, |at| &sentence[at..]),
            r.name == self.root
            remarks.concat(),
            renamed.bind(a.name(i), b.name(j), scope);
            Resource::Memory => None,
            Resource::TermArena(_) | Resource::Ids => None,
            rest.starts_with(" first ")
            return (i, j);
            return false;
            return false;
            return json!("…");
            return None;
            return None;
            return None;
            return Some((
            return Some(bound);
            return Some(wide);
            return String::new();
            return Vec::new();
            return Waiting { site, text };
            return Waiting { site, text };
            return;
            return;
            return;
            rhs,
            s.replace(
            s.starts_with("hcom: two tubes disagree on their overlap: `f a` versus `x x"),
            said,
            said.contains("the other has `c d ") && said.contains(" bytes]…"),
            said.contains(&format!("one has `{short}` (expected)")),
            said.contains(&format!("the other has `{short}` (found)")),
            said.starts_with(
            said.starts_with(
            said: said.clone(),
            said: waiting_note_text(2, "`f x`", "which waits: fill the hole "),
            scope: (at, item_end_by_a_search(t, at.min(n))),
            scope: (at, items[at.min(n)]),
            self = Note::new(self.at, self.kind, first.unwrap_or_default());
            self.cut |= cut;
            self.keep_a_value_with_a_form();
            self.members.join(", ")
            self.normal = Some(normal);
            self.of_the_first.get_mut(x).map(Vec::pop);
            self.of_the_second.get_mut(y).map(Vec::pop);
            self.room.set(self.room.get().saturating_sub(bytes));
            self.spend(keep);
            self.spend(text.len());
            sentence.clone()
            sentence.clone()
            sentence.clone()
            sentence.clone(),
            sentence.clone(),
            sentence.clone(),
            serde_json::json!({
            serde_json::json!({
            serde_json::json!({"name": "f.@0", "what": "the implicit argument {A} of `f`", "type": "Type 0", "body": "ℕ"})
            shared.iter().for_each(|j| out[*j].clear());
            short,
            short,
            shown(&d.name).into_owned()
            shown(name)
            shown.insert(n);
            shown.join(", ")
            sides,
            Signature::Admitted => "admitted",
            Signature::HasHoles => "has-holes",
            Signature::Rejected => "rejected",
            site,
            Some(
            Some("Bool"),
            Some("use a typed `let`"),
            Some("ℕ"),
            Some((_, after)) => rest = after,
            Some((_, more)) => more.push(&blank.id),
            Some((earlier, _)) => {
            Some(_) => "was rejected",
            Some(_) => out += &rest[at..end].replace('`', BACKTICK_IN_A_TERM),
            Some(by) => {
            Some(c) => c.members.push(member),
            Some(close) => {
            Some(close) => {
            Some(KernelView {
            Some(lines) => format!("{name} : {}{note}", lines.join("\n")),
            Some(open) if is(open, "(") && is(open + 2, "→") && is(open + 4, ")") => {
            Some(open) if is(open, "{") && is(open + 2, "=") && is(open + 4, "}") => {
            Some(self.listed.len() + k)
            Some(short) => {
            Some(Status::HasHoles) => "has holes",
            Some(Status::Unsolved) => "has undetermined implicits",
            Some(WaitedFor {
            Some(WaitedFor { then, .. }) => (
            span: at,
            span: at,
            spans,
            spans.push((b, text.len()));
            start: 0,
            starts,
            stated: None,
            std::iter::successors(Some(DeclKind::Definition), |k| after(*k)).collect();
            stuck,
            Stuck::UnderFace(face) => format!("UnderFace{{{face}}}"),
            summary(
            summary("as printed, the two types"),
            super::laid_out(&message, 0),
            super::laid_out(&message, 0)[0],
            super::laid_out(&message, 40),
            super::laid_out(&Message::from(crate::m![piece, "the sentence"]), 0).len()
            super::laid_out(&short, super::LINE - one_line.len() + 1),
            super::laid_out(&short, super::LINE - one_line.len()),
            super::laid_out(&wide, 0),
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out(
            super::note_laid_out("One.\nTwo.", 0, label),
            super::note_laid_out(&format!("{words}; — {words}"), 100, label),
            super::note_laid_out(&stops, 0, ""),
            super::note_laid_out(&words, 0, "")[0],
            super::note_laid_out(short, room + 1, label),
            super::note_laid_out(short, room, label),
            super::the_pair_as_text("types", ("expected", &x), ("found", &y), 2)
            symbol.map(str::to_string),
            t[i],
            terms.push(term_entry(term, within, each, &mut room));
            text,
            text.lines().map(str::to_string).collect::<Vec<_>>()
            texts.extend(longest.clone());
            texts.extend(longest.clone());
            texts.iter().map(|t| format!("{head}{t}")).collect()
            texts.iter().map(|t| format!("{t} {tail}")).collect()
            texts_of(
            texts_of(&["let", "in", "x", ":", "=", "(", ")", "|", "λ", "y."], 5),
            texts_of(&["↦", "y.", "x", "(", ")", "[", "]", "|"], 4),
            to = j + 1;
            told("x", "y").as_deref(),
            told(&format!("a {}", antt_text::print::CUT_MARKER), "y"),
            tried.contains("`?1` ≟ `elim Option (λ x. x)")
            tried.push(line);
            true => (closer(k + 1) + 1).min(n),
            true => (i, part_a, j, part_b),
            true => crate::names::written_behind_package(&c.spelling).into(),
            true => elide_middle_at(
            true => format!(
            true => format!(" first {most} bytes of the"),
            true => format!("{}.", crate::token::Rw::Package.spelling()),
            true => pieces.push((left.to_string(), 60)),
            true => r.term(f),
            true => Some(self.at(end)),
            true => String::new(),
            true => String::new(),
            true => text.len() - antt_text::print::CUT_MARKER.len(),
            true => {
            true => {
            true => {
            ty: Shown::text("A"),
            ty: Shown::text("ℕ"),
            ty: ty.to_string().into(),
            under: None,
            under_other_binders: false,
            uses: Vec::new(),
            Value::Array(terms) => terms,
            vec!["a"; 700].join(" "),
            vec!["b"; 700].join(" "),
            vec!["c"; 700].join(" "),
            waits(false).notes(),
            waits_for,
            what: what.to_string().into(),
            where_they_differ("types", ("expected", "A × B"), ("found", "A")),
            where_they_differ("types", ("expected", &long("a")), ("found", &long("b"))),
            where_they_differ("types", ("expected", &one), ("found", &pair)),
            where_they_differ("types", ("expected", &pair), ("found", &one)),
            where_they_differ("types", ("expected", &x), ("found", &y))
            where_they_differ("types", ("expected", &x), ("found", &y))
            where_they_differ("types", ("expected", &x), ("found", &y))
            where_they_differ("types", ("expected", &x), ("found", &y))
            while !piece.is_char_boundary(cut) {
            while !text.is_char_boundary(keep) {
            while !whole.is_char_boundary(head) {
            while !whole.is_char_boundary(tail) {
            while at < close {
            while k < open {
            while let Some((_, begins, name, outer)) = edges.next_if(|edge| edge.0 <= at) {
            whole: 100,
            whole: GOAL_CAP,
            whole: laid.whole,
            whole: true,
            whole: WHOLE_IN_TEXT,
            word => {
            word.split_at(dot)
            words("` (expected) and the other has `"),
            words(format!("{FIRST} where{beneath} one has `")),
            words(match names {
            {
            {
            {
            {
            {
            {
            {
            {
            | Node::CofAnd(..)
            | Node::CofBot
            | Node::CofEq(..)
            | Node::CofOr(..)
            | Node::CofSym(..)
            | NoteKind::CasesNotChecked => None,
            | NoteKind::ElimOnATerm
            | NoteKind::ImplicitBinders
            | NoteKind::LargeSolution
            | NoteKind::NeverHolds
            | NoteKind::NotChecked
            | NoteKind::NoTypesRecorded
            | NoteKind::PatternRead
            | NoteKind::ProbeNotJudged
            | NoteKind::SignatureNotAdmitted
            | NoteKind::SolvedLate
            | NoteKind::Tactic
            | NoteKind::TacticChoseData => Some(self.key()),
            | NoteKind::TacticIdleEntry
            | NoteKind::TacticReadByOthers
            | NoteKind::UnfoldingHelp
            | NoteKind::UnfoldsNothing
            | NoteKind::VariableLikeAConstructor
            | NoteKind::WaitedFor
            | NoteKind::WaitingTerm
            | NoteKind::WhichRunIsTold
            |a: &Asked| a.declared_as.is_some() && may_be_a_native_operation(&a.definition);
            || !(short_of(&a, k) && short_of(&b, l))
            || (a.unsolved(k) || b.unsolved(l))
            || (none_as_printed
            || match every_part {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = place
            } else if a_name(after) {
            } else if let Some((_, end)) = items(open).into_iter().find(|item| item.0 == i)
            } else if start.is_none() {
            } else {
            })
            })
            })
            })
            })
            })
            })
            })
            })
            })
            })
            })
            })
            })
            }) => (
            }))
            })).collect::<Vec<_>>(),
            }),
            }),
            }),
            });
            });
            });
            });
            });
            });
            });
            });
            },
            },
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
            }],
        !a.decided_by.is_empty() && edits(a) == edits(b) && a.note == b.note
        !cut && agree(&a, &b, &mut rest, to_a, to_b) == ends && !rest.levels
        !o.constraints.is_empty() || (o.decided_by.iter()).any(|e| e.slot_type.glued.contains('?'))
        !quoted && depth == 0 && matches!(c, ':' | ';') && message[i + 1..].starts_with(' ')
        "  (as a function of the variables in scope there)"
        ""
        ""
        "" => String::new(),
        "(" | "{" | "[" => (groups[i + 1].1 + 1).min(n),
        ","
        "`{leaf}` is brought in here and nothing in this file uses it: take it off the `use` line"
        "added": list(&h.added),
        "as_declared": h.as_declared,
        "asks_still": list(&h.asks_still),
        "binder": origin.binder.as_ref().map(crate::names::shown),
        "boundary": g.boundary.iter().map(|f| {
        "By itself this breaks nothing. It means that, if the operation's definition ever gets stuck, equality fails to be transitive in users' files and not only in the extension's module ({page}, duty 8)."
        "bytes": match figures.resource {
        "cofibration": g.cofibration,
        "computed": g.computed,
        "computed": part.computed.as_ref().map(crate::message::antt_syntax::part),
        "constraints": o.constraints.iter().map(|c| {
        "context": g.context.iter().map(entry).collect::<Vec<_>>(),
        "decided_by": o.decided_by.iter().map(|e| json!({
        "describe": origin.describe,
        "doing": row.doing,
        "from": origin.from,
        "goal": g.goal.as_ref().map(shown_json),
        "head": origin.head.as_ref().map(crate::names::shown),
        "id": g.id,
        "id": o.id,
        "kind": "part-of-the-goal",
        "kind": origin.kind.name(),
        "largest": row.term.map(|(nodes, written_out)| json!({
        "leads_to": list(&h.leads_to),
        "limit": met.limit().name(),
        "line": crate::names::use_line(import),
        "line": h.line,
        "module": import.module,
        "name": g.name,
        "names": import.names,
        "native extension `{}`, operation {}",
        "no_use_line": h.no_use_line,
        "normal_note": g.normal_note,
        "note": o.note,
        "of": part.of,
        "of_an_abbreviation": h.of_an_abbreviation,
        "origin": origin_json(&o.origin, span),
        "origin": row.whose.as_ref().map(|origin| origin_json(origin, span)),
        "outcome": h.outcome.name(),
        "place": part.place,
        "probe": g.probe.as_ref().map(|p| {
        "refusal": h.refusal,
        "runs": h.runs,
        "shut": list(&h.shut),
        "site": span(origin.site),
        "span": row.whose.as_ref().map(|origin| span(origin.site)),
        "span": span(g.span),
        "span": span(o.span),
        "span": span(part.at),
        "stated": &*part.stated.print(),
        "steps": figures.steps,
        "steps": h.steps,
        "steps": row.steps,
        "stood_at": match figures.resource {
        "there is a hash of every item that the kernel holds",
        "this check does not accept the axiom `{}`{by}. To accept it, add {} to the list \"{}\" at the top of {}, or pass `--allow-axioms {whole}` to `antt check`",
        "type": shown_json(&o.ty),
        "unreachable": g.unreachable,
        "waited-for"
        "waiting-term"
        "why": match &h.outcome { HelpOutcome::NotKnown(why) => Some(why), _ => None },
        "with_use_lines": h.with_use_lines.as_ref().map(|w| json!({"uses": w.uses, "line": w.line})),
        "{AT_A_DEAR_TYPE_NOTE}`{shown}` matches everything here, and antt cannot tell whether that type has a constructor of this name. To match a constructor, write it behind its type, `{behind}`; for a variable that is not used, write `_`. Else give it a type that shows its head (the computed type, or a record around it), or bind it by a λ; where clauses or cases match, another name does not help"
        "{lead} two {what} {how} where one has `{half_a}` ({}){place} and the other has `{half_b}` ({}){beneath}: ",
        "{LIKE_A_CONSTRUCTOR_NOTE}`{name}` has a capital, as the constructors of `{ty}` have, but is none of them, and matches every `{ty}` here. To match a constructor, write its name; for a variable that is not used, write `_`"
        "{LIKE_A_CONSTRUCTOR_NOTE}`{name}` is near `{near}`, but matches every `{ty}` here. {to_match}; for a variable that is not used, write `_`"
        "{LIKE_A_CONSTRUCTOR_NOTE}`{name}` is one name, and matches everything here. A list needs spaces inside its brackets, `[ a, b ]`, and is a pattern only in a clause or a case; for a variable, write `«{name}»`"
        "{LIKE_A_CONSTRUCTOR_NOTE}`{shown}` matches every `{ty}` here, not only the constructor. To match that, bind another name here and take it apart with `elim`, or write clauses, with the pattern `{behind}`; to bind a variable, give it another name. (The pattern of a λ or a `let` matches no constructor.)"
        "{LIKE_A_CONSTRUCTOR_NOTE}`{shown}` matches every `{ty}` here, not only the constructor. To match that, write it behind its type, `{behind}`; to bind a variable, give it another name"
        "{LIKE_A_CONSTRUCTOR_NOTE}`{shown}` matches every `{ty}` here, not only the constructor. {to_match}"
        "{LIKE_A_DEFINITION_NOTE}`{name}` matches everything here. {why}; for a variable, write another name, or `_`"
        "{NOT_COMPUTED} types compute to is not shown, because"
        "{} names that this file's `use` lines bring in are used by nothing in it: {}{more}: take them off those lines (`antt check {file}` says where)",
        "{} {are} not in scope at the blank, so that type does not paste back as it stands: first give {them} a name of {their} own where the text passes {them} over, as `_` or an implicit argument, or rename what hides {them}",
        "{} …[+{} bytes]",
        "{}…[cut: the first {first} of {bytes} bytes are shown{rest}]",
        "⦃" => "{",
        "⦄" => "}",
        && !passed
        && !text.contains(antt_text::show::NOT_REACHED)
        && !text.ends_with(antt_text::print::CUT_MARKER)
        && (clauses.iter().all(|(clause, _)| shows_nothing(clause))
        && is_quoted_whole(shown)
        && marks.matches('"').count() == 2
        && note.contains(" part of what others read")
        && one.1.len().min(other.1.len()) >= DIFFERENCE_WORTH_SAYING
        && text.group_start(at) == 0
        &checked.decls,
        &checked.globals,
        &checked.table,
        &text[..cut]
        (
        (
        (
        (
        (!self.cut || after < self.last_before_the_cut).then(|| labels.unwrap_or(""))
        (!words.is_empty() && sentences(words).len() == 1).then(|| words.to_string())
        ("advice", message.advice()),
        ("finding", Some(message.found())),
        ((first == 0 && first < from) || (first..from).any(a_word))
        ([.., _], n) if n > 3 => format!("{} and {} more", quoted.join(", "), n - 3),
        ([], []) => String::new(),
        ([], _) => format!(", the other {}", beneath(other)),
        ([first @ .., last], _) if !first.is_empty() => format!("{} and {last}", first.join(", ")),
        (_, 0) => "this refusal",
        (_, 1) => "this refusal",
        (_, []) => format!(", the one {}", beneath(one)),
        (_, s) => stuck_words(s),
        (a.part_end(*p) > to_a || b.part_end(*q) > to_b)
        (a_word && in_a_run && !is(i + 1, "="))
        (barred.into_iter()).partition(|a| a.definition.starts_with(ARITH));
        (barred.into_iter()).partition(|a| may_be_a_native_operation(&a.definition));
        (clause.strip_prefix(lead)).is_some_and(|rest| {
        (ConstraintKind::Universe, Stuck::TypeNotKnown) => {
        (false, false) => NativeLaws::OfItsModule,
        (false, false, _) => {
        (false, true) => NativeLaws::OfTheNumbers,
        (false, true) if !a.cut => Some((one.0, other.0, &b, j)),
        (false, true, None) => "No line is given, because a name on the declaration's own `unfolding` line could not be read off the text. The added names are given as this file can write them there.".to_string(),
        (false, true, Some(_)) => {
        (first.spelled(), second.as_ref().map(Note::spelled))
        (forms.flat_map(Shown::forms).chain(&self.cofibration))
        (g.left_blank, A_FORM_LEFT_BLANK),
        (HelpOutcome::StillRefused, _) => "that run's refusal",
        (i, j) = (i + 1, j + 1);
        (i, j, renamed) = later;
        (kept.iface_hash(id).expect(held).to_hex(), body)
        (laid.in_marks.iter().cloned()).partition(|mark| mark.starts_with(OUT_OF_REACH));
        (lines.flat_map(|line| {
        (marks.field, A_FIELD_BY_ITS_LABEL),
        (marks.folded || beside.folded, ARGUMENTS_IN_A_MARK),
        (marks.form || beside.form || below.form, A_FORMS_CONSTANT),
        (marks.hidden, A_HIDDEN_NAME),
        (message.find(&format!("{lead} first "))).is_some_and(|at| {
        (None, 1..) => format!(" {as_written}"),
        (None, _) => format!("{name} : ({})", e.note.as_deref().unwrap_or("")),
        (None, _) => {
        (None, _, None) => String::new(),
        (None, _, Some(phi)) => {
        (None, None) => crate::message::Parts::default(),
        (None, Some(names)) => {
        (Note::new(*at, NoteKind::WaitingTerm, first), second)
        (on_a_number(note).map(|(_, kind)| kind)).or(more.then_some("waiting-term"))
        (one.0, &nx),
        (other.0, &ny),
        (p, a.part_end(p), q, b.part_end(q))
        (p.around(k).into_iter().skip(1)).find(|k| begins(k) && !of_a_record(k))
        (self.at, self.words())
        (self.computed, self.by_shape, self.stated_lines) = Default::default();
        (self.context, self.opened, self.opened_left_out) = Default::default();
        (self.counted, self.left_blank) = (true, false);
        (self.goal, self.boundary, self.normal_note) = Default::default();
        (self.made_from[at].named, self.made_from[at].under) =
        (self.operators(i).into_iter())
        (self.prints()).for_each(|text| metavariables_shown(text, &mut shown));
        (self.records, self.unfolding, self.cofibration) = Default::default();
        (self.unfolded_lines, self.projections, self.stated_from) = Default::default();
        (self.value.as_ref()).is_some_and(|it| marks_in(&it.glued).form)
        (Some((expected, found)), names) => crate::m![
        (Some(t), None, _) => {
        (Some(t), Some(laid), _) => {
        (Some(ty), None) => match whole_in_lines(&e.ty, &e.ty_lines, room) {
        (Some(ty), Some(v)) => {
        (Some(written), false) => {
        (Some(written), true) => format!(
        (start, end)
        (true, ..) => AS_DECLARED.to_string(),
        (true, _) => NativeLaws::UnaryClauses,
        (true, false) if !b.cut => Some((other.0, one.0, &a, i)),
        (types.flat_map(Shown::forms).chain(tried).chain(&self.note)).map(String::as_str)
        )
        )
        )
        )
        )
        )),
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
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
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        + if passed {
        ..c.clone()
        ..e.clone()
        ..line.clone()
        ..room
        .and_then(clause_in_front)
        .and_then(|t| unfolded_whole(t, room));
        .any(|(clause, _)| clause.starts_with(AS_PRINTED));
        .any(|half| half.trim_start_matches('(').starts_with("elim "))
        .any(|lead| message.starts_with(lead))
        .any(|line| line.contains("…[") || line.contains("…`"));
        .any(|word| format!(".{word}.").contains(&format!(".{name}.")))
        .any(|word| word == name || head_and_labels(&word).0 == name)
        .as_ref()
        .as_ref()
        .chain((g.records.iter()).flat_map(|r| (0..r.fields.len()).map(move |k| field(r, k))))
        .chain(message.advice().into_iter().flatten())
        .chain(message.advice().into_iter().flatten())
        .chain(more(g.opened_left_out, "that `open` brought"))
        .chain(more(g.records.iter().map(|r| r.left_out).sum(), "fields"))
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<std::collections::BTreeSet<_>>()
        .count())
        .filter(|(_, d)| d.status == Status::Skipped)
        .filter(|(from_a, to_a, from_b, to_b)| {
        .filter(|(piece, _, label)| !piece.is_empty() || !label.is_empty())
        .filter(|_| clauses[0].0.len() > LINE)
        .filter(|_| not_whole)
        .filter(|a| a.written_as.is_none())
        .filter(|k| *k >= SUMMARY_CAP / 3)
        .filter(|laid| !laid.whole || !fits(laid))
        .filter(|sentence| begins_with_a_clause(sentence))
        .filter(|word| !word.is_empty())
        .filter_map(listed_as_a_term)
        .filter_map(|(is, note)| Some((is, note.split(" — ").next()?.split(": ").next()?)))
        .filter_map(|(is, side)| Some((is, side.normal_note.as_deref()?)))
        .filter_map(|part| match part {
        .filter_map(|sep| window.rfind(sep).map(|k| k + sep.trim_end().len()))
        .find(|kind| kind.name() == name)
        .find_map(|part| match part {
        .flat_map(|e| {
        .flat_map(|word| word.split('`').chain([word, word.trim_matches('`')]));
        .flatten()
        .flatten()
        .flatten()
        .flatten())
        .into_iter()
        .into_iter()
        .is_some_and(|(clause, _)| says_where_alone_they_differ(clause) && fits(clause));
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .lock()
        .map(|(axiom, mut modules)| {
        .map(|(i, d)| (d.name.as_str(), i))
        .map(|(is, why)| format!("{is}: {why}"))
        .map(|(k, (piece, long))| {
        .map(|(laid, form)| ByShape {
        .map(|b| json!({"root": b.root, "plugin": b.plugin, "modules": b.modules}))
        .map(|h| {
        .map(|import| import_json(import))
        .map(|leaf| format!("`{leaf}`"))
        .map(|line| line.replace(BACKTICK_IN_A_TERM, "`")))
        .map(|m| kernel_views_of(&checked.globals, &checked.table, m.file, &m.decls))
        .map(|name| format!("`{name}`"))
        .map(|rep| {
        .map(|w| {
        .map(|x| format!("`{}`", crate::names::shown(&x.name)))
        .map_or(String::new(), |n| format!("  ({n})"));
        .map_or(String::new(), |u| format!(" under `{u}`"));
        .max()
        .note
        .or_else(|| window.rfind(' '))
        .position(alone)
        .rev()
        .take(3)
        .take(3)
        .take_while(|(x, y)| x == y)
        .under
        .unwrap_or(by_brackets);
        .unwrap_or(cut);
        .write_all(format!("{line}\n").as_bytes());
        .zip(b.iter().rev())
        .zip(whole_line)
        // (`?1z` is a hole's name, and no number. Again by a list, here of what goes on with a name: a letter, a digit, `_`, `-`, a prime. Not "any character of a name": `⟩`, `]`, a
        // (`record {`, `record r.f {` or `record (r.f).g {`)
        // (a clause that says all that differs, whole on its line, leads; one that says where the two first differ does not)
        // (a clause with no end is no clause)
        // (a closed level beside an open one is held to its own: the first of these two lists differs)
        // (a goal's record holds more than a message quotes)
        // (a host chooses: all that the record holds, or little, and its own words for where the whole is)
        // (a level after the difference too)
        // (a named block of the file itself)
        // (a place that is not of this source shows nothing)
        // (a printer's marker wins over the length, as in `cap`: such a text is left as it is)
        // (a quoted text or an escaped atom that a display has cut short runs to its line's end)
        // (a record whose fields follow needs no piece of its type)
        // (a short text is seen to end)
        // (a skipped declaration of this file has the name, and a skipped one is no root, so the root is another module's)
        // (a space follows a system's bracket: `[ i = 0 ↦ a ]`)
        // (a string is one token: a `;` or a `)` in it ends nothing)
        // (a term's `?N` is not passed over, nor a named argument that holds one)
        // (a text that ends in the mark for what a read-back did not reach is read up to the mark)
        // (absent where the type stands on one line)
        // (after advice that is known to bear it goes along with that)
        // (all that stands before the difference is a place by itself, whatever it holds)
        // (among the declarations that were not admitted: an admitted one of this file may share the name of another module's, and of a module that was taken from its checked file
        // (an opened name stands on one line, though `entry_text` may set its type under its value)
        // (antt cannot tell whether the laws would make the two sides equal. So what is certain comes first: they may just be different.)
        // (backward: a bracket that opens is closed by the end of the group that begins after it, and its own group ends as the one after that bracket does)
        // (both as a text writes them, as `describe` beside them does)
        // (cut at a character's boundary)
        // (each different text once, with how many places have it)
        // (each form by itself: a short type stays whole before a long unfolded form)
        // (each quoted term kept short, so both sides of "versus" show)
        // (each row that fails, with what is said and what was to be said)
        // (each turn leaves more binders out, whose names may stand further on)
        // (each with the position of the form's first token)
        // (either text of a pair; a normal form that reads as `glued` is dropped)
        // (first, while there is room: an entry can take back what a field holds, so it must not be what a long field crowds out)
        // (for each name: how many binders before those tokens have it in scope, and how many binders inside those tokens do, which hide the others)
        // (forward: the brackets that are open at each position)
        // (halves that are the two texts whole say nothing, and would take a true pointer away)
        // (in time by its length)
        // (It is another module's header that gives the name to both. First the way that holds wherever a `use` path can begin as the path does: a line that ends at the shared name, with no
        // (it is said once)
        // (names alone would read like an application)
        // (no line for a module from which the `unfolding` line takes nothing)
        // (No text for the clause is offered: the name that a goal shows a variable by need not be the label that a clause binds it by.)
        // (no type: a hypothesis whose type is too large to write out; the note says so)
        // (of a built module's buffer no place is handed out)
        // (of a text that nothing cut, no more is read than the printer's cap would have left)
        // (on either side; against a compound level, in one, and against another that is open; level by level in a list of them. Levels are printed with `+` and `⊔`)
        // (only a binder whose scope reaches those tokens counts: an earlier one of the same spelling, whose scope has ended, has no place in the order)
        // (that the two print alike from end to end is a finding: it leads)
        // (The groups around the difference, the outermost first. The texts agree up to the difference, but for whole implicit arguments, so the two have as many.)
        // (the line has what the caller writes on it too)
        // (the marks of the computed form have each been told of by name: [`what_cannot_be_written`])
        // (the most that is shown of a text that is cut: [`in_text`])
        // (the operators are the body's)
        // (the piece and "the sentence" are two lines; a span that ends its line makes a third)
        // (the printer cuts by bytes, so past the level the two are cut at unlike places, and perhaps within a word)
        // (the shorter of two stands whole up to 424 bytes, on either side; the longer keeps 100 and 60)
        // (the side is exactly what stands between the message's first pair of backticks)
        // (the universe of a solution that still mentions an undetermined metavariable)
        // (though the shorter of two parts may have 400 bytes, and one of these would stand whole)
        // (two groups are read by their operators only if neither is a list of items)
        // (two whole texts that differ in open levels alone: nothing is said, as of any difference at something unsolved)
        // (what is left of it, whole if that fits a line)
        // (what the record itself holds only the beginning of)
        // (what these say is in words alone, which are given apart from the sentence around them)
        // (what to do still leads, and the sentence then has two columns before it and no more)
        // (whatever the reason in the brackets quotes; so too "the first 4096 bytes …"; and what to do still leads)
        // (whichever side it is)
        // 100 characters, 300 bytes
        // `(x y : A)` and `(x y. t)`
        // `elim e as P [ c x {l = y} (z → h) ↦ t ]`: the part of the case's pattern that holds the token, which is the token itself or a group of five tokens
        // `let x : A = d in u`, `let x = d in u`
        // `{x : A} → B` and `record {x : A; y : B}`
        // `λ x {A} {B = b} (y : T) z. t`: backward over what a λ's binders may hold: words that end no run, braces, `=`, and a binder with its type in its brackets
        // `φ ↦ j. u`
        // a bracket,
        // a clause boundary with a count of what the message holds beyond it
        // A full stop ends no sentence inside backticks, before anything but a space, or in "e.g." and "i.e."; a bracket or a quotation
        // a line break that the note itself has ends a sentence, also in a note that would fit; and of an empty note the label is left
        // A line goes on until it holds a long span and what comes next would pass its end. What comes next is some words together with the
        // a message cut only at its END, by a marker exactly as long as what it replaces (14
        // a multi-line elaborator message: its first line, with a count of what follows
        // a name may hold `?`; a goal's id is an ordinal; a level metavariable has no digit there
        // a note is its place, its kind and its words, and is spelled as the place and the words
        // a one-line message that fits: itself, no marker
        // a sentence that speaks of no place: as it is
        // a short message is untouched
        // a span a little over the cap is left alone (the marker would be longer than the cut);
        // A trial run bears out the hint that advises all that the run unfolded, and no other hint.
        // against the expected type's): three long terms, the sides second and third, each still
        // An application's place begins inside the parentheses of its head and ends inside those of
        // an equation is said once, and of many the first three
        // and a line break or a tab inside a string, which `Debug` writes as `\n`, `\t`
        // and a quotation mark
        // as antt prints them: alone, applied, in brackets, in a pair, straight after a backtick
        // as data: the first is of the term, the second of what it waits for, and the strings are these spelled
        // backtick and a backslash are such too, and antt's own text, or `Debug`, writes them straight after a metavariable.)
        // braces, brings the module alone. The module's own whole path may be closed to this file, by a private `mod` line or a library that is not declared.)
        // bytes past the cap), is still flagged: the flag compares the strings, not their lengths
        // Clauses that show nothing do not lead: the sentence comes before them. With one beside them that shows a term, all keep
        // in the header of a block round the declaration: no second note
        // its last argument: `n + n) + (n + n`. They are put back. (Not where the text holds a comment or a
        // its span
        // mark that closes right after it goes with the sentence.
        // no line and no column is counted: the place is the second note's span
        // not inside quotation marks; and a joint at the end of the sentence leaves no part for the label to stand alone on
        // one enormous span (a 20 000-arrow type) still comes back capped with its end kept
        // quoted text, which can hold any parentheses.)
        // span that they lead up to, so that a span is not parted from them.
        // the admitted ones have no row here, or one that holds their notes alone. Nor is a member of a cascade a root.)
        // the bracket that opens the group around position `k`, and the one that closes it
        // the END of a long span survives (where two long types differ), the middle is counted
        // the items of the group that `open` opens, each from its first position up to its end
        // the summary stops before ` (at `; here that part is itself long, so it is cut back to
        // the whole number, not its beginning
        // the wording with the most PRINTED terms at or before its sides (a constructor's index
        // their place.
        // through `Debug`, as the session reads a whole structure: a string's opening quote counts,
        // two joints that overlap are one
        // walk tells what is in scope at each token: a text may bind thousands of names.
        // well over it, head and tail do not overlap and the count is what was dropped
        // Where each scope that reaches into those tokens ends and begins, with its name and whether its binder stands before them. In the order of the text, so that one
        /// `items`, as far as there is room: a list ends where the room does. What is begun is finished, so an entry is never half there.
        /// something was left out for want of room
        /// such a term is not listed ([`listed_as_a_term`]).
        /// Takes `bytes` off the room, as far as it goes.
        /// The author's own text, or a piece of declared syntax; or its beginning, as far as [`TEXT_CAP`].
        /// the terms that `terms` lists, in its order
        /// the terms that the data hold and no word of the message shows, in the order in which the walk meets them: they are listed after those
        /// what is left of [`MATTER_CAP`]
        /// What is one unit, a name, a level: whole, or `null` if it is longer than [`UNIT_CAP`]. It is never cut: the beginning of a name is another name.
        /// Where `term` stands in `terms`: among the message's own, or after them. (Known again as the term that it is, and not by its text.) `None`: it holds what antt did not reach, and
        0 => "",
        0 => ", at the start,".to_string(),
        0 => (String::new(), ""),
        0 => String::new(),
        0 => {}
        1 => "a trial run".to_string(),
        1 => "is",
        1 => "one could not",
        1 => ("is", "it", "its"),
        1 => (format!("means the member of `{q}`, not the name"), "that"),
        1 => String::new(),
        1 => tried.push(
        1 => {
        [
        [&a.ty, &a.body].map(|text| capped(text.to_string(), SHOWN_CAP));
        [] => None,
        [] | [_] => quoted(names),
        [_, p, _, q, ..] => Some([head(p), head(q)]),
        [first @ .., last] if names.len() <= 3 => {
        [lead, p, ..] if lead.ends_with(GOES_ON) => Some([head(p), head("")]),
        [leaf] => unused_use_text(leaf),
        [line] if !stated_is_wide(line.len()) => format!("{next}(computed from: {line})"),
        [name] => format!("beneath the binder `{name}`"),
        [one, other, ..] => Some(format!("`{one}` and `{other}`, which do not unfold here")),
        [one] => format!(
        [one] => Some(format!("`{one}`, which does not unfold here")),
        ]
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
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
        ],
        ];
        ];
        ];
        ];
        _ => "are",
        _ => "neither could",
        _ => "the refusal of the run before",
        _ => ("are", "them", "their"),
        _ => (a.before(from_a, BEFORE_DIFFERENCE_CAP))
        _ => (format!("mean members of `{q}`, not the names"), "those"),
        _ => (word, ""),
        _ => format!(
        _ => format!(
        _ => format!(
        _ => format!(
        _ => format!(", the one {}, the other {}", beneath(one), beneath(other)),
        _ => format!("`{}` ≟ `{}`", c.lhs, c.rhs),
        _ => format!("beneath the binders `{}`", names.join(" ")),
        _ => format!("{} and {} more", quoted(&names[..3]), names.len() - 3),
        _ => i + 1,
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => quoted.concat(),
        _ => String::new(),
        _ => tried.push(format!(
        _ => {
        _ if !quoted => String::new(),
        _ if [&nx, &ny].iter().any(cut) && !a_text => {
        _ if one == other => format!(", both {}", beneath(one)),
        a.bound_further_out(from_a, to_a),
        a.quote(from_a, to_a, whole).len(),
        advice_json(
        advice_json(&mut o, "a tuple needs a type here", None);
        advice_json(&mut o, "a tuple needs a type here", Some(&long));
        advised.advise_perhaps("write it out if you mean another");
        after_advice.advise("do this");
        after_advice.advise_perhaps("write it out if you mean another");
        all
        all
        all.join(", ")
        all.join(", ")
        all.join(", ")
        all.pop();
        all.retain(|part| !bare(part).is_empty());
        all.reverse();
        antt_syntax::part(one.1).len(),
        antt_syntax::part(other.1).len(),
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!Shown::text("x".repeat(SHOWN_CAP + 10)).cut);
        assert!(a.contains("bytes]…") && a.contains("x END` (at `") && a.ends_with("(in `h`)"));
        assert!(a.len() < msg.len() / 2 && a.len() <= SHOWN_CAP + 20, "{a}");
        assert!(a.starts_with("hcom: two tubes disagree on their overlap: `f a` versus `x x x"));
        assert!(abridged(&ty).contains("→ ℕ` but this is `zero`"));
        assert!(abridged(&ty).len() <= SHOWN_CAP + 20);
        assert!(both.cut && both.glued.ends_with(antt_text::print::CUT_MARKER));
        assert!(halves.last().is_some_and(|half| half.len() < 200), "{said}");
        assert!(in_text(&wide, &room).starts_with(&format!("{}…[cut", "→".repeat(SHOWN_CAP / 3))));
        assert!(lines[2].starts_with("tried: `?1` ≟ `c`"), "{lines:?}");
        assert!(m.ends_with(", but this has type `Bool`"), "{m}");
        assert!(m3.len() <= SHOWN_CAP, "{}", m3.len());
        assert!(o.contains("…[100 bytes]…") && o.len() == over.len() - 100 + "…[100 bytes]…".len());
        assert!(pair.len() < SHOWN_CAP + 200);
        assert!(said.contains("first differ where one has `0"), "{said}");
        assert!(said.contains("first differ where one has `a`"), "{said}");
        assert!(said.contains("first differ where one has `alpha"), "{said}");
        assert!(said.ends_with("beneath the binder `y`: "), "{said}");
        assert!(shown <= SHOWN_CAP + "…[+99999 bytes]".len(), "{shown}");
        assert!(super::shows_nothing(&said));
        assert!(told(&long("x"), "y").is_some_and(|said| said.contains(" bytes]…")));
        assert!(tried.len() < 700 && long.len() > 3000, "{tried}");
        assert!(waiting_more_text(1).starts_with(
        assert!(waiting_more_text(2).starts_with(
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((first, second), ((at, said.to_string()), None));
        assert_eq!(abridged("fine `x` here"), "fine `x` here");
        assert_eq!(abridged(&just), just);
        assert_eq!(DeclKind::from_name("datum"), None);
        assert_eq!(first, (at, said.to_string()));
        assert_eq!(first_words(&both()), hedged);
        assert_eq!(first_words(&moved, 60), led_by_the_sentence);
        assert_eq!(first_words(&moved, around + 1)[0], "computed as ");
        assert_eq!(first_words(&moved, around), led_by_the_sentence);
        assert_eq!(flags, [None, Some(true.into()), Some(true.into())]);
        assert_eq!(in_text(&just, &room), just);
        assert_eq!(in_text(&over, &all), over);
        assert_eq!(letters(&lines.join("\n")), letters(&words), "{lines:#?}");
        assert_eq!(lines.len(), 4, "{lines:?}");
        assert_eq!(lines[0], "do this — the sentence");
        assert_eq!(lines[0], format!("`{name}`"), "{lines:#?}");
        assert_eq!(long["abridged"], true);
        assert_eq!(long["abridged"], true);
        assert_eq!(long["actual"]["glued"], "Bool");
        assert_eq!(long["type"], "ℕ → ℕ");
        assert_eq!(m.split('`').nth(1), Some(e));
        assert_eq!(named.count(), 10);
        assert_eq!(note, "?12 stands for `f x`, which waits: …");
        assert_eq!(note.spelled(), (at, "words".to_string()));
        assert_eq!(note_kind("internal: something broke"), Some("internal"));
        assert_eq!(note_kind(&note), Some("waiting-term"));
        assert_eq!(note_kind(&second), Some("waited-for"));
        assert_eq!(NoteKind::of_key("remark"), None);
        assert_eq!(o, serde_json::json!({}));
        assert_eq!(o["abridged"], true);
        assert_eq!(o["abridged"], true);
        assert_eq!(o["advice"], abridged(&long));
        assert_eq!(o["message"].as_str().unwrap().len(), just_over.len());
        assert_eq!(plain.notes(), ((at, said), None));
        assert_eq!(said.matches(" bytes]…").count(), 2, "{said}");
        assert_eq!(second, "?12 waits for this `_`.");
        assert_eq!(second, Some((site, "?2 waits for this hole.".to_string())));
        assert_eq!(shown_in("?2"), [2]);
        assert_eq!(shown_in("?32"), [32]);
        assert_eq!(shown_in("?ℓ0 ? ?name"), none);
        assert_eq!(shown_in("f/?2"), none);
        assert_eq!(shown_in("first line\n?8 begins the second"), [8]);
        assert_eq!(shown_in("goal ? in `g?2`"), none);
        assert_eq!(shown_in("tried: `?0` ≟ `?2 ?0`"), [0, 2]);
        assert_eq!(shown_in("x ≔ ?2 a b : Vec ℕ (?5 y)"), [2, 5]);
        assert_eq!(shown_in("x?2 : ℕ"), none);
        assert_eq!(shown_in("⟨?3, ?4⟩ {?6} [?7]"), [3, 4, 6, 7]);
        assert_eq!(shown_json(&long)["abridged"], true);
        assert_eq!(shown_json(&same), serde_json::json!({"glued": "f x"}));
        assert_eq!(shown_json(&stopped)["abridged"], true);
        assert_eq!(shown_json(&whole), serde_json::json!({"glued": "ℕ → ℕ"}));
        assert_eq!(summary("`x` is not in scope"), "`x` is not in scope");
        assert_eq!(super::filled("a\n  b\n"), "a\n  b\n");
        assert_eq!(super::laid_out(&fits, 0).len(), 2);
        assert_eq!(super::note_laid_out("", 2 * super::LINE, label), [label]);
        assert_eq!(three["actual"]["glued"].as_str(), Some(spans[3]), "{m3}");
        assert_eq!(three["expected"]["glued"].as_str(), Some(spans[5]), "{m3}");
        assert_eq!(told("(c 0 …[not reached]", "(c 0 0 0 0 …[not reached]"), "");
        assert_eq!(told("(c 0 …[not reached]", "(c 0 0 0 1)"), "");
        assert_eq!(told("(c 0 …[not reached]", "(c 0 …[not reached]"), "");
        assert_eq!(told("(g 0) (f a) c", "(g ?2) (f b) c"), "");
        assert_eq!(told("a `b`", "y"), None);
        assert_eq!(told("{0} {A = ℕ} (f a)", "{?ℓ2} {A = ℕ} (f a)"), "");
        assert_eq!(told("{A = ℕ} (f a) c", "{A = ?2} (f b) c"), "");
        assert_eq!(told(&long("x"), &long("y")), None);
        assert_eq!(waiting_note(&note), Some(12));
        assert_eq!(waiting_note(&second), Some(12));
        assert_eq!(walked, DeclKind::ALL);
        assert_eq!(warnings, [NoteKind::VariableLikeAConstructor]);
        assert_eq!(within.into_sorted().collect::<Vec<_>>(), [9, 10, 11, 12]);
        assert_ne!(note, Note::new(at, NoteKind::CasesNotChecked, "words"));
        assert_ne!(o["advice"], long);
        at += len;
        at += whole.unwrap_or(c.len_utf8());
        AT_A_DEAR_TYPE_NOTE,
        b.bound_further_out(from_b, to_b),
        b.quote(from_b, to_b, whole).len(),
        barred.into_iter().partition(|a| a.left_out);
        before = Some(c);
        before = text[..at].chars().next_back().unwrap_or(' ');
        before: Break::May(Joint::Argument),
        begins_with_a_clause(after).then_some(i + 2)
        behind_x == behind_y
        beside = vec!["(opened names and fields as in the goal above)".to_string()];
        beside: Default::default(),
        beside: std::cell::RefCell<Vec<antt_text::show::Term>>,
        block.push_str("  a block's first line must determine its parameters by itself: write what is left open, or move the parameters to a `mod _ … where` inside the block\n");
        block.push_str(&format!("  ({A_FORMS_CONSTANT})\n"));
        ByShape {
        bytes <= room.whole
        bytes: LINES_OF_AN_ASIDE * 190,
        CaughtDuring::AHolesNormalForm,
        CaughtDuring::ASidesNormalForm,
        CaughtDuring::ATrialOfTheUnfoldingHelp,
        CaughtDuring::HoldingWhatWasFilledIn,
        CaughtDuring::ItsOwnRun,
        CaughtDuring::PrintingWhatWasBuilt,
        CaughtDuring::ReadingBackWhatTheCacheWrote,
        CaughtDuring::Recording,
        CaughtDuring::ShowingAComparison,
        checked.file,
        clauses.is_empty(),
        clauses.push((clause.to_string(), 20));
        clauses[..=k].rotate_right(1);
        closes_at: closes_at[k],
        COMPUTED,
        const GOES_ON: &str = " It went by what is known";
        const NO_NAME: [&str; 20] = [
        const SILENT: &str = "what the two types compute to is not shown, because one could not be computed (computing it took more than 200000 steps)";
        ConstraintKind::Universe => {
        ConstraintRef {
        content.of(g),
        context_lines(self).join("\n")
        crate::matter::Added::NamesAsWithTheseLines { lines } if was_cut => Some(lines),
        crate::message::antt_syntax::message(&self.message)
        crate::message::antt_syntax::part(&(*place).into()).into_owned()
        crate::message::Part::ImportRefused(refused) => Some(refused),
        crate::message::Part::Place(place) => Some(written(place)),
        crate::names::chain(&crate::names::written(&self.variable), bare, labels)
        crate::names::shown(whole),
        crate::names::written(&c.module),
        crate::project::AXIOMS,
        crate::project::PROJECT_FILE,
        crate::scope::HeaderWarning::Covered(c) => covered_names_text(c),
        cut -= 1;
        cut -= 1;
        cut -= 1;
        cut(entry_text(&bare).replace("\n  : ", " : "), e.note.clone())
        cut: std::cell::Cell::new(false),
        cut: std::cell::Cell<bool>,
        d.status == crate::session::Status::Skipped && !d.depends_on_unadmitted.is_empty()
        debug_assert!(self.normal.is_none(), "set_glued comes before set_normal");
        debug_assert!(self.normal.is_none(), "set_normal is called once");
        DeclKind::ALL.into_iter().find(|k| k.name() == name)
        DeclKind::Data,
        DeclKind::Definition,
        DeclKind::Lifted,
        DeclKind::None,
        DeclKind::Record,
        DeclKind::Set,
        Default::default();
        depth: 0,
        dropped(end) + rest_of_head
        e.slot_type.glued = elide_middle(&e.slot_type.glued);
        each(&|x| format!("`package.{module}.{x}`")),
        each(&|x| format!("`{q}.{x}`")),
        each.collect::<Vec<_>>().join(", ")
        edges.sort_unstable();
        end -= 1;
        end = k;
        entry
        entry["as"] = json!(name);
        entry["cut"] = json!(true);
        entry["module_as"] = json!(name);
        entry["name_as"] = json!(name);
        entry["sort"] = json!("formula");
        entry["sort"] = json!("line");
        entry["sort"] = json!("point");
        false
        false => "",
        false => "",
        false => "in braces",
        false => (text.len().to_string(), "all of it".to_string()),
        false => [DIFFERENCE_CAP, SHORTER_PART_CAP],
        false => as_an_aside(UNDER_A_COMPUTED_FORM),
        false => crate::names::written(&c.spelling),
        false => elide_middle_at(side, most, end),
        false => filled(line),
        false => FIRST_DIFFER,
        false => format!("  {line}"),
        false => format!("{text}\n  {computed}"),
        false => line.to_string(),
        false => sentences(sentence)[0],
        false => SHOWN_CAP.min(room.whole),
        false => to_do.extend(advised),
        false => {
        false,
        first_ends.get_or_insert(pieces.len() - 1);
        fn list<'d>(&self, items: impl IntoIterator<Item = &'d dyn Datum>, left: u32) -> Value {
        fn place_of(&self, term: &antt_text::show::Term) -> Option<usize> {
        fn spend(&self, bytes: usize) {
        fn text(&self, text: &str) -> Value {
        fn unit(&self, text: &str) -> Value {
        for (expected, found, said) in [
        for (found, around, first, second) in [
        for (i, c) in text.char_indices().take_while(|(i, _)| *i < most) {
        for (i, group) in groups.iter_mut().enumerate() {
        for (j, token) in t.iter().enumerate().skip(from) {
        for (kind, words) in &fixed {
        for (line, whole) in [
        for (n, in_a_clause, in_prose) in [(20, 2, 1), (21, 3, 1), (60, 3, 1), (61, 3, 2)] {
        for (n, words) in chunks.iter().enumerate().step_by(2) {
        for (outcome, words) in [
        for (says, leads) in [
        for (unfolded, leads) in [
        for (x, y) in [
        for (x, y) in [
        for (x, y) in [("P", "P y"), ("al", "alpha y"), ("P lon", "P y × Q")] {
        for _ in 0..5 {
        for _ in 0..most {
        for at in (0..from).filter(reaches) {
        for at in 0..to {
        for at in from..to {
        for axiom in &m.not_accepted {
        for c in name.chars() {
        for clauses in [
        for e in &p.decided_by {
        for filler in ["", &"word ".repeat(50)] {
        for i in (0..n).rev() {
        for k in [1, 1993] {
        for k in DeclKind::ALL {
        for k in std::iter::successors(Some(K::Placeholder), |k| after(*k)) {
        for kind in NoteKind::ALL {
        for line in lines_needed(&g.uses, std::iter::once(&*shown[k])) {
        for name in &mut self.names {
        for odd in ["\\\" ", "‹ ", "…[ ", "` "] {
        for other in [
        for part in parts.into_iter().flatten() {
        for pieces in [
        for place in related {
        for place in related {
        for said in [told(&short, &longer), told(&longer, &short)] {
        for silent in [
        for text in &texts {
        for text in texts.iter().flatten() {
        for w in &g.waiting {
        for words in [1, super::SHOWN_CAP] {
        format!(
        format!(
        format!("(computed: {computed})"),
        format!("a term of type `{}` in place of `_`", e.slot_type.glued)
        format!("waits for this hole: {what} ({id}){more}{so}")
        format!("{first}\n{}", filled(later))
        format!("{n} on {whose}`{root}`, which {why}, {verb} not checked: {list}")
        format!("{} with ▢ : {}", e.edit, e.slot_type.glued)
        found
        found
        goal_type_text(self)
        h.shut.iter().partition(|a| a.declared_as.is_some());
        head
        head -= 1;
        head.insert("code".into(), matter.code().into());
        head.insert("cut".into(), true.into());
        head.is_some_and(|k| self.at(k).starts_with('?'))
        head[..at].trim_end(),
        head_and_labels(self.name(i)).0
        HelpOutcome::Admitted => format!(
        HelpOutcome::HolesLeft => format!(
        HelpOutcome::MayNot => format!(
        HelpOutcome::MayNot if h.two_sides_wait_on_native_operations_alone() => format!(
        HelpOutcome::NotKnown(why) => {
        HelpOutcome::StillRefused => {
        holds_the_one_lines_letters(&advised, &super::laid_out(&advised, 0));
        holds_the_one_lines_letters(&long, &lines);
        holds_the_one_lines_letters(&message, &lines);
        holds_the_one_lines_letters(&moved, &super::laid_out(&moved, 60));
        holds_the_one_lines_letters(&with_a_clause, &super::laid_out(&with_a_clause, 0));
        holds_the_one_lines_letters(&with_a_silent_clause, &lines);
        i < n && !NO_NAME.contains(&token(i))
        i > 0
        i >= self.len() || self.closes(i) || self.separates(i)
        if !goes_on && let Ok(n) = text[from..to].parse() {
        if !had_one {
        if !line.trim().is_empty() {
        if !message.added().is_empty() {
        if !quoted && i >= from && text[i..].starts_with(at) {
        if !tried.contains(&line) {
        if !whole && a.later(i, end_a) != b.later(j, end_b) {
        if !whole.contains("--") && !whole.contains("{-") && !whole.contains('"') {
        if a.list(i) || b.list(j) || (a.operators(i).is_empty() && b.operators(j).is_empty()) {
        if a.over(i) || b.over(j) {
        if alike().any(|it| it.at == self.at && cut(it) == first) {
        if c != '?' || !opens {
        if d.status != Status::Skipped {
        if i > 0 && t[i - 1] == "let" && a_name(i) && (is(i + 1, ":") || is(i + 1, "=")) {
        if i > 0 && t[i - 1] == "↦" && a_name(i) && ends_a_run(i) {
        if k > 0 && lines.of(k) != lines.of(k - 1) {
        if lead != AS_PRINTED
        if let [_, _, shared @ ..] = &all[..]
        if let ArenaFull::Table { table, entries } = how {
        if let Some((_, bound)) = found.into_iter().max_by_key(|(first, _)| *first) {
        if let Some((p, q)) = parted {
        if let Some(b) = start.filter(|_| text.len() <= most) {
        if let Some(e) = &p.error {
        if let Some(joint) = joint.filter(|_| !quoted && !said && depth == 0 && i >= from) {
        if let Some(last) = lines.last_mut() {
        if let Some(lines) = &e.ty_lines {
        if let Some(lines) = &e.value_lines {
        if let Some(name) = name.strip_prefix("Prim.Native.Nat.") {
        if let Some(open) = i.checked_sub(names_before.count() + 1)
        if let Some(open) = opener(i)
        if let Some(part) = part
        if let Some(s) = side {
        if let Some(said) = [sentence, begins].into_iter().find(has_room)
        if normal != self.glued {
        if p.binds(start).is_some() {
        if piece.is_empty() || taken + piece.len() <= LINE || *long == usize::MAX {
        if piece.len() > left {
        if quoted || c != '.' {
        if renamed.levels && !cut {
        if self.kind != NoteKind::Tactic {
        if self.list(i) {
        if self.of_the_header.iter().any(|m| m == passer) {
        if self.words().contains(GOES_ON) && alike().any(|it| it.words().contains(GOES_ON)) {
        if set {
        if shown != part {
        if shows(&self.goal) || self.context.iter().any(told) {
        if start == 0 || p.at(start - 1) != "{" || end >= p.len() || p.label(start) {
        if text[end..].starts_with(' ') && !abbreviated {
        if whole.len() > LONG_TEXT {
        into.into()
        is_short_but_for_a_text(one) && (!other.contains('"') || heads_differ())
        item: 0,
        item_start: false,
        items[i] = match token(i) {
        j["abridged"] = json!(true);
        keep -= 1;
        leaves.len(),
        left -= piece.len();
        left: u32,
        left: u32,
        let ((lhs, lhs_cut), (rhs, rhs_cut)) = (capped(lhs, SHOWN_CAP), capped(rhs, SHOWN_CAP));
        let ((start_a, end_a), (start_b, end_b)) = (a.operand(i), b.operand(j));
        let ((x, behind_x), (y, behind_y)) = (head_and_labels(x), head_and_labels(y));
        let (_, end) = self.operand(i);
        let (a, b) = (
        let (a, b) = ("a".repeat(120), "b".repeat(120));
        let (a, b) = ("a".repeat(150), "b".repeat(190));
        let (a, b) = ("a".repeat(150), "b".repeat(190));
        let (a, b) = ("a".repeat(250), "b".repeat(250));
        let (a, b) = ("a".repeat(250), "b".repeat(70));
        let (a, b) = ("a".repeat(70), "b".repeat(70));
        let (a, b, c) = ("a".repeat(70), "b".repeat(130), "b".repeat(100));
        let (at, site) = (Span { start: 20, end: 23 }, Span { start: 7, end: 8 });
        let (clause, to_do): (Make, Make) = (Part::AsPrinted, Part::ToDo);
        let (first, later) = block.split_once('\n').unwrap_or((block, ""));
        let (first, second) = match place {
        let (first, second) = self.noted();
        let (first, second) = waits(false).noted();
        let (first, second) = waits(false).notes();
        let (first, second) = waits(true).notes();
        let (glued, cut) = capped(glued, GOAL_CAP);
        let (glued, cut) = capped(s.into(), GOAL_CAP);
        let (group_a, group_b) = (a.group_end(i), b.group_end(j));
        let (head, rest) = s.split_once("…[")?;
        let (k, l) = (later.0, later.1);
        let (last, past) = (p.last_before_the_cut, k >= p.len());
        let (m, e) = (
        let (margin, taken) = if lines.is_empty() {
        let (mut at, end) = (self.group_start(i), self.group_end(i));
        let (mut at, mut found) = (start, Vec::new());
        let (mut depth, mut lets) = (0, 0);
        let (mut from, mut rest) = (
        let (mut in_string, mut escaped) = (false, false);
        let (mut line, mut holds_a_long_span) = (margin.to_string(), false);
        let (mut root, mut before) = (cause.as_str(), i);
        let (mut start, mut end) = (site.start as usize, site.end as usize);
        let (n, verb) = match self.members.len() {
        let (names, are) = (listed(&laid.out_of_scope), plural(laid.out_of_scope.len()));
        let (normal, cut) = capped(normal, GOAL_CAP);
        let (part_a, part_b) = (a.part_end(i), b.part_end(j));
        let (short, longer) = ("a b ".repeat(75), "c d ".repeat(225));
        let (short, longer) = ("s".repeat(424), "t".repeat(900));
        let (short, longer) = (short.trim_end(), longer.trim_end());
        let (start, end) = (p.group_start(k), p.group_end(k));
        let (start, end) = (self.group_start(i), self.group_end(i));
        let (t1, t2, t3) = (
        let (what, id) = (&first.origin.describe, &first.id);
        let [x, at, y] = ["x".repeat(50), "p".repeat(50), "y".repeat(50)];
        let a = "a".repeat(150);
        let a = abridged(&msg);
        let a_long_line = format!(
        let a_name = |k: usize| {
        let a_word = !matches!(
        let a_word = |at: usize| self.at(at).chars().any(char::is_alphanumeric);
        let abbreviated = ["e.g", "i.e"].iter().any(|a| text[from..i].ends_with(a));
        let after = &text[i + 1..];
        let after = self.group_end(i + 1) + 1;
        let after = sentence[i..].strip_prefix(": ").filter(|_| !quoted)?;
        let after = |head: &str, texts: Vec<String>| -> Vec<String> {
        let after = |k: DeclKind| match k {
        let after = |k: K| match k {
        let after_what_is_known = Message::from(crate::m![
        let alike = Message::from(crate::m![
        let alike = || told.iter().filter(|it| it.kind == NoteKind::Tactic);
        let all = TextRoom {
        let all = |t: &str| Span {
        let all: Vec<String> = (l.iter())
        let all: Vec<String> = (l.iter())
        let all: Vec<String> = names.iter().map(|name| shown(name)).collect();
        let alone = Message::from(crate::m![sentence.clone(), " — a reason", hint()]);
        let around = super::LINE - short.len();
        let at = crate::span::Span { start: 0, end: 1 };
        let at = crate::span::Span::at(0);
        let at = declared.or(users.first().copied());
        let at = Span { start: 3, end: 5 };
        let aux = |name: &str, what: &str, ty: &str, body: &str| crate::session::AuxReport {
        let b = long["body"].as_str().unwrap();
        let bare = !labels.first().is_some_and(taken);
        let bare = Entry {
        let before = |texts: Vec<String>, tail: &str| -> Vec<String> {
        let begins = main_clause(sentence);
        let begins = |k: &usize| p.label(p.group_start(*k)) && p.at(p.group_start(*k) + 1) == "=";
        let beneath = beneath_binders(&[], &names);
        let beside = if pieces.is_empty() {
        let big = "x ".repeat(2000);
        let body = "x".repeat(5000);
        let body = match d.body {
        let both = Shown::text(format!(
        let both = || {
        let bound = binders(&token, &groups);
        let by = match names.len() {
        let bytes: usize = (laid.lines.iter())
        let cause = |r: &&crate::session::DeclReport| {
        let chunks: Vec<&str> = piece.split('`').collect();
        let clause = |widen| differ(COMPUTED, what, (one.0, x), (other.0, y), false, widen, read);
        let closer = |k: usize| {
        let closes = |k: usize| matches!(t[k], ")" | "}" | "]");
        let closing = after.chars().next().filter(|c| matches!(c, ')' | '"'));
        let computed = format!(
        let cut = antt_text::print::CUT_MARKER;
        let cut = antt_text::print::CUT_MARKER;
        let cut = text.len() > most || not_reached || text.ends_with(antt_text::print::CUT_MARKER);
        let cut = |note: &Note| note.words().split(GOES_ON).next().map(str::to_string);
        let decided: Decided<'_> = (edits, o.note.as_deref());
        let declared = (checked.decls.iter())
        let each = names
        let edits = |o: &'_ Obligation| -> Vec<(String, Span)> {
        let edits: Vec<_> = (o.decided_by.iter())
        let end = at + text.unwrap_or(1);
        let end = end.map_or(self.group_end(i), |at| *at);
        let end = i + 1 + closing.map_or(0, char::len_utf8);
        let end = operators.iter().find(|at| **at >= i);
        let end = self.spans[from - 1].1;
        let ends_a_run = |k: usize| t[k].ends_with('.');
        let equation = |rhs: &str| {
        let f = &r.fields[k];
        let faces = self.boundary.iter().flat_map(|f| &f.term);
        let faces: Vec<String> = (g.boundary.iter()).map(|f| face_text_in(f, room)).collect();
        let fields = self.records.iter().flat_map(|r| &r.fields).map(|f| &f.ty);
        let filler = "word ".repeat(40);
        let first = cut(&self);
        let first = |u: &UseAs| {
        let first_words = |message: &Message, around: usize| -> Vec<String> {
        let first_words = |message: &Message| -> Vec<String> {
        let fits = Message::from(crate::m![
        let fixed = [
        let flags: Vec<_> = j["constraints"]
        let forms = lines.chain(fields).chain(&self.goal).chain(faces);
        let from = (start..k)
        let from = i + 1;
        let from = |at: usize| super::Bound {
        let given: usize = (terms.iter())
        let goes_on = (chars.peek())
        let had_one = held_a_form || self.holds_a_form();
        let halves: Vec<&str> = said.split('`').skip(1).step_by(2).collect();
        let has_room = |it: &&str| around + pieces[0].0.len() + " — ".len() + it.len() <= LINE;
        let head = (i..self.len()).find(|k| !self.opens(*k));
        let heads_differ = || one.split(' ').next() != other.split(' ').next();
        let hedged = [
        let hint = || {
        let in_a_run = loop {
        let in_scope = |k: &&usize| {
        let is = |k: usize, what: &str| k < n && t[k] == what;
        let items = |open: usize| {
        let its_fields_follow =
        let j = super::obligation_json(&o, &|_| serde_json::Value::Null);
        let joint = [" — ", "; "]
        let just = "x".repeat(WHOLE_IN_TEXT);
        let just = format!("`{}`", "y".repeat(SPAN_CAP + 10));
        let just_over = "x".repeat(SHOWN_CAP + 14);
        let k = self.bound.len();
        let label = " (in `t`)";
        let label = " (in `t`)";
        let label = " (in `t`)";
        let label = " (in `t`)";
        let labels = (after < self.part_end(i)).then(|| self.at(after));
        let last = |places: Option<&Vec<usize>>| places?.iter().rev().find(in_scope).copied();
        let last_before_the_cut = (spans.partition_point(|span| span.0 < mark)).saturating_sub(1);
        let laws = native_operations(native.iter().map(|a| a.definition.as_str()));
        let led_by_the_sentence = ["expected typ", "computed as ", "(expected) a"];
        let left = &sentence[from..];
        let left_of = |whole: &str| whole.starts_with(p.at(k));
        let len = match c {
        let lent = self.lent.iter().map(String::as_str);
        let letters = |text: &str| {
        let level = elims.len() - 1;
        let levels = a.around(i).into_iter().zip(b.around(j));
        let line = format!("({}from a use b)", super::TO_PASTE);
        let line = format!("boundary {}", faces.join(" | "));
        let line = format!("tried: {}", tried_text(c));
        let line = format!("{} : {}", r.term(f), f.ty.glued);
        let line = || rest.find('\n').unwrap_or(rest.len());
        let lines =
        let lines = lines_shown(lines, std::iter::once(&*shown[k]), every_part).into_iter();
        let lines = super::laid_out(&long, 0);
        let lines = super::laid_out(&message, 0);
        let lines = super::laid_out(&message, 0);
        let lines = super::laid_out(&with_a_silent_clause, 0);
        let lines = super::note_laid_out(&note, 50, " (in `t`)");
        let lines = super::tried_lines(&many);
        let lines = |span: &str, make: Make| {
        let list = if self.members.len() > shown {
        let listed_as = if own { &axiom.name } else { &whole };
        let little = TextRoom {
        let long = "a".repeat(super::LINE);
        let long = "AFamilyOverManyArgumentsWithAVeryLongNameThatFillsTheLineOfTheMessage";
        let long = "AFamilyOverManyArgumentsWithAVeryLongNameThatFillsTheLineOfTheMessage";
        let long = "AFamilyOverManyArgumentsWithAVeryLongNameThatFillsTheLineOfTheMessage";
        let long = "AFamilyOverManyArgumentsWithAVeryLongNameThatFillsTheLineOfTheMessage";
        let long = "Algebra.Structures.CommutativeMonoid".repeat(2);
        let long = "word ".repeat(40);
        let long = format!("elim Option {} end", "(λ x. x) ".repeat(400));
        let long = format!("expected type `{}`, but this has type `B`", "a".repeat(250));
        let long = format!("write `{}` here", vec!["ℕ"; 400].join(" → "));
        let long = Shown::text("x".repeat(GOAL_CAP + 10));
        let long = super::aux_json(&aux(
        let long = |end: &str| format!("P {}{end}", "(suc ".repeat(1000));
        let long = |middle: &str| format!("{}{middle}{}", "a".repeat(150), "b".repeat(150));
        let long_ty = vec!["ℕ"; 400].join(" → ");
        let m3 = three["message"].as_str().unwrap();
        let made_from = (modules.into_iter())
        let map = crate::span::LineMap::new(src);
        let mark = match text.ends_with(antt_text::print::CUT_MARKER) {
        let may_do = |hint: &str, unfolds: &[&str]| {
        let member = if cause == root {
        let message =
        let message = crate::message::Message::from(crate::m![words.clone(), " — a reason"]);
        let message = crate::message::Message::from(format!(
        let message = Message::from(crate::m![
        let message = Message::from(crate::m![
        let message = |clauses: String, sentence: &str| {
        let module = (self.definition).strip_suffix(self.declared_as.as_deref()?)?;
        let more = if first > 0 { "… " } else { "" };
        let more = match more.is_empty() {
        let more = match texts.len().saturating_sub(WAITING_SHOWN) {
        let more = note.ends_with(WAITING_MORE.0) || note.ends_with(WAITING_MORE.1);
        let moved = message(computed.clone(), &short);
        let msg = format!(
        let msg = format!("expected type `{long_ty}`, but this has type `Bool`");
        let msg3 =
        let mut advised = Message::from(crate::m![
        let mut after_advice = advised.clone();
        let mut all = p.around(k);
        let mut all = vec![i];
        let mut at = start;
        let mut binders = 0;
        let mut block = format!("{place}: unsolved {} in {name}: {what}\n", o.id);
        let mut bound = renamed.bound.iter().rev().map(|(x, y, _)| side(x, y));
        let mut depth = 0i32;
        let mut e = e.clone();
        let mut edges = edges.into_iter().peekable();
        let mut edges: Vec<(usize, bool, &str, bool)> = Vec::new();
        let mut entry = json!({
        let mut first = (self.spans[..from - 1]).partition_point(|span| end - span.0 > most);
        let mut found: Vec<&str> = Vec::new();
        let mut found: Vec<(usize, super::Bound)> = Vec::new();
        let mut groups = vec![(0, n); n + 1];
        let mut head = serde_json::Map::new();
        let mut in_scope: crate::hash::Map<&str, [usize; 2]> = Default::default();
        let mut k = i;
        let mut long = Message::from(crate::m![
        let mut long = serde_json::json!({});
        let mut longest = texts.clone();
        let mut longest = texts.clone();
        let mut many = o.clone();
        let mut n = 0;
        let mut names = text.bound_further_out(at, text.len());
        let mut o = serde_json::json!({});
        let mut o = serde_json::json!({});
        let mut open: Vec<usize> = Vec::new();
        let mut out = String::new();
        let mut out_of_scope = laid.variables;
        let mut parts = antt_text::atoms::atoms(name).map(|part| words.contains(part));
        let mut parts = crate::m![Part::AsPrinted(format!("{computed}: ")), short.clone()];
        let mut rest = renamed.clone();
        let mut room = TERMS_CAP.saturating_sub(given);
        let mut short = serde_json::json!({});
        let mut shown = crate::hash::Set::default();
        let mut shown = Shown::text(glued);
        let mut shown: crate::hash::Set<u32> = Default::default();
        let mut spans = Vec::new();
        let mut start = None;
        let mut start = start.map_or(self.group_start(i), |at| at + 1);
        let mut terms = match o["terms"].take() {
        let mut texts = vec![String::new()];
        let mut texts = vec![String::new()];
        let mut texts: Vec<(&str, usize)> = Vec::new();
        let mut three = serde_json::json!({});
        let mut to = from;
        let mut used: crate::hash::Set<&str> = Default::default();
        let mut with = WithUseLines {
        let mut within: crate::hash::Set<u32> = Default::default();
        let mut wrong: Vec<String> = Vec::new();
        let n = spans.len();
        let n = t.len();
        let name = "a_constructor_with_a_name_that_is_longer_than_sixty_bytes_by_some_way";
        let name = name.rsplit('.').next().unwrap_or(name);
        let named = NoteKind::ALL.into_iter().filter(|k| k.name().is_some());
        let names = g.unfolding.join(" ");
        let names = listed(&others);
        let names = listed(&out_of_reach);
        let names = match (renamed.any, renamed.levels) {
        let names: Vec<&str> = users.iter().map(|d| d.name.as_str()).collect();
        let names: Vec<String> = (self.names.iter())
        let names_before = (0..i).rev().take_while(|k| a_name(*k) && !ends_a_run(*k));
        let narrow = if i >= end_a || j >= end_b {
        let native =
        let near = &rest[..rest.floor_char_boundary(LINE)];
        let nearly = "e f ".repeat(224);
        let none: [u32; 0] = [];
        let not_reached = text.len() < whole.len();
        let note = format!(
        let note = note.map_or(String::new(), |note| format!("  ({note})"));
        let note = Note::new(at, NoteKind::Tactic, "words");
        let note = waiting_note_text(12, "`f x`", "which waits: …");
        let o = abridged(&over);
        let o = Obligation {
        let o = Obligation {
        let of_a_record = |k: &usize| {
        let one = format!("Path A (f {}) []", "(g x) ".repeat(40));
        let one_line = "expected type `A`, but this has type `B` — a reason";
        let one_line = crate::message::antt_syntax::message(&both());
        let one_line = |t: &str| crate::session::one_line(t, &[], &[], all(t));
        let opener = |k: usize| {
        let opens = matches!(
        let opens = |k: usize| matches!(t[k], "(" | "{" | "[");
        let operators = self.operators(i);
        let over = format!("`{}`", "y".repeat(SPAN_CAP + 100));
        let over = format!("{just}y");
        let own = "expected type `ℕ`, but this has type `Bool`";
        let own = checked.module.as_deref().unwrap_or("") == axiom.module;
        let package = match a.behind_package {
        let pair = format!("{one} × Path A (h x) []");
        let pair = shown_text(&Shown::pair("f x".into(), over.clone()));
        let part = match opener(i).filter(|open| a_name(open + 1) && a_name(open + 3)) {
        let part = part.or(a_name(i).then_some(i));
        let part = part.trim_start_matches(['(', '{', '⦃', '[', ' ']);
        let part = |it: &crate::elab::error::PartOfTheGoal| part_json(it, span);
        let part_end = |k: usize| match opens(k) {
        let parted = levels
        let piece = &pieces[k].0;
        let pieces = ["(", ")", "{", "]", "x", ","];
        let place = at(o.span);
        let place = |at: u32| {
        let plain = Waits {
        let probe = (self.probe.iter()).flat_map(|p| p.error.iter().chain(&p.unchecked));
        let prose: Make = |text| Part::Unsorted(format!("so {text}"));
        let quotable = !shown.contains('`') && !shown.ends_with(antt_text::print::CUT_MARKER);
        let quotable = (however_long || text.len() <= UNLIKE_CAP)
        let quoted: Vec<String> = (names.iter())
        let reaches = |at: &usize| self.bound[*at].is_some_and(|bound| from < bound.scope.1);
        let record = |r: &RecordInScope| {
        let refusal = format!(
        let remarks: Vec<String> = (0..8)
        let rest = &line[at..];
        let rest = &text[at..];
        let rest = text.quote(at, text.len(), DIFFERENCE_CAP);
        let room = BY_SHAPE.width.saturating_sub(note.len());
        let room = super::LINE - short.len() - label.len();
        let room = TextRoom::default();
        let root = crate::names::shown(&self.root);
        let s = summary(&msg);
        let said = "?2 stands for `f x`, which waits: fill the hole (another note on ?2 marks the place). Until then …";
        let said = "?2 stands for `f x`, which waits: fill the hole in the header of a `mod _` round this declaration. Until then …";
        let said = told(
        let said = told("(c 1 0 …[not reached]", "(c 0 0 0 1)");
        let said = told("(f a) {0} c", "(f b) {?ℓ2} c");
        let said = told("alpha", "beta");
        let said = told("{0, κ} (f a) c", "{1, ?ℓ1} (f b) c");
        let said = told("{0} {A = ℕ} (f a) c", "{?ℓ2} {A = ℕ} (f b) c");
        let said = told(longer, short);
        let said = told(nearly.trim_end(), longer);
        let said = told(short, longer);
        let said = waiting_note_text(2, "`f x`", "which does NOT have the type expected here.");
        let said = where_they_differ(
        let same = Shown::pair("f x".into(), "f x".into());
        let second = second.expect("the place is in the declaration");
        let second = waited_for_text(12, "this `_`");
        let sentence = format!("expected type `{}`, but this has type `B`", "a".repeat(250));
        let short = "`simp` made 2 round(s) and never applied `f`. It may go.";
        let short = "expected type `Toks`, but this has type `Lft`".to_string();
        let short = Message::from(crate::m![
        let short = super::aux_json(&aux(
        let short = |c: &&ConstraintRef| {
        let shown = abridged(part);
        let shown = antt_syntax::part(part);
        let shown = side.goal.as_ref()?;
        let shown: usize = lines.iter().map(|line| line.trim().len()).sum();
        let shown: Vec<String> = (c.names.iter().take(COVERED_SHOWN))
        let shown: Vec<String> = (texts.iter().take(WAITING_SHOWN))
        let shows = |text: &Option<Shown>| text.as_ref().is_some_and(|it| marks_in(&it.glued).form);
        let silent = TextRoom {
        let so = (first.constraints.iter().find(short)).map_or(String::new(), |c| {
        let so = if others.is_empty() { so } else { "" };
        let so_far = match cut {
        let so_named = (decls.iter()).any(|d| d.name == self.root && Cascade::holds(d));
        let Some(at) = self.made_from.iter().position(|u| u.declares == declares) else {
        let Some(at) = self.made_from.iter().position(|u| u.declares == declares) else {
        let Some(cause) = d.depends_on_unadmitted.first() else {
        let Some(left) = left.checked_sub(1) else {
        let Some(whole) = src.get(start..end) else {
        let spans: Vec<&str> = m3.split('`').collect();
        let src = "ab\ncd\n";
        let start = operators.iter().rev().find(|at| **at < i);
        let starts: Vec<&str> = text.lines().map(|l| &l[..l.len().min(9)]).collect();
        let stopped = format!(
        let stopped = format!("?0 (suc (suc {}", antt_text::print::CUT_MARKER);
        let stopped = Shown::text(format!("suc (suc {}", antt_text::print::CUT_MARKER));
        let stops = format!(
        let symbol = part.split(' ').find(|word| {
        let symbol = symbol.filter(|word| !word.contains([')', '}', '⦄', ']']));
        let taken = |label: &String| antt_text::show::is_lent_behind(lent, &self.variable, label);
        let taken_from = |at: usize| {
        let term = format!("P \"{long} `, ` or `: ` and `a — b; c. d` {long}\"");
        let text = (text.strip_suffix(antt_text::show::NOT_REACHED)).map_or(text, str::trim_end);
        let text = antt_text::quoted::extent(&rest[at..]).filter(|_| quoted);
        let text = elide_middle_at(&one_line(&src[start..end]), 60, 20);
        let text = format!("\"a ` {}\"", words(90));
        let text = shown.normal.as_ref().unwrap_or(&shown.glued);
        let text = spelled(part).map_or_else(|| antt_syntax::part(part), Into::into);
        let text = super::obligation_text(&o);
        let texts = [
        let there = (l < q.len()).then(|| q.at(l))?;
        let through = match w.through.is_empty() {
        let to = (k..end).find(|at| p.at(*at) == ",").unwrap_or(end);
        let token = |i: usize| token_at(text, spans[i]);
        let told = |e: &Entry| shows(&e.ty) || (e.holds_a_form() && !e.value_is_spare);
        let told = |x: &str, y: &str| {
        let told = |x: &str, y: &str| {
        let told = |x: &str, y: &str| {
        let told = |x: &str, y: &str| {
        let told = |x: &str, y: &str| {
        let tried = self.constraints.iter().flat_map(|c| [&c.lhs, &c.rhs]);
        let tried = text.lines().last().expect("a line");
        let ty = format!("expected `{}ℕ` but this is `zero`", "ℕ → ".repeat(20_000));
        let types = std::iter::once(&self.ty).chain(self.decided_by.iter().map(|e| &e.slot_type));
        let under = |text: &str| format!("(y : A) → {text}");
        let unfolded = format!("(List ℕ × {})", "x".repeat(super::LINE));
        let unfolded = Shown::pair("f x".into(), "y".repeat(GOAL_CAP + 1));
        let upto = |close: char| Some(near.find(close)? + close.len_utf8());
        let users: Vec<_> = (checked.decls.iter())
        let waits = |in_the_header| Waits {
        let Waits { n, at, said, place } = self;
        let walked: Vec<DeclKind> =
        let warnings: Vec<_> = (NoteKind::ALL.into_iter())
        let what = not_determined_text(o);
        let whole = (wide.0, wide.2) == (0, 0) && (wide.1, wide.3) == ends;
        let whole = a.mounted.as_ref().unwrap_or(&a.definition);
        let whole = axiom.whole_name();
        let whole = match c {
        let whole = Shown::text("ℕ → ℕ");
        let whole = text;
        let whose = if so_named { "another module's " } else { "" };
        let why = match decls.iter().find(cause).map(|r| r.status) {
        let why = missing.join("; ");
        let wide = "→".repeat(WHOLE_IN_TEXT);
        let wide = (start_a, a.group_end(i), start_b, b.group_end(j));
        let wide = format!(
        let wide = is_too_wide(self.value.as_ref(), around_a_value(self));
        let wide = Message::from(crate::m!["∷".repeat(100), " — a reason"]);
        let widened = widen && !whole && !only(narrow.1, narrow.3) && only(wide.1, wide.3);
        let with_a_clause = Message::from(crate::m![
        let with_a_silent_clause = Message::from(crate::m![
        let with_both = Message::from(crate::m![
        let with_the_printed = message(format!("{CLAUSE}; {computed}"), &short);
        let words = "w ".repeat(60);
        let words = crate::message::antt_syntax::message(message);
        let words = format!("expected `{term}` here");
        let words = w[head - before.min(head)..w.len() - tail + after.min(tail)].join(" ");
        let words = words.trim_end();
        let words = words.trim_end_matches('.');
        let words = |n| vec!["word"; n].join(" ");
        let written = |place: &Place| format!("<{}>", place.at().start);
        let written = |s: &str| {
        lhs: short(&c.lhs),
        LIKE_A_CONSTRUCTOR_NOTE,
        LIKE_A_DEFINITION_NOTE,
        line.names.dedup();
        line.names.sort();
        lines => format!("\n{:columns$}({})", "", to_paste(&lines)),
        lines if lines.is_empty() => String::new(),
        lines.extend(filled(&format!("  {line}")).lines().map(str::to_string));
        lines: LINES_OF_AN_ASIDE,
        listed,
        listed: Vec<&'a antt_text::show::Term>,
        long.add_aside("(an aside)");
        long.advise("or use a lemma");
        many.constraints = ["a", "a", "b", "a", "c", "d", "e", "b"]
        match &a.declared_as {
        match (c, opened) {
        match (halves(&clause(false)), halves(&clause(true))) {
        match (named(&a, k), named(&b, l)) {
        match a.parts(part_a, group_a) == b.parts(part_b, group_b) {
        match beside + left.len() <= LINE {
        match c {
        match c {
        match c {
        match c.rooted {
        match clause_in_front(rest) {
        match datum.data() {
        match end < self.group_end(i) {
        match from < to {
        match h.under_what_is_shown {
        match its_fields_follow && line.len() > BY_SHAPE.width {
        match line.len() > BY_SHAPE.width {
        match line.len() > room {
        match lines.iter_mut().find(|(first, _)| one_edit(first, blank)) {
        match matter.by_a_tactic() {
        match message.since() {
        match out.iter_mut().find(|c| c.root == root) {
        match part {
        match part {
        match rest.find('`') {
        match rest.find('`') {
        match said
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.opens(i) {
        match text {
        match token(i) {
        match token(i) {
        match token(i) {
        matches!(self.at(i), "(" | "{" | "[")
        matches!(self.at(i), ")" | "}" | "]")
        matches!(self.at(i), "," | ";")
        matter: &crate::matter::Matter,
        max_indent: 0,
        max_levels: 0,
        message: &crate::message::Message,
        message_json(
        message_json(&mut long, &msg, Some(&long_ty), Some("Bool"));
        message_json(&mut o, &just_over, None, None);
        message_json(&mut three, &msg3, Some(&t3), Some(&t2));
        Met::Abstract { name } => reaches(
        Met::Assumed { name } => reaches(
        Met::NotAbstract => format!(
        Met::OpenedOutside { by } => format!(
        Met::Symbol { name } => reaches(
        metavariables_shown(text, &mut shown);
        metavariables_shown, metavariables_shown_within, note_kind, summary, waited_for_text,
        metavariables_shown_within(
        module.strip_suffix('.').filter(|m| !m.is_empty())
        modules: impl IntoIterator<Item = (String, String)>,
        more => (
        more => format!(" and {more} more"),
        mut into: serde_json::Map<String, Value>,
        n
        n => format!(", in {n} places"),
        n => format!("the last of {n} trial runs"),
        named.join(", ")
        names => format!(", beneath the binders `{names}`,"),
        names.iter().map(|name| &**name).collect()
        names.retain(|name| a_print_names(&rest, name));
        names.retain(|name| a_print_names(half, name));
        names: line.names.iter().filter(shown).cloned().collect(),
        names: Vec<LineName>,
        NativeLaws::OfItsModule => {
        NativeLaws::OfTheNumbers => {
        NativeLaws::UnaryClauses => {
        Node::CofTop
        None => "",
        None => format!(
        None => format!("`{}`", crate::names::shown(name)),
        None => format!("That run had {} unfolded too.", all(&h.added)),
        None => format!("This file cannot write `{near}`"),
        None => format!("{face} ↦ …"),
        None => in_text(&s.glued, room).into_owned(),
        None => json!({"glued": s.glued}),
        None => unmasked(to_paste.into_iter().map(str::to_string).collect()),
        None => Value::Null,
        None => {
        None => {
        None if lists_them => {
        Note {
        NoteKind::ALL.into_iter().find(|kind| kind.key() == key)
        NoteKind::CasesNotChecked,
        NoteKind::ElimOnATerm,
        NoteKind::ImplicitBinders,
        NoteKind::Internal,
        NoteKind::LargeSolution,
        NoteKind::NeverHolds,
        NoteKind::NotChecked,
        NoteKind::NoTypesRecorded,
        NoteKind::PatternRead,
        NoteKind::ProbeNotJudged,
        NoteKind::SignatureNotAdmitted,
        NoteKind::SolvedLate,
        NoteKind::Tactic,
        NoteKind::TacticChoseData,
        NoteKind::TacticIdleEntry,
        NoteKind::TacticReadByOthers,
        NoteKind::UnfoldingHelp,
        NoteKind::UnfoldsNothing,
        NoteKind::VariableLikeAConstructor,
        NoteKind::WaitedFor,
        NoteKind::WaitingTerm,
        NoteKind::WhichRunIsTold,
        NoteKind::WithItsBlock,
        notes.push(format!(
        notes.push(format!(
        notes.push(format!("{names} cannot be named from this module{so}"));
        o["abridged"] = json!(true);
        o["abridged"] = json!(true);
        o["arena"] = json!(match how {
        o["by_shape"] = json!({
        o["decides"] = (g.decides.iter())
        o["from"] = json!(from);
        o["import_refused"] = import_refused_json(refused);
        o["imports"] = imports.into();
        o["left_blank"] = true.into();
        o["module"] = json!(module);
        o["not_had"] = not_had_json(not_had);
        o["opened"] = json!(g.opened.iter().map(entry).collect::<Vec<_>>());
        o["opened_left_out"] = json!(g.opened_left_out);
        o["parts"] = json!(g.parts.0.iter().map(part).collect::<Vec<_>>());
        o["projections"] = (projections.iter())
        o["records"] = json!(g.records.iter().map(record).collect::<Vec<_>>());
        o["shows"] = (g.shows.iter())
        o["stated"] = json!(stated);
        o["stated_from"] = json!(g.stated_from);
        o["stated_lines"] = json!(lines);
        o["terms"] = terms.into();
        o["terms"] = terms.into();
        o["unfolded_lines"] = json!(lines);
        o["unfolding"] = json!(g.unfolding);
        o["uses"] = g.uses.iter().map(crate::names::use_line).collect();
        o["waiting"] = (g.waiting.iter())
        o[key] = json!(shown);
        of_the_header: Vec<String>,
        one.0, other.0,
        one.1,
        one.1,
        one_form_in(&as_stated, room),
        other.1,
        other.1,
        out
        out += &line[begins[k]..end(k)];
        out += &rest[..at];
        out.push('\n');
        out.push('\n');
        out.push('\n');
        out.push(block);
        out.push(format!("given {}", in_text(phi, room)));
        out.push(format!("unfolding {}", in_text(&names, room)));
        out.push_str("    ");
        out.push_str("  ");
        out.push_str("  note: ");
        out.push_str(&format!(
        out.push_str(&format!(
        out.push_str(&format!("  {line}\n"));
        out.push_str(&format!("  {TO_DECIDE_IT} {}\n", edit_text(&e)));
        out.push_str(&format!("  ⊢ {} : {closed}{why}\n", o.id));
        out.push_str(&format!("\n{:columns$}({line})", ""));
        out.push_str(&line);
        out.push_str(&line);
        out.push_str(&rest[..=open]);
        out.push_str(&rest[..=open]);
        out.push_str(n);
        out_of_scope.retain(|name| is_out_of_scope(name));
        p.cut && !p.not_reached && (past || k > last || (k == last && whole.is_some_and(left_of)))
        parts.push(Part::ToDo(" — do this".to_string()));
        piece: further - margin,
        pieces.extend(prose.next().map(|sentence| (sentence.to_string(), 60)));
        pieces.extend(prose.next().map(|sentence| (sentence.to_string(), 60)));
        Placed::Host(handle) => json!({"file": file, "handle": handle.0}),
        Placed::Nowhere if m.plugin.as_ref().is_some_and(|p| p.built.is_some()) => {
        Placed::Text(_) | Placed::Nowhere => span_json(file, &m.src, lines, &m.handles, s),
        Placed::Written { stretch, bytes } => {
        Printed {
        prose
        prose.as_slice().first(),
        quotable.then(|| elide_middle_at(text, most, end))
        quotable.then(|| Part::AsPrinted(elide_middle_at(&shown, most, end)))
        quoted ^= c == '`';
        quoted ^= c == '`';
        quoted ^= c == '`';
        quoted ^= rest[at..].starts_with('`');
        quoted.join(", ")
        read,
        Related::Abstract { definition } | Related::Guessed { definition } => json!({
        Related::Beneath { binders } => json!({
        Related::Clause { at } => json!({
        Related::Decided { placeholder, by } => json!({
        Related::HeadOf(head) => json!({
        Related::Introduced { name, describe, at } => json!({
        Related::NotInScope { name } => json!({
        Related::PartLeft(part) => json!({
        Related::PartOfTheGoal(part) => part_json(part, span),
        Related::Pattern { at } => json!({
        Related::RefusedAt {
        Related::Unlike { sides, places } => json!({
        renamed.come_to(i);
        rest = &rest[end..];
        rest = &rest[open + 1..];
        rest = &rest[open + 1..];
        return (s, false);
        return (s, true);
        return format!(
        return format!(
        return format!("{lead}{so_far} two {what} are identical{names}: ");
        return in_text(text, room);
        return json!({"file": file, "handle": handles.get(k as usize).map(|h| h.0)});
        return match dropped(end) {
        return message.to_string();
        return None;
        return None;
        return None;
        return None;
        return None;
        return one_form_in(e, room);
        return s.to_string();
        return Some(format!("{COMPUTED} {is} one is `{normal}`"));
        return String::new();
        return String::new();
        return String::new();
        return String::new();
        return String::new();
        return String::new();
        return String::new();
        return String::new();
        return String::new();
        return text.into();
        return vec![format!("{note}{label}")];
        return Vec::new();
        return whole;
        return;
        return;
        rhs: short(&c.rhs),
        room: std::cell::Cell::new(MATTER_CAP),
        room: std::cell::Cell<usize>,
        self == NoteKind::VariableLikeAConstructor
        self.any = true;
        self.at = i;
        self.at(i).strip_suffix('.').unwrap_or(self.at(i))
        self.bound.push((x, y, scope));
        self.bound[i].filter(|b| !b.label).map(|b| b.scope)
        self.cut = cut;
        self.glued = glued;
        self.groups[i.min(self.len())].0
        self.groups[i.min(self.len())].1
        self.line = format!("unfolding {}", names.join(" "));
        self.of_a_mismatch && self.waits_on_native_operations_alone()
        self.of_the_first.entry(x).or_default().push(k);
        self.of_the_second.entry(y).or_default().push(k);
        self.outcome == HelpOutcome::MayNot && self.shut.iter().all(native)
        self.own_scope = scope;
        self.probe.as_ref().and_then(|p| p.error.as_deref())
        self.projection(&field.labels)
        self.spans.len()
        self.uses = (self.made_from.iter().enumerate())
        self.value = Some(Shown::text(value));
        self.value_is_spare &= wide || !self.holds_a_form();
        self.whole
        self.write();
        self.write();
        self.write();
        sentence = after;
        serde_json::Value::from(whole),
        shaped.fields(&mut |name, datum| {
        shaped: &dyn Shaped,
        shown
        shown
        Shown {
        shown(&w.operation)
        shown.into_sorted().collect()
        shown.join(", ")
        shown.set_normal(normal);
        SHOWN_CAP, SPAN_CAP, SUMMARY_CAP, WaitedFor, Waits, abridged, advice_json, message_json,
        shut += &format!(
        shut += &format!(
        shut += &format!(
        shut += &format!(
        shut += &format!(
        Some("implicit-binders")
        Some("internal")
        Some("large-solution")
        Some("probe-not-judged")
        Some("solved-late")
        Some("tactic-chose-data")
        Some("tactic-read-by-others")
        Some("variable-like-a-constructor")
        Some(())
        Some((from, to))
        Some((head.to_string(), rest.split_once(" bytes]…")?.1.to_string()))
        Some(_) => " until the line is written",
        Some(_) => (UNDER_A_COMPUTED_FORM, (": ".len(), note)),
        Some(_) if !c.spelling.contains('.') => format!(
        Some(all) => Some(lines_needed(all, lines.iter().map(String::as_str)))
        Some(Bound {
        Some(bound.find(|(_, y)| *y == there).map_or(there, |(x, _)| x))
        Some(dot) if dot > 0 && dot + 1 < word.len() && !word.starts_with('"') => {
        Some(if widened { wide } else { narrow })
        Some(it) => format!("the first line of `{}`", crate::names::shown(it)),
        Some(line) => format!("That run had the line `{line}` under its signature."),
        Some(lines) => format!(
        Some(n) => format!(
        Some(n) => json!({"glued": s.glued, "normal": n}),
        Some(PartsAtAHole::default())
        Some(said) if nx.len() + ny.len() >= DIFFERENCE_WORTH_SAYING && !a_text => said.to_string(),
        Some(t) => format!("{face} ↦ {}", in_text(&t.glued, room)),
        Some(through) => format!(
        Some(v) => json!({
        Some(written) => format!("To match `{near}`, write `{written}`"),
        span,
        span: &'a dyn Fn(Span) -> Value,
        std::iter::once(&self.glued).chain(&self.normal)
        Stuck::Deferred => "no solver decides it".into(),
        Stuck::FlexFlex => "both sides are undetermined".into(),
        Stuck::Hole => "it meets a hole, which is never solved".into(),
        Stuck::LevelNonUnitary => "a level equation only a later solution can decide".into(),
        Stuck::NonLinear => "a variable occurs twice among the metavariable's arguments".into(),
        Stuck::NonPatternSpine => {
        Stuck::NotInvertible => {
        Stuck::Occurs => "the other side mentions the metavariable itself, under something not yet determined".into(),
        Stuck::OccursUnread => "the other side mentions the metavariable itself, but only where the comparison does not look, or may yet turn out not to (beneath a position whose type has one element or is not yet known to have more, or in a native call that has not computed yet), so this neither determines the metavariable nor rules it out".into(),
        Stuck::PruneIllTyped => {
        Stuck::Scope => "the other side mentions a variable the metavariable may not use, under something not yet determined".into(),
        Stuck::ScopeUnread => "the other side mentions a variable the metavariable may not use, but only where the comparison does not look, or may yet turn out not to (beneath a position whose type has one element or is not yet known to have more, in a cofibration whose truth does not depend on it, or in a native call that has not computed yet), so this neither determines the metavariable nor rules it out".into(),
        Stuck::StuckElimination => "one side cannot compute until a metavariable is solved".into(),
        Stuck::TermWaits => "it waits for a term that is itself not yet known to have the type expected of it".into(),
        Stuck::TypeNotKnown => "the type the two sides are compared at is not yet determined".into(),
        Stuck::UnderFace(_) => "it holds only on a face (a condition like `i = 0`), which does not determine the metavariable elsewhere".into(),
        Stuck::UnfoldedSince => "it holds inside an `unfold … in`, where more is unfolded than where the metavariable stands, so it does not determine it".into(),
        t.len()
        tail += 1;
        term.node(term.root()),
        terms.extend(
        TextRoom {
        texts
        Then::Argument { term, call } => {
        Then::Field(label) => json!({"field": label}),
        ticked(variables)
        to_do.is_empty(),
        token => token,
        token_at(self.text, self.spans[i])
        told.push(self);
        true
        true => ", so this text does not paste back",
        true => "differ only",
        true => "in its binder's brackets",
        true => (
        true => [SHORTER_PART_CAP, DIFFERENCE_CAP],
        true => format!("{text}  {computed}"),
        true => line.to_string(),
        true => line.to_string(),
        true => line_filled(line),
        true => may_do.extend(advised.map(|advice| (advice, usize::MAX))),
        true => q.clone(),
        true => sentences(&sentence[..opens])[0],
        true => side.to_string(),
        true => String::new(),
        true => t.glued.len(),
        true => UNDER_A_COMPUTED_FORM,
        true => {
        true,
        ty: Some(Shown::text(stated.clone())),
        ty_lines: None,
        type Make = fn(String) -> Part;
        typed if typed.contains(" : ") => format!(", beneath `{typed}`,"),
        use crate::message::Message;
        use crate::message::Part;
        use crate::message::{Message, Part};
        use crate::message::{Message, Part};
        use crate::message::{Message, Part};
        use crate::message::{Message, Part};
        use crate::message::{Message, Part};
        use crate::message::{Message, Part};
        use crate::message::{Message, Place};
        use crate::names::shown;
        use crate::session::Status;
        use super::DeclKind;
        use super::OriginKind as K;
        use super::{
        use super::{
        use super::{GOAL_CAP, Shown, shown_json};
        use super::{GOAL_CAP, Shown, TextRoom, WHOLE_IN_TEXT, in_text, shown_text};
        use super::{HelpOutcome, UnfoldingHelp};
        use super::{Note, NoteKind};
        w.extension,
        Waiting { site, text }
        WAITING_MORE.0
        WAITING_MORE.1
        waiting_more_text, waiting_note, waiting_note_text, where_they_differ,
        walk.spend(EACH);
        walk: &Walk<'_>,
        walk: &Walk<'_>,
        what,
        while at < end {
        while at < end {
        while at < i.min(end) {
        while binders < first {
        while from < to {
        while let Some(&(j, d)) = chars.peek() {
        while let Some(&earlier) = skipped.get(root).filter(|at| **at < before)
        while let Some((clause, after)) = Some(rest)
        while let Some((x, y, _)) = self.bound.pop_if(|(_, _, (_, end))| *end <= i) {
        while self.group_start(i) > 0 {
        WhyNot::AtALimit { limit, words, .. } => {
        WhyNot::AtTheTop {
        WhyNot::Cycle { words, on, .. } => {
        WhyNot::NeitherChildNorName {
        WhyNot::NoChildToGiveSyntax { parent, child }
        WhyNot::NoPlugin { root } => o["root"] = json!(root),
        WhyNot::NoSuchBeginning {
        WhyNot::NoSuchName { name, .. } => o["name"] = json!(name),
        WhyNot::NotUsable { why: words } | WhyNot::InWords { words, .. } => {
        WhyNot::Private {
        WhyNot::Stopped { by, bottom, .. } => {
        width: end(k) - begins[k],
        width: LATER_LINE,
        with
        with.write();
        words(format!("` ({}) and `", one.0)),
        words(format!("` ({}) and the other has `", one.0)),
        words(format!("` ({})", other.0))
        words(format!("` ({}){times}", other.0))
        words(format!("{COMPUTED} two {what} are `")),
        words(format!("{COMPUTED} two {what} differ only where one has `")),
        words.contains(name)
        {
        {
        {
        {
        {
        {
        {
        {
        {
        | WhyNot::NoSuchChild {
        | WhyNot::NotPassedOn { parent, child, .. } => {
        |lines| lines.join("\n  ").into(),
        |p: &Printed<'_>, (from, to): (usize, usize)| (from..to).any(|k| p.at(k).starts_with("?ℓ"));
        |p: &Printed<'_>, k: usize| k < p.len() && !(p.cut && k >= p.last_before_the_cut);
        || ((alike(AS_PRINTED) || alike_as_quoted) && !message.contains(COMPUTED))
        || (quoted && one.1.len() + other.1.len() < DIFFERENCE_WORTH_SAYING)
        || at_the_cut_of(&b, j, spelled(&a, i, |x, y| (y, x)));
        || in_text(&ty.glued, room),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } => json!({
        } => {
        } => {
        } => {
        } => {
        } else if !renamed.same(a.name(i), b.name(j)) {
        } else if a.at(i).ends_with('.') != b.at(j).ends_with('.') {
        } else if a.label(i) || b.label(j) {
        } else if let Some(u) = &p.unchecked {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }))
        })),
        })).collect::<Vec<_>>(),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }).collect::<Vec<_>>(),
        }).collect::<Vec<_>>(),
        });
        });
        });
        });
        });
        });
        });
        });
        },
        },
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
        };
        };
        };
        };
        };
    "it met an internal error of antt's, which is a bug in antt and not in the file";
    "more metavariable that is shown for this declaration stands for a term that waits, or waited, in the same way: the one written here.",
    "more metavariables that are shown for this declaration stand for terms that wait, or waited, in the same way. The first of them is written here.",
    "this pattern binds a variable at a type that takes too long to compute: ";
    "this pattern binds a variable spelled like a constructor: ";
    "this pattern binds a variable spelled like a definition: ";
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (!binders.is_empty()).then(|| format!("implicit: {}", shown.join(" ")))
    (!both.is_empty()).then(|| both.join("; "))
    (!crate::message::antt_syntax::holds_what_was_not_reached(term)).then_some(&**term)
    (as_an_aside(BY_SHAPE), (lead, 0))
    (as_an_aside(UNDER_A_COMPUTED_FORM), (lead, 0))
    (behind.iter())
    (by.into_iter())
    (checked.modules.iter())
    (clause.split('`').skip(1).step_by(2).take(2))
    (decls.iter())
    (e.ty.as_ref()?.stated.as_ref()).filter(|stated| lead + stated.len() + tail <= room.width)
    (g.opened.iter().map(opened))
    (g.stated_lines.as_deref()).filter(|_| t.glued.len() <= room.whole)
    (items.name_of(antt_terms::globals::ItemRef::Def(d))).map(|n| n.to_string())
    (lines
    (lines.as_deref()).filter(|_| (text.as_ref()).is_some_and(|t| t.glued.len() <= room.whole))
    (open(a, one) || open(b, other)).then_some((one.1, other.1))
    (s, true)
    (t.normal.as_deref()).filter(|normal| is_whole_within(normal, room.whole - stated))
    (warnings.iter())
    (words_of_a_print(text).map(crate::names::spelled))
    (words_of_a_print(text).map(crate::names::spelled))
    (x != y && (ends(&x).is_none() || ends(&x) != ends(&y))).then(|| {
    (x != y).then(|| antt_syntax::parts(said.as_slice()))
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    ) -> serde_json::Map<String, Value> {
    ) -> Value {
    ) -> WithUseLines {
    ) {
    ) {
    )) || alike(COMPUTED)
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    *room -= keep;
    ..BY_SHAPE
    .any(|it| note.starts_with(it))
    .chain(std::iter::repeat(None));
    .collect()
    .filter(|part| listed_as_a_term(part).is_some())
    .into()
    .iter()
    .map(Some)
    .min(most);
    // ("It reads back, or says that it does not")
    // ("this refusal" is the one that the note stands under: the run's own refusal, where it is quoted, comes after these words)
    // (`get_mut`, not `o["terms"]`: to index a key that is not there, for writing, puts it there, as `null`. The key is left out where nothing is listed)
    // (a clause that a comma opens is closed by one before the verb)
    // (A display is made to fit what `antt check` shows: [`BY_SHAPE`]. In a host's smaller room it is not shown: cut, it would be no display of the type's shape.)
    // (A display that leaves something out, or does not fit, gives way to the computed form on one line, if that leaves nothing out and fits. The line stands where the
    // (A formula cannot stand where a term stands, `{! i = 0 !}` does not parse, so whoever pastes the entry is told. It is read off the term's root: a
    // (a hint that may not bear does not lead: with nothing before it, the sentence goes first)
    // (A line, `(i. A)`, stands only as an argument of `coe` and its kin: `{! (i. A) !}` does not parse.)
    // (a module loaded from its artifact has no reports: no pass over the table for it)
    // (a name with a backtick in it would unpair the clause's quotes, which [`own_sentence`] counts)
    // (a note's first clause: what follows that is advice about a goal)
    // (a projection too stands after what it takes from, so `(g a).0` and `(f a b)` agree up to `(`: quote the outermost brackets whose projections differ)
    // (a sentence quotes in backticks, and a name may hold one)
    // (a text may come cut already: at a literal that is too long to be written)
    // (a text that [`capped`] has cut is longer than the cap, by its marker)
    // (a text that its printer stopped holds the first [`GOAL_CAP`] bytes of a longer one)
    // (a whole name: the keyword where something nearer hides its first segment, then its module's name, then its own as a text writes it)
    // (absent where no `open` line is in force)
    // (absent where no blank belongs to the hole)
    // (absent where no other hole is shown)
    // (absent where nothing waits for the hole)
    // (absent where the goal is printed on one line)
    // (absent where the text binds no record)
    // (absent where the text unfolds nothing)
    // (absent where there are none)
    // (absent where there are none)
    // (absent where there are none, or they are not known)
    // (after them stand the terms that the data alone hold, which [`matter_json`] lists: no part of the message)
    // (also not worth it when the marker would be longer than what it replaces)
    // (an aside is put after the advice, where there is advice: `Message::add_aside`)
    // (An end of the interval, as in "this tube starts with `a` (at `0`)", pasted as a term would be read as a numeral. A dimension that is a variable has no such key.)
    // (an entry whose type is filled over lines gives several)
    // (An item that is out of reach may have a name all the same, through a module that was not looked in.)
    // (by the type of what an edit asks for, as printed: the first obligation that has such an edit)
    // (Clauses that show nothing give nothing to work from: the sentence comes before them. So it does where none is on the printed sides and it fits its
    // (compared as strings: the end marker can be exactly as long as what it replaces)
    // (CONTENT hashes, which a renamed bound variable does not move: not the table's, which are the cache's)
    // (In operator form a part begins with an operand, `x ⊕ y`. So the first word that holds no letter and no digit and stands in no
    // (in the order of [`terms_within`])
    // (Many readers see the first line alone, and advice alone seldom says what it is about. So the sentence follows it there, if the line has room.)
    // (no bracket, no sign of the syntax, and no reserved word that can stand where a binder could)
    // (nobody can mark a definition of a native extension's module)
    // (not the first: many readers take a refusal's first line alone)
    // (not where a half would be empty, or where the two would read alike once their middles are left out)
    // (nothing is said of a difference at an unsolved `?N`, whatever stands around it)
    // (One long text ends where the other goes on, as an equation against a pair that begins with it. Quoted without their middles the two can read alike.)
    // (one string, not terms of the message: a binder's type may name the binders before it, so it cannot be pasted alone)
    // (one that a line holds goes before a clause that no line holds)
    // (only the names that a half shows: its middle may be left out)
    // (said where a run that was not admitted has no line to show)
    // (the clause that begins with `lead` says that the two texts agree as far as they are printed)
    // (the count is of the MESSAGE beyond what is shown: the rest of this line as written, and
    // (the entry holds the name itself; here it is written)
    // (the later ones, by the first one and by their place)
    // (the level around the position: from the brace or the comma before it up to the comma or the brace after it. Not in a named argument, `{A = ℕ}`, nor in a binder, `{A : Type 0} →`, and not under
    // (the list is made from a refusal before the next run is made: the last run's own only where that was refused too)
    // (the place is the first side's: the other may spell its bound names differently)
    // (The printer cuts by bytes, and `{0}` and `{?ℓ2}` differ in length, as two names of one bound variable can: past such a place two texts that agree are cut at unlike places.
    // (the remark stays whole, and what stands before it gives way)
    // (the text is what there is to tell, unless the other side begins alike and holds a text too)
    // (The two agree as far as one of them was written out. That is no difference, and how far it is says nothing either.)
    // (The word is that at which the first difference begins. The operator is looked for in the halves as they are told, which may have been
    // (the words that stand in for a term that was not written out are no print of it)
    // (Two implicit arguments as printed are often two spellings of one term. So a later difference outside them is told, if there is one.)
    // (two that read alike but for how many bytes their middles had tell nothing)
    // (Two that read alike with both cut as the longer is tell nothing. One of them whole beside the other's mark would hide the place on one side; the clause said instead
    // (What is cut is of no more use in lines. Nor is what would take more lines than an aside may.)
    // (what no line may name anyway is shown by the name that it was declared by)
    // (what the data hold and the words do not show goes after the message's own terms, into what they have left of the list's room)
    // (What the run came to is the note's first sentence, a short one, and how the run was made the next. So each begins a line where the note is printed
    // (where no line can be shown: what was unfolded, unless the outcome's own sentences list it)
    // (where nothing computes, the display is of the type as it is stated)
    // (where the text was cut, the `use` lines name only what it still shows)
    // `b…`" rather than the head of `a` alone)
    // A computed form is shown in place of the two others: the stated type is cut short under a display, and the normal form is not shown. One that is not shown whole
    // A λ's binders run to the full stop. A binder with its type is told by its bracket, below. What stands in the brackets is read by itself, and the run goes on behind them.
    // An operator stands after its first operand, so `e (lf a) && e (lf b)` and `e (nd (lf a) (lf b))` agree up to `e (`, past the place at which the
    // brackets of the level's own)
    // cofibration that is a bare variable has no such key.)
    // display would, with the stated type cut short under it.)
    // does not paste back, and takes the place of neither.
    // each as the declaration's line can write it, and by its whole name; by its whole name alone where antt knows no way to write it
    // every later line)
    // every quoted term kept short, so the sentence around the terms survives ("`a…` versus
    // How far an `elim e as P [` has been read at each level of brackets: nothing of it, the `elim`, the `as`. So an `elim`'s cases are told from a system.
    // how the added names are written, and what nothing has tested
    // how the two parts that a clause quotes begin, or the two texts where it quotes none: if
    // in lines, however long the `unfolding` line is.)
    // inner bracket counts too: unfolding may change the operator and leave the operand.)
    // line, but for a clause that says all that differs between the computed sides, whole on its line.)
    // One cap for them all.
    // points at it.)
    // So there the comparison is over where it comes to either cut, or to a last token that can be what the cut left of the other text's token, as this text spells that.)
    // terms part. So the halves go by the operators where there are any. The rule: docs/elaborator/s7 §7.2.
    // The pieces, each with how long a span must be to end its line.
    // unfolding leaves that unchanged, the quoted sides already show what was compared there
    // what cannot be added: what this module may not unfold, and what no line can name
    // where each word begins, and for a word that opens a quote the word that closes it
    // widened. A quoted side has `x ≡ y` where its normal form has `Path A x y`, so only the one is widened: by the halves as told alone, computing
    // would seem to have changed how they begin.)
    ///
    /// ([`Asked::written_as`]). `None`: no run was made, or antt knows no name for something that was added (its `written_as` is
    /// ([`crate::session::print_modules`]). A line of the print says what is left out, and no verdict moves. Also the reading of the print by the scope
    /// ([`READS_THE_SAME`]). Last, that the normal form has another module's private field
    /// ([`waited_for_text`]). Of that place the first note says that another note marks it. A place in the header of a `mod _` round the
    /// (`after` names every variant in a `match`, so a kind added to the enum stops this test
    /// (`went_by` in `elab/forms/mod.rs`), another such note is cut to its first sentence: one open blank gives a note to every call below it.
    /// (at a hole, of a line that is too wide or that the declaration's own text binds, it may be computed. [`Shown::stated`] then has it as stated.)
    /// 900 both lose their middles, the shorter at 400.
    /// [`DATA_CAP`]
    /// [`Goal::computed`] laid out by the shape of the type's proofs, in the room of [`BY_SHAPE`]. It is made of the
    /// [`goal_type_text`].
    /// [`LINES_OF_AN_ASIDE`]. `None` elsewhere, and where the text cannot be filled whole
    /// [`Self::name`], or the variable at its head if it is a chain, `x.f`.
    /// [`super::DeclKind::ALL`] lists every kind, each once, and a kind reads back from its name.
    /// [`UnfoldingHelp::as_declared`].)
    /// [`Waits::noted`], each as its place and its words.
    /// [`where_they_differ`] case by case. `{H}` and `{L}` stand for long names, which make a text
    /// [`WHOLE_IN_TEXT`], and `antt report`.
    /// [`WholeTypes::limit`]
    /// [`WholeTypes::room`]
    /// `<declaration>/?<k>`. `k` is the hole's number: its rank by its place among the holes of the text of its top-level group, under which a term shows it too.
    /// `?2 i n` reads back as a blank and `?vc i n` would not. This says which hole that is. As data, so that a place moves with its text
    /// `?3`, `?ℓ1`
    /// `[φ] →` hypothesis, in a branch of an enclosing split)
    /// `_`
    /// `antt check` labels it `warning:` and not `note:`.
    /// `declares`, or the header has a name for `passer`.
    /// `def`, `data` or `record`
    /// `DoNotUnfold` as `do-not-unfold`. (`tools/codes-page/codes.py` has a twin of it, by which the catalog names a form: change the two together.)
    /// `glued` and `normal` as printed, each capped; `normal` is dropped when it then equals
    /// `glued`.
    /// `goal.glued`, the type as it is stated, filled over lines in the room of [`UNDER_A_COMPUTED_FORM`]: the same text with line breaks in it. For a goal whose stated type stands
    /// `goal.normal` filled over lines in the same room, where `antt check` may show it and it is too wide for a line. With no computed form it takes no more than
    /// `goal`'s texts are; `…` stands for what was not reached within the display's steps. `None` where it reads as `goal.glued`, where it
    /// `in_scope` is false), or `_`
    /// `laid`, for a goal of which `is_out_of_scope` tells whether the variable that it shows by a name is out of scope there.
    /// `matter`, which is `message`'s, with what was added and how the words stand to it: the error's own, or that of a message which it holds.
    /// `modules`: each module that declares something, with the name that it gets.
    /// `mutual` block are ONE kernel item with one hash, which other declarations' `depends_on`
    /// `None`), or a name of the text's own line could not be read off the text
    /// `term.glued` filled over lines of [`UNDER_A_COMPUTED_FORM`]'s width, if it is too wide for a line behind the face and takes no more than [`LINES_OF_AN_ASIDE`]
    /// `term` is not the computed value but the function's own call at the face, `g (n2 (n1 t))`, whose value it is: the value names a variable that no text can write, so it could not be pasted
    /// `ty.glued` filled over lines: the same text with line breaks in it. Beside no value: in [`BY_SHAPE`]'s room, the first line behind the name, for a hypothesis whose line
    /// `universe`, `one-element`, `cutting`, `writing-out`, `retrying` or `reading-back`
    /// `value.glued` filled over lines likewise, if it is too wide for a line behind the name and takes no more than [`LINES_OF_AN_ASIDE`]
    /// `vc.Exec.unset`, which the session has held to that module's table, or a path through a module that passes its module on. `None`: antt knows no such
    /// `Vec` or a `Box`. So the walk has fuel, and its depth is bounded whatever is declared.)
    /// `x` and `y` are bound at the same place, and are in scope from the first position of `scope` and before the second.
    /// a `ruleset`: a name for a list of lemmas
    /// A backtick in a quoted text that a message or a note quotes ends no span, so nothing of the text is taken for punctuation.
    /// a cofibration variable `φ : 𝔽`
    /// a constituent (parameter or index) of the data type a type metavariable was refined to
    /// a constituent (parameter or index) of the type a constructor of one data type stated for
    /// A constraint made in the top branch: its two sides as printed, each capped ([`cap`]), `cut`
    /// a defined variable `x ≔ v : A`: a `let`, or an index that a match has solved
    /// a definition of a `where` block lifted to the top level (matches §20.6)
    /// a definition's body hash; `None` for one admitted by its signature alone, and for a data
    /// a definition's interface hash (its level arity and type); a data or record declaration's
    /// a dimension variable `i : 𝕀`
    /// a face of the metavariable's own cube does not determine its interior
    /// A fault of antt's own, which the verdict may not show. A gate can fail on it. Its words begin with [`INTERNAL_NOTE`].
    /// A hint that may not bear on the refusal does not lead. It follows what is known: what to do, and where the two sides differ. With neither, it
    /// A hole that is reported once for each branch of a disjunction has `f/?2.0`, `f/?2.1`. Set when the group's admission ends, empty until then
    /// A level that is not solved yet, against another level, is passed over: the next difference is told, as the first and never as the only one. Two whole texts that differ in
    /// a limit stopped the run that had met this hole, the declaration's own or one that judged a probe around the hole, and the goal is reported as it
    /// a line for each thing that a proof supplies or is given, or several, if one would be too wide
    /// A message that fits its line is as it is. Whether it fits goes by bytes, as `cut -c` does, and counts what the caller writes around it.
    /// A module is named by one `use` line, though it may stand for several that declare something.
    /// A name on an `unfolding` line, or in an `unfold … in`, that unfolds nothing there.
    /// A note that fits its line is as it is, counting what the caller writes before it and its label. Of any other, each sentence begins a line, and
    /// A note's `kind` in `antt report`, for the ten kinds that have one there; [`note_kind`] says what each is for. `None` for the others: the report gives
    /// A pair as a text: long halves lose their middles; a half that cannot be quoted, or two that then read alike, give nothing.
    /// A pattern binds a variable that is spelled like a constructor of the type matched, or like a definition that may have been meant; or the type takes too long to compute, so that antt cannot tell. The one kind that is a warning.
    /// A place is written as the caller writes it, in what was found and in the advice, whether the message fits one line or not.
    /// A refusal that a note quotes after a colon has its clauses on lines of their own, the first with the words that lead up to it. In the first sentence
    /// a remark the text shows after the line: "not in scope", the `elim` scrutinee's
    /// a run of the declaration itself: the first, the second for a refusal's words, each run that judges a probe, and the telling of what they found.
    /// A sentence of a note that does not fit its line is broken after a long span, as a refusal's is. What closes the words before it stays with them, and
    /// A sentence of a note that does not fit its line is taken apart at each dash and semicolon outside backticks and brackets, and the label ends the last
    /// A sentence that does not fit keeps its place. So does one behind a clause on the printed sides, and one behind a clause that says all that
    /// A shown term with no distinct normal form (text the elaborator wrote itself, a sort).
    /// A shown text says when it is not the whole of what would print: cut here at the cap, or
    /// a side kept here is not the whole of what would print (the report's `"abridged": true`)
    /// a signature with its clauses
    /// a spine variable occurs twice
    /// A tactic has found a term of a type that is plainly data, of which another term would mean something else.
    /// A tactic has made no use of an entry of its list.
    /// A tactic stands in a signature, an `abbrev` or an `unfoldable` definition, so others read the term that it found.
    /// a text kept here is not the whole of what would print: the printer stopped it or [`cap`]
    /// A text of at most so many bytes is shown whole. Meant to be [`WHOLE_IN_TEXT`] or more. Where no text of a record is longer than that, a text may leave out an implicit
    /// a text of it has `_` for the constant of an `unfold … in`
    /// A text that ends where the other goes on is told so, with what follows: a pair against its first equation begins and can end as that does.
    /// a token with no letter and no digit that stands between two parts of the group. Not a name in prefix form, `◌+◌`; not a string; not a hole or a mark that
    /// a trial run of the unfolding help ([`UnfoldingHelp`]), whatever in it stopped but the check of what was filled in
    /// A value that shows the constant of an `unfold … in` is to be shown, if it fits a line.
    /// a variable of an ordinary type
    /// a variable out of scope, or the metavariable itself, only where the comparison does not look
    /// A wide line is broken at spaces, and nothing else of it moves. What is quoted stays on one line if it fits one; a mark and a quoted text are not broken.
    /// added to the enum stops this test compiling until it has a place here, and then fails it until `from_name` knows it.)
    /// Adds the normal form to a `Shown` that has none yet: capped, and left out when it then
    /// Adds this note to `told`, unless `told` has it already: a text may be read more than once. If `told` holds a whole note that a tactic was called while something was open
    /// An `elim` is on a term and not a variable, so that no pattern takes the term's place in the cases' goals.
    /// An auxiliary entry's texts: a short one is written as it is with no key; a body over the cap
    /// an elimination of the metavariable the unifier does not invert
    /// an elimination or composition that cannot compute until a metavariable is solved
    /// An error that advises has its two parts as keys of their own; one that does not has neither.
    /// an implicit, `con {f = ▢}` for a constructor's field, `head {0, ▢}` (the whole level-argument
    /// an item in a mark of its own, `‹private lib.M.f›`: no text for it was found
    /// An obligation's constraint says when one of its two sides is not the whole of what would
    /// an omitted implicit argument
    /// an omitted implicit argument the signature determines by its result type only (§5.4)
    /// an omitted implicit field of a constructor
    /// an omitted level argument
    /// and names its definition. Where there is one, `with_use_lines` is `None`. The list is empty, and `with_use_lines` stays, where
    /// antt cannot tell whether the hole is all that the declaration lacks. So too under `--allow-holes`, if a limit stopped the kernel's check of the signature
    /// antt ran the declaration more than once: which run's refusal or result is told, and what became of the other, such as the term that a trial run took for a blank. Or a limit cut a run short after its refusal was written.
    /// argument that a variable's own line tells. So in a smaller room the line that tells may be cut, and two texts that differ may read alike.
    /// argument, a system, an `elim`'s cases. There an operator stands in one item, and where the items end is not read here.
    /// arguments in one mark, `‹g..›` ([`crate::session::CheckOptions::folds`])
    /// artifact written with a note on a declaration of that kind would fail the writer's
    /// as [`Entry::name`]
    /// as fit in `most` bytes, but at least one. It begins after the last name in it whose binder it would leave out: a reader of the stretch alone could not tell what
    /// as the file can write it already
    /// at most.
    /// at the kernel's door, or by the kernel's word on its written clauses; a `mutual` block too
    /// back (matches §16.6 (b)). In the JSON such a face has `"term": null` and the text under `"call"`.
    /// beginning. (For the note alone: the report has no key for it.)
    /// Beside a computed form: the modules, by their whole names, whose definitions and types the stated type shows. So a host can tell a type that it made from one that the author wrote
    /// block, the other members' notes say the same and are [`NoteKind::NotChecked`].
    /// boundary, and what is said of its normal form and of its probe. Not its names, and not what is quoted from the source ([`Goal::waiting`]), where `?1` is a written blank.
    /// But for what joins its pieces, `lines` holds the characters of `message`'s one line: nothing is lost, nothing is made up.
    /// by its first sort, an auxiliary of another declaration by its own name, but for a twin, which goes by its `abbrev`'s
    /// checked file, or its file of records, was not read back
    /// checker, under "(module)": then [`crate::print::Printed::read_otherwise`] says so, and the print is whole
    /// cofibration (the hole is not checked; it is listed so that a file with `?` in it never
    /// compared at a type that is itself not yet determined
    /// comparison quadratic in how deep the brackets nest
    /// comparison takes more than linear time.
    /// Comparisons ran for most of the declaration's steps without something that is left to inference: writing it may make the declaration cheaper to check.
    /// compiling until it is given a place here, and then fails it until it is in `ALL`.)
    /// computed at all, being stuck on a variable. Where the normal form reads as the type does, that is said first
    /// computed form and the stated type fits a line, where the computed form is no
    /// computed much as a goal's type is ([`Goal::computed`]), and then with [`Shown::stated`]; else as it is stated
    /// could not be computed, and where it has another module's private field
    /// cut it (the report's `"abridged": true` on this object)
    /// declaration gets no note: the first note says `in the header of a \`mod _\` round this declaration`.
    /// declaration's own, and in that error ([`one_place_apart`]). (For the note alone, likewise.)
    /// definition is marked `unfoldable` and no lower step of the build has left its body out. (A text is held to more: every re-export on the way must say `unfoldable pub use`.)
    /// definition with holes to stand by). A type that the kernel refuses together with its body
    /// differs between the computed sides and fits its line.
    /// do. In a piece that fits, none does.
    /// dot when the file is a module of a project; for a sort of a `mutual` data block, that
    /// Drops all that shows it, and marks it [`Goal::counted`].
    /// Each kind has a key of its own, which reads back as the kind. The ten kinds that `antt report` names have there the names that [`note_kind`] reads off the fixed first
    /// each module out of the file's reach has another to stand for it: one that the file's imports reach and the file can name,
    /// Each part is cut as a message is.
    /// each token's first byte and the byte after its last
    /// elaborated, hole-free and determined
    /// ends its line where what follows would pass the end.
    /// entry for a definition that is `pub` goes on to say whether antt knows of a module that passes it on.
    /// Every kind: what [`DeclKind::from_name`] reads a name back against. A kind added to the enum
    /// Every text of up to `most` of `pieces`, with a blank before each piece.
    /// false if `paths` may lack some: the steps ran out, or the variable's type could not be had here
    /// first opened name. "(module)" where a whole module's
    /// first; a level metavariable solved since to a constant, a level parameter or another open
    /// follows the sentence. Where a trial run has borne it out, it leads. Advice that may not bear is placed likewise.
    /// for `Pruned`/`Projected`/`Refined`, and for the `Level` of a refined part: the
    /// For `{! e !}`: the error's message when `e` does not fit.
    /// for a data declaration, the kernel names of all its sorts in order: the sorts of one
    /// for a hole standing where a cofibration that can never hold would have to: that
    /// for each position, and for the one after the last token: [`Self::group_start`] and [`Self::group_end`]. Made once: looked for anew at each asking, they made the
    /// for each token: where the name that it binds is in scope, if it binds one ([`binders`])
    /// forms: then the form counts whose first token stands nearest, and a `λ`'s run counts last.
    /// found inside an `unfold … in` that the metavariable was made outside of
    /// function type and no product and fits a line of the room or cannot be broken whole, and where the goal's two forms fit on one line of [`ONE_LINE`] bytes
    /// further in than the declaration that they are pasted into, if all that they show can be written there ([`ByShape::pastes_back`])
    /// has either, or else by their spelling.
    /// has tested whether, or how, the host's text can name it
    /// Have the file come by what `declares` declares through `passer`, which passes all of it on under the same names, and
    /// holds another hole or something undetermined
    /// holds no place outside its group.
    /// holes stands with one of them, and a refused declaration lists only what its last horizon before the refusal had set
    /// How deep the walk goes: below that a field is `"…"`. (The declared types stand some eight deep in one another. Nothing holds them to that: a type can hold itself through a
    /// How long a quoted span must be to end its line, in a piece that does not fit: over 20 bytes in a clause, over 60 in prose, and never in what to
    /// how many more fields there are, at the least
    /// how many more there are
    /// How many parts stand from `from` up to `to`.
    /// how many times the declaration was run again
    /// how the note that will stand at `site` names what is there: `this hole`
    /// how the refused declaration's own `unfolding` line can write it: `unset`, `Exec.unset`, or the name that a `use` line gives it
    /// How the scope checker read a word of a pattern or a term, where the author may have meant something else.
    /// If a line shows the constant of an `unfold … in`, the values that hold such a constant stay: they tell where it comes from.
    /// If the token at `i` is a variable bound there, as in `λ x y. t` and `(x : A) → B` ([`binders`]): the position from which it is in scope, and the first position where it no longer is.
    /// implicit `f.@0`, a lifted `where`-function `f.@where.g`, a compiled case), in that order and
    /// is cut there, ends with the count of what is gone, and the entry says so.
    /// it has holes or undetermined metavariables of its own
    /// it is marked `unfoldable`, and a lower step of the build has left its body out (for the note alone)
    /// it met a hole's placeholder, which is never solved
    /// It refuses the declaration only if it came before the verdict, in a run that counts: a body that broke on another thread is checked again
    /// It stands at the place that the term of a [`NoteKind::WaitingTerm`] note waits for.
    /// it stands in the header of a `mod _` round the declaration, and not in the declaration itself
    /// it waits for a term that is itself not yet known to have the type expected of it
    /// item itself and those auxiliaries) mention directly, sorted; a data declaration is named
    /// its end.
    /// its kernel name, which is its whole name: `vc.Exec.unset`
    /// its own what they can do.
    /// Its place and its words: what [`crate::session::DeclReport::notes`] holds of it.
    /// its type printed closed (`(x : A) → B` over its creation context), or `Level`
    /// its type; `None` only for a hypothesis whose type is too large to write out (`note` says so, and the text prints it in place of one)
    /// its value, for a `Def` entry
    /// itself where no type was expected (`head` is the constructor)
    /// kept relative to the group and moves with it, and its words stay as they are. And a count of lines is a count in the text
    /// leave out: why the
    /// leaves unchecked in that run too.)
    /// list) for a level, `▢` in place of the `_` for a placeholder
    /// long enough to get a clause, and `{CUT}` for the printer's mark on a text that it cut.
    /// may unfold. No run had them. Empty also where they are more than [`MOST_LED_TO`].
    /// metavariable it came from
    /// must be added here (a test below stops compiling when the enum gains a variant, and fails
    /// name for what was added once the checking loop has ended, and then makes `line`: the report has no key for it.)
    /// name. That does not mean that the line cannot name it: for one, a spelling whose first segment a declaration of the file takes
    /// name: a record's label, say, or a use of one.) [`Self::same`] asks of each whether it is in scope. Scopes nest, so those that have ended are the last: they are
    /// names by the first; empty for a definition or a record
    /// names of the metavariable's telescope)
    /// neighbor can lie behind another clause's hole, and the place that waits need not be the probe's own clause. Empty where `fits` is false
    /// nested sites hold one another, and a long one is read at its two ends alone.
    /// Never panics on brackets that do not pair or texts that end early: every text of up to three
    /// no declaration: a scope error outside any declaration group
    /// no header of a text was read, as for a host's group: another module's definition is given as it was declared, and nothing
    /// No line and no column is put into words. A note goes into the declaration's record (`crate::incr::reuse`), where its span is
    /// No run was made, and all that the refusal may wait on are operations of native extensions, which nothing outside their own module unfolds. (Something is shut then:
    /// no unifier decides it in this build
    /// nobody was to be shown it ([`crate::session::CheckOptions::shows_goals`]), so it has no type, context or boundary
    /// normal form is not shown (an undetermined metavariable or another hole in the type, the
    /// normal form's step budget or size, a face that could not be
    /// not hold is left out (none should be: where `depends_on_holes` is worked out, that is a panic)
    /// nothing else in the report explains); for `Universe`, the metavariable and `Type ℓ`
    /// Nothing is left out. The lines are then the type's text with line breaks in it, and read back as the goal's type where each stands
    /// Nothing of a note is left out, however long it is: it may show what its reader is to write, and say last what to do. (A refusal's very long spans lose
    /// nothing was run: this module may unfold nothing of what was asked for
    /// of a blank that is listed under a hole's goal: `site` has other binders in scope than the hole, so a name in the two sides may mean something else at the hole
    /// of a text that is cut: the last token of the term itself, of which the cut may have left a part; after it come the printer's mark's own tokens, if it is there
    /// of caching the module.
    /// of each of those definitions that no `use` line of the file can bring in from the module that declares it: that none can, and
    /// of the term that it made: its nodes as a graph, and as a tree; none if the count was given up at so many
    /// Of the two parts that a clause quotes, the shorter may have 400 bytes and the longer 160: one of 300 bytes beside one of 900 stands whole. Two of
    /// Of two texts that agree as far as one of them was written out nothing is said; a difference before the mark is told, and never as the only one.
    /// once. A face of a path constructor's case is one comparison for all the clauses beneath its node (matches §14.4), placed at the first of them: so a clash of the contents with a
    /// One cap for the whole message, as on one line. What is counted and not shown is the end of the last pieces.
    /// one component of a record-typed metavariable split at a projection
    /// one for each module: `use lib.A as X`
    /// one from 1 on, `x@1`: a name that a nearer one hides
    /// one hash (its whole signature: names, universe, constructors or fields, derived terms)
    /// one is printed as that, and one solved to a compound level still as its own `?ℓN`, which
    /// opens the next.
    /// or gave something else. Nothing is then cached, and no verdict moves
    /// or record declaration (which has no body)
    /// order of the source, each place once. Not all that depends on the hole: a comparison of two
    /// outcome and the label, and the second begins with the run's line, however long that is. Every sentence on the run
    /// outside them), the two types its message shows when it shows them, and
    /// parentheses that the place cuts through are put back (not where it holds `--` or `{-`, nor in a
    /// part. These are the notes that a check of Rattle's logic prints: one sentence each, with short terms. One that fits is left whole.
    /// parts is taken for one: `⊤` in `f ⊤ x`, `∅` in `s ≡ ∅ ∪ t`. So is each piece of a mixfix name, `^⟦` and `⟧`.)
    /// pieces against every seventh such text, alone, after a long name, and in an `elim`'s cases under a binder.
    /// print, as a shown term does; a constraint whose sides are whole has no such key.
    /// quoted type is cut in its middle in the message AND in the side that repeats it, the two
    /// re-established, a limit that stopped the run: [`Goal::met_before_a_stop`]). And, whether or not there is a normal form: what a call waits for that stands in the type as it is written and has not
    /// read-back (`crate::artifact::write` re-parses its own bytes) and antt would say so instead
    /// reads as `glued`.
    /// Reads the first `most` bytes at most: a caller's text can be of any size, and the
    /// refused by the elaborator, or by the kernel where the type alone was put to it (for a
    /// rejected says less than "it fits". `None` where `fits` is false
    /// Replaces the glued text, before any normal form is added: capped as the first was.
    /// reports complete)
    /// restriction, a binder told apart from a global of the same name
    /// same copy as that form. Where by its shape it would leave something out, the lines are the whole form filled, if that fits the room.
    /// says that it is a trial's, and "this refusal" comes before the run's own refusal, where that is quoted.
    /// set when either was.
    /// several holes stands with the first in whose goal type it stands, and else with the first from which it is reached
    /// So do the tables of where an item ends and of which tokens bind a name, and where.
    /// So too, and the refusal compared two sides. The note then says nothing of trial runs.
    /// something is left out. (An operator that is spelled with letters is not known for one. A constant with no letter that stands between two
    /// Something left to inference was solved by a large term: writing it may make the declaration cheaper to check.
    /// sort's own name
    /// still agree, and the object says `"abridged": true`.
    /// still reads `Admitted`.
    /// stood then. Such a goal does not count where blame is given (`DeclReport::has_a_hole`): the run did not end, so
    /// stop that ends them, are no part of it: in `λ x y. a + b` the first operand is `a`. Its first position, and the one after its last.
    /// stopped by the printer before (its marker ends the text); a text within the cap says nothing.
    /// such a name is. `None` if that leaves nothing, or a part of the text with no word in it: the stretch is there to be searched for, and `… (` finds every bracket.
    /// such levels alone get no clause. Two that are cut and agree so far are said to.
    /// synthesized)
    /// taken off, so that the lists stay short.
    /// text is not rejected but withheld (§5.7), or when a blank of the contents waits for a hole outside them: the sentence that says
    /// text over 512 bytes)
    /// Text under a cofibration that can never hold: it is neither checked nor used.
    /// texts whose comparison was put off because of this hole, which is never solved (§5.2): in the
    /// that antt was handed, which need not be the text that the reader has. No note before the declaration, because a record
    /// that asks for those records meets it (`CheckOptions::record_info`)
    /// that error and the declaration's own first error say, at one place, that a tactic found no proof. (For the note alone, likewise.)
    /// that error is long and reads as the declaration's own first error but at one short place: what stands there in the
    /// that error says nothing that the declaration's own first error does not: it reads as that one does, word for word, or as its
    /// that error's expected and found types, as written and not computed, show none of the native operations in `shut`. (For the note alone, likewise.)
    /// that hangs on a hole"): filling the hole is what decides them, so they are no obligations of the declaration's. One that belongs to
    /// that name as the refused declaration's text writes it, if a library is mounted for it
    /// the (never written) proof of a `[φ]` hypothesis
    /// the `_`, omitted implicit arguments and levels that were undetermined when the declaration ended and that belong to this hole (§5.7, "A blank
    /// the `use` lines that the goal's texts suppose: with them in the header, the texts read back. [`lines_needed`] tells which a part of them needs
    /// the applied name (function, constructor) whose argument it is
    /// the blank that the text leaves out, if the work was for one
    /// The bracket that closes the group around position `i`, or the text's end.
    /// the branch it was made in, when not the top one
    /// the bytes that all the types of the checked file may take together: [`DATA_ROOM`] for `antt tokens`
    /// the cache's writer read back what it had written for the declaration, or for the module, and the reader panicked, refused it
    /// the caller's own bound on one type's bytes, if it sets one (`antt tokens --type-limit`)
    /// The check of the written clauses has passed over `elim` expressions, since others nest too deep in them, or could not read a right side again.
    /// the check, after the kernel's yes and after the notes are made, that what antt filled in was written as it was found. No verdict or note moves
    /// the cofibration assumed where the hole stands, if any (inside a system's face, under a
    /// the cofibration, as written in declarations (`i = 0`)
    /// The comparison has come to position `i` of the first text: the renamings whose scope has ended hold no longer. (A later word with that spelling is another
    /// the constant that an `unfold … in` stands for, `x.@unfold-1`, which has no mark
    /// The context as text: a line for each entry, or several where its type is filled over lines, then `given …` and `boundary …`.
    /// the declaration group in whose admission it happened: its declared name, a `mutual` block as "(mutual)", an `open` by its
    /// the declaration is an `abbrev`: with a line it unfolds only where all that the line names does
    /// The declaration shares the fate of its `mutual` block, or of a check that stopped at it: which declaration to look at. Where it is the scope checker that refused the
    /// the declaration with the contents in the probe's place, and every other probe a bare hole, is not rejected: by its elaboration,
    /// the declaration's own first error is a mismatch: it compared two sides. (For the note alone, likewise.)
    /// the definition that module number `of` of [`WithUseLines::made_from`] declares by this name
    /// the definitions that the last run had on its line beside those written, in the order in which they were asked for
    /// the definitions that the text unfolds where the hole stands, by an `unfolding` line or an `unfold … in`, spelled as the text has them. Not one that
    /// the definitions the report lists as the declaration's `auxiliary` entries (a shared
    /// the display's cap ([`PRINT_CAP`])
    /// The editor shows no types inside the declaration: recording them would pass a limit.
    /// The end of the text before token `from`, which is not the first: whole tokens, and as many
    /// the expected type; `None` for an unreachable hole and for a goal that is only counted
    /// The file can write the definition that `declares` declares as `declared` after all: as `here`.
    /// the first error of the last run, in words, where that run was refused
    /// The first line also says what the advice is about, if it has room: the whole sentence, or what stands before its first colon, its first full stop or its last bracket.
    /// The first line holds the first long span, also where the message begins with it.
    /// The first token of the group around position `i`.
    /// the flexible side's spine is not distinct variables
    /// the goal can be read without the value: it is a `let`'s, or what a `let`'s pattern takes apart, so it stands in the source; but not if a type or face of the goal names the variable and some type is too large to write out, nor if it tells where the constant of an `unfold … in` comes from
    /// The groups around position `i`, the outermost first, each by a position in it: for the innermost `i` itself, for another the bracket that
    /// the hole's name, if it was written with one, without the `?`
    /// the hole's number, under which it is shown: `?2`. Its own goal's id ends in it
    /// the implicit binder, field or level parameter it stands for
    /// the implicit ones among the binders that `ty` shows, which it shows as it shows the others
    /// The items that the type's text shows in a mark, such as `‹private lib.M.f›`, because antt has no text for them in the goal's module: each mark as it is
    /// the kernel names of every OTHER admitted item that the declaration's kernel items (the
    /// the kernel's name for what was declared: the declared name, after the module's name and a
    /// The kind of an origin reads back from its name. (`after` names every variant in a `match`, so a variant
    /// The kind whose [`DeclKind::name`] is `name`, if any.
    /// The kind whose [`NoteKind::key`] is `key`.
    /// The kind with that [`OriginKind::name`].
    /// The kind's name in the two caches: each kind has one, and no two have the same ([`NoteKind::of_key`] reads it back).
    /// the label ends the first sentence.
    /// the label is parted from the end of its sentence by nothing.
    /// the labels of the projections from the variable, in order
    /// The labels of the variable's fields, with no types, the last first; and after a field whose type computes to a record, declared or with labels, its own in their order, three deep.
    /// the last field first, and after a field that is a record its own fields
    /// the last run ended in no verdict on the text; why
    /// the level its type demands (`rhs`, `Type ℓ`) — owed when the solution was recorded
    /// The line of `use` lines stands last and set in, behind the advice, and the cap on a long message spares it.
    /// The lines are for a file whose own scope is `scope`: a line whose first name that scope covers stands behind `package.`.
    /// the mark 0, `_@0`: a field whose label, bare, would be read as something else
    /// the metavariable's number, as it is printed: `?2`
    /// the module that declares the record or that definition, as a module's report names it; empty in a file that is no module
    /// the module that the `use` line names: that one, or one that passes its definitions on
    /// the modules that the file's header brings in under a name already. A second name for one stops the file
    /// The most bytes of a name, a level or a metavariable's name.
    /// The most bytes of one piece of the author's text.
    /// The name of the module that declares it, read off its whole name. `None`: it has no row, or stands in no module.
    /// the name that `named` has in all the notes of the file
    /// the name that it was declared by: `unset`. `None`: the session's table has no row for it, so no line can name it
    /// the name the body at the goal writes it by, or a fresh variant when it cannot (then
    /// The names in the tokens from `from` up to `to` whose binders stand before `from`, each once, the outermost binder's first. A reader of those tokens alone could not tell
    /// the names on the text's own `unfolding` line as they are written; `None`: one could not be read off the text. (For the session, which may find a
    /// the names that `open` lines brought and that can be written at the hole, in the lines' order: `a ≔ c.a : T`
    /// the names that a host has put behind the variable's, `c.old`; a field that is so spelled is written `(c).old`
    /// The note at the term and, if its sentence speaks of a place, the second note, which stands at that place
    /// The note that says `words` at `at`.
    /// the note's words ([`waiting_note_text`]): all of them, or, where the sentence speaks of a place, those before the place
    /// The numbers of the metavariables that the terms which antt printed for this goal show: its context's types and values, what is assumed, its type in each form, its
    /// The one line that stands for all the members' errors, without its place, which is the first member's. `decls`: those that [`cascades`] was given. It names `shown` members
    /// The OPERAND around position `i`: what stands between two operators of the group around `i`, or between one and the group's start or end; the
    /// The operators of the group around position `i` from position `from` on, as they are spelled.
    /// The order of the pieces: what to do (the hints, then the advice), the clauses in front, the sentence, the remarks, the asides. A long span
    /// The other holes of the declaration's top-level group that a text of this goal shows, by their numbers, rising. In a term a hole is shown by its number, a named one too, since
    /// the panic's words; or how the cache's writer and reader disagree
    /// the partial element the filler must extend, face by face
    /// the place that the sentence speaks of, if it speaks of one
    /// the places its legend names (s7 §7.2 `Goal.probe`); `Some` exactly when `fits` is false
    /// The position after the part that begins at `i`.
    /// the position from which it is in scope, and the first position where it no longer is
    /// the position in the first text that the comparison has come to
    /// The positions of the OPERATORS of the group around position `i`, those of its inner groups left aside; none for a [`Self::list`]. An operator is
    /// the print of a group that a host built, after the group's admission, or of its module's header, under "(module)"
    /// The projection as a text writes it, `c.f.g`.
    /// The projections `labels` from the variable, as a text writes them.
    /// The projections from variables in scope at the hole that the goal's type shows: in `computed`, or else in `goal.normal`, or else in `goal.glued`, as far as that text goes. `None`: not known, as where the type
    /// The projections right behind the brackets that open at `i`, or `""` for none. `None` if the text was cut before them.
    /// the record's own name, or that definition's
    /// The report's own writer: a short error is written as it is, with no `abridged` key; a long
    /// the run that records types for the editor, after which the declaration is run again and nothing is recorded. Only a caller
    /// the same error as data, for a program reading the report: its kind, its own span (which can be a part of the contents, or lie
    /// The scope checker never checked the declaration, for an error that is reported elsewhere: its reason. One reason is that another member of its `mutual` block was refused.
    /// the small task that computes the normal form shown for a hole
    /// the small task that computes what a side of a refused comparison comes to
    /// the source there on one line, comments and all, its middle left out if it is long. The
    /// the steps of those runs, elaboration and kernel. They stand in no other count
    /// The table of groups that a printed text is read with says what a search from each position says, also where brackets do not pair.
    /// the telling again that shows where the two types of a mismatch part
    /// the term's own span, where the note stands
    /// The terms that antt printed for it.
    /// the text as it was stated, where `glued` is its computed form ([`Entry::ty`], [`FieldLine::ty`])
    /// the text ends in the mark for what a read-back did not reach, and the tokens are what stands before the mark: where that is says nothing of the term
    /// The text from token `from` up to token `to`, its middle left out past `most` bytes.
    /// the text has holes: with `added` on its line it is refused no more. (What a text with holes leaves unchecked, it
    /// The text of `src` at `site`. It takes time in proportion to what it shows, not to the site:
    /// The texts of the declaration whose comparison, in the run with the contents in place, still waited for a hole OUTSIDE the contents when that run ended: in the order of the source, each place
    /// The texts that [`Self::metavariables_shown`] reads.
    /// The token at `i` without the full stop that ends a `λ`'s binders.
    /// The token is a label of a record type. The later fields' types can name it, but it is no bound variable: two labels that are spelled unlike differ.
    /// the tokens are not the whole term: the printer cut the text, or it is longer than is read
    /// the two sides as the solver recorded them, a stuck eliminator shown as its call unless the two then read alike, in the constraint's own context (flexible side
    /// the two spellings, and the positions in the first text from which and before which they are in scope ([`Printed::binds`]); the innermost last
    /// the type computed where something fires or a long call shrinks (`values/simplified.rs`), capped as
    /// the type of what goes in the `▢`, over the variables in scope at the site (printed by the
    /// the universe of a metavariable's recorded solution (`lhs` names the metavariable) against
    /// the value there, printed in the goal's context; where [`Self::is_the_call`] holds, the function's own call at the face instead
    /// The value with its blanks filled in. If one of them brings such a constant, the source does not have it there, unless the value `held_a_form` that waited.
    /// The variables of the context that the type's text shows and that are not in scope where the goal stands, by the names that the goal shows them by
    /// the variables that the declaration's own text binds at a declared record, the innermost first, with their fields; an instance has none listed
    /// the whole `unfolding` line of the last run, as the file can write it: the names as written, then those added
    /// the whole line: the names as written, then those added, `X.f` for one that a line of `uses` brings
    /// the whole thing in words: "the implicit argument {A} of `map`"
    /// the words of the note at the term that follow the place
    /// their middles, and a refusal is capped.) What joined two pieces on one line is not printed, as in a refusal.
    /// their notes with no `kind`.
    /// their share of steps ([`TRIAL_SHARE`])
    /// there then writes that name behind `package.`, as a printed term does. (For the note alone: the report has no key for it.)
    /// too is never looked at ([`crate::scope::Admit::brought`]), though a line may be able to write it. (For a host's group:
    /// too, whose end the label keeps. A colon inside backticks begins nothing.
    /// Two names of one bound variable can differ in length, so that two texts that agree are cut at unlike places. A last whole word that differs is a difference all the same.
    /// two universe levels
    /// two values or types
    /// Under `--allow-holes`: a limit stopped the kernel at a constant that the signature of a declaration with holes names, so that the declaration stands in for nothing. Or the signature leaves a level to a body with holes.
    /// under the same names, each with its own interface hash and body hash; one the kernel does
    /// unfolds there anyway because another of them does
    /// until the variant is here). If it were not, the first
    /// was cut there.
    /// What [`super::binders`] is to say of the token at `i` of `t`, by a search from that token for each form of binder. Texts that no printer writes can fit several
    /// What `antt check` shows of a text of a goal's record: all of it up to [`WHOLE_IN_TEXT`] bytes. Of a longer one, the first [`SHOWN_CAP`] bytes, how long it is, and
    /// what `antt report` has of it.
    /// what `line` is made from: the names on it, in their order
    /// what `unary_clauses` has clauses of
    /// what `uses` is made from ([`WithUseLines::through`] makes it and `line` anew)
    /// What a metavariable `?N` that the report shows stands for: a term that waits for its type, or did. Also the note that counts such terms beyond those told one by one.
    /// What a tactic says of its own call, one of antt's or a host's.
    /// What a trial run came to is its note's first sentence, and how the run was made the next. So where the note is printed in lines, the first line is the
    /// What a value costs beside its text: its key, its brackets.
    /// What came of running a refused function again with what it asked for unfolded: [`crate::session::DeclReport::unfolding_help`] in words.
    /// what else explains it (§5.4: a result-determined implicit whose application was only
    /// What ends the operand around position `i`: an operator as it is spelled, or `""` for the group's end. `None` if that is not known, since the text
    /// What has the whole of a text that is cut, as the cut line is to name it. `None`: the line says nothing of it, for a host that tells its readers in words of
    /// What it says, in antt's syntax.
    /// what pruning left of another metavariable
    /// what such a name is, and it is not in scope where the whole term stands.
    /// what the file's own scope covers, by which `uses` are written ([`WithUseLines::in_the_scope`]). Until that is told: nothing
    /// what the last refusal asked for and no run could add: this module may not unfold it, or it has no row
    /// what the last refusal asked for beyond that and no run tried: [`TRIAL_RUNS`] runs had been made, or the runs had spent
    /// What to write comes before what was tried, and a long side of a comparison keeps its head and
    /// what to write, `▢` marking the slot: `map {B = ▢}` replacing the application's head for
    /// what, as printed. Or when a comparison of that text still waits for a hole outside the contents ([`Self::owed`]): then not all of it has been checked, and that it is not
    /// when `goal.normal` is absent for a reason other than "equal to the glued form", or apart from it only in what both
    /// when a constructor of one data type met it
    /// when it does not fit: the message of that text's rejection; where the hole has several goals, all but the first point to the first
    /// when something stays undetermined in that text which the declaration with a bare hole there does not leave open, so that the
    /// where `line` is `None` only because antt knows no name for something that was added: how the file could come by the names
    /// Where a line is broken, the words that lead up to a span go with it to the next line.
    /// where in `bound` each spelling stands, of the first text and of the second, the innermost last: two texts may bind thousands of names
    /// Where no clause speaks of the two sides as they are printed and the sentence fits its line, the sentence comes before what the sides compute to.
    /// Where nothing computes and the type as it is stated is too wide for a line of the room, that is laid out. `None` where there is no
    /// where that form has no shape and is broken over lines, be the stated type wide or not. `None` elsewhere, and where the text cannot be filled whole
    /// where the hole stands
    /// Where the item that holds position `from` of the tokens `t` ends, by a search from there.
    /// Where the runs ended for want of runs or of steps: the abstract definitions that those on the last line and in `asks_still` mention, at any remove, and that this module
    /// Whether `d` is a member of a cascade. Its errors then say only what the cascade's line says.
    /// Whether `x` on the one side and `y` on the other are one name: by the last renaming in scope that
    /// whether a level that is not solved yet was passed over ([`an_open_level`]): then "differ only" is not said
    /// Whether a note of this kind is a warning: it moves no verdict and no exit status, and tells of something that is likely not what the author meant.
    /// whether any renaming was made, even one whose scope has ended: the clause says so
    /// whether the body at the goal can write this binder by `name`
    /// Whether the group around position `i` is a list of items and no one expression: a tuple, a record value or type, a binder with its type, a named
    /// Whether the group around position `i`, or an item of a list in it, ends at `i`.
    /// Whether the lines read back as the goal's type where the goal stands: nothing is left out, and all that they show can be written there.
    /// Whether the part at `i` is an unsolved `?N`, alone or applied.
    /// whether the refused declaration's module may unfold it: it stands in the definition's own module or below it, or the
    /// Whether the token at `i` is a closing bracket.
    /// Whether the token at `i` is a label of a record type or value, or of a named argument. A label is not bound, so two that are spelled unlike differ.
    /// Whether the token at `i` stands between two items of a list.
    /// whether, where the refused declaration stands, something nearer than the libraries is spelled like the first segment of the whole name. A text
    /// Which binders of a goal are the signature's implicit arguments. It explains the goal alone.
    /// which has the name `under` in all the notes of the file. False, with nothing changed: the line takes nothing from
    /// which passes on all that the line takes from that module, and for which a name is to be had ([`WithUseLines::through`]). An
    /// while it still mentioned unsolved metavariables (§5.9)
    /// whole group if it has no operator. At an operator, or at the group's end: the operand that ends there. Binders that stand before `i`, with the full
    /// whole under its computed form ([`goal_type_text`]): where that form has a line of its own, or `antt check` does not show it whole, and the stated type is too wide for a line; and
    /// Why antt does not say whether a probe `{! e !}` fits.
    /// why: the file cannot name that module, or the definition is not `pub` there, or both. Each lacks only its last full stop,
    /// with `added` on its line it is refused still
    /// with `added` on its line the declaration went through the elaboration and the kernel's check
    /// with `as`. For another module's definition, the scope checker has accepted this spelling on such a line, or it is the whole path
    /// with nothing to try and nothing shut there is no help at all.) The note names them and says what to do about them, so the refusal's own hint need not.
    /// words, and one kind is a warning.
    /// work inside it is counted in it
    /// would be too wide. Under a value: in [`UNDER_A_COMPUTED_FORM`]'s room, behind `: `, if the type is too wide for that line. `None` elsewhere, and where the text cannot be filled whole
    /// written
    /// §7.2's spelling.
    [
    [AS_PRINTED, COMPUTED, NOT_COMPUTED, AS_A_GOAL, PART_BY_PART]
    [AS_PRINTED, COMPUTED].iter().any(|lead| {
    ]
    ]
    ]
    ];
    ];
    ];
    ];
    ];
    ];
    a: &Printed<'s>,
    abridged: bool,
    Admitted,
    Admitted,
    AHolesNormalForm,
    all
    all
    all.push(&sentence[from..]);
    all.push(&text[from..]);
    all.sort_by(|a, b| a.path.cmp(&b.path));
    Answer,
    antt_text::show::Room {
    any: bool,
    are_long(types) && !message.contains(COMPUTED)
    around: usize,
    around: usize,
    around: usize,
    ASidesNormalForm,
    at: impl Fn(Span) -> String,
    at: usize,
    ATrialOfTheUnfoldingHelp,
    b: &Printed<'s>,
    before_what_it_quotes.ends_with("differ only where one has ")
    before_what_it_quotes.ends_with(&format!("{FIRST_DIFFER} where one has "))
    Behind { of: usize, declared: String },
    bound
    bound: Vec<(&'s str, &'s str, (usize, usize))>,
    bound: Vec<Option<Bound>>,
    bytes + "(computed from: )".len() > BY_SHAPE.width
    bytes + "(unfolded: )".len() > BY_SHAPE.width
    bytes: WHOLE_IN_TEXT,
    c.is_whitespace() || matches!(c, '—' | ';' | ',' | ':')
    Caller,
    cap(with_long_spans_elided(message))
    capped(s, GOAL_CAP).0
    capped(s, SHOWN_CAP).0
    CasesNotChecked,
    checked.not_accepted.iter().map(of).collect()
    checked: &crate::session::Checked,
    checked: &crate::session::LibraryChecked,
    clause.starts_with(NOT_COMPUTED) || agree_as_far_as_read(clause)
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    Cof,
    const AS_DECLARED: &str = "An added name stands on that line as it was declared: where this file has it under another name, write that; where it does not have it, a `use` line brings it. The trial did not test how the name comes to this file: from another module, every `pub` line that passes it on must be marked `unfoldable pub`.";
    const CLAUSE: &str = "as printed, the two types differ only where one has `x` (expected) and the other has `y` (found)";
    const COMPUTED: &str = " — computed as far as it goes, the";
    const COVERED: [&str; 6] = ["◌+◌", "◌-◌", "◌*◌", "◌^◌", "min", "max"];
    const DEEPEST: u32 = 16;
    const EACH: usize = 16;
    const FIRST: &str = PART_BY_PART;
    const LONG: usize = 40;
    const MARK: &str = " …";
    const RIGHT: &str = "outside its own module and the modules below it, a line can name a definition only if it is marked `unfoldable` where it is declared, and so is every `pub` line that passes it on. Mark it so, or use a lemma that its module proves";
    const SHORT: usize = 8;
    const TEXT_CAP: usize = 4 * 1024;
    const UNIT_CAP: usize = 1024;
    const WHY: &str = "antt tried what this refusal may wait on.";
    constraint_text(&ConstraintRef {
    context_lines_in(g, &TextRoom::default())
    context_lines_with(g, room, Vec::new())
    ConType,
    crate::m![
    crate::m![
    cut
    cut |= sides_json(o, expected, actual);
    cut: bool,
    d: antt_terms::syntax::DefId,
    Data,
    decls: &[crate::session::DeclReport],
    Def,
    Deferred,
    Definition,
    differ(AS_PRINTED, what, one, other, true, true, GOAL_CAP)
    differ(AS_PRINTED, what, one, other, true, true, SHOWN_CAP)
    Dim,
    Display,
    each: usize,
    elide_middle(span).len() == span.len()
    elide_middle_at(s, SPAN_CAP, SPAN_TAIL)
    ElimOnATerm,
    entry
    entry
    entry_text_in(e, &TextRoom::default())
    every_part: bool,
    face_text_in(f, &TextRoom::default())
    Field,
    file: &str,
    file: crate::scope::FileId,
    fits.filter(|(own, run)| own != run)
    FlexFlex,
    fn a_backtick_in_a_quoted_text_ends_no_span() {
    fn a_constraint_whose_side_was_cut_says_so() {
    fn a_cut_behind_a_renamed_binder_is_no_difference() {
    fn a_hint_that_may_not_bear_does_not_lead() {
    fn a_kind_of_note_has_a_key_of_its_own_and_ten_have_a_name_in_the_report() {
    fn a_label_stays_beside_its_term() {
    fn a_long_sentence_of_a_note_is_broken() {
    fn a_long_sentence_of_a_note_is_taken_apart() {
    fn a_long_text_of_a_goal_is_shown_whole_or_short() {
    fn a_message_in_lines() {
    fn a_message_that_fits_is_one_line() {
    fn a_metavariable_is_told_from_what_only_looks_like_one() {
    fn a_note_in_lines() {
    fn a_note_is_printed_whole() {
    fn a_pair_as_a_text() {
    fn a_place_in_a_note_becomes_a_note_at_that_place() {
    fn a_refusal_that_a_note_quotes_is_laid_out_as_one() {
    fn a_report_error_is_cut_like_the_text_form_and_says_so() {
    fn a_report_error_that_advises_has_its_two_parts_as_keys() {
    fn a_short_sentence_comes_before_what_its_sides_compute_to() {
    fn a_shown_text_that_was_cut_says_so() {
    fn a_summary_leaves_out_the_clauses_before_a_refusals_own_sentence() {
    fn a_text_that_ends_in_the_mark_for_what_was_not_reached_is_read_up_to_the_mark() {
    fn a_text_that_ends_where_the_other_goes_on_is_told_so() {
    fn a_trial_runs_outcome_leads_its_note() {
    fn a_wide_line_is_filled() {
    fn an_auxiliary_entry_is_cut_at_the_cap_and_says_so() {
    fn an_obligation_s_text_says_what_to_write_first_and_abridges_what_was_tried() {
    fn an_unsolved_level_is_passed_over() {
    fn around(&self, mut i: usize) -> Vec<usize> {
    fn at(&self, i: usize) -> &'s str {
    fn before(&self, from: usize, most: usize) -> Option<String> {
    fn bind(&mut self, x: &'s str, y: &'s str, scope: (usize, usize)) {
    fn binds(&self, i: usize) -> Option<(usize, usize)> {
    fn bound_by_a_search(t: &[&str], i: usize) -> Option<super::Bound> {
    fn bound_further_out(&self, from: usize, to: usize) -> Vec<&'s str> {
    fn closes(&self, i: usize) -> bool {
    fn come_to(&mut self, i: usize) {
    fn default() -> Self {
    fn ended_by(&self, i: usize) -> Option<&'s str> {
    fn every_declaration_kind_is_listed_and_reads_back_from_its_name() {
    fn every_kind_of_origin_reads_back_from_its_name() {
    fn forms(&self) -> impl Iterator<Item = &String> {
    fn group_end(&self, i: usize) -> usize {
    fn group_start(&self, i: usize) -> usize {
    fn head(&self, i: usize) -> &'s str {
    fn holds_a_form(&self) -> bool {
    fn holds_the_one_lines_letters(message: &crate::message::Message, lines: &[String]) {
    fn hyphened(name: &str) -> String {
    fn item_end_by_a_search(t: &[&str], from: usize) -> usize {
    fn label(&self, i: usize) -> bool {
    fn later(&self, i: usize, from: usize) -> Vec<&'s str> {
    fn len(&self) -> usize {
    fn list(&self, i: usize) -> bool {
    fn listed(names: &[std::sync::Arc<str>]) -> Vec<&str> {
    fn long_quoted_spans_keep_head_and_tail_and_the_summary_is_a_sentence() {
    fn name(&self, i: usize) -> &'s str {
    fn of(text: &'s str, most: usize) -> Printed<'s> {
    fn of(walk: &Walk<'_>, datum: &dyn Datum, left: u32) -> Value {
    fn opens(&self, i: usize) -> bool {
    fn operand(&self, i: usize) -> (usize, usize) {
    fn operators(&self, i: usize) -> Vec<usize> {
    fn over(&self, i: usize) -> bool {
    fn part_end(&self, i: usize) -> usize {
    fn parts(&self, mut from: usize, to: usize) -> usize {
    fn projected(&self, i: usize) -> Option<&'s str> {
    fn put(&self, _: &mut crate::wire::Out) -> Option<()> {
    fn quote(&self, from: usize, to: usize, (most, end): (usize, usize)) -> String {
    fn same(&self, x: &str, y: &str) -> bool {
    fn separates(&self, i: usize) -> bool {
    fn shape(
    fn shown_in(text: &str) -> Vec<u32> {
    fn take(_: &mut crate::wire::In<'_>) -> Option<PartsAtAHole> {
    fn texts_of(pieces: &[&str], most: usize) -> Vec<String> {
    fn the_first_line_holds_a_term() {
    fn the_line_to_paste_stands_last() {
    fn the_lines_have_one_cap() {
    fn the_lines_write_places_as_the_caller_does() {
    fn the_note_on_a_term_that_waits_is_known_by_its_first_words() {
    fn the_sentence_goes_behind_what_to_do() {
    fn the_shorter_of_two_differing_parts_is_quoted_further() {
    fn the_table_of_groups_is_what_a_search_finds() {
    fn the_tables_of_items_and_of_binders_are_what_a_search_finds() {
    fn unsolved(&self, i: usize) -> bool {
    fn where_they_differ_takes_any_text() {
    fn where_two_printed_terms_differ() {
    fn which_spans_end_a_line() {
    fn whole(
    fn write(&mut self) {
    for ((first, place), all) in &later {
    for (_, line) in lines.iter().filter(|(there, _)| *there) {
    for (entry, part) in entries.iter_mut().zip(listed) {
    for (i, bound) in bound.iter_mut().enumerate() {
    for (i, c) in sentence.char_indices() {
    for (i, c) in sentence.char_indices() {
    for (i, c) in text.char_indices() {
    for (i, c) in text.char_indices() {
    for (i, d) in decls.iter().enumerate() {
    for (i, o) in obligations.iter().enumerate() {
    for (j, p) in obligations.iter().enumerate() {
    for (k, g) in goals.iter().enumerate() {
    for (key, part) in [("finding", finding), ("advice", advice)] {
    for (key, side) in [("expected", expected), ("actual", actual)] {
    for (mark, set) in [("pub", import.public), ("unfoldable", import.unfoldable)] {
    for (names, half) in names.iter_mut().zip([&half_a, &half_b]) {
    for (piece, long, label) in &pieces {
    for (within, parts) in parts {
    for blank in &g.decides {
    for c in all {
    for e in &o.decided_by {
    for i in (0..n).rev() {
    for i in 0..n {
    for k in 0..pieces.len() {
    for k in 0..words.len() {
    for line in &mut all {
    for line in blanks_that_wait(g) {
    for line in context_lines_with(g, room, beside) {
    for line in to_paste {
    for line in tried_lines(o) {
    for m in modules {
    for name in operations {
    for part in message.found() {
    for sentence in note.split('\n').flat_map(sentences) {
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!(
    format!("?{n} stands for {what}, {said}")
    format!("?{n} waits for {what}.")
    format!("{head}{next}  {mark}").into()
    format!("{INTERNAL_NOTE} {what}")
    format!("{k} {end}")
    format!("{pair}{under}: {why}")
    format!("{TO_PASTE}{}", lines.join("; "))
    format!("{ty}{}", &behind_a_name[1..])
    format!("{what}{comma} was not determined")
    format!("{}…[{} bytes]…{}", &s[..head], tail - head, &s[tail..])
    g: &antt_terms::Globals,
    goal_text_in(g, &TextRoom::default())
    goal_text_with(g, &TextRoom::default(), beside)
    goal_text_with(g, room, Vec::new())
    goal_type_text_behind(g, 4)
    goal_type_text_in(g, columns, &TextRoom::default())
    goals.iter().enumerate().all(alike).then_some(all)
    groups: Vec<(usize, usize)>,
    handles: &[crate::span::Handle],
    HasHoles,
    Here(String),
    HoldingWhatWasFilledIn,
    Hole,
    HolesLeft,
    however_long: bool,
    if !a.over(i) && !b.over(j) && (a.unsolved(i) || b.unsolved(j)) {
    if !barred.is_empty() {
    if !beside.is_empty() {
    if !clauses.is_empty()
    if !g.boundary.is_empty() {
    if !g.decides.is_empty() {
    if !g.opened.is_empty() || g.opened_left_out > 0 {
    if !g.parts.0.is_empty() {
    if !g.records.is_empty() {
    if !g.shows.is_empty() {
    if !g.stated_from.is_empty() {
    if !g.unfolding.is_empty() {
    if !g.unfolding.is_empty() {
    if !g.uses.is_empty() {
    if !g.waiting.is_empty() {
    if !g.waiting.is_empty() {
    if !imports.is_empty() {
    if !laid.out_of_scope.is_empty() {
    if !left_out.is_empty() {
    if !missing.is_empty() {
    if !nameless.is_empty() {
    if !native.is_empty() {
    if !note.contains('\n') && before + note.len() + label.len() <= LINE {
    if !of_omega.is_empty() {
    if !others.is_empty() {
    if !out_of_reach.is_empty() {
    if !terms.is_empty() {
    if !whatever_they_show && heads(&nx, &ny) == heads(&x.glued, &y.glued) {
    if ((from_a, from_b) == (0, 0) && (to_a, to_b) == ends)
    if (a.not_reached && i >= a.len()) || (b.not_reached && j >= b.len()) {
    if (i, j) == ends || ((renamed.levels || renamed.any) && at_a_cut) {
    if (whole.iter().enumerate()).all(|(k, line)| line.len() + [around, 0][k.min(1)] <= LINE) {
    if [one.1, other.1].contains(&crate::elab::NOT_SHOWN) {
    if all.iter().any(|part| !bare(part).is_empty()) {
    if b.len() < LONG || mid_a > SHORT || mid_b > SHORT || mid_a + mid_b == 0 {
    if before.is_some_and(|b| beside.len() > 1 && lines_beside_the_context(b) == beside) {
    if cut {
    if cut {
    if decls.is_empty() {
    if e.edit == "▢" {
    if g.left_blank {
    if half(one.1, DIFFERENCE_CAP) == half(other.1, DIFFERENCE_CAP) {
    if head.len() <= SUMMARY_CAP {
    if keep < text.len() || text.contains(antt_text::print::CUT_MARKER) {
    if let (false, true, Some(&sentence)) = (
    if let crate::span::Placed::Ticket(k) = s.placed() {
    if let Resource::TermArena(how) = figures.resource {
    if let Some((ends, longer, text, at)) = goes_on
    if let Some(block) = out.iter_mut().find(|block| marks_in(block).form) {
    if let Some(block) = out.last_mut().filter(|_| a_block.is_some()) {
    if let Some(from) = &refused.from {
    if let Some(k) = clauses
    if let Some(k) = message[..end].find(" (at `") {
    if let Some(laid) = &g.by_shape {
    if let Some(lines) = &g.stated_lines {
    if let Some(lines) = &g.unfolded_lines {
    if let Some(module) = why.module() {
    if let Some(more @ 1..) = g.shows.len().checked_sub(HOLES_SHOWN) {
    if let Some(n) = &o.note {
    if let Some(name) = &import.module_as {
    if let Some(name) = &import.name_as {
    if let Some(name) = &import.renamed {
    if let Some(not_had) = not_had {
    if let Some(p) = &g.probe {
    if let Some(phi) = &g.cofibration {
    if let Some(projections) = g.projections.as_ref().filter(|all| !all.is_empty()) {
    if let Some(refused) = refused {
    if let Some(stated) = &s.stated {
    if matches!(
    if matches!(term.node(term.root()), Node::Bind(..)) {
    if matches!(term.node(term.root()), Node::I0 | Node::I1) {
    if message.len() <= SPAN_CAP {
    if normal.contains('`') {
    if normal.len() <= UNLIKE_CAP || is_short_but_for_a_text(normal) {
    if note.starts_with(INTERNAL_NOTE) {
    if nx.contains('`') || ny.contains('`') {
    if o.origin.from.is_none() && o.decided_by.iter().any(another) {
    if one.1.contains('`') || other.1.contains('`') {
    if passed {
    if pieces.iter().all(|(piece, _)| bare(piece).is_empty()) {
    if s.cut {
    if s.ends_with(antt_text::print::CUT_MARKER) {
    if s.len() <= most + 24 {
    if s.len() <= most {
    if text.len() <= as_an_aside(BY_SHAPE).bytes || room.whole > WHOLE_IN_TEXT {
    if text.len() <= whole {
    if walk.cut.get() {
    if why.is_empty() || shown_applied {
    if x.normal.is_none() && y.normal.is_none() && !whatever_they_show {
    impl Walk<'_> {
    Implicit,
    ImplicitBinders,
    in_a_tuple: bool,
    Internal,
    is_to_be_filled(e.value.as_ref(), around_a_value(e))
    is_to_be_filled(f.term.as_ref(), around_a_face(f))
    is_too_wide(e.ty.as_ref(), (room, (lead, tail + more)))
    is_too_wide(e.ty.as_ref(), around_a_hypothesis(e))
    is_too_wide(text, around) && text.is_some_and(|text| text.glued.len() <= around.0.bytes)
    items
    ItsOwnRun,
    j
    json!({
    json!({
    json!({
    json!({
    json!({
    json!({"declaration": c.declaration, "during": c.during.name(), "what": c.what})
    json!({"definition": a.definition, "declared_as": a.declared_as, "written_as": a.written_as, "may_unfold": a.may_unfold})
    json!({"file": file, "start": [l0, c0], "end": [l1, c1], "bytes": [s.start, s.end]})
    json!({"item": item, "levels": levels, "then": Vec::from_iter(call.then.iter().map(step))})
    kernel_views_of(
    label: bool,
    label: Option<(usize, &str)>,
    laid_out_placing(message, around, &as_antt_writes_it)
    laid_out_spelling(message, around, &|part| match part {
    LargeSolution,
    last_before_the_cut: usize,
    lead: &str,
    let (a, b) = (Printed::of(one.1, most), Printed::of(other.1, most));
    let (a, b): (Vec<&str>, Vec<&str>) = (own.split(' ').collect(), run.split(' ').collect());
    let (are, them, their) = match variables.len() {
    let (barred, nameless): (Vec<&Asked>, Vec<&Asked>) =
    let (bytes, has) = match text.ends_with(antt_text::print::CUT_MARKER) {
    let (dotted, rooted) = (
    let (end, _) = message.char_indices().find(|(i, c)| {
    let (from_a, to_a, from_b, to_b) = by_operators()
    let (from_a, to_a, from_b, to_b) = projected.map_or((from_a, to_a, from_b, to_b), |(p, q)| {
    let (half_a, half_b) = (a.quote(from_a, to_a, cap_a), b.quote(from_b, to_b, cap_b));
    let (head, mark) = cut.split_at(cut.rfind("…[cut: ").expect("it is longer than the room"));
    let (item, levels) = call.item();
    let (kept, held) = (
    let (l0, c0) = lines.line_col(src, s.start);
    let (l1, c1) = lines.line_col(src, s.end);
    let (left_out, barred): (Vec<&Asked>, Vec<&Asked>) =
    let (means, that) = match c.names.len() {
    let (mid_a, mid_b) = (a.len() - head - tail, b.len() - head - tail);
    let (more, so_on) = match c.names.len().saturating_sub(COVERED_SHOWN) {
    let (most, end) = DIFFERENCE_CAP;
    let (most, end) = DIFFERENCE_CAP;
    let (mut advice, mut found) = (advice.split('\n'), rest.split('\n'));
    let (mut all, mut from, mut quoted) = (Vec::new(), 0, false);
    let (mut all, mut from, mut quoted, mut said, mut depth) = (Vec::new(), 0, false, false, 0);
    let (mut at, mut before) = (0, ' ');
    let (mut at, mut opened, mut texts_close) = (margin, None, true);
    let (mut begins, mut closes_at) = (vec![margin], vec![None]);
    let (mut clauses, mut sentence) = (Vec::new(), found.next().unwrap_or_default());
    let (mut covered, mut of_the_numbers) = (false, false);
    let (mut i, mut j) = agree(&a, &b, &mut renamed, 0, 0);
    let (mut in_the_run, mut around) = (false, Vec::new());
    let (mut out, mut rest, mut quoted) = (String::with_capacity(words.len()), words, false);
    let (mut pieces, mut first_ends): (Vec<(String, usize)>, _) = (Vec::new(), None);
    let (mut pieces, mut from, mut quoted) = (Vec::new(), 0, false);
    let (mut quoted, mut depth) = (false, 0);
    let (mut quoted, mut depth, mut opens) = (false, 0usize, sentence.len());
    let (mut to_do, mut may_do, mut rest) = (Vec::new(), Vec::new(), String::new());
    let (n, rest) = rest.split_at(digits);
    let (native, barred): (Vec<&Asked>, Vec<&Asked>) =
    let (nx, ny) = (normal(x), normal(y));
    let (of_omega, barred): (Vec<&Asked>, Vec<&Asked>) =
    let (one, other) = (level(a, i)?, level(b, j)?);
    let (out_of_reach, others): (Vec<String>, Vec<String>) =
    let (Part::Term(term) | Part::Clipped(term, _)) = part else {
    let (q, module) = (
    let (room, (lead, tail)) = around_a_hypothesis(e);
    let (room, (lead, tail)) = around_a_hypothesis(e);
    let (shown, behind) = (crate::names::shown(name), behind_its_type(name, "T"));
    let (shown, behind) = (crate::names::shown(name), behind_its_type(name, ty));
    let (shown, behind) = (crate::names::shown(name), behind_its_type(name, ty));
    let (Some(stated), Some(ty)) = (stated_if_it_fits(e), &e.ty) else {
    let (Some(x), Some(y)) = (&one.1.goal, &other.1.goal) else {
    let (text, computed) = (
    let (to_paste, found): (Vec<_>, Vec<_>) = found.partition(is_to_paste);
    let (x, y) = (half(one.1, caps[0])?, half(other.1, caps[1])?);
    let (x, y) = (normal(one.1)?, normal(other.1)?);
    let [(shown_ty, ty_cut), (shown_body, body_cut)] =
    let [cap_a, cap_b] = caps_of_a_pair(
    let _ = std::io::stderr()
    let a_block = name.strip_suffix(".module.@generated");
    let a_name = |i: usize| {
    let a_text = tells(&nx, &ny) || tells(&ny, &nx);
    let abbreviation = match h.of_an_abbreviation {
    let advice = message.advice().map(text).unwrap_or_default();
    let advised = advice.next().map(|advice| bare(advice).to_string());
    let alike = |(k, g): (usize, &&Goal)| names(&all, k, false) == names(&g.uses, k, true);
    let alike = |lead: &str| {
    let all = |l: &[Asked]| names(&l.iter().collect::<Vec<_>>());
    let alone = format!(
    let alone = |it: &(String, usize)| says_where_alone_they_differ(&it.0) && it.0.len() < LINE;
    let another = |e: &Edit| e.slot_type.glued != o.ty.glued;
    let apart = |c: char| c.is_whitespace() || "(){}⦃⦄,;".contains(c);
    let as_a_module = match c.rooted {
    let as_antt_writes_it = |place: &crate::message::Place| {
    let as_declared = |l: &[&Asked]| {
    let as_stated = Entry {
    let as_written = match (h.as_declared, nameless_here.is_empty(), &h.line) {
    let at = [". ", " — ", "; ", ": "]
    let at_a_cut = at_the_cut_of(&a, i, spelled(&b, j, |x, y| (x, y)))
    let at_natives = |word: &str| {
    let at_the_cut_of = |p: &Printed<'_>, k: usize, whole: Option<&str>| {
    let before = if to_do.is_empty() { around } else { 2 };
    let before_what_it_quotes = clause.split('`').next().unwrap_or_default();
    let before_what_it_quotes = clause.split('`').next().unwrap_or_default();
    let behind_a_name = crate::names::written(&format!("T.{name}")).into_owned();
    let below = marks_in(&blanks_that_wait(g).join("\n"));
    let beneath = beneath_binders(&names[0], &names[1])
    let beneath = match &*pointed.beneath_said {
    let beneath = |names: &[&str]| match names {
    let beside = marks_in(&context_lines_in(g, room).join("\n"));
    let beside = walk.beside.take();
    let both = |beside| shown(&a, beside).zip(shown(&b, beside));
    let both: Vec<String> = passed_over.into_iter().chain(open).collect();
    let brackets = match names.iter().any(|x| x.instance) {
    let brackets = |p: &Printed<'_>, k: usize| {
    let by_brackets = if a.over(i) || b.over(j) {
    let by_operators = || {
    let by_place = table.kernel_by_place(file);
    let caps = caps_of_a_pair(
    let closed = elide_middle_at(&o.ty.glued, CLOSED_CAP.0, CLOSED_CAP.1);
    let comma = if what.ends_with(NOT_CONFIRMED) {
    let computed = (whole_in_lines(&e.ty, &e.ty_lines, room)).map_or_else(
    let content = antt_text::digest::Digests::default();
    let cut = a.cut || b.cut;
    let cut = in_text(text, &TextRoom { whole, ..*room });
    let cut = ty_cut || body_cut;
    let cut = |line: String, note: Option<String>| {
    let cut = |side: &&String| side.ends_with(antt_text::print::CUT_MARKER);
    let debug = format!("{what:?}").replace("\\n", " ").replace("\\t", " ");
    let digits = rest.len() - rest.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let dropped = |shown: usize| message.len().saturating_sub(shown);
    let each = |write: &dyn Fn(&str) -> String| {
    let end = if k == 1 {
    let end = normal[..end].rfind(' ').unwrap_or(end);
    let end = |k: usize| begins.get(k + 1).copied().unwrap_or(line.len());
    let ends = (a.len(), b.len());
    let ends = |s: &str| {
    let entry = |e: &Entry| {
    let face = in_text(&f.face, room);
    let failed = match missing.len() {
    let field = |r: &RecordInScope, k: usize| {
    let figures = met.figures();
    let first = cut;
    let first_line_whole = |block: &String| {
    let fits = [(1, 1), (1, 0), (0, 1), (0, 0)].into_iter().find_map(both);
    let fits = |laid: &&ByShape| {
    let fits = |piece: &str| before + piece.len() <= LINE;
    let from = |at: usize| {
    let further = (margin + 2).max(4);
    let gives_way = (g.by_shape.as_ref())
    let goes_on = match (i < a.len(), j < b.len()) {
    let had = match &h.line {
    let half = |part, (most, end)| {
    let halves = |said: &str| match said.split('`').collect::<Vec<_>>()[..] {
    let hashes = |id: DefId, d: &Def| {
    let head = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let head = brief_spans(&message[..end]);
    let head = format!(
    let head = |part: &str| {
    let heads = |x: &str, y: &str| {
    let how = match !passed && only(to_a, to_b) {
    let imports: Vec<Value> = (message.found().iter())
    let is = |i: usize, what: &str| i < n && token(i) == what;
    let is_to_paste = |line: &&str| line.get(1..).is_some_and(|it| it.starts_with(TO_PASTE));
    let items = crate::items::KernelItems::of(&checked.globals);
    let items = item_ends(token, groups);
    let kind = if rest.starts_with(" stands for ") {
    let label = first_ends.map(|at| (at, label));
    let laid_out = (g.computed.as_ref()).or(g.goal.as_ref().map(|t| &t.glued));
    let last = text.rsplit('\n').next().map_or(0, str::len);
    let later = filled(&lines.split_off(lines.len().min(1)).join("\n"));
    let lead = "boundary ".len() + f.face.len() + " ↦ ".len();
    let lead = crate::names::written(&e.name).len() + " ≔ ".len();
    let led_to = match h.leads_to.is_empty() {
    let level = |p: &Printed<'_>, k: usize| {
    let line = |(first, more): &(&Obligation, Vec<&str>)| {
    let lines = [
    let lines = out.split('\n').map(|line| match stays(line) {
    let lines = text.split('\n').map(|line| match line.len() > LATER_LINE {
    let lines: Vec<String> = lines.iter().map(crate::names::use_line).collect();
    let list = |l: &[Asked]| l.iter().map(asked_json).collect::<Vec<_>>();
    let listed = ([Some(message.found()), message.advice()]
    let listed = ([Some(message.found()), message.advice()].into_iter())
    let listed = |names: &[std::sync::Arc<str>]| {
    let lists_them = matches!(h.outcome, HelpOutcome::Admitted | HelpOutcome::HolesLeft);
    let margin = line.len() - line.trim_start_matches(' ').len();
    let marks = marks_in(&out);
    let marks = shown.replace("\\\\", "").replace("\\\"", "");
    let masked = |part: &Part| {
    let message = own_sentence(message);
    let missing: Vec<String> = [one, other]
    let more = match leaves.len().saturating_sub(named.len()) {
    let more = tried.len().saturating_sub(TRIED_SHOWN);
    let more = |n: u32, what: &str| (n > 0).then(|| format!("… and {n} more {what}"));
    let most = a.len().min(b.len()) - head;
    let mut all: Vec<Import> = Vec::new();
    let mut asks_for: crate::hash::TextMap<&str, usize> = Default::default();
    let mut before = None;
    let mut beside = lines_beside_the_context(g);
    let mut bound: Vec<Option<Bound>> = vec![None; n];
    let mut by: std::collections::BTreeMap<&crate::session::RestedOn, Vec<&str>> =
    let mut chars = text.char_indices().peekable();
    let mut cut = false;
    let mut cut = most;
    let mut cut = shown != message;
    let mut cut = SHOWN_CAP.min(whole);
    let mut cut = SUMMARY_CAP;
    let mut elims = vec![0u8];
    let mut end = message.find('\n').unwrap_or(message.len());
    let mut end = UNLIKE_CAP;
    let mut entry = json!({
    let mut entry = json!({"text": text[..keep], "in": within});
    let mut head = most - end;
    let mut head = whole(&walk, message, matter, DEEPEST);
    let mut items = vec![n; n + 1];
    let mut j = json!({"name": &*a.name, "what": a.what, "type": shown_ty, "body": shown_body});
    let mut keep = text.len().min(each).min(*room);
    let mut later = (i, j, renamed.clone());
    let mut later: Vec<((&str, String), Vec<usize>)> = Vec::new();
    let mut left = if abridged { SHOWN_CAP } else { usize::MAX };
    let mut lines = Lines::new(&words, style, antt_terms::StackBudget::UNLIMITED);
    let mut lines = unmasked(pieces_in_lines(&pieces, around, true, None));
    let mut lines: Vec<(&Obligation, Vec<&str>)> = Vec::new();
    let mut lines: Vec<String> = Vec::new();
    let mut marks = Marks::default();
    let mut names = [
    let mut notes = Vec::new();
    let mut o = json!({
    let mut o = json!({
    let mut o = json!({"why": why.name()});
    let mut o = match &s.normal {
    let mut o = reason_json(&refused.why);
    let mut out = goal_type_forms(g, columns, room);
    let mut out = line[..margin].to_string();
    let mut out = String::new();
    let mut out = String::new();
    let mut out = String::with_capacity(message.len().min(SHOWN_CAP));
    let mut out = String::with_capacity(s.len().min(SUMMARY_CAP * 2));
    let mut out = Vec::with_capacity(obligations.len());
    let mut out: String = (g.shows.iter().take(HOLES_SHOWN))
    let mut out: Vec<Cascade> = Vec::new();
    let mut out: Vec<String> = (g.context.iter())
    let mut pieces = vec![(to_do.join("; "), usize::MAX)];
    let mut pieces: Vec<(String, usize, &str)> = (pieces.iter().enumerate())
    let mut prose = split_outside_quotes(sentence, " — ").into_iter();
    let mut quoted = false;
    let mut reason = reason_json(&not_had.why);
    let mut renamed = Renamed::default();
    let mut rest = message;
    let mut rest = message;
    let mut rest = s;
    let mut said: Vec<(&Obligation, Decided<'_>)> = Vec::new();
    let mut shut = String::new();
    let mut tail = s.len() - end;
    let mut terms = Vec::new();
    let mut tried: Vec<String> = Vec::new();
    let n = groups.len() - 1;
    let n = items.len() - 1;
    let name = crate::names::shown(name);
    let name = crate::names::shown(name);
    let name = crate::names::spelled(name);
    let name = crate::names::spelled(name);
    let name = crate::names::written(&e.name);
    let name = match a_block {
    let name = whole.strip_prefix("Prim.Native.Nat.");
    let name_of = |r: ItemRef| (crate::items::KernelItems::of(g).name_of(r)).map(|n| n.to_string());
    let named = note.strip_prefix('`').and_then(|rest| rest.split_once('`'));
    let named = |p: &Printed<'_>, k: usize| {
    let named: Vec<String> = leaves
    let nameless_here: Vec<&Asked> = (h.added.iter())
    let names = match &pointed.stuck_on[..] {
    let names = |l: &[&Asked]| {
    let names = |lines: &[Import], k: usize, every_part: bool| {
    let names_the_one_place = (clauses.first())
    let needed = lines.iter().map(needed);
    let needed = |line: &Import| Import {
    let no_line = match (&h.line, h.runs) {
    let none_as_printed = !clauses
    let normal = |side: &Goal| {
    let normal = |side: &Shown| side.normal.clone().unwrap_or_else(|| side.glued.clone());
    let not_had = (message.found().iter())
    let not_whole = g.computed.is_some() && whole_line.is_none();
    let note = e
    let note = e.note.as_ref().map_or(0, |n| n.len() + "  ()".len());
    let note = with_its_texts_masked(note);
    let of = |axiom: &crate::session::RestedOn| {
    let one_edit = |a: &Obligation, b: &Obligation| {
    let only = |to_a: usize, to_b: usize| {
    let open =
    let open = (!places.is_empty()).then(|| format!("{} {stand}", ticked(places)));
    let opened = |e: &Entry| {
    let page = "antt's docs/native-extensions.md";
    let pair = match c.kind {
    let part_end = |i: usize| match token(i) {
    let parts = [
    let passed = loop {
    let passed_over = (!variables.is_empty()).then(|| format!(
    let place = match from_a {
    let plain: Vec<String> = (names.iter())
    let projected = (brackets(&a, i).into_iter().zip(brackets(&b, j))).find(|(p, q)| {
    let quoted = |names: &[&str]| {
    let quoted = |side: &str| match is_short_but_for_a_text(side) {
    let quoted: Vec<String> = names
    let reaches = |name: &str, which: &str, remedy: &str| {
    let refused = message.found().iter().find_map(|part| match part {
    let rest = elsewhere.map_or(String::new(), |it| format!("; {it} has {has}"));
    let rest = note.strip_prefix('?')?;
    let rest = s.len() - cut;
    let rest_of_head = head.len() - at;
    let runs = match h.runs {
    let said = differ(
    let said = the_one_pair(what, (one.0, &x), (other.0, &y), places);
    let set_in = |(k, line): (usize, &str)| match k == 0 || line.is_empty() || line.starts_with(' ')
    let short = |side: &str| elide_middle_at(side, TRIED_CAP.0, TRIED_CAP.1);
    let short_of =
    let shown = (gives_way.as_ref()).or(g.by_shape.as_ref().filter(fits));
    let shown = abridged(message);
    let shown = crate::names::shown(name);
    let shown = |name: &&String| {
    let shown = |name: &str| format!("`{}`", crate::names::shown(name));
    let shown = |w: &[&str], (before, after): (usize, usize)| {
    let shown: Vec<String> = binders.iter().map(|b| b.shown()).collect();
    let shown: Vec<String> = goals.iter().map(|g| goal_text_after(g, None)).collect();
    let shown_applied = obligations.iter().any(|o| {
    let skipped: antt_text::hashed::TextMap<&str, usize> = (decls.iter().enumerate())
    let so = match says_so {
    let Some(advice) = advice else { return };
    let Some(entries) = o.get_mut("terms").and_then(Value::as_array_mut) else {
    let Some(matter) = message.matter() else {
    let spelled = |q: &Printed<'s>, l: usize, side: fn(&'s str, &'s str) -> (&'s str, &'s str)| {
    let stand = match places.len() {
    let stated = match is_whole_within(&t.glued, room.whole) {
    let stays = |line: &str| line.len() > as_an_aside(BY_SHAPE).bytes || line.contains("…[cut");
    let step = |it: &Then| match it {
    let style = Style {
    let supposed = (message.added().iter()).find_map(|added| match added {
    let tail = (a
    let tells = |one: &str, other: &str| {
    let terms = terms_within(message, TERM_CAP, TERMS_CAP);
    let text = crate::message::antt_syntax::term(term);
    let text = shown.find('"').zip(shown.rfind('"'));
    let text = |parts: &[Part]| -> String { parts.iter().map(masked).collect() };
    let TextRoom { whole, elsewhere } = *room;
    let the_two = format!("{COMPUTED} two {what}");
    let ticked = |names: &[String]| {
    let times = match places {
    let to_match = match (written, in_a_tuple) {
    let to_match = match written {
    let to_paste: Vec<String> = match supposed {
    let tried = format!("{runs} of this declaration");
    let under = c
    let unfolded_too = (g.goal.as_ref())
    let until = match &h.line {
    let walk = Walk {
    let was_cut = lines
    let what = &o.origin.describe;
    let whole = (usize::MAX - 24, 0);
    let whole = abridged(&whole).replace(BACKTICK_IN_A_TERM, "`");
    let whole = antt_syntax::message_spelling(message, &|part| Some(masked(part)));
    let whole = room.whole.min(150);
    let whole: Vec<String> = whole.split('\n').enumerate().map(set_in).collect();
    let whole_line = laid_out.filter(|form| is_whole_within(form, room.whole));
    let whole_name = |a: &Asked| {
    let whose = match (&h.outcome, h.runs) {
    let why = closed_over_text(o);
    let why = match (c.kind, &c.stuck) {
    let window = &head[..cut];
    let word = |k: usize| Word {
    let words = (texts.flat_map(|text| text.split(apart)))
    let words = words.map(|it| crate::names::spelled(antt_text::show::first_name(it)));
    let words: crate::hash::TextSet<_> = words.collect();
    let words: Vec<Word> = (0..begins.len()).map(word).collect();
    Level,
    Level,
    LevelNonUnitary,
    levels: bool,
    Lifted,
    lines
    lines
    lines.collect::<Vec<_>>().join("\n")
    lines.collect::<Vec<_>>().join("\n")
    lines.extend(later.lines().map(str::to_string));
    lines.fill(margin);
    lines.iter().map(line).collect()
    lines: &'l Option<Vec<String>>,
    lines: &[crate::message::Import],
    lines: &[crate::message::Import],
    lines: &LineMap,
    lines: 400,
    lines_of_what_was_tried(o.constraints.iter())
    lines_shown(lines, texts, true)
    loop {
    marks
    marks_in(text).form.then_some(A_FORMS_CONSTANT)
    match &c.through {
    match &f.term {
    match &h.outcome {
    match &s.normal {
    match &text[from..to] {
    match &w.met {
    match (&e.ty, &e.value) {
    match (&g.goal, shown, &g.unreachable) {
    match (&pointed.pair, names) {
    match (&quoted[..], names.len()) {
    match (covered, of_the_numbers) {
    match (g.unfolded_lines.as_deref()).filter(|_| normal.len() <= room.whole) {
    match (one, other) {
    match a_computed_form {
    match bare(sentence).ends_with(')') {
    match e.value {
    match last + "  ".len() + computed.len() <= BY_SHAPE.width {
    match laws {
    match leaves {
    match lines {
    match lines_needed(&g.uses, std::iter::once(shown)) {
    match m.placed(s) {
    match message.advice_may_not_bear() {
    match more {
    match n {
    match names {
    match names {
    match one <= other {
    match r {
    match s {
    match said.strip_suffix(": ") {
    match v {
    match w {
    match why {
    match word.find('.') {
    MayNot,
    message.contains(&format!(
    message: &crate::message::Message,
    message: &crate::message::Message,
    message: &crate::message::Message,
    message: &crate::message::Message,
    metavariables_shown(&debug, shown)
    most: usize,
    mut i: usize,
    mut j: usize,
    mut room: usize,
    name.is_some_and(|it| ["◌+◌", "◌-◌", "◌*◌", "min", "max"].contains(&it))
    name: &str,
    name: &str,
    name: &str,
    named.map_or("", |(_, after)| after)
    native_laws_in_words(&native_laws(operations)).to_string()
    near: &str,
    needed.filter(|line| !line.names.is_empty()).collect()
    NeverHolds,
    None,
    NonLinear,
    NonPatternSpine,
    not_reached: bool,
    NotChecked,
    notes
    NotInvertible,
    NotKnown(String),
    NoTypesRecorded,
    o
    o
    o
    o
    o
    o: &mut Value,
    o["matter"] = keys_sorted(head.into());
    o["message"] = json!(shown);
    o["written"] = json!(refused.written);
    obligation_lines(o, true)
    obligations: &[Obligation],
    Occurs,
    OccursUnread,
    of_the_first: crate::hash::Map<&'s str, Vec<usize>>,
    of_the_second: crate::hash::Map<&'s str, Vec<usize>>,
    one: (&str, &'s str),
    one: (&str, &crate::message::Part),
    one: (&str, &crate::message::Part),
    one: (&str, &crate::message::Part),
    one: (&str, &Goal),
    one: (&str, &Goal),
    one: (&str, &str),
    operations: impl IntoIterator<Item = &'a str>,
    other: (&str, &'s str),
    other: (&str, &crate::message::Part),
    other: (&str, &crate::message::Part),
    other: (&str, &crate::message::Part),
    other: (&str, &Goal),
    other: (&str, &Goal),
    other: (&str, &str),
    out
    out
    out
    out
    out
    out
    out
    out
    out + rest
    out.extend(beside);
    out.iter().map(first_line_whole).collect()
    out.push('\n');
    out.push_str("  ⊢ ");
    out.push_str(&goal_type_text_in(g, 4, room));
    out.push_str(&line_of_names(g, &out, 4));
    out.push_str(rest);
    out.push_str(rest);
    out.retain(|block| !block.is_empty());
    own_scope: crate::message::OwnScope,
    PatternRead,
    piece.trim_start_matches(joins).trim_end_matches(joins)
    pieces
    pieces.extend(
    pieces.extend(clauses);
    pieces.extend(may_do);
    pieces.push(&text[from..]);
    pieces: &[(String, usize)],
    Placeholder,
    places: usize,
    places: usize,
    pointed: &crate::elab::refused::Pointed,
    Prf,
    PrintingWhatWasBuilt,
    ProbeNotJudged,
    Projected,
    Pruned,
    PruneIllTyped,
    pub actual: Option<String>,
    pub added: Vec<Asked>,
    pub apart_at: Option<(String, String)>,
    pub as_declared: bool,
    pub asks_still: Vec<Asked>,
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub auxiliaries: Vec<(String, String, Option<String>)>,
    pub behind_package: bool,
    pub binder: Option<String>,
    pub body_hash: Option<String>,
    pub boundary: Vec<Face>,
    pub by_shape: Option<ByShape>,
    pub cofibration: Option<String>,
    pub computed: Option<String>,
    pub const ALL: [CaughtDuring; 9] = [
    pub const ALL: [DeclKind; 6] = [
    pub const ALL: [NoteKind; 23] = [
    pub constraints: Vec<ConstraintRef>,
    pub context: Vec<Entry>,
    pub counted: bool,
    pub cut: bool,
    pub cut: bool,
    pub decided_by: Vec<Edit>,
    pub decides: Vec<Obligation>,
    pub declaration: String,
    pub declared_as: Option<String>,
    pub declares: String,
    pub definition: String,
    pub depends_on: Vec<String>,
    pub describe: String,
    pub doing: String,
    pub during: CaughtDuring,
    pub edit: String,
    pub elsewhere: Option<&'a str>,
    pub error: Option<String>,
    pub expected: Option<String>,
    pub face: String,
    pub field: bool,
    pub fields: Vec<FieldLine>,
    pub first: usize,
    pub fits: bool,
    pub fn context_text(&self) -> String {
    pub fn from_name(name: &str) -> Option<DeclKind> {
    pub fn from_name(name: &str) -> Option<OriginKind> {
    pub fn goal_text(&self) -> String {
    pub fn holds(d: &crate::session::DeclReport) -> bool {
    pub fn is_a_warning(self) -> bool {
    pub fn key(self) -> &'static str {
    pub fn name(&self) -> &'static str {
    pub fn name(&self) -> String {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> Option<&'static str> {
    pub fn new(at: Span, kind: NoteKind, words: impl Into<String>) -> Note {
    pub fn new(kind: ConstraintKind, lhs: String, rhs: String, site: Span, stuck: Stuck) -> Self {
    pub fn noted(&self) -> (Note, Option<Note>) {
    pub fn notes(&self) -> ((Span, String), Option<(Span, String)>) {
    pub fn of(laid: antt_text::show::ByShape, is_out_of_scope: &dyn Fn(&str) -> bool) -> ByShape {
    pub fn of_key(key: &str) -> Option<NoteKind> {
    pub fn pair(glued: String, normal: String) -> Shown {
    pub fn pastes_back(&self) -> bool {
    pub fn probe_error(&self) -> Option<&str> {
    pub fn projection(&self, labels: &[String]) -> String {
    pub fn spelled(&self) -> (Span, String) {
    pub fn term(&self, field: &FieldLine) -> String {
    pub fn text(s: impl Into<String>) -> Shown {
    pub fn words(&self) -> String {
    pub fn words(&self, decls: &[crate::session::DeclReport], shown: usize) -> String {
    pub folded: bool,
    pub form: bool,
    pub found_no_proof: bool,
    pub from: Option<String>,
    pub glued: String,
    pub goal: Option<Shown>,
    pub head: Option<String>,
    pub hidden: bool,
    pub id: String,
    pub id: String,
    pub implicit: Vec<crate::ast::ImplicitBinder>,
    pub in_marks: Vec<String>,
    pub in_scope: bool,
    pub in_the_header: bool,
    pub interface_hash: String,
    pub is_the_call: bool,
    pub item: &'static str,
    pub item: bool,
    pub kind: ConstraintKind,
    pub kind: crate::elab::error::ElabErrorKind,
    pub kind: EntryKind,
    pub kind: NoteKind,
    pub kind: OriginKind,
    pub labels: Vec<String>,
    pub labels: Vec<String>,
    pub leads_to: Vec<Asked>,
    pub left_blank: bool,
    pub left_out: bool,
    pub left_out: u32,
    pub lent: Vec<String>,
    pub lhs: String,
    pub limit: Option<usize>,
    pub line: Option<String>,
    pub line: String,
    pub lines: Option<Vec<String>>,
    pub lines: Vec<String>,
    pub may_unfold: bool,
    pub members: Vec<String>,
    pub message: crate::message::Message,
    pub met_before_a_stop: bool,
    pub module: String,
    pub mounted: Option<String>,
    pub n: u32,
    pub name: Option<String>,
    pub name: Option<String>,
    pub name: String,
    pub name: String,
    pub named: String,
    pub no_use_line: Vec<String>,
    pub normal: Option<String>,
    pub normal_note: Option<String>,
    pub note: Option<String>,
    pub note: Option<String>,
    pub number: u32,
    pub of_a_mismatch: bool,
    pub of_an_abbreviation: bool,
    pub on_the_line: Option<Vec<String>>,
    pub opened: Vec<Entry>,
    pub opened_left_out: u32,
    pub origin: Origin,
    pub out_of_scope: Vec<String>,
    pub outcome: HelpOutcome,
    pub owed: Vec<Waiting>,
    pub parts: PartsAtAHole,
    pub paths: Vec<Vec<String>>,
    pub paths_are_whole: bool,
    pub place: Option<WaitedFor>,
    pub probe: Option<Probe>,
    pub projections: Option<Vec<Projection>>,
    pub record: String,
    pub records: Vec<RecordInScope>,
    pub refusal: Option<Refusal>,
    pub refusal: Option<String>,
    pub refused_alike: bool,
    pub related: Vec<crate::elab::error::Related>,
    pub rhs: String,
    pub room: usize,
    pub root: String,
    pub runs: u32,
    pub said: String,
    pub shows: Vec<ShownHole>,
    pub shut: Vec<Asked>,
    pub site: Span,
    pub site: Span,
    pub site: Span,
    pub site: Span,
    pub slot_type: Shown,
    pub sorts: Vec<String>,
    pub span: Span,
    pub span: Span,
    pub span: Span,
    pub stated: Option<String>,
    pub stated_from: Vec<String>,
    pub stated_lines: Option<Vec<String>>,
    pub steps: u64,
    pub steps: u64,
    pub stuck: Stuck,
    pub term: Option<(u64, Option<u64>)>,
    pub term: Option<Shown>,
    pub text: String,
    pub then: String,
    pub ty: Option<Shown>,
    pub ty: Shown,
    pub ty: Shown,
    pub ty_lines: Option<Vec<String>>,
    pub unchecked: Option<String>,
    pub under: Option<String>,
    pub under: String,
    pub under_other_binders: bool,
    pub under_what_is_shown: bool,
    pub unfolded_lines: Option<Vec<String>>,
    pub unfolding: Vec<String>,
    pub unreachable: Option<String>,
    pub uses: Vec<crate::message::Import>,
    pub uses: Vec<String>,
    pub value: Option<Shown>,
    pub value_is_spare: bool,
    pub value_lines: Option<Vec<String>>,
    pub variable: String,
    pub variable: String,
    pub waiting: Vec<Waiting>,
    pub what: String,
    pub what: String,
    pub whole: bool,
    pub whole: usize,
    pub whose: Option<Origin>,
    pub with_use_lines: Option<WithUseLines>,
    pub written_as: Option<String>,
    pub(crate) fn at(src: &str, site: Span) -> Waiting {
    pub(crate) fn fill_in_its_value(&mut self, value: String, held_a_form: bool) {
    pub(crate) fn in_the_scope(&mut self, scope: crate::message::OwnScope) {
    pub(crate) fn joins(mut self, told: &mut Vec<Note>) {
    pub(crate) fn keep_a_value_with_a_form(&mut self) {
    pub(crate) fn keep_what_tells_of_a_form(&mut self) {
    pub(crate) fn metavariables_shown(&self) -> crate::hash::Set<u32> {
    pub(crate) fn module(&self) -> Option<&str> {
    pub(crate) fn new(
    pub(crate) fn prints(&self) -> impl Iterator<Item = &str> {
    pub(crate) fn prints(&self) -> impl Iterator<Item = &str> {
    pub(crate) fn set_glued(&mut self, glued: String) {
    pub(crate) fn set_normal(&mut self, normal: String) {
    pub(crate) fn strip(&mut self) {
    pub(crate) fn through(&mut self, declares: &str, passer: &str, under: &str) -> bool {
    pub(crate) fn two_sides_wait_on_native_operations_alone(&self) -> bool {
    pub(crate) fn waits_on_native_operations_alone(&self) -> bool {
    pub(crate) fn written_here(&mut self, declares: &str, declared: &str, here: &str) {
    pub(crate) made_from: Vec<UseAs>,
    pub(crate) names: Vec<LineName>,
    pub(crate) of_the_header: Vec<String>,
    quoted: bool,
    read: usize,
    ReadingBackWhatTheCacheWrote,
    reason
    reason = "it lists the kernel's items for a report, between groups or after the end, never inside a group's elaboration"
    reason["module"] = json!(not_had.module);
    Record,
    Recording,
    Refined,
    Rejected,
    related: &[crate::elab::error::Related],
    renamed: &mut Renamed<'s>,
    rest
    ResultDetermined,
    room: &TextRoom<'_>,
    s.push_str(&format!("…[+{rest} bytes]"));
    s.truncate(cut);
    s: Span,
    Scope,
    scope: (usize, usize),
    ScopeUnread,
    sentence.char_indices().find_map(|(i, c)| {
    Set,
    ShowingAComparison,
    shown_text_in(s, &TextRoom::default())
    SignatureNotAdmitted,
    SolvedLate,
    Some((&message[..end], &message[end + 2..]))
    Some((n.parse().ok()?, kind))
    Some(format!("{COMPUTED} {is} one begins `{} …`", &normal[..end]))
    Some(on_a_number(note)?.0)
    spans: Vec<(usize, usize)>,
    spelled: &dyn Fn(&crate::message::Part) -> Option<String>,
    src: &str,
    StillRefused,
    struct Walk<'a> {
    StuckElimination,
    table: &crate::elab::Table,
    Tactic,
    TacticChoseData,
    TacticIdleEntry,
    TacticReadByOthers,
    Term,
    terms
    TermWaits,
    text.is_some_and(|(from, to)| shown.len() - (to - from) <= BESIDE_A_TEXT)
    text.is_some_and(|text| lead + text.glued.len() + tail > room.width)
    text.len() <= bytes.min(GOAL_CAP)
    text.split(|c: char| c.is_whitespace() || "(){}⦃⦄[];,`".contains(c))
    text: &'s str,
    text: &Option<Shown>,
    texts: impl Iterator<Item = &'t str>,
    texts: impl Iterator<Item = &'t str>,
    to_do.retain(|what| !what.is_empty());
    tried
    tried.truncate(TRIED_SHOWN);
    ty: &str,
    ty: &str,
    type Decided<'a> = (Vec<(&'a str, Span)>, Option<&'a str>);
    Type,
    TypeNotKnown,
    types.iter().all(|it| it.len() > 1000)
    UnderFace(String),
    UnfoldedSince,
    UnfoldingHelp,
    UnfoldsNothing,
    Universe,
    unmasked(pieces_in_lines(&pieces, before, false, label))
    use antt_terms::globals::{Def, DefBody, ItemRef};
    use antt_terms::store::Resource;
    use antt_terms::syntax::DefId;
    use antt_terms::syntax::{ArenaFull, ArenaTable};
    use antt_text::atoms::{ESCAPE_CLOSE, ESCAPE_OPEN};
    use antt_text::lines::{Break, Joint, Lines, Style, Word};
    use antt_text::names::Made;
    use antt_text::show::Node;
    use crate::elab::error::Related;
    use crate::elab::error::Then;
    use crate::elab::KernelRef;
    use crate::matter::reason::NativeLaws;
    use crate::matter::reason::NativeLaws;
    use crate::matter::{Data, Datum, Shaped, ShownTerm};
    use crate::message::Import;
    use crate::message::Import;
    use crate::message::Part;
    use crate::message::words;
    use crate::message::words;
    use crate::message::words;
    use crate::message::{Part, antt_syntax};
    use crate::message::{Part, antt_syntax};
    use crate::message::{StoppedBy, WhyNot};
    use crate::session::native_walk::Met;
    use crate::session::native_walk::Met;
    use crate::session::Placed;
    use crate::session::Status;
    use crate::span::Span;
    use std::io::Write;
    use super::{
    v
    v.sort_all_objects();
    Value,
    VariableLikeAConstructor,
    WaitedFor,
    WaitingTerm,
    what: &str,
    what: &str,
    what: &str,
    what: &str,
    what: &str,
    what: &str,
    what: &str,
    whatever_they_show: bool,
    WhichRunIsTold,
    while !head.is_char_boundary(cut) {
    while !normal.is_char_boundary(end) {
    while !s.is_char_boundary(cut) {
    while !s.is_char_boundary(head) {
    while !s.is_char_boundary(tail) {
    while !text.is_char_boundary(cut) {
    while !text.is_char_boundary(keep) {
    while begins_with_a_clause(rest) {
    while let Some((clause, after)) = Some(sentence)
    while let Some((i, c)) = chars.next() {
    while let Some(at) = rest.find(['`', '"']) {
    while let Some(c) = line[at..].chars().next() {
    while let Some(c) = text[at..].chars().next() {
    while let Some(open) = rest.find('`') {
    while let Some(open) = rest.find('`') {
    whole.starts_with(crate::session::NATIVE_MODULE_PREFIX) && !whole.starts_with(ARITH)
    widen: bool,
    width: 190 - 6,
    width: BY_SHAPE.width - 2,
    with_long_spans_elided(message).len() <= SHOWN_CAP
    WithItsBlock,
    written: &dyn Fn(&crate::message::Place) -> String,
    written: Option<&str>,
    written: Option<&str>,
    {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if after_a_name(note).starts_with(" stands in ")
    } else if after_a_name(note).starts_with(CHOSE_DATA_NOTE) {
    } else if is_a_warning(note) {
    } else if note.starts_with(IMPLICIT_BINDERS_NOTE) {
    } else if note.starts_with(LARGE_SOLUTION_NOTE) {
    } else if note.starts_with(PROBE_NOT_JUDGED_NOTE) {
    } else if note.starts_with(SOLVED_LATE_NOTE) {
    } else if rest.starts_with(" waits for ") {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    })
    })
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
    });
    });
    });
    });
    });
    });
    });
    });
    })?;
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
#[allow(
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[non_exhaustive]
) -> (usize, usize) {
) -> crate::matter::reason::NativeLaws {
) -> crate::message::Parts {
) -> crate::message::Parts {
) -> crate::message::Parts {
) -> Option<&'l [String]> {
) -> Option<String> {
) -> Option<String> {
) -> Option<String> {
) -> String {
) -> String {
) -> String {
) -> String {
) -> String {
) -> Value {
) -> Vec<crate::message::Import> {
) -> Vec<crate::message::Import> {
) -> Vec<Option<KernelView>> {
) -> Vec<String> {
) -> Vec<String> {
) -> Vec<String> {
) -> Vec<String> {
) -> Vec<Value> {
) -> Vec<Vec<Option<KernelView>>> {
) {
);
)]
// ------------------------------------------------------------------------------ JSON
// ------------------------------------------------------------------------------ text
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! derived from the same values: there is nothing in it that is not in the JSON (principle 4).
//! elaborated, and their two renderings: the JSON document `antt report` writes (the `*_json`
//! error are strings, not `Shown`/`Error`; `first_difference`, `mentions`, `lowering` and the
//! functions) and the text `antt check` and the editor show (the `*_text` functions). The text is
//! info tree are not built.
//! not the full syntactic path; `Shown.normal` is filled for a GOAL's type
//! only, after the declaration, in a small task of its own (`TaskCx::normal_forms`), and the
//! size cap counts bytes of the printed text; a constraint's sides and a probe's
//! the checker says about each declaration — the goals its holes left, the obligations its
//! The report's data (docs/elaborator/s7-report-and-formatter.md §7.1–§7.2): what one run of
//! The shapes follow §7.2 with the differences the chapter's "As built" paragraph lists — among
//! them: a goal's `id` is `<declaration>/?<k>` (`k`: its hole's number),
//! undetermined metavariables left, its errors — as plain values built while the declaration is
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///    ([`crate::message::Message::advice_may_not_bear`]). They do not lead: with none of 1 and 2 they change places with 4;
///    ([`shows_nothing`]); and where none of them begins "as printed" and the sentence fits its line, unless the first says "differ only where" and fits its line too;
///   `length {A = ℕ} []` decides the level of `A`'s universe. A line says so, before this one's own
///   as ?1, above`, and their `tried:` lines as if they were one obligation's.
///   edit is said once, with the first. A later one has "decided by the same edit as ?k, above" (with the type that it asks for, if that reads otherwise and holds no blank) and
///   edit. Not where `?k` stands deeper in that type: in `▢ : F (dbl ?k)` nothing can be read off it.
///   its own `tried:` lines. The same edit: the same words at the same place under the same note (a
///   level of its universe (`▢ : Type ?ℓk`), whatever is written there may decide this one too:
///   level's note says which of the list it is). Of four or more later ones at one place, all but
///   object, by `span`; a limit is its name; an advised import, a refused one and a module that bars a path are as under `imports`, `import_refused` and `not_had`;
///   one that antt did not write out is `{"not_written": why}`;
///   stand in the error's message.
///   syntax is `{"word", "open", "close", "export", "module"}`, whose `word` may be `null`; a level and a metavariable's name are strings; a number and a flag are themselves, but a signed number is a string of decimal digits; a place is a `Span`
///   two share a string: `AT: unsolved ?4, …, ?24 in \`NAME\`, 21 in all: decided by the same edit
/// ": " that joins it on. Each side is its label and a [`Goal`] that stands in for it: `goal` holds
/// "`a`", "`a` and `b`", "`a`, `b`, `c` and 4 more".
/// "a term of type `T` in place of `_`".
/// "a term of type `ℕ`" is `?0 : ℕ → ℕ`, and a `tried:` line has it as `?0 x`. (Not said of a part of
/// ("types"). Each side is a label ("expected") and its text. Empty when it would add nothing.
/// ([`crate::elab::modules::Carried`]).
/// ([`crate::elab::Table::native_warnings`]), each with its kind, its names as data and its words. Every name is the kernel's whole name. `met` is what the
/// ([`crate::message::antt_syntax::message_placing`]).
/// ([`crate::message::antt_syntax::message_spelling`]).
/// ([`crate::message::Since`]). `added` lists what was added as data, in order.
/// ([`crate::names::shown`]: `in` is written `«in»`). `at` puts a place into words,
/// ([`crate::scope::Admit::free_for_a_use_line`]), and a module has one name in all the notes of a file.
/// ([`crate::session::Checked::plugins`]).
/// ([`crate::session::DeclReport::auxiliary`]), by those names. The definitions GENERATED under a
/// ([`like_a_constructor_note`]).
/// ([`message_json`]), so the two agree as long as the whole-message cut at [`SHOWN_CAP`] falls
/// ([`message_json`]). Both keys are left out where the error advises nothing.
/// ([`SPAN_CAP`]). The metavariable's own type, closed over the whole context (in a section, every
/// ([`UnfoldingHelp::no_use_line`]), or has had a line name a module that passes the definitions on
/// ([`waiting_note_text`]); `"waited-for"` for the one that stands at what such a term waits for ([`waited_for_text`]), so that a
/// ([`what_they_compute_to`]); or the two computed texts agree as far as they are printed; or the two printed ones do
/// ([`where_they_differ_further_on`], [`what_they_compute_to`]). As far as a goal's text goes, less one byte: a copy that is told a goal's own cap shows what cannot be named unfolded wherever that
/// ([`where_they_differ`]), and nothing is said of what they compute to. `alike_as_quoted`: the two printed ones do as far as the message quotes them, and its clause was
/// ([`WithUseLines::through`]); it does not look at a definition of a built-in module. The
/// (`docs/elaborator/s4-bidirectional-rules.md` §4.7).
/// (`elab/seen.rs`), so a small cap costs marks as well as cuts. A bound is needed: a term is printed as a tree, whatever it shares.
/// (`session/words/unfolding_help.rs`).
/// (or, of a path in a front end's text that no line brings, that path), the names that the line brings in, `as` where it brings the module in under another name, and `line`, the line as antt writes it, which alone has the arguments of an applied module, or `…` for them. Left out where there is none.
/// (That two types are identical as printed, from end to end, is a finding.)
/// - `(x y : A) → B`, `(x : A) × B` and `{x : A} → B`, in scope after the bracket, so not in `A`. So too a λ's binder in brackets or braces.
/// - `let x : A = d in u`, in scope in `u`; `elim e as P [ c x {l = y} (z → h) ↦ t ]`, where `x`, `y`, `z` and `h` are in scope in `t`.
/// - `λ x {A} {B = b} (y : T) z. t`. In braces the binder is the last word: `{A}` binds `A`, and `{B = b}` binds `b` at the label `B`.
/// - a clause is an object with its own fields and, if its type is an enum, `form`, which of its forms it is: the variant's name, hyphened; a list is a list; what is absent is `null`;
/// - a clause that is not converted yet is `{"not_yet_data": tag}`, with nothing of its words, which would invite the parsing that this key is there to end;
/// - A line, `(i. A)`; a tube, `φ ↦ j. u`; a label of a record type, `record {x : A; y : B}`, in scope in the later fields' types ([`Bound::label`]), or the name behind it, `0 as x : A`.
/// - a message that the matter holds is `{"kind", "matter"}`: the kind that its error was of, and its own matter, in this same form, or `null` where it has none; its terms are among the error's `terms`, since its words
/// - a name is `{"spelled", "whole", "module", "out_of_reach"}`, the last three only where they are known or true;
/// - a term is `{"term": k}`, the `k`th of the error's `terms`, counted from 0, so that the caps on a term's length hold in one place; a term that the data hold and no word of the message shows is listed after the message's own, with `"in": "matter"`; `k` is `null` only of a term that holds what antt did not reach, which is never listed;
/// - Several parts of one argument are decided by one edit (`.holds_prop` and `.mono` of `{R}`). The
/// - the author's text is a string, or `null` for what a host built; a piece of declared syntax is a string, and so are a part of an operator's name, the token at which a stretch of antt text in a plug-in's syntax is to end, a sentence that a tactic gave in words alone and a file's path; an imported
/// - Where what ANOTHER obligation's edit asks for has this one for its type (`▢ : ?k`), or for the
/// 1. what to write or do: the parts that say so ([`crate::message::Part::ToDo`]), then the advice;
/// 2. each clause in front, on where two printed terms differ or on what they compute to. The sentence (4) comes before them where each of them shows nothing
/// 3. each hint that may not bear on what was found ([`crate::message::Part::MayDo`]), and advice that may not
/// 4. the message's own sentence;
/// 5. each remark that follows the sentence after a dash, and each aside.
/// [`cap`] for a text of a goal's record: to [`GOAL_CAP`] bytes.
/// [`CaughtDuring::ReadingBackWhatTheCacheWrote`].
/// [`constraint_text`] with each side abridged ([`TRIED_CAP`]): what a `tried:` line shows, in
/// [`context_lines`] for a host that chooses how much of a long text is shown ([`TextRoom`]).
/// [`crate::elab::error::Related::Beneath`]: those binders come first. That goes for the entries that [`matter_json`] has added as well, so this is called after it.
/// [`crate::elab::error::Related::RefusedAt`], which are known again as terms and not by their text: the list spells a term as the sentence does, and a
/// [`crate::session::check_modules`]): one list per module of `checked.modules`, in that order,
/// [`crate::session::CheckOptions::whole_types`]). It is there against a term that prints exponentially.
/// [`DIFFERENCE_CAP`] for the other.
/// [`elide_middle`] for a span that may keep `most` bytes, `end` of them its last.
/// [`Goal::opened`] and the fields of [`Goal::records`], each on one line that is cut to [`BY_SHAPE`]'s width, and how many of each are left out.
/// [`Goal::stated_lines`], if the room shows all of the stated type `t`.
/// [`goal_text`] for a host that chooses how much of a long text is shown ([`TextRoom`]).
/// [`goal_text`] with [`lines_beside_the_context`], as `antt check` prints it. They are not repeated where `before`, the goal printed last, has the same.
/// [`goal_type_text_behind`] for a host that chooses how much of a long text is shown ([`TextRoom`]).
/// [`goal_type_text_behind`], less the lines on marked names.
/// [`goal_type_text`] for a caller that writes `columns` columns before it: each line after the first is set so far in.
/// [`hypothesis_is_wide`], were the type `more` bytes longer.
/// [`in_text`] for a text that the reader can do without: if it is longer than [`LINES_OF_AN_ASIDE`] hold, it is cut to a line, and the mark of the cut stands on the next (`next`: a line
/// [`is_too_wide`], and not too long for the room.
/// [`kernel_views`] for a LIBRARY session ([`crate::session::check_library`],
/// [`kernel_views`] over the pieces every kind of session hands out: the kernel session, the
/// [`KernelView`] for each of `checked`'s own declarations, in their order; `None` where the
/// [`laid_out`] with each part spelled as `spelled` spells it, and as antt does where that gives `None`
/// [`laid_out`] with each place that the message names written as `written` writes it
/// [`like_a_constructor_note`] for the tuple pattern, or the record's pattern, of a λ or a `let`. Such a pattern holds names, `_` and patterns of those two kinds alone, so the constructor cannot be written
/// [`like_a_constructor_note`] where the constructor's name, `near`, is spelled nearly as the variable's. `written`: how the file can write the constructor, if it can.
/// [`like_a_constructor_note`] where the file cannot write the type, so that `ty` is a mark: then it cannot write the constructor behind the type.
/// [`like_a_constructor_note`] where the variable only begins with a capital, as each constructor of `ty` does.
/// [`LIKE_A_CONSTRUCTOR_NOTE`], [`LIKE_A_DEFINITION_NOTE`] or [`AT_A_DEAR_TYPE_NOTE`], which is a warning ([`is_a_warning`]), so that a front end can label it; `"waiting-term"` for one that says what a metavariable stands for
/// [`lines_needed`]. Unless `every_part`, one part that is shown is enough to count an operator.
/// [`metavariables_shown`] of every string in a structure, through the structure's `Debug` form,
/// [`native_operations`]'s words for each.
/// [`NoteKind::is_a_warning`] read off a note's words, for whoever has the words alone.
/// [`NoteKind::name`] read off a note's words, for whoever has the words alone; whoever has the [`Note`] goes by its kind. A note's `kind` in `antt report`, for a note that has one: `"internal"` for a note that begins
/// [`obligation_text`], but for the three things below. `name` is the declaration's name as its report
/// [`obligation_text`]. `shown_applied`: the text may show a metavariable applied to the variables in scope. If not, a type that is closed over them is left out.
/// [`own_sentence`] has dropped the clauses in front, and before
/// [`PRINT_CAP`] for a text of a goal's record: where its printer stops, so that the text with the printer's marker is within [`GOAL_CAP`].
/// [`Printed::groups`]. A scope ends where its item does ([`item_ends`]). The binders are those of the surface syntax as antt prints it (`antt_text::show`):
/// [`SHOWN_CAP`] bytes in all the rest is counted and not shown. What the cap drops is the end of the last pieces; the line of [`to_paste`] stands after them.
/// [`SHOWN_CAP`] bytes of each side.
/// [`span_json`] for the place `s` in the report of the module `m`, over whose `src` `lines` is. In a module that its plug-in builds, a written
/// [`terms_json`]'s list, with at most `each` bytes of a term and `room` bytes of them all.
/// [`TextRoom::default`]. A host that prints goals for readers of its own may choose: it holds the record, with up to [`GOAL_CAP`] bytes of each text, so it can
/// [`the_one_pair`] as a text: each half as antt shows it, with calls shown, and without its middle if it is long. `None`: a half cannot be
/// [`UnfoldingHelp`] in words: the note under the refusal. It speaks of trial runs throughout, so that no sentence of it
/// [`unused_use_text`] of the leaves on one line of the text.
/// [`what_they_compute_to`]'s clause that quotes the two computed sides whole, in its words, with the sides as terms, which a front end spells in its own
/// [`what_they_compute_to`]'s clause that quotes the two normal forms and points at nothing. A text that is longer than [`UNLIKE_CAP`] is
/// [`what_they_compute_to`]'s clause to quote whole. `is` is the side's label. At most [`UNLIKE_CAP`] bytes are quoted, up to the end of a word, unless it is short but for a text ([`is_short_but_for_a_text`]). So a
/// [`where_they_differ`] for two texts that were printed further than a message quotes, for this question alone ([`MATCHED_PRINT_CAP`]): the message's own two
/// [`where_they_differ`] with its first words given. `quoted`: the message quotes the two texts
/// `  here ?2 is the hole ?vc at F:31:48`. `at`: a place as the caller writes places. Empty where it shows none.
/// `"probe-not-judged"` for one that
/// `antt check`'s text and in the editor.
/// `antt report` gives the record as it is. `antt check` shows less: [`WHOLE_IN_TEXT`].
/// `antt report`'s `kernel` field for a declaration: the view's item, name and hashes with its
/// `antt report`, and the host can hand the report on.)
/// `Below` families) have no entry of their own and are not followed.
/// `beside` stand after the binders.
/// `BlockReason` by the report's names).
/// `body` are each cut by [`cap`], and the entry carries `"abridged": true` when one was cut.
/// `depends_on` fields: the content hashes of its kernel items and the items the declaration's terms
/// `entries`, how many were reserved for it.
/// `FILE:L:C: unsolved ?k in …: … was not determined` line ([`obligations_text`] has both): what to
/// `FILE:L:C` in `antt check`: it is called once for each obligation, with the obligation's span,
/// `given φ` and `boundary f ↦ v | …` when present, each face on a line of its own where one line would be too wide.
/// `glued`, with the normal form after it when it differs.
/// `let` and its `in` ends at that `in`. A whole `let … in` further on ends nothing. `token` gives the token at a position; `groups` is [`Printed::groups`].
/// `lines`, which `text` is filled over, if the room shows all of `text`.
/// `message` as an error's is shown on every surface: a backtick-quoted span longer than [`SPAN_CAP`] bytes keeps its
/// `message` in lines, for a reader who may see only the first [`LINE`] bytes of each. `around`: how many bytes the caller writes on the
/// `message` with the middle taken out of each backtick-quoted span of over 1,224 bytes: [`abridged`] is this, and then [`cap`].
/// `message` without the clauses in front of a refusal's own sentence ([`clause_in_front`]).
/// `mutual` block, once for each that is shown). Only a list gives way to it: it ends where the room does, and an entry that is begun is finished. Beside that, a piece of the author's text,
/// `names` for a sentence, each in backquotes: "`a`", "`a` and `b`", "`a`, `b` and `c`", and of more than three "`a`, `b`, `c` and 2 more".
/// `null` where no run said so ([`crate::matter::ByATactic::tactic`]); and `found`, an object with the variant's fields, so that an author's field may be called `class` or `tactic`. A field is written so:
/// `piece` without what joined it to its neighbors on one line.
/// `pieces` in lines. Each piece begins a line, the first at the margin and the others two spaces in, and a piece that does not fit its line is broken
/// `s` cut to [`SHOWN_CAP`] bytes (at a character boundary) with the marker — unless the
/// `s` cut to `most` bytes as [`cap`] cuts, and whether the text it returns is cut short, here or by the printer before.
/// `s` if it fits [`SPAN_CAP`], else its head and its last [`SPAN_TAIL`] bytes around a marker
/// `s` with every backtick-quoted span longer than [`BRIEF_SPAN`] bytes cut to its head and `…`.
/// `sentence` up to its first colon or full stop, or up to the bracket with which it ends. A colon in brackets does not count, nor one behind a single word, as in "`rw`: ".
/// `since` stands beside them where later code has changed the words in a way that is not data: `"says-more"`, or `"says-other"`, where the words go before the matter
/// `terms`. The key is left out where the message has no matter, above all where the place that made it is not converted yet ([`crate::message::Message::matter`] has the other cases). It has `code`, the variant's name for tools, which is never renamed, and each field of the
/// `text` cut at each `at` that stands outside backticks.
/// `text` with each line that is wider than [`LATER_LINE`] broken at spaces, the lines that go on from it two spaces further in, and four at least. What is quoted in backticks is kept on
/// `the_advice_at_a_native_operation_is_what_the_library_runs` (`crates/antt/tests/fixture_gate.rs`) runs the lines.
/// `true` if one was cut.
/// `unfolding_help`). The verdict is that of the text as written: nothing of these runs is kept, in the kernel or elsewhere.
/// `use` lines that would give a name to each definition that the last run added and the file cannot write, and the `unfolding` line as
/// `v` with each object's keys sorted, so that the text is the same in every build. serde_json does this itself unless it is built with `preserve_order`, as a workspace around this one may build it.
/// `whatever_they_show`: the clause is made even if computing seems to show nothing that the quoted sides do not. For sides in whose normal forms
/// `words` with [`BACKTICK_IN_A_TERM`] for each backtick in a quoted text, `"…"`, that stands between backticks.
/// `written`: how it can write the constructor all the same, if it can. `in_a_tuple`: as for [`like_a_constructor_note_in_a_tuple`].
/// `x?2` and a goal's id `f/?2` are not taken for one. A level metavariable is `?ℓ0`: no digit
/// `x`, whose …" (`Origin::describe` in `elab/meta.rs`): a clause set off by a comma. Where no text is
/// `… was not determined`, of an obligation: what `antt check`'s text and the editor both begin with.
/// `◌≡◌ {?ℓ2} {A = ℕ} …`, whatever came after.) No arithmetic is done: `{0}` against `{?ℓ0 + 1}`, which no solution makes one, is passed over too.
/// A chain of projections from a variable, with the labels that a text shows: `c.a.f` ([`Goal::projections`]). The names are as antt keeps them, with no escapes.
/// A check of antt's own failed while a declaration was elaborated: a panic, which the session caught, and went on. What became
/// a clause has left reads as the call that was written, and yet something has computed. `read`: how many bytes of each text are read.
/// A clause that says where two printed terms first differ as texts, or that they are identical.
/// A declaration's `unfolding_help` (s7 §7.1).
/// A field of a [`RecordInScope`], or a field of such a field.
/// A goal whose stated and computed forms take no more bytes than this together is printed on one line.
/// A goal's context lines: `x : A` / `x ≔ v : A` for each binder with its note, over several lines where one would be too wide ([`Entry::ty_lines`]), then `unfolding f g`,
/// A goal's display by shape ([`Goal::by_shape`]).
/// A goal: what a hole `?` / `?name` / `{! e !}` left (§7.2 `Goal`).
/// a kernel rejection's located term (` (at \`…`); when that is still longer than [`SUMMARY_CAP`]
/// A limit that a task met as the report's JSON (s7 §7.2). `limit`: which, by [`crate::elab::error::Limit::name`]. `stood_at`: what it stood at, in its own unit; `null` for the machine's
/// A line for each of [`Goal::decides`]. The parts of one term, which one edit decides, share a line.
/// A line that a message advises to add, as the report's JSON (s7 §7.2).
/// A message whose every line fits is given as [`abridged`] gives it, with each later line indented. Any other is taken apart into pieces, in this order:
/// A message's first line for a program (§7.2 `Error.summary` as built): its first line once
/// a module loaded from its checked file, in [`crate::artifact::NotedDecl::noted`].
/// A module that bars a path of the text: its whole name, and the reason as [`reason_json`] has it.
/// A module that declares something which the `unfolding` line names, and how the file is to come by it.
/// a name containing one mispairs the spans after it: the text is then cut in other places, never
/// A name on the `unfolding` line.
/// A note in lines, for the reader of [`laid_out`]. `before`: how many bytes the caller writes on the first line before it. `label`: what the caller
/// A note that tells of a bug of antt's own: `what` behind [`INTERNAL_NOTE`], by which a gate can go.
/// A printed term as tokens: a bracket, a comma or a semicolon alone, or a run without spaces, brackets,
/// A probe's error as data, beside its message ([`Probe::refusal`]).
/// a refusal after a colon, each clause in front of that refusal begins a line too, as it does in the refusal. So a reader who cuts the
/// A remark on a declaration that is no error: where it stands, what it is about, and what it says. A declaration's notes are in [`crate::session::DeclReport::noted`]; those of
/// A string's first line is `AT: unsolved ?k in \`NAME\`: … was not determined`. After it comes
/// A term or type as the report shows it (§7.2 `Shown`): `glued` is the term as the elaborator
/// A term past [`TERM_CAP`], one that would take the list past [`TERMS_CAP`], and one that the printer itself cut have `"cut": true`. Of the
/// A text of a goal's record as it is shown in `room`: whole, if it has at most [`TextRoom::whole`] bytes. Else its first [`SHOWN_CAP`] bytes (or as many as a
/// A text of the declaration that was compared with what is expected where it stands, in a
/// A variable of a goal's context whose type is a declared record, or a definition that states a record type (§7.2 `records[]`).
/// A word of a print up to its first dot, and from there on. A label, `.f`, a quoted text and a word that ends in its one dot are all head.
/// About how many bytes each side of a comparison keeps on a `tried:` line, and how many of them are
/// About how many bytes it quotes of the text before the difference.
/// Adds `beneath` to each entry of `o`'s `terms`, which [`terms_json`] has written for `message`, that is printed beneath binders which the error's place
/// admitted (possibly of another module), the index of the first declaration skipped because of
/// after a long span ([`laid_out`] says where). With each piece: how long a span must be to end its line, `usize::MAX` for a piece that is
/// after that span (it reaches a side that is its message's fourth long printed term, or later, and
/// After them [`matter_json`] lists the terms that the message's data hold and none of its words shows. That is not all that the sentence quotes: names, patterns, text to write and pieces of prints are strings, and are not listed (s7 §7.2 has the counts). A note has no
/// along; but not at the stop of "e.g." or "i.e.".
/// An [`Origin`] as the report's JSON.
/// An abstract definition that a refusal asked for (spec §4.14, "What a refusal asked for").
/// an end of the interval `"sort": "point"`, and a line, `(i. A)`, `"sort": "line"`.
/// An entry of a declaration's `auxiliary` list (s7 §7.1). A shared implicit's value prints with
/// An error's `expected` and `actual` (s7 §7.2) written into its object `o`: each a `Shown` with
/// An error's `message` and its two sides written into its object `o`, each cut as `antt check`
/// An obligation: a metavariable or level metavariable left undetermined at the declaration's
/// And a metavariable's type as a function of the variables in scope is left out if no obligation of the declaration has a `tried:` line or an edit whose type holds a `?k`.
/// And as `import_refused`, of the refusal of an import ([`crate::message::Part::ImportRefused`]): which kind of reason it has, and the paths and names of that kind.
/// and for more ([`waiting_more_text`]).
/// and the first few, then how many more there are. One metavariable can stand in hundreds of
/// and the first line of a piece that is broken holds a term too. Long is over 20 bytes in a clause, whose two quoted halves are its point, and over 60 in a sentence, a
/// Another hole of the text that a goal's texts show, as `?N` ([`Goal::shows`]).
/// another metavariable, `from`: the edit is that one's, so the two types differ anyway.)
/// another skipped one.
/// antt's long lines out of what they have to read.
/// are `skipped` — unless, under `antt check --allow-holes`, a holed one is admitted BY
/// ARE FIXED, `?<n> waits for `: a program may rely on them, and [`waiting_note`] does (spec §7.2).
/// are identical still get theirs.)
/// Around a face's value: what stands before it on the boundary's first line.
/// Around a hypothesis's type: the name with ` : `, and the entry's note in brackets. Under a value, `: ` stands two columns in.
/// Around a hypothesis's value: the name with ` ≔ `.
/// as it can be written at that place.
/// auxiliaries are the definitions its report already lists
/// auxiliaries, or null.
/// backtick-quoted span, where what follows would pass the end of the line. So a line is some words and the long term that they lead up to,
/// backticks and parentheses. `None`: it has no such end.
/// before it and the word after it where those are in its sentence. `None` too if either would hold no word or more than one sentence, since a note is broken into lines where a sentence ends.
/// beginning ([`main_clause`]), if there is room. A piece that does not fit its line is broken after a long
/// begins a line of a message would stand after an `n`.
/// begins with [`LARGE_SOLUTION_NOTE`] and `"solved-late"` for [`SOLVED_LATE_NOTE`], so that a user can find where to write an argument;
/// begins with [`PROBE_NOT_JUDGED_NOTE`], so that a program does not mistake a probe without a
/// below. A program that hosts antt prints these and holds no copy of antt's words; `antt check`
/// Beside them, as `imports`, the lines that the message advises to add ([`crate::message::Part::Import`]), in their order: the module's whole path
/// besides [`DATA_CAP`].
/// binder per line (indented four), then `given`, `boundary`, `⊢` and the probe. Without [`lines_beside_the_context`], which a host asks for.
/// both: what it found as `finding` and what to write instead as `advice`, each cut as the message is
/// boundary. A text that is cut cannot be pasted back, and a name that cannot be written at the hole is printed unfolded only if the whole print then fits
/// break and the margin). Not in a room that a host has made larger.
/// can be taken for the declaration's verdict.
/// can reach the sides of a refusal at a limit, which come last in a message that may be long before them).
/// check, now under a second).
/// colon, which often follows a note's fixed first words. A bracket or a mark that has no partner in the sentence leaves the rest of it whole.
/// commas and semicolons. A string is one token, whatever it holds. A GROUP is what a pair of brackets encloses, or the whole text. A PART is a group with
/// comparison that still waited for a hole when the declaration ended ([`Goal::waiting`]).
/// computing shows nothing that the quoted sides do not. The rules: docs/elaborator/s7, section 7.2.
/// context and capped at [`GOAL_CAP`]; `normal`, §7.2's β-normal form with every definition
/// counting what was dropped (cuts at character boundaries).
/// cut afterward because printing a huge type whole is what cost: showing a goal is now linear in
/// cuts a message ([`abridged`], [`sides_json`]), because a quoted term can be megabytes long;
/// declaration that is it or rests on it, and the words.
/// declaration's cause is the first unadmitted declaration it names; the root is found by
/// declaration's name (a record's field functions, a data type's `ap_c`, `NoConfusion` and
/// declared type elaborated hole-free and determined on its own, whatever became of the body (a
/// declares the module's library. A module that another library's table passed on may come from a library that is not declared: there the whole path is refused.
/// definition whose body has holes or was rejected is still unadmitted as a whole, and its users
/// difference, or the end of either.
/// does not bind: `"beneath": "(n : ℕ) (b : Box n)"`, those binders as one writes them after a `λ`. So `λ (n : ℕ) (b : Box n). TERM` can be
/// each aligned with the module's `decls`. A module that was taken from its checked file has
/// each branch. One with too many lines is filled, if it fits the room so, and else shown likewise.
/// Each piece begins a line, the first at the margin and the others two spaces in. But where there is 1 and no 2, the sentence follows 1 on the first line after a dash, whole or its
/// each.
/// elaborated the module. A dependency library's
/// elaborator's table, and one file's id ([`crate::session::ModuleReport::file`]) with its declaration reports.
/// eliminator. A clause quotes the one side's half first and the other's second, and no half holds a backtick.
/// eliminators are shown as calls (`elab/shown_calls.rs`): WHETHER the clause is said is asked of the same sides with none shown, since a call that
/// else the message holds. Two longer ones are quoted, or their definition named, only where that costs the reader nothing of the
/// end (§5.7, §7.2 `Obligation`). The declaration is withheld, not rejected.
/// equations that read alike (four unsolved levels: 720 lines, 17 of them distinct). The JSON report
/// Evaluates nothing: terms that differ as printed can be equal. Rules: docs/elaborator/s7 §7.2.
/// exact, so a refused second declaration of a name does not get the first one's item), and its
/// fails, so it is quoted whole.
/// first line besides: the place and the kind, and the declaration's name before or after.
/// first three. For a check of a folder, which says one line of each file. `file`: the file, as the command is to be given it.
/// first two kinds only the beginning is given, which is nothing once the list is full. A cofibration that is no bare variable has `"sort": "formula"`,
/// fits a goal's room (`elab/seen.rs`, `one_line_of`), and this print is to read as the message's own does, only further.
/// following causes through skipped declarations that come earlier among `decls`. (A later one of
/// follows its `?`.
/// follows says what that call waits for.
/// for a program that pastes the term, to which a term cut in its middle is worth nothing.
/// For each position of a printed term, and for the one after its last token: where the item of a list that it stands in ends, or its group does. What stands between a
/// For each token of a printed term: where the name that it binds is in scope, if it binds one. `token` gives the token at a position; `groups` is
/// For now the message is a single string, already printed in antt's syntax ([`crate::message::Part::Unsorted`]); it is not yet split into parts.
/// From position `i` of `a` and `j` of `b` on, the positions at which the two stop agreeing: a
/// further in.
/// goal's lines four columns in, which at the line of the `⊢` are six bytes: with those a line has 190 bytes at most, which is what Rattle's gate counts by. A display takes no more bytes than `antt check` shows of one text ([`WHOLE_IN_TEXT`]): a longer type is shown equally far down
/// Group the file's skipped declarations by root cause, in order of first appearance. A skipped
/// growth was refused; `null` for the term arena and a list's ids, which are raised outside the store. For the term arena also `arena`, how it ran out, and of a full table `table`, which, and
/// has them all. (The last line says so, with the report's key and no command: a host's user has no
/// head and tail around `…[N bytes]…`, and the whole is then capped at [`SHOWN_CAP`]. Messages
/// holds it (`DeclReport::name`); this function escapes it where it would not read back bare
/// holds it in this run: a client that wants every module's views keeps those of the run that
/// holds it — definitions folded, solved metavariables looked through — printed in the goal's
/// How [`HelpOutcome::NotKnown`]'s reason begins where a run ended in a bug of antt's own. The declaration then gets a note with the
/// How [`like_a_definition_note`] begins. It has the kind of [`LIKE_A_CONSTRUCTOR_NOTE`].
/// How a clause of [`what_they_compute_to`] begins that shows something.
/// How a definition that no line can name may unfold all the same.
/// How a goal's [`Goal::normal_note`] begins where the normal form was computed and reads as the type itself, which still shows a call: what
/// How every clause of [`where_they_differ`] begins.
/// How far a declaration's SIGNATURE got (§7.1 `signature`): for a definition, whether its
/// How many `tried:` lines an obligation shows.
/// How many bytes all such types of one checked file may take together. A type stops where they are spent, though
/// How many bytes of a line many readers see. They cut each line of a check's output about there (`cut -c1-200`, which counts bytes), to keep
/// How many bytes of a line most of those readers see who keep the lines under a first one: three in four cut at this or later (docs/elaborator/s7-report-and-formatter.md).
/// How many bytes of the type as it is stated are shown under its display by shape.
/// How many different texts of a goal's [`Goal::waiting`] the printed goal shows.
/// How many of a goal's [`Goal::shows`] the printed goal tells of.
/// How many of the names that are covered a warning's words show ([`covered_names_text`]). The others are counted: a record may have thousands of fields.
/// How many short runs are made at most, and the steps of each of their tasks.
/// How many times a refused declaration is run again at most, each time with what the last refusal asked for added
/// How much of a goal's texts is shown where the goal is printed as text, and what the reader is pointed to for the rest. `antt check` goes by
/// How much of an over-long span's END is kept (the rest of the budget is its head).
/// How much of an unsolved metavariable's closed type `antt check`'s text shows, and how much of that
/// How the clause begins that shows one side as a goal is computed ([`crate::matter::a_long_side`]).
/// How the clause of [`what_they_compute_to`] begins that shows nothing, because a side could not be computed.
/// How the clause of [`where_conversion_refused`] begins.
/// How the description of a term that waits for its type ends where the term's text is known, "the term
/// How the mark begins for an item that antt found no way to write (`antt_text::show::Spelling::OutOfReach`).
/// How the names of the theorems in `omega`'s proofs begin.
/// How the normal form of one side of a refusal begins: a clause for the END of its message, for a normal form that is too long for
/// How the note ends that counts the terms that wait beyond those that have a note each: for one,
/// How the warning begins at a pattern's variable whose type takes too long to compute, so that its spelling is not held against the type's constructors.
/// How the warning begins of a pattern's variable that is spelled like a constructor of the type that it is matched at
/// If `run` is long and reads as `own` word for word but at one short place: what stands there in `own` and in `run`, each with the word
/// if there are none.
/// in the variable's place. The note says what can be written instead.
/// is its end.
/// is whole and the room holds it too.
/// It ends in ": ", to stand before a refusal's sentence that quotes both. `what` names the two
/// it is cut back to the last clause boundary (`. `, ` — `, `; `, `: `) that fits, else the last
/// It is for printing. A program reads the note itself, whose first words may be fixed ([`note_kind`]).
/// It shows what [`abridged`] shows, but for the punctuation that joined the pieces: a very long span loses its middle, and after
/// it would then read. Made from the definitions' whole names. NOTHING HAS TRIED IT. The session has looked whether the file can
/// it, and every such declaration as printed — `d2 (via d1)` when it reached the root through
/// its brackets and the projections behind them, or one token.
/// its end. Two real reports ran to 18,000 and 19,000 characters of such lines, unfolded eliminators
/// its head and its tail around a marker exactly as the same type does inside the abridged message
/// its label and its half. `places`: at how many places the two sides have the pair.
/// its messages alike: [`message_json`]). An ordinary unfolded telescope is well under it.
/// its type, with the text bounded by the cap (a hole under a 100,000-arrow signature: 48 s to
/// itself prints them.
/// kernel holds nothing for the declaration. A declaration's item is the one the elaborator's
/// known it is "a term whose type antt has not confirmed", which has no comma and wants none.
/// least one. It explains nothing but the goal, so it goes where the goal goes (`DeclReport::notes_without_goals`).
/// levels holds one that is not solved yet: the positions at which the two levels end. Such a level is no difference yet, and unlike a term's `?N` it tells how much of the
/// Likewise as `not_had`, of a module that bars a path of the text ([`crate::message::Part::NotHad`]).
/// line or byte; `handles` are the module's ([`crate::session::ModuleReport::handles`]).
/// line, the first at the margin and the others two spaces in. A sentence that does not fit its line is taken apart at each dash and each
/// lines sees how each sentence and each part begins. **Nothing is left out**: a note may show what its reader is to write. A note is a plain
/// longer text is shown as far as [`SHOWN_CAP`], with its length and where the whole is to be had ([`in_text`]).
/// lost beyond the caps.)
/// made of longer prints (`elab::error::Sides::alike_as_quoted`): that counts as if the clause said so.
/// mark too ([`internal_note`]).
/// marker"); the rest is replaced by `…[+N bytes]`. It is also what `antt check`'s text shows of a term of a goal's record that is too long to be shown
/// memory, which has no limit of antt's. `steps`: the steps that the task had taken. `bytes`: the most bytes of rows that the task's store held; for the machine's memory, the size of the table whose
/// modules get their lists like the library's own.
/// more than is left of that.
/// mostly, and one of the two readers read the first line only. The JSON report keeps up to
/// name those modules and whether the definitions are `pub` there, and has taken the lines away where not
/// name": in antt a name may hold `?` (`x?2`), and a backtick, `⟨`, `[` and `/` are characters of
/// name, with a number right behind it. A mark for an item begins with one of three words behind `‹`. Nothing in a quoted text or in an escaped atom, `«a@1»`, is one.
/// name. The hashes are made of what the kernel holds (`antt_text::digest`), and the `mentions` are the kernel's own; which items stand
/// named-argument form at the application, or the term at a `_`.
/// names after `as` occur nowhere in the file's text
/// names too, while antt's own text puts a metavariable straight after the first three. So
/// never before the display's cap. It is there against a file with many types that print exponentially.
/// never broken. `abridged`: whether a very long span loses its middle and the whole is capped, as there. `label`: what is written after one
/// No part is empty, unless the sentence is.
/// No trial run of a refused declaration is begun once the runs have taken 1/`TRIAL_SHARE` of a task's step limit, and no elaboration in a run may take
/// nothing elsewhere. The own type is closed over the context: under a binder `x : ℕ`, a `_` that wants
/// nowhere in such a module has the file alone.
/// of a form, as the two above do: another form of the same goal may hold no mark, and paste back.
/// Of a note made by [`waiting_note_text`] or by [`waited_for_text`]: its `n` and its kind ([`note_kind`]).
/// of declared syntax or of an imported one is cut at 4 KiB, and a name of more than 1 KiB is `null`: a name is one unit, and its beginning would be another name. Where any of the three has happened, `"cut": true` stands beside
/// Of the `use` lines `lines`, what the prints `texts` need: those of their names that the prints show, bare or as an operator's part.
/// of the declaration is told in its report, if anything is: it may be refused with an `Internal` error, refused in other words,
/// of the pieces, on that piece's last line. It is no part of the piece, and no line is broken before it.
/// On one line: the type as it is stated; then its computed form, if it has one ([`Goal::computed`]), or else its normal form, if that differs (under it, if the line would be too wide: [`Goal::unfolded_lines`]); then
/// On several lines where the goal has a display by shape ([`Goal::by_shape`]): that display, or in its place the form that it is made of on one line, if the display leaves
/// Once they have taken so many steps, and the call of a tactic that refused has refused again, the runs are short.
/// One binder of a goal's context (§7.2 `context[]`): outermost first, but behind those that its type names.
/// One blocked constraint mentioning an obligation's metavariable.
/// One entry of [`terms_json`]'s list: `term`, which stands in the part `within` of the message, or in its `"matter"` alone, with at most `each` bytes of it and at most `room`, off which what is given is taken.
/// One entry of an error's `related` (s7 §7.2): a place its message's legend names, as data.
/// One error's `matter` has a budget, [`MATTER_CAP`], as its `terms` have: a declaration can make a value as large as itself (every constructor of a type; every function of a
/// One face of the partial element a hole's filler must extend (§7.2 `boundary[]`).
/// one line if it fits one. A quoted text, `"…"`, and a mark, `‹…›` or `…[…]`, are one word each. Only a word that is wider than a line passes it.
/// One root cause of a `DependsOnUnadmitted` cascade in a file: the declaration that was not
/// only if the rule set has clauses of one of the operations. The names are those of `lib/native` and of the extension's own module;
/// only when it differs from `glued`.
/// operation's definition reaches, and `by` the definitions that an `unfolding` line outside the module can name: a kind has one of the two, or neither.
/// or a compiled case prints as large as it was written. All three can be long, so `type` and
/// or admitted, where the run that stopped was one beside the declaration's own. This says that it happened, whatever became of
/// or after a space, a tab, a line break or one of `( { , \` ⟨ [ "`. That is a LIST, and not "after no character of a
/// order, made of whole lines (the last ends in a line break too); some share a string, as said
/// other text it stands against: the level at its place. So the comparison goes on after it. (Stopped there, it said nothing of `◌≡◌ {0} {A = ℕ} …` against
/// Outside its tests this crate may not use it: `clippy::print_stderr` is denied at the crate's head. Here the failure is dropped: it can be said nowhere, and it decides nothing.
/// Over how many bytes [`Waiting::at`] reads a text at its two ends alone.
/// parameter of it), keeps its head and its end ([`CLOSED_CAP`]): the end says what is wanted. Where
/// part made into a string is its plain print, which can differ. And every entry, a formula too, of a message that has
/// paste where the whole term stands. The words are those of [`where_conversion_refused`].
/// pasted at the place where `TERM` cannot. Those are the two halves of
/// place is said in the plug-in's terms: `handle` is its handle for the stretch ([`crate::plugin::Stretch`]), `bytes` are counted from the
/// place where two long quoted types differ at the end still shows (the JSON report abridges
/// plus those — is exactly within the cap and [`cap`] leaves it as it is. Printing stops there rather than being
/// printed, or the `Debug` form of a structure of such strings. A `?` counts only at the start,
/// printer already stopped it ([`PRINT_CAP`]): that text carries its own marker and the count of
/// printer's marker and the space before it, so that the text it cuts — at most this many bytes
/// program has the place to act at as a span; `"tactic-read-by-others"` and `"tactic-chose-data"` by what follows the tactic's name, so that a host can refuse a term that a tactic chose.
/// quoted of the two reads alike.
/// quoted without its middle if `however_long`. `None` if it is not, if a text is cut or holds a backtick, if there is none, or if what is
/// quoted, or the two read alike cut as the longer is.
/// reader sees what kind of thing a name stands for, a function type say. A text that fits is quoted whole: with calls
/// record for one that fits; `"implicit-binders"` for one that begins with [`IMPLICIT_BINDERS_NOTE`]; `"variable-like-a-constructor"` for one that begins with
/// rely on them, and [`waiting_note`] does. It stands at the term's own span.
/// remark or an aside, so that a name or a few words to write stay in their sentence. What to do, and a hint that may not bear, are not broken so. Last, each line but the first is [`filled`].
/// reports only of what is not simply admitted, an axiom say, and a view of one only if the kernel
/// rest ([`keeps_its_end`]).
/// semicolon, and each part begins a line; and a part that does not fit is broken as a refusal's piece is. Where a sentence quotes
/// sets `"abridged": true` on `o` when anything was cut and leaves the key out otherwise.
/// show (`docs/elaborator/s7-report-and-formatter.md` lists the eleven there are).
/// show one goal whole.
/// shown a normal form can be far shorter than without. `None` if the text holds a backtick.
/// signature is the whole declaration.
/// so that a host can carry a place in a text that it made back to the user's own file.
/// So the place where the user can act is a span: whoever shows the report finds the line and the column, and a program
/// So too for an item in a mark that the context's lines show, and for the constant of an `unfold … in`.
/// something out or does not fit a host's smaller room, and that form leaves nothing out and fits (rare, since such a display holds the form filled where that fits); the type as it is stated, cut short, if the display is of the computed form; and, if anything is left out, where more is to be had. Each line after the first is set four columns in, to stand under the first behind `  ⊢ `.
/// space, with a marker counting the bytes of the message not shown.
/// stretch's first byte, and lines from its first line. Columns are the author's, since antt lays a stretch out at the author's column. What is
/// string as `\n` and a tab as `\t`: they are read as the spaces that they are, or a `?N` that
/// such key. The key is left out where there is nothing to list.
/// syntax. Each side is its label and what it computes to, or the side as it is quoted if it was not computed.
/// table records at the declaring name's place (the rule `session.rs`'s `depends_on_holes` uses:
/// take in a later difference, as below; a caller that asks where the FIRST difference begins says no. `most`: how many bytes of each text are read.
/// takes in. Of a longer one the text has the beginning ([`aside_in_text`]).
/// tens of kilobytes long; past this the span keeps its head and its tail around a marker, so the
/// term shows its head).
/// term waits for its type", §7.2). ITS FIRST WORDS ARE FIXED, `?<n> stands for `: a program may
/// text, of which antt does not know which part says what to do: whoever writes a long one puts first what its reader needs first.
/// texts were cut, and the place at which they part may lie past the cut.
/// texts, which end at [`SHOWN_CAP`] bytes. Its two halves are terms, which a front end spells in its own syntax. Each side is
/// that is not the type of what an edit asks for, as under a binder, the line says why.
/// that joins it on, in [`what_they_compute_to`]'s place and words. It is made from the two terms (`session/words/unlike.rs`), not from their
/// that made the text from a file of its user's can carry the place back to that file. ITS FIRST WORDS
/// That warning, at the variable `name`.
/// The `n` of a note made by [`waiting_note_text`] or by [`waited_for_text`]; `None` of any other note.
/// The `tried: …` lines of an obligation, for `antt check`'s text and the editor: each equation once
/// The advice where two sides may differ only in proofs that `omega` wrote.
/// The arguments that a host wants ([`crate::session::CheckOptions::parts_of_the_goal`]), of the innermost expected type around a hole that has such arguments. Only
/// The bounds on hover types that are printed whole, for a program ([`crate::session::CheckOptions::whole_types`]),
/// The caps of two differing parts of `one` and `other` bytes, in that order: [`SHORTER_PART_CAP`] for the shorter, the first where they are equally long, and
/// the cause's name is not the cause: that is another module's.)
/// The clause that `message` begins with ([`begins_with_a_clause`]), and what follows it. The clause ends at its first ": " or "; " outside
/// The constructor `name` behind `ty`, which is written already.
/// the declaration, so that a test can fail on it. One kind is no panic of the elaboration's:
/// The edit in words: `map {B = ▢} with ▢ : Type 0`, or for a bare `▢` (a placeholder)
/// The edit that decides an obligation (§7.2 `decided_by`), computed from its origin: the
/// the editor's diagnostics): a kernel rejection can quote a whole `hcom` system or a printed type
/// the fields.
/// The first word of a note that reports an internal fault of antt's which the verdict may not
/// The first words of a note of the kind [`NoteKind::LargeSolution`].
/// The first words of a note of the kind [`NoteKind::SolvedLate`].
/// The first words of the note that says which binders of a goal are the signature's implicit arguments ([`implicit_binders_note`]).
/// The first words of the note that says why antt does not say whether a probe `{! e !}` fits
/// The goal as it is printed after its `FILE:L:C: goal ?x in …` line: the context one
/// The goal's type without the turnstile, or why the hole is unreachable.
/// the item; and beside a glob that brings both, such a line covers the glob's row for the module. The first, the whole path behind `package.`, holds where the file's library
/// The kernel's name for the definition `d`, as `depends_on` has it: asked when the check is over, for what `antt report` shows
/// The kind is given where the note is made, by the code that knows what it is telling of, and is kept in both caches: nobody has to read it off the words.
/// The kind of the refusals below, as `antt check` and an editor show it.
/// The line under `shown`, a text of `g`, on the `use` lines that it needs: after a line break, `columns` in. Empty if it needs none.
/// The lines that [`goal_text_after`] would put under `goals`, gathered: if with all of them in the header each goal still reads as it is meant. `None`: two goals mean two things by one word, or one shows a part of another's operator.
/// The lines that `antt check` prints under a goal's text ([`goal_text`]) where the goal shows other holes ([`Goal::shows`]): `  here ?0 is the hole at F:19:12`,
/// The marks on names in `text`, a print in surface syntax. A mark is what the surface lexer refuses as one (`token.rs`, "a name with a mark"): an `@` right behind a
/// the message. The two halves are terms, which a front end spells in its own syntax.
/// The most bytes [`where_they_differ`] quotes of the longer of two differing parts, and how many of them are its end.
/// The most bytes a [`summary`] keeps.
/// The most bytes a quoted term keeps inside a [`summary`] (a qualified name usually fits; a
/// The most bytes of all the terms under one error's `terms`.
/// The most bytes of either half, as it reads with no call shown, of a pair that is told as terms and goes out as data. A longer one is
/// The most bytes of one printed term that a message carries (§7.2: "size-capped at 4 KiB with an explicit
/// The most bytes of one term under an error's `terms` ([`terms_json`]). It is far above [`SPAN_CAP`]: the sentence is for a reader, and this is
/// The most bytes of one text of a goal's record that `antt check` shows whole. Its reader pays for every word. A
/// The most bytes of text, with some for each value, under one error's `matter` ([`matter_json`]). An ordinary one has one to three thousand.
/// The most bytes one backtick-quoted span keeps inside a message shown as TEXT (`antt check`,
/// The most bytes that a goal's record holds of one of its texts: the type as stated, computed and unfolded, a line of the context, a face of the
/// The most bytes that may stand beside the text in [`is_short_but_for_a_text`].
/// The most lines that a value, or a normal form beside a stated type that says it all, is filled over: more would push the goals after it out of what a reader
/// The most names that [`UnfoldingHelp::leads_to`] lists.
/// The names bound at the same place in two printed terms, where a comparison by spelling would go wrong: they are spelled differently, or an outer renaming has one of them.
/// The normal form `normal` of the goal's type, on a line of its own, or on several as in [`computed_from`] if it is filled and the room shows all of it.
/// The normal form of `t`, to show under a computed form that is not shown whole, if it leaves nothing out and fits in what the stated type leaves of the room. So a goal's
/// The note at a hole whose goal shows the implicit binders `names` of the signature as explicit binders. There is at
/// The note on an unsolved blank whose type, as [`edit_text`] quotes it, shows variables that the text at the blank cannot write: the open `places` of sections, and other `variables`. None
/// The note that counts `k` terms that wait beyond those that have a note each.
/// The note that says what `?n` stands for: a term that waits for its type, or did (spec §5.3 "A
/// The numbers of the metavariables that `text` shows, `?3`, put into `shown`. `text` is what antt
/// The obligation as `antt check` prints it after its
/// The one pair in which the normal forms of a refusal's two sides differ: a clause for the front of its message, without the ": "
/// the other auxiliaries folded, as small as the solution found for it; a lifted `where` function
/// The outcome of a filled hole's contents `{! e !}` (§4.7's probe).
/// The parts of a sentence: it is cut at each " — " and "; " outside backticks, brackets and quotation marks. Not at a
/// The place in the text that a term waits for, and how the sentence goes on after it ([`Waits::place`]).
/// The positions `i` of `a` and `j` of `b` lie each in a level of a level argument, `{0}` and `{?ℓ2}`, or the second of `{0, κ + 1}` and of `{?ℓ0, ?ℓ1 + 1}`, and one of the two
/// the printed type as `glued`, present only when the message shows that side. A long type keeps
/// The refusal of an import as the report's JSON (s7 §7.2).
/// The refusals of a check of `modules` for the axioms that it does not accept ([`crate::session::ModuleReport::not_accepted`]): the words for each axiom.
/// The refusals of a file for the axioms that its check does not accept ([`crate::session::Checked::not_accepted`]): for each axiom, the first
/// The remark on a line whose type has these implicit arguments: `implicit: {X} ⦃o⦄`.
/// The report's `trust.native_warnings` (docs/elaborator/s7-report-and-formatter.md, §7.1): what a session warns of in its native extensions
/// The report's `trust.plugins` (docs/elaborator/s7-report-and-formatter.md, §7.1): the plug-ins behind the run
/// The room in which a text of a goal's record is filled over lines, and how many bytes stand before the text on its first line and after it on its last.
/// The room of a goal's display by shape ([`Goal::by_shape`]). Authors' sessions cut the lines of a check, and `antt check` sets a
/// The room of a goal's normal form ([`Goal::unfolded_lines`]), by whether the goal has a computed form: that is not shown whole then, and the normal form stands in for it.
/// The room of a goal's stated type under its computed form ([`Goal::stated_lines`]): [`BY_SHAPE`]'s, less the two columns that those lines stand further in.
/// The same for the shorter of the two parts: two terms of unlike shape differ from their first word on, and then the shorter one read whole says more than the two ends of
/// The second note on `?n`, a term that waits. IT STANDS AT WHAT THE TERM WAITS FOR, which `what` names from there: `this hole`.
/// The second way out holds in every text: a written line that names the module brings the module alone, so under another name it leaves the spelling to
/// The sentences of `text`. One ends at a full stop outside backticks that a space follows, or a `)` or a `"` and then a space, which it takes
/// the session. The session keeps it if the declaration's report shows `?n`, and makes its notes then ([`Waits::noted`]).
/// the side as quoted and its normal form, and `normal_note` says why there is none. Empty when
/// The stated type whole under a computed form. `next`: a line break and the margin. One line stands behind `(computed from: `. Several follow it, two columns
/// The stuck reason in words, for the text.
/// The term that `part` holds, if [`terms_json`] lists it. A copy that holds a part which a read-back did not reach (`elab::read_back_as_far_as_it_goes`) is for the message's
/// The terms that an error's message holds as terms ([`crate::message::Part::Term`], [`crate::message::Part::Clipped`]), written into its object `o` as `terms` (s7 §7.2): each as
/// The token of a printed term at these bytes. `⦃ ⦄` bind and label as braces do, and are read as braces.
/// The two parts of an error that advises, written into its object `o` beside the `message` that holds
/// The type of `e` as it was stated, if it has a computed form too and fits its line.
/// the uncut `message` spells it, or whole where the message shows only its beginning (as far as it was printed), in the order in which it stands there, with the part of the message that holds it.
/// The warning at a pattern's variable `name`, which is matched at a data type one of whose constructors was declared under that name. `ty`: the type
/// The warning at a variable `[x]`, where a list may have been meant.
/// The warning at a variable `name` of a pattern, where a definition may have been meant.
/// The words for the axiom `whole`; `by` says what rests on it.
/// The words of a printed term: what stands between blanks, brackets, `;`, `,` and backticks. (A binder keeps its dot, `λ x'.`, and so is no mention of `x'`.)
/// this signature, `DeclReport::assumed`, §5.7); a data or record declaration's
/// together, each has a line, the computed form first and the stated type whole under it, and so has what is said after them.
/// told only as a text ([`the_pair_as_text`]).
/// Two printed calls ([`crate::elab::FailedAttempt`]) that together take no more bytes than this are quoted in a limit's refusal whatever
/// Two texts together shorter than this get no clause that says where they differ. (Texts that
/// Two things are said here that one obligation alone cannot say:
/// type takes the room of two texts at most.
/// under `record_info`, and never saved.
/// under a declaration is decided here, as said at [`kernel_views`].
/// Under a goal whose type or context shows `x.@unfold-1` (`elab/unfold.rs`).
/// Under a goal whose type or context shows `‹g..›`.
/// Under a goal with [`Goal::left_blank`].
/// Under a goal's type of which some form holds an item in a mark, where the goal has no computed form whose marks are told of by name ([`what_cannot_be_written`]). It speaks
/// Under a goal's type that holds `_@0`.
/// Under a goal's type that holds `x@1` (docs/elaborator/s7-report-and-formatter.md, "`x@k`").
/// Under any of these, where a name in it has a mark (`x@1`, `_@0`), or an item stands in one (`‹private lib.M.f›`): a line that says what the mark is and, for a hidden name, how to get on.
/// unfold here: ". `operations`: their whole names, `Prim.Native.Nat.◌+◌`. The line to write comes first, since readers cut long lines. It is said
/// unfolded, is computed for a goal's type only, after the declaration's task in a small task
/// variant by its name. What a tactic's code found ([`crate::matter::ByATactic`]) has beside `code`: `class`, what sort of failure it is; `tactic`, whose call it was, a name, or
/// wants after the note's first sentence, " (in \`t\`)". A note that fits its line, label and all, is that line. Of any other, each sentence begins a
/// What [`differ`] says after its two halves if either shows names that its text binds further out ([`Printed::bound_further_out`]), `one` and `other`: such a half does not
/// What [`differ`] says of two texts that go on differing after the parts that it quotes, or of which one is cut, or that differ before them in implicit arguments.
/// what [`Goal::normal_note`] says: why no normal form was computed, or what a call waits for. If the stated and the computed form do not fit a line of [`BY_SHAPE`]'s width
/// What `antt check` prints for the obligations of one declaration: a string for each, in their
/// What `antt type` says beside its print `text`, if it shows the constant of an `unfold … in`, as a goal does. (`antt nf` asks too. No print of its is known to show one.)
/// What a [`Note`] is about. The list is closed: a new kind is a change that every reader's `match` sees.
/// What a blocked constraint compares.
/// What a declaration is (§7.1 `kind`).
/// What a goal's computed form shows and cannot be written at the hole, a sentence for each kind. `says_so`: nothing else says that the text does not paste back.
/// What a second run heard of where conversion found a mismatch's two types different ([`crate::elab::refused`]): a clause of
/// What an error's message was made of ([`crate::message::Message::matter`]), written into its object `o` as `matter` (s7 §7.2), after [`terms_json`] has written
/// What came of running a refused declaration again with what it asked for unfolded (spec §4.14; s7 §7.1
/// What came of the runs ([`UnfoldingHelp`]).
/// what follows is not known.
/// What follows the name in backquotes with which `note` begins; nothing if it begins otherwise.
/// What follows the tactic's name in a note of the kind [`NoteKind::TacticChoseData`].
/// What is said in one line of all the leaves of a file's `use` lines that nothing uses, `leaves` as they are written, more than one: how many, and the
/// What is said of a leaf of a `use` line that nothing uses, `leaf` as it is written ([`crate::session::ModuleReport::unused`]).
/// What is said of a spelling that a header gives both to an item and to a module, where members of the item cover names of the module.
/// What is said of something that a header, or a path of the text, is warned of ([`crate::session::ModuleReport::header_warnings`]).
/// What is said of something that a session warns of in a native extension ([`crate::elab::Table::native_warnings`]).
/// What sort of binder a context entry is (§7.2 `context[].kind`).
/// What stands after the metavariable's own type where that is not the type of what its edit asks for;
/// What stands before an edit ([`edit_text`]) in `antt check`'s text and in the editor.
/// What stands before the one part that [`differ`] quotes where one text ends and the other does not.
/// What stands for a backtick inside a term while a text is laid out, which takes backticks for quotation marks. No print holds it.
/// What stands under prints that suppose the `use` lines `lines`.
/// What the elaborator has to say of `?n`, the metavariable that stands for a term that waits for its type or did, as it hands it to
/// What the KERNEL holds for one declaration of a checked file, for `antt report`'s `kernel` and
/// What the two sides of a refusal compute to: a clause for the front of its message, without the
/// What to do about operations of native extensions that do not unfold, for a refusal and for the note of the unfolding help: what follows "… does not
/// whatever the reason in its brackets quotes; or the two texts agree as far as they are printed, "the first 4096 bytes of the two types are identical".
/// Where a display's PRINTER stops (`Printer::with_output_cap`): under [`SHOWN_CAP`] by the
/// Where an obligation's metavariable came from (§7.2 `origin.kind`).
/// Where in `sentence` a refusal is quoted: after the first ": " outside backticks that a clause follows ([`begins_with_a_clause`]).
/// Where messages send bug reports.
/// Where the name that a token of a printed term binds is in scope.
/// Where the printer stops a type that is given to a program as data and not shown to a person (`antt tokens`;
/// Where the printer stops the computed form of a term that a refusal quotes, which is shown only if it is short. It has a goal's room for what cannot be named (`elab/seen.rs`, `one_line_of`).
/// Where the printer stops the two sides of a refusal when they are printed once more, for the question where they part alone
/// Whether [`abridged`] shows `message` to its end: long spans may lose their middles, and nothing is cut off.
/// Whether [`abridged`] shows a backtick-quoted `span` whole.
/// Whether `c` is a space or punctuation that joins two pieces of a message on one line.
/// Whether `clause` says only that the two texts agree as far as they were read.
/// Whether `clause`, a clause in front of a refusal's own sentence ([`clause_in_front`]), shows nothing of the two sides: a side could not be computed,
/// Whether `clause`, one of [`what_they_compute_to`]'s or [`where_they_differ`]'s, names the one pair of parts in which the two texts differ, at one place or more.
/// Whether `clause`, one of [`what_they_compute_to`]'s, says where the two texts first differ.
/// Whether `message` begins with a clause that [`where_they_differ`], [`what_they_compute_to`] or [`where_conversion_refused`] puts before a refusal's own sentence.
/// Whether `message`, a type mismatch's, says nothing of where its two types differ: a side could not be computed
/// Whether `text`, a text of a goal's record, leaves nothing out and has at most `bytes` bytes.
/// Whether `whole` lies in a native extension's module, and is none of the theorems that `omega` writes into its proofs.
/// Whether `whole` names an operation on native numbers whose laws `omega` knows. (A power it reads at a numeral's base alone, and `/` and `%` at a numeral's divisor.)
/// Whether a normal form of so many bytes is too wide to stand on one line, as `(unfolded: …)`.
/// Whether a stated type of so many bytes is too wide to stand on one line under the computed form, as `(computed from: …)`.
/// Whether both types of a mismatch print long, and `message` does not say what they compute to.
/// Whether one of the two halves that `clause` quotes, one of [`what_they_compute_to`]'s, begins as an `elim` does: the two texts part at an
/// Whether the print `shown` holds one quoted text, has at most [`BESIDE_A_TEXT`] bytes beside it, and is not cut as a quoted span ([`SPAN_CAP`]). A library can say in such a type why a claim
/// Whether the printed term `text` has `name` as a word, or as the beginning or the end of a dotted one.
/// Whether the printed term `text` has the word `name`, alone or at the head of a chain, `name.f`.
/// Whether the type of `e` is too wide for its line, so that it is to be filled over lines.
/// Whether the value at the face `f` is to be filled over lines.
/// Whether the value of `e` is to be filled over lines.
/// Which bound stopped the printing of a hover's type.
/// which goes into each field, one that is added later too. `Debug` writes a line break inside a
/// Which laws [`native_operations`] speaks of, as a datum of a message.
/// Which marks on names a print holds ([`marks_in`]).
/// Which run of a declaration stopped ([`Caught`]).
/// whole ([`WHOLE_IN_TEXT`]). A goal's record itself holds more: [`GOAL_CAP`].
/// whole text may have, if that is fewer), and behind them how long it is and where the whole is to be had.
/// whole. If not, the place is not said, and short texts get their clause like long ones. `widen`: halves that lie in one operand may be widened to
/// Why a constraint that could have solved a metavariable did not (§7.2 `stuck`; the unifier's
/// Why a module cannot be had, as the report's JSON (s7 §7.2): `why` names the kind of reason, and the other keys are that kind's.
/// with [`INTERNAL_NOTE`], so that a gate can fail on it as data; `"large-solution"` for one that
/// With a computed form that is not shown whole, on one line or on several: the type as it is stated, whole if the room holds it, and on a line of its own the normal form, if that
/// with its own budget (unbounded work that must not cost the declaration its steps), and kept
/// with nothing long in them come back unchanged. (A backtick is an ordinary name character, so
/// words alone.
/// Work that the elaborator did on its own account, where it took many steps (§7.1 `own_work`).
/// write comes first, what was tried last and abridged. The type an edit's slot has keeps what a quoted span of a message does
/// Writes `line` and a newline on standard error, in one write. `eprintln!` panics where standard error cannot be written, and a panic would lose a run's verdict.
/// §7.1's `Span` object for a span of `src` (named `file`). For the place of what a host built, a ticket, it has the host's own handle and no
const _: () = assert!(PRINT_CAP == antt_text::print::SHOWN_BYTES);
const ARGUMENTS_IN_A_MARK: &str = "`‹..›` stands for arguments that are left out, and `‹x..›` for such with fields of `x`; a text that shows one does not paste back";
const BACKTICK_IN_A_TERM: &str = "\u{1}";
const BEFORE_DIFFERENCE_CAP: usize = 80;
const BESIDE_A_TEXT: usize = 80;
const BRIEF_SPAN: usize = 72;
const CLOSED_CAP: (usize, usize) = (400, 250);
const COMPUTED: &str = "computed as far as they go, the";
const COVERED_SHOWN: usize = 3;
const DIFFERENCE_CAP: (usize, usize) = (160, 60);
const DIFFERENCE_WORTH_SAYING: usize = 120;
const FIRST_DIFFER: &str = "first differ";
const fn as_an_aside(room: antt_text::show::Room) -> antt_text::show::Room {
const GOES_ON: &str = "and the other goes on with ";
const HOLES_SHOWN: usize = 5;
const LONG_TEXT: usize = 512;
const NOT_COMPUTED: &str = "what the two";
const OUT_OF_REACH: &str = "‹out of reach ";
const PART_BY_PART: &str = "compared part by part, the two types first differ";
const SHORTER_PART_CAP: (usize, usize) = (400, 60);
const SPAN_TAIL: usize = 300;
const STATED_UNDER_A_SHAPE: usize = 169;
const TO_PASTE: &str = "to paste this, add: ";
const TRIED_CAP: (usize, usize) = (400, 100);
const TRIED_SHOWN: usize = 3;
crate::wire!(struct WithUseLines { uses, line, made_from, names, of_the_header, own_scope });
fn after_a_name(note: &str) -> &str {
fn agree<'s>(
fn an_open_level(a: &Printed<'_>, b: &Printed<'_>, i: usize, j: usize) -> Option<(usize, usize)> {
fn aside_in_text<'t>(text: &'t str, next: &str, room: &TextRoom<'_>) -> std::borrow::Cow<'t, str> {
fn bare(piece: &str) -> &str {
fn behind_its_type(name: &str, ty: &str) -> String {
fn beneath_binders(one: &[&str], other: &[&str]) -> String {
fn binders<'s>(token: &dyn Fn(usize) -> &'s str, groups: &[(usize, usize)]) -> Vec<Option<Bound>> {
fn brief_spans(s: &str) -> String {
fn call_json(call: &crate::elab::error::Call) -> Value {
fn capped(mut s: String, most: usize) -> (String, bool) {
fn caps_of_a_pair(one: usize, other: usize) -> [(usize, usize); 2] {
fn clause_in_front(message: &str) -> Option<(&str, &str)> {
fn computed_from(lines: &[String], next: &str) -> String {
fn context_lines_with(g: &Goal, room: &TextRoom<'_>, beside: Vec<String>) -> Vec<String> {
fn covered_names_text(c: &crate::scope::Covered) -> String {
fn differ<'s>(
fn elide_middle(s: &str) -> String {
fn elide_middle_at(s: &str, most: usize, end: usize) -> String {
fn entry_text_in(e: &Entry, room: &TextRoom<'_>) -> String {
fn face_text_in(f: &Face, room: &TextRoom<'_>) -> String {
fn goal_text_with(g: &Goal, room: &TextRoom<'_>, beside: Vec<String>) -> String {
fn goal_type_forms(g: &Goal, columns: usize, room: &TextRoom<'_>) -> String {
fn head_and_labels(word: &str) -> (&str, &str) {
fn import_json(import: &crate::message::Import) -> Value {
fn import_refused_json(refused: &crate::message::ImportRefused) -> Value {
fn is_short_but_for_a_text(shown: &str) -> bool {
fn is_to_be_filled(text: Option<&Shown>, around: Around) -> bool {
fn is_too_wide(text: Option<&Shown>, (room, (lead, tail)): Around) -> bool {
fn item_ends<'s>(token: &dyn Fn(usize) -> &'s str, groups: &[(usize, usize)]) -> Vec<usize> {
fn joins(c: char) -> bool {
fn limit_met_json(met: crate::elab::error::LimitMet) -> Value {
fn line_filled(line: &str) -> String {
fn lines_of_what_was_tried<'a>(all: impl Iterator<Item = &'a ConstraintRef>) -> Vec<String> {
fn lines_shown<'t>(
fn listed(names: &[String]) -> String {
fn listed_as_a_term(part: &crate::message::Part) -> Option<&antt_text::show::Term> {
fn main_clause(sentence: &str) -> &str {
fn not_accepted_text(whole: &str, by: &str) -> String {
fn not_had_json(not_had: &crate::message::NotHad) -> Value {
fn obligation_lines(o: &Obligation, shown_applied: bool) -> String {
fn on_a_number(note: &str) -> Option<(u32, &'static str)> {
fn one_form_in(e: &Entry, room: &TextRoom<'_>) -> String {
fn origin_json(origin: &Origin, span: &dyn Fn(Span) -> Value) -> Value {
fn own_sentence(message: &str) -> &str {
fn part_json(part: &crate::elab::error::PartOfTheGoal, span: &dyn Fn(Span) -> Value) -> Value {
fn parts(sentence: &str) -> Vec<&str> {
fn pieces_in_lines(
fn plural(n: usize) -> &'static str {
fn quoted_refusal(sentence: &str) -> Option<usize> {
fn reason_json(why: &crate::message::WhyNot) -> Value {
fn sentences(text: &str) -> Vec<&str> {
fn shown_text_in(s: &Shown, room: &TextRoom<'_>) -> String {
fn split_outside_quotes<'s>(text: &'s str, at: &str) -> Vec<&'s str> {
fn stated_if_it_fits(e: &Entry) -> Option<&String> {
fn stated_whole<'g>(g: &'g Goal, t: &Shown, room: &TextRoom<'_>) -> Option<&'g [String]> {
fn term_entry(term: &antt_text::show::Term, within: &str, each: usize, room: &mut usize) -> Value {
fn the_first_few(names: &[&str]) -> String {
fn token_at(text: &str, (from, to): (usize, usize)) -> &str {
fn unfolded(g: &Goal, normal: &str, next: &str, room: &TextRoom<'_>) -> String {
fn unfolded_whole<'t>(t: &'t Shown, room: &TextRoom<'_>) -> Option<&'t str> {
fn unmasked(lines: Vec<String>) -> Vec<String> {
fn what_cannot_be_written(laid: &ByShape, says_so: bool) -> Vec<String> {
fn whole_in_lines<'l>(
fn with_its_texts_masked(words: &str) -> String {
fn with_long_spans_elided(message: &str) -> String {
fn words_of_a_print(text: &str) -> impl Iterator<Item = &str> {
impl Asked {
impl ByShape {
impl Cascade {
impl CaughtDuring {
impl ConstraintKind {
impl ConstraintRef {
impl crate::wire::Wire for PartsAtAHole {
impl DeclKind {
impl Default for TextRoom<'_> {
impl Entry {
impl EntryKind {
impl Goal {
impl Goal {
impl Goal {
impl HelpOutcome {
impl Note {
impl NoteKind {
impl Obligation {
impl OriginKind {
impl RecordInScope {
impl Shown {
impl Shown {
impl Signature {
impl Stuck {
impl UnfoldingHelp {
impl Waiting {
impl Waits {
impl WithUseLines {
impl<'s> Printed<'s> {
impl<'s> Renamed<'s> {
mod tests {
pub const AT_A_DEAR_TYPE_NOTE: &str =
pub const AXIOM_NOT_ACCEPTED: &str = "AxiomNotAccepted";
pub const BY_SHAPE: antt_text::show::Room = antt_text::show::Room {
pub const CHOSE_DATA_NOTE: &str = " has chosen a term of a type that is data";
pub const COMPUTED_PRINT_CAP: usize = GOAL_PRINT_CAP / 4;
pub const DATA_CAP: usize = 16 << 20;
pub const DATA_ROOM: usize = 256 << 20;
pub const GOAL_CAP: usize = 16 * SHOWN_CAP;
pub const GOAL_PRINT_CAP: usize = GOAL_CAP - 1 - antt_text::print::CUT_MARKER.len();
pub const IMPLICIT_BINDERS_NOTE: &str = "in this goal,";
pub const INTERNAL_NOTE: &str = "internal:";
pub const LARGE_SOLUTION_NOTE: &str = "large solution:";
pub const LATER_LINE: usize = 400;
pub const LIKE_A_CONSTRUCTOR_NOTE: &str =
pub const LIKE_A_DEFINITION_NOTE: &str =
pub const LINE: usize = 200;
pub const LINES_OF_AN_ASIDE: usize = 24;
pub const MATCHED_PRINT_CAP: usize = GOAL_PRINT_CAP - 1;
pub const MATTER_CAP: usize = 16 * 1024;
pub const ONE_LINE: usize = 160;
pub const PRINT_CAP: usize = SHOWN_CAP - 1 - antt_text::print::CUT_MARKER.len();
pub const PROBE_NOT_JUDGED_NOTE: &str = "probe not judged:";
pub const REPORT_BUGS_TO: &str = "antt's owners (antt's README.md says where)";
pub const SHORT_TRIALS: (u32, u64) = (3, 60_000);
pub const SHOWN_CAP: usize = 4096;
pub const SOLVED_LATE_NOTE: &str = "solved late:";
pub const SPAN_CAP: usize = 1200;
pub const SUMMARY_CAP: usize = 320;
pub const TERM_CAP: usize = 16 * 1024;
pub const TERMS_CAP: usize = 64 * 1024;
pub const TRIAL_RUNS: u32 = 16;
pub const TRIAL_SHARE: u64 = 5;
pub const TRIALS_OF_A_TACTIC: u64 = 800_000;
pub const UNDER_A_COMPUTED_FORM: antt_text::show::Room = antt_text::show::Room {
pub const WAITING_MORE: (&str, &str) = (
pub const WHOLE_IN_TEXT: usize = 4 * SHOWN_CAP;
pub enum CaughtDuring {
pub enum ConstraintKind {
pub enum CutBy {
pub enum DeclKind {
pub enum EntryKind {
pub enum HelpOutcome {
pub enum NoteKind {
pub enum OriginKind {
pub enum Signature {
pub enum Stuck {
pub fn abridged(message: &str) -> String {
pub fn advice_json(o: &mut Value, finding: &str, advice: Option<&str>) {
pub fn asked_json(a: &Asked) -> Value {
pub fn aux_json(a: &crate::session::AuxReport) -> Value {
pub fn axioms_not_accepted_among(modules: &[crate::session::ModuleReport]) -> Vec<String> {
pub fn axioms_not_accepted_in(checked: &crate::session::Checked) -> Vec<(Span, String)> {
pub fn beneath_json(
pub fn cap(s: String) -> String {
pub fn cap_of_a_goal(s: String) -> String {
pub fn cascades(decls: &[crate::session::DeclReport]) -> Vec<Cascade> {
pub fn caught_json(c: &Caught) -> Value {
pub fn constraint_text(c: &ConstraintRef) -> String {
pub fn context_lines(g: &Goal) -> Vec<String> {
pub fn context_lines_in(g: &Goal, room: &TextRoom<'_>) -> Vec<String> {
pub fn definition_name(
pub fn edit_text(e: &Edit) -> String {
pub fn entry_text(e: &Entry) -> String {
pub fn face_text(f: &Face) -> String {
pub fn filled(text: &str) -> String {
pub fn goal_json(g: &Goal, span: &dyn Fn(Span) -> Value) -> Value {
pub fn goal_text(g: &Goal) -> String {
pub fn goal_text_after(g: &Goal, before: Option<&Goal>) -> String {
pub fn goal_text_in(g: &Goal, room: &TextRoom<'_>) -> String {
pub fn goal_type_text(g: &Goal) -> String {
pub fn goal_type_text_behind(g: &Goal, columns: usize) -> String {
pub fn goal_type_text_in(g: &Goal, columns: usize, room: &TextRoom<'_>) -> String {
pub fn header_warning_text(w: &crate::scope::HeaderWarning) -> String {
pub fn holes_shown_text(g: &Goal, at: impl Fn(Span) -> String) -> String {
pub fn implicit_binders_note(names: &[&crate::ast::ImplicitBinder]) -> String {
pub fn in_text<'t>(text: &'t str, room: &TextRoom<'_>) -> std::borrow::Cow<'t, str> {
pub fn internal_note(what: impl std::fmt::Display) -> String {
pub fn is_a_warning(note: &str) -> bool {
pub fn is_quoted_whole(span: &str) -> bool {
pub fn kernel_json(v: Option<&KernelView>) -> Value {
pub fn kernel_views(checked: &crate::session::Checked) -> Vec<Option<KernelView>> {
pub fn kernel_views_of(
pub fn keys_sorted(mut v: Value) -> Value {
pub fn laid_out(message: &crate::message::Message, around: usize) -> Vec<String> {
pub fn laid_out_placing(
pub fn laid_out_spelling(
pub fn library_kernel_views(
pub fn like_a_constructor_note(name: &str, ty: &str) -> String {
pub fn line_of_names(g: &Goal, shown: &str, columns: usize) -> String {
pub fn line_on_a_forms_constant(text: &str) -> Option<&'static str> {
pub fn lines_beside_the_context(g: &Goal) -> Vec<String> {
pub fn lines_for_all(goals: &[&Goal]) -> Option<Vec<crate::message::Import>> {
pub fn lines_needed<'t>(
pub fn matter_json(o: &mut Value, message: &crate::message::Message, span: &dyn Fn(Span) -> Value) {
pub fn message_json(o: &mut Value, message: &str, expected: Option<&str>, actual: Option<&str>) {
pub fn metavariables_shown(text: &str, shown: &mut crate::hash::Set<u32>) {
pub fn metavariables_shown_within(what: &impl std::fmt::Debug, shown: &mut crate::hash::Set<u32>) {
pub fn native_warning_text(w: &crate::session::native_walk::NativeWarning) -> String {
pub fn native_warnings_json(warnings: &[crate::session::native_walk::NativeWarning]) -> Value {
pub fn note_kind(note: &str) -> Option<&'static str> {
pub fn note_laid_out(note: &str, before: usize, label: &str) -> Vec<String> {
pub fn obligation_json(o: &Obligation, span: &dyn Fn(Span) -> Value) -> Value {
pub fn obligation_text(o: &Obligation) -> String {
pub fn obligations_text(
pub fn own_row_json(row: &OwnRow, span: &dyn Fn(Span) -> Value) -> Value {
pub fn place_json(file: &str, m: &crate::session::ModuleReport, lines: &LineMap, s: Span) -> Value {
pub fn plugins_json(behind: &[crate::plugin::Behind]) -> Value {
pub fn related_json(r: &crate::elab::error::Related, span: &dyn Fn(Span) -> Value) -> Value {
pub fn shown_json(s: &Shown) -> Value {
pub fn shown_text(s: &Shown) -> String {
pub fn sides_json(o: &mut Value, expected: Option<&str>, actual: Option<&str>) -> bool {
pub fn span_json(
pub fn stuck_words(s: &Stuck) -> String {
pub fn summary(message: &str) -> String {
pub fn terms_json(o: &mut Value, message: &crate::message::Message) {
pub fn to_paste(lines: &[crate::message::Import]) -> String {
pub fn tried_lines(o: &Obligation) -> Vec<String> {
pub fn tried_text(c: &ConstraintRef) -> String {
pub fn unfolding_help_json(h: &UnfoldingHelp) -> Value {
pub fn unfolding_help_text(h: &UnfoldingHelp) -> String {
pub fn unused_on_a_line_text(leaves: &[&str]) -> String {
pub fn unused_use_text(leaf: &str) -> String {
pub fn unused_uses_text(leaves: &[&str], file: &str) -> String {
pub fn waited_for_text(n: u32, what: &str) -> String {
pub fn waiting_more_text(k: usize) -> String {
pub fn waiting_note(note: &str) -> Option<u32> {
pub fn waiting_note_text(n: u32, what: &str, said: &str) -> String {
pub struct Asked {
pub struct ByShape {
pub struct Cascade {
pub struct Caught {
pub struct ConstraintRef {
pub struct Edit {
pub struct Entry {
pub struct Face {
pub struct FieldLine {
pub struct Goal {
pub struct KernelView {
pub struct Note {
pub struct Obligation {
pub struct Origin {
pub struct OwnRow {
pub struct PartsAtAHole(pub Vec<crate::elab::error::PartOfTheGoal>);
pub struct Probe {
pub struct Projection {
pub struct RecordInScope {
pub struct Refusal {
pub struct Shown {
pub struct ShownHole {
pub struct TextRoom<'a> {
pub struct UnfoldingHelp {
pub struct WaitedFor {
pub struct Waiting {
pub struct Waits {
pub struct WholeTypes {
pub struct WithUseLines {
pub(crate) const A_FIELD_BY_ITS_LABEL: &str = "`_@0` is a field meant by its label, `_`. The surface language has no spelling for it, so a form that holds it does not paste back";
pub(crate) const A_FORM_LEFT_BLANK: &str = "`_` is a proof that an `unfold … in` gives. No text can write its name, and two `_` may be different proofs. It pastes back where antt can infer it";
pub(crate) const A_FORMS_CONSTANT: &str = "A name such as `x.@unfold-1` is the constant that an `unfold … in` stands for. No text can write that name, so a print that holds one does not paste back: write `_` for the name and its arguments, which serves where antt can infer them. To name the constant, move the term under that `unfold … in` into a definition of its own, with an `unfolding` line";
pub(crate) const A_HIDDEN_NAME: &str = "`x@k` is the `x` behind `k` nearer names of that spelling, such as a record type's label. A form that holds it does not paste back. If that `x` is a variable of yours, rename it. Otherwise name a term that holds it just outside what hides it, `let m = p x in …`, or give the label another binder, `x as y : A`";
pub(crate) const AN_ITEM_IN_A_MARK: &str = "`‹private …›`, `‹out of reach …›` and `‹where-bound …›` mark an item that antt has no text for here, so a form that holds one does not paste back. Put `_` for the term that holds the mark: antt fills it in if it can infer it";
pub(crate) const ARITH: &str = "Prim.Native.Nat.Arith.";
pub(crate) const AS_A_GOAL: &str = "computed as a goal is, one side reads";
pub(crate) const AS_PRINTED: &str = "as printed, the";
pub(crate) const BY_ANOTHER_NAME: &str = "A library may open such definitions by another name: a list `pub unfolding K = …`, or an `unfoldable` definition whose own line names them, as `computes` of `native.Int`";
pub(crate) const CALLS_WORTH_SHOWING: usize = 600;
pub(crate) const DIFFER_IN_PROOFS: &str = "differ only in proofs that `omega` found (each call gives its own term): take the proof as an argument, or join the proofs, by `grind le_prop` or as in `ap f (le_prop _ _)`, with `from native.Bridge use le_prop`; for equations, `ℕ_set _ _ _ _` of `native.Nat`";
pub(crate) const fn room_of_a_normal_form(a_computed_form: bool) -> antt_text::show::Room {
pub(crate) const HELP_MET_A_BUG: &str =
pub(crate) const MOST_LED_TO: usize = 64;
pub(crate) const NOT_CONFIRMED: &str = ", whose type antt has not confirmed";
pub(crate) const READS_THE_SAME: &str = "the normal form reads as the type does: ";
pub(crate) const TO_DECIDE_IT: &str = "to decide it, write:";
pub(crate) const UNLIKE_CAP: usize = DIFFERENCE_CAP.0;
pub(crate) const WAITING_SHOWN: usize = 5;
pub(crate) enum LineName {
pub(crate) fn a_list_set_tight_note(name: &str) -> String {
pub(crate) fn a_print_names(text: &str, name: &str) -> bool {
pub(crate) fn a_print_shows(text: &str, name: &str) -> bool {
pub(crate) fn agree_as_far_as_read(clause: &str) -> bool {
pub(crate) fn are_long(types: &[String; 2]) -> bool {
pub(crate) fn are_long_and_not_computed(message: &str, types: &[String; 2]) -> bool {
pub(crate) fn around_a_face(f: &Face) -> Around {
pub(crate) fn around_a_hypothesis(e: &Entry) -> Around {
pub(crate) fn around_a_value(e: &Entry) -> Around {
pub(crate) fn at_a_dear_type_note(name: &str) -> String {
pub(crate) fn begins_with_a_clause(message: &str) -> bool {
pub(crate) fn blanks_that_wait(g: &Goal) -> Vec<String> {
pub(crate) fn capital_as_a_constructor_note(name: &str, ty: &str) -> String {
pub(crate) fn closed_over_text(o: &Obligation) -> &'static str {
pub(crate) fn face_is_wide(f: &Face) -> bool {
pub(crate) fn how_it_begins(is: &str, normal: &str) -> Option<String> {
pub(crate) fn hypothesis_is_wide(e: &Entry) -> bool {
pub(crate) fn implicit_arguments(binders: &[crate::ast::ImplicitBinder]) -> Option<String> {
pub(crate) fn is_whole_within(text: &str, bytes: usize) -> bool {
pub(crate) fn keeps_its_end(message: &str) -> bool {
pub(crate) fn like_a_constructor_note_in_a_tuple(name: &str, ty: &str) -> String {
pub(crate) fn like_a_constructor_note_out_of_reach(
pub(crate) fn like_a_definition_note(name: &str, why: &str) -> String {
pub(crate) fn marks_in(text: &str) -> Marks {
pub(crate) fn may_be_a_native_operation(whole: &str) -> bool {
pub(crate) fn native_laws<'a>(
pub(crate) fn native_laws_in_words(laws: &crate::matter::reason::NativeLaws) -> &'static str {
pub(crate) fn native_operations<'a>(operations: impl IntoIterator<Item = &'a str>) -> String {
pub(crate) fn near_a_constructor_note(
pub(crate) fn not_determined_text(o: &Obligation) -> String {
pub(crate) fn omega_reads(whole: &str) -> bool {
pub(crate) fn one_place_apart(own: &str, run: &str) -> Option<(String, String)> {
pub(crate) fn out_of_scope_at_a_blank(variables: &[String], places: &[String]) -> Option<String> {
pub(crate) fn parts_at_an_eliminator(clause: &str) -> bool {
pub(crate) fn say(line: std::fmt::Arguments<'_>) {
pub(crate) fn says_nothing_of_where_they_differ(message: &str, alike_as_quoted: bool) -> bool {
pub(crate) fn says_where_alone_they_differ(clause: &str) -> bool {
pub(crate) fn says_where_they_first_differ(clause: &str) -> bool {
pub(crate) fn shows_nothing(clause: &str) -> bool {
pub(crate) fn stated_is_wide(bytes: usize) -> bool {
pub(crate) fn terms_within(
pub(crate) fn the_one_pair(
pub(crate) fn the_pair_as_text(
pub(crate) fn the_two_whole(
pub(crate) fn unfolded_is_wide(bytes: usize) -> bool {
pub(crate) fn value_is_wide(e: &Entry) -> bool {
pub(crate) fn what_they_compute_to(
pub(crate) fn what_they_compute_to_whole(
pub(crate) fn where_conversion_refused(
pub(crate) fn where_they_differ(what: &str, one: (&str, &str), other: (&str, &str)) -> String {
pub(crate) fn where_they_differ_further_on(
pub(crate) fn would_be_wide(e: &Entry, more: usize) -> bool {
pub(crate) struct Marks {
pub(crate) struct UseAs {
pub(crate) type Around = (antt_text::show::Room, (usize, usize));
struct Bound {
struct Printed<'s> {
struct Renamed<'s> {
use crate::span::{LineMap, Span};
use serde_json::{Value, json};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
