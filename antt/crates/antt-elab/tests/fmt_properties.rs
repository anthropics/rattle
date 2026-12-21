


















































































                                && !gap.ends_with(char::is_whitespace));
                                && term[at].starts_with('.')
                            || (at < term.len()
                        "refused: {e}\n--- at column {}, in a line indented by {}, the term:\n{src}",
                        "{why}\n--- at column {}, in a line indented by {}, the term:\n{src}\n--- laid out:\n{out}",
                        &mut alike
                        &mut apart
                        (at > 0 && term[at - 1] == "." && !gap.starts_with(char::is_whitespace))
                        *b = if *b == b'\n' { b'\n' } else { b' ' };
                        .collect::<Vec<_>>()
                        .into(),
                        .into(),
                        .join("\n"),
                        .lines()
                        .map(str::trim_end)
                        0 => gap.trim_start_matches(' '),
                        _ => gap,
                        _ if at == term.len() => gap.trim_end(),
                        place.column, place.indent
                        place.column, place.indent
                    "a blank line stands in the term, not after a comment on a line of its own"
                    "a line after the first is not indented past the line that the term stands in"
                    ("first", &out),
                    ("in", src),
                    ("other", &other),
                    ("second", &back)
                    )),
                    ));
                    *if tree == first.0 {
                    .concat()
                    .join("\n");
                    .unwrap_or_else(|e| panic!("{label} at {at:?}: {}\n{src}", e.message))
                    // (nothing of the term follows the last gap, and nothing goes before the first)
                    assert_eq!(tree == first.0, read == first.1, "{term}\n{moved}");
                    case(format!("{before}{gap}{after}"), place, against_a_dot);
                    case(format!("{first}{plain}{last}"), place, false);
                    Err(_) => passed_over += 1,
                    for b in &mut bare[c.start as usize..c.end as usize] {
                    let (before, after) = (term[..at].join(" "), term[at..].join(" "));
                    let (first, last) = (first.trim_start_matches(' '), last.trim_end());
                    let against_a_dot =
                    let gap = match at {
                    Ok(_) => wrong.push(format!(
                    sp.text(s)
                    wrong.push(format!(
                    || flat.chars().count() > 60
                    || text.trim().contains('\n')
                    || text.trim().is_empty()
                    }
                    } += 1;
                    } else {
                    };
                !e.message.to_string().is_empty() && !e.render(&src).is_empty(),
                "a refusal with no words"
                "antt-fmt-{}-{name}.antt",
                "not idempotent by itself; the second time:\n{again}"
                "not idempotent in its host's line; the second time:\n{again}"
                "the refusal's place {from}..{to} is not in the text"
                "{label} at {at:?}: not settled in one pass\n--- input:\n{term}\n--- first:\n{out}\n--- second:\n{again}"
                "{label}: {calls} bodies for {uses} uses"
                && !p.to_string_lossy().ends_with(".expected.antt")
                &[
                ),
                );
                );
                .strip_prefix(&root)
                .to_string();
                .to_string_lossy()
                .unwrap()
                // another text of the term (a `do` block ends at a line that begins left of its statements)
                // the same lines with spaces for the comments: if antt refuses those too, the line breaks have made
                ]
                _ => None,
                antt_elab::token::Trivium::Comment(sp) => Some(
                assert_eq!(wrong_with(&term_from, &src, &out, place), None, "{said}");
                calls % uses == 0 && calls <= 3 * uses,
                check_properties(&format!("broken {seed}"), &src);
                column: 4,
                column: indent,
                decls += &format!("{}{head}{opener}\n", " ".repeat(2 * k));
                decls += &format!("{}{}\n", " ".repeat(2 * depth), line.replace("%s", body));
                false => place.indent + 1,
                fmt::format_among(src, unlimited, &Default::default(), &[], width).unwrap()
                fmt::format_term(&src, whole, &syntax, &plugins, at, stack)
                fmt::Place { column, ..place },
                for c in antt_elab::plugin::comments(&src, whole) {
                for gap in &gaps {
                for last in gaps.iter().skip(written_out / 2).step_by(5) {
                from <= to && src.get(from..to).is_some(),
                if let Some((tree, read)) = both(&moved) {
                if let Some(why) = wrong_with(road, &src, &out, place) {
                indent,
                indent: 0,
                label,
                label.replace([' ', '/'], "-")
                let bare = lines[k].trim_start();
                let bare = String::from_utf8(bare).expect("only whole comments were blanked");
                let column = (lines[k].len() - bare.len()).saturating_add_signed(by);
                let head = if k == 0 && opener == "do" { "a = " } else { "" };
                let moved = [&lines[..k], &[&*moved], &lines[k + 1..]]
                let moved = format!("{}{bare}", " ".repeat(column));
                let mut bare = src.clone().into_bytes();
                let src = format!("{}{term}", host_before(at));
                let whole = antt_elab::span::Span::new(0, src.len());
                let whole = Span::new(src.len() - term.len(), src.len());
                match road(&format!("{host}{bare}"), place.column, place) {
                out == again,
                return false;
                return Some(
                return Some(
                Span::new(end - antt.len(), end),
                tried += 1;
                true => place.indent,
                words.contains(&"let")
                |term: &str| term_from(&format!("{}{term}", host_before(place)), column, place);
                }
                }
                }
                }
                }
                }
            ",",
            ",",
            "[", "i", "=", "0", "↦", "a", "|", "i", "=", "1", "↦", "b", "]",
            "a = (do w) → ⟦let q⟧\n",
            "a = (do w) → ⟦let\n q⟧\n",
            "a = (⟦let q⟧ y).0\n",
            "a = do v ← ⟦let q⟧; v\n",
            "a = do ⟦let q⟧ → do w\n",
            "a = do\n  v ← ⟦let\n   q⟧\n  v\n",
            "a = do\n  ⟦let flush⟧ → do w\n  x\n",
            "a = do\n  ⟦let q⟧ → do w\n    ; x\n",
            "a = do\n  ⟦let\n   q⟧\n      → do w\n  x\n",
            "a = do\n  ⟦let\n   q⟧\n      → do w\n",
            "a = do\n  ⟦let\nflush⟧\n      → do w\n  x\n",
            "a = elim [ zero ↦ ⟦let q⟧ | suc n ↦ y ]\n",
            "a = elim [\n  | zero ↦ ⟦let\n   q⟧\n  | suc n ↦ y\n]\n",
            "a = h (\n  do\n    v ← ⟦let\n     q⟧\n    v,\n  y,\n)\n",
            "a = h (\n  k (\n    ⟦let\n     q⟧,\n    y,\n  ),\n  z,\n)\n",
            "a = h (\n  k (x, y),\n  k (\n    ⟦let\n     q⟧,\n    y,\n  ),\n  do v ← ⟦x⟧; v,\n)\n",
            "a = h (\n  ⟦@⟧,\n  (\n    ⟦let\n     q⟧,\n    y,\n  ),\n)\n",
            "a = h (\n  ⟦let\n   q⟧,\n  y,\n)\n",
            "a = h (\n  ⟦let\n   q⟧,\n  y,\n)\n",
            "a = h (\n  ⟦↑k (\n    ⟦let\n     q⟧,\n    z,\n  )⟧,\n  y,\n)\n",
            "a = h (do v ← ⟦let q⟧; v, y)\n",
            "a = h (k (x, y), k (⟦let q⟧, y), do v ← ⟦x⟧; v)\n",
            "a = h (k (⟦let q⟧, y), z)\n",
            "a = h (⟦@⟧, (⟦let q⟧, y))\n",
            "a = h (⟦let q⟧, y) → do w\n",
            "a = h (⟦let q⟧, y)\n",
            "a = h (⟦x\n⟧, y)\n",
            "a = h (⟦x⟧, do v ← ⟦ x  y ⟧; v)\n",
            "a = h (⟦x⟧, do v ← ⟦x y⟧; v)\n",
            "a = h (⟦x⟧, y)\n",
            "a = h (⟦↑ k (⟦let q⟧, z)⟧, y)\n",
            "a = h ⟦let q⟧ (do w).f\n",
            "a = h ⟦let q⟧ (let y = do w\n    in y).f\n",
            "a = h ⟦let q⟧ y\n",
            "a = h\n    (⟦let q⟧, y)\n",
            "a = record { f = ⟦let q⟧; g = y }\n",
            "a = record {\n  f = ⟦let\n   q⟧;\n  g = y;\n}\n",
            "a = ⟦@⟧\nb = do v ← (⟦let q⟧, y); v\n",
            "a = ⟦@⟧\nb = do\n  v ← (\n    ⟦let\n     q⟧,\n    y,\n  )\n  v\n",
            "a = ⟦let alone⟧ → do w\n",
            "a = ⟦let flush⟧ → do w; y\n",
            "a = ⟦let q⟧ → do do w\n",
            "a = ⟦let q⟧ → do w\n  where\n    b = c\n",
            "a = ⟦let q⟧ → do w\n",
            "a = ⟦let q⟧ → elim [ a ↦ do w | c ↦ do d ]\n",
            "a = ⟦let q⟧ → ⟦x⟧ → do w\n",
            "a = ⟦let q⟧ →\n    do w\n",
            "a = ⟦q⟧ → do w\n",
            "a = ⟦q⟧ → do w\n",
            "a =\n    (⟦let\n     q⟧\n      y).0\n",
            "a =\n    h (\n      ⟦let\n       q⟧,\n      y,\n    )\n    → do w\n",
            "a =\n    h\n      ⟦let\n       q⟧\n      (do w).f\n",
            "a =\n    h\n      ⟦let\n       q⟧\n      (let y = do w\n        in y).f\n",
            "a =\n    h\n      ⟦let\n       q⟧\n      y\n",
            "a =\n    ⟦let\n     alone\n⟧\n    → do w\n",
            "a =\n    ⟦let\n     q⟧\n    → do do w\n",
            "a =\n    ⟦let\n     q⟧\n    → do w\n  where\n    b = c\n",
            "a =\n    ⟦let\n     q⟧\n    → do w\n",
            "a =\n    ⟦let\n     q⟧\n    → do w\n",
            "a =\n    ⟦let\n     q⟧\n    → elim [ a ↦ do w | c ↦ do d ]\n",
            "a =\n    ⟦let\n     q⟧\n    → ⟦x⟧\n    → do w\n",
            "a =\n    ⟦let\nflush⟧\n    → do w; y\n",
            "a body of one line",
            "a break before the opener",
            "a closer alone on its line",
            "a do in a do",
            "a do in a tuple",
            "a last line that is indented",
            "a statement",
            "a",
            "a".repeat(fmt::WIDTH - 24)
            "antt in a body in antt",
            "as",
            "b",
            "before a semicolon of the do around it",
            "before a where",
            "before an in",
            "before the body",
            "behind a group that the body opens first",
            "behind the second body",
            "bodies in bodies",
            "bodies of one line",
            "c",
            "cases",
            "deep nesting: formatting would indent the line that holds this by {indent} columns, past the formatter's limit of {} (which says nothing about whether the text type-checks); nest what stands around it less deeply",
            "do",
            "elim", "n", "[", "zero", "↦", "a", "|", "suc", "m", "h", "↦", "b", "]",
            "ended by a closer",
            "ended by a separator",
            "f x",
            "from Sample.Arith use syntax ⟦◌⟧\n\n{{- a{blanks}\nb -}}\nx =\n    f\n      ⟦\"c  \n  \nd\"⟧\n      ⟦e \nf⟧ {{- g{blanks}\nh -}}\n"
            "in a do that the body opens first",
            "let", "x", ":", "A", "=", "a", "in", "let", "y", "=", "b", "in", "f", "x", "y",
            "M.{",
            "N.{",
            "no group",
            "no separators",
            "on the next line",
            "only what holds it",
            "record",
            "syntax",
            "the comment is kept, once\n{out}"
            "the formatter asks for no module, and so not for `{name}`"
            "the formatter asks for no module, and so not for `{name}`"
            "the formatter builds no use",
            "the formatter builds no use",
            "tuple",
            "two deep",
            "two statements",
            "use package.{}.{last}.{{b, c}}",
            "written over several lines and laid out on one",
            "x",
            "{label}: another layout by way of {width} columns {}",
            "{label}: not idempotent {}\n--- input:\n{src}\n--- first:\n{out}\n--- second:\n{again}",
            "{label}: output differs from {} (ANTT_BLESS_FMT_GOLDENS=1 renews it: read the diff)\n--- got:\n{out}",
            "{label}: the formatted output does not parse: {} {}\n--- input:\n{src}\n--- output:\n{out}",
            "{label}: the golden is not a fixed point"
            "{out}"
            "}",
            "}",
            "⟦◌⟧",
            && !p.to_string_lossy().ends_with(".core.antt")
            &[],
            &antt_elab::plugin::Plugins::default(),
            &format!("a = h ({chain}, y)\n"),
            &nest(deepest + 1, "x = y\n"),
            &src,
            )
            )),
            ));
            ));
            );
            );
            );
            );
            )?;
            .any(|c| c.end as usize == at + line.len() && (c.start as usize) <= at + indented);
            .collect()
            .collect();
            .collect();
            .expect_err("the plug-in refuses the word");
            .filter(|it| it.1.file.len() == 1)?;
            .filter_map(|tr| match tr {
            .iter()
            .map(str::trim_end)
            .map(|k| format!("a{k} = h (⟦let q⟧, y)\n"))
            .map_err(|e| e.message.to_string())
            .map_err(|e| e.message.to_string())?;
            .ok()
            .unwrap_or_else(|e| panic!("{label}: {}\n--- in:\n{text}", e.render(text)));
            .unwrap_or_else(|e| panic!("{label}: {}\n--- in:\n{text}", e.render(text)));
            .unwrap_or_else(|e| panic!("{}: {e}", expected_path.display()));
            .unwrap_or_else(|e| panic!("{}\n--- in:\n{text}", e.render(text)))
            .unwrap_or_else(|e| panic!("{}\n{term}", e.message))
            // (a fixture that does not parse fails here by name; the fixture gate refuses one too)
            // (and so may any line of a term that begins its line)
            // (cut out of a line that is indented far, a layout may read otherwise)
            // (the closer of a group over several lines stands under the line that holds its opener)
            // both ends at once
            // one gap
            1,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            4,
            4,
            4,
            4,
            _ => place.indent + 1,
            _ if words.contains(&"flush") => 0,
            _ if words.contains(&"under") => place.column,
            antt_elab::span::Span::new(0, 3),
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            assert!(
            assert!(
            assert!(
            assert!(
            assert_eq!(both(&out).as_ref(), Some(&first), "{out}");
            assert_eq!(in_its_line(&out).as_ref(), Ok(&out), "{said}");
            assert_eq!(within(&out), out, "seed {seed}, {width} columns:\n{src}");
            at,
            at.whole,
            at.whole,
            By::Column => place.column < 20,
            By::Text => {
            By::Text,
            case(plain.clone(), place, false);
            check_properties(&format!("nest {seed}"), &src);
            check_properties(&label, &src);
            column: 0,
            column: 4,
            continue;
            cx.term(Span::new(from, from + PEEKED.len()), place)?;
            dir.join(format!(
            dump(
            dump(label, &[("in", src), ("first", &out), ("second", &again)])
            dump(label, &[("in", src), ("out", &out)])
            e.render(&out),
            Err(_) => wrong.push(seed),
            Err(_) if against_a_dot => passed_over += 1,
            Err(e) => {
            expected,
            expected_path.display()
            false => flat,
            fmt::format(&expected, antt_terms::StackBudget::UNLIMITED).unwrap(),
            fmt::MAX_INDENT
            fmt::MAX_INDENT + 2,
            fmt::Place {
            fmt::Place {
            fmt::WIDTH,
            for (k, by) in (1..lines.len()).flat_map(|k| [-4, -2, 2, 4].map(|by| (k, by))) {
            for at in 0..=term.len() {
            for first in gaps.iter().step_by(3) {
            for k in 0..depth {
            for line in lines {
            format!("{before}{other}{between}{it}{}", &src[end..])
            format!("⟦↑ h ({inner}, y)⟧")
            gaps.push(format!(" -- b\n{pad}{comment}\n    "));
            gaps.push(format!("\n\n{pad}{comment}\n    "));
            gaps.push(format!("\n{pad}{comment}\n    "));
            gaps.push(format!("\n{pad}{comment}\n\n    "));
            gaps.push(format!("\n{pad}{comment}\n\n{pad}-- d\n    "));
            gaps.push(format!("\n{pad}{comment}\n{pad}-- d\n    "));
            if !line.is_empty() && indented < least {
            if indent < 10 {
            if line.is_empty() && !after_a_comment {
            indent: 0,
            indent: 0,
            let (_, calls) = settles(&label, &decls, By::Text, antt_terms::StackBudget::UNLIMITED);
            let (between, other) = (&src[to..next], &src[next..end]);
            let (from, to) = (e.span.start as usize, e.span.end as usize);
            let again = lay_out(&out);
            let alone = place.column == place.indent;
            let at = fmt::Place { column, indent };
            let column = place.column + 1;
            let end = at.body.end as usize;
            let Err(e) = parse_file(&src, antt_terms::StackBudget::UNLIMITED) else {
            let in_its_line =
            let kept = |c: &char| !c.is_whitespace() && !",;|".contains(*c);
            let label = format!("{} with {body}, {depth} deep", lines[0]);
            let label = path
            let laid_out = cx.term(
            let lay_out = |term: &str| {
            let least = match alone || line.trim_start().starts_with([')', '}', '⦄', ']']) {
            let lines: Vec<&str> = out.lines().collect();
            let mut decls = String::new();
            let out = fmt::format(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
            let out = fmt::format_term_among(&src, whole, &[], &plugins, &[], at, width, stack);
            let out = in_its_line(&src).unwrap_or_else(|why| panic!("seed {seed}: {why}\n{src}"));
            let out = lay_out(&term);
            let out = out.expect("it is laid out");
            let out = within(&src);
            let place = fmt::Place { column, indent };
            let place = fmt::Place { column, indent };
            let said = format!("seed {seed} at {place:?}:\n{src}\n---\n{out}");
            let src = common::Gen::crowded_with_comments(seed).term(column, indent);
            let src = common::Gen::new(seed).nest();
            let src = format!("{head}{term}");
            let src = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{label}: {e}"));
            let uses = decls.matches('⟦').count();
            let whole = Span::new(head.len(), head.len() + term.len());
            let within = |src: &str| {
            let words: String = body.chars().filter(kept).collect();
            None => kinds.push((kind, 1, w)),
            Ok(no) => refused += u64::from(no),
            Ok(out) => {
            out == expected,
            out.lines().all(|l| l.chars().count() <= fmt::WIDTH),
            out.matches("c").count(),
            out.push(p);
            p.extension().is_some_and(|x| x == "antt")
            place,
            read.expect("it parses in a file"),
            return Err(plugin::Refusal::new(at.body, "not on this line"));
            return Ok(at.text().trim().to_string());
            return Ok(format!("↑{laid_out}"));
            return Some("a comment touches a token".into());
            return Some(format!(
            return Some(format!(
            return Some(format!("its own layout is refused in its host's line: {e}"));
            sexp::file(&src, &toks, &cst),
            Some("the declaration that holds the term parses differently".into())
            Some((_, n, _)) => *n += 1,
            Span::new(4, src.len()),
            Span::new(from, src.len()),
            Span::new(from, src.len()),
            stack,
            stack,
            std::fs::write(&expected_path, out).unwrap();
            surface_files(&p, out);
            sx(label, &other) == before && back == out,
            text,
            tree = tree.replace(&format!("⟦{body}⟧"), &format!("⟦{words}⟧"));
            true
            true => words.join(&format!("\n{}", " ".repeat(margin))) + end,
            vec!["e", "f"]
            words
            || !(after.chars().next()).is_none_or(may_touch(")}⦄,;."))
            }
            }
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
        " -- c\n    ".into(),
        " -- c\n    -- d\n    ".into(),
        " {- c -} ".into(),
        " {- c -} -- d\n    ".into(),
        " {- c -} {- d -} ".into(),
        " {- c -}".into(),
        " {- c\n d -} ".into(),
        " {- c\n d -}\n    ".into(),
        " {- {- c -} -} ".into(),
        "!}", "\n", "\n ", "\n      ", " ", "\t", "\\", "←", "◌", "?", "_", "|", "=", ":", "→",
        "(", ")", "{", "}", "[", "]", ".", ";", ",", "@", "\"", "«", "»", "{-", "-}", "--", "{!",
        "(texts written under {} as antt-fmt-{}-*.antt)",
        "(⟦%s⟧).exit >>= λ v. ⌜ a ⌝ ∗ ((⟦%s⟧).entry >>= λ w. ⌜ b ⌝)",
        "a = do do ⟦⟧\n",
        "a = do v ← x; ⟦⟧\n",
        "a = do v ← ⟦let q⟧ {- c -}; v\n",
        "a = do v ← ⟦let q⟧; v -- c\n",
        "a = do v ← ⟦let q⟧; v {- c -}\n",
        "a = do v ← ⟦let q⟧; v\n  -- c\nb = x\n",
        "a = do v ← ⟦let q⟧; v\n-- c\nb = x\n",
        "a = do v ← ⟦let q⟧; {- c -} v\n",
        "a = do {- c -} v ← ⟦let q⟧; v\n",
        "a = h (do ⟦⟧, y)\n",
        "a = h ({- c -} ⟦let q⟧, y)\n",
        "a = h (⟦let q⟧ {- c -}, y)\n",
        "a = h (⟦let q⟧, y {- c -})\n",
        "a = h (⟦let q⟧, y) -- c\n",
        "a = h (⟦let q⟧, {- c -} y)\n",
        "a = h {- c -} (⟦let q⟧, y)\n",
        "a = {! do ⟦⟧ !}\n",
        "a plug-in that breaks lines".into()
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa(bbbbbbbbbbbbbbbbbbbbbbbbbb, cccccccccccccccccccccccccccc, dddddddddddddddddd)",
        "by the column, `do`s",
        "do a ← (do p; q); do r a; s",
        "do a ← f x; b ← (do c ← g a; h c); k a b",
        "do first_one x; do second_one y; do third_one z; last_one",
        "do2",
        "doblock",
        "each takes several lines\n{out}"
        "elim n [ | zero ↦ do a; b | suc m ↦ f «m» λ k. do g k; h k ]",
        "f : Id ℕ 0x9E37_79B1 0b1_0000\nf = g p.0xA 1_000 0o17 007 0x10ffFF b' '\n"
        "f : «in» → «x»\nf «λ» = M.«in».g «λ».«let» {«=» = «y»}\n"
        "f : ⦃o p : A⦄ → B\nf ⦃o⦄ ⦃p = -q⦄ = λ ⦃x⦄ ⦃y = z!⦄. g ⦃-o = e⦄\n"
        "f {- c -} (do u ← v; let w = u; k w) -- d",
        "found only {} surface fixtures under {}",
        "if x > 1 && x < 200 && x != 77 && x != 78 { x } else { let q = x; q }",
        "iflong",
        "long",
        "only {tried} cases ran: expected over 10,000"
        "only {tried} cases ran: expected over 10,000"
        "only {tried} cases ran: expected over 100,000"
        "only {tried} cases ran: expected over 100,000"
        "only {tried} cases ran: expected over 100,000"
        "open", "record", "data", "module", "mutual", "abbrev", "pattern", "package", "syntax",
        "record { x = do a; y = (b, do c; d,); }",
        "Sample"
        "Sample"
        "star",
        "t = ",
        "the plug-in of the formatter's tests".into()
        "the plug-in was handed {} bodies in {tried} layouts of terms that each hold a use of its syntax: is the syntax in force?",
        "unfold", "Type", "hcom", "\u{200b}", "\r", "⦃", "⦄", "instance", "b'",
        "{- c -} ".into(),
        "{- c -}".into(),
        "{label}: comments changed\n--- input:\n{src}\n--- output:\n{out}"
        "{label}: formatting changed the parse\n--- input:\n{src}\n--- output:\n{out}\n--- before: {before}\n--- after:  {after}"
        "{label}: formatting changed the parse\n--- input:\n{src}\n--- output:\n{out}\n--- before: {}\n--- after:  {}",
        "{label}: not settled in one pass\n--- input:\n{src}\n--- first:\n{out}\n--- second:\n{again}"
        "{label}: the layout is read otherwise\n--- input:\n{src}\n--- output:\n{out}"
        "{n} bodies in each of {n} + 1 runs\n{out}"
        "{passed_over} of {tried} cases were skipped because antt refused them even without comments: has a term stopped parsing?"
        "{refused} of {n} were refused"
        "{} of {tried} cases are wrong ({passed_over} passed over):\n\n{}",
        "λ r. do v ← (⟦%s⟧).entry; w ← (⟦%s⟧).exit; ⌜ r ≡ v ⌝",
        "λ r. do\n      v ← (⟦%s⟧).entry\n      ⌜ r ≡ v ⌝",
        "↦", "λ", "0", "0x", ".0", "where", "do", "let", "in", "elim", "as", "use", "mod", "pub",
        "⟦a_long_word_of_a_body a_long_word_of_a_body a_long_word⟧",
        "⟦a⟧",
        "⟦let flush q⟧",
        "⟦let q alone⟧",
        "⟦let q⟧",
        "⟦let under q⟧",
        "⟦↑a_function_with_a_long_name (its first argument) (its second argument) λ x. x⟧",
        "⟦↑f (⟦let q⟧, do a; b) x⟧",
        &[
        &[
        &[
        &[
        &["(", "a", ",", "b", ",", "c", ")"],
        &["(", "p", "q", ").1.2"],
        &["(", "x", ":", "A", ")", "×", "B", "×", "C"],
        &["(", "x", ":", "A", ")", "→", "B", "x"],
        &["a : ⟦%s⟧ → do w", "a = c"],
        &["a = ⟦%s⟧ where", "  b = c", "d = e"],
        &["a = ⟦%s⟧ where", "  b = ⟦%s⟧ → do w", "  c = e", "d = e"],
        &["a = ⟦%s⟧ → do w", "  where", "    b = c", "d = e"],
        &["a = ⟦%s⟧ → do w", "b = c"],
        &["a = ⟦%s⟧ → w", "b = c"],
        &["a = ⟦%s⟧ → w", "mutual", "  b = c", "d = e"],
        &["A", "→", "B", "→", "C"],
        &["A.B", "as", "C"],
        &["data D (x : ⟦%s⟧) : Type 0 where", "  c : D x", "d = e"],
        &["do", "\n      v", "←", "f", "x", "\n      g", "v"],
        &["do", "v", "←", "f", "x", ";", "g", "v"],
        &["f", "(", "g", "x", ")", "y"],
        &["f", "\"a -- b\"", "x"],
        &["f", "a", "⊞", "b", "⊞", "λ", "x", ".", "x"],
        &["f", "x", "y"],
        &["f", "{!", "x", "!}", "?", "?h"],
        &["f", "{", "A", "}", "x"],
        &["f", "⟦a⟧"],
        &["f", "⦃", "o", "=", "e", "⦄", "x"],
        &["h (⟦%s⟧ → do w", "  , y)", "x"],
        &["h (⟦%s⟧ → do w)", "x"],
        &["h (⟦%s⟧ → do w, y)", "x"],
        &["h ⟦%s⟧ (do w)", "x"],
        &["h ⟦%s⟧ (let y = do w", "    in y)", "x"],
        &["h ⟦%s⟧ ⟦↑ do w⟧", "x"],
        &["h ⟦%s⟧ ⟦↑ let y = do w", "    in y⟧", "x"],
        &["let y = ⟦%s⟧ → do w", "    in y", "x"],
        &["let y = ⟦%s⟧ → do w", "x"],
        &["let", "x", "=", "a", "in", "f", "x"],
        &["M"],
        &["M.{", "a", "}"],
        &["mod _ (x : ⟦%s⟧) where", "  b = c", "d = e"],
        &["record R (x : ⟦%s⟧) : Type 0 where", "  f : A", "d = e"],
        &["record { f = ⟦%s⟧ → do w", "  ; g = y }", "x"],
        &["record", "{", "x", "=", "a", ";", "y", "=", "b", "}"],
        &["v ← ⟦%s⟧ → do w", "x"],
        &["v ← ⟦%s⟧ → w", "x"],
        &["x", "⟦%s⟧ → do w"],
        &["x"],
        &["λ", "_", ".", "do", "g", "v"],
        &["λ", "r", ".", "f", "r"],
        &["⟦%s⟧ do w", "x"],
        &["⟦%s⟧ → (a, b)", "x"],
        &["⟦%s⟧ → (do w)", "x"],
        &["⟦%s⟧ → do do w", "x"],
        &["⟦%s⟧ → do h (a, b)", "x"],
        &["⟦%s⟧ → do u ← (do w); u", "x"],
        &["⟦%s⟧ → do u ← w; u", "x"],
        &["⟦%s⟧ → do w -- c", "x"],
        &["⟦%s⟧ → do w", "  ; y", "x"],
        &["⟦%s⟧ → do w", "x"],
        &["⟦%s⟧ → do w; y", "x"],
        &["⟦%s⟧ → do ⟦%s⟧", "x"],
        &["⟦%s⟧ → do ⟦r⟧", "x"],
        &["⟦%s⟧ → do", "  w", "x"],
        &["⟦%s⟧ → elim [ a ↦ b | c ↦ d ]", "x"],
        &["⟦%s⟧ → elim [ a ↦ do w | c ↦ do d ]", "x"],
        &["⟦%s⟧ → h (do w, y)", "x"],
        &["⟦%s⟧ → let y = a in y", "x"],
        &["⟦%s⟧ → record { f = a; g = b }", "x"],
        &["⟦%s⟧ → record { f = do w; g = b }", "x"],
        &["⟦%s⟧ → w", "x"],
        &["⟦%s⟧ → {! do w !}", "x"],
        &["⟦%s⟧ → λ z. do w", "x"],
        &["⟦%s⟧ → ⟦%s⟧ → do w", "x"],
        &["⟦%s⟧ →", "    do w", "x"],
        &["⟦a⟧", "(", "g", "⟦b⟧", ")", "⟦c⟧"],
        &["⟦a⟧", "x"],
        &["⟦a⟧"],
        &[("◌⊞◌".into(), None)],
        &[],
        &antt_elab::plugin::Plugins::default(),
        &format!("a = {term}\n"),
        &format!("{out}\ncanary : (zx : Zt) → ((zy : Zt) → B)\n"),
        &self,
        &self,
        &self,
        &self,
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
        ("x◌y◌", Some(0)),
        ("x◌y◌p◌", Some(0)),
        ("zero◌suc", None),
        ("α₁◌α₁", None),
        ("ℕ◌", Some(8)),
        ("◌[]◌", None),
        ("◌A◌B◌", Some(2)),
        ("◌f◌", Some(6)),
        ("◌g◌", Some(1)),
        ("◌xs", Some(9)),
        ("◌⊥◌even?", Some(9)),
        ((&*out, took) != (wanted, calls)).then(|| format!("{label}: {out:?}, {took}"))
        (at.start as usize, at.end as usize)
        (name.to_string(), level.map(|level| Fixity { assoc, level }))
        (out, breaks.calls.get() - before)
        (RATTLES_PLACES.iter()).flat_map(|p| RATTLES_BODIES.iter().map(move |b| (*p, *b)))
        )
        )
        )
        )
        ))
        ))
        ))
        ))
        ))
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
        );
        );
        *self.got.borrow_mut() = Some(laid_out);
        .and_then(|s| s.parse().ok())
        .and_then(|s| s.parse().ok())
        .chain(declarations.iter().map(|lines| ("mod _ where", *lines)));
        .collect();
        .collect();
        .collect();
        .filter(|p| {
        .filter_map(Result::ok)
        .filter_map(Result::ok)
        .into_iter()
        .map(String::from))
        .map(|(_, n, first)| format!("{n} x {first}"))
        .map(|e| e.path())
        .map(|e| e.path())
        .map_err(|e| e.message.to_string())
        .ok()
        .unwrap()
        .unwrap_or(300)
        .unwrap_or(6_000);
        .unwrap_or_else(|e| panic!("{label}: {}\n--- in:\n{src}", e.render(src)));
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        // (a comment over several lines is kept but for the white space at its lines' ends)
        // (one body may hold the text of another)
        // (one that hangs under `x`, 4 past it, before a `z` that would stand where `x` does)
        // (the text stands in a body on lines of its own, so that each character of it keeps its column)
        // a comment that would begin such a line is itself the place
        // a line that a comment forces stands further in than its declaration (in the text, right of `x`)
        0 => format!("(a_name_of_some_length, f a_name_of_some_length (g {inner} a_name))"),
        0 => src[..src.floor_char_boundary(rng.below(src.len()))].to_string(),
        0 => String::new(),
        1 => format!("(record {{ a_label = h {inner} a_name_of_some_length; b = c }})"),
        1 => format!("{before}{after}"),
        2 => format!("{before}{it} {it}{after}"),
        3 if to <= next => {
        4 => format!("{before}{piece}{after}"),
        5 => format!("{before}{it}{piece}{after}"),
        ],
        ],
        ],
        ],
        _ => format!("(a_name_of_some_length, {inner})"),
        _ => format!("{before}{piece} {it}{after}"),
        _ => None,
        _: &mut plugin::Scope<'_, '_, 't>,
        _: &mut plugin::Scope<'_, '_, 't>,
        after_a_comment = (comments.iter())
        antt_elab::span::Span::new(from, src.len()),
        antt_terms::StackBudget::UNLIMITED,
        assert!(
        assert!(
        assert!(
        assert!(calls == uses || calls == 2 * uses, "{label}: {calls} calls");
        assert!(out.contains(kept), "{kept} in {out}");
        assert_eq!(
        assert_eq!(
        assert_eq!((&*out, calls), (wanted, 6));
        assert_eq!(breaks.calls.get(), calls, "{word}");
        assert_eq!(calls, 2 * m);
        assert_eq!(comments(&src), comments(&out), "seed {seed}:\n{src}");
        assert_eq!(e.span.text(&src), word);
        assert_eq!(out.lines().last(), Some(&*last));
        assert_eq!(settles("a deep nest", &nest, By::Text, stack).1, 2);
        assert_eq!(settles("many bodies", &many, By::Text, stack).1, 2000);
        at += line.len() + 1;
        at = c.end as usize;
        at(11, 0, "f x\n                    -- c"),
        at: &plugin::Bracket<'_>,
        at: &plugin::Bracket<'_>,
        at: &plugin::Bracket<'_>,
        at: &plugin::Bracket<'_>,
        before == after,
        bodies.sort_by_key(|it| std::cmp::Reverse(it.len()));
        By::Column,
        calls,
        check_properties("the deepest nest", &src);
        check_properties(&format!("crowded {seed}"), &src);
        check_properties(&format!("seed {seed}"), &src);
        check_properties(&label, &src);
        check_properties_among(&format!("seed {seed}"), &src, &brought);
        comments(&out),
        comments(src),
        comments.push(lines.join("\n"));
        cx: &mut fmt::FmtScope<'_>,
        cx: &mut fmt::FmtScope<'_>,
        dir.display(),
        e.message.to_string(),
        Err(e) => panic!(
        Err(e) => return Some(format!("its own layout is refused: {e}")),
        Err(e) => {
        Err(format!(
        Err(format!(
        Err(plugin::Refusal::new(
        Err(plugin::Refusal::new(
        false => out,
        files.len() > 100,
        files.len(),
        fmt::format_among(src, unlimited, &Default::default(), brought, width)
        fmt::format_term(
        fmt::format_term(&text, whole, &syntax, &plugins, at, stack)
        fmt::format_term(src, at, &syntax, &plugins, place, stack)
        fmt::format_term(term, whole, &syntax, &plugins, at, stack)
        fmt::format_use_tree(
        fmt::format_use_tree(src, at, place, fmt::WIDTH, stack).map_err(|e| e.message.to_string())
        fmt::format_with(text, antt_terms::StackBudget::UNLIMITED, &plugins)
        fmt::Place {
        fmt::WIDTH,
        fmt::WIDTH,
        for (body, depth) in bodies.iter().flat_map(|b| (1..=10).map(move |d| (b, d))) {
        for (column, indent) in [(0, 0), (4, 4), (23, 2)] {
        for (column, indent) in places {
        for (column, indent) in places {
        for body in bodies {
        for comment in ["-- c", "{- c -}", "{- c\n d -}"] {
        for path in &files {
        for seed in 0..cases() {
        for width in (20..fmt::WIDTH).step_by(4) {
        for width in [12, 24, fmt::WIDTH] {
        format!(
        format!(
        format!("let v = do w\n{}in z", &pad[2..])
        guest.ask.set(Some((term, place)));
        guest.bodies.get()
        guest.bodies.get() > tried,
        guest.got.take().expect("the plug-in was handed the body")
        if !(before.chars().next_back()).is_none_or(may_touch("({⦃"))
        if let (["@"], Some(from)) = (&*words, at.src.find(PEEKED)) {
        if let Some(antt) = text.trim_start().strip_prefix('↑') {
        if n > 0 && !inside {
        if p.is_dir() {
        if std::env::var_os("ANTT_BLESS_FMT_GOLDENS").is_some() {
        if words.contains(&if place.indent == 0 { "bold" } else { "shy" }) {
        it.kind == antt_elab::token::TokKind::Rw(antt_elab::token::Rw::Eq)
        label.replace([' ', '/'], "-")
        lay_out("let v = do w\n    in z", 20),
        let (_, calls) = settles(
        let (_, calls) = settles(&label, &format!("a = {term}\n"), By::Text, stack);
        let (_, syntax, plugins) = breaks(By::Text);
        let (at, place) = (
        let (at, stack) = (
        let (at, stack) = (
        let (at, whole) = (fmt::Place { column, indent: 20 }, Span::new(0, term.len()));
        let (before, after) = (&out[..c.start as usize], &out[c.end as usize..]);
        let (breaks, _, plugins) = breaks(By::Text);
        let (gap, after) = piece.split_at(piece.len() - piece.trim_start_matches(marks).len());
        let (label, term) = (format!("{body} at {place}"), term.replace("%s", text));
        let (out, _) = settles(&format!("comment {k}"), src, By::Text, stack);
        let (out, _) = settles(&format!("seed {seed}"), &src, By::Text, unlimited);
        let (out, calls) = settles(src, src, By::Text, antt_terms::StackBudget::UNLIMITED);
        let (out, took) = settles(label, src, By::Text, antt_terms::StackBudget::UNLIMITED);
        let (text, before) = (format!("⟦\n{src}\n⟧"), "⟦\n".len());
        let (text, place) = (at.text(), cx.place());
        let (toks, cst) = antt_elab::parse_file_with(text, stack, &plugins)
        let (toks, cst) = parse_file(&file, antt_terms::StackBudget::UNLIMITED).ok()?;
        let (toks, cst) = parse_file(&src, stack)
        let (whole, stack) = (Span::new(0, text.len()), antt_terms::StackBudget::UNLIMITED);
        let _ = std::fs::write(
        let assoc = [Assoc::Non, Assoc::Left][name.len() % 2];
        let at = fmt::Place {
        let at = toks[k.min(toks.len() - 1)].span;
        let back = within(&other, fmt::WIDTH).unwrap();
        let before = breaks.calls.get();
        let chain = (1..m).fold("⟦let q⟧".to_string(), |inner, _| {
        let comments = |text: &str| comments_and_the_rest(text).0;
        let deep = 400;
        let e = fmt::format_with(&src, antt_terms::StackBudget::UNLIMITED, &plugins)
        let end = if words.contains(&"alone") { "\n" } else { "" };
        let ends_a_line = lines.len() > 1 || lines[0].starts_with("--");
        let expected = std::fs::read_to_string(&expected_path)
        let expected_path = path.with_extension("expected.antt");
        let file = format!("{host}{term}\n");
        let first = both(&term).unwrap_or_else(|| panic!("{term}"));
        let flat = words.join(" ");
        let head = nest(deepest + 1, "\n");
        let held = std::panic::catch_unwind(|| {
        let host = host_before(place);
        let indented = line.len() - line.trim_start().len();
        let inside = (comments.iter()).any(|c| (c.start as usize) < at && at < c.end as usize);
        let kind = w.lines().next().unwrap_or_default();
        let label = path.file_name().unwrap().to_string_lossy().to_string();
        let laid_out = cx.term(term, place).map_err(|e| e.message.to_string());
        let last = " ".repeat(fmt::MAX_INDENT) + "x = y";
        let lines: Vec<&str> = (text[c.start as usize..c.end as usize].lines())
        let m = 30;
        let many: String = (0..1000)
        let margin = match () {
        let marks = |c: char| c.is_whitespace() || c == '\u{1}';
        let may_touch = |set: &'static str| move |x: char| x.is_whitespace() || set.contains(x);
        let mut bodies = Vec::from_iter(uses.iter().map(|it| it.body.text(text)));
        let mut rng = common::Rng::new(seed);
        let mut tree = sexp::file_so(text, &toks, &cst, true);
        let nest = format!("a = {}⟦let q⟧{}\n", "h (".repeat(deep), ", y)".repeat(deep));
        let Ok(other) = within(src, width) else {
        let out = check_properties_among("mixed nest", &src, &[]);
        let out = fmt::format(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
        let out = fmt::format(&src, stack).unwrap();
        let out = fmt::format_with(text, stack, &plugins)
        let pad = " ".repeat(column);
        let pad = " ".repeat(head.len());
        let place = fmt::Place { column, indent };
        let plain = term.join(" ");
        let read = plugin::term_as_read(&src, Span::new(head.len(), src.len()), &[], guests);
        let several = match self.by {
        let sign = gap.trim_end().contains('\n').then(|| moved.pop()).flatten();
        let Some((term, place)) = self.ask.take() else {
        let src = &whole[rng.below(whole.len())];
        let src = broken(&mut rng, src);
        let src = common::Gen::crowded_with_comments(seed).program();
        let src = common::program(seed);
        let src = common::program(seed);
        let src = format!(
        let src = format!("a = b\n{}", common::Gen::with_uses(seed, uses).program());
        let src = format!("{BREAKS_HEADER}a = h (⟦let q⟧, ⟦{word}⟧)\n");
        let src = format!("{head}{pad}{{- c -}}\n{pad}x = y\n");
        let src = format!("{head}{term}");
        let src = format!("{src}{x}  -- c\n{x}z = w\n");
        let src = format!("{src}{}y\n", " ".repeat(src.len()));
        let src = nest(deepest, "x = -- c\n");
        let src = nest(deepest, "x = y\n");
        let src = nest(deepest, "x = y\n");
        let src = std::fs::read_to_string(&path).unwrap();
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stack = antt_terms::StackBudget::UNLIMITED;
        let term = Span::new(before + from, before + src.len());
        let term = term.replace(" ).", ").");
        let toks = antt_elab::token::lex(s).unwrap();
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let uses = plugin::uses_in_file(text).expect("it was parsed");
        let uses = term.matches('⟦').count();
        let words = if words.is_empty() {
        let words: Vec<&str> = text.split_whitespace().collect();
        let x = " ".repeat(src.len() - "x = y\n".len());
        match held {
        match kinds.iter_mut().find(|(k, ..)| *k == kind) {
        match road(&format!("{host}{src}"), place.column, place) {
        moved.extend(gap.chars().chain(sign).chain(after.chars()));
        n * (n + 1),
        n < 100 || (refused > n / 4 && refused < n),
        n => format!("{} = ", "x".repeat(n - 3)),
        n @ 1..4 => format!("{} ", "=".repeat(n - 1)),
        n,
        ok("f x\n    -- c")
        Ok((t, c)) => sexp::file_so(&out, &t, &c, true),
        Ok(again) => {
        Ok(again) => {
        Ok(again) if again == out => {}
        Ok(again) if again == out => {}
        Ok(at.text().to_string())
        Ok(match several {
        out == again,
        out,
        out,
        out,
        out.matches("⟦b\n").count(),
        panic!(
        panic!("another finding: {}", e.message)
        panic!("no matter: {}", e.message)
        passed_over < tried / 20,
        place,
        plugin::Plugins::new(vec![std::sync::Arc::clone(&breaks) as _]).expect("one root");
        plugin::syntax_of_the_header("from Sample.Arith use syntax ⟦◌⟧\n").expect("a header");
        read(src).is_some() && read(src) == read(&out),
        refused_at(
        refused_at(&src, "-- c", fmt::MAX_INDENT + 4, stack);
        refused_at(&src, "y", fmt::MAX_INDENT + 2, stack);
        refused_at(&src, "{- c -}", fmt::MAX_INDENT + 2, stack);
        reshaped += usize::from(calls > uses);
        rest.push_str(&text[at..c.start as usize]);
        rest.push_str(if ends_a_line { "\n\u{1}" } else { "\u{1}" });
        return Some("a first `--` comment has no space before it".into());
        return Some("a token or a comment is lost, added, or moved past another".into());
        return Some("the term begins or ends with white space".into());
        road(&format!("{}{term}", host_before(place)), column, place)
        root.display()
        self.bodies.set(self.bodies.get() + 1);
        self.calls.set(self.calls.get() + 1);
        Some((
        Some((Some(before), after)) if after.as_ref() != Some(&before) => {
        Some(sexp::file(&file, &toks, &cst))
        src,
        stack,
        toks.trivia
        told.join("\n\n")
        tree
        tree(&out)
        tree(&src) == tree(&out),
        tree(&src),
        tried > 100_000,
        tried > 100_000,
        tried > 100_000,
        tried > 10_000,
        tried > 10_000,
        true => &out[1..],
        twice(decls);
        within(src, fmt::WIDTH).unwrap_or_else(|e| panic!("{label}: {}\n{src}", e.render(src)));
        wrong.is_empty(),
        wrong.len(),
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
        } else if p.extension().is_some_and(|x| x == "antt")
        } else {
        })
        })
        });
        });
        },
        };
        };
        };
        };
        };
        };
    "mod _ where ".repeat(depth) + innermost
    &[
    (
    (
    (
    (
    (
    ("app", "h a ⟦%s⟧ b ⟦%s⟧ c"),
    ("assign", "{ x = 1; y += 2; x }"),
    ("bare", "{ x }"),
    ("bare", "⟦%s⟧"),
    ("bind", "λ r. (⟦%s⟧).entry >>= λ v. ⌜ r ≡ v ⌝"),
    ("blockblock", "{ { x } }"),
    ("call", "f({ let q = x; q }, y)"),
    ("callarr", "f([1, 2, { let q = x; q }])"),
    ("chain", "x + { let q = x; q } + y"),
    ("claim", "⌜ ⟦%s⟧ ≡ ⟦%s⟧ ⌝"),
    ("cm", "h (⟦%s⟧, -- c\n y)"),
    ("comment", "{ /* c */ let q = x; q }"),
    ("do", "λ r. do v ← (⟦%s⟧).entry; ⌜ r ≡ v ⌝"),
    ("dodo", "do v ← (do w ← (⟦%s⟧).entry; ⌜ w ⌝); ⌜ v ⌝"),
    ("dom", "do v ← (⟦%s⟧).entry; ⌜ v ⌝ -- c"),
    ("dopar", "h (do v ← (⟦%s⟧).entry; ⌜ v ⌝) b"),
    ("expr", "x + 1"),
    ("for", "{ for i in 0..x { g(i); } x }"),
    ("if", "if a then ⟦%s⟧ else (do v ← (⟦%s⟧).entry; ⌜ v ⌝)"),
    ("if", "if x > 1 { x } else { 2 }"),
    ("ifstmt", "{ if x > 1 { g(); } x }"),
    ("index", "a[{ let q = x; q }]"),
    ("innerl", "{\n // c\n x\n}"),
    ("lamt", "λ r. ∀ₛ (λ i. do v ← (⟦%s⟧).entry; ⌜ i ≡ v ⌝)"),
    ("lcomment", "{ // c\n let q = x; q }"),
    ("let", "let a = ⟦%s⟧ in h a"),
    ("let", "{ let q = x; q }"),
    ("letelse", "{ let (1 | 2) = x else { return 3 }; x }"),
    ("letm", "let a = ⟦%s⟧ in let b = ⟦%s⟧ in h a"),
    ("lets", "{ let q = x; let p = q; p + q }"),
    ("listdo", "h (do v ← (⟦%s⟧).entry; ⌜ v ⌝, y)"),
    ("loop", "loop { break x; }"),
    ("match", "match x { 0 => 1, _ => x }"),
    ("matchb", "match x { 0 => { let q = x; q } _ => x }"),
    ("mid", "{ let q = x; // c\n q }"),
    ("multi", "{ let a = 1;\n\n\n let b = 2; a }"),
    ("nested", "{ let q = { let p = x; p }; q }"),
    ("paren", "λ r. ((⟦%s⟧).entry >>= λ v. ⌜ r ≡ v ⌝)"),
    ("quote", "h (do v ← (f ⟦%s⟧ ⟦%s⟧).entry; ⌜ v ⌝; ⌜ v ⌝)"),
    ("raw", "{ let s = br#\"a\n b\"#; x }"),
    ("rec", "h (record { a = ⟦%s⟧; b = y })"),
    ("str", "{ let s = b\"a\n b\"; x }"),
    ("struct", "S { a: { let q = x; q }, b: 1 }"),
    ("tail", "x // c\n"),
    ("tuple", "h (⟦%s⟧, ⟦%s⟧, y)"),
    ("unsafe", "unsafe { g(); x }"),
    ("while", "{ while x > 1 { g(); } x }"),
    (breaks, syntax, plugins)
    (comments, moved)
    (decls.to_string(), calls)
    (guest, syntax, plugins)
    (std::env::var("ANTT_FMT_CASES").ok())
    )
    )
    ) -> Result<antt_elab::build::Node, plugin::Refusal> {
    ) -> Result<antt_elab::build::Node, plugin::Refusal> {
    ) -> Result<String, plugin::Refusal> {
    ) -> Result<String, plugin::Refusal> {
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
    .chain((1..=24).map(closer_at))
    .collect();
    .enumerate()
    .into_iter()
    .map(|(name, level): (&str, Option<u32>)| {
    .map_err(|e| e.message.to_string())
    // (a first `--` comment is kept off what the host wrote before the term)
    // (a line inside a comment is the writer's; a blank line that they left after a comment on a line of its own stays)
    // (and as data)
    // (at or right of the indentation, `w` stands right of every line that antt begins)
    // (by kind, with the first case of each)
    // (each body is as the plug-in lays it out: [`wrong_with`] parses the declaration with no syntax in force, where `⟦a⟧` is one name)
    // (if few texts change shape, this loop tests nothing)
    // (nothing in the text keeps the formatter from its work elsewhere)
    // (of a body the words are kept, and not the white space between them, nor the separators of the antt in it, which are written anew)
    // (too few: the damage does too little; all: the formatter was never asked)
    // `against_a_dot`: the one place where the lexer lets no comment stand, since a dot wants a space there
    // comments survive verbatim, and none is duplicated or merged
    // one layout, however the lines were broken
    // So it is with blocks: each run opens one more `do`, until the bodies begin right of column 20.
    // the parser and the formatter recurse as deep as the brackets they read, and these inputs are
    // what stands in a gap; a token that follows a line's end goes on at column 4
    // where the host's line is a declaration of a file: the file reads as it did
    // written for other purposes: run on the kernel's large stack, as `antt fmt` does
    /// by the body's text alone: if it is empty, holds `let`, is on several lines, or is long
    /// how many bodies it was handed
    /// how many bodies it was handed
    /// perversely, by where the body stands: if it begins left of column 20
    ]
    ]
    ]
    ] {
    ] {
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|stack| {
    ask: cells::Cell<Option<(Span, fmt::Place)>>,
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
    assert!(!files.is_empty(), "no corpus under {}", dir.display());
    assert!(!idle, "{label}: nothing was removed\n{out}");
    assert!(!misplaced, "{label}: a place moved\n{src}");
    assert!(!out.contains(" \n") && !out.contains('\t') && (out.is_empty() || out.ends_with('\n')));
    assert!(!out.contains("\n\n\n"), "{label}: two blank lines\n{out}");
    assert!(alike > 100 && apart >= 10, "{alike} alike, {apart} apart");
    assert!(laid_out("Fits").ends_with(".Fits.{b, c}"));
    assert!(laid_out("Opens").ends_with(".Opens.{\n  b, c,\n}"));
    assert!(otherwise.is_empty(), "{}", otherwise.join("\n"));
    assert!(reshaped > 100, "only {reshaped} files were laid out twice");
    assert!(said.contains(&says), "{said}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((calls, out.matches("do\n").count()), (n * 4, 2), "{out}");
    assert_eq!((columns, most), (indent, fmt::MAX_INDENT));
    assert_eq!(at(11, 0, "-- c\n    f x"), ok(" -- c\n    f x"));
    assert_eq!(at(11, 0, "f x\n-- c"), ok("f x\n    -- c"));
    assert_eq!(at(11, 0, "f\n-- c\n\n-- d"), ok("f\n    -- c\n\n    -- d"));
    assert_eq!(at(11, 0, "{- c -}\n    f x"), ok("{- c -} f x"));
    assert_eq!(at(11, 0, "{- c -}f x"), ok("{- c -} f x"));
    assert_eq!(at(11, 2, "f x\n\n{- c -}"), ok("f x\n      {- c -}"));
    assert_eq!(at(2, 2, "-- c\n      f x"), ok("-- c\n    f x"));
    assert_eq!(e.kind, SyntaxErrorKind::ResourceLimit);
    assert_eq!(e.span.text(src), at);
    assert_eq!(guest.bodies.get(), 0);
    assert_eq!(laid_out.expect("it parses"), file(""));
    assert_eq!(lay_out(&out), out, "not settled in one pass: {decls}");
    assert_eq!(lay_out(&out, 0), out, "it is read back, and is settled");
    assert_eq!(out, "f = g (b' «'») (b' «'».x) 'a ◌'\n");
    assert_eq!(out, format!("let v = do\n{pad}w\n{pad}in z"));
    assert_eq!(settles("astray", &src, By::Column, stack), (wanted, 3));
    assert_eq!(term(fmt::MAX_INDENT).as_deref(), Ok("f x"));
    assert_eq!(twice("a = do ⟦⟧\n"), "a = do\n  ⟦e\n   f⟧\n");
    assert_eq!(wrong, [0; 0], "these seeds panicked, as printed above");
    bodies: cells::Cell<usize>,
    by: By,
    by: By,
    calls: cells::Cell<usize>,
    check_properties("a quote", src);
    check_properties("escapes", src);
    check_properties("instance brackets", src);
    check_properties("numerals", src);
    check_properties("tight projections", src);
    check_properties_among(label, src, &[]);
    Column,
    const PIECES: &[&str] = &[
    entries.sort();
    eprintln!("FMT-PROPERTIES: {} surface fixture(s)", files.len());
    files
    files.sort();
    fmt::format_term_among(
    fn build<'t>(
    fn build<'t>(
    fn describe(&self) -> String {
    fn describe(&self) -> String {
    fn format(
    fn format(
    fn module(&self, name: &str) -> Result<plugin::PluginModule, String> {
    fn module(&self, name: &str) -> Result<plugin::PluginModule, String> {
    fn root(&self) -> &str {
    fn root(&self) -> &str {
    for ((place, term), (body, text)) in
    for (k, src) in [
    for (n, line) in out.split('\n').enumerate() {
    for (name, text) in texts {
    for (opener, lines) in texts {
    for (src, wanted) in [
    for (word, calls) in [("shy", 4), ("bold", 2)] {
    for c in &comments {
    for c in antt_elab::plugin::comments(text, whole) {
    for column in [0, 1, 2, 4, 5, 9, 40] {
    for decls in [
    for kept in ["(g x).A", "(g x).a.0 (", ").1 (y).k"] {
    for p in entries {
    for path in corpus() {
    for piece in pieces {
    for seed in 0..cases() {
    for seed in 0..cases() {
    for seed in 0..cases() {
    for seed in 0..cases() {
    for seed in 0..cases() {
    for seed in 0..n {
    for term in terms {
    for term in written {
    for w in &wrong {
    for width in [30, 1_000_000] {
    format!(
    format!("{}{words}", " ".repeat(place.indent))
    got: cells::RefCell<Option<Result<String, String>>>,
    if begins.starts_with(char::is_whitespace) || out.ends_with(char::is_whitespace) {
    if comments_and_the_rest(src) != comments_and_the_rest(out) {
    if out != again {
    if place.column > place.indent && out.starts_with("--") {
    laid_out_as_wanted(&cases);
    laid_out_as_wanted(&cases);
    let ((from, to), (next, end), piece) = (span(nth), span(nth + 1), rng.pick(PIECES));
    let (_, _, plugins) = breaks(By::Text);
    let (_, _, plugins) = guest();
    let (_, syntax, plugins) = breaks(By::Text);
    let (again, _) = lay_out(&out);
    let (before, it, after) = (&src[..from], &src[from..to], &src[to..]);
    let (breaks, _, plugins) = breaks(by);
    let (guest, syntax, plugins) = guest();
    let (guest, syntax, plugins) = guest();
    let (head, at) = (
    let (mut alike, mut apart) = (0, 0);
    let (mut at, mut after_a_comment) = (0, false);
    let (mut comments, mut rest, mut at) = (Vec::new(), String::new(), 0);
    let (mut pieces, mut moved) = (rest.split_inclusive(SIGNS), String::new());
    let (mut refused, mut wrong) = (0, Vec::new());
    let (mut tried, mut passed_over, mut wrong) = (0, 0, Vec::new());
    let (out, calls) = lay_out(&src);
    let (out, calls) = settles(
    let (out, calls) = settles("by the column", &format!("a = {term}\n"), By::Column, stack);
    let (stack, plugins) = (antt_terms::StackBudget::UNLIMITED, Default::default());
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED)
    let after = match parse_file(&out, antt_terms::StackBudget::UNLIMITED) {
    let again = within(&out, fmt::WIDTH).unwrap();
    let at = |column, indent, term: &str| {
    let before = sx(label, src);
    let begins = match place.column > place.indent && out.starts_with(" --") {
    let blocks = [
    let bodies: Vec<String> = (["let q", "let under", "let alone"]
    let body = format!("b {}", "w".repeat(16));
    let both = |term: &str| {
    let breaks = std::sync::Arc::new(Breaks { by, calls });
    let brought = [
    let calls = cells::Cell::default();
    let canary = within(
    let cases = [
    let cases = [
    let closer_at = |column: usize| format!("let flush {}", "w".repeat(column));
    let comments = antt_elab::plugin::comments(out, whole);
    let comments = |s: &str| -> Vec<String> {
    let declarations: [&[&str]; 10] = [
    let declared = |it: &&plugin::TokenRead| {
    let decls = out.strip_prefix(BREAKS_HEADER).expect("the header stays");
    let deepest = fmt::MAX_INDENT / 2;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fmt");
    let dir = std::env::temp_dir();
    let e = fmt::format(src, stack).expect_err("indented too far");
    let file = |blanks: &str| {
    let Finding::FormattingWouldIndentTooFar { columns, most } = **found else {
    let guest = std::sync::Arc::new(Guest::default());
    let guests = antt_elab::token::Guests::new(&plugins, antt_terms::StackBudget::UNLIMITED);
    let guests = antt_elab::token::Guests::new(&plugins, stack);
    let host = host_before(place);
    let idle = canary.is_ok_and(|it| !it.contains("canary : (zx zy : Zt) → B"));
    let laid_out = fmt::format_with(&file("  "), antt_terms::StackBudget::UNLIMITED, &plugins);
    let laid_out = |last: &str| {
    let lay_out = |term: &str, column: usize| {
    let lay_out = |text: &str| {
    let lay_out = |text: &str| {
    let level = |inner: String, k: usize| match k % 3 {
    let lines: &[&[&str]] = &[
    let long = "n".repeat(fmt::WIDTH - 20);
    let misplaced = (read(src).iter().flatten().filter(declared)).any(|it| it.at.text(src) != "=");
    let mut case = |src: String, place: fmt::Place, against_a_dot: bool| {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
    let mut files = Vec::new();
    let mut files: Vec<_> = std::fs::read_dir(&dir)
    let mut gaps: Vec<String> = vec![
    let mut kinds: Vec<(&str, usize, &str)> = Vec::new();
    let mut reshaped = 0;
    let mut whole: Vec<String> = (0..100).map(common::program).collect();
    let n = 4;
    let n: u64 = std::env::var("ANTT_BROKEN_CASES")
    let nth = rng.below(toks.len());
    let ok = |text: &str| Ok(text.to_string());
    let otherwise = cases.iter().filter_map(|&(label, src, wanted, calls)| {
    let otherwise: Vec<String> = otherwise.collect();
    let out =
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let out = fmt::format(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let out = lay_out("let v = do w\n    in z", 0);
    let out = lay_out(&format!("{BREAKS_HEADER}{decls}"));
    let pad = " ".repeat(22);
    let places = [(0, 0), (11, 0), (8, 8), (30, 2), (60, 56), (85, 8)];
    let places = [(0, 0), (2, 0), (4, 0), (11, 0), (4, 4), (11, 4), (30, 2)];
    let plugins =
    let plugins = Default::default();
    let plugins = plugin::Plugins::new(vec![std::sync::Arc::clone(&guest) as _]).expect("one root");
    let read = |term: &str| {
    let read = |text: &str| plugin::file_as_read(text, guests).ok();
    let road = |src: &str, from: usize, place: fmt::Place| {
    let road = |src: &str, from: usize, place: fmt::Place| {
    let road = |src: &str, from: usize, place: fmt::Place| {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    let said = term(fmt::MAX_INDENT + 1).expect_err("indented too far");
    let says = format!("by {} columns", fmt::MAX_INDENT + 1);
    let Some(Matter::ResourceLimit(found)) = e.message.matter() else {
    let span = |k: usize| {
    let src = "f   : (g   x).A\nf = h (g x).a.0   (a ,\n  b\n    ).1   (y).k\n";
    let src = "f   : Id ℕ 0x9E37_79B1   0b1_0000\nf = g p.0xA   1_000 0o17   007 0x10ffFF  b' '\n";
    let src = "f   : «in» →   «x»\nf «λ»   = M.«in».g   «λ».«let»   {«=» =   «y»}\n";
    let src = "f : ⦃ o   p : A ⦄   → B\nf ⦃ o ⦄⦃ p = -q ⦄ = λ ⦃ x ⦄ ⦃ y = z! ⦄. g⦃ -o = e ⦄\n";
    let src = "f = g (b'  ') (b'\n  '.x) 'a ◌'\n";
    let src = format!("a = let {long} = e in ⟦b w⟧ → do w\nb = c\n");
    let src = format!("x = {}\n", (0..200).fold("z".to_string(), level));
    let src = format!("{BREAKS_HEADER}{decls}");
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let statements: [&[&str]; 38] = [
    let syntax =
    let syntax = plugin::syntax_of_the_header(BREAKS_HEADER).expect("a header");
    let term = (0..n).fold("z".to_string(), |inner, _| format!("k (⟦{body}⟧, {inner})"));
    let term = (0..n).fold("z".to_string(), |inner, _| format!("⟦{body}⟧ → do {inner}"));
    let term = |indent| {
    let texts = (statements.iter().map(|lines| ("do", *lines)))
    let toks = antt_elab::token::lex(src).expect("the text is whole").toks;
    let told: Vec<String> = (kinds.iter())
    let tree = |text: &str| {
    let tried = with_a_comment_in_each_gap(&road, lines);
    let tried = with_a_comment_in_each_gap(&road, terms());
    let tried = with_a_comment_in_each_gap(&road, terms());
    let tried = with_a_comment_in_each_gap(&road, with_uses);
    let tried = with_a_comment_in_each_gap(&term_from, terms());
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let uses = &[
    let wanted = format!("a =\n    let {long} = e in\n    ⟦b\n     w⟧ → do\n      w\nb = c\n");
    let whole = antt_elab::span::Span::new(0, out.len());
    let whole = antt_elab::span::Span::new(0, text.len());
    let with_uses: &[&[&str]] = &[
    let within = |src: &str, width: usize| {
    let words = match place.column - place.indent {
    let written = (terms().iter().map(|term| term.join(" "))).chain(blocks.map(String::from));
    let written_out = gaps.len();
    match (host.ends_with(" = ") && place.indent == 0).then(|| (read(src), read(out))) {
    match rng.below(7) {
    match road(&format!("{host}{out}"), place.column, place) {
    match road(out, 0, place) {
    moved.push_str(pieces.next().unwrap_or_default());
    moved.retain(|c| !c.is_whitespace() && !",;|".contains(c));
    out
    out[BREAKS_HEADER.len()..].to_string()
    plugin::Plugins,
    plugin::Plugins,
    rest.push_str(&text[at..]);
    sexp::file_so(src, &toks, &cst, true)
    std::sync::Arc<Breaks>,
    std::sync::Arc<Guest>,
    surface_files(&root, &mut files);
    Text,
    the_ends_are_as_written_down(&road);
    the_ends_are_as_written_down(&road);
    the_ends_are_as_written_down(&term_from);
    tried
    use antt_elab::matter::{Matter, resource_limit::Finding};
    Vec<antt_elab::token::SyntaxImport>,
    Vec<antt_elab::token::SyntaxImport>,
    whole.extend((corpus().iter()).map(|path| std::fs::read_to_string(path).expect("readable")));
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
#[derive(Clone, Copy)]
#[derive(Default)]
#[expect(dead_code, reason = "this program uses some of it")]
#[path = "../src/tests/cells.rs"]
#[path = "common/sexp.rs"]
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
) -> (
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! as written and not in canonical form): (1) parse-stability — the output parses to the same CST
//! generated programs, the corpus in `tests/fmt/` and the surface fixtures (`fixtures/surface`, kept
//! itself: `X.antt` must format to `X.expected.antt`, which must be a fixed point.
//! modulo trivia, spans, needless tokens and the form of `use` lines; (2) idempotence. The `tests/fmt/` files also pin the canonical form
//! The formatter's two guarantees (spec §7.5, docs/elaborator/s7-report-and-formatter.md), as property tests over
/// (spec §7.5). What holds no such body takes one line. With each case: how many bodies the plug-in is handed.
/// 2 to 20, with the closer at each column from 0 to 24. The number of lines of these bodies does not turn on the place, so three runs settle each text.
/// [`Breaks`], what [`BREAKS_HEADER`] brings into force, and the plug-in as a host registers it.
/// [`fmt::format_term`] of the stretch of `src` from `from` on, as a term that stands at `place`.
/// [`PEEKED`], if present. `under` puts further lines under the body's first character, `flush` at column 0; `alone` adds a newline, so the closer stands at column 0.
/// [`settles`] without its counts and its look at the parse, for a plug-in that fills a body.
/// `depth` blocks on one line, each inside the one before, and `innermost` in the last.
/// `road` gives the layouts that `docs/elaborator/s7-report-and-formatter.md` (5) writes down for the comments at a term's two ends.
/// `shy` is refused where `place.indent` is not 0, `bold` where it is. An empty body is filled with two words. For the body `@` it first has antt lay out
/// `src` with one thing done to it: cut short, or a token dropped, doubled, swapped with the next, or replaced or joined by a piece of syntax.
/// A block's members stand 2 columns past its own line, so `MAX_INDENT / 2` blocks are laid out and
/// A body that takes one line where lines have no width, and several where it comes to stand: the `do` that was left open on its last line is opened.
/// A comment moves a break only where its line is nearly full, so each text is laid out within many widths.
/// A plug-in for the tests of the shapes around a body that takes several lines. A body's words are split at white space. It lays them out one space apart, or each
/// A plug-in for the two tests below, which owns the root `Sample`. It lays out a body by trimming it. Or, told of a stretch of the text and of a
/// A plug-in may have antt lay out any stretch of the text, so a body may be found to take several lines before the file's own layout comes to it, and after
/// A separated group or a `do` around a body that its plug-in lays out over several lines gets its multi-line shape
/// A term and its layouts at three widths are read alike ([`plugin::term_as_read`]). With one line moved they are read alike exactly if they still parse to one tree.
/// A term keeps its comments, and its layout is a fixed point, also where a host calls [`fmt::format_term`] with imported syntax in force and its
/// A term keeps its comments, and its layout is a fixed point, also where a plug-in has antt lay out a term of a body ([`fmt::FmtScope::term`]):
/// A term may begin left of the indentation that its caller states: in a second body on the last line of a first ([`fmt::Place::indent`]). Its first line is then like
/// A term that is formatted by itself goes on with a line of its host's, which counts like another.
/// A term that is formatted by itself keeps its comments, wherever the lexer lets one stand, and its layout is a fixed point.
/// A text that has been damaged is refused at a place in it, in words; or it is read, and then the formatter's guarantees hold. Nothing panics. (About three seconds.)
/// An empty body begins at the very place where its closer does. It counts as standing in a `do` that this closer ends.
/// An escape is kept as it is written, needed or not: whether `«then»` may be written bare depends on
/// and the separators, which the formatter writes anew (a group over several lines ends in one).
/// antt's lexer has to pass over unread: quotes, braces and comment signs, which outside a body would mean something to it.
/// Appends every `.antt` file under `dir`, at any depth, except `.core.antt` ones, in sorted order.
/// as it is.
/// Bodies that Rattle writes at [`RATTLES_PLACES`], in its own language. To [`Breaks`] they differ only in their length and in where they are broken. They are kept whole for what
/// column or right of it. `%s` is a body. What counts is how the columns compare, so each text stands in a nest of 1 to 10 blocks, whose items begin at columns
/// Comments around a body that takes several lines, in a `do` or a group that is written on one line.
/// Each of `terms`, laid out by `road` at each of seven places: as it is, with each of the gaps below before, behind and between its tokens, and
/// Each of Rattle's bodies at each of Rattle's places is settled in one pass: as a declaration's value in a file, and as a term that a host has laid
/// Gives the first layout, less the header, and how many bodies the plug-in was handed for it.
/// Here a body does so left of column 20. Its last word is long, so what follows it on its last line stands right of that, and keeps to one line in that
/// How [`Breaks`] decides whether a body takes several lines.
/// However tuples, records and applications alternate, a deep nest keeps within the width.
/// kept for the whole text, or the cost would double with each level.
/// Lays out twice the file that holds `decls` under [`BREAKS_HEADER`]. The first layout keeps the parse. The second changes nothing.
/// many bodies the file has. So too for bodies in the antt of bodies, with a group to open at each level: what was learned of a body is
/// On a failure, leave the texts behind for inspection.
/// on a line of its own, one column past `place.indent`; at one place, its own layout comes back as it is. A body beginning with `↑` holds antt, which antt lays out.
/// one more is refused, at the first token of the line that would stand too far in.
/// One of the formatter's calls that lay out a piece of text by itself: what it makes of the stretch of `src` from `from` on, which is to
/// out by itself ([`fmt::format_term`]: "laid out again at the same place, the text does not change").
/// over [`terms`].
/// place (`ask`), it has antt lay out the term that stands there ([`fmt::FmtScope::term`]), keeps what comes of that (`got`), and leaves the body
/// Places where a body stands in the terms of Rattle, a host that links antt with a plug-in of its own: `%s` is a body.
/// plug-in at hand: over [`terms`], and over terms that begin or end with a use of that syntax.
/// run. The next run opens the group around the body, and the group inside begins a line of its own, left of column 20. So `n` bodies take `n + 1` runs, the one
/// some of the shapes around it were chosen: here a `do`'s, and an outer group's. All are chosen anew. The plug-in is handed 6 bodies, and without the peek 4.
/// stand at `place`.
/// Terms of each form, token by token.
/// That `src` is refused at the token or comment `at`, whose line would be indented by `indent` columns.
/// That each text [`settles`] in the layout that is wanted, with so many bodies handed to the plug-in.
/// that last line: a `do` that is left open on it gets its own lines, or the `in` would stand right of `w` and be read into the block.
/// The blanks at the end of a line go, in a comment too, but not in a body of imported syntax: they may be part of a quoted text of the plug-in's language.
/// The bound on the runs, met: under a plug-in whose lines turn on the column, each run may bring one more body to a place where it takes several lines.
/// The comments of `text`, in order, and all else of it with a mark where each comment stood, the white space taken out,
/// The first refusal that is met ends the layout: one that only the second run meets, and one that a second run would not have met.
/// The generator's names as parts of operators of every shape. They stand in any order, as in a text that does not check.
/// The header of the files that [`Breaks`] lays out.
/// The last line of a body begins where its plug-in chose, so no `do` may be left open on it (spec §7.5). What follows such a body begins a line of antt's own.
/// The marks behind a sign of [`SIGNS`] are put before it if one of their comments ends its line or begins it, as the formatter may put them.
/// the operators in scope, which the formatter does not know.
/// The plug-in, what a header that imports its `⟦◌⟧` brings into force, and the plug-in as a host registers it.
/// The properties of a text whose header brings these operators. It gives the layout.
/// The signs of [`terms`] that lead the line of their second operand.
/// The term that [`Breaks`] has antt lay out for the body `@`.
/// The tree of a `use` line that a host's own text holds keeps its comments, and its layout is a fixed point ([`fmt::format_use_tree`]).
/// The words of a host's line before a term that stands at `place`: where there is room, those of a declaration.
/// What is wrong with the layout `out` that `road` made of the term `src` at `place`, if anything.
/// What settling costs, in bodies handed to the plug-in, whose lines go by the text: each body twice, however many groups stand around it and however
/// What stands behind a closer on its line is read back as it was written ([`settles`]), wherever that line begins: left of the block around the use, at its
/// with a gap at both ends at once. It panics if a layout is wrong ([`wrong_with`]), and answers how many were made.
/// With each case: how many bodies the plug-in is handed.
/// with no width among them. The result is settled all the same ([`settles`]).
/// With one space between them the names `b'` and `'` would be the byte 32.
];
];
const BREAKS_HEADER: &str = "from Sample.M use syntax ⟦◌⟧\n\n";
const PEEKED: &str = "(⟦let q⟧, y)";
const RATTLES_BODIES: [(&str, &str); 31] = [
const RATTLES_PLACES: [(&str, &str); 21] = [
const SIGNS: [char; 3] = ['→', '×', '⊞'];
enum By {
fn a_body_keeps_the_blanks_at_the_end_of_its_lines() {
fn a_deep_nest_of_mixed_groups_keeps_within_the_width() {
fn a_do_behind_a_body_of_several_lines_stands_on_a_line_that_antt_began() {
fn a_do_on_the_first_line_of_a_term_that_begins_left_of_its_indentation_takes_several_lines() {
fn a_do_that_is_left_open_on_the_last_line_of_a_body_is_opened() {
fn a_line_is_indented_by_max_indent_columns_and_no_more() {
fn a_numeral_is_kept_as_it_is_written() {
fn a_projection_behind_a_bracket_stays_tight() {
fn a_term_of_a_plugins_body_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
fn a_term_on_a_line_indented_too_far_is_refused() {
fn a_term_under_imported_syntax_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
fn a_term_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
fn a_use_tree_with_a_comment_anywhere_is_laid_out_to_a_fixed_point() {
fn an_empty_body_that_is_laid_out_over_several_lines_counts_too() {
fn an_escape_is_kept_as_written() {
fn breaks(
fn broken(rng: &mut common::Rng, src: &str) -> String {
fn broken_text_is_refused_at_a_place_or_read() {
fn cases() -> u64 {
fn check_properties(label: &str, src: &str) {
fn check_properties_among(label: &str, src: &str, brought: &[Operator]) -> String {
fn comments_and_the_rest(text: &str) -> (Vec<String>, String) {
fn comments_beside_a_body_of_several_lines_are_settled_in_one_pass() {
fn corpus() -> Vec<PathBuf> {
fn corpus_properties_and_goldens() {
fn dump(label: &str, texts: &[(&str, &str)]) -> String {
fn generated_nests() {
fn generated_programs() {
fn generated_programs_among_operators() {
fn generated_programs_crowded_with_comments() {
fn generated_programs_with_bodies_of_several_lines() {
fn generated_terms_crowded_with_comments() {
fn guest() -> (
fn host_before(place: fmt::Place) -> String {
fn instance_brackets_are_tight_inside() {
fn laid_out_as_wanted(cases: &[(&str, &str, &str, usize)]) {
fn nest(depth: usize, innermost: &str) -> String {
fn rattles_bodies_at_rattles_places_are_settled_in_one_pass() {
fn refused_at(src: &str, at: &str, indent: usize, stack: antt_terms::StackBudget) {
fn settles(label: &str, decls: &str, by: By, stack: antt_terms::StackBudget) -> (String, usize) {
fn settling_costs_a_second_run() {
fn surface_files(dir: &Path, out: &mut Vec<PathBuf>) {
fn surface_fixtures_keep_their_parse_and_reach_a_fixed_point() {
fn sx(label: &str, src: &str) -> String {
fn term_from(src: &str, from: usize, place: fmt::Place) -> Result<String, String> {
fn terms() -> &'static [&'static [&'static str]] {
fn terms_are_read_alike_exactly_if_they_have_one_tree() {
fn the_comments_at_a_terms_ends_are_laid_out_as_written_down() {
fn the_ends_are_as_written_down(road: Road<'_>) {
fn the_first_refusal_that_is_met_ends_the_layout() {
fn the_name_that_is_one_quote_is_written_in_marks() {
fn the_shapes_are_settled_in_one_run_more_than_there_are_bodies_and_dos_at_the_worst() {
fn the_word_package_counts_in_the_width_of_a_use_tree() {
fn twice(decls: &str) -> String {
fn what_holds_a_body_of_several_lines_takes_several_lines() {
fn what_is_learned_of_a_body_in_the_middle_of_a_run_reaches_every_shape_around_it() {
fn what_stands_behind_a_closer_on_its_line_keeps_its_parse() {
fn with_a_comment_in_each_gap(road: Road<'_>, terms: &[&[&str]]) -> usize {
fn wrong_with(road: Road<'_>, src: &str, out: &str, place: fmt::Place) -> Option<String> {
impl plugin::Plugin for Breaks {
impl plugin::Plugin for Guest {
mod cells;
mod common;
mod sexp;
struct Breaks {
struct Guest {
type Road<'r> = &'r dyn Fn(&str, usize, fmt::Place) -> Result<String, String>;
use antt_elab::error::SyntaxErrorKind;
use antt_elab::session::operators::Operator;
use antt_elab::span::Span;
use antt_elab::{fmt, parse_file, plugin};
use antt_text::show::{Assoc, Fixity};
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
