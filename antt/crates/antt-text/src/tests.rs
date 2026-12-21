












































































































































































































                                .load_on(src, pool, Schedule::Fifo)
                                .map(|_| s.print_all(StackBudget::UNLIMITED).unwrap())
                                .map_err(|e| e.message);
                            assert_eq!(got, expected[k], "thread {t}, round {round}");
                            let got = s
                            let k = (t + round) % 3;
                            let mut s = session(antt_terms::StackBudget::UNLIMITED);
                            let src = [CHURCH, NAT, "x : Type 0\nx = x x\n"][k];
                         data X {a} : Type a where\n  c : X\n\ng {a} : Type (a + 1)\ng = Type a\n\n";
                        "\nrecord {} ",
                        (unquoted(n), k.parse::<usize>().expect("a number"))
                        *at += 1;
                        *at += 2;
                        .collect();
                        .collect::<Vec<_>>(),
                        .iter()
                        .map(|c| (c.start, c.end))
                        .map(|s| link(row[s], row[s + stride]))
                        assert_eq!(toks[*at], ")");
                        crate::names::text_name(&g.record(r).unwrap().name)
                        env.push(label);
                        for round in 0..12 {
                        go(toks, at, env, out);
                        go(toks, at, env, out);
                        let label = toks[*at + 1].trim_matches('"').to_string();
                        with the flag";
                        }
                      t : (f : ℕ → ℕ → ℕ → ℕ) → (ℕ : ℕ) → (zero one x x : ℕ@1) → ℕ@1\n\
                      t = λ f ℕ zero one x x. f zero@1 one@1 x@1\n";
                    !["{-", "-}", "--"].iter().any(|c| bare.contains(c)),
                    "overlap in {src:?}: {:?} then {:?}",
                    "takes more than the step limit",
                    "takes more than the step limit",
                    "y".into(),
                    "{e}"
                    "{e}"
                    "{line}"
                    "{src:?}"
                    "{src:?}"
                    "{t:?} below {wanted}"
                    "{text}: {toks:?}"
                    && (other.globals().trust_report()).is_clean_under::<judged::Decides>()
                    (e.kind, e.pos),
                    (FrontErrorKind::Parse, Some((1, 1))),
                    )
                    *at += 1;
                    *at += 1;
                    *at += 1;
                    *at += 1;
                    *at += 1;
                    .collect();
                    .enumerate()
                    .expect("spawn")
                    .expect_err("refused");
                    .filter(|&at| at == 0 || src.as_bytes()[at - 1] == b'\n')
                    .filter(|(_, n)| **n == name)
                    .iter()
                    .load_items(&bytes, "", &Pool::new(0), Schedule::Fifo)
                    .nth(skip)
                    .rev()
                    .spawn_scoped(scope, move || {
                    .stack_size(antt_terms::STACK_BYTES)
                    .unwrap_or_else(|e| panic!("{what} read back but does not load: {e}"));
                    .unwrap_or_else(|| panic!("{name} (skip {skip}) is not in scope: {env:?}"));
                    [(0, end)],
                    _ => (unquoted(&t), 0),
                    _ => var(under),
                    below(&memo.of(ts, t, wanted).0),
                    below(&walk),
                    Box::new(Raw::CofAnd(Box::new(t), Box::new(Raw::CofTop(sp)), sp)),
                    Box::new(Raw::CofBot(sp)),
                    Box::new(Raw::Var("N".into(), 0, sp)),
                    Box::new(t),
                    break;
                    comments
                    comments.extend(lexed.comments.iter().map(|c| (c.start, c.end)));
                    declared: &declared,
                    doms: vec![],
                    doms: vec![],
                    e.kind,
                    e.kind,
                    env.push(toks[*at].trim_matches('"').to_string());
                    env.push(x);
                    error = Some((e.pos, e.message));
                    forged(26, true),
                    forged(70, true),
                    format!(
                    format!("\n{} ", crate::names::text_name(&g.def(d).unwrap().name))
                    free.iter().copied().filter(|&i| i < wanted).collect()
                    FrontErrorKind::Kernel(ErrorKind::ResourceLimit),
                    FrontErrorKind::Kernel(ErrorKind::ResourceLimit),
                    globals: &globals,
                    go(toks, at, env, out);
                    go(toks, at, env, out);
                    go(toks, at, env, out);
                    indices: vec![],
                    indices: vec![],
                    let x = toks[*at].trim_matches('"').to_string();
                    limits.with_max_steps(100_000),
                    limits.with_max_steps(100_000),
                    matches!(&toks[..], [(Tok::Ident(n), _)] if *n == name),
                    name: (*f).into(),
                    name: (*f).into(),
                    OpenOverFortyVariables | OpenOverFortyAndUsesItsOwnBinder => forty(under),
                    row = (0..row.len() - stride)
                    Some((n, k)) if !t.ends_with('"') => {
                    sort: 0,
                    sort: 0,
                    sp,
                    sp,
                    tokens.extend(lexed.tokens);
                    w[0],
                    w[0].span.end <= w[1].span.start,
                    w[1]
                    while toks[*at] != ")" {
                    while toks[*at] == "(" {
                    }
                    }
                    }
                    })
                  \"*'\" : Type 1\n\"*'\" = Type 0\n\nP : ([⊤] → Type 0) → Type 0\nP = λ u. u *\n\n";
                  data IsN : N → Type 0 where\n  isn : IsN zero\n\n\
                  x : N\nx = zero\n\n";
                "",
                ")".repeat(depth)
                "2 declaration(s) are reported as axioms or as having holes, and 1 definition(s) have no body",
                "`h` is a definition with no body, and is not reported as an axiom or as having holes",
                "`h` is a definition with no body, and nothing reports it as an axiom or as having holes"
                "byte {at}, bit {bit}"
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nn : ℕ\nn = {}zero{}\n",
                "is not reported as an axiom or as having holes",
                "lam" => {
                "no answer in five minutes: is the reader walking the face once per constructor?"
                "pair {pairs} of {n}"
                "pair {pairs} of {n}"
                "Pi" => {
                "Sg" => {
                "step{k} : Path ℕ ({lhs}) ({rhs})\nstep{k} = ⟨i⟩ {rhs}\n"
                "suc (".repeat(depth),
                "Type" => *at += 2,
                "U+FFFF is not a character in Unicode {version}, the version antt reads text by"
                "{name}"
                "{name}"
                "{src:?}"
                "{src:?}: {}",
                "{}: nothing was read — nothing ran",
                "{}: reprint does not load: {e}\n---\n{text1}",
                &["f", "No.Such.thing"],
                &[&[0, 1]], // EXT_DEF "No.Such.thing"
                &bytes,
                &def(&[ty1, &[tag::DEF, 0, 0]], 0, 1),
                (
                (
                (&x.name, hashes_of(&g, x), &x.mentions),
                (&y.name, hashes_of(got, y), &y.mentions)
                (crate::print::occurs(ts, rest, 0), false),
                (e.message, e.span),
                (forbidden(c).unwrap(), Some((at, at + c.len_utf8()))),
                (forged(300_000, false), limits, "nested deeper"),
                (kind, name.len() as u32),
                (tok.kind, tok.span.end - tok.span.start),
                (used[0], used[1]),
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
                + 1;
                .collect(),
                .collect(),
                .find(&header)
                .find(|&&(a, b, _)| a <= code && code <= b)
                .find(|t| t.span.contains(off))
                .find(|t| t.span.contains(off))
                .flat_map(|b| after.iter().map(move |a| (b, a)))
                .fold(var(from + 39), |f, j| ts.add(Tm::App(f, var(from + j))))
                .into_iter()
                .into_iter()
                .iter()
                .iter()
                .map(|&(_, _, class)| class);
                .map(|f| FieldSig::Rec {
                .map(|f| FieldSig::Rec {
                .map(|t| t.kind)
                .map(|t| t.kind)
                .map_or(0, |l| l.chars().count())
                .next()
                .rev()
                .rsplit('\n')
                .starts_with("a dot must be followed by white space"),
                .starts_with("an annotated λ binder names at least one"),
                .taking_bodyless(Bodyless::Exactly(reported));
                .unwrap_or_else(|| panic!("{header:?} in {listing}"));
                0 => RawLevel::Plus(Box::new(l), 1),
                0x10FFFF,
                0x1BCA3, 0x1D173, 0x1D17A, 0xE0001, 0xE0020, 0xE007F,
                0x2064, 0x2066, 0x206F, 0xFEFF, 0xFFF9, 0xFFFB, 0x110BD, 0x13430, 0x1343F, 0x1BCA0,
                0x34F, 0x115F, 0x1160, 0x17B4, 0x17B5, 0x180B, 0x180D, 0x180F, 0x3164, 0xFE00,
                0x378, 0x2065, 0xFDD0, 0xFDEF, 0xFFF0, 0xFFF8, 0xFFFE, 0xFFFF, 0x1FFFE, 0x323B0,
                0x5BE, 0x5D0, 0x5EA, 0x608, 0x627, 0x660, 0x669, 0x6FF, 0x710, 0x7C0, 0xFB1D,
                0xAD, 0x600, 0x605, 0x61C, 0x6DD, 0x180E, 0x200B, 0x200F, 0x202A, 0x202E, 0x2060,
                0xDFFFF, 0xE0000, 0xE0002, 0xE001F, 0xE0080, 0xE00FF, 0xE01F0, 0xE0FFF, 0x10FFFE,
                0xFDFC, 0xFE70, 0x10800, 0x1E900, 0x1EE00,
                0xFE0F, 0xFFA0, 0xE0100, 0xE01EF,
                1 => RawLevel::Max(Box::new(l), Box::new(RawLevel::Num(1))),
                _ => None,
                _ => RawLevel::Max(Box::new(RawLevel::Num(2)), Box::new(l)),
                _ => {
                a_under(0),
                anon,
                antt_terms::trust::TrustedAdmission::granted_by_the_user(),
                arena,
                assert!(
                assert!(
                assert!(
                assert!(e.message.contains(says), "{e}");
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(comments, whole, "{src:?}");
                assert_eq!(error, None, "{src:?}");
                assert_eq!(error.map(|e| e.0), Some(e.pos), "{src:?}");
                assert_eq!(lex(&text), [lex(b), lex(&alone), lex(a)].concat(), "{text}");
                assert_eq!(nearest, walk.contains(&0), "0 in {t:?}");
                assert_eq!(occurs.ask(ts, t, i), walk.contains(&i), "{i} in {t:?}");
                assert_eq!(starts, begin_a_line, "{src:?}");
                assert_eq!(tokens, whole.tokens, "{src:?}");
                assert_same_items(&first, &s, &what);
                at("one", 0) as usize + 3
                at("one", 0) as usize,
                at("zero", 0) as usize + 4
                at("zero", 0) as usize,
                changed[at / 8] ^= 1 << (at % 8);
                continue;
                crate::Item::Data(_) => "\ndata ".to_string(),
                crate::Item::Def(d) => {
                crate::Item::Record(r) => Some(*r),
                crate::Item::Record(r) => {
                d.name
                d.trace.reads.is_empty(),
                e.message
                e.span,
                Err(e) => {
                false => "Type 0".to_string(),
                first.globals().terms().final_lengths(),
                for _ in 0..n {
                g.item_refs().collect::<Vec<_>>(),
                g.trust_report(),
                indices: vec![],
                indices: vec![],
                indices: vec![],
                let (name, skip) = match t.rsplit_once('@') {
                let (pool, expected) = (&pool, &expected);
                let (text, alone) = (format!("{b}{written}{a}"), format!("\"{name}\""));
                let base = |under: u32| match chain {
                let begin_a_line: Vec<usize> = (whole.tokens.iter().map(|t| t.1.start))
                let below = |free: &std::collections::BTreeSet<u32>| -> Vec<u32> {
                let comments = lex_with_comments(src, 0, end).unwrap().comments;
                let declared = Declared::default();
                let e = answer.expect_err("refused");
                let e = lex_with_comments(src, 0, src.len()).err().expect("lexed");
                let e = s
                let env = NameEnv {
                let found = env
                let globals = judged(antt_terms::Globals::on(stack));
                let ls = ts.level_args(&[]);
                let mut changed = bytes.clone();
                let mut row: Vec<TmId> = (0..=(stride * n) as u32).map(base).collect();
                let mut s = opened(Globals::with_limits(limits));
                let mut s = session(antt_terms::StackBudget::at_thread_entry(STACK));
                let mut s = session(antt_terms::StackBudget::UNLIMITED);
                let nearest = memo.mentions_the_nearest(ts, t);
                let read = read_back_with(&lists, &changed, source, these, &sig, "");
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let toks = lex(text, 0, text.len()).unwrap_or_else(|e| panic!("{text}: {e}"));
                let unquoted = |s: &str| s.trim_matches('"').to_string();
                let what = format!("byte {at}, bit {bit}");
                let whole: Vec<_> = whole.comments.iter().map(|c| (c.start, c.end)).collect();
                module: false,
                name: "list",
                name: "X".into(),
                name: "X".into(),
                name: "X".into(),
                node: whole.clone(),
                nodes.push(t);
                Ok(lexed) => {
                other.items().is_empty()
                out.push(found.0);
                out.push(p)
                out.push(p)
                pairs % 3 == 1 && pairs + 2 < n,
                passed += 1;
                path.display()
                requires: "nat",
                return;
                row[0]
                s.items().to_vec(),
                s.load(&src).map(|_| ()).map_err(|e| e.kind)
                s.load_items(&changed, "", &Pool::new(0), Schedule::Fifo)
                s.type_of_name(name, small).is_err_and(stack_limit),
                said.push(read.map_err(|e| e.0.into_bytes()).err());
                Scope::new("T", env, Vec::new()).term(&t)
                Some((at, at + c.len_utf8())),
                spec: "nat,".into(),
                std::thread::Builder::new()
                t = Raw::App(Box::new(t), Box::new(Raw::Var("x".into(), 0, sp)), sp);
                t = Raw::CofOr(
                t = Raw::Lam(crate::ast::BinderSort::Term, "y".into(), Box::new(t), sp);
                t = Raw::Pi(
                t = Raw::PLam("i".into(), Box::new(t), sp);
                t = Raw::Proj(Box::new(t), "p".into(), Vec::new(), sp);
                text.pop();
                text.push(c);
                text: alias.into(),
                texts.push(path);
                true => format!("P a{}", k - 2),
                ts.add(Tm::Lam(ts.name("g"), ts.add(Tm::Def(d, ls))))
                ts.add(Tm::Pi(anon, a_under(1), a_under(2))),
                ts.fields(&[(ts.name("0"), first), (ts.name("1"), second)]),
                ts.fields(&[(ts.name("a"), first), (ts.name("b"), second)]),
                unreachable!("only the copier's caller knows what lies out of reach")
                used[0],
                vec!["h".to_string(), "k".to_string()],
                vec!["u".to_string()],
                vec![],
                walk(&p, out)
                walk(&p, out)
                walk(&path, texts);
                walk(alphabet, left - 1, text, check);
                wide,
                work.extend(ts.children_under(t).into_iter().map(|c| c.0));
                written.text(name).into_owned()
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
                };
             arena is full"
             t = λ p p r (i 𝟏 ₁ : 𝕀). {at}\n"
            !(trusting.globals().trust_report()).is_clean_under::<judged::Decides>(),
            "  \"7\" : Type 0\n  z : \"7\"\n",
            "  a : Type a\n  c : a\n",
            "  b : a\n  a : Type 0\n  c : a\n",
            "  bad : Type 0\n  bad = Type 0\nA : Type 1\nA = Type 0\n",
            "  c : (D : D) → (D : 𝕀) → D\n",
            "  c : (D : D) → D@2 D@1\n",
            "  c : (y : ((D : (Type 0)) → D@1)) → D\n",
            "  h : \"*\"\n",
            "  z : \"01\"\n",
            "  z : \"\"\n",
            "",
            "",
            "(con ℕ.suc ".repeat(depth),
            "(r : {0 : Type 0; 10 : Type 0; 4294967295 : Type 0}) → {a : r.0; b : r.10; c : r.4294967295}",
            "(r : {\"07\" : Type 0; \"4294967296\" : Type 0}) → {a : r.\"07\"; b : r.\"4294967296\"}",
            "(x : Type 0) → (x2 : Type 0) → ((x : Type 0) → (x : Type 0) → x2) → (x : Type 0) → x";
            ")".repeat(depth)
            ")".repeat(depth)
            "-- c\n\n bad : Type 0\nA : Type 1\nA = Type 0\n",
            "-- c\r\none : Type 1\r\none = Type 0 {- a\r\nb -}\r\n",
            "64 independent lemmas should start helpers, within the pool's size (started {})",
            "`D1@1.nope`: sort `D1@1` has no constructor `nope`",
            "`x@1` is a local variable",
            "a : Type 1\na = Type 0 {-}\nb : Type 1\nb = Type 0\n-- -}\n",
            "a child at distance 0",
            "a child past the first node",
            "a definition naming a later item",
            "a definition naming itself",
            "a root index past the nodes",
            "a string index past the table",
            "a--b : Type 1\na--b = Type 0\nc : Type 1\nc = a--b -- and a comment\n",
            "an external definition no session holds",
            "an unknown term tag",
            "clamped past the end"
            "data _ : Type 0 where\n\nt : Type 1\nt = {_ : Type 0; z : _@0}",
            "data _ : Type 0 where\n\nt : Type 1\nt = {_ : Type 0; z : _}",
            "data D (D : Type 0) : Type 0 where\n  c : (D : D) → D@2 D@1\n",
            "data D : Type 0 where\n  \"07\" : D\n\nd : D\nd = D.07\n".to_string(),
            "data D : Type 0 where\n  c : (D : D) → (D : 𝕀) → D@2\n",
            "data D : Type 1 where\n  c : (y : (D : Type 0) → D@1) → D\n",
            "data D : Type 1 where\n  c : ({x} : Type 0) → D\n\nrecord R : Type 1 where\n  a : ({x} : Type 0) → Type 0\n\nf : ({x} : Type 0) → Type 0\nf = λ {x}. {x}\n"
            "data D {a} (D : N) : Type a where\n  c : IsN D → D@1 {a} D",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\nadd : ℕ → ℕ → ℕ\nadd = λ m n. elim ℕ {0} (λ _. ℕ) n (λ _ ih. suc ih) m\n\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nbefore : ℕ\nbefore = zero\n\ndeep : ℕ\ndeep = {}zero{}\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata B : Type 0 where\n  b : B\n  p : (i : 𝕀) → B [ i = 0 ↦ b | i = 1 ↦ b ]\n\nf : ℕ → B\nf = λ x. b\n\ndata G : Type 0 where\n  g : G\n  h : B → G\n  r : (i : 𝕀) → G [ i = 0 ↦ h (f{spine}) | i = 1 ↦ g ]\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata D (p : suc{spine}) : Type 0 where\n  c : D p\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata D : Type 0 where\n  c : ({} : ℕ) → D\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P | Q : suc{spine} → Type 0 where\n  c : P zero\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf = λ x. x\n\ndata D (p : f{spine}) : Type 0 where\n  c : D p\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf = λ x. x\n\ndata D : f{spine} → Type 0 where\n  c : D zero\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf = λ x. x\n\ndata D : Type 0 where\n  c : f{spine} → D\n"
            "Equiv : N\nEquiv = zero\n\nt : Type 0\nt = Equiv@1 {0} N N",
            "fixed at {} term nodes",
            "Ident(\"\")",
            "Ident(\"x\")",
            "Marked(\"\", 1)"
            "missing `{line}` in:\n{text}"
            "Proj(\"\")",
            "Proj(\"\\\"\")",
            "record Pair (A : Type 0) (B : A → Type 0) : Type 0 where\n  fst : A\n  snd : B fst\n"
            "record Q (\"7\" : Type 0) : Type 1 where\n  x : \"7\"\n",
            "record Q (\"7\" : Type 0) : Type 1 where\n  x : \"7\"\n",
            "record Q (C : (a : Type 0) → a → Type 0) : Type 1 where\n  a : Type 0\n",
            "record Q (C : (a : Type 0) → a → Type 0)",
            "record Q : Type 1 where\n  \"*\" : Type 0\n  y : Type 0\n  g : P (λ [⊤]. y)\n  h : \"*\"\n",
            "record Q : Type 1 where\n  \"01\" : Type 0\n  z : \"01\"\n",
            "record Q : Type 1 where\n  \"7\" : Type 0\n  z : \"7\"\n",
            "record Q : Type 1 where\n  b : a\n  a : Type 0\n  c : a\n",
            "record Q : Type 1 where\n  x : Type 0\n  \"\" : Type 0\n  z : \"\"\n",
            "record Q {a} : Type (a + 1) where\n  a : Type a\n  c : a\n",
            "suc (".repeat(depth),
            "t : (D1 : D2) → D2\nt = λ D1. D1@1.nope",
            "t : (E : D1) → E@1\nt = λ E. E@1.e E E",
            "t : (E : D1) → E@1\nt = λ E. E@1.e",
            "t : (e : D1) → E\nt = λ e. e@1 e e",
            "t : (e : D1) → E\nt = λ e. e@1",
            "t : (Equiv : B) → Type 0\nt = λ Equiv. Equiv@1 {0} N N",
            "t : (Equiv : B) → Type 0\nt = λ Equiv. Equiv@2 {0} N N",
            "t : (f : B → N) → (f : B) → (\"y\" : B) → N\nt = λ f f y. f@1\"y\"",
            "t : (f : B → N) → (f : B) → (y : B) → N\nt = λ f f y. f@1(y)",
            "t : (N : B) → N@1 → B\nt = λ N. elim N@1 {0} (λ n. B) tt",
            "t : (N : B) → N@1\nt = λ N. N@2.zero",
            "t : (x : B) → (x : N) → N\nt = λ x x. x@1",
            "t : (x : B) → N\nt = λ x. x@01",
            "t : (x : B) → N\nt = λ x. x@1x",
            "t : (x : B) → N\nt = λ x. x@2",
            "t : (x : B) → N\nt = λ x. x@4294967296",
            "t : (x : N) → (x : B) → N\nt = λ x x. x@1-- note",
            "t : (x x : D1) → D1\nt = λ x x. x@1 {0}",
            "t : Type 0\nt = Equiv@1 {0} N N",
            "t : Type 0\nt = Prim@1.Equiv",
            "t {a} : Type (a@1 + 1)\nt = Type a",
            "T {α} : Type (α + 01)\nT = Type α\n".to_string(),
            "table of arguments (constructors' arguments and the operands of cubical operations)"
            "the constructor `E@1.e` must be applied",
            "the constructor `E@1.e` must be applied",
            "the constructor `e@1` must be applied",
            "the constructor `e@1` must be applied",
            "the number 00 begins with a zero",
            "the number 00 begins with a zero: write `0`",
            "the number 01 begins with a zero",
            "the number 04294967296 begins with a zero, and is too large: a number is less than 4294967296. For a name with these digits, write `\"04294967296\"`",
            "the number 07 begins with a zero",
            "the number 07 begins with a zero",
            "the number 07 begins with a zero",
            "the number 07 begins with a zero: write `7`. For a name with these digits, write `\"07\"`",
            "the number 4294967296 is too large",
            "the number 4294967296 is too large: a number is less than 4294967296. For a name with these digits, write `\"4294967296\"`",
            "the proof by computation unfolds {dep}: {pf:?}"
            "the session's term arena is full: its {} has no room for more",
            "this file's analysis stopped, so nothing else is shown for it: the session's term \
            "two ranges that should be one at U+{:04X}",
            "u : (A : Type 0) → A → A\nu = λ A x. coe 00 1 (i. A) x\n".to_string(),
            "U+{:04X}",
            "U+{first:04X}..U+{last:04X} runs over the surrogates"
            "y".into(),
            "{- c -} bad : Type 0\nA : Type 1\nA = Type 0\n",
            "{- never closed\nx : Type 0",
            "{:?}",
            "{before}t : (p p : Path N zero zero) → (r : {{f : Path N zero zero}}) → (i 𝟏 ₁ : 𝕀) → N\n\
            "{body}: {e}"
            "{body}: {e}"
            "{chain:?}. 200 links: {large} nodes walked; 25 links: {small}; wanted more than none, and at most {at_most} times as many"
            "{dep} among {four:?}"
            "{dup}"
            "{e}"
            "{e}"
            "{first:?}"
            "{f} : (A : Type 0) → (A → A → A) → A → A\n{f} = λ A. λ g. λ x. g (g x x) (g x x)\n"
            "{listing}"
            "{own:?} {place:?} {operand:?}"
            "{path}"
            "{rest}"
            "{src:?}: {}",
            "{text}: {toks:?}"
            "{what}"
            "{what}"
            "{what}"
            "{what}"
            "{what}"
            "{what}: something is kept of the body's D"
            "{what}: something was admitted"
            "{what}: {by_bytes}"
            "{what}: {}",
            "{what}: {}",
            "{whole}"
            "{}",
            "{}",
            "{}(con ℕ.zero){}",
            "{}: printing is not stable under reparse",
            "{}: re-encoding the loaded items gives other bytes",
            "{}: the read-back left something in the arena",
            "ℕ.suc : ℕ → ℕ"
            && !memory_shown.contains("  "),
            && memory_shown.contains(NOTE)
            && message.contains(" stands where a name is used as a term, not where one is bound");
            && message.contains("@1`")
            &[
            &[
            &[
            &[
            &["f", name],
            &[0xE000, 0xF8FF, 0xF0000, 0xFFFFD, 0x100000, 0x10FFFD],
            &[],
            &bytes,
            &def(&[ty1, &[tag::VAR, 0], &[tag::LAM, 1, 1]], 0, 2),
            '\u{ffff}',
            (
            (
            (
            (
            ("one@1", TokenKind::Definition),
            ("x@1", TokenKind::Variable),
            ("zero@1", TokenKind::Constructor),
            ("ℕ@1", TokenKind::DataType),
            (&by_bytes.kind, &by_bytes.definition),
            (&by_text.kind, &by_text.definition),
            (0..39)
            (0..n).fold("zero".to_owned(), |s, _| format!("suc ({s})"))
            (1, 3),
            (1, 9),
            (1..=4).contains(&pool.started()),
            (2, 5),
            (3, 2),
            (7, 10),
            (8, 11),
            (Admission::Checked, Admission::Trusted)
            (Admission::Checked, Admission::Trusted)
            (body.term().expect("a body"), Default::default(), 0);
            (by_check.kind, &by_check.message),
            (by_trust.kind, &by_trust.message)
            (c.admission, t.admission),
            (c.admission, t.admission),
            (e.kind == ErrorKind::ResourceLimit) && e.message.starts_with(words)
            (e.kind, e.pos, e.span),
            (e.kind, e.span.len()),
            (err, s.globals().lookup("before").is_some())
            (FrontErrorKind::Parse, Some(at), Some(span)),
            (g.terms()).add(Tm::Con(ConRef { data, con }, g.terms().args(args)))
            (g.terms()).add(Tm::Con(ConRef { data, con }, g.terms().args(args)))
            (node, pairs) = (rest, pairs + 1);
            (TokenKind::DataType, 1),
            )
            )
            )
            )
            )
            )),
            )),
            )),
            ))]
            ))]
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
            *at += 1;
            *at += 1;
            ..Default::default()
            ..Default::default()
            .admission
            .all(|d| d.admission == Admission::Checked)
            .all(|it| it.is_empty() || it.starts_with("-- ")),
            .all(|t| t.steps == 0 && t.bodies.is_empty() && t.interfaces.is_empty())
            .any(|d| d.message.contains("`c\\u{a}d`"))
            .any(|t| matches!(t, Tok::Proj(f) if f == "pure")),
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .chain(item_refs(&sender))
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .contains("`f` has no listing: written out as a tree"),
            .contains("a quoted name must end on the line it starts on"),
            .contains("data D (ℕ' : Type 0) : nat → Type 0 where\n  mk : ℕ' → D ℕ' (suc ℕ.zero)\n"),
            .contains("holds 2 declared types for 3 sorts"),
            .contains("is nested too deep to be listed on the 2 MiB of stack"),
            .def(s.globals().lookup("bad").unwrap())
            .defs()
            .err()
            .err()
            .err()
            .err()
            .err()
            .err()
            .err()
            .expect("0 is a boundary");
            .expect("a definition"),
            .expect("a record"),
            .expect("a token at `U` after elim");
            .expect("again");
            .expect("encodable")
            .expect("held")
            .expect("no limit")
            .expect("R");
            .expect("the chain checks");
            .expect("the thread ended normally: no stack overflow")
            .expect("the wide file checks");
            .expect(body);
            .expect(text)
            .expect_err("`D` is the first that holds the deep term");
            .expect_err("refused");
            .find(|&o| src.is_char_boundary(o))
            .find(|l| l.starts_with(&format!("{name} = ")))
            .find(|t| t.span.start == u_at)
            .find_map(|item| match item {
            .flatten()
            .flatten()
            .from(first)
            .globals()
            .into_iter()
            .is_prelude(antt_terms::syntax::DefId(i as u32))
            .is_trusted()
            .iter()
            .iter()
            .iter()
            .iter())
            .join()
            .join()
            .join()
            .lines()
            .load_items(&bytes, "", &pool, Schedule::Fifo)
            .load_items(&bytes, "", &Pool::new(0), Schedule::Fifo)
            .load_items(&bytes, "", &Pool::new(0), Schedule::Fifo)
            .load_items(&bytes, "", &Pool::new(0), Schedule::Fifo)
            .load_items(bad, "", &Pool::new(0), Schedule::Fifo)
            .load_items_trusted(
            .load_on(&chain, &pool, Schedule::Fifo)
            .load_on(&wide, &pool, Schedule::Fifo)
            .load_on(&wide, &pool, Schedule::Fifo)
            .map(str::to_string)
            .map(|_| s)
            .map(|d| d.unfold_rank)
            .map(|s| s.print_all(StackBudget::UNLIMITED).unwrap())
            .map(|t| (t.span.start, t.span.end))
            .map(|t| {
            .map(|way| way.text(name).into_owned())
            .map(|way| way.text(name).into_owned())
            .map_err(|e| e.message)
            .message
            .message
            .message
            .ok()
            .ok()
            .ok()
            .ok()
            .ok()
            .ok()
            .print_all(small)
            .print_all(StackBudget::UNLIMITED)
            .print_all(StackBudget::UNLIMITED)
            .print_all(StackBudget::UNLIMITED)
            .print_all(StackBudget::UNLIMITED)
            .replace('(', " ( ")
            .replace(')', " ) ")
            .rev()
            .spawn(move || {
            .spawn_scoped(s, || {
            .split_whitespace()
            .stack_size(STACK)
            .stack_size(STACK)
            .starts_with("a face `φ ↦ t` is expected after `|`"),
            .starts_with("a face `φ ↦ t` is expected after `|`"),
            .starts_with("axiom pick {α β} : ")
            .taking_bodyless(Bodyless::Exactly(vec!["h".to_string()]));
            .taking_bodyless(Bodyless::Exactly(vec!["h".to_string()]));
            .taking_bodyless(crate::binary::Bodyless::Exactly(axioms));
            .timings()
            .tokens()
            .tokens()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap(),
            .unwrap(),
            .unwrap(),
            .unwrap(),
            .unwrap();
            .unwrap_or_else(|_| panic!("overflowed on: {head}…"));
            .unwrap_or_else(|e| panic!("{what}: on trust: {e}"));
            .unwrap_or_else(|e| panic!("{what}: session unusable afterward: {e}"));
            .unwrap_or_else(|e| panic!("{what}: the session is unusable afterward: {e}"));
            .unwrap_or_else(|e| panic!("{what}: then the mended body is refused: {e}"));
            .unwrap_or_else(|e| panic!("{}: the bytes do not load: {e}", path.display()));
            .unwrap_or_else(|e| panic!("{}: the bytes do not read back: {e}", path.display()));
            .unwrap_or_else(|e| panic!("{}: the listing: {e}", path.display()));
            .unwrap_or_else(|failure| std::panic::resume_unwind(failure)),
            .unwrap_or_else(|| panic!("admitted: {refused}"));
            .unwrap_or_else(|| panic!("no body of {name}:\n{listing}"));
            .unwrap_or_else(|| panic!("{what}: a checked load takes the bytes"));
            .unwrap_or_else(|| panic!("{what}: accepted"));
            .unwrap_or_else(|| panic!("{what}: loaded"));
            .unwrap_or_else(|| panic!("{what}: loaded"));
            .zip(got.defs().from(first).flatten())
            // (26 levels first: uncounted they take seconds and fail here, where 70 never return)
            // (a memory that is new has met no node twice)
            // (every second piece between double quotes is a quoted name)
            // (its quoted spelling, and what the printers write, which may be the bare word)
            // (of an unclosed quote the message says whether another quote follows in the text
            // (one node for a link)
            // (row k holds link k under 0, 1, … binders, and each row is a stride shorter than the row before)
            // and the binder chains one `λ x₁ … xₙ.`, `⟨i₁ … iₙ⟩` or telescope makes
            // read, which is less of it piece by piece: the place is the same)
            0
            0 => then(),
            0,
            0,
            ["h"],
            ],
            ],
            ],
            ],
            ];
            _ => down(frames - 1, then),
            _ => None,
            _ => None,
            _ => pi(first, second),
            _ if uses_its_own => pi(first, pi(ty0, pi(var(0), second))),
            a.definition(at("(one one", 0) + 1),
            a.definition(at("suc zero", 0) + 4),
            a.definition(use_at + 5),
            a.hover(at("suc zero", 0)).unwrap().declared,
            a.tokens()
            a.tokens()
            a_part: false,
            a_part: false,
            Admission::Checked
            Admission::Checked
            Admission::Trusted
            Admission::Trusted
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            antt_terms::with_large_stack(move |_| (walked(25, chain), walked(200, chain)));
            apply(&g, x, 1, &[if share { m } else { leaf }, m])
            arena,
            ArenaCapacity::LARGE.nodes
            assert!(
            assert!(
            assert!(
            assert!(!e.message.contains("U+"), "{plain:?}: {}", e.message);
            assert!(!s.globals().name_taken(name), "{what}: {name} is taken");
            assert!(e.message.contains(why), "{}", e.message);
            assert!(is_forbidden(c));
            assert!(is_forbidden(c), "{c:?}");
            assert!(message.contains(&format!("U+{code:04X}")), "{message}");
            assert!(s.globals().name_taken(name), "{what}: no {name}");
            assert!(s.items().is_empty(), "{src:?} admitted something");
            assert!(s.type_of_name(name, all).is_ok(), "{name}");
            assert!(toks.iter().all(|t| t.span.end as usize <= src.len()));
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(e.kind, FrontErrorKind::Parse, "{src:?}");
            assert_eq!(e.message, crate::lexer::forbidden(c).unwrap(), "{src:?}");
            assert_eq!(hashes.body_hash(d), g.body_hash(d), "{d:?}");
            assert_eq!(hashes.data_hash(x), g.data_hash(x), "{x:?}");
            assert_eq!(hashes.iface_hash(d), g.iface_hash(d), "{d:?}");
            assert_eq!(hashes.record_hash(r), g.record_hash(r), "{r:?}");
            assert_eq!(invisible(c), scanned, "U+{code:04X}");
            assert_eq!(invisible(c), Some(class), "U+{code:04X}");
            assert_eq!(lex(&text).len(), lex(&quoted).len(), "{text}");
            assert_eq!(made.below(above), printed);
            assert_eq!(map.line(off), line, "{src:?} at {off}");
            assert_eq!(map.line_col(off), (line, col), "{src:?} at {off}");
            assert_eq!(map.offset_of(line, col), Some(off), "{src:?} at {off}");
            assert_eq!(memo.past(ts, t).0, past, "{t:?}");
            assert_eq!(quoted.contains('\\'), is_escaped(c), "{quoted}");
            assert_eq!(toks[*at], ")", "in {toks:?}");
            assert_eq!(with, without, "byte {at}, bit {bit}");
            at("(r : {7 : Type 0}) → r.07"),
            at("(r : {\"07\" : Type 0}) → r.07"),
            at("(r : {\"4294967296\" : Type 0}) → r.4294967296"),
            at("{00 : Type 0}"),
            at("{04294967296 : Type 0}"),
            at("{07 : Type 0}"),
            at("{4294967296 : Type 0}"),
            b.extend_from_slice(r);
            b.extend_from_slice(s.as_bytes());
            b.push(s.len() as u8);
            bare,
            body(
            body(&["f"], &[&[4, 0]], &def(&[ty1, &[tag::DEF, 0, 0]], 0, 1)), // LOCAL_DEF 0
            body(&["f"], &[&[4, 3]], &def(&[ty1, &[tag::DEF, 0, 0]], 0, 1)),
            body(&["f"], &[], &def(&[ty1, &[200, 1]], 0, 1)),
            body(&["f"], &[], &def(&[ty1, &[tag::LAM, 5, 1]], 0, 1)),
            body(&["f"], &[], &def(&[ty1, ty0, &[tag::APP, 0, 1]], 0, 2)),
            body(&["f"], &[], &def(&[ty1, ty0, &[tag::APP, 3, 1]], 0, 2)),
            body(&["f"], &[], &def(&[ty1, ty0], 0, 9)),
            boundary: vec![],
            boundary: vec![],
            boundary: vec![],
            Box::new(Raw::Type(crate::ast::RawLevel::Num(0), sp)),
            Box::new(t),
            by_check.kind,
            bytes,
            bytes,
            c.sorts[0].name
            c.tokens()
            chain,
            changed[at] ^= 1 << bit;
            changed[at] ^= 1 << bit;
            checking.items().is_empty(),
            Closed | ClosedPairs | ClosedRecords => Some(ty0),
            ClosedOverAWideType => Some((0..40).fold(forty(0), |b, _| pi(ty0, b))),
            ClosedPairs | OpenPairs => ts.add(Tm::RecTy(
            ClosedRecords | OpenRecords => ts.add(Tm::RecTy(
            cons,
            cons: vec![con("leaf", &[]), con("node", &["l", "r"]), p],
            cons: vec![con("leaf", vec![]), con("tag", vec![tagged, rest]), p],
            continue;
            continue;
            crate::ide::analyze(src, &pool, antt_terms::StackBudget::UNLIMITED, &opened)
            crate::Item::Def(d) => Some(&*gt.def(*d).unwrap().name),
            d.cons.iter().map(|c| c.name.clone()).collect::<Vec<_>>()
            Default::default(),
            DefBody::Assumed
            defs.chain(datas).chain(records).collect::<Vec<_>>()
            dims: vec![],
            dims: vec![],
            dims: vec![],
            doms: vec![],
            drop(t);
            e.kind,
            e.kind,
            e.map(|e| e.kind),
            e.message
            e.message
            e.message
            e.message
            e.message.contains(
            encode_session(&second),
            entries: 1 << 16,
            env.truncate(depth);
            Err(e) => assert_eq!(error, Some((e.pos, e.message)), "{src:?}"),
            Err(e) if e.message.contains("quoted name") => {
            Err(FrontErrorKind::ResourceLimit | FrontErrorKind::Kernel(_))
            err,
            f,
            false => s.load_items(&bytes, "", &Pool::new(0), Schedule::Fifo),
            false => s.load_items(bytes, "", &Pool::new(0), Schedule::Fifo),
            fields,
            fields: (fields.iter())
            fields: (fields.iter())
            fields: vec![("_".into(), level(0)), ("z".into(), meant())],
            fields: vec![("f".into(), ts.add(Tm::Def(p, ts.level_args(&[]))))],
            fields: vec![("f".into(), ts.add(Tm::RecTy(fields)))],
            fields: vec![("f".into(), ts.add(Tm::Var(Ix(0))))],
            first.globals().terms().final_lengths(),
            first.message.starts_with("`D` is nested too deep to print"),
            for &c in alphabet {
            for (b, a) in before
            for (bytes, limits, says) in cases {
            for _ in 0..1_000_000 {
            for _ in 0..1_000_000 {
            for _ in 0..1_000_000 {
            for _ in 0..1_000_000 {
            for _ in 0..1_000_000 {
            for _ in 0..1_000_000 {
            for answer in [checked, on_trust] {
            for at in 0..bytes.len() * 8 {
            for bare in line.split('"').step_by(2) {
            for i in 0..42 {
            for memo in [&mut memo, &mut Default::default()] {
            for text in [&*quoted, &*text_name(&name)] {
            for w in toks.windows(2) {
            for wanted in [0, 1, 2, 3, 20, 39, 40, 41, u32::MAX] {
            forbidden_what(c),
            format!(
            format!("\"A{c}\""),
            format!("A {c} B"),
            format!("add ({}) ({})", numeral(32), numeral(32)),
            format!("A{c}"),
            format!("x.\"f{c}\""),
            format!("x.f{c}"),
            format!("x.{number}"),
            format!("{c}A"),
            format!("{{{number} : A}}"),
            format!("{{{number} = x}}"),
            Format,
            four.interfaces.iter().any(|d| d == dep),
            FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition),
            FrontErrorKind::Kernel(ErrorKind::ResourceLimit),
            FrontErrorKind::Kernel(ErrorKind::ResourceLimit),
            ga.data_hash(x.id),
            ga.record_hash(x.id),
            gb.data_hash(y.id),
            gb.record_hash(y.id),
            gc.data_hash(c.id),
            got.def(got.lookup("h").unwrap()).unwrap().body,
            gt.data_hash(t.id),
            h.join().unwrap();
            if p.is_dir() {
            if p.is_dir() {
            if path.is_dir() {
            if read.is_ok() {
            if t != "(" {
            Ignorable,
            indices: vec![],
            Item::Data(x) => ItemRef::Data(x),
            Item::Def(d) => ItemRef::Def(d),
            Item::Record(r) => ItemRef::Record(r),
            kbody_of = |ts: &antt_terms::syntax::Terms, d| {
            kty = ts.add(Tm::Pi(ts.name("g"), level(0), level(1)));
            l = match k % 3 {
            last < 0xD800 || first > 0xDFFF,
            let (used, _) = crate::print::fields_used(ts, node, &mut known, &mut free);
            let above = made.above(&printed).expect("it ends so");
            let at = src.find(c).unwrap();
            let at = src.find(c).unwrap();
            let at = text
            let bytes = encode_with(&lists, source, these, &sig).expect("encodable");
            let bytes = forged(300_000);
            let c = char::from_u32(code).unwrap();
            let cases = [
            let checked = session().load_items(&bytes, "", &Pool::new(0), Schedule::Fifo);
            let col = src[..off]
            let d = s.globals().lookup(name).expect("declared");
            let datas = ids(g.datas().len()).map(|x| of.data_hash(DataId(x)));
            let def = s.globals().def(d).expect("a definition");
            let defs = defs.flat_map(|d| [of.iface_hash(d), of.body_hash(d)]);
            let defs = ids(g.defs().len()).map(DefId);
            let depth = env.len();
            let e = lex(&src, 0, src.len()).expect_err("lexed");
            let e = load_into(&mut other).expect_err("refused");
            let e = s.load(&src).expect_err("accepted");
            let err = s.load(&src(20_000)).expect_err("deep is refused");
            let g = s.globals();
            let grant = TrustedAdmission::granted_by_the_user();
            let head = toks[*at].clone();
            let header = match *it {
            let ids = |n: usize| 0..n as u32;
            let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
            let limits = Limits::on(StackBudget::at_thread_entry(STACK));
            let limits = Limits::on(StackBudget::at_thread_entry(STACK));
            let line = src[..off].matches('\n').count() + 1;
            let longer = inner.iter().map(|it| [&[*it][..], &names[k]].concat());
            let message = forbidden(c).unwrap();
            let mut changed = bytes.clone();
            let mut changed = bytes.clone();
            let mut other = session(antt_terms::StackBudget::UNLIMITED)
            let mut p = con(format!("p{k}"), &[]);
            let mut s = session(antt_terms::StackBudget::at_thread_entry(STACK));
            let mut s = session(antt_terms::StackBudget::at_thread_entry(STACK));
            let mut s = session(antt_terms::StackBudget::UNLIMITED);
            let mut s = session(stack);
            let mut sess = session(stack);
            let mut t = Raw::Var("f".into(), 0, sp);
            let mut work = vec![def.ty, def.body.term().expect("a body")];
            let off = marked.rfind(name).expect("needle") as u32;
            let on_trust = session().load_items_trusted(&bytes, "", grant);
            let p = e.path();
            let p = e.path();
            let part = match k >= 3 && k % 3 == 0 {
            let past = walk.last().map_or(0, |last| last + 1);
            let path = entry.unwrap().path();
            let quoted = format!("\"{}\"", pieces(&name));
            let quoted = text.replace(number, &format!("\"{number}\""));
            let read = read_back_in(&first, &changed);
            let records = ids(g.records().len()).map(|r| of.record_hash(RecordId(r)));
            let rest = ts.field(fs, 1).1;
            let s = src(n);
            let scanned = INVISIBLE
            let session = || opened(Globals::with_limits(limits));
            let Some(c) = char::from_u32(code) else {
            let sp = Span { start: 0, end: 1 };
            let src = format!(
            let src = place.replace('·', &c.to_string());
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let t = toks[*at].clone();
            let text = format!("\n{rest}");
            let tok = (m.tokens().into_iter()).find(|t| t.span.contains(off));
            let tok = tok.expect("a token");
            let toks = analyze(src).tokens();
            let ts = g.terms();
            let ts = g.terms();
            let walk = crate::print::free_indices(ts, t).0;
            let with = read_back_with(&kept, &changed, g, &items, &sig, "");
            let with = with.map(|_| ()).map_err(|e| e.0);
            let without = read_back_in(&first, &changed).map_err(|e| e.0);
            let words = "its type is nested too deep to print on the 2 MiB of stack";
            level: antt_terms::level::Level::constant(0),
            level: antt_terms::level::Level::constant(0),
            level: antt_terms::level::Level::constant(0),
            level: antt_terms::level::Level::constant(1),
            level: antt_terms::level::Level::constant(1),
            level: antt_terms::level::Level::constant(1),
            level: Level::constant(1),
            level_names: vec![],
            level_names: vec![],
            level_names: vec![],
            level_names: vec![],
            level_names: vec![],
            level_names: vec![],
            level_names: vec![],
            limit,
            Limits::DEFAULT_MAX_STEPS
            Limits::DEFAULT_MAX_STEPS,
            listing.contains(&format!("f = (lam {written} {written})")),
            map.line(src.len() + 5),
            map.line(src.len()),
            match head.as_str() {
            match lex_with_comments(src, piece[0], piece[1]) {
            matches!(&toks[..], [(Tok::Ident(n), _)] if n == name),
            name(table)
            name,
            name: "a".into(),
            name: "G".into(),
            name: "H".into(),
            name: "H".into(),
            name: "lib.App.N".into(),
            name: "R".into(),
            name: "x".into(),
            name: name.into(),
            name: name.into(),
            name: whole,
            names.extend(longer.collect::<Vec<_>>());
            names.join(" ")
            NativeSelectError::EmptyName {
            NativeSelectError::MissingRequirement {
            NativeSelectError::NamedTwice { name: "nat".into() },
            nodes.reverse();
            None
            None => {
            None => {
            None,
            None,
            None,
            None,
            None,
            None,
            numeral(64),
            of.body_hash(f),
            of.data_hash(DataId(last(g.datas().len()))),
            of.iface_hash(f),
            of.record_hash(RecordId(last(g.records().len()))),
            Ok(whole) => {
            OpenAndUsesItsOwnBinder | OpenOverFortyAndUsesItsOwnBinder
            own.push(under);
            own.takes_bare(place, operand),
            p
            p.boundary = vec![(at_zero, face)];
            p.dims = vec!["i".into()];
            panic!(
            panic!(
            panic!("an application")
            panic!("an application")
            panic!("{}:{:?}: {}", path.display(), e.pos, e.message);
            params: vec![("F".into(), level(0))],
            params: vec![("p".into(), ty0)],
            params: vec![("x".into(), level(0))],
            params: vec![],
            params: vec![],
            params: vec![],
            params: vec![],
            past: 0,
            past: 0,
            path.display()
            path.display()
            path.display()
            pf.bodies.iter().any(|d| d == dep),
            pool.started()
            prefix: "lib.App.".into(),
            prefix: "lib.App.".into(),
            print_listing(&bytes).is_ok(),
            print_listing(&encode_session(&load(&src).unwrap())).unwrap()
            private: false,
            private: false,
            PrivateUse,
            r#"--allow-native-ext takes a comma-separated list of extension names; "nat," has an empty one"#,
            r#"--allow-native-ext: "list" requires "nat"; name it too (nat,list)"#,
            r#"--allow-native-ext: "nat" is named twice"#,
            r#"--allow-native-ext: no native extension is named "int" (this build has none)"#,
            r#"--allow-native-ext: no native extension is named "int"; the available ones are nat, list"#,
            read_back_with(&lists, &bytes, source, these, &sig, "").expect("reads back");
            refused.is_some_and(|d| g.def(d).expect("admitted").body == DefBody::Sealed),
            report.assumed.iter().map(|n| &**n).collect::<Vec<_>>(),
            resource,
            Resource::Steps,
            Resource::Toil,
            rest = &rest[at + header.len() - 1..];
            rest.contains("\n-- n : ") && rest.contains("\nm = (def n)"),
            return apply(g, x, 0, &[]);
            RightToLeft,
            rooted: false,
            rooted: false,
            s.data_sig(again).is_some() && s.globals().data(again).is_some(),
            s.data_sig(d).is_none() && s.globals().data(d).is_none(),
            s.items().is_empty() && s.globals().lookup("f").is_none(),
            s.load(&src(200)).map(|_| ()).map_err(|e| e.to_string())
            s.load(&src).map(|_| ()).map_err(|e| e.kind)
            s.load_items(&bad, "", &Pool::new(0), Schedule::Fifo)
            said.push(Some(bytes));
            sess.load(&s).expect("admitted");
            sess.stats().preparing
            small > 0 && large <= small * at_most,
            Some(base) => (0..n).fold(base, |below, _| link(below, below)),
            Some(end) => {
            Some(FrontErrorKind::Kernel(antt_terms::ErrorKind::TypeMismatch)),
            Some(FrontErrorKind::Parse),
            Some(FrontErrorKind::Parse),
            Some(FrontErrorKind::Parse),
            Some(FrontErrorKind::Parse),
            Some(FrontErrorKind::Parse),
            Some(FrontErrorKind::Parse),
            Some(FrontErrorKind::Parse),
            Some(FrontErrorKind::UnboundName),
            Some(FrontErrorKind::UnboundName),
            Some(FrontErrorKind::UnboundName),
            Some(FrontErrorKind::UnboundName),
            Some(FrontErrorKind::UnboundName),
            Some(FrontErrorKind::UnboundName),
            Some(what.clone()),
            sort: 0,
            sort: 0,
            sort: 0,
            sort: 0,
            sorts: vec![SortSig {
            sorts: vec![SortSig {
            sorts: vec![SortSig {
            sp,
            Spelling::As(_) | Spelling::From(_) | Spelling::Behind(..) => {
            Spelling::ByName => format!("by name: {name}"),
            Spelling::Through(_) | Spelling::Used(..) | Spelling::OutOfReach(_) => {
            Spelling::Whole => format!("whole: {name}"),
            src.match_indices(needle).nth(nth).expect("needle").0 as u32
            start("lib", "L", true),
            start("lib.A", "Q", true),
            start("lib.A.B", "a.long.one", true),
            start("lib.A.B", "B", true),
            start("lib.A.B.x", "x", false),
            start("lib.A.T", "T", false),
            start("lib.App.Sub", "S", true),
            start("lib.Far.y", "Q.y", false),
            start("lib.Low.not", "a.b.not"),
            start("lib.Low.not", "Abc.not"),
            start("lib.Low.not", "Longer.not"),
            start("lib.Low.not", "Longer.not"),
            start("lib.Low.not", "not"),
            start("lib.Low.not", "not"),
            start("lib.Low.not", "not"),
            start("lib.Low.not", "Z.not"),
            start("lib.Low.not", "Zed.not"),
            start("lib.Low.nothing", "nothing"),
            steps,
            table: ArenaTable::Nodes,
            target_indices: vec![],
            target_indices: vec![],
            target_indices: vec![],
            text = format!("(a{k} : {part}) × ({text})");
            text.lines().any(|l| l == line),
            text1,
            text2,
            TOIL_PER_STEP * Limits::DEFAULT_MAX_STEPS,
            true => s.load_items_trusted(&bytes, "", grant()),
            true => s.load_items_trusted(bytes, "", grant()),
            ts.add(Tm::Lam(anon, ts.add(Tm::Lam(anon, ts.add(Tm::Var(Ix(1))))))),
            ts.add(Tm::Lam(ts.name("g"), ts.add(Tm::Lam(ts.name("x"), inner)))),
            ts.add(Tm::Pi(
            ts.add(Tm::Pi(i, var(0), ts.add(Tm::Pi(i, var(1), var(2))))),
            ts.add(Tm::Pi(ts.name("g"), gty, arr(a_after_g, a_after_gx))),
            ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))))
            ts.name("A"),
            ts.name("A"),
            ts.name("A"),
            ts.name("A"),
            ty0 = level(0);
            ty0,
            ty0,
            ty0,
            ty1 = level(1);
            ty: ts.add(Tm::Type(ts.level(Level::constant(0)))),
            u32::from(c)
            Unassigned,
            unknown(vec!["nat", "list"]),
            unknown(vec![]),
            v.extend_from_slice(n);
            vec![DefSite::ThisFile(antt_ide::Span::new(
            vec![DefSite::ThisFile(antt_ide::Span::new(
            vec![DefSite::ThisFile(antt_ide::Span::new(decl, decl + 4))]
            w[0].1 + 1 < w[1].0 || w[0].2 != w[1].2,
            w[1].0
            ways: Ways::default().but_no_own_item_by(taken),
            ways: Ways::new(vec![Start {
            what == "an external definition no session holds",
            while let Some(t) = work.pop() {
            whole.starts_with(&what) && whole.len() > what.len(),
            writeln!(
            writeln!(chain, "d{k} : Type 1\nd{k} = d{}", k - 1).unwrap();
            written: Spelling::As(alias.into()),
            written: Spelling::ByName,
            x.name
            x.sorts[0].name
            {
            |n| (items.iter().skip(n).step_by(3)).for_each(|it| _ = ahead.of(&ahead.terms(), *it));
            |x: antt_terms::syntax::DataId| sigs[x.0 as usize].clone(),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if p.extension().is_some_and(|x| x == "antt") {
            } else if p.extension().is_some_and(|x| x == "antt") {
            } else if path.extension().is_some_and(|e| e == "antt") {
            })
            })
            })
            })
            },
            },
            };
            };
            };
            };
            };
            }]),
            }],
            }],
            }],
         both : Type 1\nboth = (A : Type 0) × ((B : Type 0) × (Type 0 × R A B))\n\n\
         data D (x : P ({deep})) : Type 0 where\n  d : D x\n\n\
         deep : P ({deep})\ndeep = zero\n"
         deep : Type 1\ndeep = (A : Type 0) × (Type 0 × (Type 0 × P A))\n\n\
         far : Type 1\nfar = (A : Type 0) × Type 0 × P A\n\n\
         first : Type 1\nfirst = ((A : Type 0) × P A) × Type 0\n\n\
         good : (A : Type 0) (a b : A) (p : Path A a b) → Path A a b\ngood = λ A a b p. ⟨i⟩ hcom 0 1 A [i = 0 ↦ _. a | i = 1 ↦ z. p @ z] a\n\n\
         id : (A : Type 0) → A → A\nid = λ A \"\". \"\"\n\n\
         l : (X : Type 0) → X → X\nl = λ X x. let y : X = x in y\n\n\
         l {\"\"} : Type (\"\" + 1)\nl = Type \"\"\n\n\
         link : Type 1\nlink = (A : Type 0) × (Type 0 × Type 0 × P A)\n\n\
         lower : Type 1\nlower = (A : Type 0) × (P A × Type 0)\n\n\
         mid : Type 1\nmid = (A : Type 0) × (Type 0 × P A × Type 0)\n\n\
         mixed : Type 1\nmixed = (A : Type 0) × Type 0 × (Type 0 × (C : Type 0) × R A C)\n\n\
         next : Type 1\nnext = (A : Type 0) × P A\n\n\
         none : Type 1\nnone = Type 0 × Type 0 × Type 0\n\n\
         open : Type 0 → Type 1\nopen = λ A. Type 0 × (Type 0 × (Type 0 × P A))\n",
         p : (X : Type 0) → (Y : X → Type 0) → Type 0\np = λ X Y. (a : X) × (b : Y a) × Y a\n\n\
         P : ℕ → Type 0\nP = λ n. ℕ\n\n\
         R : Type 0 → Type 0 → Type 0\nR = λ A B. A\n\n\
         R : Type 1\nR = {\"\" : Type 0; z : \"\"}\n\n\
         r : Type 1\nr = {binders}(a : Type 0) × (b : Type 0) × ({chain}b)\n"
         record Q : Type 1 where\n  \"\" : Type 0\n  z : \"\"\n",
         record R (x : P ({deep})) : Type 0 where\n  f : ℕ\n\n\
         refl : (A : Type 0) (\"\" : A) → Path A \"\" \"\"\nrefl = λ A \"\". ⟨i⟩ \"\"\n\n\
         twice : Type 1\ntwice = (A : Type 0) × P A × P A\n\n\
         two : Type 1\ntwo = (x y : \"\") → \"\"\n\n\
         w : (r : R) → r.\"\"\nw = λ r. r.z\n\n\
         w : Type 1\nw = {binders}({chain}(z : Type 0) → z → x0) → Type 0\n\n\
         x : (A : Type 0) → A → A\nx = λ A a. f A a a\n\n\
         y : (A : Type 0) → A → A\ny = λ A a. (((f) A) a) a\n",
        !core.handles("/x/List.antt", "module where\n"),
        !core.handles("/x/Old.antt", "-- expect: accept\n…"),
        !shown.contains("  ") && !arena.contains("  "),
        " zero".repeat(200_000)
        " ·\nA : Type 1\nA = Type 0\n",
        "",
        "",
        "",
        "",
        "",
        "",
        "(a : A) → (b : A) → P a b"
        "(A : Type 0) → (B : Type 0) → pair A B → pair B A"
        "(A : Type α) → (B : Type β) → A → B → A"
        "(cons zero) zero",
        "(g) {0}",
        "(lam rec (lam x ((rec@0 x) x)))",
        "(p : Pointed) → p.A"
        "(p)@1",
        "(Sg (sys (Pi _ (Type 0) (Type 0))) (y (Pi A (Type 0) (sys@0 A))))",
        "(suc) zero",
        "(suc).f",
        "(x : Type 0) × ((x' : Type 0) × (Type 0 × R x x'))"
        "(x : Type 0) × Type 0 × (Type 0 × (x' : Type 0) × R x x')"
        "(X).c {0}",
        "(X.c) {0}",
        "*",
        "*",
        "+",
        "+",
        "-",
        "-- a · header\nA : Type 1\nA = Type 0\n",
        "-- c\n  -- d\n{- e\n f -}\n  {- g -}\n",
        "-- c\n  -- d\n{- e\n f -}\n\nA : Type 1\nA = Type 0\n",
        "-- expect: accept\n…"
        "--",
        "--x",
        "-1",
        "-a",
        "-a-",
        "-}",
        "/x/fixtures/accept/core/Church.core.antt",
        "0",
        "007",
        "01",
        "1-",
        "12345678901",
        "800 levels: {large} nodes walked; 100 levels: {small}; wanted more than none, and about eight times as many"
        "800 variables: {large} nodes walked; 100: {small}; wanted more than none, and about eight times as many"
        "?",
        "?x",
        "[needs a calm machine] {n} names took {small:?} to prepare but {large_n} took {large:?} — more than 8×"
        "\"\" : Type 1\n\"\" = Type 0\n\n\
        "\"\" : Type 1\n\"\" = Type 0\n\ng : (\"\\u{5c}\" : \"\") → \"\"\ng = λ \"\\u{0}\". \"\\u{0}\"\n",
        "\"\\",
        "\"\\\\\"",
        "\"\\n\"",
        "\"\\u{00}\"",
        "\"\\u{0a}\"",
        "\"\\u{110000}\"",
        "\"\\u{1234567}\"",
        "\"\\u{12\"",
        "\"\\u{20}\"",
        "\"\\u{61}\"",
        "\"\\u{A}\"",
        "\"\\u{d800}\"",
        "\"\\u{}\"",
        "\"a",
        "\"a\\\"",
        "\"a\nb\"",
        "\"A·\" : Type 1\n\"A·\" = Type 0\n",
        "\\",
        "\n\n",
        "_",
        "A : Type 1
        "A : Type 1 -- a · comment\nA = Type 0\n",
        "A : Type 1 {- a · comment -}\nA = Type 0\n",
        "A : Type 1\nA = Type 0\n-- the · end",
        "A : Type 1\nA = Type 0\n\nf : (X : Type 0) → (X → X → X) → X → X\nf = λ X g x. g (g x x) (g x x)\n\n\
        "a : Type 1\na = Type 0\n{- {- -}\nb : Type 1\nb = Type 0\n-- -}\nc : Type 1\nc = a\n";
        "A : Type 1\nA = Type 0\n·",
        "A : Type 1\nA =·Type 0\n",
        "A : Type 1\n{- hidden -·}\nA = Type 0\n{- -}\n",
        "A : Type 1·\nA = Type 0\n",
        "A : Ty·pe 1\nA = Type 0\n",
        "A :· Type 1\nA = Type 0\n",
        "a b",
        "a chain of 800 pairs: {large} nodes walked; one of 100: {small}; wanted more than none, and about eight times as many"
        "A → A → Type 0"
        "a--b",
        "a-b",
        "a@1",
        "a\\b",
        "ambiguous bare name"
        "ap : (Type 0 → Type 0 → Type 0) → Type 0 → Type 0\nap = λ rec x. rec x x\nR : Type 1\nR = {sys : Type 0 → Type 0; y : (A : Type 0) → sys A}\n",
        "assumed (a type with no body): a, b; installed on trust (not checked in this session): none; native extensions: none; definitions computed natively on literals: none; items in whose check an extension answered (for which definitions; literals of which types): none"
        "assumed (a type with no body): none; installed on trust (not checked in this session): t; native extensions: nat, list; definitions computed natively on literals: add; items in whose check an extension answered (for which definitions; literals of which types): x (add; none), y (none; ℕ, L)"
        "axiom : Type 1\naxiom = Type 0\n",
        "axiom a : Type 1\na = Type 0\n",
        "axiom a = Type 0\n",
        "axiom sealed a : Type 1\n",
        "A· : Type 1\nA· = Type 0\n",
        "b-",
        "bad",
        "box",
        "cap",
        "checking `add two two ⇐ ℕ` unfolds nothing: {four:?}"
        "checking this built more values than the checker can address (one of its value tables would pass 1000 rows — 5 MiB of values, after 77 steps): no memory budget admits a computation this large; it has to compute less"
        "checking this made more things than the checker can tell apart (one of its lists would pass 4294967295 entries): no memory budget admits a computation this large; it has to compute less"
        "coe",
        "com",
        "Core.Path.refl",
        "data \"\\u{22}\" : Type 0 where\n  \"\" : \"\\u{22}\"\n  \"\\u{a}\" : \"\\u{22}\" → \"\\u{22}\"\n",
        "data _ : Type 0 where\n\n",
        "data D (x@1 : D1) : Type 0 where",
        "data D : Type 0 where\n  \"07\" : D\n\nd : D\nd = D.\"07\"\n".to_string(),
        "data D : Type 0 where\n  c : D\n  c : D\n  p : (i : 𝕀) → D [i = 0 ↦ c | i = 1 ↦ c]\n",
        "data D : Type 1 | E : (A : Type 0) → A → Type 1 where\n  c : (D : Type 0) → (x : D) → E D x\n  d : (D : Type 0) → D@1\n",
        "data List {α} (A : Type α) : Type α where
        "data P {} : Type 0 where\n  p : P\n",
        "data X { -a } : Type 0 where\n\nhidden : Type 1\nhidden = Type 0\n\ndata Y { b- } : Type 0 where\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nt : (ℕ → ℕ) → ℕ\nt = λ f. f{}\n",
        "data",
        "deep recursion: checking this needs more than the 1024 MiB of stack the checker runs with — the terms or values involved are nested deeper than it can follow (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)"
        "elim",
        "every loaded item counted as trusted"
        "Ext",
        "f (g (h (…) b) c) {A = List (Vec n)} [x ↦ (y z)]"
        "f : (A : Type 0) → (a : A) → Ext (i. A) [i = 0 ↦ a | 1 = i ↦ a]\nf = λ A a. let p : Ext (i. A) [i = 0 ↦ a | 1 = i ↦ a] = ⟨i⟩ a in p\n",
        "f : (A : Type 0) → A → A → A\nf = λ A a b. a\n\n\
        "f : (A : Type 0) → A → A\nf = λ A \"‹…›\". \"‹…›\"\n",
        "f : (axiom : Type 0) → Type 0\nf = λ x. x\n",
        "f \"((((\" «a(b» (g (h (…)))"
        "f {\"-a\" \"b-\"} : Type 1\nf = Type 0\n\ng : Type 1\ng = f {0, 0}\n",
        "f {\"-a\"} : let \"-} : (Type 7) -- \" : Type 1 = Type 0 in Type 1\nf = Type 0\n",
        "f {\"0\"} : Type (\"0\" + 1)\nf = Type \"0\"\n\ng : Type 2\ng = f {1}\n",
        "f {\"a\\u{22}} : (Pi _ (Type 1) (Type 1)) --\"} : (b : Type 0) → Type 1\nf = λ b. Type 0\n",
        "f {\"a\\u{22}} : (Pi _ (Type 1) (Type 1))\\u{a}-- \"} : (b : Type 0) → Type 1\nf = λ b. Type 0\n",
        "fcoe",
        "gap = (x : Type 0) × Type 0 × (x → x)",
        "hcom",
        "i0",
        "id {α} : (A : Type α) → A → A
        "in",
        "in_s",
        "inLet = let P : Type 2 = (x : Type 1) × x in Type 0",
        "is-prop",
        "is-prop?no",
        "let",
        "let",
        "mentionsDef = (x' : Type 1) × (x → x')",
        "Nat → Nat → Nat"
        "nested = (x : (x : Type 0) × x) × (x' : Type 0 × Type 0) × (x.0 → x'.1)",
        "nothing was admitted but what is built in"
        "one = {0 : Type 0}",
        "out_s",
        "outer = λ x. (x' : Type 1) × (x → x') × Type 1",
        "P : Type 0 → Type 0\nP = λ A. A\n\n\
        "p @ 1",
        "p @1",
        "p@ 1",
        "p@1@1",
        "p@i",
        "p@₁",
        "p@𝟏",
        "past the end of a line is its end"
        "Path \"\" A A",
        "Path \"_\" A A",
        "Path A \"\" \"\"",
        "Path",
        "PathP (i. \"\") A A",
        "PathP",
        "plain .antt is the surface language's"
        "Pointed : Type 1
        "p{- -}@1",
        "R : Type 1\nR = {\"1\" : Type 0; \"01\" : Type 0; z : \"1\"}\n",
        "R : Type 1\nR = {\"\" : Type 0; \"\\u{200b}\" : \"\"; \"\\u{a}\" : \"\"}\n\nw : (r : R) → r.\"\"\nw = λ r. r.\"\\u{a}\"\n",
        "R : Type 2\nR = {f : Type 1}\nr : R\nr = record {f = Type 0}\nx : Type 1\nx = r.f {0}\n",
        "r.\"f\"@1",
        "r.f.f {0}",
        "r.f@1",
        "record _ : Type 0 where\n\n",
        "record R { -a } : Type 0 where\n\nhidden : Type 1\nhidden = Type 0\n\nrecord S { b- } : Type 0 where\n",
        "record R { -a- } : Type 0 where\n",
        "record R {} : Type 0 where\n",
        "record R@1 : Type 0 where",
        "record",
        "SEALED-LOAD: {sent} texts sent as bytes, {at_a_seal} of them refused at a sealed constant"
        "Sg : Type 1\nSg = Type 0\nand {α} : Type (α + 1)\nand = Type α\nk : Type 1\nk = Sg\nj : Type 3\nj = and {2}\n",
        "signed = {+0 : Type 0; +1 : Type 0}",
        "skipped = {0 : Type 0; 2 : Type 0}",
        "stopped after copying or re-reading 16000 parts of very large terms (the arguments and projections on one head, the dimensions or faces of one extension type, the definitions of one chain in which each unfolds to the next, the fields or parameters of one record or data type, the levels of one reference), work that steps do not count (an evaluation that never ends also stops here, and a larger limit will not help it). 32 are allowed for each step of the step limit (500 steps a task, where the default is 50000000)"
        "stopped after copying or re-reading 1600000000 parts of very large terms (the arguments and projections on one head, the dimensions or faces of one extension type, the definitions of one chain in which each unfolds to the next, the fields or parameters of one record or data type, the levels of one reference), work that steps do not count (an evaluation that never ends also stops here, and a larger limit will not help it). 32 are allowed for each step of the step limit (50000000 steps a task, the default)"
        "stopped at the step limit (500 steps a task, where the default is 50000000)"
        "stopped at the step limit (500 steps a task, where the default is 50000000): it had taken only 100 steps, and one operation alone was charged more than the 400 left. A higher limit helps only if it covers that charge; some charges pass every limit (antt's docs/slow-checks.md, \"One charge too large\")"
        "stopped at the step limit (50000000 steps a task, the default)"
        "stopped; `--step-limit N` sets the step limit"
        "Sub",
        "suc zero zero",
        "swapped = {1 : Type 0; 0 : Type 0}",
        "t : (x x : D1) → D1\nt = λ x x. f (x@1) )",
        "t : (x x : D1) → Type 0\nt = λ x x. {a : f x@1 b : D1}",
        "t : (x y@1 z : D1) → D1\nt = λ x y z. x",
        "t : (x@1 : D1) → D1\nt = λ x. x",
        "t : (x@1 y z : D1) → D1\nt = λ x y z. x",
        "t : D1 → D1\nt = elim D1@1 {0} (λ x. D1) D1.c",
        "t : D1 → D1\nt = λ x@1. c",
        "t : D1\nt = λ. c",
        "t : Type 0\nt = {x@1 : D1}",
        "t : 𝕀 → D1\nt = λ (i@1 : 𝕀). D1.c",
        "taken",
        "tcoe",
        "the body reads otherwise:\n{listing}"
        "the body reads otherwise:\n{listing}"
        "the field's type reads otherwise:\n{listing}"
        "the field's type reads otherwise:\n{listing}"
        "the header no longer decides the file type"
        "the operating system would not commit more memory to the session's term arena (the system's commit limit under strict overcommit accounting, or a memory limit on the process), so what was being elaborated or checked is refused — free memory on the machine or raise the limit, then re-run"
        "the process could not allocate more memory (one of the checker's tables had grown to 3 MiB when its growth was refused): the process's address-space or memory limit is reached — raise that limit (ulimit -v, the container's memory cap); if none is set, the computation is too large for this machine"
        "the process could not allocate more memory (one of the checker's tables had grown to under 1 MiB when its growth was refused): the process's address-space or memory limit is reached — raise that limit (ulimit -v, the container's memory cap); if none is set, the computation is too large for this machine"
        "the session's term arena is full: its table of term nodes has no room for more in the 8 entries reserved for it, so what was being elaborated or checked is refused — re-run with the `antt` command's `--arena-nodes N` set well above this session's N, 65536: the command sizes every table of the arena from N (N reserves address space, not memory). A library caller: a larger `ArenaCapacity` in `Limits::arena`, by `with_nodes(N)` or by the field that sizes this table"
        "the sort is not a definition"
        "the task's values outgrew the memory limit (300MiB per task; the default is 8GiB): if the computation is genuinely this large, raise the limit; usually it unfolds much further than was meant"
        "the task's values outgrew the memory limit (8GiB per task, the default): if the computation is genuinely this large, raise the limit; usually it unfolds much further than was meant"
        "the task's values outgrew the memory limit (under 1MiB per task; the default is 8GiB): if the computation is genuinely this large, raise the limit; usually it unfolds much further than was meant"
        "the text form unfolded the shared node (if this fails, the printer now writes sharing — good; delete this half)"
        "the type reads otherwise:\n{listing}"
        "the",
        "this run has built and dropped as many temporary terms as the checker can number (2147483648 in one session; a number is never used twice, and threads that work at once lose some), so this is refused, and so is whatever it elaborates or checks next — split the library (its dependencies load into the same session); a session that is kept for long (by a Rust caller) has to be started again"
        "this session has built as many terms as the checker can address (4294967295 entries in one of its term tables), so what was being elaborated or checked is refused — split the library (its dependencies load into the same session) rather than retry"
        "threeDeep = (x : Type 0) × (x' : x → Type 0) × ((a : x) → x' a)",
        "Type (α + 2)"
        "Type 1 × Type 1"
        "Type",
        "Type",
        "use : (A : Type 0) → (a : A) → (Ext (sys. A) [sys = 0 ↦ a]) → 𝕀 → A\nuse = λ A a e (k : 𝕀). e @ k\n",
        "V",
        "vin",
        "vproj",
        "where",
        "x {} : Type 1\nx = Type 0\n",
        "x'",
        "x.\\",
        "x.a\\b",
        "x?",
        "zero zero",
        "{",
        "{- a block comment
        "{- a · header -}\nA : Type 1\nA = Type 0\n",
        "{-",
        "{ambiguous}"
        "{arena}"
        "{before}t : (D1 : D2) → (D1 : D2) → D1@2\nt = λ D1 D1. D1@2.c\n"
        "{err:?}"
        "{err}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{labels}"
        "{levels}"
        "{listing}"
        "{listing}"
        "{listing}"
        "{listing}"
        "{listing}"
        "{listing}"
        "{listing}"
        "{listing}"
        "{listing}"
        "{memory_shown}"
        "{memory}"
        "{msg}"
        "{msg}"
        "{of_the_text}"
        "{pf:?}"
        "{printed}"
        "{printed}"
        "{printed}"
        "{refusal}"
        "{reprinted}"
        "{reprinted}"
        "{said}"
        "{said}"
        "{said}"
        "{sent} texts sent, {at_a_seal} refused at a sealed constant: have the fixtures moved?"
        "{shown}"
        "{shown}\n{arena}"
        "{text:.200}"
        "{text:.200}"
        "{text}"
        "{text}"
        "{toks:?}"
        "{toks:?}"
        "{toks:?}"
        "{TRUSTED}
        "{unbound}"
        "{what}: data declarations"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "}",
        "·",
        "·\nA : Type 1\nA = Type 0\n",
        "·A : Type 1\n",
        "α",
        "λ A. (x : A) × ((y : A) → Path A y x)"
        "λ p .\n  p",
        "λ p .p",
        "λ p. p",
        "λ p.(p)",
        "λ p..",
        "λ p.?",
        "λ p.[]",
        "λ p.\n  p",
        "λ p.{- c -} p",
        "λ p.{--}p",
        "λ p.{a : N}",
        "λ p.λ r. r",
        "λ",
        "‹…›",
        "ℕ → ℕ → ℕ"
        "ℕ", "Even", "Pair", "S¹", "Vec", "add", "two", "four", "EqN", "pf", "swap",
        "→",
        "≡-refl",
        "◌×◌",
        "𝔽",
        "𝕀",
        &[item("add"), item("two"), item("four")],
        &all_of(&[(0, 0), (1, 11), (2, 12)]),
        &bytes,
        &Default::default(),
        &dup,
        &four,
        &item_refs(&whole),
        &item_refs(s),
        &line[name.len() + 3..]
        &mut body,
        &|_| None,
        &|x| s.data_sig(x).cloned(),
        &|x| whole.data_sig(x).cloned(),
        '\r',
        '\t',
        '\t',
        '\u{1B}',
        '\u{1D173}',
        '\u{1D173}',
        '\u{200A}',
        '\u{200B}',
        '\u{2028}',
        '\u{202E}',
        '\u{2800}',
        '\u{2800}',
        '\u{378}',
        '\u{378}',
        '\u{5D0}',
        '\u{5D0}',
        '\u{A0}',
        '\u{A0}',
        '\u{E000}',
        '\u{E000}',
        '\u{E0080}',
        '\u{FE0F}',
        '\u{FFFF}',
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
        ("  bad : Type 0\n", (1, 3), (2, 5)),
        ("  ℕ : Type 1\nA : Type 1\nA = Type 0\n", (1, 3), (2, 5)),
        ("", "\"\""),
        ("((ℕ)).zero", "ℕ.zero"),
        ("(ℕ).suc zero", "ℕ.suc zero"),
        ("(ℕ).zero", "ℕ.zero"),
        ("[⊤ ↦ a | ]", 21),
        ("[⊤ ↦ a | ⊤ ↦ a | ]", 29),
        ("[⊤ ↦ a |]", 20),
        ("\" \"", " "),
        ("\"\"", ""),
        ("\"\\u{0}\"", "\0"),
        ("\"\\u{22}\\u{5c}\"", "\"\\"),
        ("\"\\u{a}\"", "\n"),
        ("\"a\\u{200b}\"", "a\u{200b}"),
        ("a.long.one.x".to_string(), 0)
        ("a\"b", "\"a\\u{22}b\""),
        ("a\nb", "\"a\\u{a}b\""),
        ("Bind", &|x| Tm::Bind(x, v)),
        ("by name: lib.Far.g".to_string(), 0)
        ("CLam", &|x| Tm::CLam(x, v)),
        ("Ext", &|x| Tm::Ext(x, v)),
        ("ExtLam", &|x| Tm::ExtLam(x, v)),
        ("ILam", &|x| Tm::ILam(x, v)),
        ("Lam", &|x| Tm::Lam(x, v)),
        ("Let", &|x| Tm::Let(x, v, v, v)),
        ("lib.A.B.x".to_string(), 1)
        ("Longer.not".to_string(), 0)
        ("MyNat", "Nat"),
        ("Pi", &|x| Tm::Pi(x, v, v)),
        ("record R : Type 0 where\n  x : B\n  p : IsN x@1", None),
        ("ResourceLimit", said.as_str())
        ("ResourceLimit", said.as_str())
        ("t : (N : B) → IsN N@1.zero\nt = λ N. isn", None),
        ("t : (N : B) → N@1\nt = λ N. zero", None),
        ("t : (r : {f : N}) → (r : B) → N\nt = λ r r. r@1.f", None),
        ("t : (x : B) → (x : B) → IsN x@2\nt = λ x x. isn", None),
        ("t : (x : B) → (x : N) → IsN x → B\nt = λ x x p. x@1", None),
        ("t : (x : B) → (x : N) → IsN x → N\nt = λ x x p. x@2", None),
        ("t : (x : B) → B\nt = λ x. x@0", Some(FrontErrorKind::Parse)),
        ("t : (x : B) → IsN x@1\nt = λ x. isn", None),
        ("t : (x@1 : B) → B\nt = λ x. x", Some(FrontErrorKind::Parse)),
        ("t : (zero : B) → IsN zero@1\nt = λ zero. isn", None),
        ("t : (𝟏 : N) → (𝟏 : B) → N\nt = λ 𝟏 𝟏. 𝟏@1", None),
        ("t : B → B\nt = λ _. _@1", Some(FrontErrorKind::UnboundName)),
        ("t : B → B\nt = λ x@1. tt", Some(FrontErrorKind::Parse)),
        ("t : IsN x\nt = let x : B = tt in the (IsN x@1) isn", None),
        ("t : N\nt = N@1.zero", Some(FrontErrorKind::UnboundName)),
        ("t : N\nt = zero@1 zero", Some(FrontErrorKind::UnboundName)),
        ("t : N\nt = zero@1", Some(FrontErrorKind::UnboundName)),
        ("t : Type 0\nt = {x : B; p : IsN x@1}", None),
        ("t : Type 0\nt = {x@1 : B}", Some(FrontErrorKind::Parse)),
        ("t@1 : B\nt = tt", Some(FrontErrorKind::Parse)),
        ("whole: lib.Low.not".to_string(), 2)
        ("{- a -} b", Some(7)),
        ("{- never closed\nA : Type 1\nA = Type 0\n", (1, 1), (0, 1)),
        ("{- {- -} -} b", Some(11)),
        ("{- {- -}", None),
        ("{- ℕ {- ℕ -} ℕ -}-}", Some(23)),
        ("{-", None),
        ("{--}", Some(4)),
        ("{-\n?0", 8),
        ("{-{--}-}", Some(8)),
        ("{-{-}-}", None),
        ("{-}", None),
        ("{-}\n a", 7),
        ("{-}\n.", 9),
        ("{-}\n\"a", 7),
        ("{-}\na", 9),
        ("{0}", invalid),
        ("{κ}", FrontErrorKind::UnboundName),
        ("{ℓ + 1}", invalid),
        ("{ℓ ⊔ 1}", invalid),
        ("{ℓ, ℓ}", invalid),
        ("λ ( : 𝕀) A. A", 9),
        ("λ ( : 𝕀). Type 0", 9),
        ("λ A ( : 𝔽). A", 11),
        ("λ A ( : 𝕀). A", 11),
        ("λ A (). A", 10),
        ("λ A (i : 𝕀) ( : 𝕀). A", 19),
        ("λ ℕ. (ℕ@1).zero", "λ ℕ. ℕ@1.zero"),
        ("ℕ", "A-name-that-is-longer-than-the-whole"),
        ("ℕ", "N"),
        ('\r', "carriage return (U+000D)".to_string()),
        ('\r', "carriage return"),
        ('\t', "tab character (U+0009)".to_string()),
        ('\t', "tab"),
        ('\u{0}', "U+0000"),
        ('\u{1680}', "U+1680"),
        ('\u{1B}', "U+001B"),
        ('\u{1}', "control character U+0001".to_string()),
        ('\u{200A}', "U+200A"),
        ('\u{2028}', "U+2028"),
        ('\u{202e}', "format control U+202E".to_string()),
        ('\u{2800}', "blank character U+2800".to_string()),
        ('\u{3000}', "U+3000"),
        ('\u{34f}', "invisible character U+034F".to_string()),
        ('\u{5d0}', "right-to-left character U+05D0".to_string()),
        ('\u{85}', "U+0085"),
        ('\u{A0}', "U+00A0"),
        ('\u{a0}', "whitespace character U+00A0".to_string()),
        ('\u{e000}', "private-use code point U+E000".to_string()),
        ('\u{feff}', "byte-order mark (U+FEFF)".to_string()),
        (arity, ErrorKind::LevelArity),
        (at("Type 01"), "the number 01 begins with a zero"),
        (bang, true, times, false),
        (Blank, &[0x2800, 0xFFFC, 0x13441, 0x13442, 0x16FE4, 0x1D159]),
        (bytes, layout(&back, None, None))
        (Closed, 10),
        (ClosedOverAWideType, 10),
        (ClosedPairs, 10),
        (ClosedRecords, 10),
        (cons, false, cons, true),
        (cons, false, op("∇◌", Some((r, 5))), false),
        (cons, false, op("◌‡", Some((r, 5))), false),
        (cons, false, snoc, false),
        (cons, true, cons, false),
        (crate::ide::analyze(src, &pool, antt_terms::StackBudget::UNLIMITED, &opened)
        (defs.filter(|d| ["a", "b", "c", "d", "e"].contains(&&*d.name)))
        (ds[0].kind.as_str(), ds[0].message.as_str()),
        (ds[0].kind.as_str(), ds[0].message.as_str()),
        (equals, false, equals, false),
        (equals, true, equals, false),
        (g.terms()).add(Tm::Con(ConRef { data, con }, g.terms().args(args)))
        (gd, kd)
        (hole, ErrorKind::MetaInKernel),
        (home.ways_to(name, Some(module.len() as u32 + 1)).iter())
        (in_rec, ErrorKind::LevelArity),
        (in_sig, ErrorKind::LevelArity),
        (level(1), level(0))
        (level(1), ts.add(Tm::RecTy(fields)), sig)
        (level(1), ts.add(Tm::RecTy(outer)))
        (level(1), ts.add(Tm::RecTy(outer)))
        (not, false, not, false),
        (not, false, plus, true),
        (of_the_text.message).ends_with("; `--step-limit N` sets the step limit"),
        (op("∇◌", Some((r, 5))), false, cons, false),
        (op("◌⟨◌⟩◌", Some((l, 6))), true, plus, true),
        (Open, 80),
        (OpenAndUsesItsOwnBinder, 80),
        (OpenOverFortyAndUsesItsOwnBinder, 80),
        (OpenOverFortyVariables, 80),
        (OpenPairs, 80),
        (OpenRecords, 80),
        (own, left, right)
        (plus, false, not, false),
        (plus, false, op("◌⟨◌⟩◌", Some((l, 6))), false),
        (plus, false, plus, false),
        (plus, false, root, true),
        (plus, false, times, true),
        (plus, true, bang, true),
        (plus, true, minus, true),
        (plus, true, not, false),
        (plus, true, op("◌⟨◌⟩◌", Some((l, 6))), true),
        (plus, true, plus, true),
        (plus, true, root, true),
        (plus, true, times, true),
        (plus, true, unranked, false),
        (root, false, plus, false),
        (Session::on_globals(other).load_items_trusted(&b, "", grant())).expect("its name is free");
        (snoc, true, cons, false),
        (snoc, true, op("∇◌", Some((l, 5))), false),
        (text, past)
        (times, false, plus, false),
        (times, true, closed, true),
        (times, true, plus, false),
        (ty, body)
        (ty, body)
        (ty, body)
        (ty, body)
        (ty, body)
        (ty, body)
        (under.ways_to(name, Some(module.len() as u32 + 1)).iter())
        (unranked, false, closed, true),
        (unranked, true, times, false),
        (written.text(name).into_owned(), past)
        )
        )
        )
        )
        )
        )
        ) && said.ends_with("so raise that limit and run them again)"),
        )) && fixed.contains("antt check --arena-nodes N")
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
        + "data Vec (A : Type 0) : (n : ℕ) → Type 0 where
        ..antt_terms::syntax::ArenaCapacity::SMALL
        ..Default::default()
        ..Default::default()
        ..Default::default()
        ..home.clone()
        ..TrustReport::default()
        .chain(users.map(Segment::User))
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .defs()
        .enumerate()
        .err()
        .err()
        .err()
        .expect("a proof variable is no term");
        .expect("a thread")
        .expect("a thread")
        .expect("a thread")
        .expect("admitted");
        .expect("checks against the trusted items");
        .expect("dropped without overflowing the thread");
        .expect("encodable")
        .expect("encodable");
        .expect("encodable");
        .expect("freed without overflowing the thread");
        .expect("n is listed");
        .expect("no panic")
        .expect("printable");
        .expect("R, r");
        .expect("read, refused and freed without overflowing the thread");
        .expect("refused without overflowing");
        .expect("refused without overflowing");
        .expect("refused");
        .expect("the bytes load");
        .expect("the thread ended normally: no stack overflow");
        .expect("the well-formed hand-made body loads");
        .expect("unbound");
        .expect_err("a again");
        .expect_err("b without a");
        .expect_err("no listing");
        .expect_err("refused");
        .filter_map(|(i, d)| Some((i, d?)))
        .filter_map(|i| match i {
        .find_map(|l| l.strip_prefix("n = "))
        .flatten()
        .flatten()
        .globals()
        .into_iter()
        .items()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .join()
        .join()
        .join()
        .join()
        .join()
        .join()
        .join()
        .join()
        .join()
        .lines()
        .load(more)
        .load_items(&bytes, "", &Pool::new(0), Schedule::Fifo)
        .load_items(&bytes, "", &Pool::new(0), Schedule::Fifo)
        .load_items_trusted(
        .map(Segment::Made)
        .map(|(t, _)| t)
        .map(|e| e.path())
        .map(|h| h.expect("held"))
        .map(|it| match *it {
        .map(|start| &*start.text)
        .map(|t| (t.span.start, t.span.end))
        .map(|way| way.text("lib.A.B.x").into_owned())
        .records()
        .records()
        .spawn(move || drop(t))
        .spawn(move || {
        .spawn(move || {
        .spawn(|| {
        .spawn(|| {
        .spawn(|| {
        .spawn(|| {
        .spawn(|| {
        .stack_size(4 << 30)
        .stack_size(STACK)
        .stack_size(STACK)
        .stack_size(STACK)
        .stack_size(STACK)
        .stack_size(STACK)
        .stack_size(STACK)
        .stack_size(STACK)
        .to("lib.Low.not")
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap_or_else(|e| panic!("{e}"));
        .ways
        .zip(gb.records().iter().flatten())
        .zip(gt.records().iter().flatten())
        // (`D` has an id of its own: the one that the refused body's had is spent)
        // (`second` stands under as many binders more than `first` as the link's `stride`)
        // (A : Type 0) → A → A → A
        // (a session takes a definition with no body only if it is told which: here, the text's axioms)
        // (a word after a dot is kept as it is written, and one that only begins with digits is no number)
        // (A → A → A): under A: A is Ix0; inside Pi binders shift
        // (F : Type 0) → F → F → F, and λ F i i. (the inner `i`)
        // (forty variables applied to one another, the first of them at index `from + 39`)
        // (it answered, or failed in words of its own)
        // (no number is proposed that is itself too large)
        // (nobody is waiting any more if this comes after the five minutes)
        // (nor where the name is changed in one of two equal parts)
        // (the builtin prints by its full name, QUOTED — `print_all` writes text that loads back
        // (the span is the whole token's, and ends on a character boundary)
        // (with its mark it is one token)
        // 64 independent lemmas each holding by computing 32 + 32 in unary: far more than a
        // `_` has at most one binding
        // `mentions` — work lists now): as a parameter type, an index type, and inside
        // a binder spelled like the printer's mark
        // a closed operand always; one of which a fixity is not known, never
        // a definition use, a numeral
        // a file that does not even lex still yields the comment and a diagnostic, no panic
        // a label, a field of a declared record, a let, a dimension
        // a level list that was a whole comment
        // a level parameter spelled like a level
        // a mark is written in one way
        // a marked name is colored as what it means, the whole token
        // a path constructor's boundary face
        // a prefix or a postfix operand has to bind tighter
        // a projection from what the marked name means
        // a sort and a constructor past a local; a constructor with its fields; by its sort
        // a stand-in in it (a reference to something no session holds is written as it is)
        // also where a top-level item is named `_`
        // an item that lost its own level list
        // an opener uses up its two characters, at any depth
        // an own sort, with the declaration's level parameters
        // and they are kept: a second wide load starts no more than the size allows
        // as tight, and they associate otherwise or not at all
        // as tight: on the side to which both associate, and there alone
        // at least one thread is earned after 100 µs of checking on any machine; how many of
        // body: λ A g x. g (g x x) (g x x)
        // format; the binder is still renamed apart from the name's head segment)
        // go to definition: `zero` in one's body → its constructor line; `one` in bad → its signature
        // headed by a definition the spine is a kernel `App` chain, which the kernel's signature
        // hover: a definition's and a constructor's declared types, also at the declaration itself
        // it is how the whole message begins, and the message goes on
        // labels that are one number and two names
        // level lists that once opened and closed a comment around `hidden`
        // more than there are; the wrong one
        // names that only an escape can spell: a level that once closed its quotes and stated another
        // not told to: refused whole, by name
        // on two helper threads, as the language server analyzes (the answers do not depend on
        // past the item stands no sort; nor a constructor to be applied
        // places at both ends and between: infix
        // scan and derivation meet when the declaration is prepared (`vars_below`, `rescope`,
        // than its size
        // the built-in past a definition of its name, and with level arguments
        // the built-in stands past an ITEM of its name, and past nothing else; `Prim@k` is never the module;
        // the clause head refers to its definition; `elim X {…}` colors X itself, not the node
        // the comment closed from inside a quoted binder, which went on to state another type
        // the comment, the keyword, the sort at its declaration and at a use, a constructor use,
        // the error: `one one`, with the kernel's kind
        // the four depends on how fast this machine checks, never more than the pool's size
        // the last character boundary at or before the offset, within the text
        // the listing reads the same bytes standalone: an error, never a hang, and never a listing with
        // the name: the editor's one key for a constructor (docs/tooling.md; unlike the printer,
        // the pool; parallel_oracle.rs holds the whole corpus to that)
        // the same text without the character is in order, or at least is not refused for one
        // the session is usable: nothing is left prepared, and the arena's segment is closed
        // there, too, block comments nest: one comment token, to the outer `-}`
        // thread's price of checking in any build, so the pool must start helpers — and no more
        // tighter, on either side; looser, on neither
        // tokens never overlap, whatever the text: half-typed comments, `--` inside names, CRLF
        // told to take it
        // told to take others, or more: refused whole as well
        // type, with a comment or a line end after it; the empty name; what no text may hold
        // under a prefix operator, and under a postfix one
        // what ends the digits; a digit that is none of the ten is a name's character
        // what the printer writes for a label `_` that is meant (the kernel's API alone makes one) is refused,
        // whatever the session's names are, and a dotted name is not a plain identifier of the
        // where no marked name may stand
        // which qualifies only where the bare name would be ambiguous)
        // λ A _ _. (the outer `_`: index 1)
        // — a constructor ALWAYS named by its sort, `X.c`, whether or not another sort shares
        // … also where it has the very fixity of the operator around it, and stands on the side to which that one associates
        /// `(y : Y) → (z : Type 0) → z → Y`, which uses a binder of its own, from a variable of the context
        /// `(y : Y) → Y` from `Type 0`
        /// `(y : Y) → Y` from a variable of the context
        /// `Y × Y` from `Type 0`
        /// `Y × Y` from a variable of the context
        /// `{a : Y; b : Y}` from `Type 0`
        /// `{a : Y; b : Y}` from a variable of the context
        /// both of those
        /// from a closed type in which forty variables are in use at once
        /// from forty variables of the context
        0x1161, 0x17B3, 0x17B6, 0x2010, 0x2027, 0x2030, 0x2070, 0x27FF, 0x2801, 0x3163, 0x3165,
        0x7E, 0xAC, 0xAE, 0x34E, 0x350, 0x377, 0x37A, 0x5BD, 0x606, 0x6F0, 0x2135, 0x2138, 0x115E,
        0xFDCF, 0xFE10, 0xFFA1, 0xFFFD, 0x1BC9F, 0x1D158, 0x1D15A, 0x1D172, 0x1D17B, 0x323AF,
        7,
        [
        [
        ["", "{", "(", "[", "x ", "{x ", ": "],
        ["", "}", ")", "]", " x", " x}", " :", " @ 0"],
        ["a :", "a =", "c :", "c ="].map(|line| src.find(line).unwrap())
        ["B", "@{g}", "g.@where.h", "g.@unfolding", "g", "gh"]
        ["B.z", "Q.B.z", "a.long.one.z"]
        ["gh"]
        ["not", "Abc.not", "Zed.not", "Longer.not", "a.b.not"]
        ["Prim.Equiv"]
        ["x", "B.x", "Q.B.x", "a.long.one.x"]
        [0, 1, 12, u32::MAX].map(|k| [Shared(k), Call(k), Form(k), Passing(k), Again(k)]);
        [item] => item,
        ]
        ] {
        ] {
        ] {
        ] {
        ] {
        ]),
        ]),
        ]),
        ]),
        ],
        _ => load
        _ => panic!("{name} names one item"),
        a.diagnostics()
        after: 7,
        alone
        ambiguous.contains("write it by its sort: `D1@2.c` or `D2.c`"),
        antt_terms::globals::DataName::Record(r) => g.record_hash(r),
        antt_terms::globals::DataName::Sort(s) => g.data_hash(s.data),
        antt_terms::record::RecordSig {
        antt_terms::record::RecordSig {
        antt_terms::record::RecordSig {
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::trust::TrustedAdmission::granted_by_the_user(),
        antt_terms::trust::TrustedAdmission::granted_by_the_user(),
        antt_terms::with_large_stack(move |stack| {
        apply(g, x, 1, &[l, r])
        arena
        arena.starts_with(&full) && arena.contains("take no `--arena-nodes`"),
        ArenaTable::Args => {
        ArenaTable::Args,
        ArenaTable::Fields => "table of record fields",
        ArenaTable::Fields,
        ArenaTable::LevelArgs => "table of level arguments",
        ArenaTable::LevelArgs,
        ArenaTable::LevelAtoms => "table of universe-level data",
        ArenaTable::LevelAtoms,
        ArenaTable::Levels => "table of universe levels",
        ArenaTable::Levels,
        ArenaTable::LiteralBytes => "table of literal bytes",
        ArenaTable::LiteralBytes,
        ArenaTable::Literals => "table of literals",
        ArenaTable::Literals,
        ArenaTable::NameBytes => "table of name bytes",
        ArenaTable::NameBytes,
        ArenaTable::Names => "table of binder and field names",
        ArenaTable::Names,
        ArenaTable::Nodes => "table of term nodes",
        ArenaTable::Nodes,
        asked = all;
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
        assert!(
        assert!(!e.at_a_limit, "{e}");
        assert!(!is_forbidden(c) && forbidden(c).is_none(), "U+{code:04X}");
        assert!(!is_text_name(number), "{number}");
        assert!(!listing.is_empty() || first.items().is_empty());
        assert!(!said(text).contains("marked name"), "{text}");
        assert!((plain.globals().trust_report()).is_clean_under::<judged::Decides>());
        assert!(a.hover(at("-- naturals", 0)).is_none());
        assert!(all > 20 && (asked == 0 || asked == all), "{asked}, {all}");
        assert!(char::from_u32(first).is_some() && char::from_u32(last).is_some());
        assert!(closed.takes_bare(Place::Between, operand), "{operand:?}");
        assert!(crate::session::print_def(s.globals(), loaded.admitted[1], small).is_err());
        assert!(e.message.contains("at byte"), "{what}: {e}");
        assert!(e.message.contains("at byte"), "{what}: {e}");
        assert!(e.message.contains("the step limit"), "{e}");
        assert!(first <= last, "U+{first:04X}..U+{last:04X}");
        assert!(is_text_name(plain) && text_name(plain) == plain, "{plain}");
        assert!(ite.takes_bare(Place::Between, operand), "{operand:?}");
        assert!(listing.contains(line), "{listing}");
        assert!(listing.contains(name), "{name} missing from:\n{listing}");
        assert!(made > 20 && made == late.kept() && made == early.kept());
        assert!(message.contains(says), "{message}");
        assert!(message.contains(states), "{text}: {message}");
        assert!(msg.contains("omit the braces"), "{src:?}: {msg}");
        assert!(msg.contains(said), "{src}: {msg}");
        assert!(name.starts_with(module));
        assert!(nodes.len() > 20, "{}", nodes.len());
        assert!(plain.items().is_empty() && plain.globals().lookup("A").is_none());
        assert!(pool.started() <= 4);
        assert!(prints.insert(printed));
        assert!(r.is_err(), "{head}…: {r:?}");
        assert!(r.is_ok(), "a flipped byte at {at} panicked the loader");
        assert!(s.globals().data(d).is_none(), "{what}");
        assert!(s.items().is_empty(), "{src:?} admitted something");
        assert!(s.items().is_empty(), "{what}");
        assert!(s.print_all(all).unwrap().ends_with("deep = zero\n\n"));
        assert!(s.print_data(loaded.datas[0], small).unwrap().is_some());
        assert!(s.print_data(loaded.datas[1], small).is_err());
        assert!(s.print_record(loaded.records[0], small).is_err());
        assert!(s.type_of("deep", small).is_err_and(stack_limit));
        assert!(said.starts_with(&begins), "{said}");
        assert!(segments(&printed).eq(name.iter().copied()), "{printed}");
        assert!(segments(&printed).rev().eq(name.iter().copied().rev()));
        assert!(segments(text).eq([Segment::User(text)]), "{text}");
        assert!(t.trace.reads.is_empty());
        assert!(text.contains(printed), "{text}");
        assert!(told, "{text}: {message}");
        assert!(w[0].1 < w[1].0, "out of order at U+{:04X}", w[1].0);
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
        assert_eq!(&bytes[..4], crate::binary::MAGIC);
        assert_eq!((read.body_hash(t), read.record_hash(r)), built, "{text}");
        assert_eq!(a.hover(at("(one one", 0) + 1).unwrap().declared, "one : ℕ");
        assert_eq!(a.hover(at("one", 0)).unwrap().declared, "one : ℕ");
        assert_eq!(a.hover(at("zero", 0)).unwrap().declared, "ℕ.zero : ℕ");
        assert_eq!(a.hover(use_at + 5).unwrap().declared, "Bin.zero : Bin");
        assert_eq!(all(early.of(g)), all(late.of(g)));
        assert_eq!(alone, afresh.unwrap());
        assert_eq!(at, toks.len(), "trailing text in {text}");
        assert_eq!(b.diagnostics().len(), 1);
        assert_eq!(b.tokens()[0].kind, TokenKind::Comment);
        assert_eq!(block_comment_end(src, 0), end, "{src:?}");
        assert_eq!(by_check.kind, FrontErrorKind::Kernel(k), "{src}");
        assert_eq!(by_trust.kind, by_check.kind, "{src}");
        assert_eq!(c.admission, Admission::Checked, "{}", c.name);
        assert_eq!(c.level_params, t.level_params);
        assert_eq!(c.mentions, t.mentions);
        assert_eq!(c.mentions, t.mentions, "{}", c.name);
        assert_eq!(c.name, t.name);
        assert_eq!(cons(x), cons(y), "{what}");
        assert_eq!(crate::words::in_words(&refused).to_string(), want);
        assert_eq!(d.admission, expect, "{}", d.name);
        assert_eq!(d.admission, want, "{}", d.name);
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].kind, "ExpectedFunction");
        assert_eq!(e.definition.as_deref(), Some(*refused), "{what}: {e}");
        assert_eq!(e.kind, crate::FrontErrorKind::Parse, "{body}: {e}");
        assert_eq!(e.kind, crate::FrontErrorKind::Parse, "{s}: {e}");
        assert_eq!(e.kind, FrontErrorKind::Kernel(*kind), "{what}: {e}");
        assert_eq!(e.kind, FrontErrorKind::Parse, "{body}: {e}");
        assert_eq!(e.kind, FrontErrorKind::Parse, "{refused}: {e}");
        assert_eq!(e.kind, FrontErrorKind::Parse, "{text}: {e}");
        assert_eq!(e.kind, FrontErrorKind::Parse, "{what}: {e}");
        assert_eq!(e.kind, FrontErrorKind::Parse, "{what}: {e}");
        assert_eq!(e.pos, Some((2, col)), "{body}: {e}");
        assert_eq!(e.pos, Some((2, col)), "{s}: {e}");
        assert_eq!(e.span.map(|s| s.0), src.find('.'), "{body}: {e}");
        assert_eq!(g.body_hash(here), w.body_hash(there), "{name}");
        assert_eq!(g.def(here).expect(name).unfold_rank, number, "{name}");
        assert_eq!(g.iface_hash(here), w.iface_hash(there), "{name}");
        assert_eq!(gc.record_hash(c.id), gt.record_hash(t.id));
        assert_eq!(got, kind, "{text}");
        assert_eq!(hash_term(ts, g, a), hash_term(ts, g, b), "{what}");
        assert_eq!(hashes_of(ga, x), hashes_of(gb, y), "{what}: {}", x.name);
        assert_eq!(hashes_of(gc, c), hashes_of(gt, t), "{}", c.name);
        assert_eq!(held(&s), before, "{what}: something was admitted");
        assert_eq!(installed(&s), before, "{what}: something was admitted");
        assert_eq!(k, FrontErrorKind::Parse, "{src:?}");
        assert_eq!(k, FrontErrorKind::Parse, "{src}");
        assert_eq!(kept.kept(), all);
        assert_eq!(kind(&proj(p)).0, FrontErrorKind::Parse, "{p}");
        assert_eq!(kind(&text(refused)).0, FrontErrorKind::Parse, "{refused}");
        assert_eq!(kind(&w(other)).0, k, "{other}");
        assert_eq!(kind_at(at("(one one", 0) + 1), Some(TokenKind::Definition)); // `one` in bad's body
        assert_eq!(kind_at(at("-- naturals", 0)), Some(TokenKind::Comment));
        assert_eq!(kind_at(at("0", 0)), Some(TokenKind::Number));
        assert_eq!(kind_at(at("data", 0)), Some(TokenKind::Keyword));
        assert_eq!(kind_at(at("one =", 0)), Some(TokenKind::Definition));
        assert_eq!(kind_at(at("suc zero", 0)), Some(TokenKind::Constructor));
        assert_eq!(kind_at(at("ℕ", 0)), Some(TokenKind::DataType));
        assert_eq!(kind_at(at("ℕ", 2)), Some(TokenKind::DataType)); // in `suc : ℕ → ℕ`
        assert_eq!(layout(&back, None, None), layout(&term, None, None));
        assert_eq!(layout(&term, None, None), written);
        assert_eq!(layout_as(Syntax::Surface, &term, None, None), written);
        assert_eq!(lex(&marked), [format!("Marked({name:?}, 1)")], "{marked}");
        assert_eq!(line_col(src, off), map.line_col(floor), "offset {off}");
        assert_eq!(map.line_col(off), map.line_col(floor), "offset {off}");
        assert_eq!(named(a), named(ts.add(form(ts.name("x")))), "{what}");
        assert_eq!(names(&report.assumed), ["h"]);
        assert_eq!(offset_of(src, l, c), Some(off), "offset {off} = {l}:{c}");
        assert_eq!(pair(a, a), pair(a, b), "{what}");
        assert_eq!(pairs, n);
        assert_eq!(pool.started(), 0, "a chain has no parallel slack");
        assert_eq!(report.on_trust.len(), if trusted { 3 } else { 0 });
        assert_eq!(report.on_trust.len(), if trusted { 4 } else { 0 }, "{what}");
        assert_eq!(s.items().len(), before.0.len() + 4, "{what}");
        assert_eq!(s.type_of("P", small).unwrap(), "ℕ → Type 0");
        assert_eq!(s.type_of_name("suc", small).unwrap(), "ℕ → ℕ");
        assert_eq!(spans, [(0, 13), (second, second + 13)]);
        assert_eq!(text_label(number), format!("\"{number}\""));
        assert_eq!(text_label(number), number);
        assert_eq!(text_name(word), format!("\"{word}\""));
        assert_eq!(these(&more, &["a"]).as_ref(), Some(&left));
        assert_eq!(tok(use_at + 4), Some(TokenKind::Constructor)); // inside `.zero`
        assert_eq!(tok(use_at), Some(TokenKind::DataType));
        assert_eq!(x.level_names, y.level_names, "{what}: {}", x.name);
        assert_eq!(x.level_params, y.level_params, "{what}: {}", x.name);
        assert_eq!(x.mentions, y.mentions, "{what}: {}", x.name);
        assert_eq!(x.mentions, y.mentions, "{what}: {}", x.name);
        assert_eq!(x.mentions, y.mentions, "{what}: {}", x.sorts[0].name);
        assert_eq!(x.name, y.name, "{what}");
        assert_eq!(x.name, y.name, "{what}");
        assert_eq!(x.sorts.len(), y.sorts.len(), "{what}");
        assert_eq!(x.sorts[0].name, y.sorts[0].name, "{what}");
        assert_ne!(*a, b, "hash {k}");
        assert_ne!(body(with), body(without), "{with}");
        assert_ne!(named(a), named(b), "{what}");
        assert_same_items(&first, &second, &path.display().to_string());
        assert_same_items(&s, &again, &text);
        assert_same_items(&s, &again, &text);
        assert_same_items(&sender, &trusting, &what);
        assumed: vec!["a".into(), "b".into()],
        assumed: vec![],
        at(
        at(
        at("(r : {\"in\" : Type 0; \"07a\" : Type 0}) → {a : r.in; b : r.07a}"),
        at("lib.A.B.x", &["x", "B", "Q", "a"]),
        at("lib.A.B.x", &["x", "B", "Q"]),
        at("lib.Far.g", &["lib", "g"]),
        at("lib.Low.not", &["not", "Abc", "Zed"]),
        at("lib.Low.not", &all),
        at("{0 : Type 0; 7 : Type 0; 10 : Type 0; 4294967295 : Type 0}"),
        at_a_seal += usize::from(
        b
        b.extend_from_slice(&[2, 1, 0, 0, 0]); // levels: [1], [0] (constant, no summands)
        b.extend_from_slice(item);
        b.push(1); // one item
        b.push(refs.len() as u8);
        b.push(strings.len() as u8);
        bad[at] ^= 0x40;
        beneath: vec!["lib.App.Sub.".into()],
        body("bad : Type 0\nbad = Type 0\n"),
        body("both"),
        body("mixed"),
        body("taken : Type 1\ntaken = Type 0\n"),
        body(&s, "IsContr'"),
        body(read);
        body,
        body_of(&listing, "ap"),
        body_of(&listing, "R"),
        body_of(&listing, "use").ends_with("(eapp e k)))))"),
        bounds.extend(&starts);
        bounds.push(src.len());
        Box::new(opened),
        bytes,
        bytes: 0,
        bytes: 0,
        bytes: Limits::DEFAULT_MAX_BYTES,
        check(text);
        Closed,
        ClosedOverAWideType,
        ClosedPairs,
        ClosedRecords,
        cons.extend((0..paths).map(|k| {
        crate::binary::encode(&g, &[ItemRef::Data(x)], &|_| Some(other.clone())).expect("encodable")
        crate::binary::encode(&g, &[ItemRef::Data(x)], &|_| Some(other.clone())).expect("encodable")
        crate::binary::encode(g, &items, &|_| None).expect("encodable")
        crate::binary::encode(sender.globals(), &items, &|x| sender.data_sig(x).cloned())
        crate::binary::print(&bytes, stack)
        crate::binary::print(&encode_session(&load(&text).unwrap()), stack).unwrap()
        crate::binary::Source::of(whole.globals()),
        crate::editor_arena_full_note("stopped at the step limit", ArenaCapacity::LARGE),
        crate::ide::analyze_in("def x : Type 1 := Type 0\n", &pool, stack, arena, &opened)
        crate::ide::analyze_in(&src, &pool, stack, arena, &opened)
        crate::ide::analyze_in(text, &crate::Pool::new(0), stack, arena, &opened)
        crate::Pool::new(0),
        crate::refusal::Refusal::of(refused.clone(), g.showing())
        crate::session::print_def(&g, t, StackBudget::UNLIMITED)
        crate::session::print_record(&g, r, StackBudget::UNLIMITED)
        crate::with_editor_note(arena.clone(), ArenaCapacity::LARGE),
        crate::with_editor_note(shown.clone(), ArenaCapacity::LARGE),
        crate::words::in_words(&limit).to_string()
        cut(quoted, quoted.len() - 1),
        cut(text, text.len() - 1),
        cut(text, text.len()),
        DataSig {
        DataSig {
        DataSig {
        decided_by: None,
        declared: &declared,
        drop(l);
        e.message
        e.message
        e.message
        e.message
        e.message
        e.message.contains("after `@` a mark has a number from 1"),
        encode_session(&load(&format!("{data}n : ℕ\nn = {deep}\n\nm : ℕ\nm = n\n")).unwrap())
        Err(e) => (e.kind, e.message),
        Err(e) => (e.kind, e.pos),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
        err.message.contains("deep nesting") && err.message.contains("4 MiB of stack"),
        ErrorKind::DuplicateDefinition,
        ErrorKind::TypeMismatch,
        first: 40,
        fixed.contains(&format!(
        fn go(toks: &[String], at: &mut usize, env: &mut Vec<String>, out: &mut Vec<usize>) {
        fn numeral(n: usize) -> String {
        for &code in codes {
        for (name, kind) in [
        for (reported, why) in [
        for (x, y) in g
        for bit in 0..8 {
        for bit in 0..8 {
        for c in characters {
        for code in [first - 1, first, last, last + 1] {
        for d in (0..g.defs().len() as u32).map(DefId) {
        for e in std::fs::read_dir(dir).unwrap().flatten() {
        for e in std::fs::read_dir(dir).unwrap().flatten() {
        for entry in std::fs::read_dir(dir).unwrap() {
        for h in handles {
        for it in s.items() {
        for k in (0..n).rev() {
        for k in 0..200_000 {
        for k in 0..64 {
        for k in 1..200 {
        for k in longest {
        for line in listing.lines().filter(|l| !l.starts_with("--")) {
        for n in nodes {
        for name in ["A", "f", "p", "l", "good", "w", "r"] {
        for name in ["deep", "D", "d", "R"] {
        for name in [c.to_string(), format!("a{c}b")] {
        for name in NAMES {
        for name in NAMES {
        for off in (0..=src.len()).filter(|&o| src.is_char_boundary(o)) {
        for piece in bounds.windows(2) {
        for r in (0..g.records().len() as u32).map(RecordId) {
        for r in refs {
        for s in strings {
        for src in [
        for src in [
        for t in nodes {
        for text in [
        for these in items.chunks(1).chain([&items[..]]) {
        for written in [text_name(name), text_label(name)] {
        for x in (0..g.datas().len() as u32).map(DataId) {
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
        format!("(Pi x {ty} (Pi x2 {ty} (Pi _ (Pi x1 {ty} (Pi x3 {ty} x2)) (Pi x1 {ty} x1))))");
        format!("data W {{ℓ}} (A : Type ℓ) : Type ℓ where\n  sup : A → W {levels} A → W A\n")
        format!("P : Type 0 → Type 0\nP = λ A. A\n\nchain : Type 1\nchain = {text}\n")
        format!("R : Type 1\nR = {{fst : Type 0; snd : Type 0}}\nq : R → Type 0\nq = λ p. {p}\n")
        format!("{NAT}data B : Type 0 where\n  add : B\n"),
        format!("{NAT}data two : Type 0 where\n  tt : two\n"),
        format!("{NAT}suc : ℕ\nsuc = zero\n"),
        format!("{TYPES}t : (r : {{f : ℕ}}) → [0 = 1] → ℕ\nt = λ r. λ [0 = 1]. {body}\n")
        four.bodies.is_empty(),
        FrontErrorKind::Kernel(ErrorKind::IndexMismatch)
        FrontErrorKind::Kernel(ErrorKind::InvalidSignature)
        FrontErrorKind::Kernel(ErrorKind::InvalidSignature)
        FrontErrorKind::Kernel(ErrorKind::InvalidSignature)
        FrontErrorKind::Kernel(ErrorKind::MetaInKernel)
        FrontErrorKind::Kernel(ErrorKind::MetaInKernel)
        FrontErrorKind::Kernel(ErrorKind::TypeMismatch)
        FrontErrorKind::Kernel(ErrorKind::TypeMismatch)
        FrontErrorKind::NotStrictlyPositive
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::Parse
        FrontErrorKind::UnboundName
        FrontErrorKind::UnboundName
        FrontErrorKind::UnboundName
        FrontErrorKind::UnboundName
        FrontErrorKind::UnboundName
        FrontErrorKind::UnboundName
        g,
        g.body_hash(id).expect("held"),
        g.iface_hash(id).expect("held"),
        ga.datas().len(),
        gb.datas().len(),
        gc.defs()
        globals: &globals,
        go(&toks, &mut at, &mut env, &mut out);
        grant(),
        hashes(&Digests::default(), &one),
        hashes(&Digests::default(), &other)
        Home, Item, Node, NodeId, Ref, Spelling, Start, Syntax, Term, Ways, layout, layout_as,
        ht, shared_hash,
        if !forward {
        if !src.is_char_boundary(off) {
        if (c.is_whitespace() || c.is_control()) && c != ' ' && c != '\n' {
        if d.admission.is_trusted() {
        if left > 0 {
        if let [_, .., Segment::Made(made)] = name[..] {
        if let Err(e) = crate::lexer::check_characters(&text) {
        if let Err(e) = load(&plain) {
        if levels == 0 {
        item: item.into(),
        items.iter().map(name).collect()
        items_named, print_items, with_what_is_named_after_it, with_what_they_mention,
        kind("d {α α} : Type 1\nd = Type 0\n").0,
        kind("data : Type 1\ndata = Type 0\n").0,
        kind("data T (A : Type 0) : Type 0 where\n  mk : T (T A)\n").0,
        kind("data T (A : Type 1) : Type 1 where\n  c : (A : Type 0) → T A\n").0,
        kind("data U (A : Type 0) : Type 0 where\n  big : Type 0 → U A\n").0,
        kind("g : (x y : x) → Type 0\ng = λ a b. Type 0\n").0,
        kind("h : Type 1\nh = ?3\n").0,
        kind("h : Type 1\nh = ?\n").0,
        kind("l : Type 1\nl = let x : Type 0 = Type 0 in x\n").0,
        kind("loop : Type 0\nloop = loop\n").0,
        kind("P : Type 1\nP = (A : Type 0) (B : Type 0) × A\n").0,
        kind("P : Type 1\nP = (A B : Type 0) × A\n").0,
        kind("record D (A : Type 0) (A : Type 0) : Type 0 where\n  f : A\n").0,
        kind("record S (A : Type 0) : Type 1 where\n  A : Type 0\n  f : A\n").0,
        kind("T : Type 1\nT = (a : Type 0) × a → a\n").0,
        kind("T : Type 1\nT = Type 0 × Type 0 × Type 0\n\nN : Type 1\nN = Type 0 × (Type 0 × Type 0)\n\nf : T → N\nf = λ t. t\n").0,
        kind("u : Type (β + 1)\nu = Type β\n").0,
        kind("v {α} : Type (α+2)\nv = Type 0\n").0,
        kind(&(NAT.to_string() + "data D : ℕ where\n  d : D\n")).0,
        kind(&(NAT.to_string() + "data F : Type 0 → Type 1 where\n  f : F (F ℕ)\n")).0,
        kind(&(NAT.to_string() + "data F : ℕ → Type 0 where\n  f : F\n")).0,
        kind(&(NAT.to_string() + "f : ℕ → ℕ\nf = suc\n")).0,
        kind(&(NAT.to_string() + "record R : ℕ → Type 0 where\n  f : ℕ\n")).0,
        kind(&(vec + "v : Vec ℕ (suc zero)\nv = vnil\n")).0,
        known,
        labels.contains("(Sg (1 (Type 0)) (\"01\" (Type 0)) (z 1))"),
        ladder = ts.add(Tm::CofEq(ladder, ladder));
        large < small * 8,
        last: 42,
        left.clone().and(vec![passes.0.clone()]),
        left.clone().and_at_levels(vec![passes]),
        let (a, b) = (ts.add(form(ts.name("x"))), ts.add(form(ts.name("y"))));
        let (ahead, items) = (&early.ahead(g), &Vec::from_iter(g.item_refs()));
        let (before, d) = (held(&s), s.globals().next_data_id());
        let (by_check, by_trust) = (by_check.expect("refused"), by_trust.expect("refused"));
        let (by_check, by_trust) = (by_check.expect("refused"), by_trust.expect("refused"));
        let (by_check, by_trust) = (load(&dup).err(), load_trusted(&dup).err());
        let (by_check, by_trust) = (load(src).err(), load_trusted(src).err());
        let (early, late) = (table(), table());
        let (g, of) = (s.globals(), kept.of(s.globals()));
        let (here, there) = (g.lookup(name).expect(name), w.lookup(name).expect(name));
        let (i, f) = (ts.name("i"), ts.name("F"));
        let (k, msg) = rejection(&src);
        let (k, msg) = rejection(src);
        let (l, c) = line_col(src, off);
        let (l, r) = (bushy(g, x, levels - 1), bushy(g, x, levels - 1));
        let (lhs, rhs) = (
        let (mut at, mut env, mut out) = (0, Vec::new(), Vec::new());
        let (mut memo, mut nodes) = (crate::print::FreeIndices::default(), Vec::new());
        let (mut node, mut known, mut pairs) =
        let (mut tokens, mut comments, mut error) = (Vec::new(), Vec::new(), None);
        let (rest, _) = crate::binary::print_passing_over(&bytes, stack).expect("the rest");
        let (sig, lists) = (
        let (small, large) =
        let (ty1, ty0, kty, kbody_of);
        let (written, past) = home.written_where(name, None, &hidden);
        let (written, past) = home.written_where(name, Some("lib.A.B.".len() as u32), &hidden);
        let (x, x1) = (ts.name("x"), ts.name("x1"));
        let (x, y) = (ts.name("x"), ts.name("y"));
        let (x, y) = (ts.name("x"), ts.name("y"));
        let (x, y) = (ts.name("x@1"), ts.name("y"));
        let (x, y, z) = (ts.name("x"), ts.name("y"), ts.name("z"));
        let (x, y, z) = (ts.name("x"), ts.name("y"), ts.name("z"));
        let _ = done.send(());
        let _ = p.term(&scope, top);
        let a = analyze(src);
        let a = crate::ide::analyze(&src, &pool, antt_terms::StackBudget::UNLIMITED, &opened);
        let a2 = ts.add(Tm::Var(Ix(0))); // A under (A)
        let a3 = ts.add(Tm::Var(Ix(1)));
        let a4 = ts.add(Tm::Var(Ix(2)));
        let a_after_g = ts.add(Tm::Var(Ix(1)));
        let a_after_gx = ts.add(Tm::Var(Ix(2)));
        let a_under = |k: u32| ts.add(Tm::Var(Ix(k)));
        let afresh = crate::binary::encode(first.globals(), &[*item], &sig);
        let again = DataId(d.0 + 1);
        let again = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
        let again = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
        let all = 2 * g.defs().iter().flatten().count() + items;
        let all = |of: crate::digest::DigestsOf<'_>| {
        let alone = encode_with(&kept, g, &[*item], &sig).expect("encodable");
        let alphabet: Vec<char> = alphabet.chars().collect();
        let analyze = |src: &str| {
        let anon = ts.name("_");
        let apply = |g: &Globals, data: DataId, con, args: &[TmId]| {
        let apply = |g: &Globals, data: DataId, con, args: &[TmId]| {
        let arena = antt_terms::syntax::ArenaCapacity::SMALL;
        let arena = first.globals().terms().final_lengths();
        let arr = |d: antt_terms::syntax::TmId, c| ts.add(Tm::Pi(x_, d, c));
        let arrows = "(x : Type 0) → ".repeat(DEEP);
        let at = bytes.len() * k / 17;
        let at = |needle: &str, nth: usize| -> u32 {
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        let at_zero = ts.add(Tm::CofEq(ts.add(Tm::Var(Ix(0))), ts.add(Tm::I0)));
        let axioms = axioms.iter().map(|name| name.to_string()).collect();
        let axioms = first.globals().trust_report().assumed;
        let b = analyze("-- x\n§§§\n");
        let back: Term = crate::wire::value_of(&bytes).expect("read back");
        let before = installed(&s);
        let begins = format!(
        let binders: String = (0..n).map(|k| format!("(x{k} : Type 0) → ")).collect();
        let body = g.def(g.lookup(f).unwrap()).unwrap().body.term().unwrap();
        let body = s.globals().def(d).expect("a definition").body;
        let body = ts.add(Tm::Lam(
        let body = ts.add(Tm::Lam(
        let body = ts.add(Tm::Lam(f, ts.add(Tm::Lam(i, ts.add(Tm::Lam(i, var(0)))))));
        let body = ts.add(Tm::Lam(x, ts.add(Tm::RecTy(fields))));
        let body = ts.add(Tm::Lam(x, ts.add(Tm::RecTy(fields))));
        let body = ts.add(Tm::Lam(x, ts.add(Tm::RecTy(fields))));
        let by_bytes = checking
        let by_text = load(&src)
        let bytes = crate::binary::encode(g, &[ItemRef::Def(d)], &|_| None).expect("encodable");
        let bytes = crate::wire::bytes_of(&term).expect("carried");
        let bytes = encode_session(&first);
        let bytes = encode_session(&sender);
        let c = analyze(csrc);
        let c = char::from_u32(code).unwrap();
        let chain: String = (0..n).map(|k| format!("x{k} → ")).collect();
        let closed = match chain {
        let con = Node::Con(Item::BySort(sort, "lib.App.z".into()), Box::new([]));
        let con = Node::Con(Item::BySort(sort, "lib.Low.z".into()), Box::new([]));
        let con = |name: &str, fields: &[&str]| ConSig {
        let con = |name: &str, fields: Vec<FieldSig>| ConSig {
        let con = |name: String, fields: &[&str]| ConSig {
        let cons = |d: &antt_terms::data::DataDecl| {
        let csrc = "data U : Type 0 where\n  u : U\nf : U → U\nf = λ x. elim U {0} (λ _. U) u x\n";
        let d = a.diagnostics();
        let d = s.globals().lookup("chain").expect("declared");
        let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
        let decl = src.find("zero : Bin").unwrap();
        let deep = (0..levels).fold(type0, |b, _| ts.add(Tm::Pi(ts.name("_"), type0, b)));
        let deep = format!("{}zero{}", "suc (".repeat(60_000), ")".repeat(60_000));
        let defs = s.globals().defs().iter().flatten();
        let e = c
        let e = load(&format!("p : (A : Type 0) → Type 1\np = λ A. {path}\n")).err();
        let e = load(&format!("t : Type 0 → Type 0\nt = {body}\n"))
        let e = load(&src).err().unwrap_or_else(|| panic!("{body}: loaded"));
        let e = load(&sys(s)).err().expect(s);
        let e = load(refused)
        let e = load_into(&mut plain).expect_err("refused");
        let e = load_into(&mut s, faulty).expect_err(&what);
        let e = opened(Globals::with_limits(limits))
        let e = print_listing(bytes).expect_err("no listing");
        let e = read(text).err().unwrap_or_else(|| panic!("{text} is read"));
        let e = s
        let e = s
        let e = s.load(src).expect_err("accepted");
        let expect = if own.contains(&&*d.name) {
        let f = g.lookup("f").expect("declared");
        let f = g.lookup("f").expect("f");
        let face = (0..levels).fold(leaf, |m, _| {
        let face = apply(&g, x, 1, &[deep, apply(&g, x, 0, &[])]);
        let fields = ts.fields(&[(ts.name("_"), level(0)), (ts.name("z"), meant())]);
        let fields = ts.fields(&[(x, level(0)), (x1, ts.add(Tm::Var(Ix(1))))]);
        let fields = ts.fields(&[(x, level(0)), (y, ts.add(Tm::Var(Ix(1))))]);
        let fields = ts.fields(&[(x, level(0)), (y, ts.add(Tm::Var(Ix(1))))]);
        let fields = ts.fields(&[(x, level(0)), (y, ts.add(Tm::Var(Ix(1))))]);
        let first = load(&src).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let first = load(&src).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let first = s
        let floor = (0..=off.min(src.len()))
        let forty = |from: u32| {
        let from = names.len();
        let g = antt_terms::Globals::on(StackBudget::UNLIMITED);
        let g = from.globals();
        let g = s.globals();
        let g = sender.globals();
        let gd = g.add_definition("g", &[], ty1, ty0).expect("g checks");
        let ggxx = ts.add(Tm::App(gv, gxx));
        let got = load(&format!("{before}{text}\n")).err().map(|e| e.kind);
        let got = taking.globals();
        let gty = arr(a2, arr(a3, a4));
        let gv = ts.add(Tm::Var(Ix(1)));
        let gx = ts.add(Tm::App(gv, xv));
        let gxx = ts.add(Tm::App(gx, xv)); // shared
        let h = g.add_assumed_definition("h", &[], type0).expect("h");
        let handles: Vec<_> = (0..4)
        let head: String = src.chars().take(90).collect();
        let held = |s: &Session| {
        let hidden = |text: &str| taken.iter().filter(|t| **t == text).count();
        let hidden = |text: &str| taken.iter().filter(|t| **t == text).count();
        let home = Home {
        let home = Home {
        let honest = sig(&g, leaf);
        let honest = sig(&g, leaf);
        let inner = ts.add(Tm::App(ggxx, gxx));
        let inner = ts.fields(&[(x, level(0)), (z, ts.add(Tm::Var(Ix(0))))]);
        let inner = ts.fields(&[(x, level(0)), (z, ts.add(Tm::Var(Ix(1))))]);
        let installed = |s: &Session| s.globals().item_refs().collect::<Vec<_>>();
        let items = g.datas().iter().flatten().count() + g.records().iter().flatten().count();
        let items = Vec::from_iter(names.iter().map(|it| ItemRef::Def(g.lookup(it).unwrap())));
        let items: Vec<ItemRef> = std::iter::once(ItemRef::Def(h))
        let kbody = kbody_of(g.terms(), gd);
        let kd = g.add_definition("k", &[], kty, kbody).expect("k checks");
        let kind_at = |off: u32| {
        let last = |n: usize| n as u32 - 1;
        let leaf = apply(&g, g.next_data_id(), 0, &[]);
        let leaf = apply(&g, g.next_data_id(), 0, &[]);
        let leaf = apply(&g, x, 0, &[]);
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let limit = ResourceLimitExceeded {
        let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
        let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(100_000);
        let limits = Limits::on(StackBudget::UNLIMITED).with_max_steps(100_000);
        let line = (all.lines().find(|l| l.starts_with(&format!("{name} = ")))).expect("printed");
        let line = listing
        let link = |first: TmId, second: TmId| match chain {
        let listing = listed(text);
        let listing = print_listing(&bytes)
        let listing = print_listing(&encode_session(&s)).expect("a listing");
        let listing = print_listing(&named).expect("a listing");
        let load_into = |s: &mut Session, bytes: &[u8]| match trusted {
        let load_into = |s: &mut Session| match trusted {
        let loaded = s.load(&src).expect("1 GiB follows 20,000 levels");
        let m = analyze(marked);
        let made = early.kept();
        let make =
        let map = LineMap::new(src);
        let marked = "data ℕ : Type 0 where\n  zero : ℕ\n\none : ℕ\none = zero\n\n\
        let marked = format!("{}@1", text_name(name));
        let meant = || ts.add(Tm::Var(Ix(0)));
        let message = forbidden(c).unwrap();
        let message = said(&format!("{e}{text}"));
        let message = said(text);
        let mut b: Vec<u8> = crate::binary::MAGIC.to_vec();
        let mut bad = bytes.clone();
        let mut bounds = vec![0];
        let mut chain = String::from("d0 : Type 1\nd0 = Type 0\n");
        let mut checking = session(antt_terms::StackBudget::UNLIMITED);
        let mut cons = vec![con("leaf".into(), &[]), con("node".into(), &["l", "r"])];
        let mut free = Default::default();
        let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut l = RawLevel::Num(0);
        let mut occurs = crate::print::Occurs::default();
        let mut own = vec![body];
        let mut p = con("p", &[]);
        let mut p = con("p", vec![]);
        let mut plain = session(antt_terms::StackBudget::UNLIMITED);
        let mut rest = listing.as_str();
        let mut s = opened(Globals::with_limits(limits));
        let mut s = session(all);
        let mut s = session(antt_terms::StackBudget::UNLIMITED)
        let mut s = session(antt_terms::StackBudget::UNLIMITED);
        let mut s = session(antt_terms::StackBudget::UNLIMITED);
        let mut s = session(antt_terms::StackBudget::UNLIMITED);
        let mut s = session(antt_terms::StackBudget::UNLIMITED);
        let mut s = session(antt_terms::StackBudget::UNLIMITED);
        let mut s = session(stack);
        let mut said = Vec::new();
        let mut second = session(antt_terms::StackBudget::UNLIMITED)
        let mut sender = Session::on_globals(g);
        let mut taking = session(antt_terms::StackBudget::UNLIMITED)
        let mut text = "Type 0".to_string();
        let mut trusting = session(antt_terms::StackBudget::UNLIMITED);
        let mut v = vec![0u8, 0, 0, ty + 1, nodes.len() as u8];
        let mut wide = String::from(
        let name = |&i| crate::session::item_name(g, i).expect("held").to_string();
        let named = body(
        let named = |t| hash_term(ts, &BoundNamesToo(g), t);
        let names: Vec<String> = (0..n).map(|i| format!("y{i}")).collect();
        let nest = (0..levels).fold("Type 0".to_string(), |t, _| format!("(a b : {t}) → Type 0"));
        let nested = "{- {- -} x -}\na\t{- {- -} y -} b\n";
        let Ok(sender) = load_trusted(&src) else {
        let other = sig(&g, face);
        let other = sig(&g, face);
        let outer = ts.fields(&[(x, level(0)), (y, ts.add(Tm::RecTy(inner)))]);
        let outer = ts.fields(&[(x, level(0)), (y, ts.add(Tm::RecTy(inner)))]);
        let p = crate::print::Printer::of(&g, StackBudget::UNLIMITED).with_output_cap(4096);
        let pad = std::hint::black_box([0u8; 4096]);
        let pair = |l, r| hash_term(ts, g, ts.add(Tm::App(l, r)));
        let pi = |a: TmId, b: TmId| ts.add(Tm::Pi(ts.name("y"), a, b));
        let place = if first { Place::First } else { Place::Last };
        let plain = place.replace('·', "");
        let pool = crate::Pool::new(0);
        let pool = crate::Pool::new(0);
        let pool = crate::Pool::new(1);
        let pool = crate::Pool::new(2);
        let pool = Pool::new(4);
        let printed = printed.join(".");
        let printed: Vec<String> = name.iter().map(Segment::to_string).collect();
        let r = (s.items().iter().rev())
        let r = match frames {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let r = std::thread::Builder::new()
        let read = s.globals();
        let refused = by_text.definition.as_deref().and_then(|n| g.lookup(n));
        let report = got.trust_report();
        let report = s.globals().trust_report();
        let reprint = |s: &Session| s.print_all(StackBudget::UNLIMITED).unwrap();
        let rest = FieldSig::Rec {
        let s = load(&chain(n)).unwrap();
        let s = load(&format!("{before}{record}")).unwrap_or_else(|e| panic!("{record}: {e}"));
        let s = load(&text(body)).unwrap_or_else(|e| panic!("{body}: {e}"));
        let s = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
        let s = load(src).unwrap_or_else(|e| panic!("{src}: {e}"));
        let said = says(full(table), 0, 1 << 16, 0);
        let scope: Vec<_> = (0..40).map(|k| ts.name(&format!("x{k}"))).collect();
        let second = load(&text1).unwrap_or_else(|e| {
        let second = nested.rfind("{- {-").unwrap() as u32;
        let sig = antt_terms::record::RecordSig {
        let small =
        let small = StackBudget::at_thread_entry(2 * StackBudget::MARGIN);
        let sort = Ref {
        let sort = Ref {
        let spans: Vec<(u32, u32)> = (analyze(nested).tokens().iter())
        let src = "-- naturals\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\none : ℕ\none = suc zero\n\nbad : ℕ\nbad = suc (one one)\n";
        let src = base.to_string() + "b : Bin\nb = twice Bin.zero\n";
        let src = id(body);
        let src = std::fs::read_to_string(&path).unwrap();
        let src = std::fs::read_to_string(&path).unwrap();
        let src = std::fs::read_to_string(&path).unwrap();
        let stack = antt_terms::StackBudget::at_thread_entry(STACK);
        let stack_limit = |e: crate::refusal::Refusal| {
        let starts: Vec<usize> = blocks(src).iter().map(|b| b.0).collect();
        let stride = if uses_its_own { 3 } else { 1 };
        let t = read.lookup("t").expect("t");
        let table = crate::digest::Digests::with_bound_names();
        let tagged = FieldSig::Ext {
        let taken = taken.iter().map(|it| (*it).into()).collect();
        let term = Term::new(vec![con], NodeId(0), None, home);
        let term = Term::new(vec![con], NodeId(0), None, home);
        let text = format!(
        let text = format!("a : Type 1\na = {small}\n\nb : Type 1\nb = {arrows}x\n");
        let text = format!("data D : Type 0 where\n  c : D\n\n{third}\nlast : D\nlast = c\n");
        let text = format!("long : Type 1\nlong = {binders}({chain}x0) → Type 0\n");
        let text = format!("{before}{}\n{}", printed[0], printed[1]);
        let text = match &written {
        let text = s.print_all(StackBudget::UNLIMITED).unwrap();
        let text = s.print_all(StackBudget::UNLIMITED).unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        let text1 = reprint(&first);
        let text2 = reprint(&second);
        let Tm::App(_, left) = ts.get(head) else {
        let Tm::App(head, right) = ts.get(own[3]) else {
        let tok = |off: u32| {
        let toks = crate::lexer::lex(text, 0, text.len()).unwrap_or_else(|e| panic!("{text}: {e}"));
        let toks = read(text).unwrap_or_else(|e| panic!("{text}: {e}"));
        let toks: Vec<String> = text
        let told = message.matches("marked name").count() == 1
        let top = match closed {
        let tower = (0..n).fold("Type 0".to_string(), |t, _| format!("({t}) × Type 0"));
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = s.globals().terms();
        let ty = ts.add(Tm::Pi(
        let ty = ts.add(Tm::Pi(
        let ty = ts.add(Tm::Pi(
        let ty = ts.add(Tm::Pi(x, level(0), level(1)));
        let ty = ts.add(Tm::Pi(x, level(0), level(1)));
        let ty = ts.add(Tm::Pi(x, level(0), level(1)));
        let ty0 = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
        let ty0 = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
        let ty0 = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
        let ty0 = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
        let type0 = ts.add(Tm::Type(ts.level(Level::constant(0))));
        let type0 = {
        let u_at = (csrc.find("elim U").unwrap() + 5) as u32;
        let use_at = src.rfind("Bin.zero").unwrap() as u32;
        let uses_its_own = matches!(
        let var = |i: u32| ts.add(Tm::Var(Ix(i)));
        let var = |k: u32| ts.add(Tm::Var(Ix(k)));
        let want = if trusted
        let what = format!("`{refused}` is to be refused, on trust: {trusted}");
        let what = path.display().to_string();
        let whole = forbidden(c).unwrap();
        let whole = |&(k, number)| (k, number, crate::binary::Part::Whole);
        let whole: std::sync::Arc<str> = format!("lib.Low.{own}").into();
        let written = format!("{alias}.z");
        let x = g.add_data(&honest).expect("admitted");
        let x = g.add_data(&honest).expect("admitted");
        let x_ = ts.name("_");
        let xv = ts.add(Tm::Var(Ix(0)));
        levels.contains("f {\"0\"} : (Type \"0\" + 1)\nf = (Type \"0\")"),
        limit: 1 << 16,
        limit: Limits::DEFAULT_MAX_BYTES,
        limit: Limits::DEFAULT_MAX_STEPS,
        line[name.len() + 3..].to_string()
        listing.contains("  c : (D : (Type 0)) → (x : D) → E D x\n  d : (D : (Type 0)) → D@1\n"),
        listing.contains("  c : (v : I@0) → (r : D I@0) → D I@0\n"),
        listing.contains("(Ext sys1 (A (sys ((= sys1 i0) a))))"),
        listing.contains("(lam A (lam _ (lam _1 _)))"),
        listing.contains("(lam F1 (lam i (lam i2 i2)))"),
        listing.contains("(Pi A (Type 0) (Pi _ A (Pi _1 A A)))"),
        listing.contains("(Sg (x (Type 0)) (y x@1))"),
        listing.contains("-- h: assumed") && !listing.contains("h = "),
        listing.contains("\"axiom\" : ") && listing.contains("\"axiom\" = "),
        listing.contains("f : F@0"),
        literals: literals.iter().map(|&name| name.into()).collect(),
        load("+-comm : Type 1\n+-comm = Type 0\nu {α} : Type (α + 2)\nu = Type (α + 1)\n").unwrap();
        load(&format!("{before}{text}\n"))
        load(&id(body)).unwrap_or_else(|e| panic!("{body}: {e}"));
        load(&s.print_all(StackBudget::UNLIMITED).unwrap())
        load(&src).unwrap_or_else(|e| panic!("{src}: {}", e.message));
        load(&text)
        load(&text)
        load(&text)
        load(&text).unwrap_or_else(|e| panic!("{at}: {e}"));
        load(&w(own)).unwrap_or_else(|e| panic!("{own}: {}", e.message));
        load(src)
        load(src).unwrap_or_else(|e| panic!("{src:?}: {}", e.message));
        load_into(&mut s, &mended)
        load_into(&mut taking).expect("loads");
        load_trusted(&unbound).err().expect("refused").kind,
        longest = from..names.len();
        match end {
        match lex_with_comments(src, 0, src.len()) {
        matches!(
        matches!(&toks[0], Tok::Ident(n) if n == "Core.Path.◌≡◌"),
        memory.ends_with("; `--memory-limit SIZE` sets the memory limit"),
        memory_shown.starts_with(&memory)
        module,
        module: false,
        module: false,
        msg.contains("`ℕ.zero`") && msg.contains("`Bin.zero`"),
        msg.contains("already taken, by a constructor of `ℕ`"),
        name: "int".into(),
        names(&all),
        names(&with_what_is_named_after_it(g, one("Prim.Equiv"), &|_| {
        names(&with_what_is_named_after_it(g, user, &|_| None)),
        native_answers: vec![answers("x", &["add"], &[]), answers("y", &[], &["ℕ", "L"])],
        native_extensions: vec!["nat", "list"],
        native_operations: vec!["add".into()],
        node: node.into(),
        node: node.into(),
        node: node.into(),
        nodes: 1 << 32,
        nodes_walked_to_print(&chain(n), "chain")
        nodes_walked_to_print(&format!("tower : Type 1\ntower = {tower}\n"), "tower")
        nodes_walked_to_print(&text, "long")
        None
        None,
        offset_of(src, 2, 99),
        Ok(_) => panic!("accepted, but a rejection was expected:\n{src}"),
        Ok(_) => panic!("accepted, but a rejection was expected:\n{src}"),
        on_trust: vec!["t".into()],
        Open,
        OpenAndUsesItsOwnBinder,
        opened(antt_terms::Globals::with_limits(limits.with_max_steps(1)))
        OpenOverFortyAndUsesItsOwnBinder,
        OpenOverFortyVariables,
        OpenPairs,
        OpenRecords,
        operations: operations.iter().map(|&name| name.into()).collect(),
        Operator::named(name, fixity.map(|(assoc, level)| Fixity { assoc, level }))
        out
        p.boundary = vec![(at_zero, face)];
        p.boundary = vec![(at_zero, face)];
        p.dims = vec!["i".into()];
        p.dims = vec!["i".into()];
        p.nodes_walked()
        panic!("a data declaration");
        pf.steps > 0 && pf.bodies.iter().any(|b| b == "four"),
        prefix: "lib.App.".into(),
        prefix: "lib.App.".into(),
        prefix: "lib.App.".into(),
        print_listing(&bytes).unwrap()
        printed,
        printed.contains("  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)\n"),
        printed.contains("axiom A : Type 1\n") && printed.contains("axiom pick {α β} : "),
        printed.starts_with("data Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n"),
        printed[0]
        printed[0].contains("t = {_ : Type 0; z : _}"),
        printed[1]
        printed[1].contains("  _ : Type 0\n  z : _\n"),
        r
        r, "(Sg (x (Type 0)) (y (Sg (x (Type 0)) (z x@1))))",
        read_back_in(&first, &bytes)
        refusal.ends_with("; `--step-limit N` sets the step limit"),
        refusal.for_the_command(),
        refused
        refused
        refused.message
        refused.message
        refused.message
        refused.message.starts_with("`five` was not printed: "),
        refuses(&bytes[..at], &format!("cut at {at}"));
        reprinted
        reprinted.contains("λ Prim' B. \"Prim.Equiv\" {0} Prim' B"),
        resource: Resource::Steps,
        resource: Resource::StoreBytes,
        resource: Resource::TermArena(ArenaFull::Table {
        s.globals()
        s.globals(),
        s.globals().body_hash(s.globals().lookup("t").expect("t"))
        s.load("taken : Type 1\ntaken = Type 0\n").expect("taken");
        s.load(&format!("T : Type 1\nT = {nest}\n")).map(|_| ())
        s.load(&src(250_000)).map(|_| ()).map_err(|e| e.to_string())
        s.load(TRUSTED)
        s.load(TRUSTED)
        s.load_items(&bytes, under, &Pool::new(0), Schedule::Fifo)
        s.normal_form("Fiber", as_it_stands).is_err(),
        s.print_all(StackBudget::UNLIMITED).unwrap()
        s.type_of("add", StackBudget::UNLIMITED).unwrap(),
        s.type_of("add", StackBudget::UNLIMITED).unwrap(),
        s.type_of("const", StackBudget::UNLIMITED).unwrap(),
        s.type_of("f", StackBudget::UNLIMITED).unwrap(),
        s.type_of("g", StackBudget::UNLIMITED).unwrap(),
        s.type_of("pair", StackBudget::UNLIMITED).unwrap(),
        s.type_of("point", StackBudget::UNLIMITED).unwrap(),
        s.type_of("swap", StackBudget::UNLIMITED).unwrap(),
        s.type_of("T", StackBudget::UNLIMITED).unwrap(),
        s.type_of_name("Bin.zero", StackBudget::UNLIMITED)
        s.type_of_name("Equiv", StackBudget::UNLIMITED)
        s.type_of_name("Fiber", StackBudget::UNLIMITED)
        s.type_of_name("Prim.Fiber", StackBudget::UNLIMITED)
        s.type_of_name("twice", StackBudget::UNLIMITED)
        s.type_of_name("zero", StackBudget::UNLIMITED).ok(),
        s.type_of_name("ℕ.zero", StackBudget::UNLIMITED)
        said
        said.contains("`a\\u{a}ok (1 definition)` is not in scope") && !said.contains('\n'),
        said.starts_with(
        said.starts_with("nothing in this file was checked: cannot open a session's term arena (4294967296 term nodes, "),
        says(
        says(
        says(&assumed),
        says(&natively),
        says(&TrustReport::default()),
        says(full(ArenaTable::Nodes), 0, 1 << 16, 0),
        says(Resource::Ids, 0, 4294967295, 0),
        says(Resource::Memory, 1000, 0, 0),
        says(Resource::Memory, 3 << 20, 0, 0),
        says(Resource::Rows, 5 << 20, 1000, 77),
        says(Resource::Stack, 0, 1 << 30, 0),
        says(Resource::Steps, 0, 500, 100),
        says(Resource::Steps, 0, 500, 250),
        says(Resource::StoreBytes, 0, 1000, 0),
        says(Resource::StoreBytes, 0, 300 << 20, 0),
        says(Resource::StoreBytes, 0, Limits::DEFAULT_MAX_BYTES, 0),
        says(Resource::TermArena(ArenaFull::Commit), 0, 0, 0),
        says(Resource::TermArena(ArenaFull::IdSpace), 0, 4294967295, 0),
        says(Resource::TermArena(ArenaFull::ScratchIds), 0, 1 << 31, 0),
        says(Resource::Toil, 0, TOIL_PER_STEP * 500, 0),
        second
        sender.load_trusted(&text, grant()).expect("on trust");
        sent += 1;
        sent >= 15 && at_a_seal >= 3,
        session(antt_terms::StackBudget::UNLIMITED)
        session(antt_terms::StackBudget::UNLIMITED)
        session(antt_terms::StackBudget::UNLIMITED)
        Shared(_) | Call(_) | Form(_) | Passing(_) | Again(_) | Symbol(_) => (),
        shown
        shown,
        shown.starts_with(&refusal) && shown.contains(NOTE),
        small > 0 && large <= small * 10,
        small > 0 && large <= small * 10,
        small > 0 && large <= small * 10,
        Some("(A : Type α) → (B : Type α) → (A → B) → B → Type α")
        Some("Bin → Bin")
        Some("Bin")
        Some("Type 0")
        Some("Type α → Type α → Type α")
        Some("ℕ")
        Some(src.find("\n\n").unwrap()),
        src += &format!("\nx{d} : Nat\nx{d} = {}\n", nest(600));
        src,
        starts,
        std::borrow::Cow::Borrowed(_)
        std::hint::black_box(pad);
        std::thread::Builder::new()
        std::thread::scope(|s| (0..3).for_each(|n| _ = s.spawn(move || make(n))));
        steps: 0,
        steps: 1_000,
        steps: Limits::DEFAULT_MAX_STEPS,
        t = Raw::Pi(
        table.of(g).body_hash(f).expect("held")
        text
        text
        text
        text.contains("\"M.use\" = λ A a. \"M.id\" {0} A a"),
        text.ends_with("\n-- f : (Type 1)\n\n") && left.len() == 1,
        text.items().len(),
        text.lines()
        text.starts_with(
        text: text.into(),
        text: text.into(),
        text: text.into(),
        text[text.find("symbol").unwrap()..text.find("gh :").unwrap()]
        texts,
        toks.into_iter().map(|(t, _)| format!("{t:?}")).collect()
        toks.iter()
        toks.iter().any(|t| matches!(t, Tok::Proj(f) if f == "the")),
        trusted
        trusted.globals().admitted_on_trust(),
        trusting
        unbound.contains("`x@2` is not in scope: the mark passes over more bindings of `x`"),
        use antt_ide::Analysis;
        use antt_ide::{Analysis, DefSite, TokenKind};
        v
        v.push(bd);
        v.push(ty);
        walk(&alphabet, length, &mut String::new(), &mut check);
        ways("lib.A.B", "lib.A.B.x"),
        ways("lib.A.B", "lib.A.B.z"),
        ways: Ways::new(vec![
        ways: Ways::new(vec![
        ways: Ways::new(vec![
        ways: Ways::new(vec![
        Where | Unfolding | Abbrev | Generated | Belows | Eliminator | Clauses => (),
        Where, Unfolding, Abbrev, Generated, Belows, Eliminator, Clauses,
        which.iter().map(whole).collect()
        while let Tm::Lam(_, under) = ts.get(own[own.len() - 1]) {
        while let Tm::RecTy(fs) = ts.get(node) {
        withheld: Vec::new(),
        withheld: Vec::new(),
        {
        {
        {
        |most| crate::session::print_items_of_at_most(g, &[five], StackBudget::UNLIMITED, most);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        })),
        }));
        }));
        }),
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
       (B : Type 0)
     → Type 0              -- the codomain
    #[derive(Clone, Copy, Debug)]
    (
    (numbered.load("e : Type 1\ne = d\n")).expect("a text after them");
    (numbered.load_items(&bytes, "", &pool, Schedule::Fifo)).expect("the bytes load");
    (plain.load_items(&bytes, "", &pool, Schedule::Fifo)).expect("the bytes load");
    (refused.load("e : Type 1\ne = Type 0\n")).expect("a text after them");
    (refused.load_items(&bytes, "elsewhere.", &pool, Schedule::Fifo)).expect_err("the names");
    (s.normal_form(name, as_it_stands)).unwrap_or_else(|e| panic!("{}", e.message))
    (second.load_items(&encode_session(&first), "", &Pool::new(0), Schedule::Fifo))
    (some.load_some_items_trusted(
    (some.load_some_items_trusted(&mut body, &all_of(&[(0, 0), (2, 12)]), 7, "", grant()))
    (some.load_some_items_trusted(&mut body, &all_of(&[(1, 11)]), 7, "", grant()))
    (some.load_some_items_trusted(&mut body, &all_of(&[(3, 0), (5, 15)]), 7, "", grant()))
    (some.load_some_items_trusted(&mut body, &all_of(&[(4, 14)]), 7, "", grant())).expect("lone");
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
    ))
    ))
    ))
    ));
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
    ); // `α+2` is one name
    )?;
    .expect("D, a, b");
    .expect("the bytes read back");
    .expect_err("`four` names `add` and `two`, which are in the list");
    .expect_err("too deep for 4 MiB");
    .to_string();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap_or_else(|e| panic!("{e}"));
    // "{-" inside a line comment does not open a block comment
    // "{--" is a block comment even though it contains "--"
    // '+' inside a name is part of the name; as a level operator it stands alone
    // (1) a binder against a label: K = λ x. {x : Type 0; y : x} with the last x the λ's
    // (2) a label against a label: R = {x : Type 0; y : {x : Type 0; z : x}} with the last x the
    // (3) a header's name against a label: record H (x : Type 0) where f : {x : Type 0; y : x}
    // (4) a variable that spells one of the listing's seven constant words carries its mark even
    // (5) where a term stands, an unmarked word after `(` is a head, whatever the file's items are
    // (6) in a data constructor's line the sort's parameters are the variables they are: one
    // (7) `@` begins a mark and nothing else: the extension application's head is `eapp`; and no
    // (`gh` is not named after `g`, and `g.@where.h` is not named after `gh`)
    // (A B : A) → … : B's domain is the OUTER A (here: Type 0), not the binder A just introduced
    // (a binder may spell a global name of the file: a reference to a definition has a head of its
    // (a cache's hash sees sharing)
    // (a core file's name may be any string: what only looks as if antt made it is the user's)
    // (a core file's terms enter the arena while its text is loaded, outside any item's check)
    // (a listing's tokens are core text's, so there too the name stands between quotes)
    // (a name that holds `@`, which only the kernel's API or a quoted name of the core text
    // (a name that holds a double quote or a line end is written by its escapes)
    // (a new case does not compile until it stands here, and below)
    // (a refusal as a value, which antt-elab hands to such programs: the flag is to be had by name, and is not in what it displays)
    // (a short bracket that is left open stays, and so does what is open inside it: all of it is closed)
    // (a start for a module counts only at the item's own module and above: `B` here is no module, but part of the declared name)
    // (a string continuation lost in an edit leaves its indentation inside the message)
    // (a text that fits and leaves a bracket open; one that ends in a mark gets no second)
    // (a text that was cut short before)
    // (an item comes once)
    // (an item that nothing shorter stands for)
    // (an own item has its own name, and no other way)
    // (below an item's start nothing is written behind it; the module's start above serves)
    // (D, a, b, R, lone, r)
    // (every third pair's first part is mentioned two pairs further down)
    // (F : Type 0) where f : F, the F of f's type the parameter
    // (hidden by a field or a domain's name of its spelling,
    // (in a string `\` escapes: the quotation does not end at `\"`)
    // (its type: each arrow's binder is in scope of the next)
    // (nearer names are counted however they are written: a label `7` hides a parameter `"7"`)
    // (no name is cut within a segment)
    // (Not through the module's own name. Here the reader's module is `lib.App`, and `L` stands for `lib`, above it.)
    // (nothing is wrong with those bytes)
    // (one bound name differs in the type and the body of `f`, in a constructor's type, and in a field's type)
    // (refused: no name begins so)
    // (so a printed declaration always reads back)
    // (the chains nest deeper than a test's own stack goes)
    // (the item's own name, as it was declared, is what follows `module` and a dot)
    // (the proof that `λ [φ].` binds can be named: as a variable it is spelled `"*"`. The reader takes
    // (the reader, the kernel and the printer all recurse as deep as the term; the pages of a
    // (the receiving session has a `taken` of its own)
    // (the refusal names no flag: the `antt` command, `antt-export` and the editor service say it after the refusal)
    // (the suffix passes over a label too: with labels x and x1 under it the λ's x reads x2)
    // (too long with every bracket emptied: as much of its beginning as fits, with what that opens closed)
    // (were y's domain read under x by that name, it would be no type)
    // (what another module passes on stands behind the qualifier by a start of its own)
    // (what is no longer than the mark stays)
    // (what is written, and how many names hide the best way)
    // (λ is two bytes at 3..5, 𝕀 four at 9..13: inside either is its start)
    // `(y : Type 0) → (y : Type 0) → … → Type 0`, DEPTH binders, built inside out (no recursion)
    // `(y x@1 : A)` it sees the first name only)
    // `_@0` is still no mark
    // `_` is a name that a definition or a symbol can have
    // `A : Type 1 = Type 0`, `h : A` with no body, `u : A = h`
    // `b` mentions `a`, which is not in
    // `Bin` before it the sort
    // `h : Type 0` with no body, `data D = c`, `third`, `last : D = c`. The sender takes them on
    // `i` under an outer `i` is `i2`, since `i1` is the interval's endpoint; a binder the file
    // `·` marks where the character goes
    // `×` is a token, no longer an identifier character
    // a `{` after a `)` begins an argument, and parentheses round another name at a head change nothing
    // a `⟩` that touches the dot is no white space
    // a balanced tree of `node`s, nothing shared inside it
    // a binder's name is part of the item read back, though no kernel hash covers it
    // a component binder shadows an outer binder inside the chain and is gone after it: the
    // a component binds one name, in its own parentheses
    // a constructor that has not its fields, and level arguments after a `)`
    // a data type by either of its sorts or by a constructor, a record; each data type that has a constructor of a shared name; nothing
    // a definition "f : Type 1 = <nodes[body]>": DEF, name 0, no level names, T, N, nodes, ty, body
    // a definition mentioning itself
    // a definition so named loads and prints back quoted
    // a dot ends a binder's names, with white space after it, or begins a projection, with none
    // a dot that is the text's last character is a binder's: the parser then misses the body
    // a first name that is bound anew takes its starts away
    // a head is stated with its mark: bare, it would be another thing at that place
    // A ladder of shared nodes, 2²⁴ nodes as a tree, under a binder spelled like the mark the printer
    // a local `ℕ` shadows the sort: `ℕ.zero` is then a projection from it (and ill-typed here)
    // a name that resolves only because the writer's session holds the item itself
    // a number as one writes it stands bare as a field's name, and nowhere else; there it is one token
    // a parameter says how many to pass over)
    // a PARAMETER spelled like a sort the printer writes (`ℕ`, once D's own `zero` makes ℕ's
    // a path constructor's boundary is read the same way
    // a projection `.--` is a token: the `{-` after it opens a comment
    // a projection, and not the constructor or the built-in
    // a quoted `--` is no comment: the block comment after it is one, over two lines
    // a quoted name that holds an opener: the line below starts a declaration
    // a record literal at a declared type needs the type's own fields, in order
    // a sort that has no such constructor; a definition named like a constructor
    // a taken name: the same refusal either way, nothing after it admitted
    // a text that does not scope admits nothing past the error
    // a text that ends in a multi-byte character (λ at 2..4), and the largest offset there is
    // after a numbered hole a `--` starts a comment, so the `{-` behind it opens nothing
    // an application of what stands in the parentheses
    // an equation after it has no signature; the word is no name, and quoted it is one
    // an error points at the backslash, also after an earlier escape and a character of several bytes
    // an index telescope after the colon: installed with its length recorded, printed back with
    // an unindented line inside the outer comment, after the inner one has closed, starts nothing
    // and a later binder of the group cannot see an earlier one
    // and dropping the syntax tree — DEPTH nested boxes — is no recursion either (`Raw`'s Drop)
    // and the loaded items WORK: a text checked on top of them computes through them
    // and the same program two hundred deep is fine there (an unoptimized test build spends
    // and when the binders are used: (A' B : A) → … prints with the outer A intact
    // another well-formed body) loads SOMETHING the kernel then judges — never a panic
    // around it; any other dot is an error at the dot
    // bad magic
    // being `levels` arrows deep
    // between two parts anything stands bare
    // both domains are the outer A (printed as arrows since neither binder is used)
    // built by hand so that `g x x` is ONE node used twice
    // called and whatever is in scope: a reference to a definition has a head of its own, also
    // calls `F` is `F1`
    // check's (`DataSig::first_unavailable_name`), shared, not re-implemented
    // checker: `lam`, `Pi` and each `Sg` field bind; a bare word is the nearest binder of its
    // code resumes on the line where the outer comment closes
    // codomain's `a` is the outer one
    // comment that is there, and none in the quoted name
    // compares, took more than checking `four` against ℕ, which evaluates nothing.
    // constructor's (a point constructor refuses them as before)
    // constructor's field type, which the signature builder classifies and re-indexes by work
    // cut short at many points (every 1/17th of the body, and the last byte)
    // data X : Type 0 where leaf : X; node : X → X → X; p : (i : 𝕀) → X [i = 0 ↦ face]
    // data X : Type 0 where leaf : X; node : X → X → X; p₀ … : (i : 𝕀) → X [i = 0 ↦ face]
    // data X : Type 1 where leaf : X; tag : Type 0 → X → X; p : (i : 𝕀) → X [i = 0 ↦ face]
    // definition named like an installed constructor: the data signature's name rule is the
    // dimension that the printer names is spelled `sys`, the head of the system under it
    // distinct names: a duplicated parameter, and a field named like a parameter, are refused
    // errors: a non-positive occurrence cannot even be written; under-applied constructor; bad target
    // every definition's check took steps, and the proof by computation, which evaluates `add two two` and
    // every single-byte flip in the body either refuses cleanly or (rarely: a flip that yields
    // f : (A : Type 0) → (A → A → A) → A → A  with body  λ A g x. g (g x x) (g x x),
    // fifty thousand that share the tree
    // flat versus nested are different types
    // format can make, is written in double quotes wherever it stands: λ x@1. {x@1 : Type 0;
    // inside its declaration a sort stands at the declaration's own levels, compared by value
    // is a file that loads again to the same terms
    // it for that variable, so the refusal is the kernel's: a proof variable may stand nowhere)
    // its index and a sort inside an index term are refused before the kernel is asked
    // its place, `l` being `m` itself when the levels share
    // kernel errors pass through with their kind, positioned at the declaration
    // level arguments after a real projection are a parse error, after `X.c` a path
    // likewise a data declaration whose constructor (or sort) bears a taken name, and a
    // likewise before a quoted field's name: `p."snd"` is the projection, `p ."snd"` is not
    // lists — each an ordinary error or a located ResourceLimit on the 4 MiB thread, never an
    // located: on `deep = …`'s line (line 9), inside the parentheses
    // no level parameters, no braces: on a definition, a data declaration and a record alike
    // no marked name near the fault, or an honest one further off: no hint
    // no task ran: no steps, no reads; the checked load's proof by computation took steps and
    // numbered holes lex
    // one declaration's two constructors of a name: refused, in the kernel's words, before any
    // one named like a head, and a variable that is applied carries its mark
    // other messages that suggest a flag get the note too, once even if they suggest both
    // OUTER label; no name can be changed, so the variable carries the skip count
    // overflow
    // own; here k = λ g. g-the-definition)
    // parameters, a level, an infinitary field; the eliminator's type is derived and printable
    // parameters, outside which the sort is bound
    // parse errors
    // print as `ℕ.zero`) is renamed where it is bound too, so the printed declaration reads back
    // printed back and re-loadable
    // printed back, the file re-loads and prints identically
    // reserved words, duplicate level parameters
    // several KB of stack per nesting level), a quarter of a million deep fine on 1 GiB
    // shadowing a parameter makes the target an index (refused), and a mutual block works
    // spelled like a constant word carries its mark in the target and in a recursive field's type
    // spelling, `x@k` the one `k` further out (a word in double quotes is a name, `@` and all)
    // spelling, here the field; the sort past it has the mark, and so has one that spells a constant
    // that touches the dot does not
    // the bare name, once two sorts bear it
    // the binary round trip keeps the hash
    // the body, what stands under each of its λs, and the two arguments of the outer `g`
    // the component binder is in scope in later components only, never in an arrow's codomain …
    // the de Bruijn index of every variable of a listed term, left to right, read with no type
    // the declaration admitted with one path constructor whose face is `leaf`, written out with
    // the declaration admitted with the face `leaf`, written out with `levels` of `node l m` in
    // the declaration admitted with the face `leaf`, written out with `tag e leaf` in its place, `e`
    // the declared type must end in a universe; a record takes no indices; a target short of
    // the definitions as printed (not their normal forms, which would unfold `x`)
    // the editor's diagnostic and its hover are one line each too
    // the editor's scan of a declaration that does not lex (the number is too large) finds the
    // the editor: `.zero` after `Bin` is the constructor (colored so, and going to its line),
    // the error stands at the first digit, after a dot too
    // the file's own definitions are trusted; the prelude's, admitted when the session opened,
    // the holder is named in the kernel's words although it is this file's, not yet installed
    // the kernel's own refusals come through with their kinds
    // the listing names every item
    // the name chosen for a term's binder never spells one of the listing's own atoms: an inner
    // the other refusals that are the listing's own: each finds the bytes at fault
    // the prose of a message is left as it is written
    // the same by a list of names, also of ways that have lost or gained some since they were asked
    // the same record type with the last x the INNER label needs no mark
    // the same spine where a DATA declaration meets it before the kernel does: a parameter's
    // the telescope, and each constructor's target carrying its index terms
    // the text round trip does not
    // the wrong sort's constructor is the kernel's to refuse, by sort not by name
    // thread's stack are taken up only as they are touched)
    // trailing bytes
    // trust, so `third` may be what no check admits.
    // type (moved, not copied), the shared declared type of two sorts (stored once), and a
    // type is read — also when a later boundary mentions the name (never an ambiguity)
    // u8-sized LEB128 only: every number here is < 128
    // unbound name (a later definition), reported at the use
    // under an unknown name
    // unfolded `four`
    // unknown level parameter
    // were checked — in both sessions
    // what is built in is left out of what an item rests on, and is listed where it is itself asked for
    // what parts a projection's dot from its term is white space right before the dot: a comment
    // what the printer writes — qualified constructors inside the declarations' own types too —
    // what the sort's mark counts: no recursive field and no dimension; a domain's binders; the
    // what the token is and where one may stand (not everywhere: of a declaration's parameters
    // what was declared under no name has the item's own starts alone, and so has an item of which nothing is known
    // when nothing hides it, so that a bare one of them in a term is the constant: record G
    // where a marked name stands for a binder, a label, a level or the sort after `elim`, the parser says
    // where f : p-the-definition
    // which would be a function out of the pair with `y` binding nothing — is refused outright
    // with nothing of the name in scope it is unbound, wherever it stands in a path type
    // with the last x the PARAMETER; a header's names are printed as the file has them too
    // wording a message twice adds nothing the second time
    // writes where it stops, so that a listing cut short would read as a good term: there is none.
    // y : x@1}, the last one the λ's: the binder moves off the label and nothing reads as a mark)
    // … and a NAMED last component followed by `→` — the Agda habit `(c : A) × (y : A) → P y`,
    // … and a sort is a name bound outside the whole line. A bare word is the nearest name of its
    // … and under a header's name spelled like a definition of the file: record H (p : Type 0)
    /// `then`, run `frames` frames of 4 KiB further down the stack.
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
    ] {
    ] {
    ] {
    ] {
    ] {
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
    antt_terms::Error::new(ErrorKind::ExpectedFunction, "").worded(vec![shown], None)
    antt_terms::with_large_stack(move |all| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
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
    assert!(!arena.contains("--step-limit"), "{arena}");
    assert!(!core.handles("/x/notes.txt", "-- expect: accept"));
    assert!(!crate::words::in_words(&memory).to_string().contains("--"));
    assert!(!crate::words::in_words(&steps).to_string().contains("--"));
    assert!(!e.message.starts_with("a dot must"), "{e}");
    assert!(!files.is_empty());
    assert!(!files.is_empty());
    assert!(!is_forbidden(' ') && !is_forbidden('\n'));
    assert!(!limited.contains("  "), "{limited}");
    assert!(!of_the_items.message.contains("--"), "{of_the_items}");
    assert!(!shown.contains("--arena-nodes"), "{shown}");
    assert!(!toks.contains(&Tok::Dot), "{toks:?}");
    assert!(a.diagnostics().iter().all(|d| !d.message.contains('\n')));
    assert!(a.tokens().is_empty());
    assert!(admitted, "the item before the refused one is admitted");
    assert!(any.globals().lookup("add").is_some());
    assert!(body.came(0).is_none() && some.globals().lookup_data("D").is_none());
    assert!(body.came(1).is_some());
    assert!(body.came(3).is_none() && body.came(2).is_some());
    assert!(checked.globals().admitted_on_trust() == 0);
    assert!(core.handles(
    assert!(core.handles("/x/Nat.core.antt", "one : Type 1\n"));
    assert!(crate::data::build_sig(src, env(), &clause, None).is_ok());
    assert!(crate::editor_limit_flag_note("a larger `--step-limit N` admits them").is_some());
    assert!(crate::lexer::lex("⟨i.⟩", 0, "⟨i.⟩".len()).is_err());
    assert!(e.0.contains("by position"), "{e}");
    assert!(e.at_a_limit, "{e}");
    assert!(e.message.contains("is not named under the module"), "{e}");
    assert!(e.to_string().contains("`\"a\\u{22}b\"`"), "{e}");
    assert!(e.to_string().contains("a proof variable"), "{e}");
    assert!(e.to_string().contains("an escape is `\\u{H}`"), "{e}");
    assert!(err.message.contains("resolving the names"), "{err}");
    assert!(err.pos.map(|(_, c)| c).unwrap_or(0) > 10, "{err}");
    assert!(found("E").len() == 1 && found("E") == found("O") && found("E") == found("z"));
    assert!(found("R").len() == 1 && found("nothing").is_empty());
    assert!(g.lookup("r").is_none() && g.lookup_data("R").is_none());
    assert!(ga.item_refs().eq(gb.item_refs()), "{what}: the items held");
    assert!(here == std::thread::scope(|threads| threads.spawn(there).join().unwrap()));
    assert!(INVISIBLE[0].0 > 0x7F);
    assert!(kept.of(one.globals()).iface_hash(first).is_some());
    assert!(lex("\"unclosed", 0, 9).is_err());
    assert!(limited.contains("take no `--arena-nodes`") && limited.contains("raise that limit"));
    assert!(listing.contains("  c : (r : F@0) → F@0\n"), "{listing}");
    assert!(listing.contains("  f : (def p)\n"), "{listing}");
    assert!(listing.contains(&last));
    assert!(listing.contains(&small), "{}", &listing[..300]);
    assert!(load(&text).is_ok());
    assert!(matches!(
    assert!(msg.contains("applied to its parameters unchanged"), "{msg}");
    assert!(msg.contains("gives the name `c` twice"), "{msg}");
    assert!(msg.contains("parenthesize the function type"), "{msg}");
    assert!(msg.contains("sort `ℕ` has no constructor `twice`"), "{msg}");
    assert!(msg.contains("takes no level arguments"), "{msg}");
    assert!(of_f.iter().all(|t| !of_h.contains(t)), "{of_f:?} {of_h:?}");
    assert!(passed < bytes.len(), "{passed} changes read back");
    assert!(pf.steps > 2 * four.steps, "{} vs {}", pf.steps, four.steps);
    assert!(print_listing(&good).unwrap().contains("f : (Type 1)"));
    assert!(printed.starts_with("\"axiom\" : Type 1\n"), "{printed}");
    assert!(read(8).is_ok());
    assert!(refused(&no_such_level).contains("`f` has no listing: the file is malformed"));
    assert!(refused(&trailing).contains("bytes after the last item"));
    assert!(refused(&unbound).contains("`a\\u{a}b` has no listing"));
    assert!(refused(&unbound).contains("`f` has no listing: the file is malformed"));
    assert!(refused.0.contains(words), "{refused}");
    assert!(refused.at_a_limit, "{}", refused.message);
    assert!(s.globals().lookup("").is_some());
    assert!(s.globals().lookup("+-comm").is_some());
    assert!(s.globals().lookup("_").is_some());
    assert!(s.globals().lookup("A").is_some() && s.globals().lookup("B").is_some());
    assert!(s.globals().lookup("b").is_none());
    assert!(s.globals().lookup("f").is_some());
    assert!(s.globals().lookup("four").is_some() && s.globals().lookup("five").is_none());
    assert!(said.contains(crate::print::CUT_MARKER), "{said}");
    assert!(said.len() < most, "{} bytes", said.len());
    assert!(says(Resource::Ids, 0, 0, 0).contains("(one of its lists is full)"));
    assert!(says(Resource::Rows, 0, 0, 0).contains("(one of its value tables is full — "));
    assert!(text.contains("  c : D\n  z : E c@1\n"), "{text}");
    assert!(texts.len() > 500, "only {} texts found", texts.len());
    assert!(ts.iter().all(|t| t.steps > 0 || t.name == "ℕ"), "{ts:?}");
    assert!(within(100).is_ok());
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
    assert_eq!((&left, these(&left, &["a", "not"])), (&less, None));
    assert_eq!((clause.names.len(), clause.sort_tys.len()), (3, 3));
    assert_eq!((e.definition.as_deref(), s.items().len()), (Some("B"), 1));
    assert_eq!((e.kind, e.limit), (FrontErrorKind::ResourceLimit, steps));
    assert_eq!((left, right), (other_left, other_right));
    assert_eq!((line_col(src, 10), line_col(src, 12)), ((2, 6), (2, 6)));
    assert_eq!(again.print_all(stack).expect("it is printed"), alone);
    assert_eq!(again.print_all(stack).expect("it is printed"), printed);
    assert_eq!(at("lib.A.B.x", &["x", "B"]), ("Q.B.x".to_string(), 0));
    assert_eq!(at("lib.A.B.x", &["x"]), ("B.x".to_string(), 0));
    assert_eq!(at("lib.App.f", &["f"]), ("whole: lib.App.f".to_string(), 1));
    assert_eq!(at("lib.App.f", &[]), ("f".to_string(), 0));
    assert_eq!(at("lib.Low.not", &["not"]), ("Abc.not".to_string(), 0));
    assert_eq!(at("lib.Low.not", &[]), ("not".to_string(), 0));
    assert_eq!(begins.len(), 6);
    assert_eq!(blocks(&src).len(), 1);
    assert_eq!(body("((ℕ)).zero"), body("(ℕ).zero"));
    assert_eq!(body("(r zero) zero"), body("r zero zero"));
    assert_eq!(body("(r) {}"), body("r {}"));
    assert_eq!(body("(r).f {x : ℕ}"), body("r.f {x : ℕ}"));
    assert_eq!(body("deep"), "(x : Type 0) × (Type 0 × (Type 0 × P x))");
    assert_eq!(body("far"), "(x : Type 0) × Type 0 × P x");
    assert_eq!(body("first"), "((x : Type 0) × P x) × Type 0");
    assert_eq!(body("link"), "(x : Type 0) × (Type 0 × Type 0 × P x)");
    assert_eq!(body("lower"), "(x : Type 0) × (P x × Type 0)");
    assert_eq!(body("mid"), "(x : Type 0) × (Type 0 × P x × Type 0)");
    assert_eq!(body("next"), "(x : Type 0) × P x");
    assert_eq!(body("none"), "Type 0 × Type 0 × Type 0");
    assert_eq!(body("open"), "λ A. Type 0 × (Type 0 × (Type 0 × P A))");
    assert_eq!(body("twice"), "(x : Type 0) × P x × P x");
    assert_eq!(body("x"), body("y"));
    assert_eq!(body(&again, "b"), "twice Bin.zero");
    assert_eq!(body(&again, "one"), "suc ℕ.zero");
    assert_eq!(body(&again, "x"), "mk ℕ.zero");
    assert_eq!(body(&s, "b"), "twice Bin.zero");
    assert_eq!(body(&s, "braces"), "Type 0 × Type 0");
    assert_eq!(body(&s, "Fn"), "(Type 0 × Type 0) → Type 0");
    assert_eq!(body(&s, "fst"), "pair.0");
    assert_eq!(body(&s, "KP"), "K {A : Type 0; a : A}");
    assert_eq!(body(&s, "mixed"), "{0 : Type 0; snd : Type 0}");
    assert_eq!(body(&s, "Nested"), "Type 0 × (Type 0 × Type 0)");
    assert_eq!(body(&s, "one"), "suc ℕ.zero");
    assert_eq!(body(&s, "Triple"), "Type 0 × Type 0 × Type 0");
    assert_eq!(body(&s2, "f"), "λ a. ((x : Type 0) × x × Type 1) → a");
    assert_eq!(body_of(&listing, "j"), "(def and 2)", "{listing}");
    assert_eq!(body_of(&listing, "k"), "(def Sg)", "{listing}");
    assert_eq!(body_of(&listing, "k"), "(lam g (def g))", "{listing}");
    assert_eq!(both.matches(NOTE).count(), 1, "{both}");
    assert_eq!(by_check.kind, by_trust.kind);
    assert_eq!(by_check.message, by_trust.message);
    assert_eq!(carried(&["N", "x"]), carried(&["N"]));
    assert_eq!(comments("U = \"--\" 99999999999\n"), []);
    assert_eq!(comments("U = \"{-\" 99999999999 -- c\n"), [(21, 25)]);
    assert_eq!(crate::binary::pnames(2, &env), " \"7\"@1 7");
    assert_eq!(crate::binary::pnames(2, &env), " p@2 q");
    assert_eq!(crate::editor_limit_flag_note("a mismatch"), None);
    assert_eq!(crate::session::nodes_as_a_tree(ts, &[ladder]), u64::MAX);
    assert_eq!(crate::session::nodes_as_a_tree(ts, &[three, three]), 6);
    assert_eq!(cut("((ze", 8), "((…))");
    assert_eq!(cut("a (long long long) (f (", 20), "a (…) (f (…))");
    assert_eq!(cut("f (g (h (k a b c d) b) (m (n", 20), "f (g (…) (…))");
    assert_eq!(cut("f (g (h (k a b c d) b) c d e", 20), "f (g (…) c d e…)");
    assert_eq!(cut("f x y …", 40), "f x y …");
    assert_eq!(cut("f ⦃ab⦄ c d e f g", 12), "f ⦃…⦄");
    assert_eq!(cut("f ⦃o = g a b c⦄ x", 16), "f ⦃…⦄ x");
    assert_eq!(cut("f ⦃o = g", 40), "f ⦃o = g…⦄");
    assert_eq!(cut("x : f (a b …", 40), "x : f (a b …)");
    assert_eq!(cut("x : f (a b", 40), "x : f (a b…)");
    assert_eq!(cut("λλλλλλλλλλ", 9), "λλ …");
    assert_eq!(cut(escaped, 40), escaped);
    assert_eq!(cut(small, 18), "f [] (x) (…) []");
    assert_eq!(cut(small, 24), "f [] (x) (g (…)) []");
    assert_eq!(cut(text, 12), "f (g (…))");
    assert_eq!(cut(text, 43), "f (…) {…} […]");
    assert_eq!(cut(text, 44), "f (g (…) c) {A = List (…)} [x ↦ (y z)]");
    assert_eq!(cut(text, text.len()), text);
    assert_eq!(d.sorts[0].nindices, 1);
    assert_eq!(declared(g, "D"), declared(w, "D"));
    assert_eq!(declared(g, "R"), declared(w, "R"));
    assert_eq!(deep_on_big, Ok(()));
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::IllSorted), "{e}");
    assert_eq!(e.kind, FrontErrorKind::Parse);
    assert_eq!(e.span.map(|s| s.0), Some("x \"é\\u{a}".len()), "{e}");
    assert_eq!(encode_with(&kept, g, &items, &sig).unwrap(), bytes);
    assert_eq!(err.kind, FrontErrorKind::ResourceLimit, "{err}");
    assert_eq!(err.kind, FrontErrorKind::ResourceLimit, "{err}");
    assert_eq!(err.pos.map(|(l, _)| l), Some(9), "{err}");
    assert_eq!(forbidden_what('\n'), None);
    assert_eq!(forbidden_what('a'), None);
    assert_eq!(found("c"), [found("E"), found("D")].concat());
    assert_eq!(ga.defs().len(), gb.defs().len(), "{what}: definitions");
    assert_eq!(ga.records().len(), gb.records().len(), "{what}: records");
    assert_eq!(gc.admitted_on_trust(), 0);
    assert_eq!(gc.datas().len(), 4);
    assert_eq!(gc.defs().len(), gt.defs().len());
    assert_eq!(gc.records().len(), 1);
    assert_eq!(gt.admitted_on_trust(), own.len() + 4 + 1);
    assert_eq!(hashes.iface_hash(DefId(u32::MAX)), None);
    assert_eq!(hb, shared_hash, "the binary form kept the sharing");
    assert_eq!(home.ways.to("lib.Low.no").count(), 0);
    assert_eq!(home.ways_to("lib.A.ve.@3", None), []);
    assert_eq!(home.written("lib.A.B.z"), "lib.A.B.z");
    assert_eq!(home.written("lib.Low.not"), "not");
    assert_eq!(home.written("lib.Low.not"), "not");
    assert_eq!(home.written("lib.Low.other"), "lib.Low.other");
    assert_eq!(hover.declared, "a\\u{a}b : Type 1");
    assert_eq!(indices(&k), [1], "{k}");
    assert_eq!(indices(&k), [1], "{k}");
    assert_eq!(indices(&k), [1], "{k}");
    assert_eq!(indices(&r), [0], "{r}");
    assert_eq!(indices(&r), [1], "{r}");
    assert_eq!(k, "(lam \"x@11\" (Sg (\"x@1\" (Type 0)) (y \"x@11\")))");
    assert_eq!(k, "(lam x1 (Sg (x (Type 0)) (y x1)))", "{listing}");
    assert_eq!(k, "(lam x2 (Sg (x (Type 0)) (x1 x2)))");
    assert_eq!(k, FrontErrorKind::AmbiguousName);
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::ExpectedDataType));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::ExpectedRecord));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::FieldMismatch));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert_eq!(k, FrontErrorKind::NotStrictlyPositive);
    assert_eq!(k, FrontErrorKind::Parse);
    assert_eq!(k, FrontErrorKind::Parse);
    assert_eq!(k, FrontErrorKind::Parse);
    assert_eq!(k, FrontErrorKind::UnboundName);
    assert_eq!(k, FrontErrorKind::UnboundName);
    assert_eq!(kept.kept(), 0);
    assert_eq!(kept.kept(), asked);
    assert_eq!(kind("data D : ℕ where\n").0, FrontErrorKind::UnboundName);
    assert_eq!(kind("f : Type 1\nf = (r : {}) → r.07\n").1, Some((2, 18)));
    assert_eq!(kind("T : Type 1\nT = {07 : Type 0}\n").1, Some((2, 6)));
    assert_eq!(kind("x : Type 0 Type\nx = x\n").0, FrontErrorKind::Parse);
    assert_eq!(kind("x : Type 1\n").0, FrontErrorKind::Parse); // no defining equation
    assert_eq!(kind("x : Type 1\nx = λ. x\n").0, FrontErrorKind::Parse);
    assert_eq!(kind("x : Type 1\ny = Type 0\n").0, FrontErrorKind::Parse); // signature/definition name mismatch
    assert_eq!(kind("× : Type 1\n× = Type 0\n").0, FrontErrorKind::Parse);
    assert_eq!(kind(&text("(Prim).Equiv")).0, FrontErrorKind::UnboundName);
    assert_eq!(kind(src).0, FrontErrorKind::Parse);
    assert_eq!(less.to("lib.Low.nothing").count(), 1);
    assert_eq!(lex(&src, 0, src.len()).unwrap().len(), 2 + 4 * names);
    assert_eq!(line_col("a\nλ", 3), (2, 1));
    assert_eq!(line_col(src, 13), (2, 7));
    assert_eq!(line_col(src, 4), (2, 1));
    assert_eq!(line_col(src, usize::MAX), line_col(src, src.len()));
    assert_eq!(made, ["x"]);
    assert_eq!(named(&one), named(&load(&text("x")).unwrap()));
    assert_eq!(names(&own), ["@{g}", "g.@where.h", "g.@unfolding", "g"]);
    assert_eq!(names, ["A", "pick"]);
    assert_eq!(names, ["ℕ", "two", "add", "four", "EqN", "pf"]);
    assert_eq!(numbers(&numbered), [40, 41, 42, 42, 7]);
    assert_eq!(numbers(&plain), [0; 4]);
    assert_eq!(numbers(&refused), [7]);
    assert_eq!(of("lib.App", "lib.App.f"), ["f"]);
    assert_eq!(of("lib.App.Sub", "lib.App.Sub.x"), ["S.x"]);
    assert_eq!(of("lib.Other", "lib.Other.y"), ["L.Other.y"]);
    assert_eq!(offset_of(src, 0, 1), None);
    assert_eq!(offset_of(src, 9, 1), None);
    assert_eq!(own, ["add", "two", "four", "EqN", "pf", "swap"]);
    assert_eq!(pos, Some((2, 5)));
    assert_eq!(pos, Some((4, 1)));
    assert_eq!(r(g), r(w));
    assert_eq!(r, "(Sg (x (Type 0)) (y (Sg (x (Type 0)) (z x))))");
    assert_eq!(refusal.kind, ErrorKind::ExpectedFunction);
    assert_eq!(refusal.message, crate::session::TOO_DEEP);
    assert_eq!(refusal.to_string(), "ResourceLimit: stopped");
    assert_eq!(refused.kind, ErrorKind::ResourceLimit);
    assert_eq!(refused.kind, FrontErrorKind::Parse);
    assert_eq!(s.globals().datas().get(0).unwrap().sorts.len(), 2);
    assert_eq!(s.globals().datas().len(), 2);
    assert_eq!(s.globals().records().len(), 1);
    assert_eq!(s.items().len(), 1);
    assert_eq!(s.items().len(), 1);
    assert_eq!(s.items().len(), 1);
    assert_eq!(s.items().len(), 1);
    assert_eq!(s.items().len(), 2);
    assert_eq!(s.items().len(), 2);
    assert_eq!(s.items().len(), 7);
    assert_eq!(s.type_of("bad", StackBudget::UNLIMITED).unwrap(), "ℕ");
    assert_eq!(shallow, Ok(()));
    assert_eq!(starts(src), [0, src.find("a --").unwrap()]);
    assert_eq!(starts(src), [0, src.find("g :").unwrap()]);
    assert_eq!(starts(src), [0, src.find("thm").unwrap()]);
    assert_eq!(starts(src), [0]);
    assert_eq!(starts(src), [0]);
    assert_eq!(texts("lib.App.f"), ["f"]);
    assert_eq!(texts("lib.Low.not"), ["not", "Z.not", "Longer.not"]);
    assert_eq!(texts("lib.Low.other"), [""; 0]);
    assert_eq!(texts, ["Abc.not", "Zed.not", "Longer.not"]);
    assert_eq!(these(&home.ways, &["no", "b", "Abc.not"]), None);
    assert_eq!(ways("lib.A", "lib.A.B.x"), ["x", "Q.B.x"]);
    assert_eq!(ways("lib.A", "lib.A.T"), ["T", "Q.T"]);
    assert_eq!(ways("lib.A", "lib.A.T.below"), ["Q.T.below"]);
    assert_eq!(ways("lib.A", "lib.A.w"), ["Q.w"]);
    assert_eq!(ways("lib.AB", "lib.AB.x"), [""; 0]);
    assert_eq!(ways("lib.App", "lib.App.f"), ["f"]);
    assert_eq!(ways("lib.Far", "lib.Far.y"), ["Q.y"]);
    assert_ne!(
    assert_ne!(carried(&["N"]).1, carried(&["x"]).1);
    assert_ne!(left, right);
    assert_same_items(&first, &second, "two definitions");
    assert_same_items(&s, &again, &text);
    assert_same_items(&text, &checked, "checked");
    assert_same_items(&text, &trusted, "trusted");
    b.load_items(&bytes, "", &Pool::new(0), Schedule::Fifo)
    bad[0] ^= 1;
    body: antt_terms::syntax::TmId,
    bytes.splice(at..at + 4, *b"\x04Even");
    checked
    checked.load(more).expect("checks against the loaded items");
    clause.sort_tys.pop();
    const DEEP: usize = 20_000;
    const DEPTH: usize = 100_000;
    const NAMES: [&str; 5] = ["h", "D", "c", "bad", "last"];
    const NOTE: &str = "`antt lsp` takes neither `--step-limit` nor `--memory-limit`: `antt check` \
    const STACK: usize = 2 * antt_terms::StackBudget::MARGIN;
    const STACK: usize = 4 << 20;
    const STACK: usize = 4 << 20;
    const STACK: usize = 4 << 20;
    const STACK: usize = 8 << 20;
    const STACK: usize = 8 << 20;
    const TYPES: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  cons : ℕ → ℕ → ℕ\n\n\
    crate::binary::encode(s.globals(), &item_refs(s), &|x| s.data_sig(x).cloned())
    crate::binary::print(bytes, antt_terms::StackBudget::UNLIMITED)
    crate::binary::read_back(
    crate::binary::read_back(&bytes, &g, &items, &|_| None, "").expect("reads back");
    crate::binary::read_back(&bytes, g, &item_refs(&first), &sig, "Other.").expect_err("refused");
    crate::session::MEANWHILE.set(Some(Box::new(move || {
    d: &antt_terms::globals::Def,
    d: antt_terms::syntax::DefId,
    enum Chain {
    files.sort();
    fn apply(g: &Globals, data: DataId, con: u32, args: &[TmId]) -> TmId {
    fn body(strings: &[&str], refs: &[&[u8]], item: &[u8]) -> Vec<u8> {
    fn bushy(g: &Globals, x: DataId, levels: u32) -> TmId {
    fn down<R>(frames: usize, then: &mut dyn FnMut() -> R) -> R {
    fn forged(levels: usize) -> Vec<u8> {
    fn forged(levels: usize, share: bool) -> Vec<u8> {
    fn front(n: usize) -> std::time::Duration {
    fn indices(text: &str) -> Vec<usize> {
    fn sig(g: &Globals, face: TmId) -> DataSig {
    fn sig(g: &Globals, face: TmId) -> DataSig {
    fn sig(g: &Globals, paths: usize, face: TmId) -> DataSig {
    fn src(depth: usize) -> String {
    fn src(n: usize) -> String {
    fn walk(alphabet: &[char], left: usize, text: &mut String, check: &mut impl FnMut(&str)) {
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    fn walk(dir: &std::path::Path, texts: &mut Vec<std::path::PathBuf>) {
    for &(first, last, _) in INVISIBLE {
    for &(first, last, _) in INVISIBLE {
    for (alphabet, length) in [
    for (body, col) in [
    for (c, says) in [
    for (c, t) in gc
    for (c, t) in gc.datas().iter().flatten().zip(gt.datas().iter().flatten()) {
    for (c, t) in gc.defs().iter().flatten().zip(gt.defs().iter().flatten()) {
    for (c, what) in [
    for (chain, at_most) in [
    for (class, codes) in classes {
    for (i, d) in trusted
    for (k, (a, b)) in named(&one).iter().zip(named(&other)).enumerate() {
    for (name, number) in [("lone", 14), ("a", 11), ("b", 12)] {
    for (name, written) in [
    for (other, k) in [
    for (own, alias) in [
    for (own, first, operand, bare) in [
    for (record, printed) in [
    for (refused, want) in [
    for (s, col) in [
    for (src, at, span) in [
    for (src, end) in [
    for (src, k) in [
    for (src, said) in [
    for (text, kind) in [
    for (text, line) in [
    for (text, name) in [
    for (text, states) in [
    for (trusted, (refused, faulty, kind)) in [(false, &ill_typed), (false, &taken), (true, &taken)]
    for (what, bytes) in cases {
    for (what, form) in forms {
    for (with, without) in [
    for (x, y) in ga
    for (x, y) in ga.datas().iter().flatten().zip(gb.datas().iter().flatten()) {
    for (x, y) in ga.defs().iter().flatten().zip(gb.defs().iter().flatten()) {
    for _ in 0..2 {
    for _ in 0..2 {
    for _ in 0..200 {
    for _ in 0..DEPTH {
    for at in (4..bytes.len()).step_by(bytes.len() / 97 + 1) {
    for at in 4..bytes.len() {
    for at in 4..bytes.len() {
    for at in [
    for before in [
    for body in [
    for body in [
    for c in (0..=0x10FFFF).filter_map(char::from_u32) {
    for c in (0..=0x10ffff).filter_map(char::from_u32) {
    for c in [
    for c in checked.globals().defs().iter().flatten() {
    for code in [
    for d in 0..200 {
    for d in gt.defs().iter().flatten() {
    for dep in ["add", "two", "ℕ"] {
    for dep in ["four", "add", "two"] {
    for dup in [
    for e in [&of_the_text, &of_the_items] {
    for forward in [true, false] {
    for item in &items {
    for k in 1..17 {
    for line in [
    for more in [
    for name in &names {
    for name in [
    for name in names {
    for number in ["0", "7", "12", "123456789"] {
    for number in ["00", "01", "1234567890", "9999999999"] {
    for off in 0..=src.len() + 3 {
    for off in 0..=src.len() {
    for operand in [plus, equals, not, bang, closed, unranked, ite] {
    for own in ["", "{ℓ}", "{ℓ ⊔ 0}", "{ℓ ⊔ ℓ}", "{(ℓ) + 0}"] {
    for p in ["p .\"snd\"", "p .snd", "p. \"snd\""] {
    for path in [
    for path in files {
    for path in files {
    for path in files {
    for path in texts {
    for place in places {
    for plain in ["x", "x'", "Nat·add", "◌⊕◌", "ℓ₁", "lets", "Types"] {
    for read in ["(suc zero) zero", "(zero) zero", "(ℕ.suc zero) zero"] {
    for refused in [
    for refused in [
    for src in [
    for src in [
    for src in [
    for src in [
    for src in ["ab\nλ x. 𝕀y\n\nlast", "ab\nλ x. 𝕀y\n\nlast\n", "", "\n\n"] {
    for src in texts {
    for table in [
    for table in [Digests::default, Digests::with_bound_names] {
    for text in [
    for text in [
    for text in [
    for text in others.split(' ').chain([""]) {
    for trusted in [false, true] {
    for w in INVISIBLE.windows(2) {
    for word in [
    freed.expect("a thread").join().expect("no panic");
    g: &antt_terms::Globals,
    g: &antt_terms::Globals,
    g: &antt_terms::Globals,
    let ((of_f, left, right), (of_h, other_left, other_right)) = (parts("f"), parts("h"));
    let (_, msg) = rejection("data _ (_ : Type 0) : Type 0 where\n  c : _ _\n");
    let (before, after) = (
    let (bytes, kept) = (encode_session(&first), NodeLists::default());
    let (done, answer) = std::sync::mpsc::channel();
    let (err, admitted) = std::thread::Builder::new()
    let (g, items) = (first.globals(), item_refs(&first));
    let (g, items) = (Source::of(first.globals()), item_refs(&first));
    let (g, kept) = (session.globals(), crate::digest::Digests::default());
    let (g, sig) = (first.globals(), |x| first.data_sig(x).cloned());
    let (g, stack) = (session.globals(), StackBudget::UNLIMITED);
    let (g, ts) = (second.globals(), second.globals().terms());
    let (g, w) = (some.globals(), whole.globals());
    let (g, w) = (some.globals(), whole.globals());
    let (ga, gb) = (a.globals(), b.globals());
    let (gc, gt) = (checked.globals(), trusted.globals());
    let (gd, kd) = {
    let (hand, said) = (first.into_globals().hand(), &said);
    let (k, _) = kind("data Bad : Type 0 where\n  lam : (Bad → Bad) → Bad\n");
    let (k, _) = kind("record R : Type 1 where\n  a : Type 0\n\nr : R\nr = record {b = Type 0}\n");
    let (k, _) = kind(&ill);
    let (k, _) = rejection(
    let (k, _) = rejection(
    let (k, _) = rejection(&(base.to_string() + "f : ℕ → ℕ\nf = λ ℕ. ℕ.zero\n"));
    let (k, _) = rejection(&(base.to_string() + "x : ℕ\nx = Bin.zero\n"));
    let (k, msg) = rejection("data D : Type 0 where\n  c : D\n  c : D → D\n");
    let (k, msg) = rejection("T : Type 1\nT = (c : Type 0) × (y : Type 0) → y\n");
    let (k, msg) = rejection(&(base.to_string() + "x : ℕ\nx = zero\n"));
    let (k, msg) = rejection(&(base.to_string() + "x : ℕ\nx = ℕ.twice one\n"));
    let (k, msg) = rejection(&(base.to_string() + "x : ℕ\nx = ℕ.zero {0}\n"));
    let (k, msg) = rejection(&(base.to_string() + "zero : Type 1\nzero = Type 0\n"));
    let (k, pos) = kind("a : Type 1\na = b\nb : Type 1\nb = Type 0\n");
    let (k, pos) = kind("A : Type 1\nA = Type 0\n\nU : Type 0\nU = Type 0\n");
    let (l, r, n) = (Assoc::Left, Assoc::Right, Assoc::Non);
    let (mut sent, mut at_a_seal) = (0, 0);
    let (n, large_n) = (5_000, 20_000);
    let (one, other) = (load(&text("x")).unwrap(), load(&text("y")).unwrap());
    let (one, other) = (load(TRUSTED).unwrap(), load(TRUSTED).unwrap());
    let (other, b) = (g.hand(), bytes(&["B"]));
    let (small, large) = antt_terms::with_large_stack(move |_| (walked(100), walked(800)));
    let (small, large) = antt_terms::with_large_stack(move |_| (walked(100), walked(800)));
    let (small, large) = antt_terms::with_large_stack(move |_| (walked(100), walked(800)));
    let (text, left) = crate::binary::print_passing_over(&ladder, stack).expect("comments");
    let (ty, body) = {
    let (ty, body) = {
    let (ty, body) = {
    let (ty, body) = {
    let (ty, body) = {
    let (ty, body) = {
    let (ty, body) = {
    let (ty, body) = {
    let (ty1, body, sig) = {
    let (ty1, ty0) = {
    let _ = kept.of(other.globals());
    let _ = p.term(&[], body.term().expect("a body"));
    let _ = s.load_trusted(
    let _ = |made: Made<'_>| match made {
    let a = antt_terms::with_large_stack(move |stack| {
    let a = antt_terms::with_large_stack(move |stack| {
    let a = antt_terms::with_large_stack(move |stack| {
    let a = g.lookup("A").unwrap();
    let a_tm = g.terms().add(Tm::Def(a, g.terms().level_args(&[])));
    let again = load(&alone).unwrap_or_else(|e| panic!("{alone}: {e}"));
    let again = load(&printed).expect("the print is admitted");
    let again = load(&reprinted).unwrap_or_else(|e| panic!("{e}\n{reprinted}"));
    let again = load(&reprinted).unwrap_or_else(|e| panic!("{e}\n{reprinted}"));
    let again = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
    let all = ["not", "not", "Abc", "Zed", "Longer", "a"];
    let all = s.print_all(StackBudget::UNLIMITED).unwrap();
    let all = with_what_they_mention(g, &[user], &|_| true, &|_| None);
    let all_of = |which: &[(usize, u128)]| -> Vec<_> {
    let alone = crate::session::print_def(session.globals(), pick, stack);
    let alone = print_items(g, &all, stack).expect("it is printed");
    let alone = |src: &str| {
    let ambiguous = said("t : (D1 : D2) → (D1 : D2) → D2\nt = λ D1 D1. c");
    let answers = |item: &str, operations: &[&str], literals: &[&str]| NativeAnswers {
    let any = load_under("").expect("any name");
    let arena = antt_terms::syntax::ArenaCapacity {
    let arena = antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16);
    let arena = crate::with_editor_note(full.clone(), ArenaCapacity::LARGE);
    let arena = first.globals().terms().final_lengths();
    let arity = "T {ℓ} : Type (ℓ + 1)\nT = Type ℓ\n\nnoLevels : Type 1\nnoLevels = T\n";
    let assumed = session.globals().trust_report().assumed;
    let assumed = TrustReport {
    let at = bytes.windows(3).position(|w| w == b"\x02ih").unwrap();
    let at = bytes.windows(4).position(|w| w == b"\x03Odd").unwrap();
    let at = |name: &str, taken: &[&str]| {
    let at = |name: &str, taken: &[&str]| {
    let at = |t: &str| format!("T : Type 1\nT = {t}\n");
    let bang = op("◌†", Some((n, 9)));
    let base = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\none : ℕ\none = suc zero\n\ndata Bin : Type 0 where\n  zero : Bin\n  twice : Bin → Bin\n\n";
    let before = "data D1 : Type 0 where\n  c : D1\n\ndata D2 : Type 0 where\n  c : D2\n\n";
    let before = "data N : Type 0 where\n  zero : N\n\n";
    let before = "data N : Type 0 where\n  zero : N\n\ndata B : Type 0 where\n  tt : B\n\n\
    let before = "x : Type 1\nx = Type 0\n\na : Type 1\na = Type 0\n\na' : Type 1\na' = Type 0\n\n\
    let begins = crate::binary::read_back_with(
    let binders: String = (0..40).map(|k| format!("(x{k} : Type 0) → ")).collect();
    let body = listing
    let body = s.globals().def(d).expect("a definition").body;
    let body = |body: &str| {
    let body = |name: &str| g.body_hash(g.lookup(name).expect("declared"));
    let body = |name: &str| {
    let body = |third: &str| {
    let body_of = |listing: &str, name: &str| -> String {
    let both = "a larger `--step-limit N`; if the memory limit, a larger `--memory-limit SIZE`";
    let both = crate::with_editor_note(both.into(), ArenaCapacity::LARGE);
    let built = (g.body_hash(t), g.record_hash(r));
    let by_check = load(&dup).err().expect("refused");
    let by_trust = load_trusted(&dup).err().expect("refused");
    let bytes = antt_terms::with_large_stack(|_| {
    let bytes = crate::binary::encode(&g, &[ItemRef::Data(x)], &|_| Some(other.clone()))
    let bytes = crate::binary::encode(&g, &[ItemRef::Def(d)], &|_| None).expect("encodable");
    let bytes = crate::binary::encode(&g, &[ItemRef::Def(d)], &|_| None).expect("encodable");
    let bytes = crate::binary::encode(&g, &[ItemRef::Def(d)], &|_| None).expect("encodable");
    let bytes = crate::binary::encode(&g, &[ItemRef::Def(gd), ItemRef::Def(kd)], &|_| None)
    let bytes = crate::binary::encode(&g, &[ItemRef::Record(h)], &|_| None).expect("encodable");
    let bytes = crate::binary::encode(&g, &[ItemRef::Record(r)], &|_| None).expect("encodable");
    let bytes = crate::binary::encode(&g, &items, &|_| None).expect("encodable");
    let bytes = crate::binary::encode(&g, &items, &|_| None).expect("encodable");
    let bytes = crate::binary::encode(g, &[item], &|_| None).expect("encodable");
    let bytes = encode_session(&first);
    let bytes = encode_session(&first);
    let bytes = encode_session(&load(src).expect("the text is admitted"));
    let bytes = encode_session(&load(TRUSTED).unwrap());
    let bytes = encode_session(&text);
    let bytes = encode_session(&text);
    let bytes = encode_session(&whole);
    let bytes = |names: &[&str]| {
    let carried = |taken: &[&str]| {
    let cases: Vec<(&str, Vec<u8>)> = vec![
    let chain = |n: usize| {
    let chain: String = (0..40).map(|k| format!("x{k} → ")).collect();
    let characters = [
    let checked = load(TRUSTED).unwrap();
    let classes: [(Invisible, &[u32]); 6] = [
    let closed = op("⟦◌⟧", None);
    let comments = |src: &str| -> Vec<(u32, u32)> {
    let cons = op("◌∷◌", Some((r, 5)));
    let core = crate::ide::CoreText::on(
    let d = g.add_definition("f", &[], ty, body).expect("f checks");
    let d = g.add_definition("f", &[], ty, body).expect("f checks");
    let d = g.add_definition("K", &[], ty, body).expect("K checks");
    let d = g.add_definition("K", &[], ty, body).expect("K checks");
    let d = g.add_definition("K", &[], ty, body).expect("K checks");
    let d = g.add_definition("k", &[], ty, body).expect("k checks");
    let d = g.add_definition("R", &[], ty, body).expect("R checks");
    let d = g.add_definition("R", &[], ty, body).expect("R checks");
    let d = s.globals().datas().get(1).unwrap();
    let d = s.globals().lookup(name).expect("declared");
    let datas = (0..g.datas().len() as u32).map(antt_terms::syntax::DataId);
    let declared = crate::scope::Declared::default();
    let declared = |g: &antt_terms::Globals, name: &str| match g.lookup_data(name).expect("held") {
    let deep = (0..20_000).fold("zero".to_string(), |t, _| format!("suc ({t})"));
    let deep_on_big = antt_terms::with_large_stack(|stack| {
    let def = |f: &str| {
    let def = |nodes: &[&[u8]], ty: u8, bd: u8| -> Vec<u8> {
    let depth = 100_000;
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/reject/sealed");
    let ds = a.diagnostics();
    let ds = a.diagnostics();
    let dup = format!("{NAT}two : ℕ\ntwo = zero\nfive : ℕ\nfive = suc four\n");
    let e = "data E : Type 0 where\n  e : D1 → E\n\n";
    let e = (s.load_items_trusted(&bytes(&["A", "B"]), "", grant())).expect_err("refused");
    let e = crate::binary::read_back(
    let e = load("a\\b : Type 1\n").err().expect("a backslash");
    let e = load("q : Type 1\nq = λ p.").err().expect("no body");
    let e = load("t : [⊤] → Type 1\nt = λ [⊤]. \"*\"\n")
    let e = load("t : Type 1\nt = {_ : Type 0; z : _@0}\n")
    let e = load("x : Type 1\nx = \"\\n\"\n").err().expect("no escape");
    let e = load("x : Type 1\nx = \"a\\u{a}ok (1 definition)\"\n")
    let e = load(&hit("[i = 0 ↦ base | ]")).err().expect("refused");
    let e = load(&sys("[⊤ ↦ a | ]")).err().expect("refused");
    let e = load_under("Other.").err().expect("refused");
    let e = print_listing(&ladder).expect_err("no listing");
    let e = read("\"a\n  b\"").expect_err("not closed");
    let e = read("x \"é\\u{a}\\u{61}\"").expect_err("not needed");
    let e = read(18).expect_err("refused");
    let env = ["p", "q", "p", "p"].map(|n| Bound::Name(n.into()));
    let env = [Bound::Name("7".into()), Bound::Label("7".into())];
    let env = || crate::scope::NameEnv {
    let equals = op("◌≡◌", Some((n, 4)));
    let err = std::thread::Builder::new()
    let err = std::thread::scope(|s| {
    let escaped = "h (g \"a\\\"b(\") x";
    let expected = [alone(CHURCH), alone(NAT), alone("x : Type 0\nx = x x\n")];
    let first = antt_terms::syntax::DefId(0);
    let first = g.defs().len() - 1;
    let first = load(&(def("f") + &def("h"))).expect("the text is admitted");
    let first = load(&src).unwrap();
    let first = load(TRUSTED).unwrap();
    let first = load(TRUSTED).unwrap();
    let first = load(TRUSTED).unwrap();
    let five = crate::session::items_named(g, "five")[0];
    let fixed = crate::editor_arena_full_note(full, ArenaCapacity::LARGE).unwrap();
    let forms: [(&str, &dyn Fn(Name) -> Tm); 8] = [
    let found = |name| items_named(more.globals(), name);
    let four = &ts[3];
    let four = crate::binary::encode(g, &[item("four")], &|_| None).unwrap();
    let freed = on_a_small_stack.spawn(|| {
    let from = load("A : Type 1\nA = Type 0\n\nB : Type 1\nB = Type 0\n").unwrap();
    let full = "the session's term arena is full: its table of term nodes has no room for more in the 65536 …";
    let full = crate::words::in_words(&ResourceLimitExceeded {
    let full = |table| Resource::TermArena(ArenaFull::Table { table, entries: 8 });
    let g = antt_terms::Globals::on(small);
    let g = antt_terms::Globals::on(StackBudget::UNLIMITED);
    let g = antt_terms::Globals::on(StackBudget::UNLIMITED);
    let g = first.globals();
    let g = quoted.globals();
    let g = s.globals();
    let g = session.globals();
    let g = session.globals();
    let g = session.globals();
    let g = session.globals();
    let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
    let good = body(&["f"], &[], &def(&[ty1, ty0], 0, 1));
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user;
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user;
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user;
    let grant = || antt_terms::trust::TrustedAdmission::granted_by_the_user();
    let h = g.add_assumed_definition("h", &[], a_tm).unwrap();
    let h = g.add_record(&sig).expect("H checks");
    let h = g.add_record(&sig).expect("H checks");
    let h_tm = g.terms().add(Tm::Def(h, g.terms().level_args(&[])));
    let hash = |g: &antt_terms::Globals| {
    let hashes = kept.of(g);
    let hashes = |kept: &Digests, s: &Session| {
    let hb = hash(b.globals());
    let here = said(Source::of(g));
    let hit = |b: &str| format!("data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S {b}\n");
    let hole = "h : Type 1\nh = ?\n";
    let home = Home {
    let home = Home {
    let home = Home {
    let honest = sig(&g, 1, leaf);
    let hover = (0..9).find_map(|at| a.hover(at)).expect("a hover");
    let ht = hash(t.globals());
    let id = g.lookup(&d.name).expect("held");
    let id = |body: &str| format!("N : Type 1\nN = Type 0\nq : N → N\nq = {body}\n");
    let ill = format!("{NAT}bad : ℕ\nbad = Type 0\n");
    let ill_typed = (
    let in_rec = "T {ℓ} : Type (ℓ + 1)\nT = Type ℓ\n\nrecord R : Type 1 where\n  f : T\n";
    let in_sig = "T {ℓ} : Type (ℓ + 1)\nT = Type ℓ\n\ndata D : Type 1 where\n  mk : T → D\n";
    let inner: Vec<Segment<'_>> = (numbered.concat().into_iter().chain(words))
    let invalid = FrontErrorKind::Kernel(ErrorKind::InvalidSignature);
    let ite = op("if◌then◌else◌", Some((n, 1)));
    let item = antt_terms::globals::ItemRef::Def(g.lookup("axiom").expect("declared"));
    let item = |n: &str| antt_terms::globals::ItemRef::Def(g.lookup(n).unwrap());
    let items = [ItemRef::Def(a), ItemRef::Def(h), ItemRef::Def(u)];
    let items = [ItemRef::Def(p), ItemRef::Record(h)];
    let k = body_of(&listing, "K");
    let k = body_of(&listing_of(&g, d), "K");
    let k = body_of(&listing_of(&g, d), "K");
    let kept = crate::digest::Digests::default();
    let labels = listed("R : Type 1\nR = {\"1\" : Type 0; \"01\" : Type 0; z : \"1\"}\n");
    let ladder = body(&["f", "‹…›"], &[], &def(&nodes, 0, 25));
    let large = (0..7).map(|_| front(large_n)).min().expect("runs");
    let last = format!("(Pi x{0} {ty} x{0})", DEEP - 1);
    let last = || (inner.iter().copied()).chain(symbols.map(|it| Segment::Made(Symbol(it))));
    let leaf = apply(&g, g.next_data_id(), 0, &[]);
    let left = these(&home.ways, &["x", "a", "not", "a"]).expect("two are taken");
    let less = home.ways.less(&|first| first == "not" || first == "a");
    let levels = listed("f {\"0\"} : Type (\"0\" + 1)\nf = Type \"0\"\n");
    let lex = |text: &str| -> Vec<String> {
    let limited = crate::editor_arena_full_note(full, ArenaCapacity::with_nodes(1 << 16)).unwrap();
    let lines = crate::lexer::LineMap::new(src);
    let listed = on_a_small_stack.spawn(move || {
    let listed = |src: &str| print_listing(&encode_session(&load(src).unwrap())).unwrap();
    let listed = |src: &str| print_listing(&encode_session(&load(src).unwrap())).unwrap();
    let listing = antt_terms::with_large_stack(|stack| {
    let listing = listed(
    let listing = listed(
    let listing = listed(
    let listing = listed(
    let listing = listed("data D (I : Type 0) : Type 0 where\n  c : (v : I) → (r : D I) → D I\n");
    let listing = listed("data F : Type 0 where\n  c : (r : F) → F\n");
    let listing = listing_of(&g, d);
    let listing = listing_of(&g, d);
    let listing = print_listing(&bytes).expect("the listing");
    let listing = print_listing(&bytes).expect("the listing");
    let listing = print_listing(&bytes).unwrap();
    let listing = print_listing(&bytes).unwrap();
    let listing = print_listing(&bytes).unwrap();
    let listing = print_listing(&bytes).unwrap();
    let listing = print_listing(&bytes).unwrap();
    let listing = print_listing(&bytes).unwrap();
    let listing = print_listing(&bytes).unwrap();
    let listing = std::thread::Builder::new()
    let listing_of = |g: &antt_terms::Globals, d| {
    let load = std::thread::spawn(move || {
    let load_under = |under: &str| {
    let made: Vec<String> = (home.ways_to("lib.A.B.x", None).iter())
    let map = LineMap::new(src);
    let memory = crate::words::for_the_command(&memory);
    let memory = ResourceLimitExceeded {
    let memory_shown = crate::with_editor_note(memory.clone(), ArenaCapacity::LARGE);
    let mended = body("bad : Type 1\nbad = Type 0\n");
    let minus = op("◌∸◌", Some((l, 6)));
    let more = "
    let more = load("data E | O : Type 0 where\n  z : E\n  c : O\n\ndata D : Type 0 where\n  c : D\n\nrecord R : Type 0 where\n")
    let most = crate::print::SHOWN_BYTES + 200;
    let mut asked = 0;
    let mut b = session(antt_terms::StackBudget::UNLIMITED);
    let mut bad = bytes.clone();
    let mut body = Opened::new(bytes.clone(), begins, some.globals()).expect("the tables read");
    let mut bytes = crate::binary::encode(g, &one, &|_| None).expect("encodable");
    let mut check = |src: &str| {
    let mut checked = session(antt_terms::StackBudget::UNLIMITED);
    let mut files = Vec::new();
    let mut files = Vec::new();
    let mut files: Vec<_> = (std::fs::read_dir(&dir).unwrap().flatten())
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = load("A : Type 1\nA = Type 0\n").unwrap().into_globals();
    let mut g = session(StackBudget::UNLIMITED).into_globals();
    let mut ladder = ts.add(Tm::I0);
    let mut longer = bytes.clone();
    let mut longest = 0..names.len();
    let mut names: Vec<Vec<Segment<'_>>> = last().map(|it| vec![it]).collect();
    let mut nodes: Vec<&[u8]> = vec![ty1, &[tag::VAR, 0]];
    let mut numbered = session(antt_terms::StackBudget::UNLIMITED).numbering(told);
    let mut passed = 0;
    let mut plain = session(antt_terms::StackBudget::UNLIMITED);
    let mut prints = std::collections::BTreeSet::new();
    let mut refusal = crate::refusal::Refusal::new(ErrorKind::ResourceLimit, "stopped");
    let mut refused = session(antt_terms::StackBudget::UNLIMITED).numbering(told);
    let mut renamed = bytes.clone();
    let mut s = session(antt_terms::StackBudget::UNLIMITED);
    let mut s = session(antt_terms::StackBudget::UNLIMITED);
    let mut s = session(antt_terms::StackBudget::UNLIMITED);
    let mut s = session(antt_terms::StackBudget::UNLIMITED);
    let mut s = Session::on_globals(g);
    let mut second = session(antt_terms::StackBudget::UNLIMITED);
    let mut some = session(antt_terms::StackBudget::UNLIMITED);
    let mut src = "Nat : Type 1\nNat = (N : Type 0) → (N → N) → N → N\n\nzero : Nat\nzero = λ N s z. z\n\nsuc : Nat → Nat\nsuc = λ n N s z. s (n N s z)\n".to_string();
    let mut t = Raw::Type(crate::ast::RawLevel::Num(0), sp);
    let mut texts = Vec::new();
    let mut trusted = session(antt_terms::StackBudget::UNLIMITED);
    let name = |table| match table {
    let named = |s| hashes(&Digests::with_bound_names(), s);
    let names = 400_000;
    let names = [
    let names = |items: &[antt_terms::globals::ItemRef]| -> Vec<String> {
    let names = |l: &[std::sync::Arc<str>]| l.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    let names: Vec<&str> = assumed.iter().map(|n| &**n).collect();
    let names: Vec<&str> = ts.iter().map(|t| t.name.as_str()).collect();
    let natively = TrustReport {
    let nest = (0..2_000).fold(type0, |t, _| ts.add(Tm::App(type0, t)));
    let nest = |depth: usize| format!("{}zero{}", "suc (".repeat(depth), ")".repeat(depth));
    let no_such_level = body(&["f"], &[], &def(&[ty1, &[tag::TYPE, 9]], 0, 1));
    let not = op("¬◌", Some((n, 3)));
    let numbered =
    let numbers = |s: &Session| -> Vec<u128> {
    let of = |module: &str, name: &str| -> Vec<String> {
    let of_the_items = tight()
    let of_the_text = tight().load(TRUSTED).expect_err("refused");
    let Ok(crate::ast::Clause::Data(mut clause)) = parsed else {
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let on_a_small_stack = std::thread::Builder::new().stack_size(STACK);
    let one = [antt_terms::globals::ItemRef::Def(g.lookup("one").unwrap())];
    let one = |name: &str| match items_named(g, name)[..] {
    let op = |name: &str, fixity: Option<(Assoc, u32)>| {
    let other = sig(&g, 50_000, bushy(&g, x, 18));
    let others = "@ @03 @4294967296 @-3 @3x @unfold @unfold- @unfold1 @where1 @other a@3 @3@1 @{a {a} a@{b} @{a}b";
    let own = with_what_is_named_after_it(g, sealed, &|_| None);
    let own: Vec<&str> = trusted
    let p = crate::print::Printer::of(s.globals(), StackBudget::UNLIMITED);
    let p = g.add_definition("p", &[], ty1, ty0).expect("p checks");
    let parsed = crate::parser::Parser::clause(src, &lines, 0, src.len(), stack);
    let parts = |f: &str| {
    let passes = (start("lib.Low.id", "a.id"), Default::default());
    let pf = &ts[5];
    let pf = checked.timings().iter().find(|t| t.name == "pf").unwrap();
    let pick = session.globals().lookup("pick").expect("declared");
    let places = [
    let plus = op("◌+◌", Some((l, 6)));
    let pool = crate::Pool::new(0);
    let pool = Pool::new(0);
    let pool = Pool::new(2);
    let pool = Pool::new(3);
    let printed = [
    let printed = print_items(g, &own, stack).expect("it is printed");
    let printed = quoted.print_all(stack).expect("it is printed");
    let printed = s.print_data(d.id, StackBudget::UNLIMITED).unwrap().unwrap();
    let printed = session.print_all(stack).expect("it is printed");
    let proj = |p: &str| {
    let quoted = "f \"((((\" «a(b» (g (h (k a b c)))";
    let quoted = load("\"axiom\" : Type 1\n\"axiom\" = Type 0\n").expect("a name like any other");
    let r = body_of(&listing, "R");
    let r = body_of(&listing_of(&g, d), "R");
    let r = g.add_record(&sig).expect("G checks");
    let r = g.add_record(&sig).expect("R checks");
    let r = |g: &antt_terms::Globals| g.lookup("r").and_then(|r| g.body_hash(r)).expect("r");
    let read = |levels: usize| {
    let read = |text: &str| lex(text, 0, text.len());
    let refusal = crate::words::for_the_command(&steps);
    let refusal = down(to_the_end - 8, &mut || {
    let refused = crate::binary::read_back(&bytes, g, &one, &|_| None, "").unwrap_err();
    let refused = crate::data::build_sig(src, env(), &clause, None).expect_err("refused");
    let refused = listed
    let refused = showing_a_function(&g, nest);
    let refused = within(10).expect_err("it has more nodes");
    let refused = |bytes: &[u8]| {
    let refuses = |bad: &[u8], what: &str| {
    let reprinted = s.print_all(StackBudget::UNLIMITED).unwrap();
    let reprinted = s.print_all(StackBudget::UNLIMITED).unwrap();
    let reprinted = s.print_all(StackBudget::UNLIMITED).unwrap();
    let root = op("√◌", Some((n, 8)));
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
    let s =
    let s = load(
    let s = load(
    let s = load(
    let s = load(
    let s = load(
    let s = load(
    let s = load(
    let s = load(
    let s = load(
    let s = load("-- a {- in a line comment\nU : Type 1\nU = Type 0\n").unwrap();
    let s = load("\"M.id\" {ℓ} : (A : Type ℓ) → A → A\n\"M.id\" = λ A a. a\n\n\"M.use\" : (A : Type 0) → A → A\n\"M.use\" = λ A a. \"M.id\" {0} A a\n").unwrap();
    let s = load("_ : Type 1\n_ = Type 0\n\nu : Type 1\nu = _\n").unwrap();
    let s = load("A : Type 1\nA = Type 0\n\nf : (A B : A) → Type 0\nf = λ x y. x\n").unwrap();
    let s = load("data D : Type 0 where\n  c : D\n\ndata E : D → Type 0 where\n  e : E c\n\nrecord Rc : Type 0 where\n  c : D\n  z : E D.c\n").unwrap();
    let s = load("data Even | Odd : Type 0 where\n  ezero : Even\n  esuc : Odd → Even\n  osuc : Even → Odd\n").unwrap();
    let s = load("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nnat : Type 0\nnat = ℕ\n\ndata D (ℕ : Type 0) : (n : nat) → Type 0 where\n  mk : ℕ → D ℕ (suc zero)\n  zero : D ℕ zero\n\nx : D nat (suc ℕ.zero)\nx = mk ℕ.zero\n").unwrap();
    let s = load("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ntwo : ℕ\ntwo = suc (suc zero)\n\nadd : ℕ → ℕ → ℕ\nadd = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m\n\nfour : ℕ\nfour = add two two\n\nEqN : ℕ → ℕ → Type 1\nEqN = λ m n. (P : ℕ → Type 0) → P m → P n\n\npf : EqN four (suc (suc (suc (suc zero))))\npf = λ P p. p\n").unwrap();
    let s = load("g : Type 0 → Type 0 → Type 0\ng = λ Prim B. Equiv {0} Prim B\n\ndata Fiber : Type 0 where\n  pt : Fiber\n\nx : Fiber\nx = pt\n").unwrap();
    let s = load("Nat : Type 1\nNat = (N : Type 0) → (N → N) → N → N\nidN : Nat → Nat\nidN = λ n. the (Nat → Nat) (λ m. m) n\n").unwrap();
    let s = load("record Pair (A : Type 0) (B : A → Type 0) : Type 0 where\n  fst : A\n  snd : B fst\n\nU : Type 1\nU = Type 0\n").unwrap();
    let s = load("U : Type 0 → Type 0\nU = λ \"--\". \"--\" {- a\nb -}\n").unwrap();
    let s = load("U : Type 1\nU = Type 0\n\npair : {0 : Type 1; 1 : Type 1}\npair = record {0 = Type 0; 1 = U}\n\nfst : Type 1\nfst = pair.0\n\nf : {0 : Type 1; snd : Type 1} → Type 1\nf = λ p. p.snd\n").unwrap();
    let s = load("{- {- -}\n-} -- c\nU : Type 1\nU = {- {- -} -} Type 0\n").unwrap();
    let s = load("{-- block --}\nU : Type 1\nU = Type 0\n").unwrap();
    let s = load(&(base.to_string() + "two : ℕ\ntwo = suc one\n\nb : Bin\nb = twice Bin.zero\n"))
    let s = load(&format!(
    let s = load(&vec).unwrap();
    let s = load(CHURCH).unwrap();
    let s = load(NAT).unwrap();
    let s = load(src).unwrap();
    let s = load(src).unwrap();
    let s = load(src).unwrap();
    let s = load(text).unwrap();
    let s = load_trusted(&ill).expect("admitted on trust, unchecked");
    let s = s.unwrap_or_else(|e| panic!("{}", e.message));
    let s2 = load("f : Type 1 → Type 2\nf = λ a. (a : Type 0) × (b : a) × Type 1 → a\n").unwrap();
    let said = a.refused().expect("the analysis could not go on");
    let said = a.refused().expect("the analysis did not begin");
    let said = crate::refusal::words(&showing_a_function(&g, t64), g.showing());
    let said = e.to_string();
    let said = |source: Source<'_>| {
    let said = |text: &str| {
    let says = |report: &TrustReport| crate::words::in_words(report).to_string();
    let says = |resource, bytes, limit, steps| {
    let sealed = one("g");
    let session = load(&text).unwrap();
    let session = load(CHURCH).expect("it is admitted");
    let session = load(text).expect("it is admitted");
    let session = load(text).expect("it is admitted");
    let session = load(TRUSTED).unwrap();
    let session = load(TRUSTED).unwrap();
    let session = load(TRUSTED).unwrap();
    let shallow = std::thread::Builder::new()
    let shared_hash = hash(&g);
    let shown = crate::with_editor_note(refusal.clone(), ArenaCapacity::LARGE);
    let shown = g.shown(term, Vec::new(), Vec::new());
    let shown: Vec<String> = toks.iter().map(|(t, _)| format!("{t:?}")).collect();
    let sig = {
    let sig = {
    let sig = {
    let sig = |x| first.data_sig(x).cloned();
    let sigs = Vec::from_iter(datas.map(|x| first.data_sig(x).cloned()));
    let small =
    let small = "f [] (x) (g (h a b c d e)) []";
    let small = (0..7).map(|_| front(n)).min().expect("runs");
    let small = StackBudget::at_thread_entry(2 * StackBudget::MARGIN);
    let snoc = op("◌∺◌", Some((l, 5)));
    let sp = Span { start: 0, end: 1 };
    let spine = " zero".repeat(200_000);
    let src =
    let src = "\
    let src = "\
    let src = "\"Core.Path.◌≡◌\" {ℓ} A (r.\"the\") 𝔅.pure";
    let src = "a : Type 1\na = Type 0\nb : Type 1\nb = a\nc : Type 1\nc = b\nd : Type 1\nd = c\n";
    let src = "ab\nλ x. 𝕀y\n\nlast";
    let src = "ab\nλ x. 𝕀y\n\nlast";
    let src = "data \"{-\" : Type 0 where\nthm : \"{-\"\n";
    let src = "data A : Type 0 | B : Type 0 | C : Type 0 where\n  a : A\n";
    let src = "data D : Type 0 where\n  c : D\n\na : D\na = c\n\nb : D\nb = a\n\nrecord R : Type 0 where\n  f : D\n\nlone : Type 1\nlone = Type 0\n\nr : R → D\nr = λ x. b\n";
    let src = "f = ?0-- {-\ng : Type 1\n";
    let src = "U = \"--\" {- a\nb -}\n";
    let src = "u = k \"{-\"\na -- -}\n";
    let src = "x = a.-- {- c\ny\n-}\n";
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("U = {}\n", "\"Core.Path.refl\" x.f ?0 ".repeat(names));
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let start = |node: &str, text: &str, module: bool| Start {
    let start = |node: &str, text: &str| Start {
    let start = |node: &str, text: &str| Start {
    let starts = |src: &str| -> Vec<usize> { blocks(src).iter().map(|b| b.0).collect() };
    let starts: Vec<usize> = blocks(src).iter().map(|b| b.0).collect();
    let steps = ResourceLimitExceeded {
    let steps = Some(antt_terms::store::Resource::Steps);
    let symbols = ["f", "even,odd", "h.@generated", "3,a.@generated,where"];
    let sys = |s: &str| format!("t : (A : Type 0) → (a : A) → A\nt = λ A a. {s}\n");
    let t = g.add_definition("t", &[], ty1, body).expect("t checks");
    let t = load(&text).unwrap();
    let t64 = (0..64).fold(type0, |t, _| ts.add(Tm::Pi(ts.name("_"), t, t)));
    let taken = (
    let term = ts.add(antt_terms::syntax::Tm::Lam(ts.name("x"), body));
    let text = "\
    let text = "\"a\\u{a}b\" : Type 1\n\"a\\u{a}b\" = Type 0\n\nx : Type 1\nx = \"c\\u{a}d\"\n";
    let text = "axiom A : Type 1\n\naxiom pick {α β} : (X : Type α) → (Y : Type β) → X → X\n\nuses : A → A\nuses = λ a. (pick {1, 2}) A (Type 1) a\n";
    let text = "f (g (h (k a b c d) b) c) {A = List (Vec n)} [x ↦ (y z)]";
    let text = crate::session::print_def(&g, d, StackBudget::UNLIMITED)
    let text = format!("{TRUSTED}\none : Odd\none = osuc ezero\n");
    let text = load(TRUSTED).unwrap();
    let text = load(TRUSTED).unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    let text = |body: &str| {
    let text = |x: &str| {
    let texts = [
    let texts = |name: &'static str| home.texts(name).collect::<Vec<_>>();
    let texts: Vec<&str> = home
    let texts: Vec<&str> = less.to("lib.Low.not").map(|start| &*start.text).collect();
    let there = move || said(Source::of(&hand));
    let these = |ways: &Ways, names: &[&str]| ways.less_these(names.iter().copied());
    let three = ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(Tm::I1)));
    let tight = || {
    let times = op("◌*◌", Some((l, 7)));
    let to_the_end = (1..).find(|&n| down(n, &mut || small.exhausted()));
    let to_the_end = to_the_end.expect("the budget ends");
    let toks = read("x.\"\\u{22}\" \"\".\"\" \"\"@1").unwrap();
    let toks: Vec<Tok> = lex(src, 0, src.len())
    let told = Numbering {
    let trailing = [&good[..], &[0]].concat();
    let trusted = load_trusted(TRUSTED).unwrap();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = s.globals().terms();
    let ts = s.timings();
    let ty = "(Type 0)";
    let ty0: &[u8] = &[tag::TYPE, 1];
    let ty1: &[u8] = &[tag::TYPE, 0];
    let type0 = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
    let type0 = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
    let u = g.add_definition("u", &[], a_tm, h_tm).unwrap();
    let unbound = body(&["a\nb"], &[], &def(&[ty1, &[tag::VAR, 3]], 0, 1));
    let unbound = body(&["f"], &[], &def(&[ty1, &[tag::VAR, 3]], 0, 1));
    let unbound = format!("{NAT}six : ℕ\nsix = suc fivv\n");
    let unbound = said("t : (x : D1) → D1\nt = λ x. x@2");
    let under = Home {
    let unknown = |known| NativeSelectError::Unknown {
    let unranked = op("◌⊕◌", None);
    let user = one("gh");
    let users = "f 3 03 where unfolding unfold-1 elim -1 ◌+◌ x' [ ]".split(' ');
    let v = ts.add(Tm::Var(Ix(0)));
    let vec = NAT.to_string()
    let w = |levels: &str| {
    let walked = move |n: usize| {
    let walked = |n: usize, chain: Chain| {
    let walked = |n: usize| {
    let walked = |n: usize| {
    let ways = |module: &str, name: &str| -> Vec<String> {
    let whole = load(src).expect("the text is admitted");
    let within =
    let words = "data type `Even` has no constructor `osuc`";
    let words = [
    let x = g.add_data(&honest).expect("admitted");
    load("data \"\" : Type 0 where\n  c : \"\"\n\ntwo : Type 0\ntwo = (x y : \"\") → \"\"\n")
    load("data _ (_ : Type 0) : Type 0 where\n").unwrap();
    load("symbol _\n").unwrap();
    load("t : Type 0 → 𝕀 → 𝕀 → Type 0\nt = λ A (i j : 𝕀). A\n").unwrap();
    load(&format!(
    load(&hit("[i = 0 ↦ base | i = 1 ↦ base]")).unwrap();
    load(&proj("p {- c -}.snd")).unwrap();
    load(&proj("p.\"snd\"")).unwrap();
    load(&proj("p.snd")).unwrap();
    load(&reprinted).unwrap_or_else(|e| panic!("{e}\n{reprinted}"));
    load(&sys("[⊤ ↦ a | ⊤ ↦ a]")).unwrap();
    load(&sys("[⊤ ↦ a]")).unwrap();
    longer.push(0);
    match answer.recv_timeout(std::time::Duration::from_secs(300)) {
    match load(src) {
    match load(src) {
    nodes.extend(std::iter::repeat_n(&[tag::APP, 1, 1][..], 23));
    nodes.push(&[tag::LAM, 1, 1]);
    Ok(g.def(d).and_then(|it| it.body.term()).expect("a body"))
    Ok(s)
    Ok(s)
    opened(antt_terms::Globals::on(stack))
    p.nodes_walked()
    println!(
    read_back_in(&first, &renamed).expect_err("a renamed binder read back");
    read_back_with(&kept, &bytes, g, &items, &sig, "").expect("reads back");
    refusal.limit = Some(antt_terms::store::Resource::Steps);
    refuses(&bad, "bad magic");
    refuses(&bytes[..bytes.len() - 1], "cut by one byte");
    refuses(&longer, "a trailing byte");
    renamed[at + 1] = b'j';
    s.items()
    s.load(src)?;
    s.load_items(&good, "", &Pool::new(0), Schedule::Fifo)
    s.load_trusted(
    Session::with_globals(judged(fresh))
    std::thread::Builder::new()
    std::thread::Builder::new()
    std::thread::Builder::new()
    std::thread::Builder::new()
    std::thread::scope(|scope| {
    trusted
    trusted
    use antt_ide::Analysis;
    use antt_ide::Analysis;
    use antt_ide::Analysis;
    use antt_ide::FrontEnd;
    use antt_ide::{Analysis, DefSite, TokenKind};
    use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
    use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
    use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
    use antt_terms::globals::DefBody;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::ItemRef;
    use antt_terms::globals::{DefBody, ItemRef};
    use antt_terms::globals::{NativeAnswers, TrustReport};
    use antt_terms::Globals;
    use antt_terms::Globals;
    use antt_terms::Globals;
    use antt_terms::level::Level;
    use antt_terms::native::NativeSelectError;
    use antt_terms::store::Limits;
    use antt_terms::store::Limits;
    use antt_terms::store::Limits;
    use antt_terms::store::{Limits, Resource, ResourceLimitExceeded, TOIL_PER_STEP};
    use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
    use antt_terms::syntax::ArenaCapacity;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::{ArenaCapacity, ArenaFull, ArenaTable};
    use antt_terms::syntax::{ArenaFull, ArenaTable};
    use antt_terms::syntax::{ConRef, DataId, Ix, Tm, TmId};
    use antt_terms::syntax::{ConRef, DataId, Ix, Tm, TmId};
    use antt_terms::syntax::{ConRef, DataId, Ix, Tm, TmId};
    use antt_terms::syntax::{DataId, DefId, RecordId};
    use antt_terms::syntax::{DataId, DefId, RecordId};
    use antt_terms::syntax::{DataId, Ix, Name, RecordId, Tm};
    use antt_terms::syntax::{DataId, Tm};
    use antt_terms::syntax::{Ix, Tm, TmId};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::trust::Admission;
    use antt_terms::trust::Admission;
    use antt_terms::trust::TrustedAdmission;
    use antt_terms::{Globals, store::Limits};
    use Chain::*;
    use crate::ast::RawLevel;
    use crate::ast::{Raw, Span};
    use crate::ast::{Raw, Span};
    use crate::binary::Bodyless;
    use crate::binary::Bodyless;
    use crate::binary::Bound;
    use crate::binary::Numbering;
    use crate::binary::Opened;
    use crate::binary::tag;
    use crate::binary::{NodeLists, Source, encode_with, read_back_with};
    use crate::binary::{Source, encode_with, read_back_with};
    use crate::digest::Digests;
    use crate::digest::{BoundNamesToo, Digests, hash_term};
    use crate::invisible_table::INVISIBLE;
    use crate::invisible_table::INVISIBLE;
    use crate::invisible_table::UNICODE_VERSION as version;
    use crate::lexer::blocks;
    use crate::lexer::Invisible::{self, *};
    use crate::lexer::invisible;
    use crate::lexer::LineMap;
    use crate::lexer::{block_comment_end, blocks, lex_with_comments};
    use crate::lexer::{blocks, lex_with_comments};
    use crate::lexer::{blocks, lex};
    use crate::lexer::{forbidden, forbidden_what};
    use crate::lexer::{forbidden, invisible, is_forbidden};
    use crate::lexer::{forbidden, is_forbidden};
    use crate::lexer::{forbidden, lex};
    use crate::lexer::{line_col, offset_of};
    use crate::lexer::{LineMap, line_col};
    use crate::lexer::{Tok, lex};
    use crate::lexer::{Tok, lex};
    use crate::lexer::{Tok, lex};
    use crate::names::Made::*;
    use crate::names::{is_escaped, pieces, text_name};
    use crate::names::{is_text_name, text_label, text_name};
    use crate::names::{is_text_name, text_name};
    use crate::names::{Made, Segment, segments};
    use crate::scope::{Declared, NameEnv, Scope};
    use crate::session::{
    use crate::show::cut_by_brackets as cut;
    use crate::show::{
    use crate::show::{Assoc, Fixity, Operator, Place};
    use crate::show::{Home, Item, Node, NodeId, Ref, Spelling, Term, Ways, layout};
    use crate::show::{Home, Spelling, Start, Ways};
    use crate::show::{Home, Start, Ways};
    use crate::show::{Home, Start, Ways};
    use crate::{Pool, Schedule};
    use crate::{Pool, Schedule};
    use std::fmt::Write as _;
    walk(&root, &mut files);
    walk(&root, &mut files);
    walk(&root.join("lib"), &mut texts);
    walk(&root.join("port"), &mut texts);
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
    })
    })
    })));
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
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
   snd : B}
  base : S¹
  cons : A → List A → List A
  esuc : Odd → Even
  ezero : Even
  f : B
  fst : A
  fst : A
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]
  mk : A → B → D A B
  nil  : List A
  osuc : Even → Odd
  snd : A
  snd : B
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  sup : (s : S) → (P s → W S P) → W S P
  t : B
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)
  vnil  : Vec A zero
  vnil  : Vec A zero
  zero : ℕ
  zero : ℕ
  {fst : A;   {- inline -}
"
",
",
",
",
",
";
";
";
";
";
";
";
";
#[path = "../tests/common/judged.rs"]
#[should_panic(expected = "a session other than its own")]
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
) -> (crate::hash::Digest, crate::hash::Digest) {
) -> antt_terms::Error {
) -> Result<antt_terms::syntax::TmId, crate::refusal::Refusal> {
-- a definition may span indented lines; comments may sit anywhere
-- a record type passed as an argument is not mistaken for level arguments
-- Church numerals over glued definitions
-- Type (1 ⊔ (α+1)) and Type (α+1) are the same universe
-- η over a glued definition: λ x. add x  is  add
-}
// (`crate::binary`; what a checked-module artifact's body holds — antt-elab's `artifact.rs`)
// (antt_terms::trust; `Session::load_trusted`, the text-format twin of `load_items_trusted`,
// (lexer.rs `is_forbidden`; the table is generated: tools/invisible-characters)
// ============================================================ admission on trust
// ============================================================ characters no text may hold
// ============================================================ the binary form of a module's items
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// which antt-elab's artifact loader uses for a file of the cache)
/// "Names"; the grammar in `lib.rs`): a bare name denotes the one constructor in view bearing it,
/// (`data::derive`) must not rebuild, for every field they place, the level map of every
/// (no time is asserted: a timing under load proves nothing, a test that takes minutes is seen).
/// (the middle of three here is not), a nested positional type inside a named component, and
/// 32-bit term ids can number), answers with one diagnostic and says it did not begin.
/// 5,000 vs 20,000 names may cost at most 8× (linear is 4×, such a rebuild ≈13×). The session times
/// [`crate::binary::print`] with no bound on the stack.
/// [`crate::lexer::forbidden_what`] is the first clause of the message, in each of its eleven forms.
/// [`crate::print::fields_used`] answers as [`crate::print::occurs`] does at every pair of a chain, and the printer walks a chain once: eight times the pairs, about eight
/// [`crate::show::Home::texts`]: the ways to write an item, the best first; an own item's name without the module's prefix; none for what is written whole.
/// `((x).a).a`), so it probes on its own. Tested past the parser: a hundred thousand nested Π
/// `@` in it, so the mark cannot be a name. The definitions' listings are then read back by
/// `_`, and the print reads back as the same item, also beside a top-level item named `_` (it was printed `_@0`, which
/// `axiom name {levels} : type` is one whole declaration of core text. The kernel's trust report names it, what comes after is checked
/// `build_sig` must return an error; without the check the third sort would silently take the second's type.
/// `check_characters`: none is part of a name or is skipped as white space.
/// `line_col` answers for EVERY offset: one inside a multi-byte character is that character's
/// `LineMap` positions every offset as counting newlines and characters from the start would —
/// `load_items` installs, unchecked and counted; and both install what the TEXT installed.
/// `n` names in scope.
/// `offset_of` inverts `line_col` (1-based line, character column), which `antt info` relies on.
/// `Raw`'s drop frees every subterm off a work list (`ast.rs`): six million such links, stacked,
/// `Session::load_trusted` installs exactly the table `Session::load` installs — the same items in
/// `Type 0` claimed to be a natural number — which the check rejects, is ADMITTED on trust: that
/// `what_is_printed_with_fewer_parentheses_is_read_back_as_the_same_tree`.
/// `X.c` sort `X`'s always, an ambiguous bare name is `AmbiguousName` naming the spellings, the
/// `}`, so no comment closes), a dot. The two share one walk ([`crate::lexer::piece`]), so this guards
/// `×`: the positional record type — fields `0`, `1`, … with binders for dependency, flat
/// `λ [φ].` in another field (from all of which it would prime a binder of its own). A binder inside a
/// A `--` or a `{-` opens a comment where a token could start: not inside a quoted name, a word or a
/// A binary load that is told the numbers gives them to the definitions as they stand in the bytes: the first, one more for each, and
/// a binder can be referred to (a variable is an index), so two of them in scope must not both
/// A binder gets the lowest number that is free, also after a scope has ended and beside a name
/// A body that decodes whole, and of which the kernel refuses a LATER item, admits nothing, checked
/// A chain of types each of which holds the one before it twice, as `(y : Y) → Y` does, is a small graph and a tree of 2ⁿ. The passes that ask which binders are used, and the one
/// A checked load checks a SEALED constant, and what mentions one, as the text's door does. Each text
/// A constructor that is written behind its data type, where the header brings the type under an `as` name: both formats write the
/// A constructor whose type is ONE binder group of n names is read and derived in time linear
/// A content hash leaves the names of bound variables out, and a cache's hash covers them: at each form of term that binds a name, and in
/// A core text with a forbidden character anywhere in it is refused at that character, and admits
/// A declared record's field hides a constructor, which is printed with a mark.
/// A declared record's field is written, and meant by the later fields, under the name it has, whatever
/// a definition whose body reuses one node at two occurrences keeps ONE node (and so its body
/// A definition with NO body (an assumption: what `antt check --allow-holes` admits a declaration
/// a file whose items form a chain never has two items ready at once and starts none, however
/// A label `_`, and a declared record's field `_`, that a later field means: the kernel's API alone makes them. A label binds whatever its spelling, so each is printed
/// A level as written is freed by a loop: one nested far deeper than the thread has frames for.
/// A long chain of arrows over many distinct variables, which shares nothing, is walked in proportion to its length. (The count is of nodes: it does not see what is kept for
/// A message is one line, whatever the names it states hold.
/// A module's binary form is decoded into kernel terms with no parser in front, so bytes can hold
/// a module's groups are encoded before its file), give the same bytes, and each bit flipped
/// A name as the printers write it is read back as that one name, whatever stands before and after
/// A name has one quoted spelling: whatever else a backslash does is a lexical error, and so is a backslash
/// A name reads back as the segments that it was printed from, so no two lists of segments have one print.
/// A number has one spelling, wherever it stands: `0`, or digits that do not begin with `0`, within 32 bits (docs/listing.md, "A number has one spelling too").
/// A parameter `_` binds nothing, so it does not hide a sort `_` in a constructor's type. No text can name such a parameter, so the declaration can have no
/// a path constructor's face that no text spells: one that shares its subterms level by level, or
/// A reader that knows whose items the bytes hold refuses an item named under anything else.
/// A refusal stands whether or not what it shows can be printed: it keeps its kind, and the term reads [`crate::session::TOO_DEEP`]. Here it
/// A refusal that shows `λ x. body`.
/// A session's admitted items, as the artifact writer lists them.
/// A system has no trailing bar: after `|` a face must stand. (After the FIRST face's bar the reader
/// A table of hashes makes a hash when it is first asked for, keeps it, and gives what is made anew: of every item of a
/// A term that a refusal shows is printed for so many bytes and no more ([`crate::print::SHOWN_BYTES`]), and the cut is marked. With `t₀ = Type 0`
/// A term that is read back from bytes still knows that a host has taken the short name of its data type, and knows of no other name.
/// A term's text is written once, however deep its forms nest: one buffer serves the whole term.
/// a text that does not scope admits nothing, as under a check. But an ILL-TYPED definition —
/// a text that ends with a newline (whose last, empty line exists).
/// A text that is too long gives up what stands in its innermost brackets first, so what is left shows the term's shape. A bracket in a string or in an
/// A tower of pairs that nest on the left, `((… × C) × C) × C`, is walked once too: each level is a chain of its own.
/// accepted again and prints identically. Exercises the printer's precedence, naming and
/// admits alone — the property the language server (one pool for every document) and the
/// admitted on the 1 GiB one.
/// after the first four bytes gets the same read-back answer as without kept lists.
/// against a checked one) — every one of them marked `Admission::Trusted` and counted by the
/// against a second scanner coming back; what pins the walk itself are the examples below, the
/// against its type, and the print of the session is a text that reads back to the same print. As a bare name the word is
/// among the binders.
/// An `Ext` type's boundary inside a `let`'s TYPE: its `[` re-admits equations as
/// an address-space limit, another when it is the largest; nothing for any other message.
/// An annotated λ binder names at least one variable: an empty group binds nothing, so a name dropped
/// An id says which item only within its session, so a table that has been asked about one session refuses another.
/// An item admitted on trust gets one kernel pass, the scope pass, which recurses on the term's
/// An item that nests too deep for the printing thread's stack has no listing, and the refusal says
/// An item's terms are a graph, and a text is a tree. An item that is small only as a graph is not printed, and the refusal names it and
/// and `tₖ₊₁ = tₖ → tₖ`, t₆₄ has 2⁶⁴ leaves: this ends only if neither the printer nor its passes before the first byte walk the tree.
/// and a projection takes no level arguments.
/// and after the last.
/// and between two letters.
/// and declaration hashes, level arities and mentions — what a later item's trace would record
/// and in MORE stack per level than the parser reads some shapes in (a nest of projections,
/// and so never notices: here in an external subterm of a face. Loaded on trust they are refused
/// and the audit listing, which reads the same bytes with its own reader, neither loops nor
/// Another hand takes the second item's name between a load's admission and its installing. The load is refused, and lists the first item, which is in.
/// another node than the link under none, so it is some n² / 2 nodes: eight times the links, about sixty-four times the nodes. The print is capped, as a tree of that size has to
/// Any other word of digits alone is a lexical error, and its words say what to write. (`07` was the number 7 at a label, and after a dot the
/// are freed on a 4 MiB thread; and end to end, a flat application of two hundred thousand
/// arguments read on that thread is refused by the probed scope pass and then freed.
/// artifacts). And a name whose last UTF-8 byte is 0x85 (`𝔅`) followed by `.f` is a projection:
/// as they are when checked.
/// be stale or come from a rewritten cache file; `antt info` positions a definition in another
/// be.
/// Before the first declaration stand comments and blank lines only. Anything else there belongs to
/// Below each bound that it is asked for, of index 0 and of the largest, [`crate::print::FreeIndices`] answers as [`crate::print::free_indices`] does, and so does [`crate::print::Occurs`] of each index, at every node of the types and the bodies of a text with λ, Π, pairs, `let`, a path's λ and a
/// binder `_1`. And the name the printer CHOOSES for a term's binder (a header's names, a record
/// binder before it — quadratic, ≈4 s of reading and ≈1.5 s of deriving at 100,000 names. What is
/// binder in scope has it already, and a binder called `_` is no exception: in an artifact such
/// binder that cannot be named answers to it, or to any other spelling: not the hidden dimension under
/// Block comments nest, and the lexer and the cut into declarations agree on where one ends.
/// body's names is taken. The same body with the fault mended then loads whole, in the same
/// bracket does — the elaborator writes such lets in its checked-module artifacts.
/// built as syntax directly and resolved on a 4 MiB thread is a located `ResourceLimit` error,
/// bytes by a session that took it on trust. `load_items` refuses the bytes at the text's own item
/// Bytes can give many path constructors ONE face: here fifty thousand share half a million nodes.
/// cannot help, a label under a label of the same spelling or under a header's name, the variable
/// cannot hold, where nothing is typed, and is told from its text without the parentheses by the body's hash.
/// chains, the binders of one `λ`/`⟨⟩`, a telescope — are as deep as the text is long, not as
/// characters comments are made of, the newline and a letter; those and the space; those and the
/// checks by itself. This fails if an item is listed twice or before one that it mentions, if the built-in prelude is listed, or if a
/// class never touch (the generator merges them), so the table has one spelling.
/// cofibrations (the let's type otherwise refuses `=` until its own), as every other system's
/// comes at once. This fails if the count walks the tree, or if the bound is not applied.
/// Constructor names shared between sorts in the text format (`docs/kernel/signatures.md`,
/// constructor: both words of `_ _` are the sort, and what is refused is the argument, not the head.
/// constructors, would be copied at every level: 8.2 s where this takes 0.9 s, most of it the load. No
/// Corners of the text layer, pinned.
/// could probe: a definition nested deeper than the thread's stack — here twenty thousand
/// declaration sites and declared types of top-level names, the first error at its term.
/// declaration, then each declaration), a text gives the tokens, the comments and the error that it
/// declarations reads back too, a local shadows a sort's name (the text is then a projection),
/// different threads take turns, every load ends, and what each session admits is what it
/// double quote; and what else can stand before a `--` or a `{-`: a numbered hole (there with no
/// each binder makes this test very slow.
/// Each class by representatives and by the ends of several of its ranges, with the visible
/// Each item by itself names the others by their names, which another thread looks up through a hand on the session.
/// each of the four hashes of an item.
/// each.
/// each.)
/// either kind, inside the two characters that end a block comment, before the first declaration
/// encode ∘ decode is the identity on what the kernel sees: every accept fixture's items, encoded
/// escaped name is no bracket. With nothing left to empty it is cut, at a character's boundary.
/// Every character of every antt text in `lib/` and `port/`, comments included, is one a text may
/// every other control character is refused, by a message that names it.
/// Every printer of a session goes as deep as what it prints, outside any task, and probes the budget
/// Every string is a name, and its quoted spelling reads back as it: each Unicode scalar value alone,
/// Everywhere else `@` is the extension application's, as it was.
/// fields 0, 1, 2, …; the core format accepts them in braces types, literals and projections (a
/// fields after it, so (1) no binder the printer names takes a label's spelling: `λ x. {x : Type 0;
/// file this way.)
/// file's SORT named like a builtin is what `type_of_name`/`normal_form` answer for the bare
/// fixtures and the reference checker.
/// for is not there. An item is refused while something that it mentions is missing, and can come once that is in.
/// forbids it. What came has the hashes that it has where the whole body is loaded, and the numbers that the caller named; what was not asked
/// from one would go unseen. Refused where the first name should stand, wherever the group stands
/// from the session that checked them and loaded into a fresh session, are re-checked by the
/// function of the items (encoding the re-loaded session gives the same bytes); and the audit
/// given the wrong number of level arguments: the kernel's scope pass, the one pass a trusted
/// gives read in one go. Held of every text up to a length over five small alphabets: the three
/// global that an earlier field means, of the record's own level parameter, or of the proof of a
/// Groups nested in one another's types double the reading at each level. The reader stops at the step limit, before the kernel is asked.
/// Hand-made bodies, a few bytes each after the tables, for the refusals a damaged real file is
/// hash) through encode/decode, while printing it and re-reading the text makes two.
/// Hashes that other threads make ahead are those that are made when asked for, with bound names and without.
/// have two parameters of one type, whose type nodes a flipped index can merge.
/// header on a plain `.antt` no longer makes it core — fixtures are `.core.antt` themselves).
/// hold: the rule refuses what cannot be seen, not what mathematics is written in.
/// How many nodes the plain printer's passes visit to print the body of `name`, declared in `text`.
/// identifier whatever delimiters or keyword it holds, and `x."f"` a projection — how a surface
/// if told to take such items; any other refuses the whole body and admits nothing. However
/// in n: the data-signature builder (`data::build_sig`'s `reindex`) and the kernel's derivation
/// including offset 0, line starts, the inside of a multi-byte character's line, a blank line and
/// interval endpoint; the `×` form below is how dependency is written), and prints the type as `×`.
/// is received at most 32 KiB above the end of the stack budget, and the term is a nest that the printer cannot follow on that.
/// is refused with a located `ResourceLimit` error naming the stack, and does not overflow the
/// is refused).
/// is the trust, and why the grant is made only where a user asked for it. NOT admitted are the
/// it by the wall clock, so each is the least of seven runs, against a busy machine.
/// it comes in, the kernel's trust report names it.
/// it is nested, so no parser probe bounds them and the derived drop, one frame per node,
/// it. (`{-a}` once opened a block comment and `{b-}` closed it, so that the reference checker never
/// item still gets, refuses them with a check's kind and words (docs/soundness-ledger.md I13:
/// item's header stands at the start of a line, in order. And the core text reads back as the same items.
/// keep their braces. Each printed form is re-loaded and must print identically.
/// Kept node lists change no byte and no verdict: each item encoded alone, then all of them (as
/// kernel and come out as the SAME items (hashes included); the bytes, which hold the sharing, are a
/// kernel's CHECK of the signature (whose own cost on such a telescope is a separate matter):
/// label of those characters.)
/// large the pool; a file with many independent non-trivial items starts some, and never more
/// later item, an unknown tag. Each is a `Parse` error naming the byte with nothing admitted —
/// level syntax against the parser's.
/// line this text, one line of 9.6 MB, takes minutes; at a linear one it takes no time to speak of
/// line with every qualified name quoted (a file has a line of 122 MB with 5.8 million
/// link antt-elab also load a checked file's items, and have no such flag: of those the same refusal names none.
/// listing decodes them standalone.
/// listing of them has nothing that opens or closes a comment but `--` at the start of a line, and each
/// load runs on a thread of its own, which is given far longer than it needs.
/// loaded and judged by the kernel). The hand-made cases are the next test.
/// Made from its children's texts at each node, the text of this numeral, a nest of 100,000
/// module's qualified and operator names travel through this format (antt-elab's checked-module
/// n-ary (`A × B × C` is one three-field type, `A × (B × C)` a different one), tighter
/// name — the builtin only as `Prim.Fiber`.
/// nearest name and give the indices the terms were built with. And a variable spelled like one
/// neighbors of those ends. These are facts of Unicode 15.1.0 written here by hand, so a fault in
/// nesting. Bytes can nest a term deeper than the stack where preparation reads it by work lists
/// no declaration and is refused where it starts.
/// none over the last. What the session prepares afterward gets the number that was named for that, after a body that is refused too. A load
/// not an overflow.
/// not overlap, hold only code points a `char` can be, and start above ASCII. Two ranges of one
/// nothing: in a name, a reserved word, a number, a quoted name, between tokens, in a comment of
/// numeric field cannot be referred to by name inside a braces telescope — a numeral there is an
/// Numeric field names: the surface language's anonymous Σ-types elaborate to records with
/// of `fixtures/reject/sealed` whose fault is one of typing, so that trust admits it, is sent as
/// of either.
/// of fewest names counts that nothing hides. An item's start stands for the item alone.
/// of that spelling. A record type's field label is printed as the file has it and binds in the
/// of the seven constant words always carries the mark, `F@0`, as does one that is applied; a
/// of them), so nothing may look ahead to the line's end at each token. At a cost quadratic in the
/// on a budget of 2 MiB is refused if it holds the deep term, and printed if it does not.
/// one diagnostic, the kernel's refusal with the editor's note after it, and not a panic (here
/// one is an end of the type's own name.
/// one nested deeper than the stack. The kernel reads a face by recursion when the item is
/// one of the words the listing prints for a constant, `I i0 i1 F top bot *`, whether or not a
/// One pool serving several sessions at once, load after load (`pool.rs`): callers on
/// Only antt's own programs check a core text, so a refusal at a limit there ends in the `antt` command's flag. Programs that
/// or on trust. The error names the item refused, the session holds what it held, and none of the
/// ordinary name is not.
/// ordinary program on a larger stack: a depth the 4 MiB thread refuses is read, checked and
/// outer variable, an earlier definition), a component is named only when a later one uses it
/// outside quotes that begins no native literal.
/// overflowed on a flat application of some twenty million arguments on the 1 GiB thread.
/// panics on any of them, nor lists an item with a part left out.
/// parallel oracle (pools reused across the corpus) rely on.
/// parameter's type keeps a name that only a field has. A parameter's name can be changed, and where it is,
/// parentheses on a 4 MiB thread; on the command's 1 GiB thread it takes about a million —
/// Parentheses round a head that is no point constructor make no difference (docs/listing.md, "What a name means in core text"): the two definitions have one body.
/// part. A variable from outside the type names no field.
/// per constructor is 2.6·10¹⁰ visits with the same answer at the end, so only the time tells: the
/// Per-item admission timings and what each admission read, by name (`antt check --timings`;
/// position, and one past the end is the end's. (A position comes from a span, and a span can
/// prepared. Loading such bytes ends in the kernel's refusal.
/// Print ∘ parse round trip: every definition of every accept fixture,
/// printed back from the kernel's terms (type and body) and loaded into a fresh session, is
/// printer qualifies exactly where needed and what it prints loads back, `print_all` of the
/// projection, and right after a numbered hole. The line-by-line scan that the cut used
/// Quoted names (`crate::names::text_name`): a name between double quotes is ONE
/// read `_`. Here `f = λ A _ _. v` with `v` the OUTER of the two: it reads `_`, and the inner
/// read each of these texts otherwise than the lexer.
/// read the items between two such level lists of a listing, and said yes to the rest.)
/// record of them, so an item checked against a trusted import reads what it would have read
/// reference no session holds, a string index past the table, a definition naming itself or a
/// reference to a definition has the head `def`.
/// refused, and between quotes it is a name.
/// renamed apart where the printer writes `Prim.Equiv`, so the printed file reads back; and a
/// report if it were left behind.
/// said after the refusal, are flags that `antt lsp` does not take, and `antt info` only the first.
/// says how many nearer names of its spelling to pass over: `x@1`. No name is written with a bare
/// scope pass's own is not reported): the timings record no steps and no reads.
/// sealed constant or a symbol is printed as something else.
/// session, by the same road. The body's first item has no body, so that it would show in the trust
/// session, so no two items share a place in the table.
/// session, the prelude's and a checked load's marked `Checked`; and it runs no CHECK task (the
/// Sharing inside an item survives the round trip — which the text round trip cannot promise:
/// short at many points, a trailing byte, a wrong magic — each leaves the session holding exactly
/// Some items of a body come into a session and not all (`crate::binary::Opened`), in three calls, the later items of the body first where nothing
/// such text is read back as the tree that was printed is held where the surface language is read: antt-elab's
/// suffix is in play (nor a field label of the item: the next test).
/// symbols that those mention; all that it rests on is everything that it mentions, at any remove, each after what it mentions, so that the text
/// telescope whose names are not exactly `0 … n-1` keeps its braces. Printed types re-parse to
/// Texts whose names were made to hide something from whoever reads the listing. Outside quoted names a
/// than `→`; `{0 : A; 1 : B}` written with braces is the same term and prints as `×`, while a
/// than the pool's size.
/// that asks which labels hide something, do not walk a part of it once for each number of binders above it. A closed chain is n nodes. In an open one the link under k binders is
/// that begins a line, and nowhere else; and read piece by piece (what stands before the first
/// that is told nothing leaves every definition the session's number of the moment.
/// that is: a numeral or the empty name (for which the printer of terms would invent `x`), the name of a
/// that its caller hands it. The text is loaded on the whole of a large stack. What is then asked for
/// that the file numbers itself. `DEEP` is large enough that a search costing the nest's depth at
/// the arena is smaller than the largest).
/// The audit listing can be read with no type checker: a bare name in it means the NEAREST binder
/// The audit listing of a binary body (`antt print X.oantt`) suffixes a binder's name where a
/// The body of a definition, printed as it stands.
/// The core-format editor front end, given an arena that cannot be reserved (more nodes than the
/// The core-format front end: a session whose arena fills while the text is loaded answers with
/// The cut and the lexer are linear in a line's length. antt's printer writes a whole body on one
/// The cut into declarations and the lexer read a text alike. A declaration starts at each token
/// the declaration, whose faces are that large as trees, all within seconds. Walking the face once
/// The definitions that one load reads share their equal nodes, but for their roots and what stands under a binder. Nodes that were two in one definition stay two.
/// The editor front end over the core format (crate::ide): tokens classified by resolution,
/// The empty name is a name like any other: a definition's, a binder's, a label's, a field's, a level's. No
/// The examples of docs/listing.md's two paragraphs on parentheses ("What a name means in core text"), one by one. What is read stands under a face that
/// The forms the parser builds by LOOPS — application spines, projection chains, `∧`/`∨`
/// the generator does not pass by agreeing with itself.
/// The hashes of the interface and of the body of `d`, a definition that `g` holds.
/// The kernel's builtins live in `Prim` (`docs/kernel/universe.md`): a binder named `Prim` is
/// the lexer once read the byte as the NEL space and split it.
/// The lexer refuses the same characters by itself, for a caller that has not run
/// the loader (it is refused, or — when the flip happens to give another well-formed body —
/// The loader's two doors agree as the text loader's do: `load_items_trusted` installs what
/// The lookup against a plain scan of the table, at both ends of every range and one step outside
/// the new one keeps off the fields' too.
/// The note an editor adds to a refusal at the step limit or the memory limit. The flags that set those limits, which are
/// The note an editor adds to the kernel's full-arena refusal: one wording when the arena follows
/// The parser never makes a data clause with two types for three sorts, but a Rust caller can.
/// The parser's descent is as deep as the text's nesting and runs before anything in the kernel
/// The pool starts threads only for work that can pay for them (`pool.rs`, `THREAD_START_MICROS`):
/// The printer's side of `×`: fresh binder names avoid what the component types mention (an
/// The printers decide by the lexer's own tables what stands bare: a word of the format is quoted, an
/// The reader's test of what a boundary may name walks each node once, and the kernel then refuses
/// The rejection's kind and message.
/// the same order with the same interface, body and declaration hashes (what LATER items' traces
/// the same term (the round-trip property `antt print` relies on).
/// The scope pass that lowers a parsed term to kernel terms recurses as deep as the term too,
/// the shapes that are NOT positional (one numeric field; numerals out of order or with a gap)
/// the top-level item of the name; then the built-in. Each text is well typed only under that reading.
/// The walk goes from an item's node up the tree of whole names, and behind a MODULE's start comes what is left of the name. The way
/// The ways to write an item in a module ([`crate::show::Ways`]): the best is the text of fewest names, then of fewest characters,
/// the workload's numbers come from here): one entry per admitted item in file order; a proof by computation looks
/// The writer's check of `bytes` against every item of the session they were encoded from.
/// them, and the trust report is not clean.
/// then the first in the order of the texts, in whatever order the starts were given. At a place the best counts that nothing hides.
/// they still load as the same items by every hash the kernel keeps. The two declarations added
/// this deep is listed at all. Under `n` BINDERS each binder and variable still looks through the
/// thread and abort the process, and the items before it are admitted. The same nesting is an
/// through bodies, a definition checked against a declared type only reads interfaces.
/// time is asserted, so a printer that copies would pass too: what is pinned is the text, and that a nest
/// timed is the session's preparation — reading, resolution and the kernel's derivation — not the
/// times the nodes, not sixty-four.
/// took `]`, by way of the list that may be empty, `[ ]`; after a later one it never did.)
/// tube's binders, and more free variables than are kept for a node, asked from the top down and from the leaves up.
/// two malformations this front end lets through to the kernel — a written hole `?` and an item
/// Two sessions hold THE SAME items: same names in the same order with the same interface, body
/// type by that name and the constructor by its own. One `as` name is shorter than the type's own name in bytes, one is longer than its whole name, and
/// type's field labels and `lam*`'s `*` are not chosen: they are printed as they are) is never
/// unlikely to hit: a child at distance 0 (the node itself) or past the first node, an external
/// well-scoped is established at load, well-typed is what is trusted).
/// What [`crate::words::in_words`] says of a trust report, and of each refusal of the native flag's argument, whole.
/// What [`crate::words::in_words`] says of each kind of limit, whole, with each wording that its figures choose between.
/// What `antt print FILE NAME` goes by. One declaration's items are its own, the items named after it that it mentions, and the proposition
/// What `x@k` means: the binding of the spelling `x` after `k` nearer ones: the locals, innermost first; then
/// What admission on trust still refuses, and what it does not. A name already taken is refused
/// What is said of a mark that means nothing, and of a constructor whose sort a local hides.
/// What is wrong with a REAL body is an error naming the byte, before anything is admitted: cut
/// what it held, and a text loads on top of it afterward; and a byte flipped anywhere in it never panics
/// What the lookup's binary search and its ASCII short cut rely on: the ranges are in order, do
/// which a path's type stands, nor the earlier names of `(x y : A) →`.
/// Which fields of a tuple type a print names: those that a later field's type mentions, be it the next field, a field further on, or one inside a tuple that is the last
/// Which files the core front end claims: `.core.antt`, by extension alone (an `-- expect:`
/// Which operand in operator form stands with no parentheses around it, case by case ([`crate::show::Operator::takes_bare`]). That each
/// Whichever single bit of an encoding is flipped, the writer's read-back refuses the bytes unless
/// White space is the space and the newline. Every other character of Unicode's White_Space and
/// why. (Without its stack check the listing overflows this thread, which aborts the test run.)
/// with holes by) travels in the bytes, with an item checked against it. A session reads it only
/// with the check's own words (the session's tables would otherwise hold two items of one name);
/// with the text's own kind, and admits nothing; `load_items_trusted` takes them as the sender holds
/// y : x}` whose last `x` is the λ's reads `(lam x1 (Sg (x …) (y x1)))`; and (2) where renaming
\"g.@unfolding\" : B → B
\"g.@unfolding\" = λ b. \"g.@where.h\" b
\"g.@where.h\" : B → B
\"g.@where.h\" = λ b. b
A = Type 0
add : Nat → Nat → Nat
add : ℕ → ℕ → ℕ
add : ℕ → ℕ → ℕ
add = λ m n N s z. m N s (n N s z)
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m
addEta : Nat → Nat → Nat
addEta = λ x. add x
braces : Type 1
braces = {0 : Type 0; 1 : Type 0}
center = λ A c. c.0
center {α} : (A : Type α) → IsContr' {α} A → A
const = λ A B x y. x
const CHURCH: &str = "\
const NAT: &str = "\
const TRUSTED: &str = "\
const {α β} : (A : Type α) (B : Type β) → A → B → A
data B : Type 0 where
data D (A : Type 0) (B : Type 0) : Type 0 where
data Even | Odd : Type 0 where
data S¹ : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W (S : Type 0) (P : S → Type 0) : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
EqN : ℕ → ℕ → Type 1
EqN = λ m n. (P : ℕ → Type 0) → P m → P n
five : Nat
five = λ N s z. s (s (s (s (s z))))
Fn : Type 1
Fn = Type 0 × Type 0 → Type 0
fn a_binary_load_numbers_the_definitions_as_it_is_told() {
fn a_body_of_which_a_later_item_is_refused_admits_nothing() {
fn a_caches_hash_tells_bound_names_apart_and_a_content_hash_does_not() {
fn a_chain_of_pairs_is_walked_once() {
fn a_chain_over_many_variables_is_walked_once() {
fn a_chain_that_holds_each_link_twice_is_walked_once() {
fn a_checked_load_refuses_what_the_text_of_a_sealed_constant_is_refused_for() {
fn a_clause_with_neither_one_type_nor_one_for_each_sort_is_refused() {
fn a_comment_starts_where_the_lexer_says() {
fn a_constructor_behind_a_field_is_printed_with_a_mark() {
fn a_constructor_behind_a_type_that_has_an_as_name_is_laid_out_in_both_formats() {
fn a_constructor_is_found_in_its_own_sort_alone() {
fn a_core_text_with_a_forbidden_character_is_refused_wherever_it_stands() {
fn a_damaged_binary_form_admits_nothing() {
fn a_declared_records_fields_are_printed_under_their_own_names() {
fn a_deep_level_is_freed_on_a_small_stack() {
fn a_deep_nest_is_listed() {
fn a_definition_with_no_body_is_read_only_by_a_session_told_to_take_it() {
fn a_full_arena_in_a_core_format_analysis_says_what_to_do() {
fn a_kept_hash_is_made_once_and_is_the_one_made_anew() {
fn a_limit_in_words_says_these_sentences() {
fn a_limits_flag_is_told_of_a_text_and_not_of_a_checked_files_items() {
fn a_listing_hides_nothing_behind_a_name() {
fn a_mark_passes_over_so_many_bindings() {
fn a_name_reads_back_as_its_segments() {
fn a_name_that_another_hand_takes_meanwhile_refuses_the_load() {
fn a_name_that_is_taken_goes_with_the_term_that_asks_for_it() {
fn a_name_with_a_line_end_does_not_break_a_message() {
fn a_nest_of_binder_groups_meets_the_step_limit() {
fn a_number_has_one_spelling() {
fn a_parameter_underscore_does_not_hide_a_sort_underscore() {
fn a_pool_serves_many_sessions_in_turn() {
fn a_print_too_deep_for_the_budget_in_hand_is_refused() {
fn a_refusal_prints_a_shared_term_within_a_cap() {
fn a_refusal_too_deep_to_print_keeps_its_kind() {
fn a_systems_trailing_bar_is_refused() {
fn a_table_of_hashes_serves_one_session() {
fn a_term_nested_deeper_than_the_stack_is_refused_not_overflowed() {
fn a_text_is_cut_by_its_brackets() {
fn a_tower_of_pairs_on_the_left_is_walked_once() {
fn a_trust_report_and_the_native_flags_refusals_in_words() {
fn a_tuple_types_field_is_named_where_a_later_one_mentions_it() {
fn a_wide_binder_group_is_read_and_derived_in_linear_time() {
fn a_word_of_the_format_is_quoted_and_an_ordinary_name_is_not() {
fn a_written_name_reads_back_as_itself_wherever_it_stands() {
fn admission_timings_are_recorded() {
fn an_at_sign_that_is_no_mark_applies_an_extension() {
fn an_axiom_is_read_and_printed_and_read_back() {
fn an_editor_session_that_cannot_be_opened_is_one_diagnostic() {
fn an_empty_binder_group_is_refused() {
fn an_escape_is_written_in_one_way_and_only_where_it_is_needed() {
fn an_ext_boundary_inside_a_let_type_reads_its_equations() {
fn an_item_is_written_in_the_best_way_that_nothing_hides() {
fn an_item_must_be_named_under_the_readers_prefix() {
fn an_item_that_is_too_large_as_a_tree_is_not_printed() {
fn an_item_too_deep_for_the_stack_has_no_listing() {
fn an_operand_stands_bare_by_the_two_fixities() {
fn an_underscore_that_is_meant_is_printed_as_text_that_reads_back() {
fn another_thread_writes_and_reads_back_as_the_sessions_own_does() {
fn as_it_stands(
fn ascription_can_head_an_application() {
fn assert_same_items(a: &Session, b: &Session, what: &str) {
fn block_comments_nest() {
fn body(s: &Session, name: &str) -> String {
fn builtins_print_by_their_module_and_a_files_own_name_wins_in_queries() {
fn bytes_holding_a_face_too_large_or_too_deep_to_read_are_refused() {
fn bytes_in_which_many_constructors_share_a_face_are_refused_promptly() {
fn bytes_nested_deeper_than_the_stack_are_refused_on_trust_too() {
fn church_file_loads() {
fn comments_and_reserved_words() {
fn constructors_are_written_by_their_sort_where_names_are_shared() {
fn data_declarations_parse_and_install() {
fn definitions_that_are_loaded_together_share_what_no_closure_holds() {
fn each_class_of_invisible_character_is_recognized() {
fn encode_session(s: &Session) -> Vec<u8> {
fn every_character_has_a_spelling_in_a_quoted_name() {
fn front_end_errors_have_kinds_and_positions() {
fn grouped_binders_weaken_the_shared_domain() {
fn hand_made_binary_bodies_are_refused_cleanly() {
fn hashes_made_ahead_are_those_made_when_asked_for() {
fn hashes_of(
fn helper_threads_start_only_for_parallel_slack() {
fn item_refs(s: &Session) -> Vec<antt_terms::globals::ItemRef> {
fn kept_lists_of_nodes_change_no_byte_and_no_verdict() {
fn kind(src: &str) -> (FrontErrorKind, Option<(usize, usize)>) {
fn layout_comments_and_dots() {
fn level_parameters_and_instantiation() {
fn line_col_is_total() {
fn line_map_agrees_with_counting() {
fn load(src: &str) -> Result<Session, crate::FrontError> {
fn load_trusted(src: &str) -> Result<Session, crate::FrontError> {
fn loop_built_syntax_is_freed_without_recursion() {
fn messages_about_marks_state_the_mark() {
fn nodes_walked_to_print(text: &str, name: &str) -> u64 {
fn numeric_field_names() {
fn offset_of_inverts_line_col() {
fn one_long_line_of_quoted_names_is_read_in_linear_time() {
fn opened(fresh: antt_terms::Globals) -> Session {
fn parentheses_round_a_head_that_is_no_constructor_change_nothing() {
fn print_listing(bytes: &[u8]) -> Result<String, crate::binary::DecodeError> {
fn printed_definitions_reparse_and_recheck() {
fn quoted_names_and_projections_after_multibyte_names_lex_as_one_token_each() {
fn read_back_in(s: &Session, bytes: &[u8]) -> Result<(), crate::binary::NotReadBack> {
fn read_back_passes_only_bytes_that_load_as_the_items_encoded() {
fn record_declarations() {
fn records_parse_check_and_project() {
fn rejection(src: &str) -> (FrontErrorKind, String) {
fn session(stack: StackBudget) -> Session {
fn showing_a_function(
fn sigma_notation() {
fn sigma_printing_round_trips() {
fn some_items_of_a_body_come_in_without_the_others() {
fn text_before_the_first_declaration_is_read() {
fn the_binary_form_keeps_sharing_the_text_form_loses() {
fn the_binary_form_loads_checked_or_on_trust_alike() {
fn the_binary_form_round_trips_every_fixture() {
fn the_core_front_end_claims_core_files_only() {
fn the_core_lexer_takes_no_forbidden_character_into_a_token() {
fn the_cut_into_declarations_divides_no_comment() {
fn the_editor_s_note_on_a_full_arena_says_what_to_do() {
fn the_editor_s_note_on_the_step_and_memory_limits_says_what_to_do() {
fn the_empty_name_is_a_name() {
fn the_ide_front_end_classifies_resolves_and_reports() {
fn the_invisible_lookup_agrees_with_a_scan_of_the_table() {
fn the_invisible_table_is_sorted_disjoint_and_merged() {
fn the_items_of_one_declaration_and_all_that_they_rest_on() {
fn the_libraries_hold_no_forbidden_character() {
fn the_listing_numbers_many_binders_of_one_name() {
fn the_listing_reads_rightly_by_nearest_binder_under_a_label_of_a_binders_spelling() {
fn the_listing_renames_a_binder_called_underscore_apart_like_any_other() {
fn the_remembered_free_indices_are_those_of_the_walk() {
fn the_rule_on_parentheses_example_by_example() {
fn the_scope_pass_refuses_a_term_nested_deeper_than_the_stack() {
fn the_texts_for_an_item_come_the_best_first() {
fn the_walk_goes_up_from_an_item_to_the_nearest_live_start() {
fn trusted_admission_installs_what_a_check_installs_without_checking() {
fn trusted_admission_refuses_taken_names_and_believes_types() {
fn which_character_it_is_without_the_advice() {
fn white_space_is_the_space_and_the_newline() {
four : ℕ
four : ℕ
four = add two two
four = add two two
g : (a b : A) → P a b
g = λ a b. Type 0
gap : Type 1
gap = (a : Type 0) × Type 0 × (a → a)
gh : Equiv {0} B B → B
gh = λ e. g t
hundred : Nat
hundred = mul ten ten
id = λ A x. x
idid : (A : Type 3) → A → A
idid = id {4} ((A : Type 3) → A → A) (id {3})
inLet : Type 1
inLet = let P : Type 2 = (A : Type 1) × A in Type 0
IsContr' = λ A. (c : A) × ((y : A) → Path A y c)
IsContr' {α} : (A : Type α) → Type α
K : Type 1 → Type 1
K = λ X. X
KP : Type 1
KP = K {A : Type 0; a : A}
length = λ A xs. elim List {α, α} A (λ _. List {α} A) nil (λ x xs ih. cons x ih) xs
length {α} : (A : Type α) → List {α} A → List {α} A
mentionsDef : Type 2
mentionsDef = (a : Type 1) × (x → a)
mixed : Type 1
mixed = {0 : Type 0; snd : Type 0}
mk : (N : Type 0) → N → Pointed
mk = λ N n. record {A = N; a = n}
mod judged;
mul : Nat → Nat → Nat
mul = λ m n N s z. m N (n N s) z
Nat : Type 1
Nat = (N : Type 0) → (N → N) → N → N
Nested : Type 1
nested : Type 1
nested = (p : (a : Type 0) × a) × (q : Type 0 × Type 0) × (p.0 → q.1)
Nested = Type 0 × (Type 0 × Type 0)
one : Type 1
one = {0 : Type 0}
outer : Type 1 → Type 2
outer = λ x. (y : Type 1) × (x → y) × Type 1
P : A → A → Type 2
P = λ a b. Type 1
pair : (A : Type 0)
pair = λ A B.
pf : EqN four (suc (suc (suc (suc zero))))
pf = λ P p. p
pf6 : EqN six (suc (suc (suc (suc (suc (suc zero))))))
pf6 = λ P p. p
point : (p : Pointed) → p.A
point = λ p. p.a
Pointed = {A : Type 0; a : A}
pub(crate) use judged::judged;
record Pair {ℓ} (A : Type ℓ) : Type ℓ where
record Two (A : Type 0) (B : Type 0) : Type 0 where
sealed g : Sub (B → B) [Υ \"@{g}\" ↦ \"g.@unfolding\"]
signed : Type 1
signed = {+0 : Type 0; +1 : Type 0}
six : ℕ
six = add four two
skipped : Type 1
skipped = {0 : Type 0; 2 : Type 0}
spanning an unindented line
swap : (A B : Type 0) → pair A B → pair B A
swap = λ A B p. record {fst = p.snd; snd = p.fst}
swap = λ A p. record {fst = p.snd; snd = p.fst}
swap {ℓ} : (A : Type ℓ) → Pair {ℓ} A → Pair {ℓ} A
swapped : Type 1
swapped = {1 : Type 0; 0 : Type 0}
symbol \"@{g}\" ≤ ⊤
T = Type (α + 1)
T {α} : Type ((1 ⊔ (α + 1)) + 1)
ten : Nat
ten = add five five
third : Triple → Type 0
third = λ t. t.2
threeDeep : Type 1
threeDeep = (A : Type 0) × (B : A → Type 0) × ((a : A) → B a)
Triple : Type 1
Triple = Type 0 × Type 0 × Type 0
two : ℕ
two : ℕ
two = suc (suc zero)
two = suc (suc zero)
unused : B
unused = t
use antt_terms::{ErrorKind, StackBudget};
use crate::digest::Hashed as _;
use crate::{FrontErrorKind, Session, door};
use crate::{Item, Pool, Schedule};
x : Type 2
x = Type 1
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
