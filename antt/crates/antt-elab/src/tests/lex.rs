



























                        .wrapping_add(1442695040888963407);
                        .wrapping_mul(6364136223846793005)
                    ")" => ("f (", ""),
                    "," => ("f (", " y)"),
                    "`{name}` and then `{close}`"
                    "`{name}` and then `{close}`"
                    "`{name}` and then `{close}`, in a probe or a comment"
                    "{src}"
                    "}" => ("f {x = ", ""),
                    _ => ("f {x = ", " y = z}"),
                    at_a_dot.push(text.clone());
                    char::from_digit((seed >> 33) as u32 % base, base).unwrap()
                    format!("x {field}"),
                    in_a_probe("") != in_a_probe(" ") || in_a_comment("") != in_a_comment(" ");
                    misread, kept,
                    seed = seed
                    tokens(&written(" ")),
                    tokens(&written("")),
                    tokens(&written("")).is_some(),
                    TokKind::Dot,
                    TokKind::Eof,
                    TokKind::Name,
                    TokKind::Name,
                    TokKind::Rw(Rw::Lambda),
                    toks.is_escaped(t),
                    toks.written(src, t).contains('«'),
                    vec![(TokKind::Name, "x"), (TokKind::ProjName, &field)],
                != [
                "tools/agda2antt/src/names.rs RESERVED lacks `{word}`"
                "{src:?}: {}",
                "{src:?}: {}",
                (
                ("(", ")"),
                ("(x,", ")"),
                ("{", " = x}"),
                ("{x = y;", " = z}"),
                (at, at + c.len_utf8()),
                (e.span.start as usize, e.span.end as usize),
                (item.clone(), vec![(TokKind::QName, &item)]),
                (TokKind::Name, "x")
                (TokKind::Text, src),
                (TokKind::Text, src),
                (toks.kind(t), written.to_string(), text.to_string())
                ),
                );
                );
                );
                );
                .collect();
                .collect();
                .map(|(k, _)| *k)
                .map(|_| {
                // (`b'0` with a prime is spelled as a byte is, so it is written `«b'0'»` to stay a name)
                // (and it reads back as itself, not as the spelling of another name)
                // (in plain text nothing is misread)
                ]
                assert!(
                assert!(!itself(run) || itself(&marked), "{run}: {marked}");
                assert!(is_name(&written), "{run}: {marked}");
                assert!(spaced.is_some(), "{open} {name}{close}");
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(tight != spaced, kept, "`{open}` and then `{name}`");
                at_a_dot.push(binder);
                e.message.finding()
                e.message.finding()
                e.message.finding().contains(&code),
                Err(e) => e,
                if got[..got.len().saturating_sub(1)] != meant[..] {
                let (before, after) = match close {
                let (written, text) = (toks.written(src, t), toks.text(src, t));
                let got = tokens(text).unwrap_or_default();
                let got: Vec<(TokKind, &str)> = got.iter().map(|(k, t)| (*k, t.as_str())).collect();
                let in_a_comment = |gap: &str| tokens(&format!("g {{- {} -}} h", written(gap)));
                let in_a_probe = |gap: &str| tokens(&format!("g {{! {} !}} h", written(gap)));
                let itself = |name: &str| crate::names::spelled(name) == name;
                let kept = close == "}" && close_brace_needs_a_space_after(c);
                let kept = open == "{" && open_brace_needs_a_space_before(c);
                let marked = antt_text::print::Names::suffixed(run, mark);
                let misread =
                let spaced = tokens(&format!("f {open} {name}{close}"));
                let tight = tokens(&format!("f {open}{name}{close}"));
                let written = crate::names::written(&marked);
                let written = |gap: &str| format!("{before}{name}{gap}{close}{after}");
                Ok(t) => panic!("{src:?} lexed: {:?}", t.toks),
                translator.contains(&format!("\"{word}\"")),
                }
                })
                };
            "0b2",
            "0b_",
            "0o18",
            "0o635456171177204003635000000000",
            "0x",
            "0X1F",
            "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            "0xfg",
            "1000000000000000000000000000",
            "115792089237316195423570985008687907853269984665640564039457584007913129639935",
            "1__0",
            "`0b2` is read as a numeral in binary, since it begins `0b`, and `2` is not a digit there: mend it, or, for a name, write `«0b2»`",
            "`0b_` is read as a numeral in binary, since it begins `0b`, and it has no digits",
            "`0x` is read as a numeral in hexadecimal, since it begins `0x`, and it has no digits: add some, as in `0x0`, or, for a name, write `«0x»`",
            "a numeral's prefix is written in lower case: write `0x1F`",
            "g : (b' : N → N) («'» : N) → P (b' «'»)\ng b' «'» = ?\n",
            "g : (b' : N → N) («'» : record { x : N }) → P (b' «'».x)\ng b' «'» = ?\n",
            "g : (b' : record { «'» : N }) → P b'.«'»\ng b' = ?\n",
            "in a numeral each `_` must stand alone between two digits: write `1_0`",
            "in hexadecimal, since it begins `0x`, and `g` is not a digit there",
            "in octal, since it begins `0o`, and `8` is not a digit there",
            "infixl 9 ◌'\n◌' : N → N\nx ' = x\n\ng : (b' : N) → P (b' «'»)\ng b' = ?\n",
            "P (b' «'»)",
            "P (b' «'».x)",
            "P (◌' b')",
            "P b'.«'»",
            "{marked}"
            "◌rw◌ count◌0 and◌elim◌left [◌] λ◌ ◌?a◌ ◌--◌ ◌inj◌ a__b M.◌rw◌ Sg.tail_pair_0 r .◌in◌"
            (BigNumeral, "0x1_0000_0000")
            (Comma, ","),
            (Dot, "."),
            (Dot, "."),
            (Dot, "."),
            (Dot, "."),
            (Hole, "?"),
            (HoleClose, "!}"),
            (HoleClose, "!}"),
            (HoleClose, "!}"),
            (HoleOpen, "{!"),
            (HoleOpen, "{!"),
            (HoleOpen, "{!"),
            (LBrace, "{"),
            (LInstance, "⦃"),
            (LParen, "("),
            (LParen, "("),
            (LParen, "("),
            (Name, "+-comm"),
            (Name, "-x"),
            (Name, "0A"),
            (Name, "0x≡0"),
            (Name, "0≤n"),
            (Name, "1_+_"),
            (Name, "3kg"),
            (Name, "[[◌]]"),
            (Name, "[]"),
            (Name, "[◌]"),
            (Name, "A"),
            (Name, "a--b"),
            (Name, "a__b"),
            (Name, "and◌elim◌left"),
            (Name, "count◌0"),
            (Name, "even?"),
            (Name, "f"),
            (Name, "f"),
            (Name, "f"),
            (Name, "i"),
            (Name, "i"),
            (Name, "p"),
            (Name, "p"),
            (Name, "r"),
            (Name, "r"),
            (Name, "r".to_string(), "r".to_string()),
            (Name, "t"),
            (Name, "t"),
            (Name, "w"),
            (Name, "x"),
            (Name, "x"),
            (Name, "x"),
            (Name, "x"),
            (Name, "x"),
            (Name, "x"),
            (Name, "x'"),
            (Name, "x=y"),
            (Name, "y"),
            (Name, "y"),
            (Name, "z"),
            (Name, "z"),
            (Name, "α₁")
            (Name, "λ◌"),
            (Name, "φ"),
            (Name, "∀"),
            (Name, "∣◌∣"),
            (Name, "◌--◌"),
            (Name, "◌?a◌"),
            (Name, "◌inj◌"),
            (Name, "◌rw◌"),
            (NamedHole, "?goal"),
            (Numeral(0), "0"),
            (Numeral(0), "0x0"),
            (Numeral(1000), "1_000"),
            (Numeral(31), "0b1_1111"),
            (Numeral(31), "0o37"),
            (Numeral(31), "0x1F"),
            (Numeral(31), "0x1f"),
            (Numeral(42), "42"),
            (Numeral(7), "007"),
            (Numeral(u32::MAX), "0xffff_ffff"),
            (ProjName, ".f"),
            (ProjName, ".g")
            (ProjName, ".«in»".to_string(), ".in".to_string())
            (ProjName, ".◌in◌"),
            (ProjNum(0), ".0"),
            (ProjNum(1), ".0x1"),
            (QName, "M.◌rw◌"),
            (QName, "Sg.tail_pair_0"),
            (RBrace, "}")
            (RInstance, "⦄")
            (RParen, ")"),
            (RParen, ")"),
            (Rw(self::Rw::Arrow), "→"),
            (Rw(self::Rw::Bar), "|"),
            (Rw(self::Rw::Colon), ":"),
            (Rw(self::Rw::Eq), "="),
            (Rw(self::Rw::Lambda), "λ"),
            (Rw(self::Rw::Lambda), "λ"),
            (Rw(self::Rw::Lambda), "λ"),
            (Rw(self::Rw::LBrack), "["),
            (Rw(self::Rw::RBrack), "]"),
            (Rw(self::Rw::Times), "×"),
            (Rw(self::Rw::Underscore), "_"),
            (Rw(self::Rw::Underscore), "_"),
            (Semi, ";"),
            (Text, r#""""#),
            (Text, r#""a b""#),
            (Text, r#""y""#),
            (Text, r#""λ(x).{y}""#),
            );
            );
            );
            .chain("λ→ℓ∷¬×≡₁'▢…⟦⟧".chars())
            .collect()
            .collect()
            .collect();
            .collect::<Vec<_>>(),
            .collect::<Vec<_>>(),
            .filter(|c| crate::token::is_name_char(*c))
            .flat_map(|run| alphabet.map(|c| format!("{run}{c}")))
            .into_iter()
            .into_iter()
            .iter()
            .map(|(at, name)| crate::token::bad_part_note_of(at, name))
            .map(|k| crate::token::TokIx(k as u32))
            .map(|note| crate::message::antt_syntax::parts(note.as_slice()))
            .map(|s| (s.kind, s.text.to_string(), s.span.text(src).to_string()))
            .map(|t| (t.kind, t.span.text(src).to_string()));
            .map(|t| t.2)
            .map(|t| t.2)
            .map(|t| {
            .toks
            // (the quote is a delimiter: it ends a name, and a name may follow it at once)
            ]
            ] {
            ];
            assert!(
            assert!(
            assert_eq!(
            assert_eq!(decimal(&format!("{prefix}{digits}")), number.to_string());
            assert_eq!(e.kind, SyntaxErrorKind::Parse);
            began += 1;
            e.render(src)
            ended += 1;
            for (open, close) in [
            for (text, meant) in &meant {
            for close in ["}", ")", ",", ";"] {
            for mark in [1, 2, 3, 10] {
            goals.map(crate::report::goal_type_text).collect()
            if kinds
            kinds(&then),
            let (field, item) = (format!(".{name}"), format!("M.{name}"));
            let at = src.find(c).unwrap();
            let binder = format!("λ {name}. x");
            let checked = crate::session::check_file(&src, stack);
            let code = format!("U+{:04X}", u32::from(c));
            let digits: String = (0..length)
            let e = match lex(&src) {
            let goals = checked.decls.iter().flat_map(|d| &d.goals);
            let kinds: Vec<TokKind> = (tokens(&binder).unwrap_or_default().iter())
            let meant = [
            let number = u128::from_str_radix(&digits, base).unwrap();
            let src = place.replace('·', &c.to_string());
            lex_err(marked).contains("a name with the mark `@0`"),
            one(Name, &format!("«{name}»"), name)
            read(&format!("«{name}»")),
            seg(Name, "f", "f"),
            seg(Name, "g", "g"),
            seg(Name, "in", "«in»"),
            seg(Name, "lib", "lib"),
            seg(Numeral(0), "0", "0"),
            seg(TokKind::Rw(Rw::Package), "package", "package"),
            seg(TokKind::Rw(Rw::Where), "where", "where"),
            vec![
            {
            |t| matches!(&t[..], [(TokKind::Name, all), (TokKind::Eof, _)] if all == word),
            }
            }
            }
            }
            }
            })
            };
        "(f)@1",
        "+", "[]", "even?", "a--b", "Type₁", "do'", "rw",
        "-- a · comment",
        "-·- not a comment",
        "0",
        "0x1f",
        "1_000",
        "=",
        "?",
        "?x",
        "[[◌]]",
        "[]",
        "[◌]",
        "_+_",
        "and◌elim◌left",
        "at a dot these are not read as they are meant"
        "a◌◌b",
        "count_0", "a__b", "_+_", "0x1f", "0b", "0b6a", "1_000", "1_",
        "count◌0",
        "count◌plus",
        "do", "in", "λ", "∧", "[", "|", "=", ":", "0", "42", "0x1f", "?", "?x", "--", "--x", "x",
        "do'◌",
        "Empty· : Type 0",
        "Em·pty : Type 0",
        "even?◌",
        "f 1@1",
        "f @ 1",
        "f @ x",
        "f _@2",
        "f n@0",
        "f «n»@0",
        "f@x",
        "from Data.Nat use ze·ro",
        "in",
        "max_len",
        "package",
        "Type",
        "use Data.·Nat",
        "x : Type 0·",
        "x : Type ·0",
        "x : Ty·pe 0",
        "x :· A",
        "x = ( ·)",
        "x = ?·goal",
        "x = a +· b",
        "x = a -- trailing ·",
        "x = a -·- b",
        "x = a\n·",
        "x = M.·f",
        "x = M·.f",
        "x = p .·0",
        "x = {! a · !}",
        "x = {!· !}",
        "x",
        "{- a · comment -}",
        "{- hidden end -·}\nx = a",
        "{- hidden end -·}\nx = a\n-}",
        "{- {- nested · -} -}",
        "{said:?}"
        "{·- not a comment -}",
        "«in»",
        "«package»",
        "·",
        "·Empty : Type 0",
        "λ",
        "λ◌",
        "∷◌",
        "◌+◌",
        "◌--◌",
        "◌?a◌",
        "◌do◌",
        "◌inj◌",
        "◌rw◌",
        '\u{1B}',
        '\u{1D173}',
        '\u{200A}',
        '\u{202E}',
        '\u{2800}',
        '\u{378}',
        '\u{627}',
        '\u{E000}',
        '\u{E0FFF}',
        '\u{FE0F}',
        '\u{FFFE}',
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
        ("0b0000_0000_0", "0"),
        ("0Bit", "`i` is not a digit there"),
        ("0X", "add some, as in `0x0`"),
        ("0x0", "0"),
        ("0x1_", "write `0x1`"),
        ("0x3b9aca00", "1000000000"),
        ("0x9e37_79b1_85eb_ca87", "11400714785074694791"),
        ("0X_1", "write `0x1`"),
        ("0x_1", "write `0x1`"),
        ("0xde0b6b3a7640000", "1000000000000000000"),
        ("1.0x1", "a numeral after a numeral and a dot"),
        ("1_", "write `1`"),
        ("1_000", "1000"),
        ("a«b»", "or a space before it"),
        ("a»", "with no `«` before it"),
        ("a◌b«c»", "or a space before it"),
        ("b'\\0'", "0"),
        ("b'a'", "97"),
        ("M.0b", "`0b` is read as a numeral in binary"),
        ("M.a«b»", "or a space before it"),
        ("M.«a»b", "or a space after it"),
        ("M.«deriving».g", "`deriving` is no name, escaped or not"),
        ("p .0b2", "`2` is not a digit there"),
        ("p.99999999999", "is too large for a projection"),
        ("x = \"abc", "no closing quote on its line"),
        ("x = \"abc\ny\"", "no closing quote on its line"),
        ("«?b»", "no name begins with `?`"),
        ("«?»", "no name begins with `?`"),
        ("«@3»", "`@` cannot stand in an escaped name"),
        ("«_»", "`_` is no name"),
        ("«a b»", "a space cannot stand in an escaped name"),
        ("«a", "is not closed by a `»` on its line"),
        ("«a(b)»", "`(` cannot stand in an escaped name"),
        ("«a,»", "`,` cannot stand in an escaped name"),
        ("«a.b»", "`.` cannot stand in an escaped name"),
        ("«a\n»", "is not closed by a `»` on its line"),
        ("«a»b", "or a space after it"),
        ("«a»«b»", "or a space after it"),
        ("«deriving»", "`deriving` is no name, escaped or not"),
        ("««a»»", "`«` cannot stand in an escaped name"),
        ("«»", "with no name in it"),
        ("»", "with no `«` before it"),
        ("◌«a»b", "or a space after it"),
        ('!'..='~')
        (0..toks.len() - 1)
        (r#"x = "\u{d800}""#, "no Unicode scalar value"),
        (r#"x = "a\qb""#, "no such escape"),
        )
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
        .collect()
        .collect();
        .filter(|&t| laid.kind(t) == Name)
        .filter(|(k, _)| *k != TokKind::Eof)
        .iter()
        .map(|k| crate::token::TokIx(k as u32))
        .map(|t| (t.kind, t.span.text(src)))
        .map(|t| laid.text(src, t))
        // (what to write stands within the message's first 200 bytes: docs/elaborator/s7-report-and-formatter.md §7.2)
        // ---- after an opening delimiter, and after a separator
        // ---- before a closing delimiter, and before a separator: in plain text, in a probe, in a comment
        // a prefix in upper case and a second fault: the message names the second, and any spelling that it offers is well formed
        // powers of ten, where a group of nine decimal digits is all zeros
        2
        [
        [
        ["{!", "in", "!}"]
        ["λ", "in", ".", "(", "in", "x", ")"]
        [(Name, "r"), (TokKind::ProjName, ".package")]
        [(ProjName, ".g"), (ProjNum(0), ".0"), (ProjName, ".«in»")]
        [seg(Name, "package", "«package»"), seg(Name, "x", "x")]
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
        assert!(
        assert!(!crate::fixity::is_operator_name(name), "{name}");
        assert!(crate::fixity::is_operator_name(name), "{name}");
        assert!(e.contains(says), "{src}: {e}");
        assert!(ends - begins <= 200, "{marked}: {}", ends - begins);
        assert!(lex_err(src).contains(words), "{src}: {}", lex_err(src));
        assert!(lex_err(text).contains("unexpected character `@`"), "{text}");
        assert!(said.contains("is no operator's name"), "{written}: {said}");
        assert!(said.contains(says), "{text}: {said}");
        assert!(said.len() == 1 && said[0].starts_with(shown), "{said:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(crate::token::is_name_char(c), in_a_name, "{c:?}");
        assert_eq!(crate::token::not_a_name(part).is_none(), is_name, "{part}");
        assert_eq!(decimal(written), digits, "{written}");
        assert_eq!(is_forbidden(c), !drawn && c != ' ' && c != '\n', "{c:?}");
        assert_eq!(kinds(src), vec![(TokKind::Text, src)]);
        assert_eq!(of(&format!("a.{word}"))[1].0, alone, "{word}");
        assert_eq!(of(&format!("{word}.a"))[0].0, alone, "{word}");
        assert_eq!(read(&escaped), one(Name, &escaped, name));
        assert_eq!(Rw::lookup(&format!("{word}'")), None);
        assert_eq!(Rw::lookup(word), Some(*reserved));
        assert_eq!(toks.toks[0].kind, QName, "{src}");
        at_a_dot, [""; 0],
        crate::token::bad_part_near(src, &toks.toks, toks.len())
        crate::token::part_not_a_name("x◌0b"),
        crate::token::part_not_a_name("x◌0x1f"),
        crate::token::segments(src, toks.toks[0].span)
        Err(e) => {
        errors.map(|e| e.message.finding()).collect()
        for c in characters {
        for length in 1..=longest {
        for run in longest.iter().filter(|run| is_name(run)) {
        if is_a_name(&name) {
        if is_a_name(&name) {
        if rw.is_wordlike() {
        kinds(
        kinds("( . )"),
        kinds("(x).g.0.«in»")[3..],
        kinds("0 42 ? ?goal _ {! x !} {!x!} {!!}"),
        kinds("0x1f 0x1F 0o37 0b1_1111 1_000 0x0 007 p .0x1"),
        kinds("0xffff_ffff 0x1_0000_0000"),
        kinds("0≤n 3kg 0A 0x≡0 1_+_"),
        kinds("[ | ] = : → λ _ ×"),
        kinds("[] [[◌]] +-comm x=y ∣◌∣ a--b even? x' α₁"),
        kinds("f(x,y){z;w}"),
        kinds("f⦃-x⦄-- y"),
        kinds("M.N.f Data.Nat.◌+◌"),
        kinds("r .f p .0 (.g"),
        kinds("r .package"),
        kinds("«a»-- c\nr.«in»-- c"),
        kinds("λ x y. t  (i. A)  ∀ i. φ  λ x . t"),
        kinds(r#"f "a b" "" "λ(x).{y}" x"y"z"#),
        let advice = "just outside what hides it: `let m = p x in …`";
        let alone = kinds(word)[0].0;
        let alone = lex(part).unwrap();
        let begins = said.find("a name with a mark, `x@1`,").expect(marked);
        let checked = crate::session::check_file(src, stack);
        let drawn = !(c.is_control() || c.is_whitespace());
        let e = lex_err(src);
        let ends = said.find(advice).expect(marked) + advice.len();
        let errors = checked.decls.iter().flat_map(|d| &d.errors);
        let escaped = format!("«{name}»");
        let in_a_name = drawn && !"(){}.;,@\"".contains(c);
        let is_name = alone.toks.first().is_some_and(|t| t.kind == Name);
        let mut seed = 1u64;
        let name = format!("a{c}");
        let name = format!("{c}a");
        let read = crate::token::Numeral::read(written).unwrap().unwrap();
        let said = lex_err(marked);
        let said = lex_err(text);
        let said = lex_err(written);
        let said: Vec<String> = super::with_large_stack(move |stack| {
        let src = format!("{head}{text}");
        let texts = toks
        let then = format!("{src} -- \"\n{src} {{- \" -}} x");
        let toks = lex(src).ok()?;
        let toks = lex(src).unwrap();
        let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
        let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
        lex("(p).b'0'").map(|t| t.toks[3].kind).ok(),
        longest = (longest.iter())
        matches!(toks.trivia[f.leading.0 as usize], Trivium::Comment(s) if s.text(src) == "-- header")
        matches!(toks.trivia[f.trailing.0 as usize], Trivium::Comment(s) if s.text(src) == "-- trailing")
        matches!(toks.trivia[x.leading.0 as usize], Trivium::Comment(s) if s.text(src) == "{- block {- nested -} -}")
        matches!(toks.trivia[x.trailing.0 as usize], Trivium::Comment(s) if s.text(src) == "--not-a-name")
        of("f.where.g"),
        of("package.lib.«in».0"),
        of("«package».x"),
        Ok(t) => panic!("expected a lexical error, got {:?}", t.toks),
        one(Name, "if◌«then»◌else◌", "if◌then◌else◌")
        r#""(--""#,
        r#""--""#,
        r#""-}""#,
        r#""\" -- ""#,
        r#""a -- b""#,
        r#""a -\u{2d} b""#,
        r#""a--b""#,
        r#""a{-b-}c""#,
        r#""{-""#,
        read("if◌«then»◌else◌"),
        read("r .«in»"),
        read("{! «in»!}")
        read("λ «in». («in» x)")
        read.decimal().into_owned()
        real.iter().map(|t| t.span.text(src)).collect::<Vec<_>>(),
        said.len() == 1 && said[0].contains("lands at index `λ 0a 0a' 0a'' 0a3. 0a3`"),
        Some((4, "0b", "a malformed numeral".to_string()))
        Some((4, "0x1f", "a numeral".to_string()))
        Some(texts.collect())
        Some(TokKind::ProjNum(48))
        tokens(word).is_some_and(
        toks.trivia[f.leading.0 as usize + 1],
        toks.trivia[f.leading.0 as usize..f.leading.1 as usize].len(),
        Trivium::Blank(2)
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec!["f", "x", "y"]
        vec![(LParen, "("), (Dot, "."), (RParen, ")")]
        vec![(Name, "«a»"), (QName, "r.«in»")]
        vec![(QName, "M.N.f"), (QName, "Data.Nat.◌+◌")]
        |run: &str| lex(run).is_ok_and(|t| t.toks.len() == 2 && t.toks[0].kind == TokKind::Name);
        }
        }
        }
        }
        }
        }
        }
        });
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
    // (a dot right after `)` projects, and so does one right after such a projection)
    // (it ends a name, and the language has no use for it; a mark on a name is what antt prints, and no surface syntax)
    // (kind, as written, what it spells)
    // (kind, what it spells, as it stands in the text)
    // (the mark 0 is another thing: nothing is hidden)
    // (the number of a positional field may follow a name's dot. A numeral has no fraction)
    // (the test has something to bite on: most characters can begin a name and end one)
    // (what a text comes to: its tokens, or that it is refused)
    // (what may stand before the dot is the parser's to say, so a host still finds where such a text ends)
    // `!` is an ordinary name character away from `}`
    // `f`: leading = header comment then a 2-blank-line run; trailing = the same-line comment
    // `x`: the block comment on its line leads it; `--not-a-name` trails it (`--` begins a run)
    // `{-` opens a comment even glued to a name; `--` inside a run does not
    // `λx` is one name, not λ then x (Agda's rule; the space is required)
    // a character no text may hold is refused as itself
    // a dot at end of file is a binder dot (followed by nothing)
    // a numeral too large for u32 is still one token, of a kind accepted only as a term
    // a quote in a comment is a comment's
    // a reserved word, the start of a comment, a part that is no name, two holes
    // a run with any other character is a name
    // a segment of a qualified name, first, middle or last; a projection's field
    // against Rust's own reading, at every length that fits 128 bits
    // among other tokens, each keeps its own text; brackets and a binder's dot may touch it
    // an error's span covers the whole offending character
    // an escape may touch a hole: it is one atom of an operator's name
    // an escaped quote does not end it, and what stands in it is nobody's syntax
    // and a name with such a part is no operator's; nor is one atom, whatever it holds
    // by itself the word is a reserved word like any other, and escaped a name
    // delimiters split runs without spaces
    // errors, each naming the legal shapes
    // every run of up to four of these characters
    // four nested binders all named `0a`, as the error on `g` prints them; `h` is written in that printed form and must check
    // free-standing, the same characters are reserved words
    // in a comment the two characters are text like any other
    // in a hole, whose `!}` may touch it as it may touch a run
    // one classifier: behind a dot each word is what it is alone
    // reserved words are fine as segments: generated names are spelled that way
    // right after an escape it does
    // the escape makes the difference, as it does for a word that stands alone
    // the layout pass carries the table along
    // together, an operator's name, punctuation that is a name character
    // what `not_a_name` refuses are exactly the runs that alone do not lex as a name
    // What a name cannot begin with, so that no printer writes it bare: two dashes begin a comment after a space and after a delimiter.
    // …while a lone dot with a space after it is lexically a binder dot, for the parser to reject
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
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!is_a_name("--a") && is_a_name("a--b") && is_a_name("-a"));
    assert!(began > 70 && ended > 70, "{began} {ended}");
    assert!(crate::fixity::is_operator_name("◌_+_◌"));
    assert!(is_name("0a") && !is_name("0x") && !is_name("0b1") && !is_name("1_"));
    assert!(lex_err("(.)").contains("none of those"));
    assert!(lex_err("(x.)").contains("qualified name"));
    assert!(lex_err("-- sneaky \u{202E} comment").contains("U+202E"));
    assert!(lex_err("-- split\u{2028}here").contains("U+2028"));
    assert!(lex_err("1.5").contains("no fractional part"));
    assert!(lex_err("\u{FEFF}f").contains("byte-order mark"));
    assert!(lex_err("f\r\nx").contains("carriage return"));
    assert!(lex_err("f\tx").contains("tab"));
    assert!(lex_err("f\u{00A0}x").contains("U+00A0"));
    assert!(lex_err("f\u{200B}x").contains("U+200B"));
    assert!(lex_err("p .0x1_0000_0000").contains("too large"));
    assert!(lex_err("p .99999999999").contains("too large"));
    assert!(lex_err("x = \"a\tb\"").contains("tab character"));
    assert!(lex_err("{- open").contains("unterminated"));
    assert!(lex_err("«a\u{200b}»").contains("U+200B"));
    assert!(lex_err("«a◌b»").contains("cannot stand in an escaped name"));
    assert!(lex_err("λ x.--c").contains("begins a comment"));
    assert!(matches!(
    assert!(note("a◌in◌b x").is_some_and(|n| n.contains("the part `in`")));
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
    assert_eq!((e.span.start, e.span.end), (2, 5));
    assert_eq!((real[2].line, real[2].col), (5, 0));
    assert_eq!((x.line, x.col), (4, 27));
    assert_eq!(cols, vec![(0, 0), (0, 4), (1, 2), (1, 4), (1, 5)]);
    assert_eq!(crate::names::written("--a"), "«--a»");
    assert_eq!(kinds("99999999999"), vec![(BigNumeral, "99999999999")]);
    assert_eq!(kinds("a{-c-}b"), vec![(Name, "a"), (Name, "b")]);
    assert_eq!(kinds("f.where.g"), vec![(QName, "f.where.g")]);
    assert_eq!(kinds("package"), [(TokKind::Rw(Rw::Package), "package")]);
    assert_eq!(kinds("x -- \"\ny {- \" -} z").len(), 3);
    assert_eq!(kinds("x -- «forall» » «\n{- » -} y").len(), 2);
    assert_eq!(kinds("x! !"), vec![(Name, "x!"), (Name, "!")]);
    assert_eq!(kinds("x."), vec![(Name, "x"), (Dot, ".")]);
    assert_eq!(kinds("x.0"), vec![(QName, "x.0")]);
    assert_eq!(kinds("x.1.f"), vec![(QName, "x.1.f")]);
    assert_eq!(kinds("{}.g")[2], (ProjName, ".g"));
    assert_eq!(kinds("«package»"), [(Name, "«package»")]);
    assert_eq!(kinds("λx"), vec![(Name, "λx")]);
    assert_eq!(kinds(r#""a\"b\\" "[[ ]] «""#).len(), 2);
    assert_eq!(names, ["f", "ℕ", "f", "in"]);
    assert_eq!(note("a_in_b x"), None);
    assert_eq!(note("from M use syntax sum [◌], syntax q{◌}\n\nx"), None);
    assert_eq!(note("«λ_» x"), None);
    assert_eq!(read("a_◌_b"), one(Name, "a_◌_b", "a_◌_b"));
    assert_eq!(read("M.a_b.f"), one(QName, "M.a_b.f", "M.a_b.f"));
    assert_eq!(read("M.«--»"), one(QName, "M.«--»", "M.--"));
    assert_eq!(read("M.«in».f"), one(QName, "M.«in».f", "M.in.f"));
    assert_eq!(read("M.◌_+_◌"), one(QName, "M.◌_+_◌", "M.◌_+_◌"));
    assert_eq!(read("«in».f"), one(QName, "«in».f", "in.f"));
    assert_eq!(read("◌_+_◌"), one(Name, "◌_+_◌", "◌_+_◌"));
    assert_eq!(read("◌«+»◌"), one(Name, "◌«+»◌", "◌+◌"));
    assert_eq!(read("◌«in»◌"), one(Name, "◌«in»◌", "◌in◌"));
    assert_eq!(Rw::lookup(""), None);
    for (prefix, base, longest) in [("0x", 16, 32), ("0o", 8, 42), ("0b", 2, 128)] {
    for (src, says) in [
    for (src, words) in [
    for (text, says) in [
    for (text, shown) in [
    for (word, reserved) in crate::token::RESERVED {
    for (word, rw) in crate::token::RESERVED {
    for (written, digits) in [
    for _ in 0..4 {
    for c in '\0'..='\u{7F}' {
    for c in characters() {
    for marked in ["f 1@0", "f 12@0", "f _@0"] {
    for marked in ["f n@1", "f n@12", "f n@10", "f «n»@1"] {
    for name in [
    for name in [
    for name in [
    for name in ["in", "λ", "→", ":", "=", "|", "--", "--x", "x"] {
    for part in [
    for place in places {
    for src in [
    for text in [
    for word in [
    for written in ["◌", "◌◌", "a◌◌b", "a◌◌«b»", "M.◌", "r .◌"] {
    let (mut began, mut ended) = (0, 0);
    let alphabet = ["0", "1", "a", "b", "x", "o", "X", "_", "'"];
    let characters = [
    let characters = || {
    let cols: Vec<_> = toks.toks.iter().map(|t| (t.line, t.col)).collect();
    let decimal = |written: &str| {
    let e = lex("ab\u{200B}").unwrap_err();
    let f = real[0];
    let head = "data N : Type 0 where\n  z : N\n\ndata P (n : N) : Type 0 where\n\n";
    let is_a_name = |word: &str| {
    let is_name =
    let laid = crate::layout::layout(src, lex(src).unwrap()).unwrap();
    let mut at_a_dot = Vec::new();
    let mut longest: Vec<String> = vec![String::new()];
    let names: Vec<&str> = (0..laid.len())
    let note = |src: &str| {
    let of = |src: &str| -> Vec<(TokKind, String, String)> {
    let one = |k: TokKind, w: &str, t: &str| vec![(k, w.to_string(), t.to_string())];
    let places = [
    let read = |src: &str| -> Vec<(TokKind, String, String)> {
    let real: Vec<_> = toks.toks.iter().filter(|t| t.kind != Eof).collect();
    let said: Vec<String> = super::with_large_stack(move |stack| {
    let seg = |kind, text: &str, written: &str| (kind, text.to_string(), written.to_string());
    let src = "-- header\n\n\nf -- trailing\n  {- block {- nested -} -} x --not-a-name\ny";
    let src = "\
    let src = "abbrev f : ℕ\nf = «in»\n";
    let tokens = |src: &str| -> Option<Vec<(TokKind, String)>> {
    let toks = lex("αβγ δ\n  𝕀 x").unwrap();
    let toks = lex(src).unwrap();
    let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
    let translator = include_str!("../../../../tools/agda2antt/src/names.rs");
    let x = real[1];
    match lex(src) {
    toks.toks
    use antt_text::lexer::is_forbidden;
    use antt_text::show::{close_brace_needs_a_space_after, open_brace_needs_a_space_before};
    use TokKind::*;
    use TokKind::*;
    use TokKind::*;
    use TokKind::*;
    use TokKind::*;
    use TokKind::*;
    use TokKind::*;
    use TokKind::*;
    use TokKind::{Name, Numeral, QName};
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
    };
  suc : ℕ → ℕ
  zero : ℕ
";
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lexer tests (spec §2.1, docs/elaborator/s2-lexing-layout-mixfix.md).
/// [`antt_text::show::open_brace_needs_a_space_before`] and [`antt_text::show::close_brace_needs_a_space_after`], checked against the lexer. Names that begin
/// [`crate::token::segments`] says of each segment of a dotted name what the lexer says of the same word where it stands alone.
/// `)`, `,` and `;`, in plain text, in a probe and in a comment. Tight and with a space, the tokens are to be the same except where the two functions say
/// `b' '` is the byte 32, so a print that has the name `'` behind the name `b'` writes it escaped. Behind a dot a byte is a place.
/// `M.f`, `λ x. t`), each such name is to give the token that is meant.
/// A quoted text is one token, quotes and all. How it is read: `antt_text::quoted`, with its own tests.
/// A syntax error's note on the nearest name with a part that is no name passes over a name written
/// An escaped name, `«in»` (§2.1): one name, whatever it spells. The token's span is the whole of
/// antt's printers tell variables of one name apart by a mark at the end: `x x' x'' x3`.
/// character. (`·` marks the place. The classes themselves are tested beside the table.)
/// checker holds the names antt's own text declares and binds to: tests/scope.rs.)
/// each part between `_` places be a name is a rule of antt's operator notation, which the scope
/// escaped, which is not held to that rule, and over the name of a syntax behind a word.
/// every kind of place a surface text has: each is an error that names the character, at the
/// In a quoted text nothing begins a comment (spec §2.1), and after it a comment does.
/// never emits one as an identifier.
/// One character of each class of `antt-text`'s table, a control character and an odd space, in
/// otherwise. So if the lexer comes to read one of these pairs as one token, this test fails. At a dot, which is written tight on purpose (`x .f`,
/// The keyword list that the Agda translator keeps by hand names every reserved word that is spelled like a name, so that it
/// The lexer has no rule on the parts of a name: `_` is a name character like another to it. (That
/// The lexer's tables give the same answers as the rules they were built from.
/// What is no escape: each is an error at the place that is wrong.
/// what is written; its text is the name.
/// with each character (ASCII and some beyond) are written after `{`, `(`, `,` and `;`, in plain text. Names that end with it are written before `}`,
data ℕ : Type 0 where
fn a_comment_does_not_begin_in_a_quoted_text() {
fn a_forbidden_character_is_refused_wherever_it_stands() {
fn a_name_with_a_printers_mark_is_still_a_name() {
fn a_names_parts_are_not_the_lexers_business() {
fn a_numeral_has_four_bases_and_separators() {
fn a_numerals_decimal_digits() {
fn a_quoted_text_is_one_token() {
fn an_escaped_name_is_one_name_whatever_it_spells() {
fn columns_count_code_points() {
fn comments_and_trivia() {
fn kinds(src: &str) -> Vec<(TokKind, &str)> {
fn lex_err(src: &str) -> String {
fn names_are_maximal_runs() {
fn no_print_makes_a_byte_of_two_names() {
fn numerals_holes_placeholder() {
fn places_and_parts_alternate() {
fn refused_characters() {
fn the_four_dots() {
fn the_lexer_says_what_a_brace_is_kept_from() {
fn the_note_on_a_bad_part_passes_over_an_escaped_name() {
fn the_segments_of_a_dotted_name_are_classified_as_words_that_stand_alone() {
fn the_tables_of_characters_and_words_follow_their_rules() {
fn the_translators_keyword_list_names_every_reserved_word() {
fn what_an_escape_may_not_be() {
g : Id (ℕ → ℕ → ℕ → ℕ → ℕ) (λ 0a. λ 0a. λ 0a. λ 0a. 0a) (λ a b c d. a)
g = refl
h : ℕ → ℕ → ℕ → ℕ → ℕ
h = λ 0a 0a' 0a'' 0a3. 0a3
use crate::error::SyntaxErrorKind;
use crate::token::{Rw, TokKind, Trivium, lex};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
