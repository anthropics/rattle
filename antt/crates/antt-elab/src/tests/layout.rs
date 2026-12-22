
















                .find(|&k| (k == 0 || toks[k].0 > toks[k - 1].0) && toks[k].1 == c);
                .rev()
                _ => t.span.text(src).to_string(),
                TokKind::Eof => "$".to_string(),
                TokKind::VClose => "⟩".to_string(),
                TokKind::VOpen => "⟨".to_string(),
                TokKind::VSep => ";;".to_string(),
             put the members under it"
             would be, but that header does not end in `where`; write `mod _ (…) where` and \
            "2:3: Layout: this line is indented under the header at 1:1 as a member \
            "{text}{said}"
            .collect::<Vec<_>>()
            .join(" ");
            .map(|t| match t.kind {
            .map_err(|e| e.message.to_string())
            .wrapping_add(1442695040888963407);
            .wrapping_mul(6364136223846793005)
            [0, 2, 4, 4, 6, 9][rnd(6)]
            _ => t.span.text(src).to_string(),
            antt_terms::StackBudget::UNLIMITED,
            assert_eq!(e.kind, SyntaxErrorKind::Layout, "{}", e.render(src));
            assert_eq!(heads.last_at(c), search, "token {i}, column {c}");
            column: 10,
            column: 10,
            crate::plugin::Plugins::default(),
            e.render(src)
            end: src.len() as u32,
            end: src.len() as u32,
            end: src.len() as u32,
            format!("⟨ x = y ;; {mark}record R {{ x : do ⟨ a ; b ⟩ }} : T where ⟨ ⟩ ⟩ $")
            heads.record(col, i);
            indent: 0,
            indent: 0,
            lay(&format!("x = y\n{mark}record R {{x : do a ; b}} : T where")),
            let search = (0..i)
            lex_stretch(src, at, &[], &LineMap::new(src), crate::token::Guests::NONE).unwrap();
            line += u32::from(i > 0);
            said.contains("would be read as part of the inner block above"),
            start: "ensures { ".len() as u32,
            start: "ensures { ".len() as u32,
            start: from as u32,
            TokKind::Eof => "$".to_string(),
            TokKind::VClose => "⟩".to_string(),
            TokKind::VOpen => "⟨".to_string(),
            TokKind::VSep => ";;".to_string(),
            toks[i - 1].1 + 1 + rnd(3) as u32
            })
        "  (a)\n".repeat(n),
        "  a\n".repeat(n)
        "  f\nx\n      (y\nz)\n [ φ ↦ a\n| ψ ↦ b ]",
        "(f\n",
        "a = do\n            ⟦p\nq⟧ → do do w\n            x\n",
        "a = do\n          (⟦p\nq⟧ → do w\n        x)\n          y\n",
        "a = do\n          ⟦p q⟧ → do w\n          x\n",
        "a = do\n          ⟦p\nq⟧ → (do w)\n          x\n",
        "a = do\n          ⟦p\nq⟧ → do w do\n          x\n",
        "a = do\n          ⟦p\nq⟧ → do w\n            x\n",
        "a = do\n          ⟦p\nq⟧ → do w\n          x\n",
        "a = do\n          ⟦p\nq⟧ → do w\n         x\n",
        "a = do\n          ⟦p\nq⟧ → do w\nb = c\n",
        "a = do\n        ⟦p\nq⟧ → do w\n        x\n",
        "a = do\n  ⟦p\nq⟧ → do w\n  x\n",
        "do ⟨ d ← p ;; a ← q ;; after λ _ . do ⟨ e ← p ;; claim e a d ⟩ ⟩ $"
        "do ⟨ p ← q ; v ← regain p ; after λ r . do ⟨ claim r v ; hold p ⟩ ⟩ $"
        "f where\n  x",
        "f x",
        "g ( do ⟨ a ;; b ⟩ ) c $"
        "mod _ where\n          a = ⟦p\nq⟧ where b = c\n          d = e\n",
        "mod _\n{}  ( where )\n{}",
        "mutual\n  x\ny",
        "this line, at column 11, would be read as part of the inner block above, which begins at column 9 behind a bracket of several lines, and not of the block around it. Begin the inner block on a line of its own, indented past column 11; a `do` block may also stand in parentheses",
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "{e}"
        "⟨ data B : T where ⟨ tt : B ;; ff : B ⟩ ⟩ $"
        "⟨ data B : T where ⟨ tt ff : B ⟩ ;; x : B ⟩ $"
        "⟨ data E : T where ⟨ ⟩ ;; f : E ⟩ $"
        "⟨ data N : T where ⟨ z : N ;; s : N → N ⟩ ;; f : N ;; f = s z ⟩ $"
        "⟨ f = ( do ⟨ a ;; b ⟩ , c ) ⟩ $"
        "⟨ f = ( do ⟨ g ( a , b ) ;; [ φ ↦ c | ψ ↦ d ] ⟩ ) ⟩ $"
        "⟨ f = do ⟨ a ; b ;; c ; d e ⟩ ;; g = h ⟩ $"
        "⟨ f = do ⟨ a ; k ( λ r . do ⟨ b ; c ⟩ ) ; d ⟩ ⟩ $"
        "⟨ f = do ⟨ a ; k do ⟨ b ;; c ⟩ ; d ⟩ ⟩ $"
        "⟨ f = do ⟨ a ; k λ r . do ⟨ b ; c ⟩ ⟩ ⟩ $"
        "⟨ f = do ⟨ a ;; b ⟩ where ⟨ a = c ⟩ ⟩ $"
        "⟨ f = do ⟨ a ;; b ⟩ where ⟨ a = c ⟩ ⟩ $"
        "⟨ f = do ⟨ g ( a b ) ;; c ⟩ ⟩ $"
        "⟨ f = do ⟨ let x = a in x ;; b ⟩ ⟩ $"
        "⟨ f = do ⟨ x ← a ;; b c ⟩ ;; g = c ⟩ $"
        "⟨ f = do ⟨ x ← a ;; b ⟩ ;; g = c ⟩ $"
        "⟨ f = do ⟨ x ← a ;; k λ _ . do ⟨ y ← b ;; c ⟩ ;; d ⟩ ⟩ $"
        "⟨ f = do ⟨ x ← record { y = do ⟨ a ⟩ ; z = b } ; c ⟩ ⟩ $"
        "⟨ f = elim [ z ↦ do ⟨ a ; b ⟩ | s n ↦ do ⟨ c ; d ⟩ ] ⟩ $"
        "⟨ f = elim [ z ↦ do ⟨ a ⟩ | s n ↦ do ⟨ b ⟩ ]  ⟩ $".replace("  ", " ")
        "⟨ f = g ( do ⟨ x ← a ;; b ⟩ ) c ⟩ $"
        "⟨ f = g ( do ⟨ x ← a ;; b ⟩ ) c ⟩ $"
        "⟨ f = g { x = do ⟨ a ; b ⟩ } ⟩ $"
        "⟨ f = let x : do ⟨ a ⟩ = b in x ⟩ $"
        "⟨ f = let x = do ⟨ a ;; b ⟩ in x ⟩ $"
        "⟨ f = let x = do ⟨ a ;; b ⟩ in x ⟩ $"
        "⟨ mod _ ( A : T ) ( B : T ) where ⟨ f : A ⟩ ⟩ $"
        "⟨ mod _ ( A : T ) where ⟨ f : A ⟩ ⟩ $"
        "⟨ mod _ ( A : T ) where ⟨ f : A ⟩ ⟩ $"
        "⟨ mutual ⟨ f : A ;; f = g where ⟨ g : A ;; g = a ⟩ ⟩ ;; h : B ⟩ $"
        "⟨ r = do ⟨ record p { x = do ⟨ a ⟩ ; y = b } ⟩ ⟩ $"
        "⟨ r = f record { x = a } { y = do ⟨ a ; b ⟩ } ⟩ $"
        "⟨ r = record ( do ⟨ a ; b ⟩ ) { x = do ⟨ a ⟩ ; y = b } ⟩ $"
        "⟨ r = record ( f a ) .p .0 { x = do ⟨ a ⟩ ; y = b } ⟩ $"
        "⟨ r = record ( { x = do ⟨ a ; b ⟩ } ) ⟩ $"
        "⟨ r = record p { x = do ⟨ a ⟩ ; y = b } ⟩ $"
        "⟨ r = record { x = ( do ⟨ a ; b ⟩ ) ; y = c } ⟩ $"
        "⟨ r = record { x = do ⟨ a ;; b ⟩ ; y = c ; } ⟩ $"
        "⟨ r = record { x = do ⟨ a ⟩ ; y = b } ⟩ $"
        "⟨ r = record { x = do ⟨ a ⟩ ; y = b } ⟩ $"
        "⟨ r = record { x = k λ r . do ⟨ a ⟩ ; y = do ⟨ k do ⟨ b ⟩ ⟩ ; } ⟩ $"
        &[],
        &[],
        &crate::plugin::Plugins::default(),
        &crate::plugin::Plugins::default(),
        &e,
        ((seed >> 33) as usize) % n
        (shown, toks.toks.len() - before)
        ),
        );
        );
        );
        .collect::<Vec<_>>()
        .iter()
        .join(" ")
        .map(|t| match t.kind {
        // looked up before token `i` is recorded, the order `layout` uses at a line's first token
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        assert!(
        assert_eq!(
        assert_eq!(lay(src, 0).1, 0, "{src}");
        assert_eq!(refused(text), None, "{text}");
        column: 10,
        crate::fmt::format_term(&lower, at, &[], &none, place, stack)
        crate::fmt::Place {
        crate::fmt::Place {
        e.starts_with(
        e.starts_with("2:1: Layout:") && e.contains("is still open"),
        e.starts_with("2:3: Layout:") && e.contains("does not end in `where`"),
        e.starts_with("3:3: Layout:") && e.contains("left of those items"),
        e.starts_with("3:3: Layout:") && e.contains("under the header at 2:1"),
        e.starts_with("4:10: Layout:") && e.contains("under the header at 2:8"),
        e.starts_with("4:3: Layout:") && e.contains("under the header at 3:1"),
        Err(e) => {
        for c in [0, 2, 4, 6, 9, 11] {
        formatted.map_err(|e| e.message).as_deref(),
        formatted.map_err(|e| e.message).as_deref(),
        further_down(&src.replace("e ← p", "e ← p -- c")).as_deref(),
        further_down(src).as_deref(),
        if first_on_line {
        indent: 0,
        lay("    g (do\n  a\n  b\n) c", 4).0,
        lay("data B : T where tt : B\n                 ff : B"),
        lay("data B : T where tt ff : B\nx : B"),
        lay("data E : T where\nf : E"),
        lay("f = (do\n  a\n  b , c)"),
        lay("f = (do\n  g (a , b)\n  [ φ ↦ c | ψ ↦ d ])"),
        lay("f = do a ; b\n       c ; d\n         e\ng = h"),
        lay("f = do a ; k (λ r. do b ; c) ; d"),
        lay("f = do a ; k do b\n                c\n         ; d"),
        lay("f = do a ; k λ r. do b ; c"),
        lay("f = do x ← a\n       b\n         c\ng = c"),
        lay("f = do x ← record { y = do a ; z = b } ; c"),
        lay("f = do\n    a\n    b\n  where\n    a = c"),
        lay("f = do\n  a\n  b\n  where\n    a = c"),
        lay("f = do\n  g (a\n    b)\n  c"),
        lay("f = do\n  let x = a\n    in x\n  b"),
        lay("f = do\n  x ← a\n  b\ng = c"),
        lay("f = do\n  x ← a\n  k λ _. do\n    y ← b\n    c\n  d"),
        lay("f = elim [ z ↦ do a ; b | s n ↦ do c ; d ]"),
        lay("f = elim [ z ↦ do a | s n ↦ do b ]"),
        lay("f = g (do\n    x ← a\n    b\n    ) c"),
        lay("f = g (do\n  x ← a\n  b) c"),
        lay("f = g {x = do a ; b}"),
        lay("f = let x : do\n  a\n  = b in x"),
        lay("f = let x = do\n          a\n          b\n    in x"),
        lay("f = let x = do\n  a\n  b\n  in x"),
        lay("mod _ (A : T)\n  (B : T) where\n  f : A"),
        lay("mod _ (A : T)\n  where\n  f : A"),
        lay("mod\n  _ (A : T) where\n  f : A"),
        lay("r = do record p { x = do a ; y = b }"),
        lay("r = f record { x = a } { y = do a ; b }"),
        lay("r = record (do a ; b) { x = do a ; y = b }"),
        lay("r = record (f a).p.0 { x = do a ; y = b }"),
        lay("r = record ({ x = do a ; b })"),
        lay("r = record p { x = do a ; y = b }"),
        lay("r = record { x = (do a ; b) ; y = c }"),
        lay("r = record { x = do a ; y = b }"),
        lay("r = record { x = k λ r. do a ; y = do k do b ; }"),
        lay("r = record {\n  x = do\n    a\n    b;\n  y = c;\n}"),
        lay("r = record\n  { x = do a ; y = b }"),
        lay(src),
        lay(src),
        lay(src, "ensures { ".len()).0,
        lay(src, "ensures { ".len()).0,
        lay_err("mod _ (A : T)\n  f : A → A\n  f x = x where\n    go : A\n    go = x\n  k : A\n");
        let (none, stack) = (
        let at = Span {
        let at = Span::new("one\ntwo\nensures { ".len(), lower.len());
        let before = raw.toks.len();
        let col = if first_on_line {
        let first_on_line = i == 0 || rnd(3) == 0;
        let lower = format!("one\ntwo\n{src}");
        let raw =
        let read = crate::parse_file(&src, antt_terms::StackBudget::UNLIMITED);
        let said = refused(text).unwrap_or_else(|| panic!("read: {text}"));
        let shown = (toks.toks.iter())
        let src = format!("from M use syntax ⟦◌⟧\n\n{text}");
        let toks = layout_term(src, raw).unwrap_or_else(|e| panic!("{}", e.render(src)));
        Ok("do d ← p; a ← q; after λ _. do e ← p; claim e a d")
        Ok("do d ← p; a ← q; after λ _. do e ← p; claim e a d")
        Ok("do p ← q; v ← regain p; after λ r. do claim r v; hold p")
        Ok("do\n  d ← p\n  a ← q\n  after λ _. do\n    e ← p  -- c\n    claim e a d")
        Ok(_) => panic!("expected a layout error for:\n{src}"),
        r#"{"code":"line-in-a-block-opened-too-far-left","column":11,"enclosing_column":11,"items_column":9}"#
        read.err().map(|e| e.message.to_string())
        seed = seed
        Span {
        Span {
        src,
        src,
        super::matter_syntax::of_a_syntax_error(&e, src).to_string(),
        toks.push((line, col));
        }
        }
        }
        } else {
        })
        },
        },
        },
        },
        };
        };
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (an update's braces are a record's; those that follow a record's value are not)
    // (line, column) of each token so far
    // (nor are a declaration's; a statement may begin with an update)
    // `j` stands at the second `mutual` block's column but in mid-line. The lookup is by column
    // `where` inside brackets opens no block
    // `where` on its own continuation line opens the block at the next line's column
    // `where`, `in` and `=` begin no statement: at the block's own column they end it
    // a `where` earlier in the file than the header does not count as the header's own
    // a block that a comment holds open is laid out from the indentation that the host names
    // a bracket opened inside the block suspends the block's layout, as any bracket does
    // a closer at the block column that is not the innermost group's
    // a closer left of the block column
    // a non-closer at the block column while a bracket is open
    // a record's: it ends every block opened in the braces, and none opened in a bracket inside them
    // a refusal names a line of the host's text, and not one counted from the term
    // a same-line block continues on later lines at its own column
    // a system written tight: the closer is inside a name, and the note says so
    // after a block of DECLARATIONS a line between two columns is the error it was
    // and a bare `mod` whose `_ (…) where` follows on the next line
    // beside new lines: the block's column is its first statement's
    // closes the group that is innermost at that point
    // empty at end of file, empty before a less-indented line, one-line block
    // empty: nothing right of the block around it follows
    // inside a bracket, lines emit nothing — even at a column that would otherwise close or
    // inside a bracket: it opens there, and the closer ends it, wherever the closer stands
    // left of every block there is nothing to be left of
    // left of the file's first column
    // nested groups close innermost-first, so each closer on its own line at the block column
    // no inner `where`: the same report (before, a parse error at the member)
    // no other bracket has a `;` of its own
    // on one line, where no bracket of the host's is seen: the `;` are the blocks', and stay
    // on the next line, right of the block around it; on `do`'s own line; nested
    // over the whole file, so the line under it is blamed on a header in a block already closed
    // separate — and the matching closer may return to the block column exactly
    // strictly between two block columns
    // the header is not the file's first token
    // the innermost open block holds it, so an inner block on one line takes the rest
    // the line that ends it may go on with the item around it
    // the request's shape: the term begins in the middle of a line of another language's text
    // the same where the term stands further down in the host's text
    // the telescope continued, and `where` on its own line: fine
    // under a `module` header whose only `where` is far away and, inside brackets, opens no block
    // where no `do` block is open, or a bracket was opened since, it is the parser's to refuse
    // …and so does a separator of that bracket, but not one of a bracket inside the block
    // …and the formatter joins it, since it fits
    // …nor the block that the record stands in
    // …right of it they are the statement's
    // ⟨ f : N ;; f = g z … z ⟩ $
    ] {
    ] {
    ] {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(e.contains("`a]` was read as one name"), "{e}");
    assert!(e.contains("is still open"), "{e}");
    assert!(e.contains("left of the file's first declaration"), "{e}");
    assert!(e.contains("the `[` opened at 1:10 is still open"), "{e}");
    assert!(lay_err("f = a where\n    a = do\n      b\n  c").contains("left of those items"));
    assert!(lay_err("f = do\n  g (a\n  b)\n  c").contains("still open"));
    assert!(layout(&src, lex(&src).unwrap()).is_ok());
    assert!(words.contains("3:13"), "{words}");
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
    assert_eq!(lay("  f do\n    a\n    b\n", 2).0, "f do ⟨ a ;; b ⟩ $");
    assert_eq!(lay("data E : T where"), "⟨ data E : T where ⟨ ⟩ ⟩ $");
    assert_eq!(lay("f = (do a ; b , c)"), "⟨ f = ( do ⟨ a ; b ⟩ , c ) ⟩ $");
    assert_eq!(lay("f = (do a ; b)"), "⟨ f = ( do ⟨ a ; b ⟩ ) ⟩ $");
    assert_eq!(lay("f = (do)"), "⟨ f = ( do ⟨ ⟩ ) ⟩ $");
    assert_eq!(lay("f = (x where\n  y)"), "⟨ f = ( x where y ) ⟩ $");
    assert_eq!(lay("f = a ; b"), "⟨ f = a ; b ⟩ $");
    assert_eq!(lay("f = do a ; b"), "⟨ f = do ⟨ a ; b ⟩ ⟩ $");
    assert_eq!(lay("f = do g (a ; b)"), "⟨ f = do ⟨ g ( a ; b ) ⟩ ⟩ $");
    assert_eq!(lay("f = do"), "⟨ f = do ⟨ ⟩ ⟩ $");
    assert_eq!(lay("f = do\ng = c"), "⟨ f = do ⟨ ⟩ ;; g = c ⟩ $");
    assert_eq!(lay("f = g (do\n    b\n  ) c"), "⟨ f = g ( do ⟨ b ⟩ ) c ⟩ $");
    assert_eq!(lay("f = {! do a ; b !}"), "⟨ f = {! do ⟨ a ; b ⟩ !} ⟩ $");
    assert_eq!(lay(src), "⟨ f = elim [ | z ↦ a | s n ↦ b ] ;; g = c ⟩ $");
    assert_eq!(lay(src), "⟨ f = g ( h [ | z ↦ ( k x ) ] ) ⟩ $");
    assert_eq!(lay(src), "⟨ f = g where ⟨ g : A ;; g = a ⟩ ⟩ $");
    assert_eq!(lay(src), "⟨ r = record { x = a ; } ⟩ $");
    assert_eq!(toks.toks.len(), n + 10);
    for i in 0..4000 {
    for mark in ["", "pub "] {
    for src in [
    for text in [
    for text in [
    g : A
    g = a
    let e =
    let e = crate::parse_file(src, antt_terms::StackBudget::UNLIMITED).expect_err("refused");
    let e = lay_err("  f : A\nx : B");
    let e = lay_err("data N : T where\n    z : N\n  s : N");
    let e = lay_err("data N : T where\n  z : N\nmod _ (A : T)\n  k : A\n");
    let e = lay_err("f = g (h [ z ↦ k\n) ]");
    let e = lay_err("f = g (h\nx)");
    let e = lay_err("f = g [ i = 0 ↦ a]\nx = b");
    let e = lay_err("mod _ (A : T)\n  k : A\n");
    let e = lay_err("mutual\n       mod _ (A : T)\nmutual j = a\n         z\n");
    let e = lay_err("mutual\n  f = g (h\n)");
    let e = lay_err("x : T\nmod _ (A : T)\n  k : A\n");
    let formatted = crate::fmt::format_term(
    let formatted = crate::fmt::format_term(
    let further_down = |src: &str| {
    let lay = |src: &str, from: usize| {
    let mut heads = crate::layout::LineHeads::default();
    let mut line = 0u32;
    let mut rnd = move |n: usize| {
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    let mut toks: Vec<(u32, u32)> = Vec::new();
    let n = 400_000;
    let place = crate::fmt::Place {
    let refused = |text: &str| {
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "ensures { do d ← p\n             a ← q\n             after λ _. do\n               e ← p\n               claim e a d";
    let src = "ensures { do p ← q ; v ← regain p ;  after λ r. do claim r v ; hold p";
    let src = "f = g (h [\n  | z ↦ (k\n  x)\n  ]\n)";
    let src = "f = g\n  where\n  g : A\n  g = a";
    let src = "from M use syntax ⟦◌⟧\n\na = do\n          ⟦p\nq⟧ → do w\n          x\n";
    let src = format!(
    let src = format!("f : N\nf = g\n{}", "  z\n".repeat(n));
    let toks = layout(&src, lex(&src).unwrap()).unwrap_or_else(|e| panic!("{}", e.render(&src)));
    let toks = layout(src, lex(src).unwrap()).unwrap_or_else(|e| panic!("{}", e.render(src)));
    let words = further_down("ensures { f (a").expect_err("refused");
    match layout(src, lex(src).unwrap()) {
    super::matter_syntax::says(
    toks.toks
    use crate::layout::layout_term;
    use crate::span::{LineMap, Span};
    use crate::token::lex_stretch;
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
    };
    → N
  f : A
  f = g where
  s : N
  x = a;
  z : N
  z";
  | s n ↦ b
  | z ↦ a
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
//! Layout tests (spec §2.2, docs/elaborator/s2-lexing-layout-mixfix.md).
/// (with a member carrying its own `where` block, the error landed on the member after that
/// `LineHeads::last_at` must find what a search back through the tokens finds: the nearest
/// A `mod _ (…)` header without its `where`: the members indented under it would be read as
/// A declaration written over very many lines must be laid out in time linear in its length.
/// A term by itself stands in no block: only its own `do`s open any, a line may begin anywhere, and
/// a term with no `do` comes back token for token.
/// Behind a body of imported syntax that ends far left, a block can open at or left of the one around it (rule (7)). Only a line that could belong to either is refused.
/// block that it stands in.
/// block). The first such line is reported instead, naming the header and the missing `where` —
/// column: one anywhere in the file, not only its first token, and never a token in mid-line.
/// continuation lines of the header and a LATER line reported as misplaced
/// earlier token that is first on its line and stands at the given column. Lines start at a few
/// next line, is laid out as before.
/// No clock is read: a layout that walked back over the earlier lines from each line would visit
/// n²/2 tokens here, which would make this test stand out as very slow.
/// shared columns so that "nearest" matters; mid-line tokens land on them too and must not count.
/// The head a continuation line finds is the last token that STARTS a line at the block's
/// The laid-out stream rendered with `⟨ ;; ⟩` for the virtual tokens.
/// while a header whose telescope goes on over several lines, or whose `where` stands on the
/// §2.2 rule (5): a `do` block.
/// §2.2 rule (6): a `;` ends a `do` block only where it is a record's; every other is left in the
]
data N : T where
f : N
f = elim [
f = s
fn a_declaration_of_very_many_lines_is_laid_out() {
fn a_line_that_could_go_on_either_of_two_blocks_is_refused() {
fn a_module_header_without_where_is_reported_at_its_first_member() {
fn a_semicolon_ends_a_do_block_only_in_a_records_braces() {
fn a_term_by_itself() {
fn blocks_items_continuations() {
fn brackets_suspend_layout() {
fn do_blocks() {
fn empty_and_one_line_blocks() {
fn errors() {
fn lay(src: &str) -> String {
fn lay_err(src: &str) -> String {
fn line_heads_agree_with_the_backward_search() {
fn nested_where_and_mutual_close_together() {
fn the_head_of_an_item_starts_its_line() {
g = c";
h : B";
mutual
r = record {
use crate::error::SyntaxErrorKind;
use crate::layout::layout;
use crate::token::{TokKind, lex};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}";
