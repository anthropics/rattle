










































                                    && (Some(o.site.file) == own).then_some(o.site.span) == means(m)
                                o.kind == ResKind::Con && Some(o.occurrence) == means(m)
                                o.occurrence == r.occurrence
                            && on_a_line_of("data", &found.decls, r.occurrence, &src)
                            && rows.iter().any(|o| {
                            && rows.iter().filter(binding).any(|o| {
                            }) => {}
                            }) => {}
                        "`{}` at {} is not mentioned ({:?})",
                        "`{}` at {}: {:?}, and by the scopes {:?}",
                        "`{}` at {}: {:?}, and the scope checker says {site:?} ({:?})",
                        "the declaration at {} begins before the last one ended",
                        && (b.kind == BoundKind::Level) == level
                        && b.name == m.head()
                        && b.scope.covers(m.at)
                        && on_a_line_of("open", &found.decls, r.occurrence, &src) => {}
                        && src[r.occurrence.end as usize..].starts_with(" as ") => {}
                        .any(|r| r.occurrence == b.at && r.kind == ResKind::Field)
                        at.start
                        by_the_scopes(m)
                        if r.kind == ResKind::Con
                        if r.kind == ResKind::Con
                        m.at.start,
                        m.binder,
                        m.name,
                        m.name, m.at.start, m.binder, r.kind
                        r.kind
                        r.occurrence.start,
                        r.occurrence.text(&src),
                    (driven.resolved.iter())
                    )),
                    )),
                    ));
                    ));
                    .filter(|m| m.name != "◌>>◌" || m.at.text(&src) == "◌>>◌")
                    .find(|m| m.at.start == r.occurrence.start);
                    .map(|b| b.at)
                    .max_by_key(|b| (b.kind == BoundKind::Variable || a_field(b), b.scope.start))
                    // (a field's own name in the list of an `open` line is a label)
                    // (a path's row leads to what the whole path means, and its binder here is that of its first name)
                    // (also in a `where` block, whose lines are not listed)
                    // (constructors that share a name have a row each)
                    // (in a data type's own fields and indices the scope checker means an outer block's constructors, so the walk's has no row)
                    // (what the `*` of a record's `open` line brings is bound nowhere in the text)
                    binds(b.at)
                    continue;
                    file,
                    None => say(format!(
                    None if in_a_pattern => {}
                    None if r.kind == ResKind::Field
                    None if r.kind == ResKind::Field
                    say(format!(
                    say(format!(
                    say(format!("`{}` at {} binds", at.text(&src), at.start));
                    say(format!("`{}` at {} does not bind", b.name, b.at.start));
                    Some(m)
                    Some(m)
                    Some(m) => say(format!(
                    Some(m) if matches!(m.kind, MentionKind::Path { .. }) && means(m).is_some() => {
                    Some(m) if means(m) == site => {}
                    Some(m) if r.kind == ResKind::Field && means(m).is_none_or(opened) => {}
                    w.contains("scopes"),
                    w.rsplit(['(', ',']).next().unwrap_or_default().len(),
                    }
                "elim [ so gone ↦ gone ] ; O → O ; elim [ so C::a ↦ so b | so b ↦ so b | x ↦ x ]";
                "{term}: `{}` does not bind",
                "{term}: `{}` is given neither as free nor in a pattern",
                "{term}: the scope checker has no row for `{}`",
                (
                (entry.term(&mut names, &mut g, at, &scope)).expect("it is read")
                (found.names.bound.iter()).any(|b| b.at == at && b.kind == BoundKind::Opened)
                )
                ..GuestScope::default()
                .any(|m| m.at.start == r.occurrence.start && binder(m).is_none());
                .collect();
                .expect("a file")
                .file_name()
                .filter(|b| binds(b.at) && b.name == m.head() && b.scope.covers(m.at));
                .filter(|r| !binding(r) && r.kind != ResKind::OperatorPart)
                .filter(|r| !matches!(r.kind, ResKind::Hole | ResKind::Module | ResKind::Tactic))
                .filter(|r| !on_an_import_line(&found.decls, r.occurrence, &src))
                .find(|r| r.site.span == r.occurrence)
                .into_owned();
                .iter()
                .iter()
                .map(|r| r.site.file);
                .to_string_lossy()
                // (a `use` line binds and mentions nothing; the `◌>>◌` of a `do` block stands where its statement begins)
                // (variables first, a field among them; then, of scopes that lie in one another, the innermost begins last)
                around
                b.in_pattern && row.is_some(),
                b.name
                binder => binder,
                continue;
                continue;
                Entry::open("Mine", &lines, &mut MemoryModules(files), opts).expect("it opens");
                format!("^{}", n.expect("a binder of the term"))
                free || in_a_pattern,
                from = at.end as usize + 1;
                if !binds(b.at) && !b.in_pattern {
                if !by_rules_of_its_own && means(m) != by_the_scopes(m) {
                if !found.names.bound.iter().any(|b| b.at == *at) {
                if at.start < upto {
                if on_an_import_line(&found.decls, r.occurrence, &src) {
                let a_field = |b: &crate::plugin::Bound| {
                let around = (found.names.bound.iter()).filter(|b| {
                let at = Span::new(from, from + src.split(';').nth(k).expect("three").len());
                let by_rules_of_its_own = rooted || m.name == "◌>>=◌" || m.name == "◌>>◌";
                let file = w.split(':').next().unwrap_or_default().to_string();
                let in_a_pattern = found.names.bound.iter().any(|b| b.at == r.occurrence);
                let level = m.kind == MentionKind::Level;
                let n = found.bound.iter().position(|b| b.at == at);
                let ours = (found.names.mentioned.iter())
                let rooted = m.kind == MentionKind::Path { rooted: true };
                let site = (Some(r.site.file) == own).then_some(r.site.span);
                m.name
                match ours {
                MentionKind::Level => ":level",
                MentionKind::Name => "",
                MentionKind::Path { rooted: false } => ":path",
                MentionKind::Path { rooted: true } => ":rooted",
                not_driven += 1;
                r.occurrence.text(&src)
                row || has_none,
                shown.push(w);
                Some(b) if !binds(b) => by_the_scopes(m),
                theirs.binary_search_by_key(&at.start, |b| b.start).is_ok() || opened(at)
                toks.kind(TokIx(t)),
                toks.text(src, TokIx(t)),
                toks.written(src, TokIx(t)),
                Trivium::Blank(_) => None,
                Trivium::Comment(at) => Some(at.text(src)),
                upto = at.end;
                uses,
                with_syntax += 1;
                |r: &&&Resolution| Some(r.site.file) == own && r.site.span == r.occurrence;
                }
                }
                }
                }
                }
                }
                });
                };
               f : {i j : ℕ} → ⦃c : ℕ⦄ → ℕ → ℕ × P → ℕ\n\
               f _ w = zero\n\n\
               f {i} {j = k} ⦃c⦄ one (zero, record { a = x; b = (_, y) }) = g x\n  where\n    g : ℕ → ℕ\n    g (suc uno) = uno\n    g «in» = «in»\n\
               infixl 1 ◌>>=◌\n◌>>=◌ : ℕ × ℕ → (ℕ × ℕ → ℕ) → ℕ\nm >>= k = k m\n\n\
               len : V → ℕ\nlen = λ v. elim v [ nil ↦ zero | cons {n} _ (t → h) ↦ elim t [ nil ↦ h | cons {n = l} s (_ → _) ↦ s ] ]\n\n\
               mod _ (A : elim zero as (λ _. Type 0) [ zero ↦ ℕ | suc p ↦ ℕ ]) where\n  mutual\n    ev : ℕ → ℕ\n    ev zero = zero\n    ev (suc e) = od e\n\n    od : ℕ → ℕ\n    od zero = zero\n    od (suc o) = ev o\n";
               pattern abbrev one : ℕ\none = suc zero\n\nuno : ℕ\nuno = one\n\nrecord P : Type 0 where\n  a : ℕ\n  b : ℕ × ℕ\n\n\
               t : ℕ × ℕ × ℕ → P → ℕ × ℕ → {e : ℕ} → ℕ\n\
               t = λ (p, _, q) record { a = r; b = (s, u) } ((v, w) : ℕ × ℕ) {e}. let (x, (y, _)) : ℕ × (ℕ × ℕ) = (p, (q, r)) in let record { a = z; .. } : P = record { a = s; b = (u, v) } in let o = z in do (c, d) ← (x, y); {! elim c [ zero ↦ d | h ↦ h ] !}\n\n\
             p:Lambda q:Lambda r:Lambda s:Lambda u:Lambda v:Lambda w:Lambda x:Let y:Let z:Let c:Lambda d:Lambda h:Match p:Match e:Match o:Match"
            "?c| ↦ k j i x",
            "?i| ↦ k j i x",
            "?suc| ↦ h m",
            "?suc| ↦ k j i x",
            "?x| ↦ k j i x",
            "?zero| ↦ n",
            "again : A",
            "again = id g ℓ",
            "a| ; (do z ← b ; z) ; z",
            "a| ; h a",
            "A|. p.fst A.b.c package.A.b q.0",
            "b| ; (do z ← b ; z) ; z",
            "b| ; h a",
            "even : N",
            "even = odd",
            "every file is held against the table"
            "from lib.M use x",
            "h| ↦ h m",
            "id a = helper a x\n    where\n      helper : A → A\n      helper b = g b",
            "k| ↦ k j i x",
            "m:Match k:Match i:Pun k:Match c:Pun x:Match y:Match uno:Match in:Match w:Match n:Pun t:Field h:Hypothesis l:Match s:Match \
            "mod _ {ℓ} (A : Type ℓ) where",
            "m| ↦ h m",
            "odd : N",
            "odd = even",
            "open r use f as g",
            "pub id : A → A",
            "p| A. p.fst A.b.c package.A.b q.0",
            "p|. e",
            "q|. e",
            "u| (p, (q, _)). e",
            "v| (p, (q, _)). e",
            "w| (u v : A x u) (p, (q, _)). e",
            "x _ u _ _ _ a_b _ z",
            "x| ; c",
            "x| ; g x ; let y = x ; (a, b) ← y ; h a",
            "x| ; {y} ← y ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
            "x| _ {y} {z = w} (u v : A x u) (p, (q, _)). e",
            "y| ; (a, b) ← y ; h a",
            "y| ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
            "y| {z = w} (u v : A x u) (p, (q, _)). e",
            "z| ; z",
            "{src}"
            "λ x _ {y} (u _ : A) (p, q). (λ ((r, s) : B) a_b. ((λ record { f = t } z. e)))",
            "◌>>=◌| ; a ; x ← b ; c",
            "◌>>◌|. do ◌>>=◌ ← m ; a ; x ← b ; c",
            &[],
            &term,
            (
            ("A", 12, None),
            ("A", 6, Some(3)),
            ("A", 6, Some(3)),
            ("a", 7, Some(7)),
            ("A", 9, Some(3)),
            ("A", 9, Some(3)),
            ("A", Variable),
            ("a", Variable),
            ("again", 13, Some(12)),
            ("again", Declared),
            ("b", 10, Some(10)),
            ("b", Variable),
            ("even", 17, Some(16)),
            ("even", 20, Some(16)),
            ("even", Declared),
            ("g", 10, Some(4)),
            ("g", 13, None),
            ("g", Opened),
            ("helper", 10, Some(9)),
            ("helper", 7, Some(9)),
            ("helper", Declared),
            ("id", 13, Some(6)),
            ("id", 7, Some(6)),
            ("id", Declared),
            ("N", 16, None),
            ("N", 19, None),
            ("odd", 17, Some(19)),
            ("odd", 20, Some(19)),
            ("odd", Declared),
            ("r", 4, None),
            ("x", 7, None),
            ("ℓ", 13, None),
            ("ℓ", 3, Some(3)),
            ("ℓ", Level),
            (0, 0),
            (Eof, "", ""),
            (held_against_the_table(&found.names, &driven).into_iter()).for_each(&mut say);
            (Name, "+", "+"),
            (Name, "«in»", "in"),
            (not_driven, with_syntax),
            (QName, "M.x", "M.x"),
            (rows.iter()).any(|r| is_local(r) && r.occurrence == at && r.site.span == at)
            (rows.iter().map(|r| r.occurrence).filter(|o| binds(*o))).collect();
            (Span::new(from, from + term.len()), by_scopes)
            (SyntaxBody, " a \"⟫\" ", " a \"⟫\" "),
            (SyntaxClose, "⟫", "⟫"),
            (SyntaxOpen, "⟪", "⟪"),
            )
            );
            );
            );
            ..CheckOptions::on(stack)
            .2
            .all(|b| b.scope.start <= b.scope.end)
            .any(|m| ["first", "second", "third"].contains(&&*m.name))
            .bound
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .contains("not a range of the text")
            .filter(|e| e.kind == crate::elab::error::ElabErrorKind::Scope)
            .filter(|m| m.name != "◌>>◌" || m.at.text(&src) == "◌>>◌")
            .filter(|r| !binds(r.occurrence) && !leads_to_a_binder(r))
            .filter(|r| !uses.iter().any(|u| u.whole.covers(r.occurrence)))
            .filter(|r| at.covers(r.occurrence) && r.kind != ResKind::Hole)
            .filter_map(|m| Some((m.at.start, binder(m)?)))
            .filter_map(|t| match t {
            .finding()
            .iter()
            .iter()
            .iter()
            .map(|e| e.message.finding())
            .map(|r| (r.occurrence.start, r.site.span))
            .mentioned
            .message
            .names
            .names
            .unwrap_or_else(|| panic!("no `{name}` on line {line}: {all:?}"))
            // (a `where` block's function reaches the clause's right side, above it)
            // (a name on a `use` line can stand at the very place at which its own file declares it)
            // (a projection's row comes from the elaborator; a hole binds nothing; a part is written otherwise than its operator's name)
            // (past the block: what it declared is there, and what its header bound and its `open` line brought is not)
            // (the members of a `mutual` block reach one another)
            // (To the scope checker a name that an `open` line brings is another name for the field, and its rows lead there. Here the line
            // binds it.)
            // it for its binder means what the name means outside, which the scopes tell ([`crate::plugin::Bound::in_pattern`]).
            // What a mention means in the file. A name in a pattern that turns out to be a constructor's binds nothing: a mention that has
            around.map(|b| b.name.as_str()).collect()
            assert!(
            assert!(
            assert!(
            assert!(bound.iter().all(|v| v.at.text(src) == v.name));
            assert_eq!(binder(m), innermost, "{term}: `{}` by the scopes", m.name);
            binder(src, "f", 6),
            binder(src, "g", 10)
            binder(src, "h", 5),
            binder(src, "h", 8),
            binder(src, "R", 5),
            binder(src, "R", 8)
            bound.iter().map(|b| b.to_string()).collect(),
            BoundBy::Pun => (v.at, BoundBy::Match),
            by => (v.at, by),
            for at in &found.decls {
            for at in &theirs {
            for b in &found.names.bound {
            for m in &found.names.mentioned {
            for r in rows
            format!("{mark}{}|{}", b.name, b.scope.text(term))
            format!("{}{binder}{kind}", m.name)
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), Span::at(0));
            Guests::new(&guests, stack),
            if !shown.iter().any(|s| kind(s) == kind(w)) {
            kinds(&bound)
            kinds(&driven.bound),
            let (mut g, mut from) = (entry.builder().group(&[], &[]), 0);
            let [_dropped, ty, body] = [0, 1, 2].map(|k| {
            let around = found.names.bound.iter().filter(|b| b.scope.covers(u.whole));
            let binder = m.binder.map_or(String::new(), |at| {
            let binding =
            let binds = |at: Span| {
            let bound = built.pattern_variables(&names);
            let built = g.function(f.expect("a name"), ty).expect("it closes");
            let by_the_scopes = |m: &crate::plugin::Mentioned| {
            let f = names.given(&super::nm("f"), "host", Span::at(0));
            let file = path
            let files = [("L".to_string(), text.to_string())].into_iter().collect();
            let free = (found.mentioned.iter())
            let from = src.len();
            let has_none = ["◌>>◌", "←"].contains(&&*m.name);
            let in_a_pattern = found.bound.iter().any(|b| b.at == r.occurrence);
            let innermost = around.next_back().map(|b| b.at).filter(|_| !rooted);
            let kind = match m.kind {
            let kind = |w: &str| {
            let lines = [ImportLine::new("L", Span::default())];
            let mark = if b.in_pattern { "?" } else { "" };
            let means = |m: &crate::plugin::Mentioned| match m.binder {
            let mut around = (found.bound.iter())
            let mut entry =
            let mut names = crate::names::NameTable::unbranded(src);
            let mut say = |what: String| wrong.push(format!("{file}: {what}"));
            let mut theirs: Vec<Span> = rows.iter().filter(binding).map(|r| r.occurrence).collect();
            let mut upto = 0;
            let none = crate::plugin::Plugins::default();
            let Ok(found) = names_in_file(&src, Guests::new(&none, stack)) else {
            let opened = |at: Span| {
            let opts = CheckOptions::on(stack);
            let own = rows
            let rooted = m.kind == MentionKind::Path { rooted: true };
            let row = rows.iter().any(|r| r.occurrence.start == m.at.start);
            let row = rows.iter().find(|r| r.occurrence == b.at);
            let rows: Vec<&Resolution> = (driven.resolved.iter())
            let scope = GuestScope {
            let Some(driven) = super::entry::printed(&path, &src, stack, None, false) else {
            let src =
            let src = std::fs::read_to_string(&path).expect("read");
            let text = "pub data C : Type 0 where\n  C::a b : C\n\npub data O : Type 0 where\n  so : C → O\n\npub d : C\nd = b\n";
            let uses = super::leaves(lent);
            mentioned.to_string()
            names_at(&src, at).unwrap_or_else(|r| panic!("{term}: {}", r.message.finding()));
            r.site.file == own && r.site.span != r.occurrence && binds(r.site.span)
            read += 1;
            read,
            record_info: true,
            Span::new(0, term.len()),
            src += "\n\n";
            src += &format!("t{k} {{ℓ}} : ℕ\nt{k} = ");
            src += term;
            term_as_read(src, at, &syntax, guests).is_ok(),
            theirs.dedup();
            theirs.sort_by_key(|at| at.start);
            vec!["one", "two", "three"],
            vec!["ℓ", "A", "g", "one", "a", "b"],
            vec!["ℓ", "A", "g", "one", "two"],
            Vec::from_iter(driven.bound.iter().map(kind))
            Vec::from_iter(twin.bound.iter().map(kind)),
            {
            }
            }
            }
            }
            }
            }
            })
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
        !found
        "(i : 𝕀) → A [ i = 0 ↦ a i ]",
        "(x : A) {y : B x} [ φ ] (_ : C) → D",
        "[needs a calm machine] {took:?}"
        "A B x^0 φ C D",
        "A i^0 a i^0",
        "A x ◌>>=◌ x ◌>>=◌ y ◌>>=◌ x^0 T a a ◌>>◌ ◌>>=◌ b^3 z^4 z",
        "A x^0 u e",
        "com r s (i. A i) i [ i = 0 ↦ j. u j | (∀ k. k = j) ∨ φ ∧ ψ ↦ _. j ]",
        "do (x : A x) ← x ; {y} ← y ; _ ← x ; let (a, b) : T a = a ; (do z ← b ; z) ; z",
        "do x ← f (← x) ; g x (← x)",
        "do x ← f x ; g x ; let y = x ; (a, b) ← y ; h a",
        "elim [ x ∷ xs ↦ xs ]",
        "elim n as P [ zero ↦ n | suc (m → h) ↦ h m | c {k} {j = suc i} (x, _) N.d ↦ k j i x ]",
        "f ((x y : A) × B x) x",
        "f A B x^0 x",
        "f i^0 ∀ j^1 i^0 i^0 i^0",
        "f M.g:path f^0",
        "f {ℓ ⊔ (k + 1 + 1)} (Type ℓ) (Type _)",
        "f ℓ:level k:level ℓ:level",
        "h : N\nh = z\n\nf : N\nf = g h\n  where\n    g : N\n    g = h\n    h : N\n    h = g\n";
        "n P n h^3 m^2 N.d:path k^5 j i^7 x^8",
        "p.fst^0:path A.b.c^1:path A.b:rooted q.0:path",
        "r g x^0 x^0",
        "r s A i^0 i i u j^1 ∀ k^2 j ∨ φ ∧ ψ j",
        "rw ← e g at h^0",
        "x ◌∷◌ []^0 ◌∷◌ y^1 []^0",
        "xs^2",
        "{HEADER}\nmod _ {{ℓ}} (A : Type ℓ) where\n  open r use f as g\n\n  one : A → A\n  one a = λ b. ⟪ first ⟫\n\n  two : A\n  two = ⟪ second ⟫\n\nthree : N\nthree = ⟪ third ⟫\n"
        "{refused:?}"
        "{term}"
        "λ []. elim x [ [ y ] ↦ [ y ] ]",
        "λ f. unfold f M.g in f",
        "λ h. rw (← e, g) at h",
        "λ i. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]",
        "λ p A. p.fst A.b.c package.A.b q.0",
        "λ x _ {y} {z = w} (u v : A x u) (p, (q, _)). e",
        "λ ◌>>=◌. do ◌>>=◌ ← m ; f (← a)",
        "λ ◌>>◌. do ◌>>=◌ ← m ; a ; x ← b ; c",
        "λ ⟨◌⟩ a. ⟨ a ⟩ + ⟨◌⟩",
        "◌>>=◌ f x ◌>>◌ g x^0 x^0 ◌>>=◌ y^1 h a^2",
        "◌>>=◌ f ◌>>=◌ x g x^0 ◌>>=◌ x^0",
        "◌>>=◌ m ◌>>◌^0 a ◌>>=◌ b c",
        "◌>>=◌^0 m f ◌>>=◌^0 a",
        "⟨ a^1 ⟩ + ⟨◌⟩^0",
        &[
        &[
        &[
        &[
        &[
        &[
        &["?x| ↦ xs", "?∷| ↦ xs", "?xs| ↦ xs"],
        &["[]|. elim x [ [ y ] ↦ [ y ] ]", "?y| ↦ [ y ]"],
        &["f|. unfold f M.g in f"],
        &["h|. rw (← e, g) at h"],
        &["i| → A [ i = 0 ↦ a i ]"],
        &["i|. A i", "j|. u j", "k|. k = j"],
        &["i|. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]", "j|. j = i"],
        &["x| ; g x (← x)"],
        &["x| {y : B x} [ φ ] (_ : C) → D", "y| [ φ ] (_ : C) → D"],
        &["x| × B x", "y| × B x"],
        &["◌>>=◌|. do ◌>>=◌ ← m ; f (← a)", "◌>>=◌| ; f (← a)"],
        &["⟨◌⟩| a. ⟨ a ⟩ + ⟨◌⟩", "a|. ⟨ a ⟩ + ⟨◌⟩"],
        &[&format!("x|{}", &term["λ x".len()..])],
        &[],
        (
        (
        (
        (
        ("(λ x. e) a", ""),
        ("\tp = do a; b\n", true),
        ("\tp = do a\n           b", false),
        ("λ x. let y = x in λ z. e", "x"),
        (200_000, 200_001)
        (binder(src, "b", 3), binder(src, "B", 2)),
        (binds, mentions.join(" ")),
        (driven.bound.iter().filter(|v| by(v.by)).map(|v| v.at)).collect()
        (found.bound.len(), found.mentioned.len()),
        (Name, "x"),
        (Semi, ";"),
        (Some(2), Some(5), Some(4))
        (Some(6), Some(5))
        (Some(9), Some(1), Some(7))
        (SyntaxBody, " a "),
        (SyntaxClose, "⟫"),
        (SyntaxOpen, "⟪"),
        (TokKind::Rw(crate::token::Rw::Do), "do"),
        (trivia.iter())
        (VClose, ""),
        (VOpen, ""),
        )
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        .chain(ours.symmetric_difference(&matched)))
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
        .enumerate()
        .expect("a binder")
        .file;
        .filter(|at| binds.contains(at))
        .filter(|b| b.scope.covers(Span::new(at, at + 1)))
        .filter(|r| matches!(r.kind, ResKind::Local(_)) && r.occurrence == r.site.span);
        .find(|r| is_local(r))
        .iter()
        .map(|(k, (term, by_scopes))| {
        .map(|b| (b.name.as_str(), b.kind))
        .map(|b| b.name.as_str())
        .map(|b| {
        .map(|m| (m.name.as_str(), line(m.at), m.binder.map(line)))
        .map(|m| (m.name.clone(), line(m.at), m.binder.map(line)))
        .map(|m| {
        .map(|t| {
        .map(|u| {
        .site
        .unwrap_or_else(|r| panic!("{term}: {}", r.message.finding()));
        // (every free mention has a row in the scope checker's table, but for `◌>>◌` and the `←` in a tactic's list)
        // (one of each kind of complaint in each file)
        // (the scope checker keeps no row for the `◌>>◌` of a `do` block, which no token stands for)
        // (with generated binders in the place of the written ones the kinds are the same, but that a label is no longer its variable's name)
        // the files that are passed over: those that cannot be driven through an entry, and those that use a plug-in's syntax
        [
        [
        [
        [
        [
        ]
        ]
        ]
        ]
        ]
        ],
        ],
        ],
        ],
        ],
        ],
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(found.leading.iter().flatten().all(is_bound), "{term}");
        assert!(read > 600, "{read}");
        assert!(wrong.is_empty(), "{} of them:\n{shown:#?}", wrong.len());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(driven.errors, []);
        assert_eq!(held_against_the_table(&may.names, &driven), [""; 0]);
        assert_eq!(leading.join(" "), wanted, "{term}");
        assert_eq!(ours, theirs, "{term}: the binders");
        assert_eq!(ours, theirs, "{term}: what is bound in the term");
        assert_eq!(read[2].at.text(src), "x");
        assert_eq!(refused, [""; 0], "the scope checker refuses these");
        assert_eq!(seen, tokens);
        bound,
        checked.resolutions
        column: 0,
        crate::fmt::format_term(src, at, &syntax, &guests, place, StackBudget::UNLIMITED);
        decls,
        for b in found.bound.iter().filter(|b| !binds(b.at)) {
        for m in found.mentioned.iter().filter(|_| by_scopes) {
        for m in found.mentioned.iter().filter(|m| binder(m).is_none()) {
        for path in super::print::files(&["fixtures/surface/accept", "lib/src"]) {
        for r in rows
        for w in &wrong {
        found
        found
        indent: 0,
        let (mut not_driven, mut with_syntax) = (0, 0);
        let (mut read, mut wrong) = (0, Vec::new());
        let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
        let all = mentions_by_line(src);
        let at = Span::new("\tp = ".len(), src.len());
        let behind = super::plugin::behind(texts.into_iter().collect());
        let binder = |m: &crate::plugin::Mentioned| m.binder.filter(|b| binds(*b));
        let binds = |at: Span| {
        let checked = check_with(&src, TEXT_MODULE, &mut resolve, opts);
        let driven = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        let found =
        let found = all.iter().find(|m| m.0 == name && m.1 == line);
        let found = names_at(term, Span::new(0, term.len())).expect(term);
        let guests = both();
        let guests = Guests::new(&guests, StackBudget::UNLIMITED);
        let is_bound = |at: &Span| found.bound.iter().any(|b| b.at == *at);
        let kind = |v: &PatternVariable| match v.by {
        let leading = Vec::from_iter(found.leading.iter().map(text));
        let leads_to_a_binder = |r: &Resolution| {
        let may = crate::plugin::names_in_file(src, Guests::new(&none, stack)).expect("it parses");
        let mut resolve = WithPlugins::new(behind, both()).expect("each root is a library");
        let mut shown: Vec<&String> = Vec::new();
        let mut theirs: Vec<(u32, Span)> = (rows.iter().filter(|r| leads_to_a_binder(r)))
        let mut theirs: Vec<Span> =
        let mut words = d.text(src).split_whitespace();
        let none = crate::plugin::Plugins::default();
        let opts = CheckOptions {
        let ours: Vec<(u32, Span)> = (found.mentioned.iter())
        let ours: Vec<Span> = (found.bound.iter().map(|b| b.at).filter(|b| binds(*b))).collect();
        let path = std::path::Path::new("Main.antt");
        let read = read(src).expect("parses");
        let refused: Vec<String> = (checked.decls.iter().flat_map(|d| &d.errors))
        let rows: Vec<&Resolution> = (rows.iter())
        let seen: Vec<_> = read.iter().map(|it| (it.kind, &*it.text)).collect();
        let term = at.text(&src);
        let term = format!("{}x{}", "(".repeat(4_000_000), ")".repeat(4_000_000));
        let text = |at: &Option<Span>| at.map_or("_", |at| at.text(term));
        let texts = TEXTS.map(|(name, text)| (name.to_string(), text.to_string()));
        let twin = super::entry::printed(path, src, stack, None, true).expect("it is driven");
        let uses = uses_in_term_with(&src, at, &syntax, guests).expect("lexes");
        mentioned,
        names_in_term(
        outside
        refused.message.finding().starts_with("deep nesting"),
        seen,
        shown.truncate(45);
        super::with_large_stack(move |stack| {
        term,
        theirs.dedup();
        theirs.dedup();
        took < std::time::Duration::from_secs(5),
        under,
        use_tree_as_read(src, Span::new(0, src.len()), StackBudget::UNLIMITED).expect("a tree")
        words.find(|w| !marks.contains(w)) == Some(first)
        {
        || (on_a_line_of("from", decls, at, src) && decls.iter().any(uses))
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
        })
        };
        };
        };
        };
    "(i j : 𝕀) (φ : 𝔽) [ φ ] → ℕ [ i = 0 ↦ f i | φ ∧ (j = i) ↦ zero ]",
    "(x : ℕ) {y : B x} (z w : B (x + y)) → B (x + z)",
    "(x : ℕ) × B x → ℕ",
    "λ a i. com i 1 (i. B i) a [ i = 0 ↦ _. i ] + coe 0 i (j. B j) i",
    "λ a i. hcom 0 i a [ i = 0 ↦ j. f j | (∀ k. k = i) ∨ (i = 1) ↦ i. f i ]",
    "λ f. unfold f in f zero",
    "λ h g. rw h at g",
    "λ h. rw (← h, f) (f h)",
    "λ i. f (i = 0) [ ∀ j. j = i ] [ i = 1 ↦ i ]",
    "λ n m. elim n as (λ n. B n) [ zero ↦ m | suc (suc (m → h)) ↦ h + m + n ]",
    "λ n. elim [ zero ↦ n | suc n ↦ elim n [ zero ↦ n | Words.Nat.suc {k} ↦ k + n ] ]",
    "λ p. let (a, b) = p in a + b + p.fst + p.0",
    "λ Words f. f (package.Words.Nat.suc Words) + Words.fst + f Words.Nat.zero",
    "λ x (y : B x) {z} {u = v} (a, (b, _)). x + y + z + v + a + b",
    "λ x y. f (record { y : B x ; x : B y ; 0 : B x ; z : B x }) + x + y",
    "λ x y. λ ((x, z) : B x y) (record { y = w } : B x z). w + x + y + z",
    "λ x. (x : B x) → B x",
    "λ x. do ((x, y) : B x) ← f x ; x + y",
    "λ x. do (x : B x) ← x ; {y} ← x ; _ ← y ; let (a, x) : B x = x ; (do x ← a ; x) ; x",
    "λ x. do record { x = y } ← f x ; let record { y = x } = y ; x + y",
    "λ x. do y ← f x ; f y ; let z = y ; (a, x) ← z ; a + x + y",
    "λ x. f ((x y : B x) × B (x + y)) + x",
    "λ x. f ((λ x. x) x) + x",
    "λ x. f do\n    x ← f x\n    f x\n    x",
    "λ x. let x : B x = f x in f x",
    "λ x. record { x = x.x ; f = f {x = x} ?x _ {! x !} }",
    "λ x. Type (ℓ ⊔ (ℓ + 1)) → f {ℓ} x",
    "λ x. V x x x x + vin x x x + vproj x x x + in_s x + out_s x",
    "λ x. x + ⟪ x \"x ⟫\" ⟫ + x",
    "λ x. λ (y, record { x = z ; y = record { z = x } }). x + y + z",
    "λ x. λ record { x = y ; y = (x, z) }. let record { z = x ; 0 = _ } = x + y + z in x + y + z",
    "λ x. λ x. x",
    "λ «in». «in» + f «in»",
    "λ ◌>>◌. do ◌>>=◌ ← zero ; zero ; x ← zero ; x",
    "λ ⟨◌⟩ a. f ⟨◌⟩ + a",
    (all.difference(&binds)
    (decls.iter().find(|d| d.covers(at))).is_some_and(|d| {
    (found.expect("it parses").names.mentioned.iter())
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .collect()
    .expect_err("too deep");
    .map(|at| format!("the pattern's name at {} (listed)", at.start))
    // (and nothing that stands in a use is given)
    // (behind a host's tab the first line's columns are not known, which matters only if the text goes on to another line)
    // (the lexer's, and the guest's through it)
    // (with a walk over the binders in scope at each `A`, 20,000,000,000 comparisons)
    // a dotted name whole, held to the binders by its first name
    // a field reaches the fields after it; the record's own name does not
    // a fixity line among a definition's lines does not end it: the level parameter reaches the clause, whose head is no variable
    // a formula by itself, a proof's type, a system that stands first
    // a function of a `where` block does not reach the one before it
    // a path after `package.` means nothing of the file's
    // a string of this guest's may hold its closer, so the plug-in has been asked where the use ends
    // a variable hides a declared name that comes later: here a parameter, a constructor
    // a Σ binder's names reach to the end of its sequence, and no further
    // after `unfold`, a definition
    // an empty block ends where it begins
    // each mention, with the line on which its binder stands: none, if it is free in the file
    // each word of a sequence by itself, whatever operators and tactics there may be
    // the column is the host's, and line 0 is the one that `at` begins on
    // the constructors of a `mutual` block's data type reach the whole block
    // the nearest binder; and of two in one telescope, which the scope checker refuses, the later
    // the two mean what they mean where the block begins
    // what is in scope at a place is what has the place in its scope
    // what the formatter respells reads alike; an escape that it keeps does not
    ] {
    ] {
    ];
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(at.covers(refused.at), "{refused:?}");
    assert!(outside.is_err_and(|r| r.message.finding().contains("not a range of the text")));
    assert!(outside.is_err_and(|r| r.message.finding().contains("not a range of the text")));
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
    assert_eq!((binder(src, "ℓ", 3), binder(src, "+", 3)), (Some(1), None));
    assert_eq!((toks.toks[0].line, toks.toks[0].col), (1, 4));
    assert_eq!(around, ["ℓ", "A", "g", "id", "a", "helper", "b"]);
    assert_eq!(binder(src, "lib.f", 2), None);
    assert_eq!(binder(src, "x", 2), Some(1));
    assert_eq!(binder(src, "x", 3), Some(1));
    assert_eq!(bound(&["L.{O, so, b}"]), "C::a:Match x:Match");
    assert_eq!(bound(&["L.{O, so, C::a, b}"]), "x:Match");
    assert_eq!(bound(&["L.{O, so, C::a, d as b}"]), "b:Match x:Match");
    assert_eq!(comments(toks.leading(TokIx(0))), ["-- a"]);
    assert_eq!(comments(toks.leading(TokIx(6))), ["-- c"]);
    assert_eq!(comments(toks.trailing(TokIx(5))), ["{- b -}"]);
    assert_eq!(Err(&refused), formatter.as_ref());
    assert_eq!(refused.at, Span::new(4, 5));
    assert_eq!(refused.message.finding(), "this string is not closed");
    assert_eq!(term("f \"\\u{41}\" '"), term("f \"A\" «'»"));
    assert_eq!(toks.span(TokIx(6)), Span::at(at.end as usize));
    assert_eq!(tree("a.{b, c}"), tree("a.{\n  b, -- d\n  c,\n}"));
    assert_ne!(term("package.a.x"), term("«package».a.x"));
    assert_ne!(tree("a.*"), tree("a.«*»"));
    assert_ne!(tree("a.{b}"), tree("package.a.{b}"));
    assert_ne!(tree("a.{}"), tree("package.a.{}"));
    each.collect::<Vec<_>>().join(" ")
    for (at, by_scopes) in terms {
    for (src, read) in [
    for (term, wanted) in [
    for src in ["do x; ⟪ a ⟫", "do\n  x -- c\n  ⟪ a ⟫\n"] {
    let (all, ours) = (listed(&|_| true), listed(&|by| by == BoundBy::Match));
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let (syntax, guests) = (syntax_of_the_header(HEADER).expect("lexes"), both());
    let around: Vec<&str> = (found.names.bound.iter())
    let at = Span::new(src.find('{').unwrap() + 1, src.rfind('}').unwrap());
    let at = Span::new(src.find('λ').unwrap(), src.rfind('}').unwrap());
    let at = src.find("g b").expect("there");
    let binder = |src: &str, name: &str, line: usize| {
    let binding = (driven.resolved.iter())
    let binds: BTreeSet<Span> = binding.map(|r| r.occurrence).collect();
    let binds: Vec<String> = (found.bound.iter())
    let bound = |lent: &'static [&'static str]| {
    let bound: Vec<(&str, BoundKind)> = (found.names.bound.iter())
    let comments = |trivia: &[Trivium]| -> Vec<&str> {
    let decls: Vec<&str> = found.decls.iter().map(|d| d.text(src)).collect();
    let each = bound.iter().map(|v| format!("{}:{:?}", v.name, v.by));
    let formatter =
    let found = crate::plugin::names_in_file(&src, guests).expect("it parses");
    let found = crate::plugin::names_in_file(src, Guests::new(&none, StackBudget::UNLIMITED));
    let found = crate::plugin::names_in_file(src, Guests::new(&none, StackBudget::UNLIMITED));
    let found = found.expect("it parses");
    let found = names_at(&term, Span::new(0, term.len())).expect("parses");
    let found = names_at(term, Span::new(0, term.len()))
    let found = names_in_file(src, Guests::new(&none, StackBudget::UNLIMITED)).expect("it parses");
    let guests = both();
    let guests = Guests::new(&guests, StackBudget::UNLIMITED);
    let guests = Guests::new(&guests, StackBudget::UNLIMITED);
    let guests = Guests::new(&guests, StackBudget::UNLIMITED);
    let guests = || Guests::new(&guests, StackBudget::UNLIMITED);
    let is_local = |r: &Resolution| matches!(r.kind, ResKind::Local(_));
    let line = |at: Span| 1 + src[..at.start as usize].matches('\n').count();
    let line = |at: Span| 1 + src[..at.start as usize].matches('\n').count();
    let listed = |by: &dyn Fn(BoundBy) -> bool| -> BTreeSet<Span> {
    let marks = ["pub", "unfoldable"];
    let matched = (may.bound.iter().filter(|b| b.in_pattern).map(|b| b.at))
    let mentioned: Vec<(&str, usize, Option<usize>)> = (found.names.mentioned.iter())
    let mentions: Vec<String> = (found.mentioned.iter())
    let mut src = format!("{HEADER}{DEFINITIONS}");
    let none = crate::plugin::Plugins::default();
    let none = crate::plugin::Plugins::default();
    let none = crate::plugin::Plugins::default();
    let open = "f ⟪ \"";
    let outside = names_at(src, Span::new(0, src.len() + 1)).expect_err("no range");
    let outside = term_as_read("x", Span::new(0, 2), &syntax, guests);
    let outside = tokens_in_term(src, Span::new(0, src.len() + 1), &syntax, guests());
    let own = rows
    let place = crate::fmt::Place {
    let read = |src: &str| term_as_read(src, Span::new(0, src.len()), &syntax, guests);
    let refused = names_at(open, Span::new(0, open.len())).expect_err("a string is open");
    let refused = names_at(src, at).expect_err("a bracket is open");
    let refused = read("f\n  (x,)").expect_err("no term");
    let refused = super::with_large_stack(|stack| {
    let rows = resolutions(&src);
    let seen: Vec<(TokKind, &str, &str)> = (0..toks.len() as u32)
    let src =
    let src = "data D (x : N) : Type 0 where\n  x : D z\n  y : P x → D z\n";
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata V : Type 0 where\n  nil : V\n  cons : {n : ℕ} → ℕ → V → V\n\n\
    let src = "f : N\nR : N\n\nrecord R : Type 0 where\n  f : R\n  g : P f\n\nlast : R\n";
    let src = "fn f()\n  requires { -- a\n    «in» + M.x ⟪ a \"⟫\" ⟫ {- b -}\n    -- c\n  }\n";
    let src = "fn f()\n  requires { λ x. (x\n    + }\n";
    let src = "from lib.M use x\n\nmod _ {ℓ} (A : Type ℓ) where\n  open r use f as g\n\n  pub id : A → A\n  id a = helper a x\n    where\n      helper : A → A\n      helper b = g b\n\nagain : A\nagain = id g ℓ\n\nmutual\n  even : N\n  even = odd\n\n  odd : N\n  odd = even\n";
    let src = "lib : N\nlib = unfold package.lib.f in x\n";
    let src = "mutual\n  f : B\n  f = b\n\n  data B : Type 0 where\n    b : B\n";
    let src = "x : T\nx = x\n\nmod _ where\n";
    let src = "◌+◌ {ℓ} : T ℓ\ninfixl 6 ◌+◌\na + b = Type ℓ\n";
    let src = format!(
    let src = src.to_string();
    let term = "λ x. f -- x\n  {- x -} \"x\" ⟪ x \"⟫ x\" ⟫ x";
    let term = "λ x. record { x = (r).x ; y = g {x = x} ?x _ {! x !} }";
    let term = format!("{}→ A", "(x : A) (y : A) ".repeat(100_000));
    let term = |src: &str| read(src).expect("parses");
    let terms = (TERMS.iter().map(|t| (*t, true))).chain(BY_RULES_OF_THEIR_OWN.map(|t| (t, false)));
    let terms: Vec<(Span, bool)> = terms
    let tokens = [
    let toks = tokens_in_term(src, at, &syntax, guests()).expect("lexes");
    let took = watch.elapsed();
    let tree = |src: &str| {
    let under: Vec<Vec<&str>> = (uses.iter())
    let uses = crate::plugin::uses_in_file_with(&src, guests).expect("it lexes");
    let uses = |d: &Span| d.covers(at) && d.text(src).split_whitespace().any(|w| w == "use");
    let watch = super::OnCpu::start();
    MentionKind, Refusal, TermNames, WithPlugins, names_in_term, syntax_of_the_header,
    names_in_term(src, at, &syntax, guests)
    on_a_line_of("use", decls, at, src)
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says(
    says("(x : A) × B x → x", &["x| × B x"], "A B x^0 x");
    says("[ φ ↦ a ]", &[], "φ a");
    says("coe r s (i. i) i", &["i|. i"], "r s i^0 i");
    says("do f (← a) (← g (← b))", &[], "f ◌>>=◌ a ◌>>=◌ g ◌>>=◌ b");
    says("f [ a, b ]", &[], "f ◌∷◌ a b []");
    says("hcom r s a [ φ ↦ j. j ]", &["j|. j"], "r s a φ j^0");
    says("k do\n  x ← m\n  x\n", &["x|\n  x"], "k ◌>>=◌ m x^0");
    says("let (a, b) = a in b", &["a| in b", "b| in b"], "a b^1");
    says("let x : T x = v x in b x", &["x| in b x"], "T x v x b x^0");
    says("rw (← e) t", &[], "rw ← e t");
    says("λ at. rw e at h", &["at|. rw e at h"], "rw e at^0 h");
    says("λ x x. x", &["x| x. x", "x|. x"], "x^1");
    says("λ x. (λ x. x) x", &["x|. (λ x. x) x", "x|. x"], "x^1 x^0");
    says("λ «in». «in» «λ».x", &["in|. «in» «λ».x"], "in^0 λ.x:path");
    says(term, &[&format!("x|{}", &term["λ x".len()..])], "f x^0");
    super::with_large_stack(move |stack| {
    super::with_large_stack(|stack| {
    super::with_large_stack(|stack| {
    term_as_read, tokens_in_term, use_tree_as_read, uses_in_term_with,
    use BoundKind::{Declared, Level, Opened, Variable};
    use crate::plugin::{BoundKind, names_in_file};
    use crate::plugin::{BoundKind, names_in_file};
    use TokKind::{Eof, Name, QName, SyntaxBody, SyntaxClose, SyntaxOpen};
    use TokKind::{Name, Semi, SyntaxBody, SyntaxClose, SyntaxOpen, VClose, VOpen};
    }
    }
    }
    }
    })
    })
    })
    });
    });
    };
    };
    };
    };
    };
    };
";
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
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
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ([`names_in_term`]), and its tokens ([`tokens_in_term`]). The plug-ins are the two guests of [`super::extent`].
//! What a host asks of a term in its own text, with no session: the names that the term binds and mentions
/// [`names_in_file`] and the scope checker read the accepted fixtures and antt's own library alike. Of each file: what binds is what the
/// [`names_in_term`] of the stretch `at` of `src`, with the syntax of [`HEADER`] in force.
/// `(← e)` is a tactic's list, and its `←` a word by itself, as before.
/// `data`, `record_decl`, `named_spelled`).
/// `name:kind` of each, one after another.
/// `term` binds `bound`, each written `name|scope`, with a `?` in front if its `in_pattern` is set. It mentions `mentioned`, each
/// A host is told before it submits the group: a constructor's name that it has not lent binds. What it had antt read and then dropped is not listed.
/// A nested action binds nothing that a text names. In a `do` block its `←` mentions `◌>>=◌`, which means what it means where the block begins. Outside one
/// Each mention of `src` with the line on which it stands and that of its binder, if the file binds it.
/// each reaches.
/// followed by `^` and the number of its binder among `bound`, if it has one, and by its kind, if that is not `Name`.
/// free has its site elsewhere; and the scopes alone give each mention's binder.
/// give each mention's binder.
/// mentions' binders and its free names are held against the scope checker's table. For [`TERMS`] the binders' scopes alone must also
/// scope checker's table has a binding row for; each mention's binder is the site of its row, where that lies in the file; what is
/// stand where a constructor's could ([`crate::plugin::Bound::in_pattern`]) it lists exactly those that have one.
/// Terms in which a name is read by a rule of its own, and not as the binders' scopes say.
/// Terms that the scope checker accepts after [`HEADER`] and [`DEFINITIONS`], with a level parameter `ℓ`. (Few of them type-check: only their names matter.)
/// The definitions that the terms of [`the_walk_and_the_scope_checker_agree`] name.
/// The scope checker's table of what each name of `src` means.
/// The terms stand in one file, so [`names_in_term`] and the scope checker read the same places. For each term its binders, its
/// What [`names_in_file`] says of a small file, which need not scope: where each declaration stands, of what kind each binder is, and how far
/// What Rattle wants the call for: the binders that a use of a plug-in's syntax in a file stands under are those whose scopes hold the use.
/// What the accepted texts show rarely or never, by the scope checker's rules as they are read (`Scoper::block_decls`, `mutual`, `where_block`,
/// Where [`crate::session::entry::Built::pattern_variables`] parts from the scope checker's table: each name that it lists has a binding row, and of the names that
/// Whether that declaration is an import. A clause may begin with the name `from` too.
/// Whether the declaration among `decls` that `at` stands in begins, after its marks, with the word `first`.
];
];
B : ℕ → Type 0
B = λ n. ℕ
const BY_RULES_OF_THEIR_OWN: [&str; 2] = [
const DEFINITIONS: &str = "\
const HEADER: &str = "from Words.Nat use ℕ, zero, suc, ◌+◌\nfrom Words.Say use syntax ⟪◌⟫\n\n";
const TERMS: [&str; 33] = [
f : ℕ → ℕ
f = λ n. n
fn a_do_block_binds_to_its_end_and_mentions_its_two_operators() {
fn a_host_is_given_a_term_as_it_is_read() {
fn a_host_is_given_the_tokens_of_a_term() {
fn a_host_is_told_what_a_term_binds_in_its_scope() {
fn a_list_mentions_its_two_names() {
fn a_long_telescope_costs_its_length() {
fn a_nested_action_mentions_the_blocks_operator_and_binds_nothing() {
fn a_term_nested_deeper_than_the_stack_is_refused() {
fn a_term_that_does_not_parse_is_refused_in_the_parsers_words() {
fn each_form_binds_as_far_as_it_reaches() {
fn held_against_the_table(may: &TermNames, driven: &super::entry::Driven) -> Vec<String> {
fn in_a_cases_left_side_a_name_binds_or_not_by_the_scope() {
fn kinds(bound: &[PatternVariable]) -> String {
fn mentions_by_line(src: &str) -> Vec<(String, usize, Option<usize>)> {
fn names_at(src: &str, at: Span) -> Result<TermNames, Refusal> {
fn on_a_line_of(first: &str, decls: &[Span], at: Span, src: &str) -> bool {
fn on_an_import_line(decls: &[Span], at: Span, src: &str) -> bool {
fn resolutions(src: &str) -> Vec<Resolution> {
fn says(term: &str, bound: &[&str], mentioned: &str) {
fn the_binders_that_a_use_of_syntax_in_a_file_stands_under() {
fn the_leading_binders_are_those_of_the_arguments() {
fn the_names_of_a_file() {
fn the_names_of_a_file_where_few_texts_go() {
fn the_walk_and_the_scope_checker_agree() {
fn the_walk_of_a_file_and_the_scope_checker_agree() {
fn what_a_mention_is() {
fn what_is_left_out() {
fn what_the_patterns_of_a_group_bind() {
infixl 1 ◌>>=◌ ◌>>◌
m >> n = n
m >>= k = k m
use antt_terms::StackBudget;
use crate::plugin::{
use crate::scope::{ResKind, Resolution};
use crate::session::entry::{BoundBy, Entry, GuestScope, ImportLine, PatternVariable};
use crate::session::{CheckOptions, MemoryModules, TEXT_MODULE, check_with};
use crate::span::Span;
use crate::token::{Guests, TokIx, TokKind, Trivium};
use std::collections::BTreeSet;
use super::extent::{TEXTS, both};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ
◌>>◌ : ℕ → ℕ → ℕ
