























































                    .map(|it| (&*it.doing, it.whose.as_ref().map(|it| &*it.describe))),
                 dep : (k n : ℕ) → Ix n → Sort k\ndep zero n i = ℕ\ndep (suc k) n i = ℕ\n\n\
                 record Rv : Type 0 where\n  v : dep zero (g 13 zero) (ix (g2 13 zero))\n\nt : Rv → ℕ\n\
                 t r = let e : Eqv (g 12 (suc zero)) (g2 12 (suc zero)) = rf (g 12 (suc zero)) in keep (idf r.v) zero\n"
                "" => assert!(told.iter().all(|it| it.1.is_none()), "{rows:?}"),
                "`(g 0)` fits `_`"
                "`p` fits `_`",
                "`s` fits `_`",
                "`x` fits `_`",
                "{g2}data Ix : ℕ → Type 0 where\n  ix : (n : ℕ) → Ix n\n\nabbrev Sort : ℕ → Type 1\nSort zero = Type 0\nSort (suc k) = Type 0\n\n\
                "{name}: {:?}",
                "{PRELUDE}{}",
                "{rows:?}"
                "{}",
                .contains("stopped at the step limit (400000 steps"),
                .into(),
                // (no place in a header is named)
                _ => assert!(told.contains(&(doing, whose)), "{text}: {rows:?}"),
                abbrev last : ℕ → ℕ\nlast zero = zero\nlast (suc n) = last n\n\n";
                abbrev last : ℕ → ℕ\nlast zero = zero\nlast (suc n) = last n\n\n";
                d.notes
                d.notes.len() == 2 && both && told("`search L`") && told("a guess too"),
                e.limit,
                e.words()
                rows.iter()
                rows.windows(2).all(|two| two[0].steps >= two[1].steps),
                Some(crate::elab::error::Limit::Steps),
                through_a_later_solution(n, &body.replace("LAST", &format!("h{n}")))
             abbrev dbl : {{x : Tr}} → ℕ → Tr → P x → Tr\ndbl zero s p = s\ndbl (suc n) s p = dbl n (join s s) p\n\n\
             data IsT : Tr → Type 0 where\n  isT : (a : Tr) → IsT a\n\n\
             needs : (s : Tr) → (a : Tr) → (P s → IsT a) → ℕ\nneeds s a f = zero\n\n\
             t : (s : Tr) → ℕ\nt s = needs s _ (λ p. isT (dbl {} s p))\n",
             t : ℕ\nt = wk (rf _) (rf _) (rf _) (is 15)\n"
             wk : {a0 a1 a2 d : ℕ} → Eqv (g a2 zero) (suc d) → Eqv (hh a1) (suc a2) → Eqv (hh a0) (suc a1) → Is a0 → ℕ\nwk e2 e1 e0 i = zero\n\n\
            "",
            "abbrev hh : ℕ → ℕ\nhh zero = zero\nhh (suc n) = suc n\n\n\
            "cc : VV (g 12 zero)\ncc = mk _\n\nt : ℕ\nt = both (wait (rf _) (is 12)) (take (VV (g 12 (suc zero))) cc)\n".into(),
            "mod _ (v : VV (take (F (last (pow 15))) _)) where\n  t : ℕ\n  t = wait (rf _) (is 3)\n",
            "one-element",
            "reading-back",
            "t : ℕ\nt = take (F (last (pow 15))) _\n",
            "{PRELUDE}join : Tr → Tr → Tr\njoin a b = node a b\n\n\
            "{PRELUDE}{prelude}t : ℕ\nt = wp (leaf zero) {} {} {tuple} (pin node)\n",
            "{spin}record R2 : Type 0 where\n  a : One\n  b : {dear}\n\nt : ℕ\nt = take R2 _\n"
            "{}",
            "{}",
            ("bare", "`d` fits `_`"),
            ("built", "h = k})` fits `_`"),
            ("forced", Some("`(pick n l)` fits `_`")),
            ("hidden", None),
            ("inside", Some("`(cons 0 c)` fits `_`")),
            ("left_out", "the implicit argument {A} of `app`"),
            ("matched", None),
            ("name", Some("`c` fits `_`")),
            ("other", "`(record {f = a.f})` fits `_`"),
            ("path", "`w.db` fits `_`"),
            ("same", Some("`nil` fits `_`")),
            ("typed", Some("`nil` fits `_`")),
            ("unnamed", None),
            ("written", "`_`"),
            )
            ),
            );
            );
            );
            );
            ..on
            [
            ]
            assert!(
            assert!(
            assert!(!d.errors[0].at_a_limit(), "{}: {:?}", d.name, d.errors);
            assert!(d.notes.iter().any(|(_, it)| it.starts_with(&words)));
            assert!(d.status.is_rejected(), "{name}: {:?}", d.status);
            assert!(e.words().starts_with("in its elaboration"), "{}", e.words());
            assert!(note.contains("checked in each case"), "{name}: {note}");
            assert!(says(name, "`yes` fits `_`"), "{name}");
            assert!(stopped || alike, "{shown}: at {tenths} tenths {:?}", t.errors.first());
            assert!(told, "{fits}: {:?}", d.notes);
            assert_eq!(
            assert_eq!(d.notes.first().map(|n| what_fits(&n.1)), told, "{name}");
            assert_eq!(d.status, Status::Rejected, "{name}");
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(d.status, Status::Unsolved, "{name}: {:?}", d.errors);
            assert_eq!(t.status, Status::Admitted, "{text}");
            d.notes.first().map(|n| what_fits(&n.1).to_string())
            d.notes.first().map(|n| what_fits(&n.1).to_string())
            d.notes.iter().any(|(_, words)| words.contains(what))
            d.notes.iter().map(|(_, words)| first(words)).collect()
            d.notes.iter().map(|(_, words)| first(words)).collect()
            d.notes.iter().map(|(_, words)| first(words)).collect()
            d.notes.iter().map(|(_, words)| what_fits(words)).collect()
            e.expected().is_some() && e.actual().is_some(),
            e.words()
            e.words()
            e.words()
            first.notes.first().map(|n| what_fits(&n.1)),
            format!(
            format!(
            format!("idn : ℕ → ℕ\nidn n = n\n\nt : ℕ\nt = both (wait (rf _) (is 12)) ({}zero{})\n", "idn (".repeat(deep), ")".repeat(deep)),
            let alike = t.status == want && t.errors.first().map(|e| e.kind.name()) == first.map(|e| e.kind.name());
            let blocks = crate::report::obligations_text(name, &d.obligations, |_| String::new());
            let both = told(whole) && told("`k` fits `_`");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let e = refusal(c);
            let first = |words: &String| what_fits(words).to_string();
            let first = |words: &String| what_fits(words).to_string();
            let first = |words: &String| what_fits(words).to_string();
            let note = d.obligations[0].note.as_deref().unwrap_or_default();
            let notes = d.notes.iter().map(|(_, words)| words.clone());
            let rows = t.spent.as_ref().map_or(&[][..], |it| &it.own_work);
            let stopped = t.status == Status::Skipped || t.errors.first().is_some_and(ElabError::at_a_limit);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let t = with(&text, Some(most.elaboration.max(most.kernel) * tenths / 10), of_t);
            let told = d.notes.iter().any(|(_, words)| words.contains(fits));
            let told = Vec::from_iter(
            let told = |what: &str| d.notes.iter().any(|(_, words)| words.contains(what));
            let words = format!("`(N × B)` fits {what}");
            limits: steps.map_or(on.limits, |n| on.limits.with_max_steps(n)),
            match doing {
            None,
            notes.chain(blocks).collect::<Vec<_>>().join("\n")
            numeral(4),
            numeral(depth)
            numeral(depth)
            Some("`_`"),
            Some("`c` fits `_`")
            Some("the implicit argument {b} of `wait`"),
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            Status::Rejected,
            told.map(Option::unwrap_or_default),
            waits,
            }
        "t : (s : Tr) → ℕ\nt s = via s {number} (λ {}. {body}) (pin node)\n",
        "t : Eqv (g {0} zero) (g {0} (suc zero))\nt = rf _\n",
        (
        (
        (
        (
        (
        (
        (
        ("both (take ℕ _) (take ℕ _)", Status::Unsolved),
        ("keep LAST zero", Status::Admitted),
        ("mod _ (v : VV (take (F (g 14 zero)) _)) where\n  t : ℕ\n  t = zero\n".to_string(), Status::Admitted),
        ("record R2 : Type 0 where\n  a : One\n  b : F (g 14 zero)\n\nt : ℕ\nt = take R2 _\n".to_string(), Status::Admitted),
        ("t : ℕ\nt = wait (rf _) (is 14)\n".into(), Status::Admitted),
        ("take ℕ ?", Status::HasHoles),
        ("take ℕ _", Status::Unsolved),
        ("take ℕ zero", Status::Admitted),
        (format!("t : (a b : ℕ) → ℕ\nt a b = both ({}) ({})\n", blank('a'), blank('b')), Status::Admitted),
        (through_a_later_solution(3, &format!("both (take ℕ _) {}", numeral(800))), Status::Unsolved),
        (through_a_later_solution(3, &format!("take (VV {}) _", numeral(30_000))), Status::Unsolved),
        (through_a_later_solution(8, &format!("both (take ℕ zero) {}", numeral(40_000))), Status::Admitted),
        (universe(14, "take ℕ (keep (idf y) zero)"), Status::Admitted),
        (universe(2, "take ℕ (keep y zero)"), Status::Admitted),
        (waits, "retrying", None),
        )
        )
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
        // (the first sentence is the note's first line)
        ] {
        ] {
        ] {
        abbrev All : (n : N) → Vec n → Type 0\nAll n nil = N\nAll n (cons k v) = N × All k v\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        abbrev and : B → B → B\nand yes b = b\nand no b = no\n\
        abbrev at : (B → B) → B → Type 0\nat f k = Tag (f k)\n\
        abbrev At : Fn → Type 0\nAt r = (n : ℕ) → Is (r.at n)\n\
        abbrev at-g : In → Type 0\nat-g i = Tag (i.f i.g)\n\
        abbrev By : Two → Type 0\nBy p = Is p.one\n\
        abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\
        abbrev dear : N → N\ndear zero = last (two-to 30) zero\ndear (suc n) = n\n\
        abbrev double : N → N\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\
        abbrev ev : N → B\nev z = yes\nev (s z) = no\nev (s (s n)) = ev n\n\
        abbrev ex : N → N\nex z = s z\nex (s n) = dbl (ex n)\n\
        abbrev Fam : ℕ → ℕ → Type 0\nFam unread c = F c\n\
        abbrev G : N → L N → Type 0\nG zero l = Shows l\nG (suc n) l = Tag (len l)\n\
        abbrev held : B → B → Type 0\nheld d k = Tag k\n\
        abbrev held : Db → B → Type 0\nheld d k = Tag (d.at.f k)\n\
        abbrev it : (n : N) → Tag (dear n) → N\nit n t = n\n\
        abbrev last : N → N → N\nlast zero m = m\nlast (suc n) m = last n n\n\
        abbrev len : {A : Type 0} → L A → N\nlen nil = zero\nlen (cons x xs) = suc (len xs)\n\
        abbrev or : B → B → B\nor yes b = yes\nor no b = b\n\
        abbrev pick : N → L N → L N\npick zero l = l\npick (suc n) l = nil\n\
        abbrev plus : N → N → N\nplus zero b = b\nplus (suc a) b = suc (plus a b)\n\
        abbrev seen : At yes → B → Type 0\nseen a k = Tag (a.f k)\n\
        abbrev T : N → Type 0\nT zero = N\nT (suc n) = N × N\n\
        abbrev two-to : N → N\ntwo-to zero = 1\ntwo-to (suc n) = double (two-to n)\n\
        alias : {s : ℕ} (c : ℕ) → Is s → Fam s c\nalias c (is s) = made _ c\n\
        all : B → R → B → B\nall a r b = a\n\
        and : B → B → B\nand yes b = b\nand no b = no\n\
        assert!(
        assert!(
        assert!(!says("form", "unfold"));
        assert!(!told("form").iter().any(|it| it.contains(" fits ")));
        assert!(first.is_none_or(|e| !e.at_a_limit()), "{shown}: {first:?}");
        assert!(first.is_some_and(|first| first.contains("`search L`")));
        assert!(fits.contains("`(x ⊕ y)` fits `_`"), "{fits}");
        assert!(fits.contains("≟ `and (x ⊕ y) y`"), "{fits}");
        assert!(said.contains("tried: `pred (?"), "{said}");
        assert!(says("whole", "`p` fits `_`"));
        assert!(told("`x` fits `_`") && !told("component"), "{pruned:?}");
        assert!(told("bad").is_empty());
        assert!(told("in-place") && !told("bounded"));
        assert!(told("wrong").is_empty() && told("half").is_empty());
        assert!(told("wrong").is_empty() && told("part").is_empty());
        assert!(told("wrong").is_empty());
        assert!(told("wrong").is_empty());
        assert!(told, "{:?}", t.notes);
        assert!(told, "{:?}", t.notes);
        assert!(typed.contains("a term of type `Of (x ⊕ y)`"), "{typed}");
        assert_eq!(
        assert_eq!(
        assert_eq!(d.status, Status::Unsolved, "{:?}", d.errors);
        assert_eq!(first.errors[0].kind.name(), "RewriteUndetermined");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        assert_eq!(t.status, Status::Unsolved, "{:?}", t.errors);
        assert_eq!(t.status, Status::Unsolved, "{:?}", t.errors);
        assert_eq!(told("by-rw"), ["`x` fits `_`", "`y` fits `_`"]);
        assert_eq!(told("by-simp"), told("by-rw"));
        assert_eq!(told("case"), ["`x` fits `_`"]);
        assert_eq!(told("fits"), ["`(g u)` fits `_`", "`v` fits `_`"]);
        assert_eq!(told("fits"), ["`(N.suc k)` fits `_`"]);
        assert_eq!(told("fits"), ["`x` fits `_`", "`y` fits `_`"]);
        assert_eq!(told("later")[1], "`(N.suc k)` fits `_`");
        assert_eq!(told("sig"), ["`x` fits `_`", "`y` fits `_`"]);
        assert_eq!(told("twice"), ["`k` fits `_`"]);
        assert_eq!(told, [Some("`a` fits `_`".to_string()), None]);
        assert_eq!(what_fits(&t.notes[0].1), "`(f (suc m))` fits `_`");
        assert_eq!(whole.status, want, "{shown}: {first:?}");
        at : (n : N) (l : L N) → G n l → N\nat n l g = n\n\
        at : (n : ℕ) → Is (pred n) → ℕ\nat n p = n\n\
        axiom app : {A : Type 0} → (A → N) → A → N\n\
        axiom at : (F : (x : N) → T x → Type 0) (x : N) → ((p : T x × N) → F x p.0) → N\n\
        axiom at_two : (F : N → N → Type 0) (x y : N) → F x y → N\n\
        axiom carry : (F : N → Type 0) (x y : N) → F x → F y\n\
        axiom made : (unread c : ℕ) → Fam unread c\n\
        axiom sum : (a b : N) → Two (plus a b) zero → N\naxiom at_one : (F : N → Type 0) (x : N) → F x → N\n\
        bad : (x y : B) (t : Tag (and x y)) → Tag (left _ _ t) → B\nbad x y t p = p\n\
        bare : (d : Db) (k : B) → held d k → B\nbare d k t = keeps _ _ t\n\
        bounded : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 18)) yes\n\
        bounded x y w e t = let h : Tag w = rw e at (left _ _ t) in λ i. yes\n";
        built : (d : Db) (k : B) → held record { at = d.at; h = k } k → B\nbuilt d k t = keeps _ _ t\n\
        by : (p : Two) → By p → ℕ\nby p h = zero\n\
        by-rw : (x y z : B) → Path B x z → Tag (and x y) → Tag z\nby-rw x y z e t = rw e at (left _ _ t)\n\
        by-simp : (x y z : B) → Path B x z → Tag (and x y) → Tag z\nby-simp x y z e t = simp e at (left _ _ t)\n\
        case : (x y : B) → Tag (and x y) → B\ncase x y t = elim y [ yes ↦ left _ _ t | no ↦ no ]\n\
        cof : (y : B) → Tag (or yes y) → (φ : 𝔽) → B\ncof y h φ = one _ _ h\n\
        data Fact (b : B) : Type 0 where\n\
        data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\
        data Same (a : Wp) : Wp → Type 0 where\n  same : Same a a\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        data Tag (b : B) : Type 0 where\n  tag : Tag b\n\
        data Tag (b : B) : Type 0 where\ndata Of (b : B) : Type 0 where\n\
        data Tag (n : N) : Type 0 where\n  tag : Tag n\n\
        data Tag (n : N) : Type 0 where\ndata Shows (l : L N) : Type 0 where\n\
        data Two (a b : N) : Type 0 where\n\
        data Vec : N → Type 0 where\n  nil : Vec zero\n  cons : (n : N) → Vec n → Vec (suc n)\n\
        data Wp : Type 0 where\n  wrap : (B → B) → B → Wp\n\
        differ : (a b : ℕ) → (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (a, b) | i = 1 ↦ (b, b) ]\ndiffer a b = λ i. (_, b)\n";
        eta : (g : ℕ → Fn) → At (g zero) → ℕ\neta g h = on _ h\n";
        f(&check_file_with(&src, options))
        face : (y : B) → Tag (or yes y) → (i : 𝕀) → [ i = 0 ] → B\nface y h i = [ i = 0 ↦ one _ _ h ]\n\
        field : (p : Two) → By p → ℕ\nfield p h = by _ h\n\
        first : (c : L N) → Tag (len c) → N\nfirst nil t = zero\nfirst c t = let k = one _ t in search\n";
        fits : (f : B → B) (x y : B) → Tag (and (f x) y) → B\nfits g u v t = left _ _ t\n\
        fits : (k n m : N) → Two (suc k) (suc n) → Two (suc k) (suc m)\nfits k n m = carry (λ x. Two _ x) (suc n) (suc m)\n\
        fits : (x y : B) → Tag (and (x ⊕ y) y) → B\nfits x y t = left _ _ t\n\
        fits : (x y : B) → Tag (and x y) → Fact x → B\nfits x y t u = left _ _ t assumption\n\
        for (name, told) in [
        for (name, what) in [
        for (name, whole) in [
        for d in c.decls.iter().filter(|d| d.name.starts_with("in-")) {
        for fits in ["`d` fits `_`", "`f` fits `_`"] {
        for name in ["opened", "line", "face", "cof"] {
        for tenths in [3, 6, 9] {
        forced : (n : N) (l : L N) → G n (pick n l) → N\nforced (suc (suc k)) l g = zero\nforced n l g = at n _ g\n\
        form : (l : B) × Path B l l\nform = (unfold left in left yes yes tag, λ i. _)\n";
        form : (n : B) → (let q : B = (unfold and in and yes n) in Tag (or q yes)) → B\nform n h = one _ _ h\n";
        format!(
        format!(
        format!(
        format!("{spin}mod _ (v : VV (take ({dear}) _)) where\n  t : ℕ\n  t = zero\n"),
        format!("{spin}t : ℕ\nt = take ({dear}) _\n"),
        grows_less_than(16, [10, 40], want, |n| {
        half : (x y : B) → Tag (and x y) → B\nhalf x y t = more _ _ _ t\n\
        hidden : (c : L N) → Tag (len c) → N\nhidden (cons a (cons b c)) t = zero\nhidden c t = let c : N = zero in one _ t\n\
        hypotheses.join(" ")
        in-a-call : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 30)) yes\n\
        in-a-call x y w e t = let h : Tag w = rw e at (left _ _ t) in cc\n\
        in-place : (x y w : B) → Path B x w → Tag (and x y) → Path B (ev (ex 30)) yes\n\
        in-place x y w e t = let h : Tag w = rw e at (left _ _ t) in λ i. yes\n\
        infixl 6 ◌⊕◌\n◌⊕◌ : {A : Type 0} → A → A → B\na ⊕ b = yes\n\
        inside : (c : L N) → Tag (len (cons zero c)) → N\ninside nil t = zero\ninside c t = one _ t\n\
        it : (n : N) (v : Vec n) → All n v → N\nit n v t = n\n\
        keeps : (d : Db) (k : B) → held d k → B\nkeeps d k t = k\n\
        keeps : (d k : B) → held d k → B\nkeeps d k t = k\n\
        later : (k l n : N) → ((a : N) → Two (suc a) n) → Two (plus k l) zero → N\n\
        later k l n u v = let a : N = _ in plus (at_one (λ x. Two _ x) n (u a)) (sum a _ v)\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        left : (a b : B) → Tag (and a b) → B\nleft a b t = a\n\
        left : (a b : B) → Tag (and a b) → Fact a → B\nleft a b t u = a\n\
        left : (a b : B) → Tag (and a b) → Tag a\nleft a b t = tag\n\
        left_out : N\nleft_out = app (λ (x, y). suc x) (zero, yes)\n\
        let (whole, shown) = (with(&text, None, of_t), &text[..text.len().min(200)]);
        let d = c.decls.last().expect("declared");
        let e = refusal(c);
        let first = c.decls.last().expect("declared");
        let first = fits.notes[0].1.split(". ").next();
        let first = whole.errors.first();
        let fits = c.decls.iter().find(|d| d.name == "fits").expect("declared");
        let fits = said("fits");
        let most = whole.steps.largest_task;
        let of_t = |c: &Checked| c.decls.iter().find(|d| d.name == "t").expect("t").clone();
        let on = CheckOptions::on(stack);
        let options = CheckOptions {
        let pruned = &c.decls.last().expect("declared").notes;
        let said = t.errors[0].words();
        let said = |name: &str| {
        let says = |name: &str, what: &str| {
        let signature = "abbrev Sig : Type 1\nSig = (n : ℕ) (b : Box (g 12 n)) (y : b.T) (s : Tr) → ℕ\n\nt : Sig\nt = λ n b y s.";
        let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let t = c.decls.last().expect("declared");
        let t = c.decls.last().expect("declared");
        let t = c.decls.last().expect("declared");
        let told = (t.notes.iter()).any(|(_, words)| words.starts_with("`nil` fits `_`"));
        let told = (t.notes.iter()).any(|(_, words)| words.starts_with("`v` fits `_`"));
        let told = ["field", "unread", "alias", "eta"].map(|name| {
        let told = ["same", "differ"].map(|name| {
        let told = |name: &str| (c.decls.iter()).any(|d| d.name == name && !d.notes.is_empty());
        let told = |name: &str| -> Vec<&str> {
        let told = |name: &str| -> Vec<String> {
        let told = |name: &str| -> Vec<String> {
        let told = |name: &str| -> Vec<String> {
        let told = |what: &str| pruned.iter().any(|(_, words)| words.contains(what));
        let tuple = (0..depth).fold("_".to_string(), |t, _| format!("(mkp _ {t})"));
        let typed = said("typed");
        line : (y : B) → Tag (or yes y) → (i : 𝕀) → B\nline y h i = one _ _ h\n\
        lists : (a : L (L N)) → Tag (len a) → N\nlists a t = zero\n\
        matched : (c : L N) → Tag (len c) → N\nmatched (cons a (cons b c)) t = zero\nmatched c t = elim c [ cons a (cons b d) ↦ zero | _ ↦ one _ t ]\n\
        more : (a b c : B) → Tag (and a b) → B\nmore a b c t = a\n\
        name : (c : L N) → Tag (len c) → N\nname (cons a (cons b c)) t = zero\nname c t = one _ t\n\
        numeral(24)
        of-a-pair : (p : B × B) → Tag (or p.0 p.1) → B\nof-a-pair p t = p.0\n\
        on : (r : Fn) → At r → ℕ\non r h = zero\n\
        one : (a : L N) → Tag (len a) → N\none a t = zero\n\
        one : (a b : B) → Tag (or a b) → B\none a b t = a\n\
        opened : (y : B) → Tag (and yes y) → B\nunfolding and\nopened y h = left _ _ h\n\
        other : (a : At no) (k : B) → seen record { f = a.f } k → B\nother a k t = takes _ _ t\n\
        part : (n : N) → ((p : (N × N) × N) → Two p.0.0 zero) → N\npart n w = at (λ x y. Two _ zero) (suc n) w\n\
        path : (w : World) (k : B) → held w.db k → B\npath w k t = keeps _ _ t\n\
        pruned : (x : In) (k : B) → at-g x → B\npruned x k t = under _ (λ z. _) k (λ z. same) t\n";
        record At (b : B) : Type 0 where\n  f : B → B\n\
        record Db : Type 0 where\n  at : In\n  h : B\n\
        record Fn : Type 0 where\n  at : ℕ → ℕ\n  more : ℕ\n\
        record In : Type 0 where\n  f : B → B\n  g : B\n\
        record R : Type 0 where\n  f : B\n  g : B\n\
        record World : Type 0 where\n  db : Db\n\
        same : L N → Tag (len {A = N} nil) → N\nsame (cons a (cons b c)) t = zero\nsame c t = one _ t\n\
        second : {A : Type 0} → B → A → A\nsecond b x = x\n\
        sig : (x y : B) (t : Tag (and x y)) → Tag (left _ _ t) → B\nsig x y t p = x\n\
        t : (f : B → B) (d k : B) → held d k → at f k → ((A : Type 0) → A) → B\n\
        t : (f : ℕ → ℕ) → ((n : ℕ) → Is (pred (f n))) → ℕ\nt f h = go zero\n  where\n    go : ℕ → ℕ\n    go m = at _ (h (suc m))\n";
        t : (n : N) (v : Vec n) → All (suc n) (cons n v) → N\nt n v h = it n _ h.1\n";
        t : (x : N) → Tag (dear x) → N\nt x h = it _ h\n";
        t f d k h u any = let v = any _ in all (second (keeps _ k h) v).f v (uses _ _ u)\n";
        takes : (a : At yes) (k : B) → seen a k → B\ntakes a k t = k\n\
        through_a_later_solution(depth, body).replace("t : (s : Tr) → ℕ\nt s =", signature)
        twice : (k n m : N) → Two n m → Two k n → N\ntwice k n m e u = at_two (λ x y. Two _ x) n (suc m) u\n\
        two-ways : (a b : B) → Tag (and a b) → Tag (and b a) → B\ntwo-ways a b t u = a\n\
        typed : (x y : B) → B\ntyped x y = wants (x ⊕ y) _\n";
        typed : L N → Tag (len {A = L N} nil) → N\ntyped (cons a c) t = zero\ntyped c t = lists _ t\n\
        under : (c : Wp) (e : B → In) (k : B) → ((z : B) → Same c (wrap (e z).f (e z).g)) → at-g (e k) → B\nunder c e k p t = k\n\
        unnamed : (c : L N) → Tag (len c) → N\nunnamed (cons a (cons b c)) t = zero\nunnamed _ t = one _ t\n\
        unread : (x c : ℕ) → Fam x c\nunread x c = made _ c\n\
        uses : (f : B → B) (k : B) → at f k → B\nuses f k t = k\n\
        wants : (b : B) → Of b → B\nwants b u = b\n\
        whole : (p : B × B) → Tag (or p.0 p.1) → (i : 𝕀) → B\nwhole p h i = of-a-pair _ h\n\
        with(&format!("{spin}{text}"), None, move |c| {
        with(&text, Some(100_000), |c| {
        written : N\nwritten = let f : _ → N = λ (x, y). suc x in f (zero, yes)\n";
        wrong : (k n m : N) → Two k (suc n) → Two n (suc m)\nwrong k n m = carry (λ x. Two _ x) (suc n) (suc m)\n";
        wrong : (x y : B) → Tag (and x y) → Fact y → B\nwrong x y t u = left _ _ t assumption\n";
        wrong : (x y : B) → Tag (and x y) → Tag (and (and x y) yes) → B\nwrong x y t u = two-ways _ _ t u\n\
        wrong : (x y z : B) → Path B y z → Tag (and x y) → Tag z\nwrong x y z e t = rw e at (left _ _ t)\n";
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
        };
        };
        };
        };
        };
        };
        };
    (0..n).fold("zero".to_string(), |n, _| format!("(suc {n})"))
    )
    );
    // (the run's bound holds after the call, so it does not finish this one)
    // (what the guess lets the run come to is dear, in place or in a call: the refusal stays, and names no limit)
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(t.errors[0].at_a_limit(), "{}", t.errors[0].words());
    assert_eq!(t.status, Status::Rejected);
    f: impl FnOnce(&Checked) -> R + Send + 'static,
    first.split(": write it").next().unwrap_or("")
    for (body, want) in [
    for (text, doing, whose) in [
    for (text, want) in [
    for text in [
    format!(
    grows_less_than(16, [8, 32], Status::Unsolved, |depth| {
    grows_less_than(8, [10, 40], Status::Admitted, |depth| {
    let blank = |b: char| format!("take (F (g 14 {b})) _");
    let dear = "data N : Type 0 where\n  z : N\n  s : N → N\n\
    let dear = "F (last (pow 30))";
    let deep = 200_000;
    let first = words.split(". ").next().unwrap_or("");
    let g2 = "abbrev g2 : ℕ → ℕ → ℕ\ng2 zero b = b\ng2 (suc a) b = g2 a (suc (g2 a b))\n\n";
    let hypotheses: Vec<String> = (1..=depth).map(|i| format!("h{i}")).collect();
    let number = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let only = dear.replace("ex 30", "ex 1");
    let prelude = "\
    let spin = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev pow : ℕ → ℕ\npow zero = 1\npow (suc n) = dbl (pow n)\n\n\
    let spin = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev pow : ℕ → ℕ\npow zero = 1\npow (suc n) = dbl (pow n)\n\n\
    let src = format!("{PRELUDE}{src}");
    let t = c.decls.iter().find(|d| d.name == "t").expect("t");
    let text = "abbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\
    let text = "data B : Type 0 where\n  yes no : B\n\
    let text = "data B : Type 0 where\n  yes no : B\n\
    let text = "data B : Type 0 where\n  yes no : B\n\
    let text = "data B : Type 0 where\n  yes no : B\n\
    let text = "data B : Type 0 where\n  yes no : B\n\
    let text = "data B : Type 0 where\n  yes no : B\n\
    let text = "data B : Type 0 where\n  yes no : B\n\
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\n\
    let text = "data N : Type 0 where\n  zero : N\n  suc : N → N\ndata B : Type 0 where\n  yes no : B\n\
    let text = "record Two : Type 0 where\n  one : ℕ\n  two : ℕ\n\
    let text = "same : (a b : ℕ) → (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (a, b) | i = 1 ↦ (a, b) ]\nsame a b = λ i. (_, b)\n\
    let text = format!(
    let text = r#"abbrev add : ℕ → ℕ → ℕ
    let text = r#"data Vec : ℕ → Type 0 where
    let universe = |depth, body: &str| {
    let waits = "t : ℕ\nt = wait (rf _) (is 14)\n";
    src: &str,
    steps: Option<u64>,
    t.errors[0].clone()
    with(&format!("{text}{dear}"), Some(300_000), |c| {
    with(&format!("{text}{only}"), None, |c| {
    with(&text, Some(400_000), |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    with(text, None, |c| {
    }
    }
    }
    }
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
  cons : (n : ℕ) → Vec n → Vec (suc n)
  end : L
  is : (b : ℕ) → Is b
  is : (b : ℕ) → Is b
  is : (n : ℕ) → Is n
  is1 : (b : W A1) → Is1 b
  leaf : ℕ → Tr
  mk : (n : ℕ) → VV n
  mkP : (s : Tr) → P s
  mkp : A → B → Pair A B
  more : ℕ → L → L
  nil : Vec zero
  node : Tr → Tr → Tr
  pin : (f : Tr → Tr → Tr) → Pin f
  rf : (n : ℕ) → Eqv n n
  suc : ℕ → ℕ
  T : Sel n
  w1 : W A
  w2 : W A
  zero : ℕ
"#;
"#;
";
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
#[test]
#[test]
) -> R {
-- (by cases, so that under a variable in the place of `n` the field's type is stuck, and the formers do not say the universe of `b.T`)
-- takes 2 ^ n steps
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a blank costs where its type or its value is large as a tree, and what is told of a blank that is left open.
/// (`join` is abstract: the kernel would make one value of equal constructors.)
/// `opened` unfolds `and`, under which its blanks stand. The other blanks stand under a dimension, a face and a cofibration; `whole`'s is at a record.
/// `sig`: blanks of a signature. `bad`: with them guessed the body is refused, so nothing is told. `form`: the guess is the constant of an `unfold … in`, which has no text.
/// `t s = via s depth (λ h₁ … h_depth. body) (pin node)`: the state of each hypothesis stands on `{f}`, which is solved after `body` is read.
/// A blank in a `where`-bound function is refused, with what was tried for it and what would fit.
/// A blank is told also where no comparison waits for it: a record of which one field is decided, and an argument that a family does not read. `alias`: by the name that a pattern gives to an
/// A blank of a record type is told whole, once: as the term whose fields were guessed, if that has the blank's type, or as the record of them.
/// A blank under a dimension is told the term that all the faces show, and nothing where they differ.
/// A blank under a λ that is applied to terms which are no variables, also beside a variable that stands twice and that a hypothesis names: the other side is told. In `later` only a guess frees the other side of the variable that stands twice. In `wrong` the two ends want two terms; in `part` the other side has its type only at `suc n`.
/// A clause that covers several cases is read once for each, and what is told of a blank serves them all: the clause's own name for the case's value, where it has the blank's type. `same`: one
/// A declaration that ends tells in `steps.spent` of the work that no text asks for, with the blank that the text leaves out.
/// A limit that falls in the kernel's check of what is left to it names the item and the limit, and shows the two types.
/// A run that keeps a pair to guess by may stand, so it computes nothing for it: to compare `W A1` with `W A2` would pass the step limit.
/// A tactic is refused since its goal names a blank that is open. The trial run guesses before that, and the notes tell the blanks, not the tactic's term. In `wrong` the tactic fails under the guess.
/// A tactic's call that is refused for a blank in what it rewrites is told what fits, and stays refused. `wrong`: with the guess the call finds nothing to rewrite, so nothing is told.
/// A trial run guesses what is open, for a note alone. `fits`: each blank is told its term, by the names of the text, and stays unsolved. `wrong`: the
/// A tuple pattern has made the blank a product, and its second component stays open: the whole blank is told, where it stands.
/// As it is folded, what the blank has to equal names `p`, which the blank cannot, and `dbl` drops it only at its end. Its normal form is a tree of 2ⁿ leaves and a graph of n nodes.
/// Blanks in a nest of pairs whose types double through a later solution.
/// guess is refuted later, so nothing is told. `half`: a blank is left that no call shows, so nothing is told either. `case`: the text may not write `y` inside the case.
/// implicit argument. `eta`: a record whose decided field is a function is told whole.
/// Nothing else decides the blank, so the cases of `dear` are run, and the first would take 2 ^ 30 steps, far past their share. The blank is told as unsolved.
/// Of a note on what would fit a blank, the words that name the term and the blank.
/// refused for the limit, or for what the limit refused, and for nothing else.
/// term in each case. `forced`: one case needs no guess. `unnamed`, `hidden` and `matched`: the text has no name that it may write for the value. `first`: the call is refused, and the blank is told all the same.
/// Texts in which the steps go to a universe, a comparison that is run again, a type with one element, a long numeral or a deep nest. Each ends as it should; under a limit that it passes it is
/// The first try at `(second …).f` is dropped, since `v`'s type is not known yet. A pair that it kept names a blank of its own, which nothing may solve.
/// the last of them writes that tree out.
/// The look at a blank's type computes what the text asks for. The limit stops it, also in a field and in a block's header.
/// The other side is no call as it stands: `All (cons n v)` has computed, and its second part is the eliminator, stuck on `v`.
/// The state of each hypothesis holds the one before it twice, through a blank that is solved late: few nodes, and a tree of 2ⁿ. Neither to tell of a blank beneath them nor to solve one by
/// Two calls are the better guide, so they are taken first: `A w zero _` computes to what `w` would fit, and `G zero _` is met by `G zero nil`.
/// What is told of a blank leaves out an implicit argument that a written variable tells: in the note, in the blank's type and on a `tried:` line.
/// What would fit in `form` names the constant of an `unfold … in`, which no text can write.
A w n (cons k u) = suc (suc zero)
A w n nil = R zero w
A1 = Down (mul a3 a4)
A2 = Down (mul a4 a3)
a3 = mul c10 (mul c10 c10)
a4 = mul c10 a3
abbrev A : (w : Vec zero) → (n : ℕ) → Vec n → ℕ
abbrev A1 : Type 0
abbrev A2 : Type 0
abbrev a3 : ℕ
abbrev a4 : ℕ
abbrev c10 : ℕ
abbrev Down : ℕ → Type 0
abbrev F : ℕ → Type 0
abbrev F2 : ℕ → Tr → Type 0
abbrev G : (n : ℕ) → Vec n → ℕ
abbrev g : ℕ → ℕ → ℕ
abbrev h : W A2 → W A1 → ℕ
abbrev h2 : W A2 → ℕ
abbrev length : L → ℕ
abbrev mul : ℕ → ℕ → ℕ
abbrev R : (n : ℕ) → Vec n → ℕ
abbrev Sel : ℕ → Type 1
abbrev Tel : ℕ → (Tr → Tr → Tr) → Tr → Type 0
abbrev TT : ℕ → ℕ → (Tr → Tr → Tr) → Tr → Type 0
add (suc n) m = suc (add n m)
add zero m = m
both : ℕ → ℕ → ℕ
both a b = a
c10 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
const PRELUDE: &str = "\
data Eqv : ℕ → ℕ → Type 0 where
data Is : ℕ → Type 0 where
data Is : ℕ → Type 0 where
data Is : ℕ → Type 0 where
data Is1 : W A1 → Type 0 where
data L : Type 0 where
data P : Tr → Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pin : (Tr → Tr → Tr) → Type 0 where
data Tr : Type 0 where
data VV : ℕ → Type 0 where
data W (A : Type 0) : Type 0 where
data ℕ : Type 0 where
Down (suc n) = Down n
Down zero = ℕ
F (suc n) = One
F zero = One
F2 (suc n) y = One2 y
F2 zero y = One2 y
fn a_blank_beneath_a_chain_that_runs_through_a_later_solution_costs_the_chain() {
fn a_blank_in_a_where_function_is_told_what_was_tried_and_what_fits() {
fn a_blank_that_equals_a_large_tree_costs_its_graph() {
fn a_declaration_that_ends_tells_of_the_elaborators_own_work() {
fn a_guess_goes_by_the_calls_first() {
fn a_limit_refuses_dear_work_for_a_blank_as_a_limit() {
fn a_note_on_a_blank_serves_every_case_that_its_clause_covers() {
fn a_note_says_what_the_other_side_is_stuck_on() {
fn a_note_says_what_would_fit_a_blank() {
fn a_note_says_what_would_fit_a_blank_at_a_record() {
fn a_note_says_what_would_fit_a_blank_that_a_call_needs() {
fn a_note_says_what_would_fit_a_blank_that_a_pattern_took_apart() {
fn a_note_says_what_would_fit_a_blank_that_is_applied_to_a_term() {
fn a_note_says_what_would_fit_a_blank_that_nothing_waits_for() {
fn a_note_says_what_would_fit_a_blank_that_waits_on_faces() {
fn a_note_says_what_would_fit_under_unfolding_a_dimension_or_a_face() {
fn a_note_says_what_would_fit_where_a_tactic_waits_for_the_blank() {
fn a_pair_that_a_dropped_try_kept_is_not_guessed_by() {
fn a_stop_in_a_case_that_is_run_for_a_blank_leaves_it_unsolved() {
fn a_stop_in_the_kernels_check_is_told_with_the_two_types() {
fn blanks_in_a_nest_whose_types_double_cost_the_nest() {
fn numeral(n: usize) -> String {
fn refusal(c: &Checked) -> ElabError {
fn the_look_at_a_blanks_type_is_stopped_by_the_limit() {
fn through_a_later_solution(depth: usize, body: &str) -> String {
fn to_keep_a_pair_for_a_guess_costs_nothing() {
fn what_fits(words: &str) -> &str {
fn what_is_told_of_a_blank_is_printed_as_one_writes_it() {
fn with<R: Send + 'static>(
g (suc a) b = g a (suc (g a b))
G n (cons k x) = suc zero
G n nil = zero
g zero b = b
h w0 w1 = h2 w0
h w0 w2 = zero
h2 w1 = zero
h2 w2 = suc zero
idf : {B : Type 0} → B → B
idf b = b
keep : {A B : Type 0} → A → B → B
keep a b = b
length (more x l) = suc (length l)
length end = zero
mul (suc n) m = add m (mul n m)
mul zero m = zero
R n (cons k v) = suc zero
R n nil = zero
record Box (n : ℕ) : Type 1 where
record One : Type 0 where
record One2 (y : Tr) : Type 0 where
Sel (suc n) = Type 0
Sel zero = Type 0
t : (w : Vec zero) → Is (R zero w) → Is (G zero nil) → ℕ
t : (w0 : W A2) (xs : L) → Is (h2 w0) → Is1 w1 → Is (length xs) → ℕ
t w a b = takes w _ a b
t w0 xs a b c = takes w0 _ _ a b c
take : (A : Type 0) → A → ℕ
take A a = zero
takes : (w : Vec zero) (v : Vec zero) → Is (A w zero v) → Is (G zero v) → ℕ
takes : (w0 : W A2) (w : W A1) (l : L) → Is (h w0 w) → Is1 w → Is (length l) → ℕ
takes w v a b = zero
takes w0 w l a b c = zero
Tel (suc n) f s = P s → Tel n f (f s s)
Tel zero f s = ℕ
TT m (suc n) f s = Pair (P s) (TT m n f (f s s))
TT m zero f s = F2 (g m zero) s
use crate::elab::error::ElabError;
use crate::session::{CheckOptions, Checked, Status, check_file_with};
use super::growth::grows_less_than;
via : {f : Tr → Tr → Tr} → (s : Tr) → (n : ℕ) → Tel n f s → Pin f → ℕ
via s n h p = zero
wait : {a b : ℕ} → Eqv (g a zero) (suc b) → Is a → ℕ
wait e i = zero
wp : {f : Tr → Tr → Tr} → (s : Tr) → (m : ℕ) → (n : ℕ) → TT m n f s → Pin f → ℕ
wp s m n x q = zero
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
