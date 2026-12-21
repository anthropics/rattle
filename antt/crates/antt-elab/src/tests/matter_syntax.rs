








                "ROW {k} SAYS {:?}\nROW {k} WANTED {:?}",
                e.words(),
                SAYS[k]
            ));
            assert!(written <= 4096, "{import}.{piece}: {written}");
            continue;
            continue;
            let written = matter[import][piece].as_str().map_or(0, str::len);
            wrong.push(format!(
            wrong.push(format!("ROW {k} FOUND {found}\nROW {k} SAYS {}", e.words()));
            wrong.push(format!("ROW {k} HAS NO MATTER: {}", e.words()));
            wrong.push(format!("ROW {k} IS NOT STOPPED"));
        "  t : Type 1\nu : Type 1\n",
        "0 : Type 1\n",
        "A.b : Type 1\n",
        "abbrev axiom t : Type 1\n",
        "abbrev data D : Type 0 where\n",
        "axiom data D : Type 0 where\n",
        "data ?x : Type 0 where\n",
        "data \"a\" : Type 0 where\n",
        "data A.b : Type 0 where\n",
        "data D (x : A).f : Type 0 where\n",
        "data D 0 : Type 0 where\n",
        "data D : Type 0 where\n  c {ℓ} : D\n",
        "data deriving : Type 0 where\n",
        "data do : Type 0 where\n",
        "data in : Type 0 where\n",
        "f : Type 1\nf as bs = as\n",
        "from a.b use syntax quote {◌} as calc (◌)\n\nt : Type 1\nt = calc x\n",
        "from M use syntax foo\n",
        "from M use syntax quote {◌} as calc (◌)\nfrom N use syntax sum [◌] as calc {◌}\n",
        "from M use syntax quote {◌}\n\nt : Type 1\nt = quote {! x !}\n",
        "from M use syntax quote {◌}\n\nt : Type 1\nt = quote {- x -}\n",
        "from M use syntax quote {◌}\n\nt : Type 1\nt = quote\n",
        "from M use syntax quote {◌}\nfrom N use syntax quote [◌]\n",
        "from M use syntax ⟦◌⟧\nfrom N use syntax ⟦◌⟧\n",
        "from package.a use syntax quote {◌}\nfrom package.b use syntax quote (◌)\n",
        "infixl 99999999999 ◌+◌\n",
        "infixl x ◌+◌\n",
        "instance pub data D : Type 0 where\n",
        "let : Type 1\nlet = Type 0\n",
        "mod _ (A : Type 0)\n  t : Type 1\n",
        "mutual\n\nt : Type 1\nt = Type 0\n",
        "open (?).f use x\n",
        "open x use (y)\n",
        "open x use a . {c, d}\n",
        "open x use y, f.{}\n",
        "open x\n\nt : Type 1\n",
        "pub 0\n",
        "pub abbrev t : Type 1\nt = Type 0\n",
        "pub mutual\n  t : Type 1\n  t = Type 0\n",
        "pub pub t : Type 1\nt = Type 0\n",
        "pub unfolding f\n",
        "record R : Type 0 where\n  f {ℓ} : R\n",
        "t : (A : Type 0) -> (x : A) A\nt = Type 0\n",
        "t : (i : 𝕀) → Type 0 [ 0 ↦ a ]\nt = a\n",
        "t : (x : Type 0) (y : Type 0) × Type 0\nt = Type 0\n",
        "t : [ x, ] → A\n",
        "t : Type 1 = Type 0\n",
        "t : Type 1\nt = (\n",
        "t : Type 1\nt = (a).--b\n",
        "t : Type 1\nt = (a).99999999999\n",
        "t : Type 1\nt = (a\nb)\n",
        "t : Type 1\nt = (a\nλ_ b)\n",
        "t : Type 1\nt = (elim x [zero ↦ a\nb)\n",
        "t : Type 1\nt = (elim x [zero ↦ λ_. a\nb)\n",
        "t : Type 1\nt = (Type 0 in Type 0)\n",
        "t : Type 1\nt = (Type 0 }\n",
        "t : Type 1\nt = (x : A)\n",
        "t : Type 1\nt = («λ_» a\nb)\n",
        "t : Type 1\nt = (λ_. a\nb)\n",
        "t : Type 1\nt = ...\n",
        "t : Type 1\nt = 0x\n",
        "t : Type 1\nt = 1.5\n",
        "t : Type 1\nt = 1@0\n",
        "t : Type 1\nt = [ a\nb ]\n",
        "t : Type 1\nt = \"a\\qb\"\n",
        "t : Type 1\nt = \"abc\n",
        "t : Type 1\nt = a .(b)\n",
        "t : Type 1\nt = a .f\n",
        "t : Type 1\nt = a @ b\n",
        "t : Type 1\nt = a.(b)\n",
        "t : Type 1\nt = a.--b\n",
        "t : Type 1\nt = a.99999999999\n",
        "t : Type 1\nt = a.{b}\n",
        "t : Type 1\nt = a«in»\n",
        "t : Type 1\nt = a◌◌b\n",
        "t : Type 1\nt = coe {x = a} 1 (i. A) b\n",
        "t : Type 1\nt = com 0 1 (i. A) [ i = 0 ↦ j. a ] a\n",
        "t : Type 1\nt = com\n\nu : Type 1\n",
        "t : Type 1\nt = D (x.@unfold-1 n)\n",
        "t : Type 1\nt = do ; y\n",
        "t : Type 1\nt = do x;; y\n",
        "t : Type 1\nt = do\n  (x y : A) ← e\n  x\n",
        "t : Type 1\nt = do\n  let x = y\n  in x\n",
        "t : Type 1\nt = do\n  let x = y\n",
        "t : Type 1\nt = do\n  suc x ← e\n  x\n",
        "t : Type 1\nt = do\n  x )\n",
        "t : Type 1\nt = do\n  x where y = z\n",
        "t : Type 1\nt = do\n  x ← y\n",
        "t : Type 1\nt = do\n  x;\n  y\n",
        "t : Type 1\nt = do\n  x\n    ) y\n",
        "t : Type 1\nt = do\n",
        "t : Type 1\nt = elim x [ a ↦ b , c ↦ d ]\n",
        "t : Type 1\nt = elim x []\n",
        "t : Type 1\nt = elim x [zero ↦ a ]\n",
        "t : Type 1\nt = elim x as P zero\n",
        "t : Type 1\nt = f ()\n",
        "t : Type 1\nt = f axiom\n",
        "t : Type 1\nt = f do\n      x\n   → y\n",
        "t : Type 1\nt = f {x : A}\n",
        "t : Type 1\nt = f.@abbrev›\n",
        "t : Type 1\nt = f.@unfolding\n",
        "t : Type 1\nt = hcom 0 1 (λ x. x) let y = z in y [ ]\n",
        "t : Type 1\nt = hcom 0 1 [ i = 0 ↦ j. a ] a\n",
        "t : Type 1\nt = hcom 0 1 a []\n",
        "t : Type 1\nt = hcom 0 1 coe 0 1 (i. A) λ x. x [ ]\n",
        "t : Type 1\nt = let (x) = y in x\n",
        "t : Type 1\nt = let x = Type 0 Type 0\n\nu : Type 1\nu = Type 0\n",
        "t : Type 1\nt = M.@{a,b}\n",
        "t : Type 1\nt = M.f.@where.g n\n",
        "t : Type 1\nt = open ? use x in x\n",
        "t : Type 1\nt = record { f = do a; b ← c; g = d }\n",
        "t : Type 1\nt = record { f = do let x = y; g = z }\n",
        "t : Type 1\nt = Type 0 )\n",
        "t : Type 1\nt = Type 0 in x\n",
        "t : Type 1\nt = Type 0\n  ) x\n",
        "t : Type 1\nt = Type 0\n  where\n",
        "t : Type 1\nt = Type 0\n  x )\n",
        "t : Type 1\nt = Type 0\n\nuse a.b\n",
        "t : Type 1\nt = Type 0\n{- never closed\n",
        "t : Type 1\nt = x@0\n",
        "t : Type 1\nt = x\n  where\n      x : Type 1\n    y : Type 1\n",
        "t : Type 1\nt = x\n  where\n    data D : Type 0 where\n",
        "t : Type 1\nt = x\n  where\n    pub x : Type 1\n    x = Type 0\n",
        "t : Type 1\nt = x»\n",
        "t : Type 1\nt = {! a\nb !}\n",
        "t : Type 1\nt = {! f {x !} !}\n",
        "t : Type 1\nt = {!--x !}\n",
        "t : Type 1\nt = «?x»\n",
        "t : Type 1\nt = «a b»\n",
        "t : Type 1\nt = «a.b»\n",
        "t : Type 1\nt = «a\tb»\n",
        "t : Type 1\nt = «deriving»\n",
        "t : Type 1\nt = «in»a\n",
        "t : Type 1\nt = λ (x : A).x\n",
        "t : Type 1\nt = λ in. in\n",
        "t : Type 1\nt = λ record { x : a }. x\n",
        "t : Type 1\nt = λ x.y\n",
        "t : Type 1\nt = λ_. x )\n",
        "t : Type 1\nt =\n",
        "t : Type 1\nt =\tx\n",
        "t : Type 1\nunfolding f (g)\nt = Type 0\n",
        "t : Type 99999999999\nt = Type 0\n",
        "t := Type 0\n",
        "t x y\n",
        "unfold : Type 1\n",
        "unfoldable axiom t : Type 1\n",
        "unfoldable pub 0\n",
        "use a.b as package.c\n",
        "use a.{b.{syntax ⟦◌⟧}, c.{syntax ⟦◌⟧}}\n",
        "use package.package.M\n",
        assert_eq!(found.kind(), e.kind, "{text}");
        e.message.matter().map(|found| found.kind()),
        for piece in ["word", "export"] {
        if found != wanted {
        if SAYS.get(k).copied() != Some(&*e.words()) {
        let c = check(text.to_string());
        let found = short(e, text);
        let Some(e) = c.stopped.as_ref() else {
        let Some(found) = e.message.matter() else {
        let wanted: Value = serde_json::from_str(matter).expect(matter);
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":";","form":"semicolon-ended-a-do-block"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"word","word":"="},"found":{"form":"name","text":"←"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":"λ_","form":"part-is-no-name","name":"λ_"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":"λ_","form":"part-is-no-name","name":"λ_"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"at":"λ_","form":"part-is-no-name","name":"λ_"}}],"code":"cannot-continue","found":{"form":"dot"},"in_a_do_block":false}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"if-meant-as-a-name","word":"as"}}],"before":{"form":"word","word":"as"},"begins":"f","code":"neither-signature-nor-definition"}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"if-meant-as-a-name","word":"axiom"}}],"code":"cannot-continue","found":{"form":"word","word":"axiom"},"in_a_do_block":false}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"read-as-one-name","name":"[zero"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"bracket-beginning","group":{"form":"the-cases"}},"found":{"form":"name","text":"[zero"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"read-as-one-name-in-short","name":"[zero"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"read-as-one-name-in-short","name":"[zero"}}],"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"as-pattern"}}}],"character":"@","code":"unexpected-character"}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"as-pattern"}}}],"character":"@","code":"unexpected-character"}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"ascription"}}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"arrow-after-the-binders"},"found":{"form":"end-of-file"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"bare-number"}}}],"code":"signature-of-no-plain-name","found":{"form":"numeral","text":"0"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"slip-of-form","slip":{"form":"let-with-no-in"}}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"word","word":"in"},"found":{"form":"new-declaration"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"stray-sign","sign":"="}}],"code":"cannot-continue","found":{"form":"word","word":"="},"in_a_do_block":false}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":"()"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-expression"},"found":{"form":"right-parenthesis"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":"->"}}],"as_a_name":null,"code":"expected-and-found","expected":{"form":"arrow-after-the-binders"},"found":{"form":"name","text":"->"}}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":"..."}}],"code":"dot-by-itself-has-no-use"}"#,
        r#"{"added":[{"form":"noted-by-the-parser","note":{"form":"written-so-elsewhere","written":":="}}],"before":{"form":"end-of-file"},"begins":"t","code":"neither-signature-nor-definition"}"#,
        r#"{"after":false,"code":"semicolon-with-no-statement"}"#,
        r#"{"after":true,"code":"semicolon-with-no-statement"}"#,
        r#"{"as_a_name":"do","code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"word","word":"do"}}"#,
        r#"{"as_a_name":"in","code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"word","word":"in"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"a-binder-or","stop":":"},"found":{"form":"numeral","text":"0"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"a-binder-or","stop":":"},"found":{"form":"projection","text":".f"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"a-precedence-level"},"found":{"form":"name","text":"x"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-atomic-expression"},"found":{"form":"end-of-file"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-expression"},"found":{"form":"end-of-file"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"an-expression"},"found":{"form":"word","word":"open"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"bracket-beginning","group":{"form":"the-tubes"}},"found":{"form":"word","word":"let"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"hole","text":"?x"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"qualified-name","text":"A.b"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"quoted-text","text":"\"a\""}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"name-of-a-data-type"},"found":{"form":"word","word":"deriving"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"the-list-of-an-open"},"found":{"form":"left-parenthesis"}}"#,
        r#"{"as_a_name":null,"code":"expected-and-found","expected":{"form":"the-list-of-an-open"},"found":{"form":"new-declaration"}}"#,
        r#"{"before":"!","code":"dashes-right-after-a-character","not_drawn":null}"#,
        r#"{"before":{"form":"an-unfolding-line"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"unfolding"},"last":"pub"}"#,
        r#"{"before":{"form":"axiom-before-no-signature"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"data"},"last":"axiom"}"#,
        r#"{"before":{"form":"end-of-file"},"begins":"t","code":"neither-signature-nor-definition"}"#,
        r#"{"before":{"form":"mark-of-a-body-before-no-definition"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"data"},"last":"abbrev"}"#,
        r#"{"before":{"form":"no-declaration"},"code":"marks-before-what-takes-none","found":{"form":"numeral","text":"0"},"last":"pub"}"#,
        r#"{"before":{"form":"no-declaration"},"code":"marks-before-what-takes-none","found":{"form":"numeral","text":"0"},"last":"pub"}"#,
        r#"{"before":{"form":"pub-before-a-block"},"code":"marks-before-what-takes-none","found":{"form":"word","word":"mutual"},"last":"pub"}"#,
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"[","opener":{"form":"word","word":"["}}"#,
        r#"{"block_column":1,"code":"line-with-a-bracket-open","column":1,"opened_at":"{!","opener":{"form":"hole-open"}}"#,
        r#"{"character":" ","code":"not-in-an-escaped-name"}"#,
        r#"{"character":".","code":"not-in-an-escaped-name"}"#,
        r#"{"closer":{"form":"right-brace"},"code":"group-closed-by-another-closer","found":{"form":"hole-close"}}"#,
        r#"{"closer":{"form":"right-parenthesis"},"code":"group-closed-by-another-closer","found":{"form":"right-brace"}}"#,
        r#"{"closer":{"form":"right-parenthesis"},"code":"group-not-closed","found":{"form":"word","word":"in"},"opened_at":"(","opener":{"form":"left-parenthesis"}}"#,
        r#"{"code":"arrow-after-a-do-block"}"#,
        r#"{"code":"atomic-expression-wanted-here"}"#,
        r#"{"code":"bind-of-a-do-block-binds-several"}"#,
        r#"{"code":"bind-of-a-do-block-matches"}"#,
        r#"{"code":"block-comment-not-closed"}"#,
        r#"{"code":"brace-of-a-syntax-is-another-token","comment":false,"syntax":{"close":"}","export":"quote {◌}","module":"M","open":"{","word":"quote"}}"#,
        r#"{"code":"brace-of-a-syntax-is-another-token","comment":true,"syntax":{"close":"}","export":"quote {◌}","module":"M","open":"{","word":"quote"}}"#,
        r#"{"code":"cannot-continue","found":{"form":"right-parenthesis"},"in_a_do_block":false}"#,
        r#"{"code":"cannot-continue","found":{"form":"right-parenthesis"},"in_a_do_block":true}"#,
        r#"{"code":"cannot-continue","found":{"form":"word","word":"in"},"in_a_do_block":false}"#,
        r#"{"code":"cannot-continue","found":{"form":"word","word":"where"},"in_a_do_block":true}"#,
        r#"{"code":"comma-after-a-cofibration"}"#,
        r#"{"code":"constructor-declares-level-parameters"}"#,
        r#"{"code":"dashes-want-a-space"}"#,
        r#"{"code":"dashes-want-a-space"}"#,
        r#"{"code":"do-block-with-no-statement"}"#,
        r#"{"code":"dot-after-a-name-has-no-use"}"#,
        r#"{"code":"dot-by-itself-has-no-use"}"#,
        r#"{"code":"empty-brackets-are-a-name","group":{"form":"the-cases"}}"#,
        r#"{"code":"empty-brackets-are-a-name","group":{"form":"the-tubes"}}"#,
        r#"{"code":"equals-wanted-in-a-cofibration"}"#,
        r#"{"code":"escape-closer-with-no-opener"}"#,
        r#"{"code":"escape-set-tight-after-a-part"}"#,
        r#"{"code":"field-declares-level-parameters"}"#,
        r#"{"code":"forbidden-character","why":{"not_yet_data":"what-antt-text-says"}}"#,
        r#"{"code":"forbidden-character","why":{"not_yet_data":"what-antt-text-says"}}"#,
        r#"{"code":"group-never-closed","opened_at":"(","opener":{"form":"left-parenthesis"},"reached":{"form":"end-of-file"}}"#,
        r#"{"code":"group-outside-the-header"}"#,
        r#"{"code":"header-line-below-a-declaration","line":"use"}"#,
        r#"{"code":"hole-in-the-value-of-an-open"}"#,
        r#"{"code":"hole-of-no-operator","word":"a◌◌b"}"#,
        r#"{"code":"implicit-binder-inside-an-expression"}"#,
        r#"{"code":"instance-before-no-signature"}"#,
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"an-in-on-the-next-line"}}"#,
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"something-else"}}"#,
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"something-else"}}"#,
        r#"{"code":"last-statement-of-a-do-block-binds","then":{"form":"the-semicolon-of-a-record"}}"#,
        r#"{"code":"line-between-two-blocks","column":5,"enclosing_column":1,"items_column":7}"#,
        r#"{"code":"line-left-of-the-first-declaration","column":1,"first_column":3}"#,
        r#"{"code":"line-read-as-a-continuation","found":{"form":"right-parenthesis"},"in_a_do_block":false}"#,
        r#"{"code":"line-read-as-a-continuation","found":{"form":"right-parenthesis"},"in_a_do_block":false}"#,
        r#"{"code":"line-read-as-a-continuation","found":{"form":"right-parenthesis"},"in_a_do_block":true}"#,
        r#"{"code":"line-under-a-module-header-with-no-where","header_at":"mod"}"#,
        r#"{"code":"list-of-an-open-is-empty"}"#,
        r#"{"code":"mark-of-a-body-on-an-axiom","mark":"abbrev"}"#,
        r#"{"code":"mark-of-a-body-on-an-axiom","mark":"unfoldable"}"#,
        r#"{"code":"mark-written-twice","mark":"pub"}"#,
        r#"{"code":"marks-out-of-order"}"#,
        r#"{"code":"mutual-block-with-no-declaration"}"#,
        r#"{"code":"name-that-antt-made","of":{"form":"a-body"}}"#,
        r#"{"code":"name-that-antt-made","of":{"form":"a-function-of-a-where-block"}}"#,
        r#"{"code":"name-that-antt-made","of":{"form":"an-abbrev-of-a-block"}}"#,
        r#"{"code":"name-that-antt-made","of":{"form":"an-unfold-in"}}"#,
        r#"{"code":"name-that-antt-made","of":{"form":"something-else"}}"#,
        r#"{"code":"name-with-the-mark-zero"}"#,
        r#"{"code":"needs-parentheses-here","found":{"form":"word","word":"λ"}}"#,
        r#"{"code":"not-in-a-where-block","word":"data"}"#,
        r#"{"code":"not-in-a-where-block","word":"pub"}"#,
        r#"{"code":"numeral-ill-formed","why":{"not_yet_data":"what-antt-text-says"}}"#,
        r#"{"code":"numeral-too-large-for","numeral":{"form":"numeral","text":"99999999999"},"read_as":{"form":"a-precedence-level"}}"#,
        r#"{"code":"numeral-too-large-for","numeral":{"form":"numeral","text":"99999999999"},"read_as":{"form":"a-projection"}}"#,
        r#"{"code":"numeral-too-large-for","numeral":{"form":"numeral","text":"99999999999"},"read_as":{"form":"a-projection"}}"#,
        r#"{"code":"numeral-too-large-for","numeral":{"form":"numeral","text":"99999999999"},"read_as":{"form":"a-universe-level"}}"#,
        r#"{"code":"numeral-with-a-fraction"}"#,
        r#"{"code":"opener-of-two-syntaxes","earlier":{"close":")","export":"quote {◌}","module":"M","open":"(","word":"calc"},"earlier_at":"calc (◌)","second":{"close":"}","export":"sum [◌]","module":"N","open":"{","word":"calc"}}"#,
        r#"{"code":"opener-of-two-syntaxes","earlier":{"close":"}","export":"quote {◌}","module":"a","open":"{","word":"quote"},"earlier_at":"quote {◌}","second":{"close":")","export":"quote (◌)","module":"b","open":"(","word":"quote"}}"#,
        r#"{"code":"opener-of-two-syntaxes","earlier":{"close":"}","export":"quote {◌}","module":"M","open":"{","word":"quote"},"earlier_at":"quote {◌}","second":{"close":"]","export":"quote [◌]","module":"N","open":"[","word":"quote"}}"#,
        r#"{"code":"opener-of-two-syntaxes","earlier":{"close":"⟧","export":"⟦◌⟧","module":"a.b","open":"⟦","word":null},"earlier_at":"⟦◌⟧","second":{"close":"⟧","export":"⟦◌⟧","module":"a.c","open":"⟦","word":null}}"#,
        r#"{"code":"opener-of-two-syntaxes","earlier":{"close":"⟧","export":"⟦◌⟧","module":"M","open":"⟦","word":null},"earlier_at":"⟦◌⟧","second":{"close":"⟧","export":"⟦◌⟧","module":"N","open":"⟦","word":null}}"#,
        r#"{"code":"own-segment-escaped","text":"deriving"}"#,
        r#"{"code":"package-after-use-package"}"#,
        r#"{"code":"package-elsewhere-in-a-header"}"#,
        r#"{"code":"part-set-tight-after-an-escape"}"#,
        r#"{"code":"parts-are-set-apart-by-bars","found":{"form":"comma"},"group":{"form":"the-cases"}}"#,
        r#"{"code":"projection-touches-no-term"}"#,
        r#"{"code":"projection-where-binders-end"}"#,
        r#"{"code":"qualified-name-where-binders-end","text":"x.y"}"#,
        r#"{"code":"question-mark-escaped"}"#,
        r#"{"code":"quoted-text-ill-formed","why":{"not_yet_data":"what-antt-text-says"}}"#,
        r#"{"code":"quoted-text-ill-formed","why":{"not_yet_data":"what-antt-text-says"}}"#,
        r#"{"code":"record-type-where-a-pattern-is-wanted"}"#,
        r#"{"code":"reserved-word-as-a-binder","word":"in"}"#,
        r#"{"code":"reserved-word-declared","word":"let"}"#,
        r#"{"code":"reserved-word-declared","word":"unfold"}"#,
        r#"{"code":"reserved-word-short-of-arguments","word":"com"}"#,
        r#"{"code":"semicolon-beside-a-new-line"}"#,
        r#"{"code":"signature-of-no-plain-name","found":{"form":"qualified-name","text":"A.b"}}"#,
        r#"{"code":"space-round-the-dot-of-a-group"}"#,
        r#"{"code":"times-continues-a-pi-telescope"}"#,
        r#"{"code":"tubes-before-the-cap","former":"com"}"#,
        r#"{"code":"tubes-before-the-cap","former":"hcom"}"#,
        r#"{"code":"tuple-of-one-component"}"#,
        r#"{"code":"unfolding-takes-only-names","found":{"form":"left-parenthesis"}}"#,
        r#"{"code":"where-block-with-no-declaration"}"#,
        r#"{"code":"word-of-a-syntax-with-no-opener","syntax":{"close":")","export":"quote {◌}","module":"a.b","open":"(","word":"calc"}}"#,
        r#"{"code":"word-of-a-syntax-with-no-opener","syntax":{"close":"}","export":"quote {◌}","module":"M","open":"{","word":"quote"}}"#,
        r#"{"code":"written-name-cannot-name-syntax","local":"foo"}"#,
        Some(e.kind.clone())
        src[at.start as usize..at.end as usize].into()
        }
        }
        }
        };
        };
    "`)` cannot continue the declaration here",
    "`)` cannot continue the statement here; a `do` block ends at a line left of its statements, or at the closer, a `,` or a `|` of the bracket around it (in `record { … }` at a `;` too): if it was meant to end here, parenthesize it",
    "`--` begins a comment; put a space before it",
    "`--` begins a comment; put a space before it",
    "`--` right after `!` is not a comment, and no name begins with `--`: put a space before it to make it a comment",
    "`.` cannot continue the declaration here (note: at 2:5, `λ_` is one name; to write `λ` itself beside a `_`, put a space between them)",
    "`.` cannot stand in an escaped name: between `«` and `»` stand only characters that a name may hold (no white space, parenthesis, brace, `⦃`, `⦄`, dot, comma, `;`, `@`, `\"`, `«` or `◌`)",
    "`0x` is read as a numeral in hexadecimal, since it begins `0x`, and it has no digits: add some, as in `0x0`, or, for a name, write `«0x»`",
    "`=` cannot continue the declaration here (note: a definition stands on a line of its own under its signature, `f x = e`, and an equation as a type is a path type, a library's `a ≡ b`)",
    "`[]` is a name; the cases with nothing in them are written `[ ]`, with a space",
    "`[]` is a name; the tubes with nothing in them are written `[ ]`, with a space",
    "`_` is no name, escaped or not: it stands for what is left out",
    "`axiom` cannot continue the declaration here (note: `axiom` is a reserved word; if it was meant as a name, rename it, or write it escaped wherever it is a name: `«axiom»`)",
    "`axiom` stands in front of a signature, `axiom f : T`: a name and its type, with no clauses; found `data`",
    "`a◌◌b` is no operator's name: `◌` marks an argument place, so places and parts alternate, as in `◌+◌`, and no part holds a space or one of `( ) { } ⦃ ⦄ . , ; @ \"`; in a section it touches its operator, `(◌+ a)`, `(a +◌)`; for a term that antt is to find, or a binder with no name, write `_`",
    "`calc` already opens the syntax imported at 1:32; import this one under another word (`syntax sum [◌] as calc' {◌}`)",
    "`calc` is reserved here: it opens the syntax `calc (◌)` from module `a.b`, so a `(` must follow it on the same line. Nothing else here can have this name: rename it, or reach it behind a dot (`M.calc`, `r.calc`)",
    "`com` is a reserved word: it begins the form `com r s …`, and fewer arguments follow it here; if it was meant as a name, rename it, or write it escaped wherever it is a name: `«com»`",
    "`com` takes its cap before the tubes: `com r s (i. A) a [ φ ↦ j. u | … ]`",
    "`data` cannot appear in a `where` block, which holds fixity declarations, `open` lines, signatures and definitions; declare it at top level (unmarked, it is private to this module and the modules below it)",
    "`deriving` is no name, escaped or not: antt keeps the word for itself; choose another",
    "`foo` cannot name syntax: syntax is named by two delimiters around one `◌`, as in `⟦◌⟧`, or by one word and such a pair, as in `quote {◌}`, with one space between them; a delimiter must be a name by itself (so not `→` or another sign that antt reserves) that holds no letter or digit and does not begin the other, and behind a word the pair may also be `(◌)`, `{◌}` or `[◌]`; the first delimiter may not be `-` alone, which before a dash would begin a comment; the word must be a name by itself that holds a letter or a digit, and no `◌`",
    "`hcom` takes its cap before the tubes: `hcom r s a [ φ ↦ j. u | … ]`",
    "`in` cannot continue the declaration here; this `in` belongs to no `let` and no `unfold`",
    "`in` is a reserved word and cannot name a binder; choose another name, or write it escaped wherever it is a name: `«in»`",
    "`instance` stands in front of a signature, `instance x : T` (in a `mutual` block, of a member's)",
    "`let` is a reserved word and cannot be declared as a name; rename the definition, or write it escaped wherever it is a name: `«let»`",
    "`package` cannot follow `package.`: a library named `package` is written escaped, `use «package».M`",
    "`pub` cannot appear in a `where` block, which holds fixity declarations, `open` lines, signatures and definitions; a `where`-bound function takes no mark but `instance`: nothing outside its enclosing definition can name it. Remove the word",
    "`pub` is written once",
    "`pub` stands in front of a declaration (`pub`: a signature, `data`, `record`, `ruleset`, `instances`, `unfolding K = …`, a record's field or its `open`, `use`, `from` or `mod`); found numeral `0`",
    "`pub` stands in front of a declaration (`pub`: a signature, `data`, `record`, `ruleset`, `instances`, `unfolding K = …`, a record's field or its `open`, `use`, `from` or `mod`); found numeral `0`",
    "`quote` already opens the syntax imported at 1:19; import this one under another word (`syntax quote [◌] as quote' [◌]`)",
    "`quote` already opens the syntax imported at 1:27; import this one under another word (`syntax quote (◌) as quote' (◌)`)",
    "`quote` is reserved here: it opens the syntax `quote {◌}` from module `M`, so a `{` must follow it on the same line. Nothing else here can have this name: rename it, or reach it behind a dot (`M.quote`, `r.quote`)",
    "`unfold` is a reserved word (it opens the form `unfold f in e`) and cannot be declared as a name; rename the definition, or write it escaped wherever it is a name: `«unfold»`",
    "`unfolding` takes only names, on a line of its own between a definition's signature and its clauses; found `(` after the names",
    "`where` cannot continue the statement here; a clause's `where` begins a line, at or left of the column of the block's statements",
    "`x.y` reads as a qualified name; a binder's dot is followed by a space: `λ x. t`",
    "`{!` is one token, which opens a hole, so `quote {◌}` finds no `{` here: to begin its body with `!`, write `quote { !`",
    "`{-` is one token, which opens a comment, so `quote {◌}` finds no `{` here: to begin its body with `-`, write `quote { -`; if a comment is meant, put it after the closing brace",
    "`«…»` is a whole name, or a whole part of one: put a `◌` or a space after it",
    "`«…»` is a whole name, or a whole part of one: put a `◌` or a space before it",
    "`×` cannot continue a Π telescope; write `(x : A) → (y : B) × C`",
    "`λ` here needs parentheses: it reaches as far right as it can, and would take what the enclosing form still needs after this argument",
    "`←` binds one name: `(x : A) ← e`",
    "`→` cannot follow a `do` block that ends a sequence: parenthesize the block, or all that stands before the `→`",
    "`⟦` already opens the syntax imported at 1:18; import this one under another pair of delimiters (`syntax ⟦◌⟧ as ⟪◌⟫`)",
    "`⟦` already opens the syntax imported at 1:19; import this one under another pair of delimiters (`syntax ⟦◌⟧ as ⟪◌⟫`)",
    "a `mutual` block has at least one declaration",
    "a `use` line stands at the top of its file, above every declaration, fixity line and block, so that a name means the same all the way down; move this line there (a `mod _` block may hold `from a.b use x`)",
    "a `where` block has at least one declaration; drop the `where`",
    "a `»` with no `«` before it: the two enclose an escaped name, `«in»`",
    "a bare `*` cannot stand with other names, or on a line that gives a module arguments; for the name `*` write `«*»`",
    "a binder's dot is followed by a space: `λ (x : A). t`",
    "a constructor declares no level parameters of its own: it takes the data type's (`data X {ℓ} … where`), so its line is `c : T`",
    "a dot is part of a qualified name `M.f` (no spaces), a projection `r.f` or `(g x).f`, or ends a binder `x. t` (a space after it); this one is none of those",
    "a dot is part of a qualified name `M.f`, a projection `r.f` or `(g x).f`, or ends a binder `x. t` (followed by a space); this one is none of those (note: there is no `with`: hand the value to a function of a `where` block and match there, or write `elim e [ p ↦ a | q ↦ b ]`; to change a field of `r`, write `record r { f = v }`)",
    "a dot is part of a qualified name `M.f`, a projection `r.f` or `(g x).f`, or ends a binder `x. t` (followed by a space); this one is none of those",
    "a dot with a brace right after it, `f.{x, y}`, cannot stand here; if the dot ends a binder, put a space after it: `x. {…}`",
    "a field declares no level parameters of its own: it takes the record's (`record R {ℓ} … where`), so its line is `f : T`",
    "a group follows its path with no space round the dot: `f.{x, y}`",
    "a hole cannot stand in the value that an `open` opens; name the value in a definition, with the hole in it, and open that",
    "a name such as `f.@abbrev` is how antt shows the `abbrev` `f` at those of its `mod _` blocks' parameters that it uses, and no text can write it: write `f` with all its arguments",
    "a name such as `f.@unfolding` is how antt shows the body of `f`, and no text can write it: write `f` where it unfolds",
    "a name such as `f.@where.g` is how antt shows `g` of the `where` block of `f`, and no text can write it: in that clause write `g`; elsewhere make `g` a definition of its own before `f`, taking as arguments the clause's variables that it uses",
    "a name such as `x.@unfold-1` is the constant that an `unfold … in` stands for, and no text can write it: move the term under that `unfold … in` into a definition of its own, with an `unfolding` line",
    "a name with `.@` in it, such as `f.@3`, is one that antt made, and no text can write it: write the term that it stands for (`antt print FILE f.@3` shows it, in the core format)",
    "a name with a mark, `x@1`, cannot stand in a source file: if `x` is yours, rename it; otherwise name a term that holds it just outside what hides it: `let m = p x in …` (antt prints the mark on the `x` behind a nearer name of that spelling; a record type's label can be given another binder, `x as y : A`)",
    "a name with the mark `@0` does not paste back. A field whose label is a number is mentioned in marks, `«1»`; for one whose label is `_`, which antt prints `_@0`, the surface language has no spelling",
    "a numeral after a numeral and a dot: a numeral has no fractional part; if the first number is a variable's name, write it in marks: `«0».1`",
    "a projection is written right after a name or a term in parentheses, with no space before the dot: `r.f`, `(g x).f`; put any other term in parentheses first",
    "a signature declares a plain name; numeral `0` cannot be declared (note: a number that is meant as a name is written in marks, `«0»`)",
    "a signature declares a plain name; qualified name `A.b` cannot be declared",
    "a space cannot stand in an escaped name: between `«` and `»` stand only characters that a name may hold (no white space, parenthesis, brace, `⦃`, `⦄`, dot, comma, `;`, `@`, `\"`, `«` or `◌`)",
    "a tuple has at least two components; `(e)` is just `e`",
    "an axiom has no body, so `abbrev` has nothing to speak of: remove it, or remove `axiom` and give the definition its clauses",
    "an axiom has no body, so `unfoldable` has nothing to speak of: remove it, or remove `axiom` and give the definition its clauses",
    "an escape `«»` with no name in it",
    "an implicit binder `{x : A}` can only begin a function type, `{x : A} → B`; inside an expression `{x = e}` is an implicit argument given by name and `{ℓ}` gives level arguments (a definition's level parameters are written after its name, `f {ℓ} : …`)",
    "expected `)` here, found `}`",
    "expected `)` to close the `(` at 2:5, found `in`; this `in` belongs to no `let` and no `unfold`",
    "expected `=`, found name `←` (note: the `;` at 2:22 is the record's: the `do` block of the field before it has ended, and what follows the `;` is read as a field; to go on with a block after a `;` there, put the block in parentheses: `f = (do a; b);`)",
    "expected `=`: a cofibration is an equation `r = s`, a connective, or a name",
    "expected `[` beginning the cases, found name `[zero` (note: `[zero` was read as one name — `[` and `]` are name characters; the brackets of lists, systems and `elim` cases need spaces inside, `[ a, b ]`; a tactic's list stands in parentheses)",
    "expected `[` beginning the tubes, found `let`",
    "expected `in`, found the start of a new declaration (a line at the block's indentation) (note: a `let` goes on with `in` and the term that uses it, `let x = a in t`; only a statement of a `do` block has no `in`)",
    "expected `}` here, found `!}` (`!}` closes a hole `{! !}`; put a space between a name ending in `!` and `}`)",
    "expected `→` after the binders (a binder `(x : A)` needs `→`, or `×` for a Σ type), found end of file (note: there is no type ascription: write `let x : A = e in t`)",
    "expected `→` after the binders (a binder `(x : A)` needs `→`, or `×` for a Σ type), found name `->` (note: a function type is written with `→`, `A → B`)",
    "expected a binder `(x : A)`, `{x : A}`, `⦃x : A⦄` or `[ φ ]`, or `:`, found numeral `0`",
    "expected a binder `(x : A)`, `{x : A}`, `⦃x : A⦄` or `[ φ ]`, or `:`, found projection `.f`",
    "expected a precedence level (a numeral), found name `x`",
    "expected an atomic expression (a name, or a parenthesized expression), found end of file",
    "expected an atomic expression here; parenthesize it",
    "expected an expression, found `)` (note: the element of `Unit` is `tt`; there is no absurd pattern: name the argument and match on it with no case, `f zero i = elim i [ ]`; a function out of an empty type is `elim [ ]`)",
    "expected an expression, found `open`",
    "expected an expression, found end of file",
    "expected the data type's name, found `deriving`",
    "expected the data type's name, found `do` — `do` is a reserved word (it opens a `do` block); if it was meant as a name, rename it, or write it escaped wherever it is a name: `«do»`",
    "expected the data type's name, found `in` — `in` is a reserved word; if it was meant as a name, rename it, or write it escaped wherever it is a name: `«in»`",
    "expected the data type's name, found hole `?x`",
    "expected the data type's name, found qualified name `A.b`",
    "expected the data type's name, found text \"a\"",
    "expected the list of the fields to open, `open t use x, y as z`, found `(`",
    "expected the list of the fields to open, `open t use x, y as z`, found the start of a new declaration (a line at the block's indentation)",
    "in a file's header `package.` stands only where the path of a `use` line begins, and says that it begins at the libraries. A module that is itself named `package` is written behind its parent's path: `from lib.A.package use x`",
    "in a statement of a `do` block `←` has one thing before it, a λ binder — `x`, `_`, `{x}`, `{x = y}`, `⦃x⦄`, `⦃x = y⦄`, `(x : A)`, a tuple pattern `(x , y)`, a record's pattern `record { f = x }`, or either with its type, `((x , y) : A)`: no constructor is matched there (bind a name and match it with `elim`)",
    "in this place `[ x ]` is a cofibration, which takes no comma; for a list write `([ x ])`",
    "no declaration begins with `do`: `do` is a reserved word (it opens a `do` block); if it was meant as a name, rename it, or write it escaped wherever it is a name: `«do»`",
    "no name begins with `?`, escaped or not: that is how a hole is written, and a metavariable in what antt prints",
    "no such escape; the escapes are `\\\\ \\\" \\' \\n \\r \\t \\0 \\xHH \\u{…}`",
    "only a definition has a body: `unfoldable` stands in front of a definition's signature, a `mutual` block or a `use` line, `abbrev` in front of a definition's signature or a `mutual` block; found `data`",
    "tab character (U+0009): write spaces",
    "tab character (U+0009): write spaces",
    "the `(` at 2:5 is never closed (reached end of file)",
    "the `unfolding` line stands on a line of its own under the signature, and the marks on the signature's line",
    "the cases are separated by `|`, not `,`",
    "the last statement of a `do` block is an expression, which the block stands for in the end; this one only binds a name for statements after it",
    "the last statement of a `do` block is an expression, which the block stands for in the end; this one only binds a name for statements after it",
    "the last statement of a `do` block is an expression, which the block stands for in the end; this one only binds a name for statements after it; if the `in` on the next line is this `let`'s, indent it past the statements' column",
    "the last statement of a `do` block is an expression, which the block stands for in the end; this one only binds a name for statements after it; the `;` after it is the record's, and ended the block: to go on with a block after a `;` there, put the block in parentheses, `f = (do a; b);`",
    "the list of a `from` line takes no braces: write `from a.b use c, d`, and `d.e, d.f` for `d.{e, f}`",
    "the marks are written in the order `pattern unfoldable abbrev pub`, or `axiom pub`: what is said of the body first, and `pub` next to the name; `instance` stands before them all, `instance pub x : T`, and not with `pattern`",
    "the numeral `99999999999` is too large for a precedence level",
    "the numeral `99999999999` is too large for a projection",
    "the numeral `99999999999` is too large for a projection",
    "the numeral `99999999999` is too large for a universe level",
    "this `;` has no statement after it: in a `do` block `;` stands between two statements",
    "this `;` has no statement before it: in a `do` block `;` stands between two statements",
    "this `;` is not needed, and not allowed: a line that begins at the block's column begins a new statement by itself",
    "this `do` block has no statement; it takes at least one, on `do`'s own line, or on the next, indented past the block that the `do` stands in",
    "this `«` is not closed by a `»` on its line",
    "this block takes no `pub`, as only a named one does: mark the declarations in it, one by one",
    "this is a record TYPE, and a pattern is wanted here: a record's pattern has a `=` in each field, `record { x = a; y = b }`",
    "this is neither a signature `f : A` nor a definition `f … = e`: no `:` right after `f` or after one group of levels (`f {ℓ κ} : A`), and no `=` before `as` (note: `as` is a reserved word; if it was meant as a name, rename it, or write it escaped wherever it is a name: `«as»`)",
    "this is neither a signature `f : A` nor a definition `f … = e`: no `:` right after `t` or after one group of levels (`f {ℓ κ} : A`), and no `=` before end of file (note: a definition is written `f x = e`, under its signature `f : A`, and a local one `let x = e in t`)",
    "this is neither a signature `f : A` nor a definition `f … = e`: no `:` right after `t` or after one group of levels (`f {ℓ κ} : A`), and no `=` before end of file",
    "this line is indented under the header at 1:1 as a member would be, but that header does not end in `where`; write `mod _ (…) where` and put the members under it",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `(` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1) (note: `[zero` was read as one name — the brackets of lists, systems and `elim` cases need spaces inside, `[ a, b ]`)",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `(` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1) (note: `[zero` was read as one name — the brackets of lists, systems and `elim` cases need spaces inside, `[ a, b ]`)",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `(` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1) (note: at 2:6, `λ_` is one name; to write `λ` itself beside a `_`, put a space between them)",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `(` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1) (note: at 3:1, `λ_` is one name; to write `λ` itself beside a `_`, put a space between them)",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `(` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1)",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `(` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1)",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `[` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1)",
    "this line starts at column 1, at or left of the enclosing block's column 1, but the `{!` opened at 2:5 is still open; indent it past column 1 (only the matching closing bracket may stand at column 1)",
    "this line starts at column 1, left of the file's first declaration (column 3); top-level declarations all start at that column",
    "this line starts at column 5, inside the block it follows (whose items start at column 7) but left of those items; a new declaration of the enclosing block starts at column 1, a continuation line is indented past column 7",
    "this line was read as a continuation of the declaration above, which cannot go on with `)` — a new declaration starts at the block's column; a continuation must fit where it joins",
    "this line was read as a continuation of the declaration above, which cannot go on with `)` — a new declaration starts at the block's column; a continuation must fit where it joins",
    "this line was read as a continuation of the statement above, which cannot go on with `)` — a new statement starts at the block's column; a continuation must fit where it joins; a `do` block ends at a line left of its statements, or at the closer, a `,` or a `|` of the bracket around it (in `record { … }` at a `;` too): if it was meant to end here, parenthesize it",
    "this list has no field to open; name at least one",
    "this text has no closing quote on its line; a text ends on its line: write `\\n` for a newline in it",
    "unexpected character `@` (note: if this is an as-pattern: antt has none; write the pattern alone, `f (suc m) = e`, and name the matched value in the body, `let n = suc m in e`)",
    "unexpected character `@` (note: if this is an as-pattern: antt has none; write the pattern alone, `f (suc m) = e`, and name the matched value in the body, `let n = suc m in e`)",
    "unterminated block comment `{-`",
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
    ("do : Type 1\n", r#"{"code":"declaration-begins-with-do"}"#),
    ("from M use a, *\n", r#"{"code":"star-beside-more"}"#),
    ("from M use {a}\n", r#"{"code":"brace-on-a-from-line"}"#),
    ("t : Type 1\nt = x@1\n", r#"{"code":"name-with-a-mark"}"#),
    ("t : Type 1\nt = «_»\n", r#"{"code":"underscore-escaped"}"#),
    ("t : Type 1\nt = «in\n", r#"{"code":"escape-not-closed"}"#),
    ("t : Type 1\nt = «»\n", r#"{"code":"empty-escape"}"#),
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
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    );
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    assert_eq!(
    assert_eq!(e.message.since(), crate::message::Since::Whole);
    assert_eq!(e.message.to_string(), wanted);
    assert_eq!(matter["code"], "opener-of-two-syntaxes");
    assert_eq!(matter["cut"], true, "{matter}");
    assert_eq!(of_a_finding, of_words);
    assert_eq!(SAYS.len(), ROWS.len());
    crate::report::matter_json(&mut o, &e.message, &|at| {
    for (k, (text, matter)) in ROWS.iter().enumerate() {
    for import in ["second", "earlier"] {
    let c = check(src.clone());
    let e = c.stopped.as_ref().expect("stopped");
    let e = crate::elab::error::ElabError::from(e.clone());
    let matter = &o["matter"];
    let mut o = serde_json::json!({});
    let mut wrong = Vec::new();
    let of_a_finding = SyntaxError::of(span, crate::matter::parse::Finding::BlockCommentNotClosed);
    let of_words = SyntaxError::parse(span, "unterminated block comment `{-`");
    let span = crate::span::Span::new(0, 2);
    let src = format!("from M use syntax {word} {{◌}}\nfrom N use syntax {word} [◌]\n");
    let word = "w".repeat(10_000);
    short(&e, src)
    use crate::error::SyntaxError;
    }
    }
    });
#[test]
#[test]
#[test]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The findings of the reader (the lexer, the layout pass, the parser), each on a real text: what a Rust caller gets, field by field.
/// A syntax error's matter, every field ([`short`]): for the tests of what only a plug-in draws, which stand beside their plug-ins (`super::extent`, `super::plugin`).
/// An imported syntax's strings are the author's to make as long as they like: the report writes each as far as its cap for a text, and says that it was cut.
/// Each row: a whole file, which a syntax error stops; the matter of that error, EVERY FIELD ([`short`]). In the order of the codes.
/// Holds what `e` says, whole, to `wanted`: for the tests of [`of_a_syntax_error`].
/// Two syntax errors compare as their kinds, places and words do: a matter does not tell in `==`, so a test that compares errors holds whether a place is converted or not.
/// What each row's error says, whole, in the rows' order. Only a test that spells a finding's sentence keeps its wording from changing unnoticed.
];
];
const ROWS: &[(&str, &str)] = &[
const SAYS: &[&str] = &[
fn a_long_word_of_an_imported_syntax_is_cut_in_the_report() {
fn a_syntax_error_made_of_a_finding_equals_one_made_of_its_words() {
fn each_finding_has_its_fields() {
pub(super) fn of_a_syntax_error(e: &crate::error::SyntaxError, src: &str) -> Value {
pub(super) fn says(e: &crate::error::SyntaxError, wanted: &str) {
use serde_json::Value;
use super::matter_term::{check, short};
}
}
}
}
}
