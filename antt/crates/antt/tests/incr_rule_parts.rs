




































































                "{B}mod _ (y : B) where\n  abbrev g : B\n  g = y\n\n{f}\n  abbrev f3 : B\n  f3 = f\n"
                "{goal}"
                goal.contains(&format!("{head} {written}{arguments}")),
             abbrev h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) (a b : T)\n    \
             abbrev k : B → B\nk _ = t\n\nf : B\nf = {body}\n\nabbrev user : B\nuser = f\n\n\
             abbrev Law : (T → T → T) → Type 0\nLaw g = (n : T) → g n z ≡ n\n\n\
             abbrev same : Id f f\nsame = λ _. f\n\nabbrev opens : Id f t\nunfolding f\nopens = λ _. t\n"
             abbrev T : Type 0\nT = Box {in_t}z\n\nabbrev g : T\ng = ?\n"
             abbrev T : W z → Type 0\nT x = {head} {{a = z}} {arguments}\n\nmod _ (x : W z) (i : 𝕀) where\n  abbrev g : [ i = 0 ∨ i = 1 ] → T x\n  g = ?\n"
             abbrev W : N → Type 0\nW n = {w}\n\nf : {{a : N}} (x : W a) (y : Tg a) → Type 0\nf x y = N\n\n\
             data Bx (a : N) : Type 0 where\n  bx : W a → Tg a → Bx a\n\nk : {{a : N}} → Bx a → Type 0\nk b = N\n\n\
             data D : Type 0 where\n  d : At (to (unfold f in is)) → D\n\nrecord R : Type 0 where\n  r : At (to (unfold f in is))\n"
             f : B\nf = {body}\n\nother : B\nother = {other}\n\nto : Is f → Is t\nto x = is\n\n\
             infix 4 ◌≡◌\nabbrev ◌≡◌ : T → T → Type 0\na ≡ b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
             k : (Path a : ℕ) → Eq a a\nk Path a = ?\n"
             k : (w : W) → Q (elim w [ mk _ b ↦ b ])\nk w = let u : W = (let Prim : W = w in Prim) in ?\n"
             P : ⦃m : Mark⦄ → N → Type 0\nP n = N\n\nlem : P z → N\nlem h = z\n\n{instance}e : Eq\ne = record {{ a = z }}\n\ng : N\ng = lem ?\n"
             → P a (g b naught) → P (g a naught) (g b naught)\nh = λ g e P a b x. rw e x\n"
            !said(&warm, "h").starts_with("stale-"),
            "  {:?} {obligations:?} {:?} {:?} {:?} {auxiliary:?}",
            "(bx x tg)",
            "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n{B}abbrev idB : B → B\nidB x = x\n\n{twice}\n\nabbrev thrice : B → B\nthrice x = twice (idB x)\n\nabbrev idB-is : (x : B) → Path B (idB x) x\nidB-is x = λ i. x\n\nabbrev u : (P : B → Type 0) (x : B) → P x → P (thrice x)\nu P x h = rw idB-is h\n"
            "data B : Type 0 where\n  t : B\n  f : B\n\ndata P : B → Type 0 where\n  pt : P t\n\ndata D : Type 0 where\n  a : D\n  mk : {mk} → P n → D\n\ndata W : B → Type 0 where\n  wa : W t\n  wmk : {wmk} → P n → W f\n\n"
            "data B : Type 0 where\n  t s : B\n\nabbrev Id : B → B → Type 0\nId a b = (i : 𝕀) → B [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
            "data B : Type 0 where\n  t s : B\n\ndata Is : B → Type 0 where\n  is : Is t\n\ndata At : Is t → Type 0 where\n\n\
            "data D : Type {l} where\n  c : D\n\nabbrev k : D\nk = c\n\nabbrev u : Id _ k k\nu = refl\n"
            "data N : Type 0 where\n  z : N\n  s : N → N → N\n\ndata Box {parameter} (a : A) : Type 0 where\n  box : Box {in_box}a\n\n\
            "data N : Type 0 where\n  z : N\n  s : N → N → N\n\ndata Tg (n : N) : Type 0 where\n  tg : Tg n\n\n\
            "data N : Type 0 where\n  z : N\n  s : N → N\n{third}\nabbrev T : Type 0\nT = N\n\nabbrev naught : T\nnaught = z\n\n\
            "data N : Type 0 where\n  z : N\n\nabbrev K : Type 0\nK = {k}\n\nrecord R : Type 0 where\n  a : N → K\n\nabbrev g : R → N\ng = λ x. ?\n"
            "data N : Type 0 where\n  z : N\n\nrecord Mark : Type 0 where\n\nrecord Eq : Type 0 where\n  a : N\n\n\
            "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  a : N\n\nabbrev W : Type 0\nW = {w}\n\nabbrev g : W → N\ng = λ x. ?\n"
            "data R : Type 0 where\n  a b : R\n\ndata P : Type 0 where\n  p q : P\n\ndata D : Type 0 where\n  d : ⦃o : R⦄ → D\n\nabbrev g : R → P\ng a = p\ng b = q\n\nlem : Path R a b → Path P p q\nlem h = λ i. g (h i)\n\nabbrev Q : Path P p q → Type 0\nQ _ = P\n\nmod _ (o : Path R a b) (e : D) (x : elim e as (λ _. Type 0) [ {pattern} ↦ Q (simp lem) ]) where\n  abbrev f : P\n  f = p\n"
            "data {s} : Type 0 where\n  {b} : {s}\n  loop : (i : 𝕀) → {s} [ i = 0 ↦ {b} | i = 1 ↦ {b} ]\n\n"
            "data {x} : Type 0 where\n  c : {x}\n\nabbrev T : Type 0\nT = {x}\n\nabbrev u : T\nu = c\n"
            "from incr.Base use {leaves}\n\nabbrev k : {{two : ℕ}} → Path ℕ two two → ℕ\nk {clause} = ?\n"
            "from incr.Base use ℕ, one, two\n\nabbrev pub u : ℕ\nu = one\n",
            "from incr.Base use ℕ, Path\nuse incr.Defs\n{header}\nabbrev T : Type 0\nT = ({hint} : ℕ) → Path ℕ {hint} {hint}\n\nabbrev k : T\nk = λ _. ?\n"
            "from incr.Base use ℕ, two\n\nabbrev pub one : ℕ\none = two\n\nabbrev pub u : ℕ\nu = one\n",
            "from incr.Base use ℕ, zero, {a} as s, {b} as s\n\nabbrev pub pick : ℕ\npick = s zero\n"
            "from incr.Base use ℕ\n{header}\nabbrev Eq : ℕ → ℕ → Type 0\nEq a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
            "from incr.Base use ℕ\n{header}\ndata W : Type 0 where\n  mk : (Prim : ℕ) → ℕ → W\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\n\
            "h",
            "infix 4 ◌≡◌\nabbrev ◌≡◌ : {ty} → A → A → Type 0\n◌≡◌ {{A = A}} a b = (i : 𝕀) → A [ {ends} ]\n\ndata Q (A : Type 0) : Type 0 where\n  cls : A → Q A\n  eq : (a b : A) → cls a ≡ cls b\n"
            "infix 4 ◌≡◌\nabbrev ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n◌≡◌ {{A = A}} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n{B}data B2 : Type 0 where\n  t2 : B2\n\ndata D : Type 0 where\n  c : ({b} → {b}) → D\n\nabbrev DD : Type 0\nDD = D\n\nabbrev k : DD\nk = c (λ y. y)\n\nabbrev idB : B → B\nidB = λ y. y\n\nabbrev u : (Q : DD → (B → B) → Type 0) (g : B → B) → idB ≡ g → Q k g → Q k idB\nu Q g e q = rw e q\n"
            "k",
            "k",
            "k",
            "k",
            "k",
            "src/Mid.antt",
            "stale-header-brings in a pattern: two",
            "stale-scope incr.Blocks.Bx incr.Blocks.bx",
            "use incr.Base\nfrom incr.Base use {leaves}\n\nabbrev k : {{one : ℕ}} → Path ℕ one Base.one → ℕ\nk p = ?\n"
            "{B}abbrev F : B → Type 0\nF t = {f}\n\ndata H (b : B) : Type 0 where\n  hub : (F b → H b) → H b\n  spoke : (f : F b → H b) → (x : F b) → (i : 𝕀) → H b [ i = 0 ↦ hub f | i = 1 ↦ f x ]\n"
            "{B}abbrev k : {{{a} : B}} → Id B {a} {a} → B\nk p = t\n\nabbrev u : B\nu = k {{a = t}} refl\n"
            "{B}abbrev P : B → Type 0\nP x = {p}\n\nabbrev Q : B → Type 0\nQ x = Id B x t\n\nabbrev k : {{a : B}} → P a → Q a\nk p = ?\n"
            "{B}data Box {{ℓ}} (A : Type ℓ) : Type ℓ where\n  box : A → Box A\n{more}\nabbrev h {{ℓ}} : {{A : Type ℓ}} → Box A → B\nh d = t\n\nabbrev b : Box B\nb = box t\n\nabbrev u : B\nu = h b\n"
            "{B}data D : B → Type 0 where\n  Foot : {n} → D n\n  Hand : B → D t\n\nabbrev f : B → D t → B\nf t Fooot = t\n"
            "{B}f : B\nf = t\n\ng : B\ng = t\n\nmod _ where\n  unfolding {l}\n\n  u : B\n  u = {u}\n\n  v : Path B f t\n  v = λ _. t\n"
            "{B}g : B\ng = t\n\nf0 : B\n{line}f0 = t\n\n{many}all : B\nunfolding{names}\nall = t\n\n{more}u : Path B g t\nunfolding all\nu = λ _. t\n"
            "{B}record In : Type 0 where\n  f : B\n{inner}\nrecord Mid : Type 0 where\n  a : In\n{mid}\nrecord Out : Type 0 where\n  m : Mid\n\n"
            "{B}record R : Type 0 where\n  f : {a} → Id B a t → B\n\nabbrev w : R → B\nw r = r.f refl\n"
            "{B}record R : Type 0 where\n  f : {{{a} : B}} → Id B {a} t → B\n\nabbrev w : R → B\nw r = r.f {{a = t}} refl\n"
            "{B}record R : Type {l} where\n  f : B\n\nabbrev r : R\nr = record {{ f = t }}\n\nabbrev u : Id _ r r\nu = refl\n"
            "{B}record Rec {{ℓ}} (A : Type ℓ) : Type ℓ where\n  get : A\n{more}\nabbrev h {{ℓ}} : {{A : Type ℓ}} → Rec A → B\nh d = t\n\nabbrev r : Rec B\nr = record {{ get = t }}\n\nabbrev u : B\nu = h r\n"
            "{B}{above}mod _ (k : B) where\n  abbrev f : B\n  f = k\n\nabbrev below : B\nbelow = f t\n"
            "{B}{dsc}\n\nabbrev hed {{ℓ}} : {{A : Type ℓ}} → Dsc A → B\nhed d = t\n\nabbrev bd : Dsc B\nbd = λ x. x\n\nabbrev u : B\nu = hed bd\n"
            "{D}abbrev P : D → Type 0\nP x = D\n\nabbrev F : Type 0\nF = P c → D\n\n{e}abbrev h : F\nh = λ x. ?\n"
            "{first}{second}data H : Type 1 where\n  hold : (X : Type 0) → X → H\n\nabbrev u : H\nu = search (hold, c)\n"
            "{tag}"
            "{tag}: whether {name} is there in the second text"
            "{tag}: {primed}"
            "{tag}: {}",
            "{} {kind} {:?} {signature} {status} assumed={}",
            "{}",
            "{}abbrev k : 𝕀 → S\nk i = loop i\n\n{e}abbrev h : (i : 𝕀) → Id S (k i) (k i)\nh i = ?\n",
            "{}data X : D → Type 0 where\n  xmk : X ({at})\n\nabbrev g2 : (d : D) → X d → B\ng2 _ xmk = t\n",
            &["two"],
            &[],
            &[],
            &format!(
            &format!("declared-{tag}-comes"),
            &format!("header-{tag}-comes"),
            &format!("header-{tag}-goes"),
            &format!("header-{tag}-judged"),
            &format!("{B}{f}"),
            &format!("{import}pub data M : Type 0 where\n  m : M\n"),
            &says,
            &says,
            &tag,
            (&before, &after),
            (&brings, &brings_not),
            (&brings, &brings_not),
            (&brings_not, &brings),
            (&declares_not, &declares),
            (HeaderBrings, &asked),
            (kind, "incr.Blocks.P"),
            ),
            );
            ..
            .collect();
            .collect();
            .map(antt_elab::report::obligation_text)
            .map(|a| (&a.name, &a.what, &a.ty, &a.body))
            [""; 0],
            assert!(
            assert!(g.errors.is_empty(), "{:?}", g.errors);
            d.goals, d.depends_on_unadmitted, d.depends_on_holes, d.noted
            d.name, d.span, d.assumed
            data(mk, "{n : B}")
            dir: self.dir.clone(),
            g.goals[0].goal_text()
            g.goals[0].goal_text().contains(shows),
            let _ = writeln!(s, "  error: {}", e.render(text));
            let _ = writeln!(s, "\nruleset S{i} = (S{}, T)", i - 1);
            let c = check(text, with_holes());
            let g = c.decls.iter().find(|d| d.name == "g").expect("g");
            let goal = g.goals[0].goal_text();
            None,
            now, there,
            panic!("{kind:?} records an answer, not an item")
            primed.starts_with(&format!("{hint}' : ℕ")),
            refused(&check(cache.options(with_holes()))),
            s("S", "base")
            s,
            s,
            said(&warm, "h")
            Some(false),
            std::env::temp_dir().join(format!("antt-rule-parts-{tag}-{}", std::process::id()));
            threads: 0,
            why: NotUsed::Stale { name, .. },
        !made,
        "a constructor's declaration",
        "a data type's declaration",
        "a level's name",
        "a member dropped",
        "a member's type",
        "a member's type, 3,000 sets down",
        "a record's declaration",
        "admission",
        "below",
        "block-line",
        "block-line-between",
        "block-local",
        "block-number",
        "block-telescope",
        "block-text",
        "body",
        "brought-hidden-comes",
        "brought-hidden-goes",
        "brought-unmentioned-comes",
        "brought-unmentioned-goes",
        "brought-written-comes",
        "brought-written-goes",
        "candidates-declared",
        "candidates-order",
        "constructor-implicit",
        "data Box : Type 0 where\n  box : T → Box\n\nk : Box → T\nk b = elim b [ box suc ↦ suc ]\n";
        "data-admission",
        "definition",
        "definition-admission",
        "definition-body",
        "definition-implicit",
        "directory-index",
        "directory-sort",
        "f",
        "f",
        "f",
        "f",
        "f",
        "f",
        "f",
        "found",
        "g1",
        "g2",
        "global",
        "goal",
        "goal-context",
        "goal-normal-back",
        "H",
        "h",
        "h",
        "h",
        "h",
        "h",
        "h",
        "how an implicit argument is determined",
        "implicit-name",
        "incr.Blocks.D incr.Blocks.d",
        "incr.Blocks.D",
        "incr.Blocks.idf",
        "incr.Blocks.k",
        "incr.Blocks.R",
        "incr.Blocks.S",
        "incr.Blocks.S",
        "incr.Blocks.S",
        "incr.Blocks.S3000",
        "inj",
        "installed",
        "interface",
        "k : T × T → T\nk = λ (suc, n). n\n",
        "k",
        "k",
        "k",
        "k",
        "k",
        "k",
        "like-a-constructor-tuple",
        "m",
        "name-taken",
        "near",
        "no limit was low enough for the fresh check to refuse anything"
        "no-match",
        "no-match",
        "no-match",
        "no-match",
        "no-match",
        "no-match",
        "note",
        "one : ℕ  (not in scope)\np : Path ℕ one Base.one"
        "one' : ℕ  (not in scope)\np : Path ℕ one' Base.one"
        "open-far",
        "open-near",
        "opened",
        "path-constructor",
        "pick",
        "primed",
        "Q (elim w as (λ x. ℕ) [ mk Prim b ↦ b ])"
        "Q",
        "Q",
        "row",
        "row-block-number",
        "scope",
        "stale-body incr.Blocks.F",
        "stale-body incr.Blocks.g",
        "stale-body incr.Blocks.k",
        "stale-body incr.Blocks.P",
        "stale-con-shared incr.Blocks.S incr.Blocks.loop",
        "stale-header-brings in a pattern: B'",
        "stale-scope incr.Blocks.D incr.Blocks.c",
        "stale-scope incr.Blocks.k",
        "stale-scope incr.Blocks.k",
        "stale-scope incr.Blocks.R.f",
        "task",
        "two : ℕ  (not in scope)\np : Path ℕ two two"
        "two members exchanged",
        "two' : ℕ  (not in scope)\np : Path ℕ two' two'"
        "u",
        "u",
        "u",
        "u",
        "u",
        "u",
        "u",
        "u",
        "w",
        "w",
        "w",
        "{tag}: the read is stale in the session that made it"
        "{tag}: which declarations of the second text have errors, with no cache"
        &["f"],
        &["f"],
        &["f"],
        &["u"],
        &["u"],
        &["v"],
        &["w"],
        &["w"],
        &["w"],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &says,
        &says,
        (
        (
        (
        ("all", "stale-interface incr.Blocks.@{f0}"),
        ("f", "no-match"),
        ("f", "x tg", "stale-scope incr.Blocks.f"),
        ("item", "from incr.Base use two\n", "two"),
        ("k", "stale-scope incr.Blocks.D"),
        ("opens", "stale-body incr.Blocks.f.@unfolding"),
        ("qualifier", "use incr.Base\n", "Base"),
        ("r", "stale-scope incr.Blocks.R"),
        ("refused", "\ntwo : ℕ\ntwo = Type 0\n"),
        ("same", "installed"),
        ("u", "stale-entails incr.Blocks.@{all}"),
        ("u", "stale-interface incr.Blocks.D"),
        ("u", "stale-interface incr.Blocks.R"),
        ("unscoped", "\ntwo : ℕ\ntwo = nosuch\n"),
        ("user", "installed"),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&before, &after),
        (&block(""), &block(above)),
        (&block("f", "f"), &block("f", "g")),
        (&block("f", "f"), &block("g", "f")),
        (&brings, &brings_not),
        (&brings, &brings_not),
        (&brings, &brings_not),
        (&brings_not, &brings),
        (&brings_not, &brings),
        (&brings_not, &brings),
        (&con("{a : B}"), &con("(a : B)")),
        (&context(""), &context(E)),
        (&data("B"), &data("C")),
        (&data("B"), &data("C")),
        (&deep("B"), &deep("C")),
        (&def("{a : B}", "p"), &def("(a : B)", "a p")),
        (&g1("{n : B}"), &g1("(n : B)")),
        (&g2("{n : B}", "mk pt"), &g2("(n : B)", "mk t pt")),
        (&held(D, E), &held(E, D)),
        (&how("Id B x t"), &how("B")),
        (&level("ℓ"), &level("κ")),
        (&local("x y"), &local("y x")),
        (&named("a"), &named("b")),
        (&normal(E), &normal("")),
        (&noted(""), &noted(E)),
        (&path(""), &path(&s("S2", "b2"))),
        (&plain, &text("B", "(b, k)")),
        (&plain, &text("B", "(k)")),
        (&plain, &text("C", "(k, b)")),
        (&primed(""), &primed("abbrev B' : Type 0\nB' = B\n\n")),
        (&record("B"), &record("C")),
        (&tele("B"), &tele("B → B")),
        (&text("?0"), &text("_")),
        (Body, "incr.Blocks.◌≡◌"),
        (c.table.stable_name(&c.globals, g), g)
        (ConShared, "incr.Blocks.D incr.Blocks.c"),
        (Iface, "incr.Blocks.Dsc"),
        (Iface, "incr.Blocks.f"),
        (Iface, "incr.Blocks.In"),
        (Iface, "incr.Blocks.Mid"),
        (Iface, "incr.Blocks.N.ap_s"),
        (Iface, "incr.Blocks.twice"),
        (Iface, "incr.Blocks.◌≡◌"),
        (NameTaken, "incr.Blocks.P"),
        (rec.kernel(checked.table.hashes(g), &Trace { reads })).expect("all is loaded");
        (Scope, "incr.Blocks.D incr.Blocks.Foot"),
        (Scope, "incr.Blocks.D incr.Blocks.mk"),
        (Scope, "incr.Blocks.W incr.Blocks.wmk"),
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
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        ..with_holes()
        .canonicalize()
        .collect();
        .datas()
        .expect("Blocks.antt")
        .filter(|(name, _)| own(name))
        .filter(|r| own(&r.name))
        .filter(|x| own(&x.sorts[0].name))
        .flatten()
        .flatten()
        .globals
        .globals
        .iter()
        .iter()
        .join("../../fixtures/surface/libraries/incr/src/Blocks.antt")
        .map(|(name, g)| format!("{name} {:?}", c.table.rhash(&c.globals, g)))
        .records()
        // (Both of the display's questions about the spelling change their answers: whether the kernel has an item of that name, and whether
        // a declaration at or above the group declares it, admitted or not. The second is the first to be found stale.)
        allow_holes: true,
        assert!(
        assert!(
        assert!(
        assert!(format!("{:?}", h.notes).contains(shows), "{:?}", h.notes);
        assert!(g.errors.is_empty(), "{:?}", g.errors);
        assert!(h.errors.is_empty(), "{:?}", h.errors);
        assert!(k.errors.is_empty(), "{:?}", k.errors);
        assert!(plain.starts_with(&format!("{hint} : ℕ")), "{tag}: {plain}");
        assert!(primed.starts_with("two' : ℕ"), "{tag}: {primed}");
        assert_eq!(
        assert_eq!(
        assert_eq!(refused(&c), [""; 0], "{tag}: the text has errors");
        assert_eq!(said(&warm, group), *says, "{tag}: the record of {group}");
        assert_eq!(told(&warm, text), told(&fresh, text), "{max_steps} steps");
        assert_eq!(told(&warm, top), told(&fresh, top), "{tag}");
        assert_eq!(warns, warned, "{:?}", k.notes);
        Body | Entails => item(),
        c.table.rhash(&c.globals, g)
        Cache { dir }
        check(text, self.options(options))
        CheckOptions { cache, ..options }
        ConShared | NameTaken | ModuleNamed | Standing | Brought | HeaderBrings | Named
        context(&brings),
        context(&brings),
        context(&brings_not),
        context(&brings_not),
        for (text, written) in [(&by_x, ""), (&by_none, "{a = z} ")] {
        for e in &d.errors {
        for i in 1..=3000 {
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
        format!("{B}abbrev g : B → B\ng x = {g}\n\n{f}\n\nabbrev u : Id B (f t) t\nu = refl\n")
        format!("{B}abbrev k : B → B\nk x = {k}\n\nabbrev h : (y : B) → Id B (k y) y\nh y = ?\n")
        format!("{B}abbrev k : {a} → Id B a t → B\nk {l} = t\n\nabbrev w : B\nw = k refl\n")
        format!("{B}abbrev P : B → Type 0\nP x = {p}\n\nabbrev m : {{a : B}} → P a → B\nm z = t\n")
        format!("{B}data D : Type 0 where\n  c : {a} → Id B a t → D\n\nabbrev w : D\nw = c refl\n")
        format!("{B}mod _ (x : B) (p : Id ({blank} x) x x) where\n  abbrev f : B\n  f = x\n")
        format!("{B}mod _ (x y : B) (p : Id B {p}) where\n  abbrev f : Id B x y\n  f = p\n")
        format!("{B}{c}abbrev k : {ty} → B\nk y = t\n\nabbrev b : B\nb = t\n\nruleset S = {set}\n")
        goal(&brings_not),
        Iface => item() || c.globals.lookup_data(name).is_some(),
        judged(
        judged(
        k.goals[0].context_text()
        k.goals[0].context_text()
        k.goals[0].goal_text()
        let (_, g) = rows_of(&c).find(|(n, _)| &**n == name).expect(name);
        let (brings, brings_not) = (text(line, hint), text("", hint));
        let (by_x, by_none) = (text("Tg n", head, arguments), text("N", head, arguments));
        let (declares, declares_not) = (text(above, "two"), text("", "two"));
        let (iface_hash, body_hash) = (c.globals.iface_hash(id), c.globals.body_hash(id));
        let (kind, signature, status) = (d.kind.name(), d.signature.name(), d.status.name());
        let (primed, plain) = (context(&brings), context(&brings_not));
        let (rec, reads) = (Recorder::enabled(), names.into_iter().map(read).collect());
        let (warm, fresh) = (cache.check_under(text, low.clone()), check(text, low));
        let (warm, fresh) = (check(cache.options(with_holes())), check(with_holes()));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.dir);
        let _ = writeln!(
        let _ = writeln!(
        let _ = writeln!(s, "{} {hash:?}", r.name);
        let _ = writeln!(s, "{} {hash:?}", x.sorts[0].name);
        let _ = writeln!(s, "{} {iface_hash:?} {body_hash:?}", d.name);
        let all: Vec<_> = (recorded.reads.iter().map(|r| (r.kind, &*r.name))).collect();
        let asked = format!("in a pattern: {hint}");
        let auxiliary: Vec<_> = (d.auxiliary.iter())
        let c = check(text, with_holes());
        let c = check(text, with_holes());
        let c = check(text, with_holes());
        let c = check(text, with_holes());
        let c = check(text, with_holes());
        let c = check(text, with_holes());
        let c = check(text, with_holes());
        let cache = Cache::new(tag);
        let cache = Some(antt_elab::session::Cache {
        let dir =
        let g = antt_elab::ast::GlobalId(i as u32);
        let g = c.decls.iter().find(|d| d.name == "g").expect("g");
        let h = c.decls.iter().find(|d| d.name == "h").expect("h");
        let hash = c.globals.data_hash(x.id).expect("held");
        let hash = c.globals.record_hash(r.id).expect("held");
        let id = c.globals.lookup(&d.name).expect("held");
        let k = c.decls.iter().find(|d| d.name == "k").expect("k");
        let k = c.decls.iter().find(|d| d.name == "k").expect("k");
        let k = c.decls.iter().find(|d| d.name == "k").expect("k");
        let k = c.decls.iter().find(|d| d.name == "k").expect("k");
        let many = String::from_iter((1..70).map(|k| format!("f{k} : B\nf{k} = t\n\n")));
        let mut low = with_holes();
        let mut s = text(ty, "(k, b)");
        let names = String::from_iter((0..70).map(|k| format!(" f{k}")));
        let now = is_there(&b, kind, name);
        let obligations: Vec<_> = (d.obligations.iter())
        let primed = context(&declares);
        let read = |name: String| Read::of(ItemRef::Def(id(&format!("@{{{name}}}"))), kind);
        let reads = rec.seal(&["incr.Blocks.@{u}".into()], &checked.table, g);
        let says = format!("stale-header-brings {asked}");
        let tag = format!("gone-{kind:?}");
        let warns = (k.notes.iter()).any(|(_, said)| antt_elab::report::is_a_warning(said));
        low.limits.max_steps = max_steps;
        mid(first);
        mid(second);
        natives,
        None,
        None,
        other => other.word().to_string(),
        pair(
        pair(
        pair(
        pair(&format!("{head}-back"), (&by_none, &by_x), "g", says, &[]);
        pair(head, (&by_x, &by_none), "g", says, &[]);
        panic!("{tag}: {group} records no {kind:?} read of {name}: {all:?}")
        RecordUse::NotInstalled {
        refused(&fresh),
        refuses,
        s
        s.push_str("\nruleset T = (b)\n\nruleset S0 = (S, T)\n");
        says,
        says,
        says,
        says,
        says,
        says,
        says,
        says,
        Scope => rows_of(c).any(|(n, _)| &*n == name),
        self.check_under(text, with_holes())
        shared,
        shared,
        Some(false),
        Some(true),
        some_refused |= !refused(&fresh).is_empty();
        some_refused,
        std::fs::create_dir_all(library.join(folder)).expect("a directory");
        text("", "B"),
        text("(A : Type 0)", "A ", "N "),
        text("abbrev P : B → Type 0\nP x = B\n\n", "P t"),
        text("{A : Type 0}", "", ""),
        texts,
        Vec::from_iter(reads.iter().map(|r| r.kind))
        write(
        | RestsOn | Instances | BeginsAPath => {
        |f: &str| format!("{B}{f} 6 ◌+◌\n◌+◌ : B → B → B\nx + y = x\n\nu : B\nu = t + t + t\n");
        }
        }
        }
        }
        } => format!("{} {name}", d.record.word()),
        });
    (0..c.table.len()).map(|i| {
    (before, after): Texts,
    (kind, name): (ReadKind, &str),
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (`one` is mentioned throughout, behind its qualifier; a variable `one` that the clause does not bind is in the context beside it)
    // (a block's line is in the key of each definition under it, and what stands between is not)
    // (A renamed variable moves the record's own hash too, since the cache's hashes cover bound names, and the record's row
    // (a written `o` hides the block's from `simp`, and the name of a field that is passed over does not)
    // (in one order, which no line decides)
    // (it names nothing of its module: such a name would bring the module's into the key)
    // (the module's own stand as it declares them, and `search` takes the first that fits)
    // (with one of them not read, the others are listed)
    // A declaration above that is NOT admitted answers the same question, and nothing else can tell that it has come: the
    // is judged first. The field's row is stale by itself.)
    // kernel has no item of its name, before or after. (The other way round is not tried: the first text must have no errors.)
    ] {
    ] {
    ] {
    ];
    ];
    ];
    ];
    a_read(
    a_read(
    a_read(
    a_read(
    a_read(
    a_read(
    a_read(
    a_read(
    a_read(
    a_read("data-head", texts, "u", (Iface, "incr.Blocks.Box"));
    a_read("record-head", texts, "u", (Iface, "incr.Blocks.Rec"));
    a_read("row-name-alone", texts, "w", (Scope, "incr.Blocks.R.f"));
    assert!(
    assert!(
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{tag}: {:?}", c.stopped);
    assert!(g.def(id("u.@unfolding")).expect("there").trace.reads.len() < 10);
    assert!(recorded.admitted, "{tag}: {group} is not admitted");
    assert!(second, "{tag}: the read still holds in the second text");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(context(&brings), "two : ℕ\np : Path ℕ two two");
    assert_eq!(context(&brings), context(&brings_not));
    assert_eq!(goal(&brings), "Q (elim w as (λ x. ℕ) [ mk Prim' b ↦ b ])");
    assert_eq!(listed(ReadKind::Body, vec!["u".into()]), [Entails]);
    assert_eq!(listed(ReadKind::Interface, some), [Iface; 71]);
    assert_eq!(of_symbols.count(), 1);
    assert_eq!(plain, key("key-again", "Blocks", with_holes()));
    assert_eq!(refused(&cache.check(&text)), [""; 0]);
    assert_eq!(refused(&cache.check(text)), [""; 0]);
    assert_eq!(refused(&first), [""; 0], "{tag}: the first text has errors");
    assert_eq!(said(&warm, "h"), "no-match");
    assert_eq!(told(&warm, &text), told(&fresh, &text));
    assert_eq!(warm, fresh, "{tag}: over the cache against with no cache");
    assert_ne!(hash(first), hash(second), "{tag}: the hash of {name}");
    assert_ne!(plain, key("key-module", "Cands", with_holes()));
    assert_ne!(plain, key("key-natives", "Blocks", with_nat));
    BeginsAPath, Body, Brought, ConShared, Entails, HeaderBrings, Iface, Instances, ModuleNamed,
    c
    CheckOptions {
    common::lay_project(library, project);
    dir: PathBuf,
    first_stale_read(std::slice::from_ref(read), &find, &c.table, &c.globals).is_some()
    fn check(&self, text: &str) -> Checked {
    fn check_under(&self, text: &str, options: CheckOptions) -> Checked {
    fn drop(&mut self) {
    fn new(tag: &str) -> Cache {
    fn options(&self, options: CheckOptions) -> CheckOptions {
    for (group, says) in says {
    for (head, arguments, says) in [
    for (tag, above) in [
    for (tag, first, second) in [("library-goes", low, ""), ("library-comes", "", low)] {
    for (tag, line, hint) in [
    for (text, shows) in [(&implicit, "Box z"), (&explicit, "Box N z")] {
    for (text, shows) in [(&two, "`g a 0`"), (&three, "`g a z`")] {
    for (text, warned) in [(&bit, false), (&nat, true)] {
    for d in &c.decls {
    for d in c.globals.defs().iter().flatten().filter(|d| own(&d.name)) {
    for folder in ["src", "low"] {
    for kind in [Scope, Iface, Body] {
    for max_steps in [250, 1000, 4000, 16000] {
    for r in c
    for x in c
    group: &str,
    if let Some(there) = there {
    judged(
    judged(
    judged(
    judged(
    judged(tag, texts, group, read, Some(true));
    key.expect("the module has a pack")
    let (a, b) = (first.check(before), second.check(after));
    let (base, defs) = ("from incr.Base use ℕ\n", "from incr.Defs use double\n");
    let (before, after) = (
    let (before, after) = (determined("Id B x t"), determined("Id B t x"));
    let (before, after) = (format!("{base}{defs}{u}"), format!("{defs}{base}{u}"));
    let (before, after) = (format!("{B}{p}{q}{u}"), format!("{B}{q}{p}{u}"));
    let (before, after) = (format!("{}{inj}", n("N → N")), n("N → N → N"));
    let (before, after) = (goal("x"), goal("t"));
    let (before, after) = (hub("B"), hub("B → B"));
    let (before, after) = (order("suc", "flip"), order("flip", "suc"));
    let (before, after) = (records("", "") + far, records("", "  b : B\n") + far);
    let (before, after) = (records("", "") + near, records("  h : B\n", "") + near);
    let (before, after) = (text("{a : B}"), text("(a : B)"));
    let (before, after) = (ty("abbrev k : B\nk = t"), ty("abbrev k : B → B\nk x = x"));
    let (bit, nat) = (text("Bit"), text("ℕ"));
    let (brings, brings_not) = (text("from incr.Base use two as Prim\n"), text(""));
    let (brings, brings_not) = (text("from incr.Base use two as Prim\n"), text(""));
    let (brings, brings_not) = (text("ℕ, Path, two", "p"), text("ℕ, Path", "p"));
    let (brings, brings_not) = (text("ℕ, Path, two", "{two} p"), text("ℕ, Path", "{two} p"));
    let (brings, brings_not) = (under("ℕ, Path, one"), under("ℕ, Path"));
    let (fg, gf) = (fields("  f : B\n  g : B"), fields("  g : B\n  f : B"));
    let (first, second) = (Cache::new(tag), Cache::new(&after_tag));
    let (implicit, explicit) = (
    let (made, second) = (is_stale_in(read, &a), is_stale_in(read, &b));
    let (opens, shut) = (text("unfolding g\n", ""), text("", ""));
    let (p, q) = ("abbrev p : B\np = t\n\n", "abbrev q : B\nq = t\n\n");
    let (two, three) = (text(""), text("  o : N\n"));
    let (warm, fresh) = (cache.check(after), check(after, with_holes()));
    let (warm, fresh) = (cache.check_under(&text, without()), check(&text, without()));
    let (warm, fresh) = (told(&warm, after), told(&fresh, after));
    let above = "mod _ (j : B) where\n  abbrev other : B\n  other = j\n\n";
    let after = format!("{B}{}{}{}{x}", d("c"), d("d"), d("a"));
    let after = format!("{B}{}{}{}{}{c}", d("b"), d("a"), d("e"), d("d"));
    let after = text("", "B");
    let after = text("abbrev Dsc {ℓ} : Type ℓ → Type (ℓ + 1)\nDsc A = A → Type ℓ");
    let after = text("abbrev twice : B → B → B\ntwice x y = idB (idB x)");
    let after = text("t", "abbrev f : B → B\nf x = g x");
    let after = text("x", "abbrev f : B → B → B\nf x y = g x");
    let after = text("{A : Type 0} {u : Unit}", "i = 0 ↦ a | i = 1 ↦ b");
    let after = text("{A : Type 0}", "i = 0 ↦ b | i = 1 ↦ a");
    let after_tag = format!("{tag}-after");
    let before = format!("{B}{}{}{c}{}{}", d("a"), d("b"), d("d"), d("e"));
    let before = format!("{B}{}{}{x}{}", d("a"), d("c"), d("d"));
    let before = text("abbrev Dsc {ℓ} : Type ℓ → Type ℓ\nDsc A = A → A");
    let before = text("abbrev twice : B → B\ntwice x = idB (idB x)");
    let before = text("x", "abbrev f : B → B\nf x = g x");
    let before = text("{A : Type 0}", "i = 0 ↦ a | i = 1 ↦ b");
    let before = text(p, "P t");
    let beside = text("unfolding g\n", "v : B\nv = t\n\n");
    let block = |above: &str| {
    let block = |l: &str, u: &str| {
    let by_name: antt_elab::hash::Map<_, _> = rows_of(c).collect();
    let c = "abbrev c : Id B a b\nc = refl\n\n";
    let c = "data C : Type 0 where\n  s : C\n\n";
    let c = "data C : Type 0 where\n  s : C\n\n";
    let c = check_path(&file(), text, options);
    let c = check_path(&path, text, cache.options(options));
    let cache = Cache::new("holes");
    let cache = Cache::new("limits");
    let cache = Cache::new(tag);
    let cache = Cache::new(tag);
    let check = |options| check_path(&library.join("src/Top.antt"), top, options);
    let checked = Cache::new("entails-count").check(&opens);
    let con = |a: &str| {
    let con = |x: &str| {
    let context = |e: &str| {
    let context = |text: &str| {
    let context = |text: &str| {
    let d = c.decls.iter().find(|d| d.name == group).expect(group);
    let d = |n: &str| format!("abbrev {n} : B\n{n} = t\n\n");
    let data = |l: &str| {
    let data = |mk: &str, wmk: &str| {
    let data = |more: &str| {
    let data = |x: &str| format!("{B}{c}data D : Type 0 where\n  d : {x} → D\n");
    let deep = |ty: &str| {
    let def = |a: &str, l: &str| {
    let determined = |p: &str| {
    let f = "mod _ (x : B) where\n  abbrev f : B\n  f = x\n";
    let far = "mod _ (o : Out) where\n  open o.m.a use f\n\n  abbrev g : B\n  g = f\n";
    let fields = |fs: &str| format!("{B}record R : Type 0 where\n{fs}\n");
    let find = |n: &str| by_name.get(n).copied();
    let first = cache.check(before);
    let g = &checked.globals;
    let g1 = |wmk: &str| format!("{}abbrev g1 : W t → B\ng1 wa = t\n", data("{n : B}", wmk));
    let g2 = |mk: &str, at: &str| {
    let goal = |k: &str| {
    let goal = |text: &str| {
    let guard = Cache::new("library");
    let hash = |text: &str| {
    let held = |first: &str, second: &str| {
    let how = |p: &str| {
    let hub = |f: &str| {
    let id = |name: &str| g.lookup(&format!("incr.Blocks.{name}")).expect("there");
    let inj = "abbrev inj : (a b : N) → Id N (s a) (s b) → Id N a b\ninj a b refl = refl\n";
    let item = || c.globals.lookup(name).is_some();
    let k =
    let kept = [("D", "installed"), ("R", "installed")];
    let key = u.unwrap_or_else(|| panic!("{tag}: no group u")).key;
    let key = |tag, module, options| key_of_u(tag, module, text, options);
    let level = |l: &str| format!("abbrev idf {{{l}}} : (A : Type {l}) → A → A\nidf A x = x\n");
    let library = &guard.dir;
    let line = |l: &str| format!("{B}f : B\nf = t\n\ng : B\ng = t\n\nu : B\n{l}u = f\n");
    let listed = |kind, names: Vec<String>| {
    let local = |p: &str| {
    let low = "from low.Low use L\n\n";
    let marked = |m: &str| format!("{B}{m}f : B\nf = t\n\nabbrev u : B\nu = t\n\nv : B\nv = f\n");
    let marked = |p: &str| format!("pub {B}abbrev {p}f : B\nf = t\n\nabbrev u : B\nu = f\n");
    let mid = |import: &str| {
    let mut rows: Vec<String> = rows_of(c)
    let mut s = String::new();
    let mut some_refused = false;
    let n = |s: &str| format!("data N : Type 0 where\n  z : N\n  s : {s}\n\n");
    let named = |a: &str| {
    let named = |a: &str| {
    let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL).select("nat");
    let natives = natives.expect("nat is offered");
    let near = "mod _ (i : In) where\n  open i use f\n\n  abbrev g : B\n  g = f\n";
    let normal = |e: &str| format!("{D}abbrev k : D\nk = c\n\n{e}abbrev h : Id D k k\nh = ?\n");
    let noted = |e: &str| format!("{D}{e}abbrev found : D\nfound = search (D.c)\n");
    let of_symbols = (u.expect("u").reads.iter()).filter(|r| r.name.contains("@{"));
    let order = |a: &str, b: &str| {
    let own = |n: &str| n.starts_with(&prefix);
    let p = "abbrev P : B → Type 0\nP x = B\n\n";
    let path = file().with_file_name(format!("{module}.antt"));
    let path = |e: &str| {
    let pattern = |e: &str| format!("{B}{D}{e}abbrev f : D → B\nf c = t\n");
    let plain = key("key-plain", "Blocks", with_holes());
    let plain = text("B", "(k, b)");
    let prefix = format!("{}.", c.module.as_deref().expect("a module"));
    let primed = |x: &str| format!("{B}{x}abbrev h : {{B : Type 0}} → B → B\nh x = ?\n");
    let project = r#"{ "name": "parts", "mounts": { "low": "low" } }"#;
    let read = (recorded.reads.iter()).find(|r| r.kind == kind && &*r.name == name);
    let read = read.unwrap_or_else(|| {
    let record = |l: &str| {
    let record = |more: &str| {
    let record = |x: &str| format!("{B}{c}record R : Type 0 where\n  f : {x}\n");
    let recorded = a.group_records.iter().find(|g| g.name == group);
    let recorded = recorded.unwrap_or_else(|| panic!("{tag}: no group {group}"));
    let records = |inner: &str, mid: &str| {
    let s = |s: &str, b: &str| {
    let says = "stale-body incr.Blocks.K";
    let says = "stale-body incr.Blocks.T";
    let says = "stale-body incr.Blocks.W";
    let says = "stale-header-brings a name: Prim";
    let says = "stale-header-brings in a pattern: one";
    let says = "stale-header-brings in a pattern: Prim";
    let says = "stale-header-brings in a pattern: two";
    let says = "stale-instances ";
    let says = "stale-interface incr.Blocks.D";
    let says = "stale-interface incr.Blocks.N";
    let says = "stale-scope incr.Blocks.Box";
    let says = "stale-scope incr.Blocks.f";
    let says = "stale-scope incr.Blocks.k";
    let says = [
    let says = [
    let says = [
    let says = [
    let says = [("B", "installed"), ("h", "no-match")];
    let says = [("f", "no-match"), ("v", "stale-scope incr.Blocks.f")];
    let says = [("u", "no-match"), ("v", "installed")];
    let says = [("u", "no-match"), ("v", "no-match")];
    let says = [("◌+◌", "no-match"), ("u", "no-match")];
    let shared = "stale-con-shared incr.Blocks.D incr.Blocks.c";
    let some = (0..70).filter(|k| *k != 5).map(|k| format!("f{k}"));
    let some = some.chain(["all".into(), "g".into()]).collect();
    let stale = |a: &str, b: &str| format!("stale-standing incr.Blocks.{a} incr.Blocks.{b}");
    let tele = |x: &str| format!("{B}mod _ (x : {x}) where\n  abbrev f : B\n  f = x\n");
    let text =
    let text = "abbrev u : Type 1\nu = Type 0\n";
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev add : N → N → N\nadd z n = n\nadd (s m) n = s (add m n)\n\nabbrev mul : N → N → N\nmul z n = z\nmul (s m) n = add n (mul m n)\n\nabbrev four : N\nfour = s (s (s (s z)))\n\nabbrev u : {x : N} → Id N x (mul four (mul four four)) → Id N (mul (mul four four) four) x\nu refl = refl\n";
    let text = format!("{B}abbrev h : B\nh = ?\n\nabbrev u : B\nu = h\n");
    let text = |a: &str| {
    let text = |b: &str| {
    let text = |blank: &str| {
    let text = |body: &str, other: &str| {
    let text = |body: &str| {
    let text = |dsc: &str| {
    let text = |e: &str| format!("{B}{D}{e}abbrev u : B\nu = let x = c in t\n");
    let text = |g: &str, f: &str| {
    let text = |gap: &str| format!("{B}h : B\nh ={gap}?\n");
    let text = |header: &str, hint: &str| {
    let text = |header: &str| {
    let text = |header: &str| {
    let text = |instance: &str| {
    let text = |k: &str| {
    let text = |l: &str| format!("{B}mod _ {{{l}}} where\n  abbrev f : B\n  f = t\n");
    let text = |leaves: &str, clause: &str| {
    let text = |line: &str, more: &str| {
    let text = |n: &str| {
    let text = |p: &str, ty: &str| format!("{B}{p}abbrev h : (Base : B) → {ty}\nh Base = ?\n");
    let text = |p: &str, ty: &str| format!("{B}{p}abbrev h : {ty}\nh = ?\n");
    let text = |parameter: &str, in_box: &str, in_t: &str| {
    let text = |pattern: &str| {
    let text = |t: &str| format!("from incr.Base use ℕ, Bit\n\nabbrev T : Type 0\nT = {t}\n\n{k}");
    let text = |third: &str| {
    let text = |twice: &str| {
    let text = |ty: &str, ends: &str| {
    let text = |ty: &str, set: &str| {
    let text = |w: &str, head: &str, arguments: &str| {
    let text = |w: &str| {
    let texts = (&*data(""), &*data("  empty : Box A\n"));
    let texts = (&*line("unfolding f\n"), &*line("unfolding f g\n"));
    let texts = (&*marked("abbrev "), &*marked(""));
    let texts = (&*named("a"), &*named("b"));
    let texts = (&*record(""), &*record("  more : A\n"));
    let texts = (&*text("(n : B)"), &*text("{n : B}"));
    let texts = (&*text("d"), &*text("d ⦃o⦄"));
    let texts = (&*text("t", "t"), &*text("s", "t"));
    let texts = (&*text("ℓ"), &*text("κ"));
    let top = "from parts.Mid use M\n\nabbrev pub h : (low : M) → Id M low low\nh low = ?\n";
    let ty = |k: &str| format!("{B}{k}\n\nabbrev u : B\nu = k\n");
    let ty = |x: &str| format!("{B}{c}abbrev k : {x} → B\nk y = t\n");
    let u = "\nabbrev u : ℕ → ℕ\nu = double\n";
    let u = "abbrev u : Id B p q\nu = refl\n";
    let u = c.group_records.iter().find(|g| g.name == "u");
    let u = checked.group_records.iter().find(|g| g.name == "u");
    let under = |leaves: &str| {
    let with_errors = c.decls.iter().filter(|d| !d.errors.is_empty());
    let with_nat = CheckOptions {
    let without = || CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
    let write = |name: &str, text: &str| common::write(library.join(name), text).expect("a file");
    let x = "abbrev x : Id B a c\nx = refl\n\n";
    match &d.record {
    match kind {
    NameTaken, Named, RestsOn, Scope, Standing,
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair(
    pair("block-field", texts, "f", "no-match", &["f"]);
    pair("block-levels", texts, "f", "no-match", &[]);
    pair("candidates", (&text(""), &text(E)), "u", "no-match", &["u"]);
    pair("computed", (&text("N"), &text("N → N")), "g", says, &[]);
    pair("constructor", (&con("X"), &con("Y")), "u", "no-match", &[]);
    pair("entails-beside", (&opens, &beside), "u", "installed", &[]);
    pair("goal-normal", (&normal(""), &normal(E)), "h", shared, &[]);
    pair("listed", (&text("R"), &text("N")), "g", says, &[]);
    pair("listed-back", (&text("N"), &text("R")), "g", says, &[]);
    pair("numeral", (&two, &three), "h", says, &[]);
    pair("numeral-back", (&three, &two), "h", says, &[]);
    pair("order", (&before, &after), "u", &stale("p", "q"), &[]);
    pair("order-back", (&before, &after), "x", &stale("a", "c"), &[]);
    pair("order-last", (&before, &after), "c", &stale("a", "b"), &[]);
    pair("pattern", (&pattern(""), &pattern(E)), "f", "no-match", &[]);
    pair("prim-comes", (&brings_not, &brings), "k", says, &[]);
    pair("prim-goes", (&brings, &brings_not), "k", says, &[]);
    pair("prim-shown-comes", (&brings_not, &brings), "k", says, &[]);
    pair("prim-shown-goes", (&brings, &brings_not), "k", says, &[]);
    pair("print", (&text(""), &text("instance ")), "g", says, &[]);
    pair("pub", (&marked(""), &marked("pub ")), "f", "no-match", &[]);
    pair("rewrite", (&text("B2"), &text("B")), "u", says, &["u"]);
    pair("row-name", texts, "w", "stale-scope incr.Blocks.R", &["w"]);
    pair("telescope", (&implicit, &explicit), "g", says, &[]);
    pair("telescope-back", (&explicit, &implicit), "g", says, &[]);
    pair("unfolding", texts, "u", "no-match", &[]);
    pair("use-lines", (&before, &after), "u", "installed", &[]);
    pair(&format!("{tag}-back"), (&nat, &bit), "k", says, &[]);
    pair(tag, (&bit, &nat), "k", says, &[]);
    pairs(
    pairs(
    pairs("abbrev", texts, &says, &[]);
    pairs("data-level", (&data("0"), &data("1")), &says, &[]);
    pairs("entails", (&opens, &shut), &says, &["u"]);
    pairs("fixity", (&text("infixl"), &text("infixr")), &says, &[]);
    pairs("form-falls", texts, &[], &["D", "R"]);
    pairs("form-kept", (&text("t", "t"), &text("t", "s")), &kept, &[]);
    pairs("record-level", (&record("0"), &record("1")), &says, &[]);
    pairs("sealed-body", (&text("t"), &text("k s")), &says, &[]);
    pairs("text", (&text(" "), &text("    ")), &says, &[]);
    pairs(tag, texts, &[(group, says)], refuses);
    Path::new(env!("CARGO_MANIFEST_DIR"))
    rows.sort();
    rows_differ(
    rows_differ(
    rows_differ(
    rows_differ(
    rows_differ(
    rows_differ(
    rows_differ(
    rows_differ(
    rows_differ(
    rows_differ("a definition's type", (&ty("B"), &ty("C")), "incr.Blocks.k");
    rows_differ("a field's place", (&fg, &gf), "incr.Blocks.R.f");
    rows_differ("a mark", (&plain, &text("B", "(← k, b)")), "incr.Blocks.S");
    s + &rows.join("\n")
    tag: &str,
    the_abbreviation_is_a_body_read(
    the_abbreviation_is_a_body_read("like-a-constructor-flat-elim", k);
    there: Option<bool>,
    use antt_elab::incr::Recorder;
    use antt_terms::globals::ItemRef;
    use antt_terms::trace::{Read, ReadKind, Trace};
    with_errors.map(|d| &*d.name).collect()
    write("low/Low.antt", "pub data L : Type 0 where\n  l : L\n");
    write("src/Top.antt", top);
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
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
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
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! inputs of a declaration group's cache key and the eight sources of recorded reads,
//! numbered as at the head of antt-elab's `incr/mod.rs`. `incremental_oracle.rs` edits at random, where a
//! second part often hides a broken one. A case here says which part acts, or judges one read by itself.
//! The per-declaration reuse rule, one part at a time:
/// 3,000 others, each of which also lists one set `T` that does not change: the members' hashes are worked out by a
/// [`judged`] of something that is still there.
/// [`pairs`] with one group.
/// [`RecordUse::word`], and after a word that begins "stale-" the name of the read.
/// `Dsc ?A` and `Dsc B` and never asks for the type of `Dsc`. The kernel, admitting `u`, compares the two argument by
/// `N.ap_s`; admitting a type with a path constructor unfolds `F`; normalizing a goal unfolds `k`.
/// A `ruleset`'s row: its list, its order, a mark, a member's type. And the same of a set that it reaches only through
/// a constructor.
/// A data type or a record with an `unfold … in` is installed with its constant, and falls with the body that the form looks into.
/// A directory of one case's own, removed when dropped. (`check_path` records reads only with a cache.)
/// A hole lists the fields of a variable whose type names a record, so it goes by the body of that name.
/// A listed field's type is shown computed, so the hole goes by the bodies that it computes with.
/// A print that leaves an instance argument out is read back among the instances in scope, though the declaration looks none up.
/// A warning names the nearest constructor that has no explicit field, so it reads the row of each.
/// admitted with a note that shows a side of `Law g`, which holds `z`. It names neither `N` nor a constructor of `N`, and
/// admitted: the interface read is stale because the item is gone.)
/// after a printed item (`incr.Blocks.P`) and one primed (`incr.Blocks.B'`). (Source 7: the next test.)
/// among what the header brings.
/// an index. The kernel gives the constructor one type in both texts: only its row differs.
/// An operator's declared fixity: its line is not part of the group's text, so the key hashes it as well.
/// and is read off the head's row. `g` never names `Box`: the normal form of its goal shows it. `Box`'s first
/// antt-elab's `a_printed_constructor_is_a_read_of_its_declaration` holds the printing's own.) `h` is a λ and has no clause: a clause's variable
/// argument at that type. (The case "admission" above cannot show this alone: another task there lists the same read.)
/// Asserts: `before` has no errors; a check of `after` over the cache it left (the warm check) tells what
/// Asserts: `group`, admitted in the first text, records a read of `name` of that kind; the read holds
/// Asserts: neither text has an error, and the row `name` has another hash in the second than in the first.
/// binds a variable in `k`, the text of a declaration `k`. When `T` comes to stand for `ℕ`, which has a constructor `suc`, or no longer does, the record
/// constructors' names, and by the body of each abbreviation that the type stands behind. The header brings two types and no constructor, so `suc`
/// could, and its text does not tell it: `a` is written. The texts and kernel types of `f` and `bx` are the same in both. `g` binds no
/// Editing an opaque definition's body keeps the cached results of the declarations that only mention it and invalidates
/// either way, so the group has no read of it, and what is told is what a check with no cache tells.
/// Elaboration unfolds `P`, to see whether it determines `{a}`; admitting what the compiler of matches built reads the type of the generated
/// elaborator looks up `Mid` for `.a`; the kernel, asked for the type of the opened value, looks up `In`.
/// Every constructor that the written name `c` could mean (its candidates), not the first alone: with
/// extension elaborates alike with it and without. So the keys themselves are compared.
/// import's exports stay as they are, and its goal shows a binder `low`, spelled like that library. The binder keeps its name
/// in a path, it reads what `◌≡◌` is. (Nothing determines `{u : Unit}`, so the second `◌≡◌` is not
/// In the row named, the two texts of a case differ only in what the tag names.
/// In the texts of a declaration that binds a variable of some spelling, the item that the header brings under that spelling gives way, not the variable.
/// inside it, and nothing else in `u` reads the type of `twice`.
/// its row from the type of `r`. The kernel gives `f` one type in both texts: only the row differs.
/// Likewise a qualifier's name.
/// looks at the row of the data type that it stands at, which would be found stale first.
/// loop (`Table::rhash`), so the depth costs no stack. (By recursion this test overflowed it.)
/// made anew. (The kernel's trace of `h` reads `N`'s declaration too, so this case does not tell whose read it is:
/// name and meets by unfolding `f`.
/// neither `Box` nor `Rec`, and reads only that type of them.
/// never names. `g1` meets `wmk` through the sort that it splits on, `g2` meets `mk` through a value in
/// of `k` is not used, and the warning comes or goes.
/// of `k`'s λ takes the hint `two` from the Π of `T`, which another declaration writes, and nothing that is printed mentions `Base`'s `two`.
/// of antt that does not list it installs the stale record of `k`.
/// one with no cache tells, with errors in `refuses` alone; [`said`] gives each group of `says` its word.
/// parameter goes from implicit to explicit. The kernel's items are the same, `T`'s body too; the goal's text is not.
/// prelude's, which then stands behind `package.`. The read has a name of its own, since the word itself is always
/// record of `k` has a body read of `T` from elsewhere too.)
/// records is one module's, so a group is never looked up among another module's. And a text that names nothing of an
/// So where the clause writes the variable, the goal is printed alike whether or not the header brings the spelling. A variable that
/// So whether the header brings the spelling of its hint is a read of a declaration that shows one. Here the `_`
/// Source 1. The hash of a name's row holds its type and its implicit arguments, for a definition and for
/// Source 3 by itself: what only the ADMISSION of a definition went through. Elaborating `u` solves `{A}` from
/// Source 4, a declaration that the rewrite form's search reads itself: it meets `c` by unfolding `k`, and
/// Source 4, a definition whose type and body the elaborator reads itself: to see that a constructor ends
/// Source 4, a table row reached from a kernel id: scoping does not resolve `.f`; the elaborator finds
/// Source 4, the rows behind an answer of the clause compiler's directory: a constructor that the group
/// Source 4: `rw`'s search unfolds the definitions that it meets in the goal. `u` names `thrice`; the search meets `twice`
/// Source 5 again: a report shows a closed term of `N` in digits while `N` is shaped like the natural numbers. `h` is
/// Source 5: a report prints `c` by its name alone while no other data type has a constructor so named.
/// Source 6: a goal shows no bound variable under the name of an item in view. So the display asks
/// Source 8 again, both ways: whether a line brings an item under the word `Prim` is a read of a declaration that shows a whole name of the
/// Source 8 once more, both ways: it is also a read of a declaration that binds the word `Prim` and shows a pattern's variable whose hint is that
/// Source 8, both ways: a binder which nobody named is shown under no spelling that the header brings, whether or not what is printed mentions the item.
/// Sources 2 and 3, the kernel's traces: the type of `f`, and the body of `g`, which `u` does not
/// Sources 2 and 3: conversion compares two applications of one head argument by argument, at the head's TYPE. `u` names
/// Sources 2 and 3: four kernel tasks whose trace is taken, each with a read that no other makes.
/// Sources 2 and 4: an `open` gives the kernel nothing to admit, so all its reads come from elaboration. The
/// takes its fields' types to see where the equation's left side can stand. `u` names neither `c` nor `D`.
/// that it reads unfolds `W`. With `W n = Tg n` the type of `x` determines `a`, which is left out. With `W n = N` only that of `tg`
/// The `mod _` blocks around it: the parameters, which one another's type uses, how many stand above.
/// The elaborator's table rows, one to a declared name, each under the name a recorded read finds it by.
/// The group's own text, white space too: a recorded report places a goal by its offset in that text.
/// The kernel's reads of a data declaration and of a record, which `u` does not name. Installed on
/// The key of the group `u` of `text`, checked as the module `module` of the `incr` fixture library.
/// The level parameters of the blocks around it, by name: they lead its own, and its text does not hold them.
/// The marks and the names on an `unfolding` line are part of a declaration's cache key (spec §4.14).
/// The module's name, and the native extensions that the run allows. No run shows what either is there for. A pack of
/// The read is the one that the question about a pattern always lists.
/// The read of their order turns the record down: the key of `u` is as it was.
/// The same of the positions that determine an implicit argument, or the parameter of a constructor's type, exactly. `g` never names `f`, `k` or `bx`, and nothing
/// the signature binds and the clause does not write is not in scope at the hole, where the spelling means the header's item: it is primed.
/// the stale record of `k`. (A clause's variable would not tell: in `k suc = suc` at `T → T`, and in `k (box suc) = box suc` at a field of type `T`, the
/// The step limit: what was admitted under the default one is not taken for admitted under a lower one.
/// The text of a block's telescope: `?0 x` is read as a blank and `_ x` is refused, and the two have one tree.
/// The two texts of a case.
/// The variable of a case of an `elim` of a scrutinee whose patterns are flat. In this text too the warning's read of the body of `T` is the only one: a build
/// The variable of a λ's tuple pattern. In this text the warning's read of the body of `T` is the only one: a build of antt that does not list it installs
/// The warning of a pattern's variable that is spelled like a constructor of the type that it stands at goes by that type's
/// there and is stale in the second text, for which [`is_there`] gives `there` (`None`: not asked).
/// those of the declarations that unfold it (spec §4.14).
/// trust, the old `u` would be an item that the kernel refuses. (`k` and `r` name them: source 1.)
/// two, a `c` whose type is not known is refused. In a term and in a pattern.
/// unfolds no function by cases on `N`. When `N` gains or loses a constructor its record is not used, and the note is
/// variable of its own: one at `W z` would read the body of `W`. Its hole has two goals, so their prints are not read back: a reading would read that body too.
/// was done about its record; the hashes of the module's kernel items; the hashes of its table rows.
/// What a check tells: each declaration's report, except what it cost (steps, memory, counters) and what
/// What was source 7, both ways: a library comes into view, or leaves it, through an import's own imports. `Top`'s text and its
/// Where [`check`] checks a text: as module `Blocks` of the `incr` fixture library.
/// Whether `read`, by itself, no longer reads the same in the session of `c`.
/// Whether holes are allowed: only under the option is `h`, which has a hole, admitted on its type alone.
/// Whether the header brings the spelling is a read either way, so the record is not used again when the line comes or goes.
/// Whether the session of `c` has what a read of this kind looks up by `name`: a row, or a kernel item.
/// Which positions of a head are implicit, and how each is determined, tells in how an application of it is printed,
/// Who unfolds a definition with a long `unfolding` line has one read for all that the line opens, at any depth. The definition itself has them one by one.
/// word. The variable keeps the name while the word is the prelude's qualifier alone, and is primed where a line brings an item under it.
const B: &str = "data B : Type 0 where\n  t : B\n\n";
const D: &str = "data D : Type 0 where\n  c : D\n\n";
const E: &str = "data E : Type 0 where\n  c : E\n\n";
fn a_constructor_s_row_met_through_the_clause_compiler_s_directory_is_a_scope_read() {
fn a_constructor_that_a_report_prints_is_a_read_of_who_shares_its_name() {
fn a_declaration_that_a_rewrite_s_search_reads_is_an_interface_read() {
fn a_declaration_that_the_kernel_went_through_is_an_interface_read() {
fn a_definition_that_a_rewrite_s_search_opens_is_an_interface_read() {
fn a_definition_that_the_elaborator_looks_into_is_an_interface_read_and_a_body_read() {
fn a_field_s_row_met_by_a_projection_is_a_scope_read() {
fn a_group_s_fixity_is_in_the_key() {
fn a_library_that_comes_or_goes_through_an_import_is_no_read_of_a_goal() {
fn a_name_that_scoping_resolved_is_a_scope_read() {
fn a_near_constructor_is_a_scope_read() {
fn a_number_that_a_report_shows_goes_by_the_shape_of_its_declaration() {
fn a_read(tag: &str, texts: Texts, group: &str, read: (ReadKind, &str)) {
fn a_type_with_an_unfold_in_reads_the_body_that_it_unfolds() {
fn all_the_candidates_of_a_constructor_are_in_the_key() {
fn an_opaque_definition_s_body_is_read_only_by_what_unfolds_it() {
fn check(text: &str, options: CheckOptions) -> Checked {
fn definitions_that_change_places_above_a_group_refuse_its_record() {
fn file() -> PathBuf {
fn is_stale_in(read: &Read, c: &Checked) -> bool {
fn is_there(c: &Checked, kind: ReadKind, name: &str) -> bool {
fn judged(
fn key_of_u(tag: &str, module: &str, text: &str, options: CheckOptions) -> antt_text::hash::Digest {
fn one_read_stands_for_all_that_a_long_line_opens() {
fn pair(tag: &str, texts: Texts, group: &str, says: &str, refuses: &[&str]) {
fn pairs(tag: &str, (before, after): Texts, says: &[(&str, &str)], refuses: &[&str]) {
fn pub_is_in_the_key_and_the_use_lines_are_not() {
fn refused(c: &Checked) -> Vec<&str> {
fn rows_differ(tag: &str, (first, second): Texts, name: &str) {
fn rows_of(c: &Checked) -> impl Iterator<Item = (std::sync::Arc<str>, antt_elab::ast::GlobalId)> {
fn said(c: &Checked, group: &str) -> String {
fn the_abbreviation_is_a_body_read(tag: &str, k: &str) {
fn the_abbreviation_that_a_tuple_patterns_variable_stands_behind_is_a_body_read() {
fn the_abbreviation_that_a_variable_of_a_flat_elim_stands_behind_is_a_body_read() {
fn the_enclosing_blocks_are_in_the_key() {
fn the_group_s_text_is_in_the_key() {
fn the_instances_in_scope_are_read_for_a_goals_print() {
fn the_level_parameters_of_the_enclosing_blocks_are_in_the_key() {
fn the_marks_and_what_is_unfolded_are_in_the_key() {
fn the_module_s_name_and_the_native_extensions_are_in_the_key() {
fn the_name_of_a_listed_record_is_a_body_read() {
fn the_option_that_allows_holes_is_in_the_key() {
fn the_position_that_determines_an_implicit_of_a_head_that_a_report_prints_is_a_scope_read() {
fn the_records_that_an_open_goes_through_are_interface_reads() {
fn the_step_limit_is_in_the_key() {
fn the_telescope_of_a_head_that_a_report_prints_is_a_scope_read() {
fn the_text_of_an_enclosing_telescope_is_in_the_key() {
fn the_traces_of_four_kernel_tasks_are_read() {
fn the_type_of_a_head_that_conversion_goes_under_is_an_interface_read() {
fn told(c: &Checked, text: &str) -> String {
fn what_a_declaration_can_learn_from_a_row_is_in_its_hash() {
fn what_a_listed_fields_type_computes_with_is_a_body_read() {
fn what_a_name_resolves_to_is_in_the_key() {
fn what_a_set_lists_is_in_its_hash_however_deep() {
fn what_is_gone_is_stale() {
fn what_only_the_admission_of_a_definition_went_through_is_a_read() {
fn what_the_display_asks_of_a_name_is_a_read() {
fn what_the_header_brings_renames_no_binder_that_is_in_scope() {
fn what_the_kernel_went_through_is_an_interface_read_or_a_body_read() {
fn whether_a_line_brings_an_item_under_the_word_prim_is_a_read() {
fn whether_a_line_brings_an_item_under_the_word_prim_is_a_read_of_a_shown_pattern_too() {
fn whether_the_header_brings_the_spelling_of_a_hint_is_a_read() {
fn with_holes() -> CheckOptions {
impl Cache {
impl Drop for Cache {
mod common;
struct Cache {
type Texts<'t> = (&'t str, &'t str);
use antt_elab::incr::ReadKind::{
use antt_elab::incr::{Read, ReadKind, first_stale_read};
use antt_elab::session::{CheckOptions, Checked, NotUsed, RecordUse, check_path};
use antt_text::digest::Hashed as _;
use std::fmt::Write as _;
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
}
}
};
