





































































                 record Deep : Type 0 where\n  found : At (suc zero)\n\nrecord Last : Type 0 where\n  deep : Deep\n\n";
                ..CheckOptions::on(stack)
                allow_holes: true,
               pub record U : Type 0 where\n  pub low : T\n\nabbrev pub x : ℕ\nx = zero\n";
               pub record Wide : Type 0 where\n  pub t : T\n  pub open t use *\n\npub record Shut : Type 0 where\n  pub t : T\n  open t use *\n\npub home : Shut → ℕ\nhome c = c.x\n";
               read : (r : R) → At zero → At r.u.low.x\nread r = r.both\n";
               record Z : Type 0 where\n  t : Shut\n  open t use *\n\nlisted : Z → ℕ\nlisted c = ?\n";
               shown : (c : Shut) → At c.t.x\nshown c = ?\n\nrecord R : Type 0 where\n  m : T\n  open m use *\n  y : ℕ\n\nrecord S : Type 0 where\n  m : Shut\n  open m use *\n  x : ℕ\n\n\
            "(f : ℕ → P2) → At (f zero).before.before.start",
            ".before".repeat(n)
            "a field can be opened if its type is a declared record, and `{ty}` is not one"
            "At (f 0).start",
            "c.before : P1",
            "c.i : ℕ",
            "c.known : At c.start",
            "c.last : At c.i",
            "c.start : ℕ"
            "directly under the field",
            "directly under the field",
            "p : P0\n  open p use *\n  open p use *",
            "p : P0\n  q : P0\n  open p use *",
            "record C{k} : Type 0 where\n  before : C{}\n  open before use *\n  x{k} : ℕ\n\n",
            "the field `before` is named like a field of record `P1`, to which this record's `open` leads: rename one of them"
            "the field `i` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
            "the field `start` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
            "{n}"
            "{n}: {} against {}",
            "{}g : (c : C{n}) → At (c{}).x0\ng c = ?\n",
            ..CheckOptions::on(stack)
            .collect::<String>()
            .map(|k| format!("  e{k} : {ty}\n"))
            .starts_with("`.start` projects from a record, but this has type `F n`"),
            allow_holes: true,
            chain(n),
            crate::session::check_with(app, module, &mut low, options)
            k - 1
            let low = [("lib.Low".to_string(), low.to_string())];
            let mut low = crate::session::MemoryModules(low.into_iter().collect());
            let options = CheckOptions {
            None => ("", *long),
            panic!("{text}")
            refused(&c, "N1"),
            refused(&c, "N2"),
            refused(&c, "nowhere").starts_with(&format!("record `C{n}` has no field `y`")),
            refused(&c, "Unmarked"),
            Some(result) => ("(f : ℕ → P2) ", result),
            steps("long")
            steps("short") <= steps("long") * 2 + 100,
            steps("short"),
            text,
            };
        ".before".repeat(n)
        "abbrev A0 : Type 0
        "abbrev A2 : Type 0
        "abbrev Same : ℕ → Type 0
        "Bound",
        "computed",
        "data Is (p : P0) : Type 0 where
        "data Whole (p : P0) : Type 0 where\n  whole : Whole p\ndata Whole1 (p : P1) : Type 0 where\n  whole1 : Whole1 p\n",
        "dotted",
        "Letters",
        "long",
        "mod _ (c : P2) where\n  open c use start as s\n\n  t : At c.before.before.start → At s\n  t a = a\n",
        "mod _ (c : P2) where\n  open c use start as s\n\n  t : At c.before.before.start\n  t = ?\n",
        "not_the_field",
        "of-a-call",
        "of-a-subtype",
        "one : P2 → P1
        "Part",
        "pattern : P1 → ℕ
        "pub record R {ℓ} (A : Type ℓ) : Type ℓ where\n  pub p : M.P (A × A)\n  pub open p use *\n  pub x : ℕ\n",
        "record `P0` has no field `nowhere` — the fields that can be named here are `start`, `i`"
        "record `P2` has no field `nowhere` — the fields that can be named here are `before`, `last`, `known`, `start`, `i`"
        "record `W` has no field `y` — the fields that can be named here are `w`"
        "record E0 : Type 0 where\n\nrecord E1 : Type 0 where\n  p : E0\n  open p use *\n\n";
        "record Fam (n : ℕ) : Type 0 where
        "record N0 : Type 0 where
        "record N1 : Type 0 where
        "record Near : Type 0 where
        "record Private : Type 0 where
        "record Q (n : ℕ) : Type 0 where
        "record R : Type 0 where\n  p : P\n  open p use *\n\nf : ℕ\n",
        "record W : Type 0 where
        "Second",
        "Shared",
        "short : C{n} → ℕ\nshort c = c.x0\nlong : C{n} → ℕ\nlong c = (c{}).x0\nnowhere : C{n} → ℕ\nnowhere c = c.y\n",
        "short : P2 → ℕ
        "solved-later",
        "the field `i` is named like a field of record `P0`, to which this record's `open` leads: rename one of them"
        "through-an-abbrev",
        "unfolded",
        "{far}{large}g : C200 → At (suc zero)\ng c = search\nh : (c : L1) → c.T\nh c = search\n"
        "{first}{empty}record O : Type 0 where\n{}  first : First\n\ng : O → At (suc zero)\ng c = search\n",
        "{inner}{steps}g : C60 → At (suc zero)\ng c = search\n"
        "{inner}{steps}g : C60 → At (suc zero)\ng c = search\n"
        "{MONOID}point : ℕ
        "{MONOID}record Listed : Type 0 where
        "{MONOID}record Pair : Type 0 where
        "{MONOID}record Ring : Type 0 where
        "{said}"
        "{}",
        "{}record O : Type 0 where\n{}\ng : O → At (suc zero)\ng c = search\n",
        (
        (
        (
        ("At c.before.before.i", "At c.i"),
        ("At c.before.before.start", "At c.start"),
        ("AtADataType", "ℕ"),
        ("AtAFunction", "ℕ → P0"),
        ("AtAParameter", "A"),
        ("AtAProduct", "ℕ × ℕ"),
        ("AtARecordWithNoName", "record {x : ℕ}"),
        ("AtAShutDefinition", "D0"),
        ("open : P0", "«open»"),
        ("open p use *", "directly under the field"),
        ("p : P0\n  open (p) use *", "a field name"),
        ("p : P0\n  open p", "`use *`"),
        ("Whole c.before.before", "Whole c.before.before"),
        ("Whole1 c.before", "Whole1 c.before"),
        (0..n)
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
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
        // (a path that ends in a whole earlier record stays)
        // (from a call, which stands in parentheses)
        // (the print, pasted where the statement stood, states the same: the one is handed over for the other)
        // (the short path costs no more than a fixed share over the long one)
        // (the statement as its author wrote it, long; what the goal shows)
        [
        ]
        admitted(&c, name);
        admitted(&c, name);
        admitted(&c, name);
        admitted(&c, name);
        admitted(&c, name);
        admitted(&c, name);
        admitted(&c, name);
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(refused(c, "R").starts_with("the field `y` is named like a field of record `T`"));
        assert!(refused(c, "S").starts_with("the field `x` is named like a field of record `T`"));
        assert!(said.contains(words), "{said}");
        assert!(said.starts_with(&begins), "{name}: {said}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(body(&c, "short"), body(&c, "long"), "{n}");
        assert_eq!(decl(&below, name).status, Status::Admitted, "{name}");
        assert_eq!(decl(c, "wide").status, Status::Admitted);
        assert_eq!(formatted.expect("parses"), text);
        assert_eq!(goal(&c, &format!("g{k}")), *short, "{long}");
        assert_eq!(goal(&check(&text), "g"), "At c.x0", "{n}");
        back += &format!("b{k} : (c : P2) {binder}→ {result} → {short}\nb{k} c{f} x = x\n");
        chain(1000),
        check_file_with(&src, options)
        crate::report::lines_beside_the_context(goal),
        crate::session::check_with(app, "lib.App", &mut low, CheckOptions::on(stack))
        let (binder, result) = match long.strip_prefix("(f : ℕ → P2) → ") {
        let _ = write!(
        let begins = format!(
        let binds = if long.starts_with("(f") { " f" } else { "" };
        let c = check(&chain(n));
        let Err(refused) = crate::parse_file(&text, antt_terms::StackBudget::UNLIMITED) else {
        let f = if binder.is_empty() { "" } else { " f" };
        let formatted = crate::fmt::format(text, antt_terms::StackBudget::UNLIMITED);
        let low = [("lib.Low".to_string(), low.to_string())];
        let mut low = crate::session::MemoryModules(low.into_iter().collect());
        let options = CheckOptions {
        let said = refused(&c, name);
        let said = refused.render(&text);
        let steps = |name| decl(&c, name).steps.elaboration;
        let text = format!(
        let text = format!("record R : Type 0 where\n  {body}\n");
        many("C1000", 120)
        many("E1", 132)
        panic!("{name} has not one error: {:?}", decl(c, name).errors)
        panic!("{name} has not one goal: {:?}", decl(c, name).errors)
        refused(&c, "Clash"),
        refused(&c, "f"),
        refused(&c, "f"),
        refused(&c, "g"),
        refused(&c, "Private").starts_with("this `open` is marked `pub`, and the field `p` is not")
        refused(&c, "shut").replace(".start", ".before"),
        refused(&c, "shut-long")
        refused(&c, "stuck")
        refused(&c, "stuck")
        refused(&c, "Untold").starts_with("a field can be opened if its type is a declared record")
        said.contains("At c.start") && said.contains("At c.i") && !said.contains(".before"),
        text += &format!("g{k} : (c : P2) → {long}\ng{k} c{binds} = ?\n");
        text,
        text.replace(&format!("x{k} : ℕ"), &format!("x{k} : Step"))
        text.replace(&format!("x{k} : ℕ"), &format!("x{k} : Step"))
        })
        };
        };
        };
    (0..stated.len()).for_each(|k| admitted(&c, &format!("b{k}")));
    (c.decls.iter().find(|d| d.name == name))
    ));
    ));
    ));
    ));
    ));
    ));
    ));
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
    // (`c.t` means the nearer field, so the one behind it is not listed under that name)
    // (the same refusal, word for word but for the field, as the long path gets)
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    admitted(&c, "g");
    admitted(&c, "g");
    admitted(&c, "g");
    admitted(&c, "g");
    admitted(&c, "h");
    admitted(&c, "High");
    admitted(&c, "instance-of");
    admitted(&c, "nearest");
    admitted(&c, "one");
    admitted(&c, "open-term");
    admitted(&c, "own");
    admitted(&c, "own-literal");
    admitted(&c, "own-pattern");
    admitted(&c, "read");
    admitted(&c, "t");
    admitted(&c, "ThroughAnAbbrev");
    admitted(&c, "two");
    admitted(&c, "used");
    admitted(c, name);
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!decl(&c, "literal").errors.is_empty());
    assert!(!decl(&c, "never-solved").errors.is_empty());
    assert!(!decl(&c, "pattern").errors.is_empty());
    assert!(!decl(&c, "Twice").errors.is_empty());
    assert!(refused(&c, "Branches").contains("two fields named `before`"));
    assert!(refused(&c, "Clash").starts_with("the field `0` is named like a field of record `N0`"));
    assert!(refused(&c, "Clash").starts_with("the field `unit` is named like"));
    assert!(refused(&c, "Diamond").contains("`open f use x as y`"));
    assert!(refused(&c, "Diamond").contains("lead to record `P0` twice"));
    assert!(refused(&c, "Either").starts_with("`start` is both a name and a part"));
    assert!(refused(&c, "Fixity").starts_with("this fixity names"));
    assert!(refused(&c, "g").contains("1000000"), "{}", refused(&c, "g"));
    assert!(refused(&c, "g").ends_with("write `.before.b.w` in place of `.w`"));
    assert!(refused(&c, "Missing").starts_with("record `Pointed` has no field `none`"));
    assert!(refused(&c, "NoFixity").contains("declare one where it is declared"));
    assert!(refused(&c, "Nowhere").starts_with("`strt` is not in scope"));
    assert!(refused(&c, "old_name").starts_with("record `Pair` has no field `point`"));
    assert!(refused(&c, "Onto").ends_with("where `as` can give it another name)"));
    assert!(refused(&c, "Onto").starts_with("the field `later` is named like"));
    assert!(refused(&c, "three").starts_with("record `P0` has no field `before`"));
    assert!(refused(&c, "unlisted").starts_with("record `Listed` has no field `mag`"));
    assert!(refused(&outside, "hidden").contains("the field `y` of record `T` is private"));
    assert!(refused(&outside, "shut").starts_with("record `Shut` has no field `x`"));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((record.fields.len(), record.left_out), (96, 206));
    assert_eq!((record.paths.len(), record.paths_are_whole), (302, true));
    assert_eq!(body(&c, "closed-term"), body(&c, "closed-long"));
    assert_eq!(body(&c, "dotted"), body(&c, "long"));
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(body(&c, "short"), body(&c, "long"));
    assert_eq!(body(&c, "short1"), body(&c, "long1"));
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
    assert_eq!(decl(&c, "t").goals[0].opened.len(), 2);
    assert_eq!(goal(&below, "shown"), "At c.x");
    assert_eq!(goal(&c, "short"), "At (l.◌∙◌ l.point l.unit)");
    assert_eq!(goal(&c, "shown"), "At (c.pick c.last)");
    assert_eq!(goal(&c, "shown"), "At a.p.left.point");
    assert_eq!(goal(&c, "shown"), "At c.1");
    assert_eq!(goal(&c, "shown"), "At l.p.unit");
    assert_eq!(goal(&c, "shown"), "Is c.at-start");
    assert_eq!(goal(&outside, "shown"), "At c.t.x");
    assert_eq!(goal.goal.as_ref().expect("a goal").glued, "At s");
    assert_eq!(goal.opened.len(), 1);
    assert_eq!(listed, ["c.t : Shut"]);
    assert_eq!(paths, ["last", "before", "known", "i", "start"]);
    e.words().into_owned()
    for (body, words) in [
    for (k, (long, _)) in stated.iter().enumerate() {
    for (k, (long, short)) in stated.iter().enumerate() {
    for (name, ty) in [
    for c in [&outside, &below] {
    for k in 1..=n {
    for n in [49, 1000] {
    for n in [49, 300] {
    for name in [
    for name in [
    for name in ["Above", "same", "nearest", "in_a_block", "in_a_clause"] {
    for name in ["hidden", "shut"] {
    for name in ["Listed", "long", "Above", "Hides"] {
    for name in ["Pair", "Deep", "Above", "short", "long"] {
    for name in ["section", "binder", "Listed", "Both"] {
    for name in ["Two", "found", "numbered", "Renamed"] {
    for text in [
    format!("{:?}", c.globals.body_hash(d).expect("a body"))
    goal.goal.as_ref().expect("a type").glued.clone()
    let (outside, below) = (from("lib.App"), from("lib.Low.Below"));
    let [e] = &decl(c, name).errors[..] else {
    let [goal] = &decl(c, name).goals[..] else {
    let _ = write!(
    let app = "from lib.Low use At, U, zero\nuse lib.Low as low\n\nrecord R : Type 0 where\n  u : U\n  open u use *\n  both : At low.x → At (low).x\n\n\
    let app = "from lib.Low use ℕ, At, T, Wide, Shut\n\nwide : Wide → ℕ\nwide c = c.x\n\nhidden : Wide → ℕ\nhidden c = c.y\n\nshut : Shut → ℕ\nshut c = c.x\n\n\
    let c = antt_terms::with_large_stack(move |stack| {
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check("f : P2 → ℕ\nf c = c.nowhere\ng : P0 → ℕ\ng c = c.nowhere\n");
    let c = check("g : P2 → ℕ\ng c = ?\n");
    let c = check("r : (c : P2) → At c.before.before.start → At c.before.before.i\nr c x = x\n");
    let c = check("t : P2 → ℕ\nt c = ?\n  where\n    open c use start as s, before.i\n");
    let c = check(&back);
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!("{}g : C300 → ℕ\ng c = ?\n", chain(300)));
    let c = check(&text);
    let d = c.globals.lookup(&super::own(name)).expect("a definition");
    let d = decl(c, name);
    let empty =
    let far = chain(200).replace("x0 : ℕ\n\n", "x0 : ℕ\n  found : At (suc zero)\n\n");
    let first = "record First : Type 0 where\n  found : At (suc zero)\n\n";
    let from = |module: &'static str| {
    let goal = &decl(&c, "g").goals[0];
    let goal = &decl(&c, "t").goals[0];
    let inner = "record In : Type 0 where\n  y : ℕ\n\nrecord Step : Type 0 where\n  a : In\n  b : In\n  c : In\n\n\
    let inner = "record In : Type 0 where\n  y : ℕ\n\nrecord Step : Type 0 where\n  a : In\n  b : In\n  c : In\n\nrecord First : Type 0 where\n  found : At (suc zero)\n\n";
    let large = "record L0 : Type 1 where\n  T : Type 0\n  t : T\n\nrecord L1 : Type 1 where\n  before : L0\n  open before use *\n  n : ℕ\n\n";
    let listed = crate::report::lines_beside_the_context(&decl(&outside, "listed").goals[0]);
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data At (n : ℕ) : Type 0 where\n\npub record T : Type 0 where\n  pub x : ℕ\n  y : ℕ\n\n\
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data At (n : ℕ) : Type 0 where\n\npub record T : Type 0 where\n  pub x : ℕ\n\n\
    let many = |ty: &str, n| {
    let mut back = text.clone();
    let mut text = String::from(
    let mut text = String::from("record C0 : Type 0 where\n  x0 : ℕ\n\n");
    let paths: Vec<String> = (goal.records[0].paths.iter().map(|p| p.join("."))).collect();
    let record = &decl(&c, "g").goals[0].records[0];
    let said = refused(&c, "r");
    let src = format!("{PRE}{text}");
    let stated = [
    let steps = (1..60).fold(chain(60), |text, k| {
    let steps = (1..=60).fold(chain(60), |text, k| {
    let steps = steps.replace("x0 : ℕ\n\n", "x0 : ℕ\n  first : First\n\n");
    let steps = steps.replace("x60 : ℕ", "x60 : Last");
    open a use ◌+◌, ◌*◌, naught
    text
    use std::fmt::Write as _;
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
    })
    });
    });
    });
    };
    };
    };
    };
  -◌ : ℕ → ℕ
  0 : P0
  0 : ℕ
  0 : ℕ
  1 : ℕ
  2 : ℕ
  a : ℕ
  above : Above
  add : Mag ℕ
  again : Again
  again : At (naught + naught * naught * naught)
  again : At p.start
  assoc : (a b c : ℕ) → At (a ∙ b ∙ c) → At (unit ∙ a)
  at : At n
  at-loop : Q1
  at-start : P0
  at-start : Q2
  a◌b◌ : ℕ → ℕ → ℕ
  b : W
  b : ℕ
  back : P1
  bare : At start
  before : C0
  before : C1
  before : N0
  before : N0
  before : P0
  before : P0
  before : P1
  before : P1
  before : P2
  before : ℕ
  binder : (a◌b : ℕ → ℕ → ℕ) → At (a zero b zero)
  count : ℕ
  d : Deep
  f : A
  f : A0
  f : D0
  f : record { x : ℕ }
  f : ℕ
  f : ℕ × ℕ
  f : ℕ → P0
  here : At n
  high : High
  holds : At n
  i : At zero
  i : ℕ
  i : ℕ
  if◌then◌ : ℕ → ℕ → ℕ
  if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ
  in_a_block : At (naught + naught * naught * naught)
  in_a_block = law
  infix 2 a◌b◌ ◌y
  infix 2 if◌then◌ if◌then◌else◌
  infix 2 ◌start◌
  infix 2 ◌y◌
  infix 8 -◌
  infixl 3 ◌∙◌
  infixl 6 ◌+◌
  infixl 6 ◌-◌
  infixl 7 ◌*◌
  infixl 7 ◌∙◌
  infixr 7 ◌*◌
  is : Is p
  known : At before.start
  l : Listed
  l : Listed
  last : At before.before.i
  later : ℕ
  law : At (naught + naught * naught * naught)
  law : At (point ∙ unit ∙ point)
  law : At (unit ◃ unit ◃ unit)
  left : At (naught * naught * naught)
  left : Pointed ℕ
  len : At max_len
  low : Low size
  mag : At unit
  mag : Mag A
  max_len : ℕ
  mid : Mid size'
  mul : Mag ℕ
  n : ℕ
  neg : Neg
  open 0 use *
  open a use ◌+◌, ◌*◌, naught, law
  open above use ◌*◌, naught
  open add use ◌∙◌ as ◌+◌, unit as naught
  open again use *
  open at-loop use *
  open at-start use *
  open at-start use *
  open back use *
  open before use *
  open before use *
  open before use *
  open before use *
  open before use *
  open before use *
  open before use *
  open before use *
  open d use *
  open f use *
  open f use *
  open f use *
  open f use *
  open f use *
  open f use *
  open f use *
  open high use *
  open l use *
  open l use *
  open left use ◌∙◌ as ◌◃◌, point as unit
  open low use *
  open mag use *
  open mid use *
  open mul use ◌∙◌ as ◌*◌
  open neg use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use *
  open p use i
  open p use none
  open p use point as later
  open p use unit
  open p use unit as one, right.{{0.{{inner.{{unit as other}}}}}}
  open p use ◌∙◌, point
  open picked use *
  open q use *
  open q use *
  open q use *
  open q use *
  open q use *
  open q use start as again
  open q use unit
  open q use unit
  open q use ◌y◌
  open ring use *
  open sub use *
  outer : At point
  p : Near
  p : Near
  p : Ops
  p : Ops
  p : P0
  p : P0
  p : P0
  p : P0
  p : P0
  p : P1
  p : P1
  p : P1
  p : P2
  p : Pair
  p : Plain
  p : Pointed ℕ
  p : Pointed ℕ
  p : Pointed ℕ
  p : Pointed ℕ
  p : Pointed ℕ
  p : Pointed ℕ
  p : Pointed ℕ
  p : Pointed ℕ
  p : Snake
  p : ℕ
  part : At (zero y zero)
  part : At (zero y zero)
  pick : {m : ℕ} → At m → ℕ
  picked : Same count
  point : A
  pub open p use *
  q : Fam p.start
  q : Op
  q : Own
  q : P0
  q : P0
  q : Pointed ℕ
  q : Pointed ℕ
  q : Pointed ℕ
  q : Q1
  right : record {{ inner : Pointed ℕ }} × ℕ
  ring : Ring
  section : At ((◌y zero) zero)
  size : ℕ
  size' : ℕ
  start : At zero
  start : ℕ
  sub : Sub
  suc : ℕ → ℕ
  then : ℕ
  unit : A
  unit : ℕ
  w : ℕ
  where
  x : (∙ : ℕ) → At ∙
  x : At (if zero then zero else zero)
  x : At (unit ∙ unit)
  x : At (zero - - zero)
  x : At (zero start zero)
  x : At (zero ⊕ zero)
  x : At i
  x : At i
  x : At mag.unit → At (mag).unit
  x : At other
  x : At start → At start.i
  x : At strt
  y : At (start ∙ unit)
  y : At one
  y : ℕ
  y : ℕ
  zero : ℕ
  ◌-◌ : ℕ → ℕ → ℕ
  ◌start◌ : ℕ → ℕ → ℕ
  ◌y : ℕ → ℕ → ℕ
  ◌y◌ : ℕ → ℕ → ℕ
  ◌∙◌ : A → A → A
  ◌⊕◌ : ℕ → ℕ → ℕ
"
"
"
"
",
",
",
",
",
",
",
",
",
",
",
",
",
".replace("record Branches", "record Z : Type 0 where\n  z : ℕ\nrecord Q1 : Type 0 where\n  before : Z\n  open before use *\nrecord Branches").as_str(),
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[track_caller]
#[track_caller]
#[track_caller]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ([`crate::elab::Elab::record_sig`] for what is asked where the record is declared).
//! A record that opens a field `m`, a parent: where `c`'s record has no field `x`, `c.x` means `c.m.x`, and so on down
/// A chain of `n` records, each with a field of its own, and the two paths from the last to the first one's field.
/// A field named like one further down is refused where its record is declared.
/// A goal shows the short path where the declared types tell the record, and what it shows is read back as the same type.
/// A label that is a number is a label like another.
/// A list lets its names through, and no other; below the line they hide what is called so outside.
/// A list may give a field another name, and reach into a field of the opened one. The name holds below the line, after a value, and through a record above.
/// A listed name may have a fixity line of its own, which goes with the name to a record above and to a block.
/// A name in the list of an `open` line is found as `c.x` finds it.
/// A pattern and a literal name a record's own fields.
/// A plain `open` is seen in its module and below it, `pub open` everywhere. A private field down the chain clashes as a public one does, behind a plain `open` too.
/// A record that opens an empty one and adds nothing is not counted, as an empty record is not; and many long chains at one call are cut by the walk's steps.
/// A refusal's two sides show the short path too, and are told apart where they would read alike.
/// A tactic goes down a chain of parents past its bounds on records and depth, and into a parent above `Type 0`.
/// A text that is admitted stays admitted, and means the same, when a term is put in for a variable: which fields are put in hangs on the records' declarations alone.
/// Any field may be opened, and several.
/// At 49 links, the longest chain of Rattle's tree, and far past it.
/// Before a dot a module comes first, and in parentheses the name is the field.
/// Behind lines whose types are written records, a line's type may go by the arguments and fields on the way.
/// Below `use *` a field behind the opened one is named bare, an operator with its fixity, unless something in scope has the name.
/// Every record of a chain may call its parent the same: a record's own field is found first, so `c.before.before` stays a path.
/// long one is, and nowhere else.
/// Parents that are named after places reach a whole earlier record from any later one, and it is shown so. A parent named like the one above it is no clash, and the nearest is meant.
/// The advice on where a field is names nothing that antt put in, and is given behind a parent too.
/// The facts come in the order that one flat record would give: near steps with many inner records do not use up the bound before the oldest steps are entered.
/// The kernel gets the long path: the two texts make one term.
/// The kernel's hash of the body of the admitted definition `name`.
/// The lists at a hole go on behind the parent, the nearest record first, and name each field as the text writes it.
/// The longest chain in Rattle's tree has 49 links. The looking is a loop, so a far longer one takes no stack.
/// The type of `name`'s one goal, as stated.
/// The words of `name`'s one error.
/// What `*` brings yields to the parts of an operator that is bound below the line, and not to what another `*` brings.
/// What can be reached from a record is a fact of its declaration, where nothing unfolds but an `abbrev`.
/// Where many old steps use up the bound, a fact deep in the newest step is found all the same.
/// Which record a value is of goes by the head of its type once that is computed, as for a field of the record itself. So the short path is read wherever the
A0 = P0
A2 = P2
abbrev F : ℕ → Type 0
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
ap' : {A B : Type 0} → (A → B) → A → B
ap' f a = f a
binder : (o : Own) (f : ℕ → ℕ → ℕ) → At (f zero zero)
binder o = o.binder
closed-long : Q zero → ℕ
closed-long c = c.before.before.before.start
closed-term : Q zero → ℕ
closed-term c = c.start
computed : F zero → ℕ
computed c = c.start
const MONOID: &str = "record Mag (A : Type 0) : Type 0 where
const PRE: &str = "\
D0 : Type 0
D0 = P0
D2 : Type 0
D2 = P2
data At (n : ℕ) : Type 0 where
data ℕ : Type 0 where
dotted : (d : Dotted) → At d.p.mag.unit → At d.unit
dotted : P2 → ℕ
dotted c = c.start
dotted d = d.x
F (suc n) = ℕ
f : C2 → ℕ
f c = c.before.b.y
F zero = P2
fn a_clash_behind_a_type_that_is_computed() {
fn a_clash_of_names() {
fn a_field_further_down_is_found_and_the_kernel_sees_the_long_path() {
fn a_field_that_is_nowhere_is_refused_with_the_fields_of_the_parents_too() {
fn a_goal_at_the_end_of_a_long_chain() {
fn a_goal_shows_the_short_path_and_the_short_path_reads_back() {
fn a_list_narrows_what_comes_through() {
fn a_list_renames_and_has_groups() {
fn a_listed_name_takes_its_fixity_along() {
fn a_long_chain() {
fn a_module_comes_before_what_a_star_brings() {
fn a_number_is_looked_for_too() {
fn a_parents_own_name_reaches_a_whole_earlier_record() {
fn a_path_that_ends_in_a_whole_earlier_record_stays_as_it_is() {
fn a_pattern_and_a_literal_look_through_nothing() {
fn a_refusal_shows_the_short_path() {
fn a_star_yields_to_operators_bound_below() {
fn a_tactic_comes_deep_into_the_newest_step() {
fn a_tactic_follows_the_parent() {
fn a_tactic_takes_the_chain_as_one_record() {
fn admitted(c: &Checked, name: &str) {
fn body(c: &Checked, name: &str) -> String {
fn chain(n: usize) -> String {
fn check(text: &str) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn goal(c: &Checked, name: &str) -> String {
fn refused(c: &Checked, name: &str) -> String {
fn several_fields_are_opened() {
fn the_advice_on_a_missing_field_holds_beside_parents() {
fn the_fields_type_is_a_declared_record() {
fn the_formatter_keeps_the_line() {
fn the_list_of_an_open_line_looks_through_a_parent() {
fn the_lists_at_a_hole_follow_the_parent() {
fn the_record_is_found_by_the_computed_head_of_the_type() {
fn the_walk_keeps_its_bounds_along_chains() {
fn what_a_star_brings_is_named_bare() {
fn what_is_private_down_the_chain() {
fn what_is_put_in_is_stable_under_substitution() {
fn where_the_line_may_stand() {
found : (c : Two) → At c.start
found c = search
g : C1 → ℕ
g c = c.w
in_a_clause : (a : Above) → ℕ
in_a_clause a = naught + naught * naught * naught
infix 4 ◌≡◌
instance-of : (c : Q zero) → open-term zero c ≡ closed-term c
instance-of c = λ i. c.start
literal : P0 → P1
literal p = record { start = zero ; i = zero ; known = at }
long : (a : Above) → At a.d.p.left.point → At a.d.p.right.0.inner.mag.unit
long : (c : Two) → At c.p.before.before.start
long : (l : Laws) (a b c : ℕ) → At (l.◌∙◌ (l.◌∙◌ a b) c) → At (l.◌∙◌ l.unit a)
long : (l : Listed) → At (l.p.◌∙◌ (l.p.◌∙◌ l.p.point l.q.unit) l.p.point)
long : N1 → ℕ
long : P2 → ℕ
long : Q2 → P0
long = short
long c = c.at-loop.at-start
long c = c.before.1
long c = c.before.before.start
long c = c.q.holds
long l = l.assoc
long l = l.law
long1 : (c : P2) → At c.before.before.start
long1 c = c.before.known
mod _ (a : Above) where
nearest : (t : Top) → At (t.◌*◌ (t.◌*◌ t.naught t.naught) t.naught)
nearest : Q3 → Q2
nearest c = c.at-start
nearest t = t.left
never-solved : ℕ
never-solved = (λ r. r.start) ?
not_the_field : (l : Laws) → At point
not_the_field l = l.outer
numbered : Numbered → ℕ
numbered c = c.start
of-a-call : (ℕ → P2) → ℕ
of-a-call f = (f zero).start
of-a-subtype : (i : 𝕀) (d : P2) → P2 [ i = 0 ↦ d ] → ℕ
of-a-subtype i d c = c.start
old_name : Pair → ℕ
old_name c = c.point
one c = c.before
open-term : (n : ℕ) → Q n → ℕ
open-term n c = c.start
own : (c : P2) → At c.i
own c = c.last
own-literal : P0 → P1
own-literal p = record { before = p ; known = at }
own-pattern : P1 → ℕ
own-pattern = λ record { before = b ; known = k }. b.start
pattern = λ record { before = b ; known = k ; start = s }. s
point = zero
record Above : Type 0 where
record Above : Type 0 where
record Above : Type 0 where
record Again : Type 0 where
record AtADataType : Type 0 where
record AtAFunction : Type 0 where
record AtAParameter (A : Type 0) : Type 0 where
record AtAProduct : Type 0 where
record AtARecordWithNoName : Type 0 where
record AtAShutDefinition : Type 0 where
record Both : Type 0 where
record Bound : Type 0 where
record Branches : Type 0 where
record C0 : Type 0 where
record C1 : Type 0 where
record C2 : Type 0 where
record Clash : Type 0 where
record Clash : Type 0 where
record Clash : Type 0 where
record Deep : Type 0 where
record Diamond : Type 0 where
record Dotted : Type 0 where
record Either : Type 0 where
record Fixity : Type 0 where
record Hides : Type 0 where
record High : Type 0 where
record Laws : Type 0 where
record Letters : Type 0 where
record Listed : Type 0 where
record Low (n : ℕ) : Type 0 where
record Mid (n : ℕ) : Type 0 where
record Missing : Type 0 where
record N1 : Type 0 where
record N2 : Type 0 where
record Neg : Type 0 where
record NoFixity : Type 0 where
record Nowhere : Type 0 where
record Numbered : Type 0 where
record Onto : Type 0 where
record Op : Type 0 where
record Ops : Type 0 where
record Own : Type 0 where
record P0 : Type 0 where
record P1 : Type 0 where
record P2 : Type 0 where
record Part : Type 0 where
record Plain : Type 0 where
record Pointed (A : Type 0) : Type 0 where
record Q1 : Type 0 where
record Q2 : Type 0 where
record Q3 : Type 0 where
record Renamed : Type 0 where
record Second : Type 0 where
record Shared : Type 0 where
record Snake : Type 0 where
record Sub : Type 0 where
record ThroughAnAbbrev : Type 0 where
record Top : Type 0 where
record Twice : Type 0 where
record Two : Type 0 where
record Unmarked : Type 0 where
record Untold : Type 0 where
same : (a : Above) → At (a.◌+◌ a.naught (a.◌*◌ a.naught (a.◌*◌ a.naught a.naught)))
same a = a.again
Same n = P0
section : (o : Own) → At (o.◌y◌ zero zero)
section o = o.section
short : (a : Above) → At a.one → At a.other
short : (c : Two) → At c.p.before.before.start
short : (l : Listed) → At (l.◌∙◌ l.point l.unit)
short : N1 → ℕ
short : Q2 → P0
short a h = a.x
short c = c.1
short c = c.at-start
short c = c.holds
short c = c.start
short l = ?
short1 : (c : P2) → At c.start
short1 c = c.known
shown : (a : Above) → At a.one
shown : (c : N1) → At c.before.1
shown : (c : Q2) → Is c.at-loop.at-start
shown : (c : Two) → At (c.q.pick c.p.last)
shown : (l : Listed) → At l.p.mag.unit
shown a = ?
shown c = ?
shown c = ?
shown c = ?
shown l = ?
shut : D2 → ℕ
shut c = c.start
shut-long : D2 → ℕ
shut-long c = c.before.before.start
solved-later : P2 → ℕ
solved-later c = ap' (λ r. r.start) c
stuck : (n : ℕ) → F n → ℕ
stuck n c = c.start
three : P2 → ℕ
three c = c.before.before.before
through-an-abbrev : A2 → ℕ
through-an-abbrev c = c.start
two : P2 → P0
two c = c.before.before
unfolded : D2 → ℕ
unfolded c = c.start
unfolding D2
unfolding open-term closed-term
unlisted : Listed → Mag ℕ
unlisted l = l.mag
use antt_text::digest::Hashed as _;
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
used : ThroughAnAbbrev → ℕ
used c = c.start
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
