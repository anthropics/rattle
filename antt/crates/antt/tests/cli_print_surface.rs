



























                    .replace("AT", &at)
                    .replace("OVER", &chain("n", "(g x)", 20))
                    .replace("PAIRS", &nest.replace("dup", "twin"))
                    .replace("TREE", &tree)
                    .replace("VALUE", &chain("h", "p", 20))
                    .replace("WIDE", &format!("Tk {}", chain("n", "Bool.true", 60)))
                 dup : {A : Type 0} → A → Bx A A\ndup x = bx x x\n\ndata Tk {Y : Type 0} (y : Y) : Type 0 where\n  tk : Tk y\n\n\
                 one : {A B : Type 0} → A → B → A\none a b = a\n\n";
                "{above}{}\n",
                G : (A : Type 0) → A → Type 0\nG A x = Bool\n\nf : (x : Bool) → F NEST → Bool\nf x y = x\n\ng : (x : Bool) → G _ NEST → Bool\ng x y = x\n";
                item.replace("NEST", &nest)
            "\"pr.Main.swap.@where.go\" = λ p b. record {x = \"pr.Base.not\" p.y; y = b}\n"
            "src/Main.antt",
            "{whole}"
            &format!(
            ),
            .args(args)
            .current_dir(&self.dir)
            .env("ANTT_CACHE_DIR", self.dir.join("cache"))
            .env_remove("XDG_RUNTIME_DIR")
            .expect("antt runs");
            .output()
            assert_eq!((over.0, &over.1), (0, &fresh), "{run} {name}: {}", over.2);
            assert_eq!((over.0, &over.1), (0, &fresh.1), "{run} {name}: {}", over.2);
            assert_eq!(asked(cmd, name), not, "{cmd} {name}");
            assert_eq!(asked(cmd, name).0, 2, "{cmd} {name}");
            format!("from pr.Base use Bool, not\n\n{more}pub g : Bool → Bool\ng b = not b\n");
            let over = p.antt(&["print", "src/Top.antt", name]);
            let over = p.antt(&["type", "-j", "4", file, name]);
            out.status.code().unwrap_or(-1),
            p.printed(&["src/Main.antt", "swap"])
            p.printed(&["whole.core.antt", "pr.Main.swap"]),
            std::env::temp_dir().join(format!("antt-print-surface-{tag}-{}", common::unique()));
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            whole.starts_with("data \"pr.Base.Bool\" : Type 0 where\n"),
         g : (A : Type 0) → A → T\ng = λ A a. c0\n\nf : T → T\nf = λ x. hcom 0 1 T [0 = 1 ↦ z. {}] x\n",
         pub mod V where\n  pub s : Type 1\n  s = Type 0\n\npub data V : Type 0 where\n  v0 : P V.s → V\n",
        "--no-cache",
        "--standalone",
        "\
        "\"pr.Base.not\" : \"pr.Base.Bool\" → \"pr.Base.Bool\"\n\"pr.Base.not\" = λ b. let x : \"pr.Base.Bool\" = b in elim \"pr.Base.Bool\" {0} (λ x'. \"pr.Base.Bool\") \"pr.Base.false\" \"pr.Base.true\" x\n\n"
        "abbrev fst : {A B : Type 0} → A → B → A\nfst a b = a\n\nf : (A : Type 0) (i : 𝕀) (u : [ i = 0 ] → A) (a : A) → A\nf A i u a = hcom 0 1 a [ i = 0 ↦ j. fst a (one NEST u) ]",
        "abbrev h : (A : Type 0) → A → A\nh A a = one a NEST\n\nf : ((A : Type 0) → A → A) [ 0 = 0 ↦ λ A a. one a NEST ]\nf = λ A a. one a NEST",
        "antt-project.json",
        "data D : Bool → Type 0 where\n  c : (a : Bool) → Tk NEST → D (one a NEST)",
        "data F (L : (k : 𝕀) → Type 0 [ ]) : Type 1 where\n  pt : (A : Type 0) → A → F L\n  sq : (h : (k : 𝕀) → L k [ ]) (i : 𝕀) → F L [ i = 0 ↦ pt (L i) AT | i = 1 ↦ pt (L i) AT ]",
        "data H : Type 0 where\n  p : Bool → H\n  q : (b a : Bool) (i : 𝕀) → H [ i = 0 ↦ p (one b NEST) ]\n  r : (b : Bool) (a : Bool → Bool) (i : 𝕀) → H [ i = 0 ↦ p (one b NEST) ]",
        "data Ix (A : Type 0) : Bool → Type 0 where\n  ix : (b : Bool) → Ix A b\n\nf : (A : Type 0) (a : A) (b : Bool) → Ix (Tk NEST) b → Ix (Tk NEST) b\nf A a b x = coe 0 1 (i. Ix (Tk NEST) b) (one x (tcoe 0 1 (i. Ix (Tk NEST)) x))",
        "data L : Type 1 where\n  lm : ((A : Type 0) → A → A) → L\n\nf : L\nf = lm λ A a. one a NEST",
        "data Q (A : Type 0) : Type 0 where\n  q0 : Q A\n  q2 : Q A → Q A → Q A\n\nu : {A : Type 0} → A → Q (Bool → Bool) → A\nu w a = w\n\nf : Bool → Bool\nf = let y : Q Bool = (let z : Bool = Bool.true in TREE) in λ a. one (u a (let z : Bool = Bool.true in TREE)) NEST",
        "data T : Type 0 where\n  c0 : T\n  nd : T → T → T\n\npr : T → T → T\npr = λ x y. nd x y\n\nd : T\nd = c0\n\n\
        "data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\ntwin : {a : T} → Id T a a → Id T (node a a) (node a a)\ntwin p = refl\n\nf : Id T leaf leaf → Bool → Bool\nf a b = one b PAIRS",
        "f : (a : Bool) → Path Bool (one a NEST) (one a NEST)\nf a = λ i. one a NEST",
        "f : (a : Bool) → Tk NEST → Bool\nf a t = a",
        "f : (A : Type 0) → A → A\nf = coe 0 1 (i. (A : Type 0) → A → A) (λ A a. one a NEST)",
        "f : (A : Type 0) → A → A\nf A a = one a NEST",
        "f : (i : 𝕀) (u : [ i = 0 ∨ i = 1 ] → Type 0) (A : Type 0) (a : A) → [ i = 0 ∨ i = 1 ] → (x : u) → Tk NEST → u\nf i u A a x t = one x NEST",
        "f : (i : 𝕀) → ((A : Type 0) → A → A) [ ]\nf = λ i A a. one a NEST",
        "f : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (A : Type 0) → A → A\nf i = [ i = 0 ↦ λ A a. one a NEST | i = 1 ↦ λ A a. a ]",
        "f : (i j : 𝕀) (P : (k : 𝕀) → Type 0 [ k = 0 ↦ Bool → Bool ]) (g : P i) (b : Bool) → [ (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ] → Bool\nf i j P g b = [ j = 0 ↦ let a = g b in one a NEST | j = 1 ↦ b ]",
        "f : (u : [ 0 = 1 ] → Type 0) (a : Bool) → Tk NEST → [ 0 = 1 ] → u → Bool\nf u a t = [ ]",
        "f : (φ : 𝔽) (A : Type 0) → ([ φ ] → A) → [ φ ] → A\nf φ A a = one a NEST",
        "f = \\nat 5",
        "f = g (\\string \"x\")",
        "from pr.Base use Bool\nuse pr.One\nuse pr.Two\n\nb : Bool → Bool\nb _ = One.a\n\nc : Bool\nc = Two.a\n",
        "from pr.Deep use x\n\npub data P (a : Type 1) : Type 0 where\n  p0 : P a\n\npub mk : P x\nmk = p0\n\n\
        "from pr.Face use Bool, flip as turn\nuse pr.Face\nuse pr.Bool\nfrom pr.Lv {0} use U\n\nabbrev u : Type 1\nu = U\n",
        "from pr.Low use mk, V, v0\n\npub b : V → V\nb v = let m = mk in v\n",
        "from Prim.Native.Nat use ℕ, suc\nfrom Prim.Native.String use String\n\nabbrev konst : String → String\nkonst x = \"x\"\n\nabbrev ident : String → String\nident x = x\n\nabbrev one : ℕ → ℕ\none n = suc 0\n",
        "konst",
        "mod Lv {l} where\n\nabbrev pub U : Type (l + 1)\nU = Type l\n",
        "n : Bool → Bool\nn b = b\n\nf : (h : WIDE → WIDE) (g : WIDE → Bool) (p : WIDE) (m : Bool → Bool → Bool → Bool) (b : Bool) (A : Type 0) → A → Bool\nf h g p m b = let x = VALUE in λ A a. one (m (m (g x) OVER b) (m (g VALUE) OVER (n b)) b) NEST",
        "print",
        "pub a : Type 1\na = Type 0\n\nhidden : Type 1\nhidden = Type 0\n",
        "pub from pr.Base use Bool, not as flip\npub use pr.Base as B\nfrom pr.Base use true\n",
        "record \"pr.Main.Pt\" : Type 0 where\n  x : \"pr.Base.Bool\"\n  y : \"pr.Base.Bool\"\n\n"
        "record R (a : Bool) : Type 0 where\n  x : Tk NEST",
        "record R : Type 1 where\n  g : (A : Type 0) → A → A\n\nf : R\nf = record { g = λ A a. one a NEST }",
        "src/Base.antt",
        "src/Face.antt",
        "src/Low.antt",
        "src/Lv.antt",
        "src/Main.antt",
        "src/Main.antt",
        "src/Par/Kid.antt",
        "src/Top.antt",
        "src/Top.antt",
        "src/Top.antt",
        "twin : {A : Type 0} {a : A} → Id A a a → Id (A × A) (a, a) (a, a)\ntwin p = refl\n\nf : (A : Type 0) (x : A) → Id A x x → A\nf A x a = one x PAIRS",
        "twin : {A : Type 0} {a : A} → Id A a a → Id (Bx A A) (bx a a) (bx a a)\ntwin p = refl\n\nf : (x : Bool) (a : Id Bool x x) → Tk PAIRS → Bool\nf x a t = x",
        "{ \"native-extensions\": [\"nat\", \"char\", \"string\"], \"name\": \"pr\" }\n",
        "{as_written}"
        "{err}"
        "{other}"
        "{out}"
        "{out}"
        "{out}{err}"
        "{own}"
        "{swap}"
        "λ \"\\u{5c}nat\". \\nat 0",
        &BASE.replace("true ↦ false | false ↦ true", "true ↦ true | false ↦ false"),
        (
        (0..n).fold(format!("({leaf})"), |t, _| format!("({of} {t} {t})"))
        )
        ),
        );
        );
        );
        .collect();
        .map(|k| format!("f{k} : Bool → Bool\nf{k} b = not (not b)\n\n"))
        // (a row that has its type where the face around it holds)
        // (a value that stands once by its variable and once written out, inside calls that are alike)
        // (a written `let` whose value has its type from its place does not stand for the same text at another type)
        // (and in a face, a path, a `coe` and the rows of a system)
        // (another module's name for it, a private row, a module, a name at the levels of its line, and no name)
        // (constructors and tuples, which have their types from their places)
        // (of a core file too a name picks one declaration)
        // (the last through a module that the file does not import)
        // (two faces with one text, whose parts have other types there)
        // (two path constructors whose faces are one text over fields of other types)
        // (under a λ in a field)
        // (under faces with two clauses and with none, in a tube, and in the line of a `tcoe`, whose form is read)
        ["A", "C", "E", "Q", "X", "Z"].map(|m| first.find(&format!("sealed \"pr.{m}.g\"")));
        all = format!("{m}.g ({all})");
        as_written.contains("\"pr.Base.false\" \"pr.Base.true\" x"),
        assert!(
        assert!(printed.len() < 100_000, "{item}");
        assert!(whole.ends_with(&p.printed(asked)), "{whole}");
        assert_eq!(
        assert_eq!(code, 0, "{args:?}: {err}");
        assert_eq!(code, 0, "{err}");
        assert_eq!(code, 0, "{whole}\n{out}{err}");
        assert_eq!(err, "", "{args:?}");
        assert_eq!(fresh.0, 0, "{name}: {}", fresh.2);
        assert_eq!(not.0, 0, "{cmd}: {}", not.2);
        assert_eq!(ours.iter().filter(is_a_literal).count(), 1, "{text}");
        assert_eq!(p.antt(&["check", "long.core.antt"]).0, 0, "{item}");
        assert_eq!(p.printed(&["whole.core.antt"]), whole);
        assert_eq!(text, first, "-j {jobs}: {err}");
        body.split_once(" = ").expect("an equation").1.to_string()
        code == 0 && out.contains("sealed \"pr.Main.swap\" : "),
        code == 0 && out.starts_with("\"Prim.Equiv\" {"),
        common::write(self.dir.join(file), text).expect("write");
        err.contains("not every declaration of src/Main.antt was admitted"),
        for name in ["flip", "pr.Face.true", "Face", "U", "turn turn"] {
        for name in ["turn", "Face.flip", "pr.Face.B.not", "pr.Far.F.B.not"] {
        for run in ["cold", "warm"] {
        for run in ["cold", "warm"] {
        format!("(one {{A = L i}} {{B = L i}} {t} {t})")
        let (_, text, err) = p.antt(&["print", "--standalone", "-j", jobs, "src/Main.antt"]);
        let (code, out, err) = p.antt(&["check", "whole.core.antt"]);
        let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", name]);
        let (code, text, err) = self.antt(&[&["print", "--no-cache"], args].concat());
        let _ = std::fs::remove_dir_all(&self.dir);
        let body = out.lines().nth(1).expect("two lines").to_string();
        let dir =
        let fresh = p.antt(&["type", "--no-cache", file, name]);
        let fresh = p.printed(&["src/Top.antt", name]);
        let is_a_literal = |t: &&(_, _)| matches!(t.0, antt_text::lexer::Tok::Lit(..));
        let more = if k % 2 == 0 { &*slow } else { "" };
        let not = asked(cmd, "pr.Base.not");
        let ours = antt_text::lexer::lex(text, 0, text.len()).expect("it is read");
        let out = Command::new(common::antt_program())
        let p = Project { dir };
        let printed = p.printed(&["--standalone", "src/Main.antt"]);
        let text =
        let text = format!("from pr.Base use Bool, true\n\npub a : Bool\na = true\n\n{refused}");
        let whole = p.printed(&[&["--standalone"], asked].concat());
        other.contains("\"pr.Base.true\" \"pr.Base.false\" x"),
        out.contains("sealed \"pr.Main.swap\" : ") && !out.contains("pr.Main.bad"),
        own.contains("sealed \"pr.Main.swap\" : ") && !own.contains("data \"pr.Base.Bool\""),
        p
        p.printed(&["src/Main.antt", "and"]),
        p.printed(&["src/Main.antt", "pr.Base.Bool"])
        p.printed(&["src/Main.antt", "pr.Base.not"]),
        p.printed(&["src/Main.antt", "pr.Base.true"]),
        p.printed(&["src/Main.antt", "Pt"]),
        p.write(
        p.write("antt-project.json", "{ \"name\": \"pr\" }\n");
        p.write("long.core.antt", &printed);
        p.write("src/Base.antt", BASE);
        p.write("src/Main.antt", MAIN);
        p.write("whole.core.antt", &whole);
        p.write(&format!("src/{m}.antt"), &text);
        p.write(&format!("src/{m}.antt"), &text);
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        swap.contains(
        text
        tree("pr", &dead, 9)
        uses += &format!("use pr.{m}\n");
        }
        }
        }
        }
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (`not` is not unfolded, and the `where` function is an item of its own)
    // (a module spelled like the type, whose `true` the constructor covers)
    // (as an argument it stands in parentheses)
    // (so is it where the refused declaration itself is asked for, and the words say why it is not there)
    // a cached file is listed whole
    // a constructor's name prints the data type that declares it
    // a refused declaration is not in the kernel; the rest of the file is printed, and the exit status is the check's
    // another module's, by the name that is printed
    // over the cache the print is the same, and a note says what it rests on
    // what is built into the kernel is printed where it is asked for, and a note says what it is
    ] {
    ] {
    ]);
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(body("one").ends_with(" (\\nat 0)"), "{}", body("one"));
    assert!(code == 0 && printed.contains(&nest), "{printed}");
    assert!(code == 3 && err.contains("as a tree"), "{err}");
    assert!(err.contains("built into the kernel"), "{err}");
    assert!(err.contains("named `nothing`"), "{err}");
    assert!(err.contains("not every declaration was admitted"), "{err}");
    assert!(err.contains("on trust, from the cache"), "{err}");
    assert!(err.contains("this print may not check by itself"), "{err}");
    assert!(p.printed(&["dead.core.antt", "f"]).contains("hcom"));
    assert!(places.is_sorted() && places[0].is_some(), "{first}");
    assert!(private.contains("private"), "{private}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((code, &cached), (0, &fresh), "{err}");
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert_eq!(asked("print", "Bool.true"), asked("print", "pr.Base.Bool"));
    assert_eq!(asked("type", "Bool.true").0, 2);
    assert_eq!(body("ident"), "λ x. x");
    assert_eq!(body("konst"), "λ x. \\string \"x\"");
    assert_eq!(code, 0, "{err}");
    assert_eq!(code, 1, "{err}");
    assert_eq!(code, 1, "{err}");
    assert_eq!(code, 2, "{err}");
    assert_eq!(p.antt(&["check", "."]).0, 0);
    assert_eq!(p.printed(&["fam.core.antt"]), printed);
    assert_eq!(printed.matches(" ↦ b] []\n").count(), 2, "{printed}");
    dir: PathBuf,
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Project {
    fn printed(&self, args: &[&str]) -> String {
    fn write(&self, file: &str, text: &str) {
    for (file, name) in [("src/Top.antt", "b"), ("src/Par.antt", "Kid.hidden")] {
    for (k, m) in ["Z", "A", "Q", "C", "X", "E"].iter().enumerate() {
    for asked in [&["src/Main.antt"][..], &["src/Main.antt", "swap"]] {
    for cmd in ["type", "nf", "print"] {
    for item in [
    for jobs in ["4", "1", "4"] {
    for m in ["One", "Two"] {
    for name in ["V", "v0", "mk", "b", "pr.Deep.x"] {
    for text in [
    let (_, _, private) = asked("type", "pr.Face.true");
    let (code, _, err) = p.antt(&["check", "whole.core.antt"]);
    let (code, _, err) = p.antt(&["print", "cache/pr.Main.oantt", "swap"]);
    let (code, _, err) = p.antt(&["type", "--no-cache", "src/Main.antt", "g"]);
    let (code, cached, err) = p.antt(&["print", "src/Main.antt"]);
    let (code, out, _) = p.antt(&["print", "--no-cache", "src/Main.antt", "swap"]);
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", "bad"]);
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", "nothing"]);
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", "Prim.Equiv"]);
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt"]);
    let (code, printed, _) = p.antt(&["type", "--no-cache", "src/Main.antt", "f"]);
    let (code, whole, err) = p.antt(&[
    let (mut uses, mut all) = (String::new(), String::from("true"));
    let above = "from pr.Base use Bool\n\ndata Bx (A B : Type 0) : Type 0 where\n  bx : A → B → Bx A B\n\n\
    let as_written = p.printed(&["src/Base.antt", "not"]);
    let asked = |cmd, name| p.antt(&[cmd, "--no-cache", "src/Top.antt", name]);
    let at = (0..11).fold("(h i)".to_string(), |t, _| {
    let body = |name: &str| {
    let chain = |f: &str, x: &str, n| (0..n).fold(x.to_string(), |t, _| format!("({f} {t})"));
    let dead = format!("g (d c0) (nd c0 {})", tree("nd", "c0", 4));
    let fam = "data Fam : Bool → Type 0 where\n  at : (b : Bool) → Fam ([ 0 = 0 ↦ b ])\n  along : (b : Bool) (i : 𝕀) → Fam ([ 0 = 0 ↦ b ]) [ ]\n";
    let first = p.printed(&["--standalone", "-j", "1", "src/Main.antt"]);
    let fresh = p.printed(&["src/Main.antt"]);
    let main = format!("from pr.Base use Bool, true\n{uses}\nall : Bool\nall = {all}\n");
    let nest = format!("{}a{}", "(dup ".repeat(23), ")".repeat(23));
    let nest = format!("{}x{}", "(dup ".repeat(40), ")".repeat(40));
    let other = p.printed(&["src/Base.antt", "not"]);
    let own = p.printed(&["src/Main.antt"]);
    let p = Project::new("cases");
    let p = Project::new("dead");
    let p = Project::new("file");
    let p = Project::new("graph");
    let p = Project::new("literals");
    let p = Project::new("long");
    let p = Project::new("names");
    let p = Project::new("one");
    let p = Project::new("order");
    let p = Project::new("print-cached");
    let p = Project::new("said");
    let p = Project::new("system");
    let p = Project::new("type-cached");
    let places =
    let printed = p.printed(&["--standalone", "src/Main.antt"]);
    let refused = "pub no : Bool\nno = Bool\n";
    let slow: String = (0..400)
    let swap = p.printed(&["src/Main.antt", "swap"]);
    let text = "from pr.Base use Bool\n\nabbrev dup : {A : Type 0} → A → A × A\ndup x = (x, x)\n\nF : {A : Type 0} → A → Type 0\nF x = Bool\n\n\
    let text = format!(
    let tree = (0..5).fold("q0".to_string(), |t, _| format!("(q2 {t} {t})"));
    let tree = |of: &str, leaf: &str, n| {
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write(
    p.write("dead.core.antt", &text);
    p.write("fam.core.antt", &printed);
    p.write("src/Bool.antt", "abbrev pub true : Type 1\ntrue = Type 0\n");
    p.write("src/Deep.antt", "pub x : Type 1\nx = Type 0\n");
    p.write("src/Far.antt", "pub use pr.Face as F\n");
    p.write("src/Main.antt", &format!("from pr.Base use Bool\n\n{fam}"));
    p.write("src/Main.antt", &format!("{MAIN}\nbad : Bool\nbad = Pt\n"));
    p.write("src/Main.antt", &main);
    p.write("src/Main.antt", &text.replace("NEST", &nest));
    p.write("src/Main.antt", MAIN);
    p.write("src/Par.antt", "from pr.Par.Kid use a\n");
    p.write("whole.core.antt", &whole);
    std::fs::create_dir(p.dir.join("src/Par")).expect("mkdir");
    }
    }
    }
    }
    }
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
  false : Bool
  go : Bool → Pt
  go b = record { x = not p.y ; y = b }
  true : Bool
  x : Bool
  y : Bool
"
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt print FILE.antt [NAME]`: what the kernel holds of a surface file, as core text (`crates/antt-text/src/lib.rs`). It is for whoever wants
//! of core text here, and by trees over a whole library in `crates/antt-export/tests/reads_back.rs`.
//! to see which term antt took a text for. What it prints is only text, so the tests hand it back: to antt's reader
/// `antt type` of a statement that is a graph prints it if its size lies in what the print leaves out, and else says that it is too long.
/// `λ x̄.` that eliminator applied. An `elim b [ … ]` with no motive binds its scrutinee by a `let`.
/// A function by clauses binds its eliminator by a `let`, `and.elim`, whose motive and cases bind again what stands after the matched argument, and is
/// A native literal is written so that it can be taken for nothing else. In core text `"x"` is the name `x`, and `0` is an end of the interval: written
/// A system at the end of a constructor's type is read as its boundary. So behind an index that is a system the empty boundary is printed, and the print checks.
/// An abstract definition is a symbol, its body under a name of its own, and a sealed constant that equals the body where the symbol holds.
/// An item that is too long as a tree is printed with a `let` for each large part that it repeats, and the print checks.
/// as its extension writes it, the constant function at the text "x" would print as the identity. The mark is a bare backslash. antt's
/// as the file's rest on them, first; and then the text is a core file that antt checks by itself, and prints as it stands.
/// NAME may be written as the end of the file could write it: as it is imported, behind a qualifier, or by a path through modules that pass it on.
/// Of a file: the items of its own declarations, and not those of the modules that it imports. With `--standalone`: those too, as far
/// Of one declaration: its item as the kernel holds it, nothing unfolded and nothing left out, with what antt made beside it.
/// Over the cache `antt type` answers as without it: where imports are elaborated on threads, and of a child's private definition.
/// reader takes it for a literal's, and the reference checker refuses it. `antt check` binds no extension in a core file, so it refuses such a print; a note says so.
/// So does `antt print` of a name: of a type over a definition that is named after it, and of what only an import imports.
/// Two texts that differ in one case of an `elim` have two prints: the print is of the term, and shows which case got which side.
/// Under a face that cannot hold a text need have no type, and a long one is printed all the same.
/// What a file rests on is listed in one order, however its modules came in: from their texts or the cache, in one process or several.
/// What is not there is said, and what is only partly there.
\"pr.Main.and.@unfolding\" : \"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\"
\"pr.Main.and.@unfolding\" = let \"and.@elim\" : \"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\" = elim \"pr.Base.Bool\" {0} (λ x. \"pr.Base.Bool\" → \"pr.Base.Bool\") (λ b. b) (λ b. \"pr.Base.false\") in λ x b. \"and.@elim\" x b
abbrev pub not : Bool → Bool
and : Bool → Bool → Bool
and false b = false
and true b = b
const BASE: &str = "\
const MAIN: &str = "\
fn a_file_is_printed_alone_or_with_all_that_it_rests_on() {
fn a_long_text_under_a_false_face_is_printed() {
fn a_name_is_read_as_the_file_reads_it() {
fn a_native_literal_is_taken_for_nothing_else() {
fn a_print_is_the_same_over_the_cache() {
fn a_type_is_the_same_over_the_cache() {
fn an_index_that_is_a_system_is_not_taken_for_the_boundary() {
fn one_declaration_is_printed_as_the_kernel_holds_it() {
fn the_type_of_a_statement_that_is_a_graph_ends() {
fn what_a_case_was_read_as_shows() {
fn what_a_file_rests_on_stands_in_one_order() {
fn what_a_long_item_repeats_is_bound_by_lets() {
fn what_cannot_be_printed_is_said() {
from pr.Base use Bool, true, false, not
impl Drop for Project {
impl Project {
mod common;
not b = elim b [ true ↦ false | false ↦ true ]
pub data Bool : Type 0 where
record Pt : Type 0 where
sealed \"pr.Main.and\" : Sub (\"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\") [Υ \"pr.Main.@{and}\" ↦ \"pr.Main.and.@unfolding\"]
struct Project {
swap : Pt → Pt
swap p = go p.x where
symbol \"pr.Main.@{and}\" ≤ ⊤
use std::path::PathBuf;
use std::process::Command;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
