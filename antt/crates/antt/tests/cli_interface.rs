








































                    held("D", "data", true),
                    held("kept", "definition", true),
                    held("rs", "ruleset", true)
                    held("U", "definition", false),
                    named("D", "l.own.D"),
                    named("f", "l.f"),
                    named("rs", "l.own.rs")
                "l",
                "l",
                "l",
                "l.own",
                0,
                1,
                [
                [
                []
                [held("f", "definition", true)],
                ]
                ],
                assert_ne!(antt(&room.0, &[asks, &of].concat()).0, Some(0));
            "no interface is written over it",
            "{args:?}: {said}"
            &["interface", "a", file],
            &["nf"],
            &["print", "--standalone"],
            &["print"],
            &["type"][..],
            .iter()
            .map(|it| format!(r#""{}": "../{it}.iantt""#, &it[..1]));
            2,
            [
            [
            ],
            ],
            assert_ne!(antt(&room.0, &["type", file, name]).0, Some(0));
            ended == Some(code) && said.contains(words),
            for of in [["q/src/Lib.antt", "out"], ["top/src/Lib.antt", "q.out"]] {
            let file = format!("{it}.iantt");
            let record = std::fs::read(room.0.join(file + ".record"));
            let record = std::fs::read(self.0.join(format!("{it}.iantt.record")));
            room.is(&["interface", "--allow-axioms", "m.ax", it, &file], 0, "");
            room.write(&format!("records/{it}"), record.expect("written"));
            self.write(&format!("records/{it}"), record.expect("written"));
            }
        "0 rejected",
        "\"linked\": true",
        "\"refused\":\"the interface is damaged",
        "a read an interface that no step wrote",
        "abbrev pub g : Unit {0}\ng = f.b\n",
        "abbrev T : record { T : Type 0 } → Type 0\nT r = Unit {0}\n\npub k : Unit {0}\nk = tt\n";
        "from l use N, z, s\n\nabbrev c : N\nc = s z\n",
        "g",
        "l",
        "l",
        "l/Lib.antt",
        "l/own.antt",
        "mod own\n{-\npub from l.own use kept\n-}\npub from l.own use D, d, rs\n\npub f : l.own.kept → D\nf _ = D.d\n",
        "no interface was written",
        "no interface was written",
        "pub data D : Type 0 where\n  d : D\n\nabbrev U : Type 0\nU = Unit {0}\n\nabbrev pub kept : Type 0\nkept = U\n\npub unused : D\nunused = d\n\npub ruleset rs = kept\n",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n",
        "pub mod X\n\nkeep : Type 0\nkeep = X.T\n",
        "q",
        "q",
        "q/src/Lib.antt",
        "q/src/V.antt",
        "q1",
        "q2",
        "top",
        "top",
        "top",
        "top",
        "was not handed",
        "y : Unit {0}\ny = let x = a.mk in tt\n",
        &["a"],
        &["check", "--interfaces", "o/src/Lib.antt"],
        &["interface", "a", "a.iantt"],
        &["interface", "l/a", "no.iantt"],
        &["l"],
        &["nf", "--interfaces", "l/b.antt", "y"],
        &["print", "--json", "l.iantt"],
        &["q2", "a", "b"],
        &["r"],
        &["report", "--recheck-links", "records", "top"],
        &[],
        &[],
        &format!("abbrev s : Unit {{0}}\ns = tt\n\n{k}s\n"),
        ("q/src/K", "", "⊥"),
        ("q/src/V", "pub mod U\n\n", "Unit {0}"),
        );
        );
        .args(args)
        .current_dir(root)
        .env("ANTT_CACHE_DIR", root.join("cache"))
        .expect("run antt");
        .output()
        0,
        0,
        1,
        1,
        2,
        2,
        3,
        ["root", "module", "part", "holds", "names"].map(|key| it[key].clone())
        ] {
        ])
        _ = std::fs::remove_file(room.0.join("q/src/K/U.antt"));
        assert!(
        assert!(!antt(&room.0, &["check", "q/src"]).1.contains("(d).T"));
        b"abbrev pub T : Type 0\nT = Unit {0}\n-- \xff\n",
        for [file, name] in [["q/src/Lib.antt", "out"], ["top/src/Lib.antt", "q.out"]] {
        for asks in [
        for it in steps {
        for it in these {
        format!("{records}{star}\nbad : ⊥\nbad = tt\n"),
        is(&["check", "--interfaces", path], 0, "not rechecked");
        is(&["check", path], 1, "");
        is(&no_cache, 2, "is an interface");
        it[..head].windows(4).rposition(|it| it == b"\x03t.N")
        json!([
        json!(Vec::from_iter(lines)),
        let (ended, said) = antt(&self.0, args);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(room.0.join("q/src/K"));
        let _ = std::fs::remove_dir_all(self.0.join("records"));
        let a = format!("{uses}pub f : T → {t}\nunfolding T\nf x = x\n");
        let at = self.0.join(file);
        let file = format!("{it}.iantt");
        let flags = ["--allow-axioms", "m.ax", "--recheck-links", "records"];
        let head = it.windows(15).position(|it| it == b"--@ module t.N\n")?;
        let it: serde_json::Value = serde_json::from_str(it).expect("JSON");
        let mounts = over
        let mounts = Vec::from_iter(mounts).join(", ");
        let n = format!("{types}\nunfoldable pub T : Type 0\nT = {t}\n");
        let no_cache = ["check", "--interfaces", "--no-cache", path];
        let project = format!(r#"{{"name": "{at}", "mounts": {{"q": "../q"{mounts}}}}}"#);
        let project = format!(r#"{{"name": "{it}", "mounts": {{"q": "../q"{more}}}}}"#);
        let project = format!(r#"{{"name": "{it}", "mounts": {{"q": "../q"{more}}}}}"#);
        let project = format!(r#"{{"name": "{name}", "mounts": {{{mounts}}}}}"#);
        let record = std::fs::read(room.0.join(file + ".record"));
        let record = std::fs::read(room.0.join(format!("{file}.record")));
        let record = std::fs::read(room.0.join(format!("{it}.iantt.record")));
        let root = std::env::temp_dir().join(format!("antt-{test}-{}", std::process::id()));
        let text = format!("pub mod C\n\npub F : Type 0\nF = {body}\n");
        let text = format!("{line}pub F : Type 0\nF = {body}\n");
        let types = "abbrev pub E : Type 0\nE = ⊥\n\nabbrev pub U : Type 0\nU = Unit {0}\n";
        let uses = format!("from t.N use T, {t}\n\n");
        let z = format!("{uses}pub g : {g}\nunfolding T\ng = tt\n");
        r#", "f": "../f""#,
        r#"{"name": "top", "mounts": {"m": "../m.iantt", "r": "../r.iantt", "q": "../q"}}"#;
        Room(root)
        room.is(
        room.is(&["check", "--no-cache", "q/src/Lib.antt"], 1, "`(d).T`");
        room.is(&["check", "q/src"], 1, stop);
        room.is(&["interface", "--allow-axioms", "q.ax", it, &file], 0, "");
        room.is(&["interface", "q", "q.iantt"], 1, "no interface");
        room.is(&["interface", "t", "t.iantt"], 0, "");
        room.is(&["interface", step, &format!("{step}.iantt")], 0, "");
        room.is(&["interface", step, &format!("{step}.iantt")], 0, "");
        room.is(&[&["check", "top"], &flags[..]].concat(), code, words);
        room.is(&allowed(&["interface", it, file]), 0, "");
        room.library("t", "t", &[], "pub mod A\npub mod N\npub mod Z\n");
        room.library(at, at, &[], text);
        room.step("q", "q", &[], "pub mod A\npub mod B\n");
        room.write("q/src/B/Lib.antt", text);
        room.write("q/src/K/Lib.antt", text);
        room.write("q/src/Lib.antt", text);
        room.write("q/src/X.antt", x);
        room.write("t/src/A.antt", a);
        room.write("t/src/N.antt", n);
        room.write("t/src/Z.antt", z);
        room.write(&format!("records/{it}"), record.expect("written"));
        room.write(&format!("records/{}", it.len()), record.expect("written"));
        room.write(&format!("records/{}", it.len()), record.expect("written"));
        room.write(&format!("{at}/antt-project.json"), project);
        room.write(&format!("{it}/antt-project.json"), project);
        room.write(&format!("{it}/antt-project.json"), project);
        self.is(&["check", "--interfaces", "top"], 0, "not rechecked");
        self.is(&["check", "--recheck-links", "records", "top"], code, words);
        self.is(&["interface", at, &format!("{at}.iantt")], 0, "");
        self.library(at, name, over, text);
        self.write(&format!("{at}/antt-project.json"), project);
        self.write(&format!("{at}/src/Lib.antt"), text);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::read(room.0.join("q.iantt")).expect("written")
        std::fs::read(room.0.join("t.iantt")).expect("written")
        std::fs::remove_dir_all(room.0.join(it)).expect("a folder");
        std::fs::remove_dir_all(room.0.join(step)).expect("removed");
        std::fs::remove_dir_all(room.0.join(step)).expect("removed");
        std::fs::write(at, text).expect("written");
        std::os::unix::fs::symlink("kept", room.0.join(link)).expect("a link");
        |spelling, name| json!({"spelling": spelling, "name": name, "pub": true, "module": false});
        }
        }
        }
        }
    #[track_caller]
    #[track_caller]
    (out.status.code(), String::from_utf8_lossy(&said).into())
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (a folder on the way need be no module)
    // (a limit cuts short the reading that finds the paths, so that `d` is not fetched)
    // (a nearer name hides the library, which is then not asked for)
    // (an interface that no line names is not read)
    // (or an error that stops the file does)
    /// `top` is accepted on trust, and fares so under the records of `steps`.
    /// The library `name` in the folder `at`, over the interfaces of the folders `over`, each mounted at its first letter.
    [false, true].into_iter().for_each(module_to_record);
    ] {
    assert!(!antt(&room.0, &["check", "q/src"]).1.contains(stop));
    assert!(!report.contains("\"plugins\""), "{report}");
    assert!(!root.join("no.iantt").exists());
    assert!(written() == written());
    assert_eq!(
    assert_eq!(ended, Some(0), "{said}");
    assert_eq!(part_of_n(&other), Some(copied));
    assert_eq!(std::fs::read(room.0.join("kept")).expect("there"), b"mine");
    assert_eq!(verdicts(&report), verdicts(&cold));
    bytes[40] ^= 1;
    fn is(&self, args: &[&str], code: i32, words: &str) {
    fn library(&self, at: &str, name: &str, over: &[&str], text: &str) {
    fn links(&self, steps: &[&str], code: i32, words: &str) {
    fn new(test: &str) -> Room {
    fn step(&self, at: &str, name: &str, over: &[&str], text: &str) {
    fn write(&self, file: &str, text: impl AsRef<[u8]>) {
    for (it, file) in [("q/src/K", "q/src/K.iantt"), ("q", "q.iantt")] {
    for (it, more) in [("f", ""), ("top", r#", "f": "../f.iantt""#)] {
    for (it, more) in [("r", ""), ("top", r#", "r": "../r.iantt""#)] {
    for (step, body) in [("q/src/U", "Unit {0}"), ("q/src/B", "⊥")] {
    for (step, line, body) in [
    for file in ["a/src/Lib.antt", "a/antt-project.json"] {
    for it in ["q/src/K/U", "q/src/K", "q"] {
    for it in ["r", "q1", "a", "X"] {
    for link in ["q.iantt", "q.iantt.record"] {
    for path in ["l", "l/b.antt"] {
    for text in [deep, stopped, plain.into()] {
    if left_lying {
    is(
    is(
    is(
    is(&["check", "--interfaces", "l"], 0, "");
    is(&["interface", "l", "l.iantt"], 0, "");
    is(&["interface", "l/a", "l/a.iantt"], 0, "");
    is(&check, 2, "a.iantt: it is no interface");
    let (_, cold) = antt(&room.0, &["report", "--no-cache", "q"]);
    let (_, report) = antt(root, &["report", "--interfaces", "o"]);
    let (_, said) = antt(&room.0, &["report", "q"]);
    let (a, b) = ("l3a5b930acaf2", "l3ba17b2e4978");
    let (ended, said) = antt(&room.0, &["print", "--json", "l.iantt"]);
    let (other, whole) = (state("E", "Unit {0}"), state("U", "T"));
    let (root, write) = (&room.0, |file: &str, text: &str| room.write(file, text));
    let [from, to] = ["(", ")"].map(|it| it.repeat(600_000));
    let allowed = |args: &[&'static str]| [args, &["--allow-axioms", "q.K.ax"]].concat();
    let allowed = |args: &[&'static str]| [args, &["--allow-axioms", "q.X.ax"]].concat();
    let apart = "axiom pub B : Type 0\n\npub data Y : Type 0 where\n  y : Y\n\npub data X : Type 0 where\n  x : B → X\n";
    let block = "from r use g\n\npub mod X where\n  abbrev pub T : Type 0\n  unfolding g\n  T = Unit {0}\n\n  pub mk : T\n  unfolding g\n  mk = tt\n";
    let boom = "pub boom : ⊥\nboom = t.A.f t.Z.g\n";
    let both = "mutual\n  pub data Y : Type 0 where\n    y : Y\n\n  pub data X : Type 0 where\n    x : Y → X\n";
    let both = r#", "f": "../f.iantt", "g": "../g.iantt""#;
    let check = ["check", "--interfaces", "-j", "1", "top"];
    let check = ["check", "--interfaces", "l/b.antt"];
    let check = ["check", "--interfaces", "l/top.antt"];
    let check = ["check", "--interfaces", "top/src"];
    let check = ["check", "top/src"];
    let check = allowed(&["check", "--interfaces", "top"]);
    let check = allowed(&["check", "--recheck-links", "records", "top/src"]);
    let child =
    let cold: serde_json::Value = serde_json::from_str(&cold).expect("JSON");
    let copied = part_of_n(&whole).expect("it is there");
    let deep = format!("{records}{star}\nZ : Type 1\nZ = {from}Type 0{to}\n");
    let file = "from r use g\n\nabbrev pub T : Type 0\nunfolding g\nT = ⊥\n\npub out : T → ⊥\nunfolding g\nout x = x\n";
    let flags = ["--allow-axioms", "q.ax", "--recheck-links", "records"];
    let held = |name, kind, public| json!({"name": name, "kind": kind, "pub": public});
    let is = |args: &[&str], code: i32, words: &str| room.is(args, code, words);
    let k = "abbrev pub k : Unit {0}\nk = ";
    let lies = |it: &str| std::fs::copy(room.0.join(it), room.0.join("q/src/U.iantt"));
    let lines = said.lines().map(|it| {
    let linked = ["check", "--recheck-links", "records", "top"];
    let links = |code, words| {
    let local = "U : In → Type 0\nU d = d.T\n";
    let m = "pub v : q.U.S → ⊥\nv x = x\n\nw : Type 1\nw = q.X\n";
    let mount = r#"{"name": "o", "mounts": {"l": "../l.iantt"}}"#;
    let mounts = r#"{"a": "../a.iantt", "q": "../q2", "r": "../r.iantt"}"#;
    let mut bytes = std::fs::read(room.0.join("l.iantt")).expect("written");
    let named =
    let nf = ["nf", "--shared", "--interfaces", "top/src/Lib.antt", "c"];
    let now = "pub w : Unit {0}\nw = tt\n\npub ruleset s = (w)\n";
    let out = Command::new(common::antt_program())
    let over = |at: &str, mounts: &str, text: &str| {
    let part_of_n = |it: &[u8]| {
    let passes = "pub use q.K.U as W\n\npub f : q.K.F → q.K.F\nf x = x\n";
    let plain = "pub out : Type 1\nout = Type 0\n\naxiom zz : ⊥\nunfolding out\n";
    let probe = "record X : Type 1 where\n  p : Out\n  open p use *\n  v : {! d.T !}\n";
    let project =
    let project = format!(r#"{{"name": "top", "mounts": {mounts}}}"#);
    let project = r#"{"name": "c", "mounts": {"q": "../q"}}"#;
    let project = r#"{"name": "g", "mounts": {"q": "../q1"}}"#;
    let project = r#"{"name": "q", "mounts": {"d": "../d"}}"#;
    let project = r#"{"name": "r", "mounts": {"q": "../q1"}}"#;
    let project = r#"{"name": "r", "mounts": {"q": "../q1"}}"#;
    let project = r#"{"name": "top", "mounts": {"a": "../a", "b": "../b"}}"#;
    let project = r#"{"name": "top", "mounts": {"q": "../q", "q.A.W": "../e"}}"#;
    let project = r#"{"name": "top", "mounts": {"q": "../q"}}"#;
    let project = r#"{"name": "top", "mounts": {"q": "../q"}}"#;
    let project = r#"{"name": "top", "mounts": {"q": "../q"}}"#;
    let project = r#"{"name": "top", "mounts": {"q": "../q"}}"#;
    let project = r#"{"name": "top", "mounts": {"q": "../q.iantt", "q.W": "../e"}}"#;
    let r = "pub T : Type 0\nT = q.U\n\npub out : T → ⊥\nunfolding T\nout x = x\n";
    let record = "pub mod U\n\npub record X : Type 1 where\n  pub T : Type 0\n";
    let record = "pub record X : Type 1 where\n  pub T : Type 0\n";
    let record = "pub record X : Type 1 where\n  pub T : Type 0\n";
    let record = std::fs::read(room.0.join("t.iantt.record"));
    let records = "record In : Type 1 where\n  T : Type 0\n\nrecord Out : Type 1 where\n  d : In\n  no : d.T → ⊥\n\n";
    let report: serde_json::Value = serde_json::from_str(&said).expect("JSON");
    let room = Room::new("axiom-folders");
    let room = Room::new("axiom-texts");
    let room = Room::new("axiom-unread");
    let room = Room::new("block-to-module");
    let room = Room::new("block-under-child");
    let room = Room::new("copies-apart");
    let room = Room::new("facade");
    let room = Room::new("half-copied");
    let room = Room::new("home");
    let room = Room::new("interface");
    let room = Room::new("left-over");
    let room = Room::new("link");
    let room = Room::new("mount-below-unread");
    let room = Room::new("mount-on-a-child");
    let room = Room::new("nf-shared");
    let room = Room::new("no-root");
    let room = Room::new("one-number");
    let room = Room::new("one-tree");
    let room = Room::new("over-a-source");
    let room = Room::new("partless");
    let room = Room::new("printed");
    let room = Room::new("row-home");
    let room = Room::new("second-sort");
    let room = Room::new("set-for-item");
    let room = Room::new("through");
    let room = Room::new("two-states");
    let room = Room::new("warm");
    let room = Room::new(&format!("module-to-record-{left_lying}"));
    let root = room.0.join("d/src/Lib.antt");
    let s = "abbrev pub S : Type 0\nS = q.X.T (record { T = ⊥ })\n";
    let said = [out.stdout, out.stderr].concat();
    let star = "record X : Type 1 where\n  p : Out\n  open p use *\n  v : d.T\n\nout : X → ⊥\nout x = x.p.no x.v\n";
    let state = |t: &str, g: &str| {
    let steps = |these: &[&str]| {
    let stop = "`d.T`: module `d`";
    let stopped = format!("{records}{star}\naxiom zz : In\nunfolding out\n");
    let stops = || {
    let text = "y : f.T (record { T = ⊥ })\ny = tt\n\nw : Unit {0}\nw = g.g\n";
    let torn = [&other[..copied], &whole[copied..]].concat();
    let u = |is: &str| format!("abbrev pub U : Type 0\nU = {is}\n");
    let verdicts = |it: &serde_json::Value| it.to_string().matches("rejected:user").count();
    let written = || {
    let x = "abbrev pub T : record { T : Type 0 } → Type 0\nT r = Unit {0}\n";
    lies("U1.iantt").expect("written");
    lies("U2.iantt").expect("written");
    links(0, "of one build");
    links(2, "a text of q that nothing here can confirm");
    links(2, "r and q did not read the same text");
    links(2, "r and this check did not read the same text");
    over(
    over("f", "", "abbrev pub b : Unit {0}\nb = q.X.k\n");
    over("f", "", "pub from q use X.T\n");
    over("top", both, text);
    room.is(
    room.is(
    room.is(
    room.is(&["check", "--interfaces", "a"], 0, "--no-cache is refused");
    room.is(&["check", "--interfaces", "top"], 0, "");
    room.is(&["check", "--interfaces", "top"], 1, "cannot be used");
    room.is(&["check", "--interfaces", "top"], 1, "declares a child too");
    room.is(&["check", "--interfaces", "top"], 1, "is a `ruleset`");
    room.is(&["check", "--interfaces", "top"], 1, "is private");
    room.is(&["check", "--interfaces", "top"], 1, "one state");
    room.is(&["check", "--interfaces", "top/src"], 0, "");
    room.is(&["check", "--interfaces", "top/src"], 0, "");
    room.is(&["check", "--recheck-links", "records", "top"], 1, "");
    room.is(&["check", "a"], 0, "");
    room.is(&["check", "q"], 0, "");
    room.is(&["check", "q/src"], 0, "");
    room.is(&["check", "q/src"], 0, "");
    room.is(&["check", "q/src"], 1, "TypeMismatch");
    room.is(&["check", "q/src"], 1, "TypeMismatch");
    room.is(&["check", "top"], 2, "give the same number");
    room.is(&["check", "top"], 2, "is an interface");
    room.is(&["interface", "c", "c.iantt"], 0, "");
    room.is(&["interface", "f", "f.iantt"], 0, "");
    room.is(&["interface", "f", "f.iantt"], 0, "");
    room.is(&["interface", "g", "g.iantt"], 0, "");
    room.is(&["interface", "g", "g.iantt"], 0, "");
    room.is(&["interface", "l", "l.iantt"], 0, "");
    room.is(&["interface", "l/b", "l/b.iantt"], 0, "");
    room.is(&["interface", "q", "q.iantt"], 0, "");
    room.is(&["interface", "q", "q.iantt"], 0, "");
    room.is(&["interface", "q", "q.iantt"], 3, "q.B cannot be shown");
    room.is(&["interface", "q/src/K", "K.iantt"], 2, "is left over");
    room.is(&["interface", "q1/src/U", "U1.iantt"], 0, "");
    room.is(&["interface", "q2/src/U", "U2.iantt"], 0, "");
    room.is(&["interface", "q2/src/X", "X.iantt"], 0, "");
    room.is(&["interface", "r", "r.iantt"], 0, "");
    room.is(&["print", "l.iantt"], 2, "as JSON only");
    room.is(&["type", "q/src/Lib.antt", "out"], 1, "no answer for `out`");
    room.is(&[&["check", "top"], &flags[..]].concat(), 0, "of one build");
    room.is(&allowed(&["interface", "q", "q.iantt"]), 0, "");
    room.is(&allowed(&["interface", "r", "r.iantt"]), 0, "");
    room.is(&check, 0, "");
    room.is(&check, 0, "");
    room.is(&check, 0, "of one build");
    room.is(&check, 0, "of one build");
    room.is(&check, 1, "`q` has no child module `X`");
    room.is(&check, 1, "as a block or type in it");
    room.is(&check, 1, "cannot be used");
    room.is(&check, 1, "declares a child too");
    room.is(&check, 1, "module `l.a`: no interface includes it");
    room.is(&check, 1, "mounted on a name of module `q.A`");
    room.is(&check, 1, "mounted on a name of module `q.B`");
    room.is(&check, 2, "did not read the same text");
    room.is(&check, 2, "did not read the same text");
    room.is(&linked, 2, "two steps checked q.X");
    room.is(&nf, 0, "c = s z");
    room.library(
    room.library(
    room.library(
    room.library(
    room.library("a", "a", &[], UNIT);
    room.library("a", a, &[], UNIT);
    room.library("b", b, &[], UNIT);
    room.library("c", "c", &[], "pub use q.X as W\n");
    room.library("d", "d", &[], UNIT);
    room.library("e", "e", &[], EMPTY);
    room.library("e", "e", &[], EMPTY);
    room.library("f", "f", &[], "pub from q.X use T\n");
    room.library("g", "g", &[], "abbrev pub j : Unit {0}\nj = q.k\n");
    room.library("m", "m", &["r"], "axiom pub ax : r.T\n");
    room.library("q", "q", &[], "pub mod A\npub mod B\n");
    room.library("q", "q", &[], "pub mod A\npub mod B\n");
    room.library("q", "q", &[], "pub mod A\npub mod G\npub mod Top\n");
    room.library("q", "q", &[], "pub mod A\npub mod K\npub mod V\n");
    room.library("q", "q", &[], "pub mod B\nmod U\n");
    room.library("q", "q", &[], "pub mod K\n");
    room.library("q", "q", &[], "pub mod K\n\naxiom pub ax : q.K.U.T\n");
    room.library("q", "q", &[], "pub mod K\npub mod V\n");
    room.library("q", "q", &[], "pub mod X\n");
    room.library("q", "q", &[], "pub mod X\n");
    room.library("q", "q", &[], "pub mod X\n");
    room.library("q", "q", &[], &format!("{records}{star}"));
    room.library("q", "q", &[], &u("Unit {0}"));
    room.library("q", "q", &[], &u("⊥"));
    room.library("q", "q", &[], record);
    room.library("q", "q", &[], record);
    room.library("q", "q", &[], record);
    room.library("q1", "q", &[], "pub mod U\npub mod X\n");
    room.library("q1", "q", &[], "pub mod X where\n  axiom pub ax : ⊥\n");
    room.library("q1", "q", &[], &u("⊥"));
    room.library("q2", "q", &[], record);
    room.library("r", "r", &[], "pub bad : ⊥\nbad = q.X.ax\n");
    room.library("r", "r", &[], "pub use q.B\n");
    room.library("r", "r", &[], r);
    room.library("top", "top", &["a", "b"], "boom : ⊥\nboom = b.out a.mk\n");
    room.library("top", "top", &["c", "q"], "");
    room.library("top", "top", &["m", "r"], "boom : ⊥\nboom = r.out m.ax\n");
    room.library("top", "top", &["q", "g"], "y : Unit {0}\ny = q.s\n");
    room.library("top", "top", &["q", "r"], "boom : ⊥\nboom = r.bad\n");
    room.library("top", "top", &["q"], "x : q.K.U.T\nx = q.ax\n");
    room.library("top", "top", &["t"], boom);
    room.library("top", "top", &[], "");
    room.library("top", "top", &[], "boom : ⊥\nboom = q.K.ax\n");
    room.library("top", "top", &[], "boom : ⊥\nboom = q.X.out a.mk\n");
    room.library("top", "top", &[], "mod M\n");
    room.library("top", "top", &[], "t : Type 1\nt = r.B.A.Z.z\n");
    room.library("top", "top", &[], "t : Unit {0}\nt = q.K.U.u\n");
    room.library("top", "top", &[], "use a\nuse b\n");
    room.library("top", "top", &[], "v : f.T → ⊥\nv x = x\n");
    room.library("top", "top", &[], "x : Type 0\nx = q.A.W.T\n");
    room.links(
    room.links(&["c", "q"], 0, "of one build");
    room.links(&["c", "q"], 2, "`mod` line for q.X");
    room.links(&["q1", "a"], 0, "of one build");
    room.links(&["q1", "q2", "a", "b"], 2, "two records for q");
    room.links(&["q2", "a", "b", "c"], 2, "lies below itself");
    room.links(&["q2", "b"], 2, "no step wrote");
    room.step(
    room.step("a", "a", &["q1", "r"], "pub mk : q.X.T\nmk = q.X.mk\n");
    room.step("a", "a", &["q1"], "pub mk : q.T\nmk = q.mk\n");
    room.step("a", "a", &["q2", "c"], "pub mk : q.T\nmk = c.mk\n");
    room.step("b", "b", &["q2"], "pub out : q.T → ⊥\nout = q.out\n");
    room.step("c", "c", &["q2", "a"], "pub mk : q.T\nmk = a.mk\n");
    room.step("q", "q", &[], "pub mod W\n");
    room.step("q", "q", &[], "pub mod Y\npub use Y as X\n");
    room.step("q", "q", &[], now);
    room.step("q", "q", &[], UNIT);
    room.step("q1", "q", &["r"], block);
    room.step("q1", "q", &[], UNIT);
    room.step("q2", "q", &[], EMPTY);
    room.step("r", "r", &[], "unfoldable pub g : Unit {0}\ng = tt\n");
    room.write(
    room.write(
    room.write(
    room.write(
    room.write("a/src/Lib.antt", "pub mod Prim\n");
    room.write("c/antt-project.json", project);
    room.write("d/src/Lib.antt", b"-- caf\xe9\n");
    room.write("d/src/Lib.antt", UNIT);
    room.write("g/antt-project.json", project);
    room.write("kept", "mine");
    room.write("l.iantt", bytes);
    room.write("l/a.antt", "pub mod m\n");
    room.write("l/a/m.antt", "pub data N : Type 0 where\n  z : N\n");
    room.write("l/antt-project.json", r#"{"name": "l", "src": "."}"#);
    room.write("l/antt-project.json", r#"{"name": "l", "src": "."}"#);
    room.write("l/b/Lib.antt", "pub k : l.a.m.N\nk = l.a.m.z\n");
    room.write("l/Lib.antt", "pub mod a\npub mod b\npub mod top\n");
    room.write("l/top.antt", "use l.a\n");
    room.write("q/antt-project.json", project);
    room.write("q/src/A.antt", "abbrev pub T : Type 0\nT = ⊥\n");
    room.write("q/src/A.antt", "pub mod W\n");
    room.write("q/src/A.antt", "pub mod Z\n");
    room.write("q/src/A.antt", "pub use q.B.*\n");
    room.write("q/src/A.antt", apart);
    room.write("q/src/A.antt", b"pub mod W\n-- \xff\n");
    room.write("q/src/A.antt", both);
    room.write("q/src/A.antt", UNIT);
    room.write("q/src/A/W.antt", UNIT);
    room.write("q/src/A/Z.antt", "pub z : Type 1\nz = Type 0\n");
    room.write("q/src/B.antt", "mod X where\n  pub from q.A use T\n");
    room.write("q/src/B.antt", "pub use q.A\n");
    room.write("q/src/B.antt", b"pub mod W where\n-- \xff\n");
    room.write("q/src/B/C.antt", "");
    room.write("q/src/G.antt", "pub from q.A use X\n");
    room.write("q/src/K/Lib.antt", "");
    room.write("q/src/K/Lib.antt", "pub mod U\n\npub k : U.T\nk = U.mk\n");
    room.write("q/src/K/Lib.antt", "use q.V.{T}\n\naxiom pub ax : T\n");
    room.write("q/src/K/Old.iantt", "");
    room.write("q/src/K/U.antt", "pub u : Unit {0}\nu = tt\n");
    room.write("q/src/K/U/Lib.antt", UNIT);
    room.write("q/src/Lib.antt", "mod X\n");
    room.write("q/src/Lib.antt", format!("{records}{local}"));
    room.write("q/src/Lib.antt", format!("{records}{probe}"));
    room.write("q/src/Lib.antt", format!("{records}{star}"));
    room.write("q/src/Top.antt", "pub from q.G use X\n");
    room.write("q/src/U/Lib.antt", "pub f : q.B.F → q.B.F\nf x = x\n");
    room.write("q/src/V.antt", "pub use q.A.{T}\n");
    room.write("q/src/V.antt/x", "");
    room.write("q/src/V/Lib.antt", passes);
    room.write("q/src/W.antt", UNIT);
    room.write("q/src/X.antt", "abbrev T : Type 0\nT = ⊥\n");
    room.write("q/src/X.antt", "axiom pub ax : Unit {0}\n");
    room.write("q/src/X.antt", child);
    room.write("q/src/X.antt", UNIT);
    room.write("q1/src/U/Lib.antt", format!("{s}\npub mk : S\nmk = tt\n"));
    room.write("q1/src/X.antt", x);
    room.write("q2/src/U/Lib.antt", s);
    room.write("q2/src/X/Lib.antt", file);
    room.write("r/antt-project.json", project);
    room.write("r/antt-project.json", project);
    room.write("records/t", record.expect("written"));
    room.write("t.iantt", torn);
    room.write("t.iantt", whole);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/antt-project.json", project);
    room.write("top/src/Lib.antt", "mod M\n\nboom : ⊥\nboom = M.v q.U.mk\n");
    room.write("top/src/Lib.antt", "use q\n");
    room.write("top/src/M.antt", m);
    room.write("top/src/Old.iantt", "");
    std::fs::copy(room.0.join("X.iantt"), room.0.join("q2/src/X.iantt")).expect("written");
    std::fs::remove_dir_all(room.0.join("d/src")).expect("removed");
    std::fs::remove_dir_all(room.0.join("l/b")).expect("removed");
    std::fs::remove_dir_all(room.0.join("q2/src/X")).expect("a folder");
    std::fs::remove_dir_all(root.join("l/a")).expect("removed");
    std::fs::remove_file(&root).expect("removed");
    std::fs::remove_file(room.0.join("l/a.antt")).expect("removed");
    std::fs::remove_file(room.0.join("q/src/A.antt")).expect("a file");
    std::fs::remove_file(room.0.join("q/src/V.antt")).expect("a file");
    std::fs::rename(room.0.join("q/src/X.antt"), room.0.join("q/src/Y.antt")).expect("moved");
    std::os::unix::fs::symlink("nowhere", &root).expect("linked");
    steps(&["q"]);
    steps(&["q"]);
    steps(&["r", "m"]);
    stops();
    stops();
    stops();
    stops();
    stops();
    write("l/a.iantt", "antt-interface 0\n");
    write("l/a/Lib.antt", "pub x : Type 0\nx = tt\n");
    write("l/a/Lib.antt", "pub x : Type 0\nx = Unit {0}\n");
    write("l/antt-project.json", r#"{"name": "l", "src": "."}"#);
    write("l/b.antt", "y : Type 0\ny = l.a.x\n");
    write("l/Lib.antt", "pub mod a\npub mod b\n");
    write("l/Prim.iantt", "it stands for no module");
    write("o/antt-project.json", mount);
    write("o/src/Lib.antt", "use l.b\n");
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt interface`, and the commands that check a file over what it wrote.
/// `d.T` is a path into `d` if the text may name that library, also while its root file cannot be had. Else it is the opened field's.
/// `g`'s interface was made over an older `q`, where `s` is a private definition. In the current `q`, `s` is a `pub` ruleset.
/// `kept` lies below a private module and nothing passes it on, but a `pub` signature names it.
/// `r` is made over the folder `q1`, and `m` has an axiom about a definition that `r` keeps abstract.
/// A child that another library passes on gives way to a second name of another module.
/// A field that an older interface passes on is spelled like the item of a child that has come since, and another copy of the part imports the child.
/// A field that an older interface passes on is spelled like the item of a child that has come since.
/// A file is copied over another in place, and has its old end yet. No linked check goes by what was judged over it.
/// A folder that goes when this is dropped.
/// A module becomes a record, and an older interface names the module: as a part, or as a file that was left lying.
/// A named block becomes a module with a step of its own, and a step above is not run again. Both states name one sealed body.
/// An older interface carries the axiom of a block that has become a child module. Nothing leads to the child.
/// The copies of a module differ, and its own does not list the child that another step passes on.
/// The folder `K` has given way to its interface, and the text of `V`, which it read, is then another that can't be read.
/// The interface of `l.b` has a part of `l.a.m`, so `l.a` is not at hand either.
/// The second sort of a block leaves it, and takes up an axiom. `Top` passes the name on from a module whose text does not change.
/// Two interfaces in a library's tree hold a module in two states.
/// ⊥ follows from steps over two libraries of one name, or from two steps that lean on each other. The link refuses both, and passes one build.
const EMPTY: &str = "pub T : Type 0\nT = ⊥\n\npub out : T → ⊥\nunfolding T\nout x = x\n";
const UNIT: &str = "pub T : Type 0\nT = Unit {0}\n\npub mk : T\nunfolding T\nmk = tt\n";
fn a_block_that_became_a_module_is_not_one_build() {
fn a_folder_is_written_and_a_file_is_checked_over_it() {
fn a_folder_with_a_left_over_interface_gets_none() {
fn a_linked_check_goes_by_nothing_that_was_judged_on_trust() {
fn a_module_that_no_interface_includes_is_refused_in_plain_words() {
fn a_name_has_one_owner_in_a_check() {
fn a_part_has_no_items_under_its_child() {
fn a_parts_row_names_a_module_on_its_lines() {
fn a_path_goes_from_an_interface_into_a_folder() {
fn a_row_binds_in_its_home_alone() {
fn a_sets_row_shows_no_older_definition() {
fn a_shared_normal_form_names_what_an_interface_shows() {
fn a_sort_is_read_under_its_own_name() {
fn a_step_that_cannot_show_a_module_is_refused() {
fn an_axiom_links_over_nested_steps_whose_folders_are_gone() {
fn an_axiom_rests_on_one_state_of_the_texts() {
fn an_interface_is_printed_part_by_part() {
fn an_interface_is_the_same_over_a_cache() {
fn antt(root: &Path, args: &[&str]) -> (Option<i32>, String) {
fn each_copy_of_a_module_says_which_children_are_pub() {
fn module_to_record(left_lying: bool) {
fn no_field_is_read_for_a_library_whose_root_cannot_be_had() {
fn no_file_is_written_through_a_link() {
fn no_interface_is_written_over_a_source() {
fn no_library_is_mounted_below_a_text_that_cannot_be_read() {
fn no_library_is_mounted_where_an_interface_has_a_child() {
fn no_record_stands_for_a_text_that_is_there_and_cannot_be_read() {
fn the_link_holds_the_steps_to_one_tree() {
fn the_link_refuses_what_is_not_one_build() {
fn two_modules_with_one_number_are_refused() {
impl Room {
mod common;
struct Room(std::path::PathBuf);
use serde_json::json;
use std::path::Path;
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
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
