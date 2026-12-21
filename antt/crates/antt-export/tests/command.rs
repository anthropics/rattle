
























                "antt check --no-cache '",
                "antt check --no-cache --step-limit 1 '",
                "holed",
                "many.M00, many.M01, many.M02, many.M03, many.M04, many.M05, many.M06, many.M07, many.M08, many.M09, and 1 more.",
                "out is not written",
                "out is not written",
                "The modules with errors: holed.Later.",
                "The modules with errors: one.Nat, one.App.Two.",
                false => files.push((p.clone(), std::fs::read(p).expect("readable"))),
                pub id : {A : Type 0} → A → A\nid a = a\n\npub good : Type 1\ngood = Type 0\n";
                true => dirs.push(p),
            !dir.join("nothing").exists(),
            !odd || !said.contains("modules with errors"),
            "",
            "",
            "a file that begins as an export for 8 bytes",
            "a file that begins as an export for 8 bytes",
            "a project file's name",
            "a symbolic link to a third file",
            "axiom pub given : Type 1\n\npub over : Type 1\nover = given\n",
            "from base.M use good\n\nabbrev pub mine : Type 1\nmine = good\n",
            "from far.F use good\n\nabbrev pub mine : Type 1\nmine = good\n",
            "from one.Nat use ℕ, zero, suc\n\nabbrev pub two : ℕ\ntwo = suc (suc zero)\n",
            "given.G.given",
            "given.G.over",
            "no {name} among {:?}",
            "no {name} among {:?}",
            "out",
            "out.partial",
            "out.partial",
            "p/antt-project.json",
            "p/app/antt-project.json",
            "p/app/U.antt",
            "p/base/antt-project.json",
            "p/base/M.antt",
            "p/empty/antt-project.json",
            "p/given",
            "p/given/antt-project.json",
            "p/given/G.antt",
            "p/holed/antt-project.json",
            "p/linked/antt-project.json",
            "p/many/antt-project.json",
            "p/onlyodd/antt-project.json",
            "p/src/App/Two.antt",
            "p/src/Nat.antt",
            "p/uses-far/antt-project.json",
            "p/uses-far/W.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
            "pub good : Type 1\ngood = Type 0\n\nlater : Type 1\nlater = ?\n",
            "third",
            "whole number",
            "{args:?}: the project's tree was touched"
            "{args:?}: {said}"
            "{source}: {:?}",
            "{what}: the export"
            "{what}: the link's target was made"
            "{what}: {other} was made"
            "{what}: {said}"
            && made_by.contains("modules of its own: 4; of its dependencies: 0;"),
            && said.contains("cannot be started"),
            &[
            &[
            &[
            &["--step-limit", "0", "-o", "out", "p/src"][..],
            &["--step-limit", "1", "-o", "out", "p/src"][..],
            &["-o", "antt-project.json", "good"][..],
            &["-o", "far/antt-project.json", "p/src"][..],
            &["-o", "far/antt-project.json", "p/uses-far"][..],
            &["-o", "nowhere/out", "p/src"][..],
            &["-o", "out", "--step-limit", "x", "good"][..],
            &["-o", "out", "p"][..],
            &["-o", "out", "p/antt-project.json"][..],
            &["-o", "out", "p/app"][..],
            &["-o", "out", "p/empty"][..],
            &["-o", "out", "p/holed"][..],
            &["-o", "out", "p/many"][..],
            &["-o", "out", "p/odd"][..],
            &["-o", "out", "p/onlyodd"][..],
            &["-o", "out", "p/src", "good"][..],
            &["-o", "out", "p/src/App"][..],
            &["-o", "outside/Real.antt", "p/linked"][..],
            &["-o", "p/antt-project.json", "p/src"][..],
            &["-o", "p/base/M.antt", "p/app"][..],
            &["-o", "p/base/out", "p/app"][..],
            &["-o", "p/src/App/out", "p/src"][..],
            &["-o", "p/src/out", "p/src"][..],
            &["a project file's name"][..],
            &["a project file's name"][..],
            &["a project file's name"][..],
            &["among the sources", "base"][..],
            &["among the sources"][..],
            &["among the sources"][..],
            &["from 1 to"][..],
            &["in full.", "Files under p/odd that are no module: 1."][..],
            &["in full.", "Files under p/onlyodd that are no module: 1."][..],
            &["is given alone"][..],
            &["is no library's source root", "(one)", "(holed)"][..],
            &["is no library's source root", "(one)"][..],
            &["is no library's source root"][..],
            &["nowhere is no directory"][..],
            &["out is not written", "The modules with errors: base.M."][..],
            &["outside/Real.antt is there already"][..],
            &["p/base/M.antt is there already"][..],
            &["the library empty has no module under p/empty"][..],
            &BUILT_IN_AXIOMS[..],
            .expect("it is there");
            .expect("still there")
            .expect("there")
            .file_type();
            .file_type();
            .iter()
            .names
            .position(|n| n == axiom)
            // (the root, `Nat`, `App`, which holds a `mod` line alone, and `App.Two`)
            1,
            1,
            1,
            1,
            1,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            3,
            ][..],
            ][..],
            ][..],
            alike,
            alike,
            assert!(said.contains(word), "{args:?}: no {word:?} in: {said}");
            false => std::fs::remove_file(dir.join(at)).expect("removable"),
            first.names
            first.names.iter().any(|n| n == name),
            GOOD
            let p = e.expect("an entry").path();
            match p.is_dir() {
            r#"{"name": "all", "src": "all", "mounts": {"holed": "holed", "one": "src", "base": "base", "app": "app", "empty": "empty", "odd": "odd", "onlyodd": "onlyodd", "many": "many", "linked": "linked", "far": "../far", "uses-far": "uses-far", "given": "given"}, "axioms": ["given.G.given"]}"#,
            r#"{"name": "app", "src": ".", "mounts": {"base": "../base"}}"#,
            r#"{"name": "base", "src": "."}"#,
            r#"{"name": "empty", "src": "."}"#,
            r#"{"name": "given", "src": ".", "axioms": ["given.G.given"]}"#,
            r#"{"name": "holed", "src": "."}"#,
            r#"{"name": "linked", "src": "."}"#,
            r#"{"name": "many", "src": "."}"#,
            r#"{"name": "onlyodd", "src": "."}"#,
            r#"{"name": "uses-far", "src": ".", "mounts": {"far": "../../far"}}"#,
            read.names
            read.names
            read.names.iter().any(|n| n == name),
            read.names.iter().any(|n| n == over),
            said.contains(&format!("{at} is there already")),
            soft,
            sources(&dir) == before,
            std::fs::read(dir.join("older")).expect("there") == older,
            std::fs::read_to_string(dir.join("in.partial")).expect("there"),
            std::fs::symlink_metadata(dir.join(other)).is_err(),
            true => std::fs::remove_dir(dir.join(at)).expect("removable"),
            }
        !first.names.iter().any(|n| n.contains("later")),
        "another library's item"
        "axiom given : Type 1\n\nover : Type 1\nover = given\n",
        "the older OUT"
        "the older OUT"
        "the older OUT"
        "{made_by}"
        "{made_by}"
        "{said}"
        "{said}"
        "{said}"
        "{what}"
        "{what}: out.partial is left"
        "{what}: {build}"
        "{what}: {made_by}"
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
        ("a directory", folder, "", "out"),
        ("a directory", folder, "", "out.partial"),
        ("a hard link to the input", hard, "good", "out"),
        ("a hard link to the input", hard, "good", "out.partial"),
        ("a link to nothing", soft, "nothing", "out"),
        ("a link to nothing", soft, "nothing", "out.partial"),
        ("a socket", socket, "", "out"),
        ("a socket", socket, "", "out.partial"),
        ("a symbolic link to a third file", soft, "third", "out"),
        ("a symbolic link to an export", soft, "older", "out"),
        ("a symbolic link to an export", soft, "older", "out.partial"),
        ("a symbolic link to the input", soft, "good", "out"),
        ("a symbolic link to the input", soft, "good", "out.partial"),
        ("a.core.antt", &[], "given", "over"),
        ("again", "p/src"),
        ("an empty file", empty, "", "out"),
        ("an empty file", empty, "", "out.partial"),
        ("an export cut short at 25 bytes", short, "", "out"),
        ("an export cut short at 25 bytes", short, "", "out.partial"),
        ("far/antt-project.json", r#"{ "name": "far" }"#),
        ("far/src/F.antt", "pub good : Type 1\ngood = Type 0\n"),
        ("good", GOOD),
        ("good", GOOD),
        ("out", "p/src"),
        ("outside/Real.antt", "good : Type 1\ngood = Type 0\n"),
        ("p/all/Lib.antt", ""),
        ("p/holed/Later.antt", "later : Type 1\nlater = ?\n"),
        ("p/odd/a.b.antt", "good : Type 1\ngood = Type 0\n"),
        ("p/odd/antt-project.json", r#"{"name": "odd", "src": "."}"#),
        ("p/odd/Good.antt", "good : Type 1\ngood = Type 0\n"),
        ("p/onlyodd/a.b.antt", "good : Type 1\ngood = Type 0\n"),
        ("p/src/antt-project.json", r#"{"name": "one", "src": "."}"#),
        ("refused", REFUSED),
        ("refused", REFUSED),
        ("spelled", "./p/../p/src/"),
        ("third", "not to be touched"),
        ("third", "not to be touched"),
        (&["-o", "-x", "good"][..], "looks like a flag"),
        (&["-o", "bare/", "p/src"][..], 2, &["names a directory"][..]),
        (&["-o", "out", "bare"][..], 2, &["bare"][..]),
        (&["-o", "out", "missing"][..], "missing"),
        (&["-o", "out"][..], "nothing to check"),
        (&["good"][..], "no -o OUT"),
        (0, String::new())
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
        .arg(export_program())
        .arg(export_program())
        .args(["-c", "ulimit -v 1000000; exec \"$0\" -o out ./good"])
        .args(["-c", "ulimit -v 3000000; exec \"$0\" -o out many"])
        .collect()
        .collect();
        .expect("a link");
        .expect("a shell");
        .expect("a shell");
        .expect("the command starts");
        .filter(|(_, admission)| **admission != 1)
        .map(|(name, _)| name.as_str())
        .map(|k| format!("d{k} : (x{k} : Type 0) → Type 1\nd{k} = λ x{k}. Type 0\n"))
        .output()
        .output()
        .output()
        // (a good module, and a file whose name no import could write)
        // (a library in another tree, which a project file of its own governs)
        // (a project file may stand above the temporary directory itself)
        // (an axiom, and a definition over it)
        // (each part of the message only where it has something to say)
        // (nothing is refused there: a limit was met)
        // (the library's own module is good; it uses the good declaration of a dependency's
        // (the look comes before anything is read: the input would be refused, or is not there)
        // (the root and `W`; of `far`, the one module that `W` uses: a `mod` line loads nothing)
        // (what the one module of `linked` leads to)
        // (with the `mod` lines that make the files modules)
        // a NEW file among the sources: under SRC, or under another library's root. What is there
        // already: a dependency's module; the project file
        // module that also has a hole)
        // not admitted in full; the advice carries the step limit that was given
        // the directory that holds the project file, and the file: which of its libraries?
        // tree; what a module that is a link leads to
        // whatever else the run reads: the project file that governs a listed library in another
        ["-o", "./good", "good"],
        ["-o", "good", "./good"],
        ["-o", "good", "good"],
        ["-o", "here/good", "good"],
        ["-o", "in", "in.partial"],
        ["-o", "sub/../good", "good"],
        ["-o", "third", "good"],
        ["-o", "third", "missing"],
        ["-o", "third", "refused"],
        ["-o", absolute.to_str().expect("UTF-8"), "good"],
        ["unfoldable far.F.all", "unfoldable far.F.good"]
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!dir.join("in").exists(), "{args:?}");
        assert!(!dir.join("out").exists(), "{args:?}: out is written");
        assert!(!read.clean, "{source}");
        assert!(said.contains("is there already"), "{args:?}: {said}");
        assert!(said.contains(word), "{args:?}: {said}");
        assert!(std::fs::read(dir.join("out")).expect("written") == whole);
        assert_eq!(
        assert_eq!(assumed(&read), [built_in, &[axiom]].concat(), "{source}");
        assert_eq!(before, after, "{what}: it was replaced");
        assert_eq!(explained, at == "out.partial", "{what}: {said}");
        assert_eq!(got, status, "{args:?}: {said}");
        assert_eq!(now, text, "{what}: {name} was written over");
        assert_eq!(read.admissions[at], 2, "{source}");
        assert_eq!(run(&dir, &flags), (0, String::new()));
        assert_eq!(said.contains("that are no module"), odd, "{args:?}: {said}");
        assert_eq!(status, 0, "{root}: {said}");
        assert_eq!(status, 0, "{source}: {said}");
        assert_eq!(status, 0, "{} bytes were left: {said}", left.len());
        assert_eq!(status, 2, "{args:?}: {said}");
        assert_eq!(status, 2, "{args:?}: {said}");
        assert_eq!(status, 2, "{what}: {said}");
        build.starts_with("src-") && !build.contains(".bid-"),
        dir.join("a.core.antt"),
        for e in std::fs::read_dir(d).expect("a directory") {
        for word in words {
        format!("{:?}", (&r.names, &r.admissions, &r.digests, &r.mentions))
        let (got, said) = run(&dir, args);
        let (read, _) = read(&dir, "out");
        let (status, said) = run(&dir, &["-o", "out", "good"]);
        let (status, said) = run(&dir, &["-o", "out", "good"]);
        let (status, said) = run(&dir, &["-o", "out", source]);
        let (status, said) = run(&dir, &["-o", out, root]);
        let (status, said) = run(&dir, &args);
        let (status, said) = run(&dir, args);
        let after = std::fs::symlink_metadata(dir.join(at))
        let at = read
        let before = std::fs::symlink_metadata(dir.join(at))
        let explained = said.contains("(the export is written there, then moved onto out)");
        let file = dir.join(file);
        let file = dir.join(format!("p/many/M{k:02}.antt"));
        let flags = ["-o", "out", "--part", "far/src"];
        let now = std::fs::read_to_string(dir.join(name)).expect("still there");
        let odd = args.contains(&"p/odd") || args.contains(&"p/onlyodd");
        let other = if at == "out" { "out.partial" } else { "out" };
        let what = format!("{at}, {what}");
        made_by.contains("files: good; no cache;"),
        made_by.contains("modules of its own: 2; of its dependencies: 1;"),
        made_by.contains("the library one,")
        make(&dir.join(to), &dir.join(at)).expect("made");
        match after.is_dir() {
        pub unfolding all = shut\n\nunfolding own = shut\n";
        read.clean && read.names.last().is_some_and(|n| n == "a"),
        run(&dir, &["-o", "out", "--natives", "n/src"]),
        said.contains("nothing is written") && said.contains("arena is full"),
        said.contains("nothing is written: raise the address-space limit")
        said.contains("out is not written: refused: refused:"),
        std::fs::create_dir_all(dir.join("n/src")).expect("directories");
        std::fs::create_dir_all(file.parent().expect("in a directory")).expect("directories");
        std::fs::create_dir_all(file.parent().expect("in a directory")).expect("directories");
        std::fs::read(dir.join("out")).expect("there") == older,
        std::fs::read(dir.join("out")).expect("there") == older,
        std::fs::read(dir.join("out")).expect("there") == older,
        std::fs::symlink_metadata(dir.join("out.partial")).is_err(),
        std::fs::write(dir.join("out.partial"), left).expect("writable");
        std::fs::write(dir.join(name), text).expect("writable");
        tree::write(dir.join(file), text).expect("writable");
        tree::write(file, "later : Type 1\nlater = ?\n").expect("writable");
        tree::write(file, text).expect("writable");
        untouched(&dir, &format!("{args:?}"));
        untouched(&dir, &what);
        Vec::from_iter(of_far),
        written(&dir, "a later run");
        |_, at| std::fs::write(at, b"\x13\0\0\0\0\0\0\0other words, and more of them");
        |to, at| std::fs::hard_link(to, at),
        |to, at| symlink(to, at),
        }
        }
        }
    (common::reader::read(&bytes, &build, &made_by), made_by)
    (out.status.code().expect("it was not killed"), said)
    (read.names.iter().zip(&read.admissions))
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .expect("writable");
    // (an export's first 8 bytes and other words; its first 25 bytes, one short of what is looked at)
    // (the helper passes links over)
    // a file that is read, as OUT and as OUT.partial, by several spellings; and any other file
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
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
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!dir.join("out.partial").exists());
    assert!(!dir.join("out.partial").exists());
    assert!(!dir.join("out.partial").exists());
    assert!(!first.clean && assumed(&first) == BUILT_IN_AXIOMS);
    assert!(!part.admissions.contains(&4));
    assert!(!read.clean && assumed(&read) == BUILT_IN_AXIOMS);
    assert!(!said.contains("panicked"), "{said}");
    assert!(!said.contains("panicked"), "{said}");
    assert!(bound.all(|name| read.names.iter().any(|n| n == name)));
    assert!(bytes("out") == bytes("again"), "two runs differ");
    assert!(lines.contains(&"native nat operation Prim.Native.Nat.◌+◌"));
    assert!(meta.file_type().is_file(), "{what}: out is no plain file");
    assert!(read.names.iter().any(|n| n == "n.Sum.four"));
    assert!(said.contains("control character"), "{said}");
    assert!(said.contains("is no library's source root"), "{said}");
    assert!(sources(&dir) == before, "the project's tree was touched");
    assert!(status == 2 && said.contains("give --natives"), "{said}");
    assert!(words != made_by);
    assert_eq!(
    assert_eq!(
    assert_eq!(all(&first), all(&spelled));
    assert_eq!(lines[..2], first);
    assert_eq!(marks, [&data[..], &[2, 0, 0, 0, 1, 0], &[]]);
    assert_eq!(out.status.code(), Some(3), "{said}");
    assert_eq!(out.status.code(), Some(3), "{said}");
    assert_eq!(run(&dir, &["-o", "core", "--natives", "good"]).0, 2);
    assert_eq!(run(&dir, &["-o", "out", "p/uses-far"]), (0, String::new()));
    assert_eq!(status, 0, "{said}");
    assert_eq!(status, 0, "{said}");
    assert_eq!(status, 0, "{said}");
    assert_eq!(status, 0, "{said}");
    assert_eq!(status, 0, "{said}");
    assert_eq!(status, 0, "{said}");
    assert_eq!(status, 1, "{said}");
    dir
    files
    files.sort();
    for (args, status, words) in [
    for (args, word) in [
    for (file, text) in [
    for (file, text) in [("n/antt-project.json", json), ("n/src/Sum.antt", text)] {
    for (name, text) in [
    for (name, text) in [
    for (out, root) in [
    for (source, built_in, axiom, over) in [
    for (what, make, to, at) in [
    for _ in 0..2 {
    for args in [
    for k in 0..11 {
    for left in [&whole[..26], &whole[..40], &whole[..]] {
    for name in ["far.F.good", "uses-far.W.mine"] {
    for name in ["Prim.Equiv", "one.Nat.ℕ", "one.App.Two.two"] {
    let (_, made_by) = read(&dir, "out");
    let (_, said) = run(&dir, &["-o", "o", "--natives", "n/antt-project.json"]);
    let (_, said) = run(&dir, &["-o", "o", "n\nunfoldable x"]);
    let (build, made_by) = common::reader::header(&bytes);
    let (build, made_by) = common::reader::header(&bytes);
    let (build, made_by) = common::reader::header(&bytes);
    let (first, made_by) = read(&dir, "out");
    let (mut dirs, mut files) = (roots.to_vec(), Vec::new());
    let (read, made_by) = read(&dir, "out");
    let (read, made_by) = read(&dir, "out");
    let (soft, hard): (Make, Make) = (
    let (spelled, words) = read(&dir, "spelled");
    let (status, said) = run(&dir, &["-o", "older", "good"]);
    let (status, said) = run(&dir, &["-o", "out", "good", "refused"]);
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    let (status, said) = run(&dir, &["-o", "out", "good"]);
    let (status, said) = run(&dir, &["-o", "out", "n/src"]);
    let (status, said) = run(&dir, &["-o", "out", "p/uses-far"]);
    let _ = std::fs::remove_dir_all(&dir);
    let absolute = dir.join("good");
    let alike: Make =
    let all = |r: &common::reader::Read| {
    let before = sources(&dir);
    let before = sources(&dir);
    let bytes = std::fs::read(&out).expect("readable");
    let bytes = std::fs::read(dir.join("out")).expect("written");
    let bytes = std::fs::read(dir.join(name)).expect("written");
    let bytes = |name: &str| std::fs::read(dir.join(name)).expect("written");
    let data = [2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0];
    let dir = directory("arena");
    let dir = directory("axiom");
    let dir = directory("dependency");
    let dir = directory("in-the-way");
    let dir = directory("its-own");
    let dir = directory("library");
    let dir = directory("natives");
    let dir = directory("no-library");
    let dir = directory("part");
    let dir = directory("stack");
    let dir = directory("statuses");
    let dir = directory("unfoldable");
    let dir = std::env::temp_dir().join(format!("antt-export-{test}-{}", std::process::id()));
    let empty: Make = |_, at| std::fs::write(at, "");
    let first = ["native nat", "native nat type Prim.Native.Nat.ℕ"];
    let folder: Make = |_, at| std::fs::create_dir(at);
    let json = r#"{"name": "n", "native-extensions": ["nat"]}"#;
    let lines = Vec::from_iter(made_by.lines().filter(|line| line.starts_with("native ")));
    let marks = ["far.F.L", "far.F.id", "far.F.good"].map(|name| &part.said[name].1[..]);
    let meta = std::fs::symlink_metadata(&out).unwrap_or_else(|e| panic!("{what}: out: {e}"));
    let mut bound = lines[1..].iter().filter_map(|line| line.rsplit(' ').next());
    let of_far = (made_by.lines().skip(1)).filter(|line| !line.starts_with("unfoldable Prim."));
    let older = std::fs::read(dir.join("older")).expect("written");
    let older = std::fs::read(dir.join("out")).expect("written");
    let older = std::fs::read(dir.join("out")).expect("written");
    let older = std::fs::read(dir.join("out")).expect("written");
    let out = (Command::new("sh").current_dir(&dir))
    let out = (Command::new("sh").current_dir(&dir))
    let out = (Command::new(export_program()).current_dir(dir).args(args))
    let out = dir.join("out");
    let part = common::reader::read_a_part(&bytes, &build, &made_by);
    let read = common::reader::read(&bytes, &build, &made_by);
    let roots = ["p", "far", "outside"].map(|d| dir.join(d));
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    let said = String::from_utf8_lossy(&out.stderr);
    let said = String::from_utf8_lossy(&out.stderr);
    let short: Make = |_, at| std::fs::write(at, b"\x13\0\0\0\0\0\0\0antt stored items");
    let socket: Make = |_, at| std::os::unix::net::UnixListener::bind(at).map(|_| ());
    let text = "from Prim.Native.Nat use ℕ, ◌+◌\n\nfour : Id ℕ (2 + 2) 4\nfour = refl\n";
    let text = "pub data L (A : Type 0) : A → Type 0 where\n  at : {a : A} → A → L A a\n\n\
    let text = "unfoldable pub good : Type 1\ngood = Type 0\n\npub shut : Type 1\nshut = Type 0\n\n\
    let text: String = (0..100_000)
    let whole = std::fs::read(dir.join("out")).expect("written");
    project(&dir);
    project(&dir);
    project(&dir);
    project(&dir);
    project(&dir);
    project(&dir);
    std::fs::create_dir(dir.join("bare")).expect("a directory");
    std::fs::create_dir(dir.join("sub")).expect("a directory");
    std::fs::create_dir_all(&dir).expect("a temporary directory");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::remove_dir_all(dir).expect("removable");
    std::fs::write(
    std::fs::write(dir.join("in.partial"), GOOD).expect("writable");
    std::fs::write(dir.join("many"), text).expect("writable");
    std::fs::write(dir.join("p/linked/Lib.antt"), "pub mod M\n").expect("writable");
    std::os::unix::fs::symlink(dir.join("outside/Real.antt"), dir.join("p/linked/M.antt"))
    std::path::absolute(env!("CARGO_BIN_EXE_antt-export")).expect("the program's path")
    symlink(&dir, dir.join("here")).expect("a link to the directory");
    tree::write(dir.join("far/src/F.antt"), text).expect("writable");
    tree::write(dir.join("far/src/F.antt"), text).expect("writable");
    type Make = fn(&Path, &Path) -> std::io::Result<()>;
    untouched(&dir, "its own");
    untouched(&dir, "statuses");
    use std::os::unix::fs::symlink;
    while let Some(d) = dirs.pop() {
    written(&dir, "the first run");
    }
    }
    }
    }
    }
    }
    }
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
#[path = "../../antt/tests/common/tree.rs"]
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
//! it leaves alone, and its exit statuses.
//! The command itself, started as a program (`docs/export-format.md`, section 7): what it writes, what
///
///
///
///
/// (which depends on `base` and uses the good one), `empty` (no module), `odd` (a module, and a file
/// `out` is a plain file of its own that a reader takes, and nothing is left beside it.
/// `uses-far` (which depends on it) and `given` (an axiom, and a definition over it).
/// A directory that is a library's source root: the library is elaborated from source, in one
/// A fresh directory for one test, with a file `good`, a file `refused` and a file `third`.
/// A library with a dependency: the modules that its imports reach are in the session, under the
/// a link that leads out of the project), `far` (in another tree, under a project file of its own),
/// A project in `dir/p`. Its libraries: `holed` (a definition whose body is a hole), `one` (two modules,
/// A refused file: status 1, nothing written, and an OUT that was there before stays as it was. A command
/// address space the arena is small, so that a small text fills it.)
/// An axiom is no refusal (docs/export-format.md, "What a session rests on"): the library is written, the header says that the
/// begins as an export does for a while; a symbolic link, wherever it leads, be it to an export; a
/// cache, say).
/// cut short after its first 26 bytes or later.
/// dependency's name, and the header's words count them.
/// Every file of the project and of what it reads elsewhere, with what it holds.
/// Files that fill the session's arena of terms: nothing is written, an OUT that was there stays, the
/// hard link to an input; a directory; a socket.
/// OUT.
/// regular file that begins as an export does is refused, before anything is read, and stays as it
/// run reads, is said in words; nothing is written, and the project's tree stays as it was.
/// Run the command in `dir`; its exit status and what it said on the error stream.
/// session is not clean, and the axiom has the admission 2, and nothing else but the built-in axioms. So too for a core file that declares one.
/// session that a reader of the page does not take, or leaves something in the project's tree (a
/// session, and what the kernel then holds is written: the kernel's prelude, the elaborator's, and
/// spelling of the root, the same items and other words in the header. Nothing is written beside
/// status 3, and an older OUT stays. (The input is named otherwise under the limit, so that a new OUT would have other bytes.)
/// status is 3, and the kernel's words are said, with no panic line. (Under a small limit on the
/// that is called incorrectly: status 2, and the message says what. (Status 3: the next test, and the last.)
/// that is none), `onlyodd` (such a file alone), `many` (eleven holed modules), `linked` (its module is
/// THE COMMAND REPLACES NOTHING BUT ITS OWN OUTPUT. Whatever stands at OUT or at OUT.partial and is no
/// The file `name` in `dir`, read by the reader; and the header's words on how it was made.
/// The files that were there before are as they were.
/// The header ends with a line for each sealed constant that is marked `unfoldable` and each `pub` bundle, a dependency's too.
/// The items of `read` that were not checked.
/// the kernel raises when the arena is full.
/// the library's items under their modules' names. A second run writes the same bytes; by another
/// The program under test. Its path is made whole, since Bazel gives it from the folder in which it starts the test.
/// the second importing the first), `base` (a module with a good declaration and a holed one), `app`
/// This fails if a second run into the same OUT is refused.
/// This fails if the command stops sizing its arena as the `antt` command does, or stops catching what
/// This fails if the command stops taking a library, takes another than the one named, writes a
/// This fails if the command writes to, removes or replaces something of the user's.
/// type and its operations, and each of these is an item of the file.
/// Under `--part` every item is whole, with the marks of its signatures, and a second run replaces the file.
/// Under an address-space limit with no room for the working thread's 1 GiB stack, the command says so and ends with
/// was: a file that is read, however it is spelled; any other file, an empty one too, and one that
/// What is no library's source root, a library that is not admitted in full, or an OUT among what the
/// What the command did write it replaces: an older OUT; an OUT.partial that an interrupted run left,
/// With `--natives` a project that enables an extension is exported. The header names the extension, its data
const GOOD: &str = "a : Type 1\na = Type 0\n";
const REFUSED: &str = "a : Type 0\na = Type 0\n";
fn a_dependencys_modules_are_in_the_file() {
fn a_directory_that_cannot_be_exported_is_said_in_words() {
fn a_full_arena_is_said_in_words() {
fn a_library_is_given_by_its_source_root() {
fn a_part_has_the_marks_of_signatures() {
fn a_session_with_an_axiom_is_written_and_says_so() {
fn assumed(read: &common::reader::Read) -> Vec<&str> {
fn directory(test: &str) -> PathBuf {
fn export_program() -> std::path::PathBuf {
fn its_own_output_is_replaced() {
fn natives_go_by_the_flag() {
fn no_room_for_the_working_thread_is_said_in_words() {
fn nothing_is_replaced_that_the_command_did_not_write() {
fn project(dir: &Path) {
fn read(dir: &Path, name: &str) -> (common::reader::Read, String) {
fn run(dir: &Path, args: &[&str]) -> (i32, String) {
fn sources(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
fn the_exit_statuses_are_as_the_page_says() {
fn the_header_names_what_is_unfoldable() {
fn untouched(dir: &Path, what: &str) {
fn written(dir: &Path, what: &str) {
mod common;
mod tree;
use antt_elab::session::BUILT_IN_AXIOMS;
use std::path::{Path, PathBuf};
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
