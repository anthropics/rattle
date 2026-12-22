







































































                    all[..2].iter_mut().for_each(|it| it.1.clear());
                    let roots = Vec::from_iter(ab.iter().map(|it| it.0));
                    step(&room, "Aa", &["Aa.Nat"], all[..1].to_vec(), &[]);
                    step(&room, "Ab", &roots, all[..2].to_vec(), &["Aa"]);
                    step(&room, "Ff", &["Ff.Face"], all[..3].to_vec(), &["Aa", "Ab"]);
                !above.accepted(),
                !second.accepted(),
                "Aa.Face",
                "Aa.Face",
                "Aa.Face",
                "Aa.P",
                "Aa.Q",
                "Aa.Unstated.d",
                "Bb.A",
                "Bb.An",
                "Bb.B",
                "Bb.C",
                "Bb.D",
                "from Aa.B use N, z, s\n\nabbrev pub one : N\none = s z\n\npub x : N\nx = z\n",
                "from Aa.B use N, z\n\nabbrev pub two : N\ntwo = z\n",
                "from Aa.Nat use N, z\n\nabbrev pub x : N\nx = z\n".to_string(),
                "from Bb.Top use N, y\nfrom Cc.Top use {name}\n\npub p : Id N {name} y\np = refl\n"
                "from Sx.Syn use syntax ⟦◌⟧\nfrom Aa.Nat use N, z\n\nabbrev pub q : N\nq = ⟦{bad}.late else z⟧\n"
                "mid".into(),
                "One",
                "One",
                "pub from Aa.Nat use N\npub use Aa.Unstated as M\n",
                "pub from Aa.Nat use N\npub use Aa.Unstated as M\n".into(),
                "pub from Aa.Nat use N\npub use Aa.Unstated as M\n".to_string(),
                "the kept file holds: {path}, at hand: {at_hand}"
                "the step takes {path}, which one check refuses"
                "use package.Bb.An.G.*\n\npub k : Unit {0}\nk = Bb.X.u\n",
                &["Bb.Top"],
                &["Bb.Top"],
                &[],
                &[],
                &one,
                &one,
                ("Aa", aa(AA_NAT)),
                ("Aa", aa(AA_NAT)),
                ("Aa", Vec::new()),
                ("Ab", vec![("Ab", other.to_string())]),
                ("Cc", vec![("Cc.Top", top), ("Cc.Up", up.into())]),
                ("Cc", vec![("Cc.Top", top)]),
                ("Cc", vec![("Cc.Top", top)]),
                ("Sx", vec![("Sx.Syn", String::new())]),
                ("Sx", vec![("Sx.Syn", String::new())]),
                ("Sx", vec![("Sx.Syn", String::new())]),
                ..opts.clone()
                .lines()
                .take_while(|line| !line.starts_with("--@ head"));
                assert!(c.module("Cc.Top").expect("reported").accepted(), "{top}");
                assert!(lower.accepted(), "PREMISE: {}", brief(&lower));
                assert!(shut || proof.checked_file == NotFound);
                assert!(step(&room, root, &[face], lower, &["Bb"]).accepted());
                assert_eq!(c.accepted(), to == "Mid", "{top} {in_steps}");
                bb(),
                below.push(root);
                below: &[&str]| {
                c.extend(passes_on);
                carry: None,
                false,
                false,
                format!("{at}\nabbrev pub a : N\na = z\n\nabbrev pub a2 : N\na2 = a\n{extra}"),
                format!("{at}from Bb.A use a2\n\nabbrev pub b : N\nb = a2\n"),
                format!("{at}from Bb.B use b\n\npub p : Path N b z\np = λ _. z\n"),
                format!("{at}from Bb.C use p\n\npub q : Path N z z\nq = p\n"),
                handed: Vec<(&'static str, Library)>,
                HOLES.set(holes);
                if in_steps {
                let all = lower.into_iter().chain(upper.clone()).collect();
                let c = step_as(&room, "Cc", &["Cc.Up"], all, lower, false);
                let c = vec![("Cc.Top", top.clone()), ("Cc.Up", up.into())];
                let f = ("Ff", vec![("Ff.Face", face)]);
                let f = (root, passes_on);
                let face = format!("pub use Ab.{to} as mid\npub from Aa.Nat use N, z\n");
                let handed = vec![("Aa", a.clone()), ("Bb", b.clone())];
                let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", top.into())])];
                let lower = step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
                let lower = vec![none("Aa"), none("Ab"), handed("Bb"), f.clone()];
                let lower: &[&str] = if in_steps { &["Ff"] } else { &[] };
                let mut all = vec![("Aa", aa(AA_NAT)), ("Ab", ab.clone()), f, ("Cc", c)];
                let roots: Vec<&str> = aa.iter().map(|it| it.0).collect();
                let shut = matches!(proof.checked_file, Held(it) if it.unopened());
                module: &'static str,
                said(step_as(&room, "Kept", &["Bb.Top"], handed, &["Aa"], false))
                SHOWS.set(None);
                SHOWS.set(Some("Aa.Face"));
                STATEMENTS_ALONE.set(false);
                STATEMENTS_ALONE.set(true);
                std::fs::read(room.0.join("Bb/Bb.Mid.oantt")).expect("its file"),
                step_as(&room, "Bb", &["Bb.Mid"], handed, &["Aa"], carries);
                step_as(room, "Dd", &["Dd.Top"], all, below, false)
                upper.push(f);
                use crate::session::CheckedFile::{Held, NotFound};
                vec!["Bb", "Sx"],
                vec![("Aa", aa.clone()), bb()],
                vec![("Aa", now.clone()), bb()],
                vec![("Cc.Top", top.replace("FACE", face))],
                }
            !said.contains("use Aa.Nat") && !said.contains("from Aa.Nat"),
            "Aa",
            "Aa.Face",
            "Aa.Lem",
            "Aa.Mid",
            "Aa.Other",
            "Aa.Other",
            "Aa.Shut",
            "Ab",
            "Bb",
            "Bb",
            "Bb.Half",
            "Bb.Top",
            "Cc",
            "Cut",
            "from Aa.Nat use N, z\n{line}\npub record R : Type 0 where\n  pub x : N\n\nabbrev pub d : R\nd = record {{ x = z }}\n"
            "from Aa.Nat use N\nfrom Aa.Ax use ax\nfrom Aa.Ay use ay\n\npick : N → N → N\npick a _ = a\n\npub lem : N\nlem = pick ax ay\n".to_string(),
            "from Aa.Nat use N\nfrom Aa.Shut use f\n\npub g : N\ng = f\n\nabbrev pub h : N\nh = f\n",
            "from Aa.{module} use {axiom}\nfrom Aa.Nat use N\npub use Aa.Mid as m\n\npub u : N\nu = {axiom}\n\npub v : N\nv = m.lem\n"
            "from Bb.Half use N, fine\n\npub top : N\ntop = fine\n".to_string(),
            "from Bb.Top use N, y\nfrom Cc.Top use {name}\n\npub p : Id N {name} y\np = refl\n"
            "module `{module}` came from a lower step of the build with no usable checked file, and cannot be checked here without library `Aa`: {line}. See that step's output, or hand this check the library"
            "no part of module Aa.Top can be written: no checked file could be written for module Aa.Low: ",
            "pub data T : Type 0 where\n  c : T\n".to_string(),
            "pub data T : Type 0 where\n  c : T\n".to_string(),
            "pub from Aa.Lem use lem\npub from Aa.Nat use N\n".to_string(),
            "q",
            "unfoldable pub from Aa.Nat use two\n".to_string(),
            "{:?}",
            "{said}"
            "{tag}: {:?}",
            "{uses}pub use Ab.Low as low\n\nabbrev pub T : Type 0\nT = N\n\nabbrev pub x : T\nx = one\n\n{}",
            "{why}: {said}"
            &["Aa", "Bb"]
            &["Aa"]
            &["Aa"],
            &["Aa.P.A", "Aa.M"],
            &["Ab.Mid"],
            &["Bb"]
            &["Bb.Top"],
            &[&[own], below].concat(),
            &[],
            &[module],
            &room,
            &room,
            &room,
            &room,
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
            ("Aa", aa),
            ("Aa", Library::new()),
            ("Aa", vec![]),
            ("Aa", Vec::new()),
            ("Aa.B", HEAD),
            ("Aa.M", m),
            ("Aa.Nat", "pub data N : Type 0 where\n  z : N\n"),
            ("Aa.Nat", "pub data N : Type 0 where\n  z : N\n".into()),
            ("Aa.Nat", "pub data N : Type 0 where\n  z : N\n".to_string()),
            ("Aa.P.A", "pub use Aa.P as PP\n"),
            ("Aa.Syn", ""),
            ("Aa.Unstated", format!("from Aa.Nat use N, z\n{line}{rest}")),
            ("Aa.Unstated", mid(line)),
            ("Aa.Unstated", mid),
            ("Aa.Unstated.d", kid),
            ("Ab.Low", late(v(2))),
            ("Ab.Low.Deep", late(v(3))),
            ("Ab.Mid", late(v(0))),
            ("Ab.Mid.Kid", kid("Low", v(1))),
            ("Ab.Oth", late("one")),
            ("Ab.Oth.Kid", kid("Two", "one")),
            ("Ab.Two", late("one")),
            ("Ab.Two.Deep", late("one")),
            ("Bb", b),
            ("Bb", b.clone()),
            ("Bb", bb),
            ("Bb.An.G", g),
            ("Bb.X", "pub use Aa.Low as L\n\npub u : Unit {0}\nu = L.b\n"),
            ("Cc", c),
            ("Cc", cc),
            ("Cc", vec![("Cc.Top", c)]),
            ("Dd", d),
            ("Dd", d.clone()),
            ("Dd", dd.clone()),
            ("Ff", f),
            ("from Aa.Unstated.In use x\n", open),
            ("Gg", g),
            ("k : Aa.Unstated.In.N\nk = Aa.Unstated.In.x\n", open),
            ("k : Bb.Top.p.deep.N\nk = Aa.Unstated.In.Deep.y\n", open),
            ("k : Bb.Top.p.deep.N\nk = Bb.Top.p.deep.y\n", true),
            ("Sx", sx),
            ("use Aa.Unstated.In.Deep as d\n", open),
            (made.carried, files(&room.0.join(own).join("carried")))
            ));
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
            ..CheckOptions::on(stack)
            .and_then(|e| Some(e.message.matter()?.code()))
            .collect::<Vec<_>>()
            .expect("each root is a library");
            .expect("reported")
            .expect("reported")
            .is_some()
            .map(|(file, bytes)| (file, lines(bytes)))
            .module("Cc.Top")
            .origin
            .origin
            .stopped
            .taken_from_its_file()
            .taken_from_its_file();
            // (and in the same words over a record that was made while the text named no such path)
            // (what is not shown, and that nothing shown mentions, stays shut)
            ];
            ];
            ];
            a,
            all
            all.push((
            all.retain(|(at, _)| at.starts_with("carried") || at.starts_with("Bb.Bad.oantt"));
            assert!(
            assert!(
            assert!(!one.accepted(), "PREMISE: one check takes {path}");
            assert!(!one.accepted(), "PREMISE: one check takes {path}");
            assert!(accepted("Cc.Top") && !accepted("Dd.Top"), "PREMISE: {top}");
            assert!(first.accepted(), "PREMISE: {}", brief(&first));
            assert!(lower.accepted(), "PREMISE: {}", brief(&lower));
            assert!(room.0.join(own).join(format!("{module}.oantt")).exists());
            assert!(step(&room, "Ab", &["Ab.Mid"], vec![nat(), mid(late)], &["Aa"]).accepted());
            assert!(step(&room, "Bb", &["Bb.Top"], handed, &["Aa", "Ab"]).accepted());
            assert!(step(&room, "Cc", &["Cc.Top"], handed, &["Aa", "Ab", "Bb"]).accepted());
            assert_eq!((stopped, report.accepted()), (stop, stop.is_none()));
            assert_eq!([before, &top].map(kept), [None, said(above)]);
            assert_eq!(entry.named(module, &name).is_empty(), stop.is_some());
            assert_eq!(over_parts("pub use Ab.Mid as mid\n"), None);
            assert_eq!(over_parts.is_empty(), taken, "{mods}{text}{over_parts}");
            assert_eq!(parts.is_empty(), taken, "{text}: {parts}");
            assert_eq!(stopped_by(&above), Some(LACKS), "{bad} over {below}");
            assert_eq!(stopped_by(&over_parts), Some(LACKS), "{top}, {face}");
            assert_eq!(whole.is_empty(), taken, "PREMISE: {text}: {whole}");
            assert_eq!(whole.is_empty(), taken, "{mods}{text}{whole}");
            b.clone(),
            c
            cache,
            cache_below: below,
            false => brief(&c),
            false => format!("abbrev pub {x} : N\n{x} = one\n"),
            false,
            filled("q", "uses Ab.Mid ⟦Cc.Top late behind Bb.Top y⟧"),
            for &(holes, carries) in before.iter().chain([&(false, true)]) {
            for to in ["Mid", "Oth", "Mid"] {
            format!("filled: {name} : Bb.Top.N = Bb.Top.y or Ab.Mid"),
            format!("from Aa.Nat use N\n\npub f : N\nf = {body}\n"),
            format!("from {path} use {name}\n\nx : Bb.Top.f.N\nx = {name}\n"),
            format!("pub from Aa.Nat use N\n{more}from Ab.Mid use x\n\nabbrev pub y : N\ny = x\n");
            format!("x : Bb.Top.f.N\nx = {term}\n"),
            format!("{uses}{}", half("fine", "h.good", "ill")),
            handed.clone(),
            if let Some(proof) = made.module("Bb.Proof") {
            if root == "Cc" {
            item("y")
            keeps: false,
            let (mut c, mut below) = (
            let [over_parts, whole] = both_ways(&room, &face, &b, text);
            let [parts, whole] = both_ways(&room, &face, &b, &text);
            let aa = if at_hand { then.clone() } else { Vec::new() };
            let above = step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
            let above = step_as(&room, room_of_its_own, &["Cc.Top"], handed, &[below], false);
            let accepted = |module| whole.module(module).expect("reported").accepted();
            let all = lower.into_iter().chain(upper).collect();
            let all = vec![
            let all = vec![
            let alone = Room::new("behind-the-whole");
            let bb = || ("Bb", vec![("Bb.Top", top.clone())]);
            let bb = || ("Bb", vec![("Bb.Top", top.clone())]);
            let before = "abbrev pub r : Type 0\nr = Aa.Face.M.R\n";
            let c = ("Cc", vec![("Cc.Top", top.replace("PATH", path))]);
            let c = step_as(&room, "Cc", &["Cc.Up"], all, &[], false);
            let cc = format!("from Aa.Nat use N\n\npub x : N\nx = {body}\n");
            let check = |room: &Room, lower: [(&'static str, Library); 2], below: &[&str]| {
            let d = ("Dd", vec![("Dd.Top", above.to_string())]);
            let d = format!(
            let entry = Entry::open("Host", &lines, resolve, opts).expect("it opens");
            let first = step(&room, "Bb", &["Bb.Top"], vec![("Aa", aa), bb()], &["Aa"]);
            let handed = a_part_that_shows_nothing(&room);
            let handed = vec![
            let handed = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", cc)])];
            let handed = vec![("Aa", Vec::new()), bb()];
            let handed = vec![("Aa", Vec::new()), bb()];
            let handed = vec![nat(), mid(""), b(""), c()];
            let handed = vec![nat(), mid(late), b(shows)];
            let handed = vec![none("Aa"), none("Ab"), b(shows), c()];
            let head = text
            let kept = |top: &str| {
            let lines = ["Bb.Top", "Aa.Nat"].map(|it| ImportLine::new(it, Default::default()));
            let lower = step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
            let lower = |aa: &Library| {
            let made = step(&room, own, &roots, handed.clone(), below);
            let mut all = files(&room.0.join("Bb"));
            let mut upper = vec![handed("Bb"), handed("Sx"), ("Dd", vec![("Dd.Top", d)])];
            let name = crate::names::Name::read(name).expect("a name");
            let names = crate::names::NameTable::unbranded("");
            let one = Room::new("barred-child-one");
            let one = Room::new("kept-beside-one");
            let one = step_as(
            let one = step_as(
            let opts = CheckOptions {
            let over_parts = check(&room, [none("Aa"), none("Ab")], &below);
            let passes_on = vec![(face, "pub use Ab.Mid as mid\n".to_string())];
            let report = entry.finish(&names).report;
            let room = Room::new("after-holes");
            let room = Room::new("barred-child");
            let room = Room::new("behind-a-row");
            let room = Room::new("by-the-leaf");
            let room = Room::new("kept-beside");
            let said = head.filter(|line| !line.starts_with("--@ seal"));
            let said = |c| Some(brief(&c).split_once("stopped")?.1.to_string());
            let second = step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
            let stopped = (report.stopped.as_ref()).and_then(|e| Some(e.message.matter()?.code()));
            let text = String::from_utf8_lossy(&bytes).into_owned();
            let top = format!(
            let top = format!("from Aa.Face use N\n\nabbrev pub u : N\nu = {path}\n");
            let top = format!("from Aa.Face use N\n\nabbrev pub u : N\nu = {path}\n");
            let top = format!("from Aa.Nat use N, one\n{top}");
            let top = top.replace("DEEP", &deep(term));
            let upper = [handed("Bb"), handed("Sx"), c, d];
            let whole = check(&alone, [handed("Aa"), handed("Ab")], &[]);
            lower("", "");
            lower("", "pub use Ab.Mid as mid\n");
            lower(&now);
            lower(&then);
            made.carried
            matches!(made.carried, Some(Ok(_))),
            matches!(middle.carried, Some(Ok(_))),
            meanwhile: Default::default(),
            middle.carried
            modules,
            None,
            room,
            root,
            root,
            said.contains(why) && said.is_empty() == why.is_empty(),
            said.map(str::to_string).collect()
            secret_stated: true,
            SHOWS.set(None);
            SHOWS.set(None);
            SHOWS.set(Some("Aa.Face"));
            SHOWS.set(Some(module));
            Some("Aa/Aa.Low.oantt"),
            STACK_NOW.set(None);
            STACK_NOW.set(stack);
            stands_below: false,
            STATEMENTS_ALONE.set(false);
            STATEMENTS_ALONE.set(false);
            STATEMENTS_ALONE.set(true);
            STATEMENTS_ALONE.set(true);
            std::fs::create_dir_all(room.0.join(folder)).expect("a folder");
            step(&room, "Aa", &["Aa.Nat"], vec![("Aa", a.clone())], &[]);
            step_as(&room, "Cc", &["Cc.Top"], all, &[], false)
            step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false).accepted()
            step_as(room, "Dd", &["Dd.Top"], all, below, false)
            stopped_by(&step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]))
            top,
            true => format!("pub data {x} : Type 0 where\n"),
            true => String::new(),
            turns: false,
            upper.push(("Cc", c));
            vec![("Aa", aa)],
            vec![("Aa", Vec::new()), bb()],
            vec![(format!("{root}.Top").leak() as &'static str, text)],
            vec![handed("Aa"), handed("Ab")],
            |room: &Room, handed, below: &[&str]| step(room, "Dd", &["Dd.Top"], handed, below);
            }
            }
            }
            }
            } else {
            };
            };
            };
            };
        !above.accepted(),
        ""
        "\npub record R : Type 0 where\n  pub x : N\n\nabbrev pub d : R\nd = record { x = z }\n";
        "Aa" => aa(AA_NAT),
        "Aa",
        "Aa.Half",
        "Ab" => vec![("Ab.Mid", "from Aa.Nat use N, one, z\n\nabbrev pub x : N\nx = one\n\nabbrev pub late : N\nlate = z\n".to_string())],
        "Bb" => vec![("Bb.Top", "pub from Aa.Nat use N\nfrom Ab.Mid use x\n\nabbrev pub y : N\ny = x\n".to_string())],
        "Bb",
        "Bb",
        "Bb",
        "Bb",
        "Bb",
        "Bb.Top",
        "Cc",
        "Cc",
        "Cc",
        "Core",
        "from Aa.Nat use N, one, z\n\nabbrev pub x : N\nx = one\n\nabbrev pub late : N\nlate = z\n";
        "from Aa.Nat use N, z, s, Path\n\npub q : N\nq = z\n\nabbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev none : N → N\nnone z = z\nnone (s n) = none n\n\ndear : Path N (none ({twice}s z{end})) z\ndear = λ _. z\n"
        "from Aa.Nat use N, z, s, Path\n\npub q : N\nq = z\n\nabbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev none : N → N\nnone z = z\nnone (s n) = none n\n\ndear : Path N (none ({twice}s z{end})) z\ndear = λ _. z\n"
        "pub Bb : record { X : record { u : Unit {0} } }\nBb = record { X = record { u = tt } }\n";
        "pub from Aa.Nat use N, one\n\npub fine : N\nfine = one\n\npub ill : N\nill = Aa.Stops.x\n";
        "pub from Aa.Nat use N, one\npub use Aa.More as more\nfrom Aa.Face.Hid use h\n\nabbrev pub top : N\ntop = h\n\nkept : N\nkept = one\n{more}"
        "pub from Aa.Nat use N\nfrom Ab.Mid use x\n\nabbrev pub y : N\ny = x\n".to_string(),
        "pub use Ff.Top as f\nfrom base.Nat use N, Path\n\npub m : Path N f.h f.h\nm = λ _. f.h\n";
        "pub use Ff.Top as f\nfrom base.Nat use N, Path\n\npub m : Path N f.x f.x\nm = λ _. f.x\n";
        "the step reads `Aa.Other.T` as the field"
        "use Aa.Nat\n\npub b : Type 0\nb = ?\n".to_string(),
        "{carried:?}"
        "{said}"
        &["Aa"],
        &["Aa"],
        &["Aa"],
        &["Aa"],
        &["Aa.Face", "Aa.Other"],
        &["Bb"],
        &["Bb"],
        &["Bb.Mid"],
        &["Bb.Mid"],
        &["Bb.Top"],
        &["Bb.Top"],
        &["Bb.Top"],
        &["Cc.Top"],
        &["Core.Nat"],
        &[],
        &[],
        &room,
        &room,
        &room,
        &room,
        &room,
        &room,
        &room,
        &room,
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
        ("Aa", &["base"]),
        ("Aa", &["base"]),
        ("Aa", &["base"]),
        ("Aa", &["base"]),
        ("Aa", &["base"]),
        ("Aa", &["base"]),
        ("Aa", one("Aa.Top", a), &[][..]),
        ("Aa.Ax", "from Aa.Nat use N\n\naxiom pub ax : N\n".to_string()),
        ("Aa.Ay", "from Aa.Nat use N\n\naxiom pub ay : N\n".to_string()),
        ("Aa.Extra.Kid", "Aa.Extra", Some(kid)),
        ("Aa.Face", "Aa.Extra", Some(face)),
        ("Aa.Face", "pub data N : Type 0 where\n  z : N\n"),
        ("Aa.Nat", "Aa.Nat.Extra", None),
        ("Aa.Nat", AA_NAT.to_string()),
        ("Aa.Nat", format!("{HEAD}unfoldable pub two : N\ntwo = z\n")),
        ("Aa.Nat", HEAD.to_string()),
        ("Aa.Other", "pub data T : Type 0 where\n  c : T\n"),
        ("Aa.Top", "pub data N : Type 0 where\n  z : N\n".to_string()),
        ("Aa.Top", "pub data N : Type 0 where\n  z : N\n".to_string()),
        ("Aa.Unstated", mods.to_string()),
        ("Aa.Unstated.In", format!("pub mod Deep\n{}", x("x"))),
        ("Aa.Unstated.In.Deep", x("y")),
        ("Aa.Unstated.Pass", pass.to_string()),
        ("Ab", vec![("Ab.Mid", text), ("Ab.Low", low)])
        ("Ab", vec![("Ab.Mid", text)])
        ("Bb", "Dd", "Dd.Top", "pub from Bb.Top use x\n", true),
        ("Bb", &["Aa", "base"]),
        ("Bb", &["Aa"]),
        ("Bb", &["base", "Ff"]),
        ("Bb", &["base", "Ff"]),
        ("Bb", one("Bb.Top", b), &["Aa", "Ff"]),
        ("Bb.Names", "from Aa.Nat use unread\nuse Aa.Stops\n"),
        ("Bb.Over", "use Aa.Stops\n"),
        ("Bb.Own", "pub from Bb.Path use none\nuse Aa.Stops\n"),
        ("Bb.Path", by_a_path),
        ("Bb.Stops", "from Aa.None use x\n".to_string()),
        ("Bb.Top", "pub use Bb.Unstated as M\n".to_string()),
        ("Bb.Top.f.Hid.h", false),
        ("Bb.Top.f.kept", false),
        ("Bb.Top.f.Kid.k", true),
        ("Bb.Top.f.more.idle", true),
        ("Bb.Top.f.more.one", false),
        ("Bb.Top.f.one", true),
        ("Bb.Top.f.top", true),
        ("Bb.Unstated", unstated.to_string()),
        ("Bb.Unstated.Kid", A_CHILD_ALONE.to_string()),
        ("behind", filled("behind", "or FACE")),
        ("behind_its_own", filled("behind_its_own", "uses FACE")),
        ("Cc", &["base", "Bb", "Ff"]),
        ("Cc", &["base", "Bb", "Ff"]),
        ("Cc", &["Bb", "base"]),
        ("Cc", &["Dd", "base", "Sx"]),
        ("Cc", &["Xx", "Aa", "base"]),
        ("Cc", &["Xx", "base"]),
        ("Cc", &["Xx", "base"]),
        ("Cc", vec![("Cc.Top", c.to_string())]),
        ("Cc.Names", "use Bb.Names\n"),
        ("Cc.Over", "use Bb.Over\n"),
        ("Cc.Own", "use Bb.Own\n"),
        ("Cc.Past", "from Aa.More use two\n"),
        ("Cc.Reached", "from Aa.More use two\n"),
        ("Cc.Reaches", "use Cc.Reached\n"),
        ("Cc.Top", "from Bb.Path use N, fine\n\nx : N\nx = fine\n"),
        ("Dd", "Ee", "Ee.Top", "pub from Dd.Top use x\n", true),
        ("Dd", &["Bb"]),
        ("Ee", "Ff", "Ff.Top", "use Aa.Unstated.In\n", false),
        ("Ff", &["Aa"]),
        ("Ff", &["base"]),
        ("Ff", one("Ff.Top", "pub from Aa.Top use x\n"), &["Aa"]),
        ("from Aa.Face use top\n", "", true),
        ("mod In\npub mod Pass\n", false),
        ("nothing-by-a-row", "use Aa.Shape as f\n", None),
        ("nothing-by-an-item", item, None),
        ("nothing-by-the-host", item, Some("Aa.Shape")),
        ("pub from Aa.Nat use N\n", None, Some("Aa/Aa.Low.oantt"), ""),
        ("pub mod In\npub mod Pass\n", true),
        ("q", filled("q", "or FACE ⟦FACE late behind Bb.Top y⟧")),
        ("q", filled("q", "uses FACE ⟦Cc.Top late behind Bb.Top y⟧")),
        ("q", in_a_text.to_string()),
        ("Sx", &[]),
        ("Xx", &["Aa", "base"]),
        ("Xx", &["Aa", "base"]),
        ("Xx", &["Aa", "base"]),
        (ab.1).extend(["Ab.Other", "Ab.Deep.Er"].map(|name| (name, late.to_string())));
        (beside_a_skip, stop),
        (c.accepted(), c.opened_for_nothing.len(), left, brief(&c))
        (passes, "", true),
        (passes, "\npub ours : N\nours = one\n", false),
        (probe, None),
        (report.decls.iter().map(|d| (&*d.name, d.status))).collect()
        (root, vec![(top, text.to_string())])
        (star, None),
        (step(&room, own, &[top], handed, below), of_it)
        (top, Some("Aa.Low.oantt"), None, ""),
        (tries, stop),
        )
        )
        )
        )
        )
        ));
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
        );
        .accepted()
        .accepted()
        .collect();
        .collect();
        .into_iter()
        .map(super::archive::as_this_test_has_it)
        .map(|(name, text)| (name.to_string(), text.clone()))
        .map(|(shows, if_filed)| lower(&Room::new("by-a-bug"), shows, "Aa.Bad", if_filed));
        // (and over what a second step has carried on)
        // (each run: whether it allows holes, and whether it carries)
        ["S", "T", "U"].map(|name| room.0.join(format!("Bb/Bb.{name}.oantt")).exists())
        ]
        ]
        ] {
        ] {
        ];
        ];
        ];
        ];
        ];
        ];
        ];
        ];
        ];
        _ => vec![("Sx.Syn", String::new())],
        a.push((
        aa.extend((!line.is_empty()).then(|| ("Aa.Unstated.d", String::new())));
        aa.extend(more.map(|text| (shows, text.to_string())));
        absent.push((below, Vec::new()));
        all
        all.iter().map(|axiom| axiom.whole_name()).collect()
        all[2].1.insert_str(0, &line);
        Arc::new(stated) as Arc<dyn Plugin>
        archive: None,
        AS_TEXTS.set(&[]);
        AS_TEXTS.set(if root == "Ab" { &["Ab"] } else { &[] });
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!first.module("Cc.Top").expect("reported").accepted());
        assert!(!report.only_waiting(), "the refusal is {half}'s own");
        assert!(!whole.accepted(), "PREMISE: {}", brief(&whole));
        assert!(accepted("Cc.Top") && !accepted("Cc.Up"), "{top}");
        assert!(accepted("Cc.Top") && !accepted("Dd.Top"), "PREMISE: {path}");
        assert!(between.accepted(), "PREMISE: {}", brief(&between));
        assert!(brief(&made).contains("is private to"), "{}", brief(&made));
        assert!(checked.accepted(), "{}", brief(&checked));
        assert!(cold == cut && warm == cut, "{:?} {:?}", cold.0, cut.0);
        assert!(left(&[(false, false), (true, false), (false, false)]) == fresh);
        assert!(left(&[(true, true)]) == fresh);
        assert!(lower(&room, "Aa.Nat", bad, None).is_ok(), "{bad}");
        assert!(lower.accepted(), "PREMISE: {}", brief(&lower));
        assert!(made.accepted(), "{tag}: {}", brief(&made));
        assert!(made.accepted(), "{tag}: {}", brief(&made));
        assert!(made.accepted(), "{}", brief(&made));
        assert!(matches!(&cut.carried, Some(Ok(parts)) if !parts.is_empty()));
        assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
        assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
        assert!(said.contains("from Aa.Face use two"), "{said}");
        assert!(said.contains("only an excerpt of that module"), "{said}");
        assert!(said.contains("‹out of reach Aa.Nat.N›"), "{said}");
        assert!(said.contains(&format!("say of `{data}`")), "{said}");
        assert!(step(&room, "Aa", &["Aa.Nat"], vec![nat()], &[]).accepted());
        assert!(step(&room, "Aa", &["Aa.Nat"], vec![nat()], &[]).accepted());
        assert!(step(&room, "Ab", &["Ab.Mid"], vec![nat(), mid()], &["Aa"]).accepted());
        assert!(step(&room, "Bb", &["Bb.Top"], handed, &["Aa", "Ab"]).accepted());
        assert!(step(&room, "Dd", &["Dd.Top"], handed, &["Bb"]).accepted());
        assert!(stopped_by(&mended).is_none() && !mended.accepted(), "{top}");
        assert!(stops, "{shows}: {:?}", made.carried);
        assert!(taken || said.contains(crate::carried::DISAGREE), "{said}");
        assert!(warm.2 == cold.2, "{g} {low}");
        assert_eq!((warm.0, warm.1, cold.0), (true, idle, true), "{}", warm.3);
        assert_eq!(above.accepted(), line.is_empty(), "{}", brief(&above));
        assert_eq!(above.accepted(), line.is_empty(), "{}", brief(&above));
        assert_eq!(c.accepted(), taken, "{}", brief(&c));
        assert_eq!(from_its_file.is_some(), taken, "{of}: {}", brief(&made));
        assert_eq!(made.accepted(), taken, "{own}: {}", brief(&made));
        assert_eq!(made.accepted(), taken, "{said}");
        assert_eq!(made.accepted(), taken, "{}", brief(&made));
        assert_eq!(named, [true, limit.is_none()]);
        assert_eq!(over_parts(""), Some(LACKS), "at hand first: {at_hand}");
        assert_eq!(record.status, crate::session::Status::Rejected, "{root}");
        assert_eq!(rests, ["Aa.Ax.ax", "Aa.Ay.ay"], "{module}");
        assert_eq!(stopped_by(&asked), Some(LACKS), "{name}");
        assert_eq!(stopped_by(&asked), Some(LACKS), "{name}");
        assert_eq!(stopped_by(&first), stop, "{top}");
        assert_eq!(stopped_by(&over_parts), Some(LACKS), "{path}");
        assert_eq!(told(vec![a(), mid(data)], &["Aa"]), "");
        assert_eq!(two_up.accepted(), open, "{mods}{}", brief(&two_up));
        brief(&step(&room, own, &[top], handed, below))
        check(Some(2 << 20));
        checked
        dir: room.0.join(b),
        files(&room.0.join("Bb").join("carried"))
        for (below, room_of_its_own) in [("Aa", "Ca"), ("Bb", "Cb")] {
        for (module, name, stop) in [("Bb.Top", "y", None), ("Aa.Nat", "one", Some(LACKS))] {
        for (root, face) in [("Cc", "Cc.Face"), ("Ff", "Ff.Face")] {
        for (text, taken) in [
        for at_hand in [true, false] {
        for in_steps in [false, true] {
        for path in ["Aa.Unstated.d.x", "Aa.Face.M.d.x"] {
        for text in [
        format!(
        format!(
        format!("module `Bb.Over`: has errors ({})", stopped("Bb.Over"))
        format!("module `{module}` has no `{name}` that can be named from here")
        format!("pub {good} : N\n{good} = {is}\n\npub {bad} : N\n{bad} = N\n")
        format!("{uses}{}", half("good", "unread", "bad")),
        GOES.set(goes);
        handed("Bb"),
        handed.push((own, modules));
        HOLES.set(holes);
        if at_hand {
        if let Some(folder) = planted {
        k : (r : R) → Id N r.f.Ab.late one\nk r = r.e\n";
        left.retain(|(at, _)| at.starts_with("carried") || at.ends_with("Bb.X.oantt"));
        let (cold, warm) = (written(), written());
        let (mut all, line) = (with_a_face(""), format!("pub from Aa.More use {of} as r\n"));
        let (own, top) = handed.last().map(|it| (it.0, it.1[0].0)).expect("its own");
        let (path, name) = term.rsplit_once('.').expect("a path");
        let (room, face) = (Room::new("private-line"), with_a_child_to_hide(mods));
        let (sx, cc) = (vec![("Sx.Syn", "".into())], vec![("Cc.Top", top.into())]);
        let (warm, cold) = (Room::new("hands-on-warm"), Room::new("hands-on-cold"));
        let (warm, cold) = (run(&warm, g, low), run(&cold, g, low));
        let _ = std::fs::remove_dir_all(room.0.join("Cc"));
        let _ = std::fs::remove_dir_all(room.0.join("Dd"));
        let _ = std::fs::remove_dir_all(room.0.join(own));
        let aa = [
        let aa = [("Aa.Nat", HEAD), ("Aa.Low", low), ("Aa.Top", top)];
        let aa = vec![("Aa.Nat", HEAD.to_string()), ("Aa.Extra", extra.clone())];
        let aa = vec![("Aa.Nat", HEAD.to_string()), (bad, "use Aa.Nope\n".into())];
        let aa = Vec::from(aa.map(|(name, text)| (name, text.to_string())));
        let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
        let aa: Library = texts.map(|(name, text)| (name, text.to_string())).into();
        let ab: Library = vec![
        let above = step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        let above = step(&room, "Dd", &["Dd.Top"], handed, &["Cc"]);
        let above = |body: &str| {
        let accepted = |module| c.module(module).expect("reported").accepted();
        let accepted = |module| whole.module(module).expect("reported").accepted();
        let all = [("Aa", face(of)), ("Bb", b.clone()), ("Cc", c.clone())];
        let all = vec![
        let all = vec![("Aa", aa(AA_NAT)), ("Ab", ab), ("Cc", cc)];
        let all = vec![("Aa", vec![]), ("Ab", vec![]), handed("Bb"), c];
        let all: Vec<&str> = face.iter().map(|(name, _)| *name).collect();
        let asked = step(&room, "Cc", &["Cc.Top"], asked, &["Bb"]);
        let asked = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
        let asked = vec![none("Aa"), none("Ab"), b.clone(), c.clone()];
        let b = over_a_face(&room, "Bb", face.clone(), passes);
        let b = over_a_face(&room, "Bb", lib.clone(), "pub use Aa.Shape as f\n");
        let b = over_a_face(&room, "Bb", with_a_face(""), passes);
        let b = over_a_face(&room, "Bb", with_a_face(more), "pub use Aa.Face as f\n");
        let b = vec![("Bb.Bad", bad), ("Bb.Mid", format!("{head}{mid}"))];
        let bad = format!("{head}\npub bad : N\nbad = {bad}\n\npub ok : N\nok = one\n");
        let bb = [
        let bb = Vec::from_iter(bb.map(|(name, text)| (name, text.to_string())));
        let bb = || ("Bb", vec![("Bb.Top", "pub use Aa.Nat as n\n".to_string())]);
        let below: &[&str] = if aa.is_empty() {
        let between = step(&room, "Cc", &["Cc.Face"], handed, &["Aa"]);
        let c = "use Dd.Top\n\nx : Bb.Top.f.N\nx = Bb.Top.f.top\n".to_string();
        let c = ("Cc", vec![("Cc.Top", c)]);
        let c = ("Cc", vec![("Cc.Top", top.to_string()), face]);
        let c = check(None);
        let c = format!("filled: {name} : Bb.Top.N = Bb.Top.other by Aa.Own");
        let c = format!("use Aa.Nat\nfrom Bb.Top use N, y\n\nf : N → N\nf unread = {body}\n");
        let c = own(
        let c = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
        let c = step(room, "Bb", &["Bb.An"], handed, &[]);
        let c = step(room, "Cc", &["Cc.Top"], handed, below);
        let c = vec![("Cc.Mid", mid.to_string()), ("Cc.Top", top.to_string())];
        let c = vec![("Cc.Top", "from Aa.Unstated.In.Deep use y\n".to_string())];
        let c = vec![("Cc.Top", c)];
        let c = vec![("Cc.Top", text.to_string())];
        let cache = Some(Cache { dir, threads: 0 });
        let cc = vec![("Cc.Top", top.to_string())];
        let check = |other: &str| {
        let check = |room: &Room, lower: [(&'static str, Library); 2], below: &[&str]| {
        let check = |stack| {
        let checked = crate::session::check_with(text, "File", &mut resolve, opts);
        let checked = step_as(&room, "Cc", &["Cc.Top"], all, &["Bb"], false);
        let checked = step_as(&Room::new("no-root"), "Cc", &[root], all, &[], false);
        let cut = (cut.carried, files(&room.0.join("Cut/carried")));
        let cut = step(
        let d = format!(
        let d = over_a_face(&room, "Dd", lib.clone(), text);
        let d = over_a_face(&room, "Dd", with_a_face(more), other);
        let d = own("Dd", d);
        let d = vec![("Dd.Top", "from Cc.Top use x\n".to_string())];
        let d = vec![("Dd.Top", "pub use Bb.Top.p as q\n".to_string())];
        let decls = &checked.module("Cc.Top").expect("reported").decls;
        let e = vec![("Ee.Top", "from Aa.Unstated.In.Deep use y\n".to_string())];
        let f = vec![("Ff.Top", "pub use Aa.Shape as f\n".to_string())];
        let face = "pub from Aa.Face use N\npub use Aa.Face.M\n".to_string();
        let face = ("Cc.Top.Face", "pub use Ab.Mid as mid\n".to_string());
        let face = with_a_child_to_hide(&format!("{line}pub mod Pass\n"));
        let face = with_a_child_to_hide(mods);
        let first = check("use Ab.Nope\n");
        let fresh = left(&[]);
        let from_its_file = made
        let g = vec![("Gg.Top", "use Ff.Top as a\nuse Bb.Top as b\n".to_string())];
        let handed = [absent.clone(), vec![(below, lower), (own, its.clone())]].concat();
        let handed = [all.to_vec(), vec![("Dd", d)]].concat();
        let handed = [handed, vec![(own, of_it.clone())]].concat();
        let handed = a_part_that_shows_nothing(&room);
        let handed = vec![
        let handed = vec![
        let handed = vec![
        let handed = vec![("Aa", a.clone()), ("Bb", b.clone())];
        let handed = vec![("Aa", aa), ("Bb", b.clone()), ("Cc", c)];
        let handed = vec![("Aa", aa.clone()), (own, vec![(top, text)])];
        let handed = vec![("Aa", face), ("Bb", bb.clone())];
        let handed = vec![("Aa", Library::new()), ("Bb", b.clone()), c];
        let handed = vec![("Aa", vec![("Aa.Low", low)]), ("Bb", bb)];
        let handed = vec![("Aa", vec![]), ("Bb", vec![]), ("Dd", d), ("Ee", e)];
        let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c.clone())];
        let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Dd", d), ("Cc", c)];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Dd", d.clone())];
        let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", top)])];
        let handed = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Face", face)])];
        let handed = vec![("Aa", Vec::new()), ("Dd", d.clone()), ("Ff", f.clone())];
        let handed = vec![nat(), mid(), b.clone()];
        let handed = vec![none("Aa"), mid(data), none("Bb"), c.clone(), d.clone()];
        let handed = vec![none("Aa"), none("Cc"), ("Dd", vec![("Dd.Top", top)])];
        let item = |x: &str| match x == data {
        let its = vec![(top, text.to_string())];
        let left = |before: &[(bool, bool)]| {
        let lines = |bytes: Vec<u8>| -> Vec<String> {
        let low = format!("pub b : Unit {{0}}\nb = tt\n\npub c : Unit {{0}}\nc = {low}\n");
        let low = format!("{uses}\n{}", item("w"));
        let lower = step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
        let lower = |late: &str, shows: &str| {
        let made = step(&room, "Aa", &["Aa.Low", "Aa.Top"], vec![("Aa", aa)], &[]);
        let made = step(&room, "Aa", &["Aa.Nat", "Aa.Extra"], vec![("Aa", aa)], &[]);
        let made = step(&room, "Aa", &[shows, if_filed], vec![("Aa", aa)], &[]);
        let made = step(&room, "Bb", roots, handed, &["Aa"]);
        let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb", "Dd"]);
        let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
        let made = step(&room, "Ff", &["Ff.Top"], handed, &["Dd"]);
        let made = step(&room, "Gg", &["Gg.Top"], handed, &["Ff", "Dd", "Bb"]);
        let made = step(&room, own, &[top], handed, &[below]);
        let made = step(room, "Aa", &["Aa.Nat", bad], vec![("Aa", aa)], &[]);
        let made = step_as(&room, "Cc", &["Cc.Top"], handed, &below, false);
        let made = step_as(&room, "Dd", &["Dd.Top"], handed, &["Aa", "Bb", "Cc"], false);
        let made = step_under(&room, own, handed.clone(), &deps[..handed.len()], below);
        let mended = check("from Aa.Nat use N, z\n\nabbrev pub late : N\nlate = z\n");
        let middle = step(
        let mut a = aa(AA_NAT);
        let mut aa = vec![("Aa.Nat", HEAD.to_string()), (if_filed, extra.clone())];
        let mut aa: Library = vec![
        let mut ab = handed("Ab");
        let mut left = files(&room.0.join("Bb"));
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
        let named = [above("Aa.Nat.z"), above("Aa.Extra.q")];
        let none = |library| (library, Vec::new());
        let none = |root: &'static str| (root, Library::new());
        let of_it = vec![(top, text.to_string())];
        let opts = CheckOptions {
        let over_parts = check(&room, [("Aa", vec![]), ("Ab", vec![])], &["Bb", "Sx"]);
        let over_parts = |shows: &str| {
        let parts = files(&room.0.join("Bb").join("carried")).into_iter();
        let parts = parts.filter(|(file, _)| file.extension().is_some_and(|it| it == "oantt"));
        let passes = "pub use Aa.Unstated.Pass as p\n";
        let record = decls.iter().find(|it| it.name == "R").expect("reported");
        let report = made.module(half).expect("reported");
        let report = made.module(module).expect("reported");
        let rests = rested_on(&made, module);
        let room = Room::new("a-kept-no");
        let room = Room::new("dropped-at-the-stack");
        let room = Room::new("hosts-term-beside");
        let room = Room::new("if-filed");
        let room = Room::new("if-filed-needed");
        let room = Room::new("into-a-stop");
        let room = Room::new("no-statements");
        let room = Room::new("no-table");
        let room = Room::new("probes-a-part");
        let room = Room::new("shown-and-stopped");
        let room = Room::new("shown-moves");
        let room = Room::new("shown-twice");
        let room = Room::new("still-heads");
        let room = Room::new(tag);
        let roots: Vec<&str> = aa.iter().map(|it| it.0).collect();
        let roots: Vec<&str> = aa.iter().map(|it| it.0).collect();
        let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
        let said = (made.carried.expect("it carries").err()).unwrap_or_default();
        let said = brief(&made);
        let said = brief(&step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false));
        let said = top(data);
        let stated = Texts {
        let stops = matches!(&made.carried, Some(Err(why)) if why.contains(if_filed));
        let text =
        let text = format!(
        let text = format!(
        let text = format!("from Aa.Nat use N, one, z\n\nabbrev pub x : N\nx = one\n{more}");
        let texts = &handed.last().expect("its own").1;
        let texts = [
        let top =
        let top = "filled: reads : Aa.Face.N = Face.M.d.x by Aa.Face".to_string();
        let top = "filled: reads : Cc.Face.N = Face.M.d.x by Cc.Face".to_string();
        let top = format!("filled: q : Ff.Face.N = Ff.Face.mid{below}.late by Ff.Face.mid{below}");
        let top: &'static str = format!("{own}.Top").leak();
        let top: &'static str = format!("{root}.Top").leak();
        let two_up = step(&room, "Ee", &["Ee.Top"], handed, &["Dd"]);
        let uses = "from Aa.Nat use N, one\n";
        let v = |at| if at == n { "z" } else { "one" };
        let whole = check(&Room::new("no-table-whole"), [handed("Aa"), ab], &[]);
        let whole = top(&Room::new("probes-the-whole"), whole, &[]);
        let whole = vec![nat(), mid(), b.clone(), c.clone(), d.clone()];
        let written = || {
        lower = its;
        lower("\nabbrev pub late : N\nlate = z\n", "");
        made.carried.expect("it carries")
        match c.accepted() {
        match root {
        matches!(&carried, [Err(why), Ok(_)] if why.contains("bug")),
        modules: Default::default(),
        next.module(name)
        none("Aa"),
        none("Ab"),
        one("Bb", "pub use Ab.Mid as mid\n"),
        one("Cc", "filled: walks : Ab.Mid.T = Ab.Mid.x"),
        one("Dd", "from Cc.Top use walks\nfrom Ab.Mid use y\n"),
        over_a_face(
        over_a_face(&room, "Bb", face(of), "pub use Aa.Face as f\n");
        over_a_face(&room, "Bb", with_a_face(more), "from Aa.Nat use N\n");
        over_a_face(&room, own, face, passes)
        parts
        record R : Type 0 where\n  f : S\n  open f use *\n  e : Id N Ab.late Ab.late\n\npub M : Type 0\nM = N\n";
        run(&warm, "", "tt");
        said.contains("from Aa.Unstated.Pass.deep use N, y"),
        SAYS_SO.set(false);
        SAYS_SO.set(true);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(shows);
        SHOWS.set(shows);
        SHOWS.set(Some("Aa.Face"));
        SHOWS.set(Some("Aa.Nat"));
        SHOWS.set(Some("Aa.Top"));
        SHOWS.set(Some("Aa.Unstated.In"));
        SHOWS.set(Some("Cc.Face"));
        SHOWS.set(Some(module));
        SHOWS.set(Some(shows));
        SHOWS.set(Some(shows));
        SHOWS_IF_FILED.set(if_filed);
        SHOWS_IF_FILED.set(None);
        SHOWS_IF_FILED.set(None);
        SHOWS_IF_FILED.set(None);
        SHOWS_IF_FILED.set(Some("Aa.Extra"));
        SHOWS_IF_FILED.set(Some(if_filed));
        STATEMENTS_ALONE.set(false);
        STATEMENTS_ALONE.set(false);
        STATEMENTS_ALONE.set(false);
        STATEMENTS_ALONE.set(false);
        STATEMENTS_ALONE.set(true);
        STATEMENTS_ALONE.set(true);
        STATEMENTS_ALONE.set(true);
        STATEMENTS_ALONE.set(true);
        STATEMENTS_ALONE.set(true);
        std::fs::read(&at).expect("its file")
        std::fs::read(room.0.join(own).join("carried/Aa.Lem.oantt")).expect("a part")
        step(
        step(&room, "Aa", &all, vec![("Aa", face.clone())], &[]);
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        step(&room, own, &[top], handed, &["Aa"]);
        step(&room, own, &roots, handed.clone(), below);
        step_as(
        step_under(room, "Cc", all, deps, below).accepted()
        STEPS_NOW.set(limit);
        STEPS_NOW.set(None);
        STEPS_NOW.set(None);
        STEPS_NOW.set(Some(40_000));
        stopped("Cc.Over"),
        told(handed, &["Ab", "Cc"])
        told(vec![none("Aa"), none("Ab"), b, c.clone()], &["Bb"]),
        top("Bb", "Bb.Top", text)
        under: vec![format!("{b}.")],
        vec![
        vec![
        vec![("Aa", a), b.clone()],
        vec![("Aa", a.clone()), ("Bb", lib(&broken))],
        vec![("Aa", a.clone()), ("Bb", lib(&good))],
        vec![("Aa", aa.clone())],
        vec![("Aa", Library::new()), ("Bb", b)],
        vec![("Aa", Library::new()), b, c],
        vec![("Aa", Vec::new()), bb()],
        vec![("Cc.Top", "pub from Bb.Top.f use c\n".to_string())],
        vec![("Core", core.clone())],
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
        } else {
        } else {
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
    (handed[0].1, handed[1].1) = (Vec::new(), Vec::new());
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
    )];
    .into();
    .into();
    .map(|(name, text)| (name, text.to_string()))
    .map(|(name, text)| (name, text.to_string()))
    // (a directory below may hold the check's own modules too, as where a library is split over steps)
    // (a line that is refused for what is at hand, and a line of the check's own, are told as they are)
    // (a stop by a bug of antt's, or by a limit, is no error in a text)
    // (in another state of the library a name that a part showed says something else)
    // (the file in part that this run wrote states no hole, so it serves the next)
    // `data`: the name that is a data type in this state of the library
    // passed on once more, by a step that has the parts alone
    [Vec::new(), face.clone()].map(|aa| {
    ]
    ]
    ]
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
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    a.push((
    a.push(("Aa.Stops", "pub from Aa.Nat use none\n".to_string()));
    A_BUG_STOPS.set(None);
    A_BUG_STOPS.set(None);
    A_BUG_STOPS.set(Some("Aa.Bad"));
    A_BUG_STOPS.set(Some("Aa.Stops"));
    a_name_that_a_part_showed_is_held_where_the_library_is_whole();
    aa
    AN_ENTRY.set(None);
    AN_ENTRY.set(Some(|resolve, opts| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!above.accepted(), "the step reads the definition's field");
    assert!(!made.accepted() && matches!(made.carried, Some(Ok(_))));
    assert!(!one.accepted(), "PREMISE: one check reads the child");
    assert!(!one.accepted(), "PREMISE: one check reads the module");
    assert!(!one.accepted(), "PREMISE: one check reads the module");
    assert!(!room.0.join("Bb/Bb.Mid.oantt").exists());
    assert!(!said.contains("Unstated.In"), "{said}");
    assert!(!second.accepted(), "the kept file holds");
    assert!(!step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]).accepted());
    assert!(a.accepted(), "PREMISE: {}", brief(&a));
    assert!(a.accepted(), "PREMISE: {}", brief(&a));
    assert!(a.accepted(), "PREMISE: {}", brief(&a));
    assert!(a.accepted(), "{}", brief(&a));
    assert!(above.accepted(), "{}", brief(&above));
    assert!(above.accepted(), "{}", brief(&above));
    assert!(b.accepted(), "PREMISE: {}", brief(&b));
    assert!(b.accepted(), "{}", brief(&b));
    assert!(c.first_attempt.is_none() && top.stopped.is_none());
    assert!(carried("", None) == carried(public, None));
    assert!(carried[0] == carried[1]);
    assert!(checked.accepted(), "{}", brief(&checked));
    assert!(first.accepted(), "PREMISE: {}", brief(&first));
    assert!(lower.accepted(), "PREMISE: {}", brief(&lower));
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.accepted(), "{}", brief(&made));
    assert!(made.module("Bb.Mid").expect("reported").file_written);
    assert!(matches!(b.carried, Some(Ok(_))), "{:?}", b.carried);
    assert!(matches!(made.carried, Some(Err(_))), "{:?}", made.carried);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    assert!(one.accepted(), "PREMISE: {}", brief(&one));
    assert!(report("Cc.Top").all_admitted(), "{}", brief(&made));
    assert!(run(&format!("{m}\n-- again\n")));
    assert!(run(m));
    assert!(said.contains("Aa.Low: `dear` was not admitted: "), "{said}");
    assert!(said.contains("from Ff.Top use h"), "{said}");
    assert!(said.contains("from Ff.Top use x"), "{said}");
    assert!(said.contains(lost), "{said}");
    assert!(shown != carried(public, Some("Aa.Face")));
    assert!(shown == carried(private, Some("Aa.Face")));
    assert!(shown.len() > carried("", None).len());
    assert!(step(&room, "Aa", &roots, vec![("Aa", a.clone())], &[]).accepted());
    assert!(step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]).accepted());
    assert!(step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]).accepted());
    assert!(step(room, "Aa", &["Aa.Nat"], vec![handed("Aa")], &[]).accepted());
    assert!(step(room, "Bb", &["Bb.Top"], lower, &["Aa", "Ab"]).accepted());
    assert!(step(room, "Sx", &["Sx.Syn"], vec![handed("Sx")], &[]).accepted());
    assert!(stopped("Bb.Own").starts_with(&no_name("Bb.Path", "none")));
    assert!(taken("Bb.C") && taken("Bb.D"));
    assert!(words.ends_with(crate::artifact::HOLED_FILE), "{words}");
    assert!(x.accepted(), "PREMISE: {}", brief(&x));
    assert!(x.accepted(), "PREMISE: {}", brief(&x));
    assert_eq!(
    assert_eq!(
    assert_eq!([whole, above], [false, false]);
    assert_eq!(admitted, [true, true, false, false], "{}", brief(&made));
    assert_eq!(checked, Some(LACKS));
    assert_eq!(first, [true; 3]);
    assert_eq!(heads("Aa.Nat.one"), heads("Aa.More.two"));
    assert_eq!(made.carried, Some(Ok(vec!["Aa.More".to_string()])));
    assert_eq!(made.carried, Some(Ok(vec!["Aa.Nat".to_string()])));
    assert_eq!(names(made.axioms()), ["Aa.Face.given"], "{}", brief(&made));
    assert_eq!(past.expect("stopped").words(), not_carried);
    assert_eq!(rested_on(&made, "Cc.Top"), ["Aa.Face.given"]);
    assert_eq!(rows("Aa.Half"), [("bad", Rejected)]);
    assert_eq!(rows("Bb.Half"), [("ill", Rejected)]);
    assert_eq!(rows("Cc.Top"), told, "{}", brief(&made));
    assert_eq!(second, [false, true, false]);
    assert_eq!(stopped("Bb.Names"), again("Bb.Names", &unread));
    assert_eq!(stopped("Bb.Over"), again("Bb.Over", not_carried));
    assert_eq!(stopped("Cc.Reached"), not_carried);
    assert_eq!(told(vec![a(), mid("")], &["Aa"]), "");
    assert_eq!(told(vec![a()], &[]), "");
    assert_eq!(told(vec![none("Aa"), mid(""), b.clone()], &["Ab"]), "");
    assert_eq!(top(""), "");
    assert_eq!(top.rests_on.len(), 1);
    assert_ne!(text, A_FIELD_BELOW_A_STAR, "PREMISE");
    AT_THE_TOP.set(false);
    AT_THE_TOP.set(false);
    AT_THE_TOP.set(false);
    AT_THE_TOP.set(false);
    AT_THE_TOP.set(true);
    AT_THE_TOP.set(true);
    AT_THE_TOP.set(true);
    AT_THE_TOP.set(true);
    AT_THE_TOP.set(true);
    AT_THE_TOP.set(true);
    both("Aa", "Aa.Face", vec![("Aa", face.clone())], &[]);
    both("Bb", "Bb.Top", vec![("Aa", face), ("Bb", b)], &["Aa"]);
    const KID: [[&str; 3]; 1] = [["Bb", "Aa", "Bb.Unstated.Kid"]];
    DRAWS.set(None);
    DRAWS.set(Some(7));
    for (below, own, top, text, taken) in [
    for (body, taken) in [("y", true), ("Nat.one", false)] {
    for (g, low, idle) in [("", "tt", 0), (covers, "tt", 2), (covers, "nope", 2)] {
    for (mods, open) in [
    for (more, taken) in [(public, true), ("", false), (public, true)] {
    for (n, below) in ["", ".Kid", ".Kid.low", ".Kid.low.Deep"].iter().enumerate() {
    for (name, top) in [
    for (of, taken) in [("two", true), ("idle", false)] {
    for (other, more, taken) in [
    for (own, modules, below) in [
    for (root, ab) in [("Ab", on_a_cycle), ("Cc.Top", Vec::new())] {
    for (shows, if_filed, more) in [
    for (tag, text, shows) in [
    for (term, taken) in [
    for (top, goes, planted, why) in [
    for (top, stop) in [
    for (top, term) in [(in_a_text, "unread"), (filled, "Nat.unread")] {
    for at_hand in [true, false] {
    for bad in ["?", "Type 0"] {
    for bad in ["Aa.Nat.Bad", "Aa.Nat.Dir.Bad"] {
    for below in [["Bb", "Dd"], ["Dd", "Bb"]] {
    for data in ["y", "w"] {
    for half in ["Aa.Half", "Bb.Half"] {
    for kid in ["", child] {
    for limit in [None, Some(40_000)] {
    for line in ["", "mod d\n", "pub mod d\n"] {
    for mid in ["", "pub use Aa.Nat as n\n"] {
    for module in ["Aa.Mid", "Aa.Lem", "Dd.Top"] {
    for name in ["applies", "takes"] {
    for name in ["asks", "walks_it"] {
    for path in ["Aa.Unstated.d.x", "Aa.Face.M.d.x"] {
    for path in ["Ab.Other.late", "package.Ab.Other.late", "Ab.Deep.Er.late"] {
    for top in [asks, "from Cc.Top.Face use *\n"] {
    GOES.set(None);
    GOES.set(Some("Bb.A.oantt"));
    handed
    handed.push(("Cc", one("Cc.Top", c)));
    HOLES.set(false);
    HOLES.set(false);
    HOLES.set(true);
    HOLES.set(true);
    let (a, b) = (vec![("Aa.More", over(AA_MORE))], vec![("Bb.Top", over(BB))]);
    let (a, head) = (aa(AA_NAT), "from Aa.Nat use N, one\n");
    let (a, head) = (aa(AA_NAT), "from Aa.Nat use N, one\n");
    let (a, none) = (|| ("Aa", aa(AA_NAT)), |root| (root, Vec::new()));
    let (b, c, d) = (
    let (f, f2) = ("pub from Aa.M Aa.Nat.ax use c\n", "pub from Aa.F use c\n");
    let (face, kid) = ("pub use Aa.Extra as e\n", "pub k : Type 1\nk = Type 0\n");
    let (handed, roots) = (vec![("Aa", a), ("Bb", b.clone())], ["Bb.Top", "Bb.Stops"]);
    let (made, _) = a_step("Cc", c, vec![("Aa", Vec::new()), ("Bb", b)], &["Bb"]);
    let (made, b) = a_step("Bb", b, vec![("Aa", face)], &["Aa"]);
    let (private, public) = ("\nmine : N\nmine = one\n", "\npub ours : N\nours = one\n");
    let (room, face) = (Room::new("shown"), with_a_face(""));
    let (room, face) = (Room::new("statements"), with_a_face(more));
    let (twice, end) = ("dbl (".repeat(16), ")".repeat(16));
    let (twice, end) = ("dbl (".repeat(16), ")".repeat(16));
    let [b, d] = [("Bb", "pub mod In\n"), ("Dd", "mod In\n")].map(|(own, line)| {
    let [holed, _] = [true, false].map(|holes| {
    let [said, _] = both_ways(&room, &with_a_face(""), &b, "use Bb.Top\n");
    let a = "from base.Nat use N, z\n\npub x : N\nx = z\n";
    let a = [("Aa.Nat", &*nat), ("Aa.M", m), ("Aa.F", f), ("Aa.F2", f2)];
    let a = aa(AA_NAT);
    let a = step(room, "Aa", &roots, vec![("Aa", face.clone())], &[]);
    let a = step_under(&room, "Aa", vec![("Aa", aa.clone())], &deps[..1], &[]);
    let a = step_under(&room, "Aa", vec![("Aa", aa.clone())], &deps[..1], &[]);
    let a = step_under(&room, "Aa", vec![("Aa", aa.clone())], &then[..1], &[]);
    let a = vec![("Aa.Nat", AA_NAT.to_string()), ("Aa.Own", own.to_string())];
    let a: Library = a.map(|(name, text)| (name, text.to_string())).into();
    let a_step = |own, text: &str, handed: Vec<(&'static str, Library)>, below: &[&str]| {
    let aa = [("Aa.Nat", HEAD), ("Aa.Low", low), ("Aa.Top", top)];
    let aa = vec![
    let aa = with_a_lemma_on_axioms(&room);
    let aa = with_a_lemma_on_axioms(&room);
    let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
    let aa: Library = texts.map(|(name, text)| (name, text.to_string())).into();
    let aa: Library = vec![
    let aa: Library = vec![
    let aa: Library = vec![
    let aa: Library = vec![("Aa.Face", "pub data N : Type 0 where\n  z : N\n".into())];
    let aa: Library = vec![("Aa.Top", late.into())];
    let aa: Library = vec![("Aa.Top", top.to_string())];
    let above = "from Bb.Top use N, y\nfrom Cc.Top use q\n\npub p : Id N q y\np = refl\n";
    let above = accepted(&room, Vec::new(), Vec::new(), &["Dd"]);
    let above = step(
    let above = step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    let above = step_under(&room, "Cc", handed, deps, &["Bb"]);
    let above = step_under(&room, "Cc", handed, deps, &["Xx"]);
    let above = || vec![("Aa", Vec::new()), ("Xx", xx.clone()), ("Cc", cc.clone())];
    let accepted = |room: &Room, aa: Library, bb: Library, below: &[&str]| {
    let admitted = (top.decls.iter()).map(|d| d.status == crate::session::Status::Admitted);
    let admitted: Vec<bool> = admitted.collect();
    let again = |module: &str, line: &str| {
    let all = vec![
    let asked_for = step_as(&room, "Cd", &["Cc.Past"], handed.clone(), &below, false);
    let asks = "filled: asks : Bb.Top.N = Bb.Top.y or Ab.Mid";
    let asks = "filled: q : Bb.Top.N = Bb.Top.y uses Ab.Mid ⟦Bb.Top y or Bb.Top y⟧";
    let at = "from Aa.Top use N, z, s, Path\n";
    let at = room.0.join("Bb/Bb.Top.oantt");
    let b =
    let b =
    let b = "from Aa.Nat use N, one\n\nabbrev pub y : N\ny = one\n";
    let b = "pub from Aa.Face use N\nfrom Aa.Face use given\n\nabbrev pub y : N\ny = given\n";
    let b = "pub from Aa.Nat use N, z, s\n\nabbrev pub x : N\nx = Aa.Own.o {0}\n\nabbrev pub other : N\nother = s z\n";
    let b = "pub from Aa.Nat use N\n\nabbrev pub y : N\ny = Aa.Nat.one\n";
    let b = "pub use Aa.Face as f\npub from Aa.Nat use z\nfrom Aa.Nat use N, Path, two\n\npub m : Path N two two\nm = λ _. two\n\nabbrev pub Q : Type 0\nQ = Path N two z\n";
    let b = ("Bb", vec![("Bb.Top", "pub use Aa.F2 as f\n".to_string())]);
    let b = ("Bb", vec![("Bb.Top", b.to_string())]);
    let b = [("Bb.Top", top), ("Bb.Low", low), ("Bb.Proof", proof)];
    let b = over_a_face(&room, "Bb", aa(AA_NAT), b);
    let b = over_a_face(&room, "Bb", aa(AA_NAT), b);
    let b = over_a_face(&room, "Bb", aa, b);
    let b = over_a_face(&room, "Bb", face("two"), "pub use Aa.Face as f\n");
    let b = over_a_face(&room, "Bb", face, "pub use Aa.Unstated.Pass as p\n");
    let b = over_a_face(&room, "Bb", face.clone(), "pub use Aa.Face as f\n");
    let b = over_a_face(&room, "Bb", face.clone(), "pub use Aa.Unstated.Pass as p\n");
    let b = over_a_face(&room, "Bb", with_a_face(""), text);
    let b = own(
    let b = step(room, own, &[top], handed, &["Aa"]);
    let b = step_under(&room, "Bb", handed, &deps[..2], &["Aa"]);
    let b = vec![
    let b = vec![(
    let b = vec![("Bb.Top", "pub use Aa.Mid as m\n".to_string())];
    let b = Vec::from(b.map(|(name, text)| (name, text.to_string())));
    let b = |more: &str| {
    let b: Library = [
    let bb = vec![("Bb.S", of("s")), ("Bb.U", of("u")), ("Bb.T", t.into())];
    let bb = vec![("Bb.Top", b.to_string())];
    let bb = || ("Bb", vec![("Bb.Top", field.clone())]);
    let bb: Library = vec![
    let bb: Library = vec![("Bb.Top", "".into()), ("Bb.Top.Kid", A_CHILD_ALONE.into())];
    let below = ["Bb", "Bb=Cc"];
    let below = ["Bb", "Sx"].map(|b| Below {
    let below: Vec<Below> = below
    let beside_a_skip = &format!("{tries}\nhole : N\nhole = ?\n\nskipped : N\nskipped = hole\n");
    let both = |own: &'static str,
    let broken = format!("{head}\npub ok : N\nok = (\n");
    let by_a_path =
    let c = "from Bb.Half use N, ill\nuse Bb.Half.h\n\nx : N\nx = Bb.Top.top\n\ny : N\ny = h.good\n\nv : N\nv = ill\n\nw : N\nw = h.bad\n";
    let c = "from Bb.Top use m\n\nbad : Type 0\nbad = m\n".to_string();
    let c = "from Bb.Top use m\n\nbad : Type 0\nbad = m\n";
    let c = "from Bb.Top use N, y\n\nabbrev pub x : N\nx = y\n";
    let c = "pub x : Bb.Top.f.N\nx = Bb.Top.f.r\n".to_string();
    let c = "use Ab.Mid\nfrom Bb.Top use N, y\n\npub ruleset S = (y)\n";
    let c = (
    let c = step(
    let c = vec![("Cc.Top", "pub use Bb.Top.f as g\n".to_string())];
    let c = vec![("Cc.Top", "pub use Bb.Top.m as n\n".to_string())];
    let c = vec![("Cc.Top", "use Aa.Unstated.In.Deep as d\n".to_string())];
    let c = vec![("Cc.Top", "use Bb.Top\n".to_string())];
    let c = vec![("Cc.Top", "x : Bb.Top.f.N\nx = Bb.Top.f.ours\n".to_string())];
    let c = vec![("Cc.Top", c)];
    let c = vec![("Cc.Top", c.to_string())];
    let c = vec![("Cc.Top", CC.to_string())];
    let c = || top("Cc", "Cc.Top", asks.to_string());
    let c: Library = [
    let carried = [("Aa.Bad", None), ("Aa.Nat", Some("Aa.Bad"))]
    let carried = [("Bb", "Bb.Top", "Ax", "ax"), ("Dd", "Dd.Top", "Ay", "ay")].map(|(own, top, module, axiom)| {
    let carried = |more: &str, shows| {
    let cc: Library = vec![("Cc.Top", A_FIELD_BELOW_A_STAR.to_string())];
    let cc: Library = vec![("Cc.Top", text.to_string())];
    let cc: Library = vec![("Cc.Top", text.to_string())];
    let checked = antt_terms::with_large_stack(move |stack| {
    let checked = step(&room, "Cc", &["Cc.Top"], all, &["Bb"]);
    let child = "from Aa.Nat use N, z\n\nabbrev pub x : N\nx = z\n";
    let child = |name: &str| format!("from Aa.Nat use N, z\n\nabbrev pub {name} : N\n{name} = z\n");
    let core = vec![("Core.Nat", AA_NAT.to_string())];
    let covers =
    let d = "from Cc.Top.n use N, lem\n\npub w : N\nw = lem\n".to_string();
    let d = "pub use Bb.Top.p as q\nfrom Aa.Nat use N, Path\n\npub m : Path N q.deep.y q.x\nm = λ _. q.x\n";
    let d = "x : Cc.Top.g.N\nx = Cc.Top.g.Kid.k\n".to_string();
    let d = ("Dd", vec![("Dd.Top", d)]);
    let d = vec![("Dd.Top", d)];
    let d = vec![("Dd.Top", d.to_string())];
    let dd: Library = vec![("Dd.Top", "pub use Bb.Top as n\n".into())];
    let deep = |t| format!("{}{t}{}", "(".repeat(3000), ")".repeat(3000));
    let deps: &[(&'static str, &[&str])] = &[
    let deps: &[(&'static str, &[&str])] = &[
    let deps: &[(&'static str, &[&str])] = &[
    let deps: [(&str, &[&str]); 3] = [
    let deps: [(&str, &[&str]); 4] = [
    let dir = room.0.join("File");
    let e = vec![("Ee.Top", "bad : Type 0\nbad = Dd.Top.m\n".to_string())];
    let edited = texts("\npub extra : N\nextra = z\n");
    let extra = format!(
    let f = "mod Hid\npub from Ff.Top.Hid use h\n".to_string();
    let face = format!(
    let face = with_a_child_to_hide("mod In\npub mod Pass\n");
    let face = with_a_child_to_hide("mod In\npub mod Pass\n");
    let face = with_a_child_to_hide("mod In\npub mod Pass\n");
    let face = with_a_face("\naxiom pub given : N\n\naxiom pub unused : N\n");
    let face = |of: &str| -> Library {
    let ff = vec![("Ff.Top", f), ("Ff.Top.Hid", hid)];
    let field = format!("{records}\nabbrev pub k : (r : R) → r.f.Aa.Other.T\nk r = r.t\n");
    let filled = "filled: drops : Aa.Nat.N = Aa.Nat.one ⟦DEEP else Nat.one⟧";
    let filled = |name: &str, rest: &str| format!("filled: {name} : Bb.Top.N = Bb.Top.y {rest}");
    let first = run("pub mod In\npub mod Pass\n", &["Bb.S", "Bb.T", "Bb.U"]);
    let first = step_under(&room, "Cc", above(), then, &["Xx"]);
    let good = format!("{head}\npub ok : N\nok = one\n");
    let half = |good: &str, is: &str, bad: &str| {
    let hand = |b| vec![("Aa", top.clone()), ("Bb", b)];
    let handed = [handed, vec![("Bb", b.clone())]].concat();
    let handed = a_part_that_shows_nothing(&room);
    let handed = a_part_that_shows_nothing(&room);
    let handed = a_part_that_shows_nothing(&room);
    let handed = move |root: &'static str| (root, text(root));
    let handed = vec![("Aa", a), ("Bb", b.clone())];
    let handed = vec![("Aa", a), b.clone()];
    let handed = vec![("Aa", aa), ("Bb", b.clone())];
    let handed = vec![("Aa", aa), ("Bb", bb), ("Cc", cc)];
    let handed = vec![("Aa", aa), ("Xx", xx), ("Cc", cc)];
    let handed = vec![("Aa", aa), ("Xx", xx.clone()), ("Cc", cc.clone())];
    let handed = vec![("Aa", aa.clone()), ("Xx", xx.clone())];
    let handed = vec![("Aa", aa.clone()), ("Xx", xx.clone())];
    let handed = vec![("Aa", face), ("Bb", b), ("Dd", d.clone())];
    let handed = vec![("Aa", face), (own, of_it.clone())];
    let handed = vec![("Aa", vec![]), ("Bb", vec![]), ("Dd", d), ("Ee", e)];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c.clone())];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c.clone())];
    let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c.clone())];
    let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone())];
    let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", text)])];
    let handed = vec![("Aa", Vec::new()), ("Bb", Vec::new()), ("Cc", cc.clone())];
    let handed = vec![("Aa", Vec::new()), ("Xx", xx.clone()), ("Cc", cc.clone())];
    let handed = vec![("Core", core), ("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let handed = vec![("Core", core.clone()), ("Aa", a.clone())];
    let handed = vec![("Ff", ff), ("Bb", bb.clone())];
    let handed = vec![("Ff", Vec::new()), ("Bb", bb), ("Cc", vec![("Cc.Top", c)])];
    let handed = vec![nothing("Aa"), ("Bb", b), ("Cc", c.clone())];
    let handed = vec![nothing("Aa"), nothing("Bb"), ("Cc", c), ("Dd", d)];
    let handed = vec![nothing("Aa"), nothing("Bb"), ("Cc", c), d];
    let heads = |body: &str| {
    let hid = "from base.Nat use N, z\n\npub h : N\nh = z\n".to_string();
    let in_a_text = "from Sx.Syn use syntax ⟦◌⟧\nfrom Aa.Nat use N, one, unread\n\nabbrev pub drops : N\ndrops = ⟦DEEP else one⟧\n";
    let in_a_text = "from Sx.Syn use syntax ⟦◌⟧\nuse FACE\nuse Bb.Top\nfrom Bb.Top use N\n\nabbrev pub q : N\nq = ⟦FACE late behind Bb.Top y⟧\n";
    let item = "from Aa.Shape use N, k\n\nabbrev pub x : N\nx = k\n";
    let kid = |to, v| format!("pub use Ab.{to} as low\n{}", late(v));
    let late = "from Aa.Nat use N, z\n\nabbrev pub late : N\nlate = z\n";
    let late = "from base.Nat use N, z, s\n\nabbrev pub late : N\nlate = s z\n";
    let late = |v| format!("from Aa.Nat use N, z, one\n\nabbrev pub late : N\nlate = {v}\n");
    let lib = |bad: &str| vec![("Bb.Bad", bad.to_string()), ("Bb.Mid", mid.clone())];
    let libraries = [none("Aa"), none("Ab"), handed("Bb"), handed("Sx")];
    let listed = "  pub e : C\n  open e use *\n  pub f : S\n  open f use Aa\n";
    let lost = "module Aa.More, which the text names by a path, has come or gone";
    let low = "from Aa.Face use N, over\n\npub low : N\nlow = over\n\npub idle : N\nidle = low\n";
    let low = "from Aa.Nat use N, z\n\npub q : N\nq = z\n";
    let low = &format!(
    let lower = step(
    let lower = vec![("Aa", aa.clone()), ("Bb", bb.clone()), ("Dd", dd.clone())];
    let lower = vec![handed("Aa"), handed("Ab"), handed("Bb")];
    let lower = |room: &Room, shows, bad: &'static str, if_filed| {
    let m = "from Aa.Nat use N\nmod M (n : N) where\n\npub c : N\nc = n\n";
    let m = "from Aa.Syn use syntax ⟦◌⟧\nfrom Aa.B use N, z, s\nuse Aa.Q\nfrom Aa.P use x\nuse Aa.P.A.PP\n\npub y : N\ny = x\n\npub t : Id N ⟦Aa.P one or Aa.Q two⟧ (s z)\nt = refl\n";
    let made = step(
    let made = step(&room, "Aa", &["Aa.Low", "Aa.Top"], vec![("Aa", aa)], &[]);
    let made = step(&room, "Aa", &roots, vec![("Aa", a.clone())], &[]);
    let made = step(&room, "Bb", &["Bb.Top"], handed, &["Core", "Aa"]);
    let made = step(&room, "Bb", &roots, handed, &["Aa"]);
    let made = step(&room, "Bb", &roots, handed, &["Aa"]);
    let made = step(&room, "Bb", &roots, handed.clone(), &["Aa"]);
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Core", "Bb"]);
    let made = step(&room, "Cc", &["Cc.Top"], handed.clone(), &["Bb"]);
    let made = step(&room, "Cc", &roots, handed, &below);
    let made = step(&room, "Dd", &["Dd.Top"], handed, &["Aa", "Bb"]);
    let made = step(&room, "Dd", &["Dd.Top"], handed, &["Cc"]);
    let made = step(&room, "Dd", &["Dd.Top"], handed, &["Cc"]);
    let made = step_under(&room, "Bb", handed, &deps[..2], &["Ff"]);
    let made = step_under(&room, "Dd", lower, &deps[..3], &[]);
    let made = step_under(&room, "Ff", vec![("Ff", ff.clone())], &deps[..1], &[]);
    let mid =
    let mid = "from Aa.Nat use N, z\nmod d\n\npub record R : Type 0 where\n  pub x : N\n\nabbrev pub d : R\nd = record { x = z }\n";
    let mid = "from Bb.Bad use bad, ok\n\npub x : N\nx = bad\n\npub y : N\ny = ok\n";
    let mid = format!("{head}from Bb.Bad use ok\n\npub x : N\nx = ok\n\npub y : N\ny = ?\n");
    let mid = |data: &str| {
    let mid = |line: &str| {
    let mid = |more: &str| {
    let mid = || ("Ab", vec![("Ab.Mid", mid.to_string())]);
    let more = "\naxiom pub given : N\n\nhelper : N\nhelper = given\n\npub over : N\nover = helper\n\npub bad : N\nbad = N\n\npub data D : Type 0 where\n  d : bad bad → D\n\npub record R : Type 0 where\n  pub r : one\n";
    let mut a = aa(AA_NAT);
    let mut a = aa(AA_NAT);
    let mut absent = vec![("Aa", Vec::new())];
    let mut handed = Vec::new();
    let mut lib = aa(AA_NAT);
    let mut lower = over_a_face(&room, "Bb", face, "pub from Aa.Unstated.Pass use x\n");
    let mut texts = aa(AA_NAT);
    let mut then = texts("");
    let names = c.iter().map(|(name, _)| *name);
    let names = |all: Vec<crate::session::ListedAxiom>| -> Vec<String> {
    let nat = format!("{AA_NAT}\naxiom pub ax : N\n");
    let nat = || ("Aa", aa(AA_NAT));
    let nat = || ("Aa", aa(AA_NAT));
    let next = step(&room, "Bb", &roots, hand(edited), &["Aa"]);
    let no_name = |module: &str, name: &str| {
    let none = |root: &'static str| (root, Library::new());
    let none = |root: &'static str| (root, Library::new());
    let none = |root: &'static str| (root, Library::new());
    let none = |root: &'static str| (root, Library::new());
    let not_carried = "module `Aa`: its library was not handed to this check, and no lower step of the build carried what is named here (its plug-in says: no module Aa)";
    let nothing = |root| (root, Library::new());
    let nothing = |root| (root, Vec::new());
    let now = texts("mod d\n");
    let now: &[(&'static str, &[&str])] = &[
    let of = |name: &str| format!("from Aa.Unstated.In use x, N\n\npub {name} : N\n{name} = x\n");
    let of_it = vec![(top, text.to_string())];
    let on_a_cycle = vec![("Ab", "from Cc.Top use M\n".to_string())];
    let one = Room::new("below-a-star-one");
    let one = step_as(&one, "One", &["Bb.Top"], vec![("Aa", aa), bb()], &[], false);
    let one = step_under(&Room::new("kept-declared-one"), "Cc", handed, now, &[]);
    let one = step_under(&Room::new("mounted-beside-one"), "Cc", handed, deps, &[]);
    let one = step_under(&Room::new("star-not-declared-one"), "Cc", handed, deps, &[]);
    let one = |name, text: &str| vec![(name, text.to_string())];
    let one = |root: &'static str, text: &str| {
    let over = |text: &str| text.replace("Aa.Nat", "Core.Nat");
    let own = "mod Own {k} where\nfrom Aa.Nat use N, z\n\nabbrev pub o : N\no = z\n";
    let own = |root: &'static str, text: String| -> (&'static str, Library) {
    let pass = "pub from Aa.Unstated.In use x\npub use Aa.Unstated.In.Deep as deep\n";
    let passes = "pub use Aa.Face as f\n";
    let passes = "pub use Aa.Unstated.Pass as p\n";
    let past = asked_for.module("Cc.Past").and_then(|m| m.stopped.as_ref());
    let plugins = libraries.into_iter().map(|(root, modules)| {
    let plugins = Plugins::new(plugins.collect()).expect("roots apart");
    let probe = "\nh : N\nh = {! Ab.late !}\n";
    let proof = "from Bb.Top use x\nfrom Aa.Face use N\n\npub p : N\np = x\n";
    let records = "pub record C : Type 1 where\n  pub T : Type 0\n\npub record O : Type 1 where\n  pub Other : C\n\npub record S : Type 1 where\n  pub Aa : O\n\npub record R : Type 1 where\n  pub f : S\n  open f use *\n  pub t : Aa.Other.T\n";
    let report = |module: &str| made.module(module).expect("reported");
    let rest =
    let room = Room::new("applies-a-part");
    let room = Room::new("axiom");
    let room = Room::new("axioms-in-order");
    let room = Room::new("below-a-star");
    let room = Room::new("beside-a-row");
    let room = Room::new("entry-probes-a-part");
    let room = Room::new("everywhere");
    let room = Room::new("file-probes-a-part");
    let room = Room::new("goes-above");
    let room = Room::new("goes-told");
    let room = Room::new("holed-below");
    let room = Room::new("in-part");
    let room = Room::new("kept-declared");
    let room = Room::new("last-verdict");
    let room = Room::new("listed-below-a-star");
    let room = Room::new("looked-at");
    let room = Room::new("mounted-beside");
    let room = Room::new("mounted-child");
    let room = Room::new("part-brings-its-line");
    let room = Room::new("passes");
    let room = Room::new("passes-a-lemma");
    let room = Room::new("private-chain");
    let room = Room::new("private-child");
    let room = Room::new("private-damaged");
    let room = Room::new("private-once");
    let room = Room::new("private-unwalked");
    let room = Room::new("refusal-named");
    let room = Room::new("row-of-a-child");
    let room = Room::new("ruleset-beside-a-part");
    let room = Room::new("shown-kept");
    let room = Room::new("shown-then-whole");
    let room = Room::new("shows-nothing");
    let room = Room::new("star-not-declared");
    let room = Room::new("stopped");
    let room = Room::new("unused-beside-a-part");
    let room = Room::new("walked");
    let roots = ["Aa.Nat", "Aa.More", "Aa.Half"];
    let roots = ["Aa.Nat", "Aa.More", "Aa.Stops"];
    let roots = ["Aa.Nat", "Aa.Own"];
    let roots = ["Bb.A", "Bb.B", "Bb.C", "Bb.D"];
    let roots: Vec<&str> = aa.iter().map(|(name, _)| *name).collect();
    let roots: Vec<&str> = b.iter().map(|(name, _)| *name).collect();
    let roots: Vec<&str> = face.iter().map(|(name, _)| *name).collect();
    let roots: Vec<&str> = face.iter().map(|(name, _)| *name).collect();
    let roots: Vec<&str> = names.filter(|name| *name != "Cc.Reached").collect();
    let rows = |module: &str| -> Vec<(&str, crate::session::Status)> {
    let run = |m: &str| {
    let run = |mods: &str, roots: &[&str]| {
    let run = |room: &Room, g: &str, low: &str| {
    let said = (made.carried.expect("it carries").err()).unwrap_or_default();
    let said = brief(&step_as(&room, "Ee", &["Ee.Top"], handed, &["Dd"], false));
    let said = brief(&step_under(&room, "Cc", handed, &deps, &["Bb"]));
    let said = brief(&step_under(&room, "Cc", handed, &deps, &["Bb"]));
    let second = run("mod In\npub mod Pass\n", &["Bb.S", "Bb.T"]);
    let second = step_under(&room, "Cc", above(), now, &["Xx"]);
    let shape = "pub from Aa.Nat use N, z\n\nabbrev pub k : N\nk = z\n";
    let shown = carried("", Some("Aa.Face"));
    let star = "  pub f : S\n  open f use *\n";
    let star = "\nrecord O : Type 0 where\n  late : N\n\nrecord S : Type 0 where\n  Ab : O\n\nrecord R : Type 0 where\n  f : S\n  open f use *\n  e : Id N Ab.late one\n\n\
    let stop = Some("went-on-without-a-module");
    let stopped = c.module("Cc.Top").expect("reported").stopped.as_ref();
    let stopped = made.module("Bb.Top").and_then(|m| m.stopped.as_ref());
    let stopped = |module: &str| report(module).stopped.as_ref().expect("stopped").words();
    let t = "from Aa.Unstated.Pass use x\n\nabbrev pub t : Aa.Nat.N\nt = x\n";
    let taken = |name| {
    let text = "from Aa.Nat use N\n\npub x : N\nx = Aa.More.two\n";
    let text = "from base.Nat use N, z, s\n\npub p : Id N Bb.Unstated.Kid.Top.x z\np = refl\n";
    let text = "from Sx.Syn use syntax ⟦◌⟧\nuse Ab.Mid\nuse Bb.Top as B\nfrom Bb.Top use N, y\n\nabbrev q : N\nq = ⟦Ab.Mid late or Bb.Top y⟧\n\npub p : Id N q y\np = refl\n";
    let text = "pub record C : Type 1 where\n  pub T : Type 0\n\npub record O : Type 1 where\n  pub Other : C\n\npub record S : Type 1 where\n  pub Aa : O\n\npub record R : Type 1 where\n  pub f : S\n  open f use *\n  pub t : Aa.Other.T\n\nabbrev pub k : (r : R) → r.f.Aa.Other.T\nk r = r.t\n";
    let text = A_FIELD_BELOW_A_STAR.replace(star, listed);
    let text = |root: &str| {
    let texts = [
    let texts = libraries.iter().flat_map(|(_, modules)| modules);
    let texts = |extra: &str| {
    let texts = |line: &str| -> Library {
    let texts: Map<String, String> = texts
    let then: &[(&'static str, &[&str])] = &[
    let told = [("v", Skipped), ("w", Skipped)];
    let told = |handed: Vec<(&'static str, Library)>, below: &[&str]| {
    let top = "from Aa.Nat use N\n\nrecord O : Type 0 where\n  late : N\n\nrecord S : Type 0 where\n  Ab : O\n\n\
    let top = "from base.Nat use N, z, s\n\nabbrev pub x : N\nx = s z\n";
    let top = "from Sx.Syn use syntax ⟦◌⟧\nfrom base.Nat use N, z\n\nabbrev pub q : N\nq = ⟦Dd.Top.n.Kid.Top.late else z⟧\n\np : Id N q z\np = refl\n";
    let top = "from Sx.Syn use syntax ⟦◌⟧\nuse Ab.Mid\nfrom Bb.Top use N, y\n\nabbrev pub q : N\nq = ⟦PATH else y⟧\n";
    let top = "pub from Aa.Nat use N\nfrom Aa.Low use q\n\npub g : N\ng = q\n";
    let top = "pub from Aa.Nat use N\nfrom Aa.Low use q\n\npub g : N\ng = q\n";
    let top = "pub use Aa.Face as f\nfrom Bb.Low use low\n\nabbrev pub x : f.N\nx = low\n\npub y : f.N\ny = f.over\n";
    let top = "use Cc.Mid\n\nbad : Type 0\nbad = Bb.Top.m\n\nx : Bb.Top.Q\nx = λ _. Bb.Top.z\n";
    let top = c.module("Cc.Top").expect("reported");
    let top = made.module("Cc.Top").expect("reported");
    let top = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = z\n"))];
    let top = |data| {
    let top = |root: &'static str, name: &'static str, text: String| (root, vec![(name, text)]);
    let top: &'static str = format!("{own}.Top").leak();
    let tries = "from Sx.Syn use syntax ⟦◌⟧\n\nabbrev pub q : N\nq = ⟦Ab.late else one⟧\n\np : Id N q one\np = refl\n";
    let unread = no_name("Aa.Nat", "unread");
    let unstated = "from base.Nat use N, z, s\npub mod Kid\n\npub record S : Type 0 where\n  pub x : N\n\npub record R : Type 0 where\n  pub Top : S\n\nabbrev pub Kid : R\nKid = record { Top = record { x = z } }\n";
    let up = "from Aa.Nat use N, one\nfrom Cc.Top use drops\n\npub p : Id N drops one\np = refl\n";
    let up = "from Ff.Face use N, z\nfrom Cc.Top use q\n\npub p : Id N q z\np = refl\n";
    let uses = "from Aa.Nat use N, unread\n\n";
    let uses = "pub from Aa.Nat use N\npub use Aa.Half as h\n\n";
    let whole = accepted(&Room::new("mounted-child-one"), aa, bb, &[]);
    let words = stopped.expect("stopped").words();
    let x = step_under(&room, "Xx", handed, &deps[..2], &["Aa"]);
    let x = step_under(&room, "Xx", handed, &then[..2], &["Aa"]);
    let x = |name: &str| format!("pub from Aa.Nat use N, z\n\nabbrev pub {name} : N\n{name} = z\n");
    let xx: Library = vec![("Xx.Top", "pub from Aa.Top use N, z\n".to_string())];
    let xx: Library = vec![("Xx.Top", "pub from Aa.Top use N, z\n".to_string())];
    lib.push(("Aa.Shape", shape.to_string()));
    MOUNTS.set(&[["Bb", "Aa", "Bb.Top.Kid"]]);
    MOUNTS.set(&[]);
    MOUNTS.set(&[]);
    MOUNTS.set(&KID);
    of_it
    SHOWS.set(None);
    SHOWS.set(None);
    SHOWS.set(None);
    SHOWS.set(None);
    SHOWS.set(None);
    SHOWS.set(Some("Aa.Face"));
    SHOWS.set(Some("Aa.Top"));
    SHOWS.set(Some("Aa.Top"));
    SHOWS.set(Some("Aa.Unstated.In"));
    SHOWS.set(Some("Bb.Top"));
    STATEMENTS_ALONE.set(false);
    STATEMENTS_ALONE.set(false);
    STATEMENTS_ALONE.set(false);
    STATEMENTS_ALONE.set(false);
    STATEMENTS_ALONE.set(true);
    STATEMENTS_ALONE.set(true);
    STATEMENTS_ALONE.set(true);
    std::fs::remove_file(room.0.join("Bb/carried/Aa.More.oantt")).expect("a part");
    std::fs::write(&at, holed).expect("written");
    std::fs::write(room.0.join("Bb/carried/Aa.Unstated.In.oantt"), "").expect("written");
    step(
    step(
    step(
    step(
    step(&room, "Aa", &["Aa.F2"], vec![("Aa", a.clone())], &[]);
    step(&room, "Aa", &["Aa.Face"], vec![("Aa", aa)], &[]);
    step(&room, "Aa", &["Aa.More"], handed.clone(), &["Core"]);
    step(&room, "Aa", &["Aa.Nat"], vec![("Aa", a.clone())], &[]);
    step(&room, "Aa", &["Aa.Nat"], vec![("Aa", a.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", top.clone())], &[]);
    step(&room, "Aa", &roots, vec![("Aa", a.clone())], &[]);
    step(&room, "Aa", &roots, vec![("Aa", face.clone())], &[]);
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    step(&room, "Bb", &roots, hand(edited.clone()), &["Aa"]);
    step(&room, "Bb", &roots, hand(texts("")), &["Aa"]);
    step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    step(room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
    STEPS_NOW.set(None);
    STEPS_NOW.set(Some(40_000));
    stopped.map(|e| e.message.matter().expect("a finding").code())
    texts
    texts.push(("Aa.Face", face));
    texts.push(("Aa.Face.Hid", child("h")));
    texts.push(("Aa.Face.Kid", child("k")));
    then.retain(|it| it.0 != "Aa.Unstated.d");
    use crate::session::entry::{Entry, ImportLine};
    use crate::session::Status::{Rejected, Skipped};
    vec![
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
    })
    }));
    });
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
//! Parts that show names, and carry axioms and refusals.
/// `Aa.Extra` is shown while it passes. Once a declaration is refused at a limit the statements go without it, and nothing above can name it. It stops them if a shown module lies above or below it, or passes it on.
/// `Aa.M` reaches `Aa.P` by the row of that module's child. The plug-in finds `one` there, whether the child is made in this check or loaded.
/// `Aa.Unstated` with the header `mods`; its child `In`, which has a `pub` child; and its child `Pass`, which passes on a name of `In` and that child.
/// `Ab.Mid` has `late`. Nothing passes it on, so its part shows no name. The plug-in takes `late` where it finds it, and `Bb.Top.y` where not, by the name and through the table.
/// `Bb.An` names `Bb.X` by a path in a term alone, and `Bb.X` names `Aa.Low` and passes it on. What the step hands on does not depend on what an earlier run left: with
/// `Cc` does not declare `Aa`, so in its text `Aa.Other` is no path, whatever the library has: below `open f use *` the name is the field's, in one check of all the modules and in a step that has `Aa` as parts alone.
/// `late = z`. The module is filled again when a row is pointed elsewhere.
/// A `pub ruleset` asks every table at hand whether its member is `pub`. That one of them is a part which shows nothing stops no module: nothing goes on from that answer.
/// A check that writes statements alone writes the bytes that a second check cuts from its files, from nothing and over its own files.
/// A definition beside a `pub mod Kid` at which a library is mounted. The walk goes to the child, as in one check of all the modules: the step does not read the definition's field.
/// A file that found a name in a part's table is held to it where the library is whole.
/// A file that is checked by itself, where a plug-in goes by whether a part has a name, is stopped as a module is. With the library at hand the same text is refused.
/// A file that went through the whole table of a shown part serves a step above that has the module whole and a library beneath it as parts, where it cannot be made again. It is held to each
/// A host may name a module to be shown. A private name that comes moves no byte of the part, and a `pub` one does; a kept file that looked for it is made again.
/// A library is mounted at a `pub` child of a module that a step passes on. A path through that child reads the library's item over parts, as in one check of all the modules.
/// A library with a face: `Aa.Face` passes on a name and a module, has a `pub` child and a private one, and keeps a name to itself.
/// A library with a lemma on two axioms, by way of a private helper, and a module that passes it on.
/// A lower file is held to each path into a library that is not at hand, if it looked at the module there.
/// A lower file with holes is of no use to a run that allows none. Such a run is not told to run the lower step again: under the flag that step would write the same file.
/// A module that a step passes on by `pub use` can be named through above it, as where the library is at hand: its names, the modules that it passes on, its `pub` children. And no more.
/// A module that came as a part that shows nothing is shown as nothing, whoever passes it on: its part still joins one that shows the module whole.
/// A module that was stopped stops no parts either. What stands beside it is taken above. What imports it has no file, cannot be checked again without the library beneath, and is told so.
/// A part hands the line on through steps in which no path leads to its module.
/// A part states the `mod` lines above its module that are not `pub`. So a path to a module that is shown, by the host's word or by a row, is refused as where the library is at hand; also two
/// A part that shows a name which passes terms imports the module of the line that lists them, and rests on what they rest on.
/// A part that shows no names does not say how many levels its module takes. So the step is stopped whose plug-in asks that, or drops the refusal of a leaf at levels.
/// A path into a stopped module stops its module over parts too, one and two steps up, where the stopped module is a `pub` child of a shown one. A stop by a bug stops the parts, unless the module is shown only if it has a file.
/// A path leads into `Ab`, of which the text names another module, and on to a module that no step carried. One check of all reads the path. The plug-in drops the
/// A path leads into a module that its own text stops, and the plug-in drops the refusal. The module that wrote the path is stopped too,
/// A plug-in asks for an item by the path of a leaf that it has stated, however many rows the path goes through, in one check and over parts. Only the module at the path's end has
/// A plug-in goes by whether a module has a name. One check of all refuses what rests on "no", so the step that asks a part which shows nothing is stopped.
/// A private child beside a definition of its spelling, and a step that has the module as a part. The path goes to the child, as in one check of all the modules, and is barred: the step does not read it as the definition and its field.
/// A refusal stops no parts. The step above takes what was admitted of such a module, its own library's from the file in part and a lower one's from the part, and is told the refused names.
/// A shown part states what the items that it passes on rest on. Where it stays shut, its module's report says so.
/// A shut body comes to cite a module more, which stands higher than all that it cited. The head of its part does not move, and no part comes or goes.
/// A star over a field `Aa`. In a text whose library does not declare `Aa` the name is the field's. Where it does, it is the module's, and `k` is refused.
/// A step that carries removes a file with holes, and the module is then stopped: no file or marker comes in its place, and the report says that the place has changed.
/// A step that carries runs twice in one directory. Of a module of its own that stops in the second run, or is not checked in it, no file stays: a step above would take it for this run's verdict.
/// A step's own file that was kept from when `Cc` did not declare `Aa`, where the name was the field's. `Cc` declares it now, and `Aa` comes as parts: the kept reading does not stand.
/// After runs under `--allow-holes` a step that carries leaves the same files as it does in an empty directory.
/// also beside a skipped declaration, so nothing is kept of it when the other is mended. A probe's path stops nothing. Where a star lends the first name, the name is refused.
/// An axiom is carried with its row, and the step above lists it, and what rests on it, as where its module is at hand.
/// An item is not written through its own module if that module's part shows nothing, by a path or by a row: it is written through a part that passes it on, or marked as out of reach.
/// An item of a private child is written through the part that passes it on: its whole name reads only below the parent, here as where the library is whole.
/// An item to whose module no path leads is written through the part that passes it on, also where the part was still shut when the run came to the module that imports it.
/// And the help on unfolding spells out no `use` line for such a module.
/// Below `open f use *` a name before a dot is a module's where there is such a module, and `Aa.Other` is one, which no step carried: nothing shows or mentions it. So the step above cannot read `t`'s type, and does not read it as the field that the star brings.
/// name that the part showed, and to those of a part that a row leads into.
/// No statements are written over a module whose file cannot be written. One that goes afterward hides nothing, and a module beside them needs no file.
/// nothing edited, and when a name that `Bb.An.G` takes up has covered the path, so that `Bb.X` is opened for nothing.
/// Nothing is carried of a library that the host hands to every step.
/// On a small stack antt refuses a deep term to a plug-in, which goes on to its other term. Nothing of that is kept for a run with the usual stack.
/// refusal of the step, which must not go on to its other term.
/// So too where parts alone lead to the child, and no path of the check goes through its parent.
/// So where a job holds the file's reads ahead of its turn.
/// steps up, where the part was made of a part.
/// Such a row stops nothing where the table is not handed over: beside a use of the module's own syntax that asks by name, and under a glob.
/// The code of what stopped `Cc.Top`.
/// The file that a run wrote of a module goes while the run is on. What stands above gets no mark for good: the next run takes it.
/// The libraries of a scene: `Ab.Mid` has `late`, and `Bb.Top` mentions `Ab.Mid` and does not pass it on, so that its part shows no name.
/// The part of a module says which of its definitions stand beside a child, so a host's term does not read the field there either.
/// The plug-in seeks `late` behind the rows of a table that it is handed. `Face` passes `Ab.Mid` on, in this step or in the step below.
/// The same beside an item. A step's own file was kept from when `Aa.Unstated` had no child `d`, so that `d.x` was the definition's field. Now it has a private child `d`, and the path is barred: over a part that says so too, whether the kept file was made over the text or over a part.
/// The same for a host's entry: `Aa.Nat` has `one`, and its part shows no name.
/// The same over a kept directory. The step that asks has been told no by the whole module, or by a part that showed all. Then the module gains the name, and comes as a part that shows none.
/// Two steps come to the axioms under a body that they leave out in another order, and carry the same bytes of its module.
/// Two steps that show other names of one module were not made from one state of the sources. One that shows and one that does not go together.
/// What `Cc.Top` is told over `Bb` with nothing of `Aa` at hand, and with all of it.
/// Where a list brings the field `Aa`, the name is the field's whatever modules there are. So a star above the list does not stop the step.
/// Where the first part beneath a child is damaged, the next one states the line.
/// Where the line went private between two steps that carry parts beneath it, it counts as private, whichever directory comes first.
/// With no project: no field of a star is read for a module whose import would close a cycle, nor for a plug-in's root that is not supplied.
const A_FIELD_BELOW_A_STAR: &str = "pub record C : Type 1 where\n  pub T : Type 0\n\npub record O : Type 1 where\n  pub Other : C\n\npub record S : Type 1 where\n  pub Aa : O\n\npub record R : Type 1 where\n  pub f : S\n  open f use *\n  pub t : Aa.Other.T\n\nabbrev pub k : (r : R) → r.f.Aa.Other.T\nk r = r.t\n";
const LACKS: &str = "asked-of-a-part-that-lacks-names";
fn a_damaged_part_does_not_open_a_private_line() {
fn a_field_that_a_list_brings_below_a_star_is_no_path() {
fn a_file_checked_by_itself_that_probes_a_part_is_stopped() {
fn a_file_that_goes_under_a_run_leaves_no_mark_above() {
fn a_file_that_went_through_a_parts_table_serves_a_step_that_has_the_module_whole() {
fn a_file_with_holes_that_goes_is_told_where_nothing_comes_in_its_place() {
fn a_hosts_term_does_not_project_beside_a_child_over_a_part() {
fn a_kept_file_that_read_a_field_below_a_star_does_not_hold_once_the_library_is_declared() {
fn a_kept_file_that_read_a_field_does_not_hold_once_a_private_child_comes() {
fn a_kept_no_does_not_hold_over_a_part_that_shows_no_names() {
fn a_library_that_every_step_is_handed_is_not_carried() {
fn a_library_that_the_text_may_not_name_is_no_module_below_a_star() {
fn a_line_that_one_of_two_parts_states_as_private_is_private() {
fn a_lower_file_with_holes_is_not_to_be_made_again() {
fn a_module_that_is_passed_on_shows_its_names() {
fn a_module_that_is_shown_if_filed_is_left_out_at_a_limit() {
fn a_module_that_no_step_carried_is_no_field_below_a_star() {
fn a_module_that_was_stopped_below_stops_no_parts() {
fn a_module_whose_plugin_applies_a_part_that_shows_no_names_is_stopped() {
fn a_module_whose_plugin_goes_behind_a_row_to_a_part_that_shows_no_names_is_stopped() {
fn a_module_whose_plugin_probes_a_part_that_shows_no_names_is_stopped() {
fn a_module_with_no_file_stops_the_statements() {
fn a_mounted_child_beside_a_definition_is_the_child_over_a_part_too() {
fn a_name_that_a_part_showed_is_held_where_the_library_is_whole() {
fn a_part_that_is_shut_passes_its_names_on_to_the_display() {
fn a_part_that_passes_on_a_lemma_states_the_axioms_under_it() {
fn a_part_that_passes_on_an_applied_name_brings_its_line() {
fn a_part_that_shows_nothing(room: &Room) -> impl Fn(&'static str) -> (&'static str, Library) {
fn a_part_that_shows_nothing_shows_nothing_when_it_is_passed_on() {
fn a_parts_head_goes_by_what_is_carried() {
fn a_path_into_a_shown_module_that_was_stopped_stops_the_module() {
fn a_path_into_a_stopped_module_stops_the_module() {
fn a_path_that_ends_at_a_module_which_no_step_carried_stops_the_module() {
fn a_path_through_a_mounted_child_is_read_over_a_part_too() {
fn a_path_through_a_private_child_is_barred_over_a_part_too() {
fn a_path_through_a_private_line_is_refused_over_parts_too() {
fn a_path_to_a_module_that_was_looked_at_is_asked() {
fn a_plugin_finds_a_module_by_a_row_of_its_child_made_or_loaded() {
fn a_private_line_is_handed_on_from_step_to_step() {
fn a_pub_ruleset_beside_a_line_that_names_a_part_is_not_stopped() {
fn a_refusal_at_the_stack_is_not_the_plugins_to_drop() {
fn a_refusal_that_stops_the_statements_is_named() {
fn a_row_for_a_part_that_shows_no_names_stops_nothing_by_itself() {
fn a_stated_leaf_names_its_module_by_its_own_path() {
fn a_step_hands_on_what_it_would_from_nothing() {
fn a_step_leaves_no_file_of_which_it_states_nothing() {
fn a_step_that_carries_leaves_no_file_with_holes() {
fn an_axiom_is_carried_and_listed() {
fn an_entry_that_probes_a_part_that_shows_no_names_is_stopped() {
fn an_item_below_a_private_line_is_not_written_by_its_whole_name() {
fn an_item_is_not_written_through_a_part_that_shows_nothing() {
fn an_item_of_a_private_child_is_written_through_the_part_that_passes_it_on() {
fn an_unused_variable_beside_a_part_that_shows_no_names_stops_nothing() {
fn both_ways(room: &Room, face: &Library, b: &Library, text: &str) -> [String; 2] {
fn no_field_is_read_for_a_root_that_cannot_be_had() {
fn over_a_face(room: &Room, own: &'static str, face: Library, text: &str) -> Library {
fn so_where_a_job_holds_the_reads() {
fn statements_that_a_check_writes_itself_are_those_that_a_second_check_cuts() {
fn stopped_by(c: &LibraryChecked) -> Option<&'static str> {
fn the_axioms_under_a_body_that_is_left_out_stand_in_one_order() {
fn two_parts_that_show_other_names_are_refused() {
fn what_is_shown_moves_with_the_pub_names_alone() {
fn what_was_admitted_beside_a_refusal_is_carried() {
fn with_a_child_to_hide(mods: &str) -> Library {
fn with_a_face(more: &str) -> Library {
fn with_a_lemma_on_axioms(room: &Room) -> Library {
type Library = Vec<(&'static str, String)>;
use super::*;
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
